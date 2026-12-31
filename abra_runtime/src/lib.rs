/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at http://mozilla.org/MPL/2.0/. */

use std::alloc::{Layout, alloc};
use std::cmp::Ordering;
use std::io::{self, Write};
use std::{mem, ptr, slice};

#[repr(C)]
pub struct AbraString {
    len: u64,
    // this is a header for an immutable string, so UTF-8 content goes after the 'len' field
}

#[repr(C)]
pub struct AbraArray {
    len: usize,
    // Popped slots stay allocated so generated code can read the removed element.
    data: Vec<u64>,
}

fn fail(message: &str) -> ! {
    eprintln!("{message}");
    std::process::exit(1)
}

/// Allocates eight-byte-aligned storage for a native struct, enum, or array header.
#[unsafe(no_mangle)]
pub extern "C" fn alloc_aggregate(size: u64) -> *mut u8 {
    let size = usize::try_from(size).unwrap_or_else(|_| fail("Aggregate allocation is too large"));
    let layout = Layout::from_size_align(size.max(8), 8)
        .unwrap_or_else(|_| fail("Aggregate allocation is too large"));
    let pointer = unsafe { alloc(layout) };
    if pointer.is_null() {
        fail("Could not allocate aggregate");
    }
    pointer
}

fn resize_array(array: &mut AbraArray, len: usize, components: usize) {
    let slots = len
        .checked_mul(components)
        .unwrap_or_else(|| fail("Array allocation is too large"));
    if slots > array.data.len() {
        array
            .data
            .try_reserve(slots - array.data.len())
            .unwrap_or_else(|_| fail("Could not allocate array elements"));
        array.data.resize(slots, 0);
    }
    array.len = len;
}

/// Creates an array with eight-byte element slots and zeroed element storage.
#[unsafe(no_mangle)]
pub extern "C" fn array_new(len: u64, values_per_element: u64) -> *mut AbraArray {
    let len = usize::try_from(len)
        .ok()
        .filter(|&len| len <= i64::MAX as usize)
        .unwrap_or_else(|| fail("Array length is too large"));
    let components =
        usize::try_from(values_per_element).unwrap_or_else(|_| fail("Array element is too large"));
    let mut array = AbraArray {
        len: 0,
        data: Vec::new(),
    };
    resize_array(&mut array, len, components);
    let pointer = alloc_aggregate(mem::size_of::<AbraArray>() as u64).cast::<AbraArray>();
    unsafe { pointer.write(array) };
    pointer
}

/// Returns the array's element buffer for direct initialization.
/// # Safety
/// The array must be valid; write within its allocated storage before any mutation.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn array_data(array: *mut AbraArray) -> *mut u8 {
    let array = unsafe { &mut *array };
    array.data.as_mut_ptr().cast()
}

/// Returns an element's storage after checking its index.
/// # Safety
/// The array must be valid; use the returned storage before another array mutation.
/// The component count must match the array's element type.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn array_element(
    array: *mut AbraArray,
    index: i64,
    components: u64,
) -> *mut u8 {
    let array = unsafe { &mut *array };
    if index < 0 || index as u64 >= array.len as u64 {
        fail(&format!(
            "error: array index {index} out of bounds for length {}",
            array.len
        ));
    }
    unsafe {
        array
            .data
            .as_mut_ptr()
            .add(index as usize * components as usize)
            .cast()
    }
}

/// Returns the number of elements in an array.
/// # Safety
/// The pointer must identify a valid native array.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn array_length(array: *const AbraArray) -> i64 {
    unsafe { (*array).len as i64 }
}

/// Appends an element and returns its storage for immediate initialization.
/// # Safety
/// The array must be valid; initialize the element before another array mutation.
/// The component count must match the array's element type.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn array_push_slot(array: *mut AbraArray, components: u64) -> *mut u8 {
    let array = unsafe { &mut *array };
    let index = array.len;
    let len = index
        .checked_add(1)
        .filter(|&len| len <= i64::MAX as usize)
        .unwrap_or_else(|| fail("Array length is too large"));
    resize_array(array, len, components as usize);
    unsafe {
        array
            .data
            .as_mut_ptr()
            .add(index * components as usize)
            .cast()
    }
}

/// Removes the last element and returns its storage for immediate reading.
/// # Safety
/// The array must be valid; read the returned storage before another array mutation.
/// The component count must match the array's element type.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn array_pop_slot(array: *mut AbraArray, components: u64) -> *mut u8 {
    let array = unsafe { &mut *array };
    array.len = array
        .len
        .checked_sub(1)
        .unwrap_or_else(|| fail("error: cannot pop an empty array"));
    unsafe {
        array
            .data
            .as_mut_ptr()
            .add(array.len * components as usize)
            .cast()
    }
}

/// Reports integer overflow or underflow and exits with status 1.
#[unsafe(no_mangle)]
pub extern "C" fn integer_overflow() -> ! {
    fail("error: integer overflow/underflow")
}

fn alloc_string(len: usize) -> *mut AbraString {
    let size = mem::size_of::<AbraString>()
        .checked_add(len)
        .unwrap_or_else(|| fail("String allocation is too large"));
    let layout = Layout::from_size_align(size, mem::align_of::<AbraString>())
        .unwrap_or_else(|_| fail("String allocation is too large"));
    // TODO: garbage collection
    let string = unsafe { alloc(layout).cast::<AbraString>() };
    if string.is_null() {
        fail("Could not allocate string");
    }
    unsafe { string.write(AbraString { len: len as u64 }) };
    string
}

unsafe fn string_bytes<'a>(string: *const AbraString) -> &'a [u8] {
    unsafe { slice::from_raw_parts(string.add(1).cast::<u8>(), (*string).len as usize) }
}

fn string_from_bytes(bytes: &[u8]) -> *mut AbraString {
    let string = alloc_string(bytes.len());
    unsafe {
        ptr::copy_nonoverlapping(bytes.as_ptr(), string.add(1).cast::<u8>(), bytes.len());
    }
    string
}

/// # Safety
/// Argument must be a valid Abra string
#[unsafe(no_mangle)]
pub unsafe extern "C" fn print_string(string: *const AbraString) {
    let bytes = unsafe { string_bytes(string) };
    let mut stdout = io::stdout().lock();
    if let Err(error) = stdout.write_all(bytes).and_then(|_| stdout.flush()) {
        fail(&format!("Could not write to stdout: {error}"));
    }
}

/// Writes an Abra string to stderr and flushes it.
/// # Safety
/// Argument must be a valid Abra string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn eprint_string(string: *const AbraString) {
    let bytes = unsafe { string_bytes(string) };
    let mut stderr = io::stderr().lock();
    if let Err(error) = stderr.write_all(bytes).and_then(|_| stderr.flush()) {
        fail(&format!("Could not write to stderr: {error}"));
    }
}

/// Reports a panic message and exits with status 1.
/// # Safety
/// Argument must be a valid Abra string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn panic_string(string: *const AbraString) -> ! {
    let bytes = unsafe { string_bytes(string) };
    fail(&format!("panic: `{}`", String::from_utf8_lossy(bytes)))
}

/// # Safety
/// Both arguments must be valid Abra strings
#[unsafe(no_mangle)]
pub unsafe extern "C" fn concat_strings(
    left: *const AbraString,
    right: *const AbraString,
) -> *mut AbraString {
    let (left, right) = unsafe { (string_bytes(left), string_bytes(right)) };
    let len = left
        .len()
        .checked_add(right.len())
        .unwrap_or_else(|| fail("Concatenated string is too large"));
    let result = alloc_string(len);
    unsafe {
        let output = result.add(1).cast::<u8>();
        ptr::copy_nonoverlapping(left.as_ptr(), output, left.len());
        ptr::copy_nonoverlapping(right.as_ptr(), output.add(left.len()), right.len());
    }
    result
}

/// # Safety
/// Both arguments must be valid Abra strings.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn compare_strings(left: *const AbraString, right: *const AbraString) -> i32 {
    let (left, right) = unsafe { (string_bytes(left), string_bytes(right)) };
    match left.cmp(right) {
        Ordering::Less => -1,
        Ordering::Equal => 0,
        Ordering::Greater => 1,
    }
}

/// # Safety
/// The string argument must be a valid Abra string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn string_nth_byte(string: *const AbraString, index: i64) -> i64 {
    let bytes = unsafe { string_bytes(string) };
    match bytes.get(index as usize) {
        Some(byte) => i64::from(*byte),
        None => fail(&format!(
            "String byte index {index} is out of bounds for {} bytes",
            bytes.len()
        )),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn string_from_int(value: i64) -> *mut AbraString {
    let mut buffer = io::Cursor::new([0; 20]);
    write!(&mut buffer, "{value}").unwrap();
    string_from_bytes(&buffer.get_ref()[..buffer.position() as usize])
}

#[unsafe(no_mangle)]
pub extern "C" fn string_from_float(value: f64) -> *mut AbraString {
    // Rust's fixed-decimal formatting can require hundreds of bytes for tiny floats.
    let mut buffer = io::Cursor::new([0; 512]);
    write!(&mut buffer, "{value}").unwrap();
    string_from_bytes(&buffer.get_ref()[..buffer.position() as usize])
}

// TODO: these are not gonna get inlined, they have function call overhead...

/// Divides integers, truncating toward zero.
#[unsafe(no_mangle)]
pub extern "C" fn divide_int(left: i64, right: i64) -> i64 {
    left.checked_div(right)
        .unwrap_or_else(|| fail("Integer division by zero or overflow"))
}

/// Divides floats, rejecting a zero divisor.
#[unsafe(no_mangle)]
pub extern "C" fn divide_float(left: f64, right: f64) -> f64 {
    if right == 0.0 {
        fail("Float division by zero");
    }
    left / right
}

/// Raises an integer to a power using the VM's 32-bit unsigned exponent.
#[unsafe(no_mangle)]
pub extern "C" fn power_int(base: i64, exponent: i64) -> i64 {
    base.checked_pow(exponent as u32)
        .unwrap_or_else(|| fail("Integer exponentiation overflow"))
}

/// Raises a float to a floating-point power.
#[unsafe(no_mangle)]
pub extern "C" fn power_float(base: f64, exponent: f64) -> f64 {
    base.powf(exponent)
}

/// Rounds to the nearest integer, with halfway values rounded away from zero.
#[unsafe(no_mangle)]
pub extern "C" fn round_float(value: f64) -> f64 {
    value.round()
}

/// Returns the sine of an angle in radians.
#[unsafe(no_mangle)]
pub extern "C" fn sin_float(value: f64) -> f64 {
    value.sin()
}

/// Returns the cosine of an angle in radians.
#[unsafe(no_mangle)]
pub extern "C" fn cos_float(value: f64) -> f64 {
    value.cos()
}

/// Returns the tangent of an angle in radians.
#[unsafe(no_mangle)]
pub extern "C" fn tan_float(value: f64) -> f64 {
    value.tan()
}

/// Returns the inverse sine in radians.
#[unsafe(no_mangle)]
pub extern "C" fn asin_float(value: f64) -> f64 {
    value.asin()
}

/// Returns the inverse cosine in radians.
#[unsafe(no_mangle)]
pub extern "C" fn acos_float(value: f64) -> f64 {
    value.acos()
}

/// Returns the inverse tangent in radians.
#[unsafe(no_mangle)]
pub extern "C" fn atan_float(value: f64) -> f64 {
    value.atan()
}

/// Returns the angle in radians for the point (x, y).
#[unsafe(no_mangle)]
pub extern "C" fn atan2_float(y: f64, x: f64) -> f64 {
    y.atan2(x)
}

/// Returns the natural logarithm.
#[unsafe(no_mangle)]
pub extern "C" fn log_float(value: f64) -> f64 {
    value.ln()
}

/// Returns the base-2 logarithm.
#[unsafe(no_mangle)]
pub extern "C" fn log2_float(value: f64) -> f64 {
    value.log2()
}

/// Returns the base-10 logarithm.
#[unsafe(no_mangle)]
pub extern "C" fn log10_float(value: f64) -> f64 {
    value.log10()
}

/// Returns the nonnegative remainder of integer division.
#[unsafe(no_mangle)]
pub extern "C" fn modulo(left: i64, right: i64) -> i64 {
    left.checked_rem_euclid(right)
        .unwrap_or_else(|| fail("Integer modulo by zero or overflow"))
}
