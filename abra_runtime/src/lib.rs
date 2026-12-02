/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at http://mozilla.org/MPL/2.0/. */

use std::alloc::{Layout, alloc};
use std::io::{self, Write};
use std::{mem, ptr, slice};

/// Native string header, immediately followed by its UTF-8 bytes.
#[repr(C)]
pub struct AbraString {
    len: u64,
}

fn fail(message: &str) -> ! {
    eprintln!("{message}");
    std::process::exit(1)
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
