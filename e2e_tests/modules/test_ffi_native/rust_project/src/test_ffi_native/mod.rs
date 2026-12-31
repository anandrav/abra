/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at http://mozilla.org/MPL/2.0/. */
use crate::ffi::test_ffi_native::*;
use abra_core::foreign_bindings_native::*;

pub fn pass_int(i: AbraInt) -> AbraInt {
    i
}

pub fn pass_float(f: AbraFloat) -> AbraFloat {
    f
}

pub fn pass_bool(b: bool) -> bool {
    b
}

pub fn pass_void(v: ()) {
    v
}

pub fn pass_string(s: AbraString) -> AbraString {
    s
}

pub fn pass_struct(s: MyStruct) -> MyStruct {
    s
}

pub fn pass_enum(s: MyEnum) -> MyEnum {
    s
}

pub fn pass_tuple(t: (bool, AbraInt, String)) -> (bool, AbraInt, String) {
    t
}

pub fn pass_option(o: Option<String>) -> Option<String> {
    o
}

pub fn pass_array(a: Vec<AbraInt>) -> Vec<AbraInt> {
    a
}

pub fn pass_nested_array(a: Vec<Vec<String>>) -> Vec<Vec<String>> {
    a
}

pub fn pass_result_struct(r: Result<MyStruct, MyEnum>) -> Result<MyStruct, MyEnum> {
    r
}

pub fn pass_array_and_option(programs: Vec<String>, stdin: Option<String>) -> String {
    format!("programs={:?} stdin={:?}", programs, stdin)
}
