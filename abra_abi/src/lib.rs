/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at http://mozilla.org/MPL/2.0/. */

use std::alloc::{Layout, alloc};
use std::cmp::Ordering;
use std::io::{self, Write};
use std::{mem, ptr, slice};

#[repr(C)]
pub struct AbraString {
    pub len: u64,
    // this is a header for an immutable string, so UTF-8 content goes after the 'len' field
}

#[repr(C)]
pub struct AbraArray {
    pub len: usize,
    // Popped slots stay allocated so generated code can read the removed element.
    pub data: Vec<u64>,
}
