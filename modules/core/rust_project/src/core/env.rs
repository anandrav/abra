/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at http://mozilla.org/MPL/2.0/. */

pub fn get_args() -> Vec<String> {
    std::env::args_os()
        .skip(1)
        .map(|arg| arg.to_string_lossy().into_owned())
        .collect()
}

pub fn get_var(key: String) -> String {
    std::env::var(key).unwrap_or("".to_string())
}

pub fn set_var(key: String, value: String) {
    // Safety: Abra programs are single-threaded
    unsafe { std::env::set_var(key, value) };
}
