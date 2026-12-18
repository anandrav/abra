/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at http://mozilla.org/MPL/2.0/. */

// functions used for testing

use abra_core::vm::{AbraFloat, AbraInt, Runtime, Value};
use abra_core::{ErrorSummary, MockFileProvider, compile_to_native};
use std::process::Command;
use utils::tempfile::TempFile;

pub fn unwrap_or_panic<T>(result: Result<T, ErrorSummary>) -> T {
    match result {
        Ok(value) => value,
        Err(e) => {
            panic!("{}", e.to_string_ansi());
        }
    }
}

pub trait ExpectedValue {
    fn check(self, runtime: &mut Runtime, val: Value);
}

impl ExpectedValue for AbraInt {
    fn check(self, runtime: &mut Runtime, val: Value) {
        assert_eq!(val.get_int(runtime.main()), self);
    }
}

impl ExpectedValue for i32 {
    fn check(self, runtime: &mut Runtime, val: Value) {
        assert_eq!(val.get_int(runtime.main()), self as AbraInt);
    }
}

impl ExpectedValue for AbraFloat {
    fn check(self, runtime: &mut Runtime, val: Value) {
        assert_eq!(val.get_float(runtime.main()), self);
    }
}

impl ExpectedValue for f32 {
    fn check(self, runtime: &mut Runtime, val: Value) {
        assert_eq!(val.get_float(runtime.main()), self as AbraFloat);
    }
}

impl ExpectedValue for bool {
    fn check(self, runtime: &mut Runtime, val: Value) {
        assert_eq!(val.get_bool(runtime.main()), self);
    }
}

impl ExpectedValue for &str {
    fn check(self, runtime: &mut Runtime, val: Value) {
        assert_eq!(val.view_string(runtime.main()), self);
    }
}

pub fn expect_exit_code(src: &str, val: u8) {
    let temp = TempFile::new();
    unwrap_or_panic(compile_to_native(
        "main.abra",
        MockFileProvider::single_file(src),
        &temp.path,
        false,
    ));
    let status = match Command::new(&temp.path).status() {
        Ok(status) => status,
        Err(e) => panic!("{}", e.to_string()),
    };
    let code = match status.code() {
        Some(code) => code,
        None => panic!("no exit code from Abra program"),
    };
    assert_eq!(code, val as i32);
}

pub fn expect_output(src: &str, output: &str) {
    expect_output_streams(src, output, "");
}

/// Checks both output streams of a successful native program.
pub fn expect_output_streams(src: &str, stdout: &str, stderr: &str) {
    let temp = TempFile::new();
    unwrap_or_panic(compile_to_native(
        "main.abra",
        MockFileProvider::single_file(src),
        &temp.path,
        false,
    ));
    let result = Command::new(&temp.path)
        .output()
        .expect("failed to run Abra program");
    assert!(
        result.status.success(),
        "Abra program failed with {}: {}",
        result.status,
        String::from_utf8_lossy(&result.stderr),
    );
    let actual_stdout = String::from_utf8(result.stdout).expect("stdout is not valid UTF-8");
    let actual_stderr = String::from_utf8(result.stderr).expect("stderr is not valid UTF-8");
    assert_eq!(actual_stdout, stdout);
    assert_eq!(actual_stderr, stderr);
}

pub fn expect_error(src: &str, error: &str) {
    let temp = TempFile::new();
    unwrap_or_panic(compile_to_native(
        "main.abra",
        MockFileProvider::single_file(src),
        &temp.path,
        false,
    ));
    let result = Command::new(&temp.path)
        .output()
        .expect("failed to run Abra program");
    assert_eq!(result.status.code(), Some(1));
    assert_eq!(String::from_utf8(result.stderr).unwrap(), error);
}

// pub fn should_fail(src: &str) {
//     compile_bytecode("main.abra", MockFileProvider::single_file(src)).unwrap_err();
// }
