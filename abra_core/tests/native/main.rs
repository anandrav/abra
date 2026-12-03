/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at http://mozilla.org/MPL/2.0/. */

mod helper;

use crate::helper::unwrap_or_panic;
use crate::helper::{expect_exit_code, expect_output};
use abra_core::MockFileProvider;
use abra_core::compile_bytecode;
use abra_core::vm::Runtime;
use abra_core::vm::{RuntimeStatusKind, VmStatus};
use std::collections::HashMap;
use std::path::PathBuf;

#[test]
fn empty() {
    let src = "";
    expect_exit_code(src, 0);
}

#[test]
fn exit1() {
    let src = r#"
exit(1)
"#;
    expect_exit_code(src, 1);
}

#[test]
fn addition() {
    let src = r#"
exit(2 + 2)
"#;
    expect_exit_code(src, 4);
}

#[test]
fn integer_arithmetic() {
    let src = r#"
let a = 17
let b = 5
println(a - b)
println(a * b)
println(a / b)
println(-a / b)
println(a % b)
println((-a) % b)
println(a % -b)
println((-a) % (-b))
println(2 ^ 10)
println(0 ^ 0)
println((-2) ^ 3)
println(square(9))
println(subtract_int(20, 3) * multiply_int(2, 3))

fn square(x: T Num) -> T { x * x }
"#;
    expect_output(src, "12\n85\n3\n-3\n2\n3\n2\n3\n1024\n1\n-8\n81\n102\n");
}

#[test]
fn float_arithmetic() {
    let src = r#"
let a = 7.5
let b = 2.5
println(a - b)
println(a * b)
println(a / b)
println(-a / b)
println(9.0 ^ 0.5)
println(2.0 ^ -3.0)
println((-2.0) ^ 3.0)
println(square(2.5))
println(subtract_float(3.5, 1.0) * multiply_float(2.0, 3.0))

fn square(x: T Num) -> T { x * x }
"#;
    expect_output(src, "5\n18.75\n3\n-3\n3\n0.125\n-8\n6.25\n15\n");
}

#[test]
fn compound_assignment() {
    let src = r#"
update(10, 3)
update(7.5, 2.5)
var value = -17
value %= 5
println(value)
value += value
println(value)

fn update(start: T Num ToString, step: T) {
    var value = start
    value += step
    println(value)
    value -= step
    println(value)
    value *= step
    println(value)
    value /= step
    println(value)
}
"#;
    expect_output(src, "13\n10\n30\n10\n10\n7.5\n18.75\n7.5\n3\n6\n");
}

#[test]
fn compound_assignment_evaluation_order() {
    let src = r#"
var value = 2
value += { print('a'); value = 100; 3 }
println(value)
value *= { print('b'); value = 100; 4 }
println(value)
value -= { print('c'); value = 100; 1 }
println(value)
value /= { print('d'); value = 100; 3 }
println(value)
value %= { print('e'); value = 100; 4 }
println(value)
"#;
    expect_output(src, "a5\nb20\nc19\nd6\ne2\n");
}

#[test]
fn boolean_operators() {
    let src = r#"
println(false and false)
println(false and true)
println(true and false)
println(true and true)
println(false or false)
println(false or true)
println(true or false)
println(true or true)
println(not false)
println(not true)
println(not (true and (false or not false)))
println(both(true, not false))

fn both(left: bool, right: bool) -> bool { left and right }
"#;
    expect_output(
        src,
        "false\nfalse\nfalse\ntrue\nfalse\ntrue\ntrue\ntrue\ntrue\nfalse\nfalse\ntrue\n",
    );
}

#[test]
fn boolean_short_circuit() {
    let src = r#"
println(check('a', false) and check('x', true))
println(check('b', true) or check('x', false))
println(check('c', true) and check('d', false))
println(check('e', false) or check('f', true))
println(check('g', true) and (check('h', false) or check('i', true)))

var flag = false
let skipped_and = false and { flag = true; true }
println(flag)
let skipped_or = true or { flag = true; false }
println(flag)
let evaluated_and = true and { flag = true; true }
println(flag)
let evaluated_or = false or { flag = false; false }
println(flag)

fn check(label: string, value: bool) -> bool {
    print(label)
    value
}
"#;
    expect_output(
        src,
        "afalse\nbtrue\ncdfalse\neftrue\nghitrue\nfalse\nfalse\ntrue\nfalse\n",
    );
}

#[test]
fn comparison_operators() {
    let src = r#"
compare(1, 2)
compare(2, 2)
compare(3, 2)
compare(-2.0, -3.0)
compare(2.5, 2.5)
compare(1.5, 2.5)
compare(0.0 * (-1.0), 0.0)
let nan = (-1.0) ^ 0.5
compare(nan, nan)
compare('a' .. 'b', 'ab')
compare('ab', 'ac')
compare('ac', 'ab')
compare('', '')
compare('', 'a')
compare('a', 'aa')
compare('a\x00b', 'a\x00c')
compare('é', 'z')
compare(false, true)
compare(true, false)
compare(true, true)
compare(false, false)
compare(nil, nil)

fn compare(a: T Equal Ord, b: T) {
    println((a == b) .. ' ' .. (a != b) .. ' ' .. (a < b) .. ' ' .. \
            (a <= b) .. ' ' .. (a > b) .. ' ' .. (a >= b))
}
"#;
    expect_output(
        src,
        concat!(
            "false true true true false false\n",
            "true false false true false true\n",
            "false true false false true true\n",
            "false true false false true true\n",
            "true false false true false true\n",
            "false true true true false false\n",
            "false true true true false false\n",
            "true false false true false true\n",
            "true false false true false true\n",
            "false true true true false false\n",
            "false true false false true true\n",
            "true false false true false true\n",
            "false true true true false false\n",
            "false true true true false false\n",
            "false true true true false false\n",
            "false true false false true true\n",
            "false true true true false false\n",
            "false true false false true true\n",
            "true false false true false true\n",
            "true false false true false true\n",
            "true false false true false true\n",
        ),
    );
}

#[test]
fn comparison_evaluation_order() {
    let src = r#"
println(touch('a') == touch('b'))
println(touch('c') != touch('d'))
println(number('e', 1) < number('f', 2))
println(number('g', 2) >= number('h', 1))

fn touch(label: string) { print(label) }
fn number(label: string, value: int) -> int { print(label); value }
"#;
    expect_output(src, "abtrue\ncdfalse\neftrue\nghtrue\n");
}

#[test]
fn let_statement() {
    let src = r#"
let x = 2;
{
    let x = 1;
}
exit(x)
"#;
    expect_exit_code(src, 2);
}

#[test]
fn var_assignment() {
    let src = r#"
var x = 1
x = 2
exit(x)
"#;
    expect_exit_code(src, 2);
}

#[test]
fn if_else_true() {
    let src = r#"
let x = if true { 2 } else { 9 }
exit(x)
"#;
    expect_exit_code(src, 2);
}

#[test]
fn if_else_false() {
    let src = r#"
let x = if false { 2 } else { 9 }
exit(x)
"#;
    expect_exit_code(src, 9);
}

#[test]
fn if_assignment() {
    let src = r#"
var x = 0
if true {
    x = 2
}
exit(x)
"#;
    expect_exit_code(src, 2);
}

#[test]
fn while_assignment() {
    let src = r#"
var value = 0
while false {
    value = 100
    println('unreachable')
}
while false {}
var sum = 0
while value < 5 {
    value += 1
    let doubled = value * 2
    sum += doubled
    doubled
}
println(value)
println(sum)
while value > 3 { value -= 1 }
println(value)
"#;
    expect_output(src, "5\n30\n3\n");
}

#[test]
fn while_nested_and_shadowing() {
    let src = r#"
var outer = 0
var sum = 0
while outer < 3 {
    var inner = 0
    while inner < outer {
        sum += outer + inner
        inner += 1
    }
    {
        let outer = 100
        sum += outer
    }
    outer += 1
}
println(outer)
println(sum)
"#;
    expect_output(src, "3\n306\n");
}

#[test]
fn while_condition_side_effects() {
    let src = r#"
var checks = 0
while {
    checks += 1
    if checks < 4 { true } else { false }
} {}
println(checks)

var value = 0
while { print(value); value < 3 } {
    value += 1
}
println(value)
"#;
    expect_output(src, "4\n01233\n");
}

#[test]
fn functions_arithmetic() {
    let src = r#"
let x = add(2, 3)
exit(x)

fn add(x, y) {
    x + y
}
"#;
    expect_exit_code(src, 5);
}

#[test]
fn functions_named_args_out_of_order() {
    let src = r#"
exit(choose(y = 9, x = 2, flag = true))

fn choose(flag: bool, x: int, y: int) {
    if flag { x } else { y }
}
"#;
    expect_exit_code(src, 2);
}

#[test]
fn functions_mixed_named_and_default_args() {
    let src = r#"
exit(choose(true, y = 9) + choose(false))

fn choose(flag: bool, x: int = 2, y: int = 3) {
    if flag { x } else { y }
}
"#;
    expect_exit_code(src, 5);
}

#[test]
fn functions_nested_calls_and_parameter_shadowing() {
    let src = r#"
exit(add(twice(2), twice(3)))

fn twice(x) {
    { let x = 99 }
    add(x, x)
}

fn add(x, y) {
    x + y
}
"#;
    expect_exit_code(src, 10);
}

#[test]
fn functions_called_only_from_another_function() {
    let src = r#"
exit(twice(3))

fn twice(x) {
    add(x, x)
}

fn add(x, y) {
    x + y
}
"#;
    expect_exit_code(src, 6);
}

#[test]
fn functions_polymorphic_parameters_and_returns() {
    let src = r#"
let flag = identity(true)
exit(if flag { identity(7) } else { 0 })

fn identity(x: T) -> T { x }
"#;
    expect_exit_code(src, 7);
}

#[test]
fn functions_void_and_no_args() {
    let src = r#"
noop(9)
exit(answer())

fn noop(x: int) { let y = x }
fn answer() { 7 }
"#;
    expect_exit_code(src, 7);
}

#[test]
fn functions_recursive() {
    let src = r#"
exit(recurse(false))

fn recurse(done: bool) -> int {
    if done { 7 } else { recurse(true) }
}
"#;
    expect_exit_code(src, 7);
}

#[test]
fn hello_world() {
    let src = r#"
println('hello world')
"#;
    expect_output(src, "hello world\n");
}
