/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at http://mozilla.org/MPL/2.0/. */

mod helper;

use crate::helper::unwrap_or_panic;
use crate::helper::{expect_error, expect_exit_code, expect_output, expect_output_streams};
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
fn assert_failure() {
    let src = r#"
assert(true, 'must succeed')
assert(false, 'native panic')
exit(0)
"#;
    expect_error(src, "panic: `assertion failed: native panic`\n");
}

#[test]
fn stderr_output() {
    let src = r#"
println('stdout')
eprint('error: ')
eprintln('details')
"#;
    expect_output_streams(src, "stdout\n", "error: details\n");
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
fn integer_arithmetic_boundaries() {
    let src = r#"
let max = 9223372036854775807
let min = -9223372036854775808
assert(max + min == -1, 'addition within bounds')
assert(min - min == 0, 'subtraction within bounds')
assert(min * 1 == min, 'multiplication within bounds')
assert(min / 1 == min, 'division within bounds')
assert(17 / -5 == -3, 'division truncates toward zero')
assert(-17 / -5 == 3, 'division with negative operands')
"#;
    expect_exit_code(src, 0);
}

#[test]
fn integer_arithmetic_overflow() {
    for src in [
        "9223372036854775807 + 1",
        "-9223372036854775808 + -1",
        "9223372036854775807 - -1",
        "-9223372036854775808 - 1",
        "9223372036854775807 * 2",
        "-9223372036854775808 * -1",
        "-9223372036854775808 * 2",
    ] {
        expect_error(src, "error: integer overflow/underflow\n");
    }
}

#[test]
fn division_errors() {
    for src in ["1 / 0", "-9223372036854775808 / -1"] {
        expect_error(src, "Integer division by zero or overflow\n");
    }
    for src in ["1.0 / 0.0", "1.0 / -0.0", "0.0 / 0.0"] {
        expect_error(src, "Float division by zero\n");
    }
}

#[test]
fn integer_negation_overflow() {
    let src = r#"
let min = -9223372036854775808
-min
"#;
    expect_error(src, "error: integer overflow/underflow\n");
}

#[test]
fn bit_xor() {
    expect_output("println(bit_xor(10, 12))", "6\n");
    expect_output(
        "println(bit_xor(-1, 9223372036854775807))",
        "-9223372036854775808\n",
    );
}

#[test]
fn wrapping_add() {
    expect_output(
        "println(wrapping_add(9223372036854775807, 1))",
        "-9223372036854775808\n",
    );
    expect_output(
        "println(wrapping_add(-9223372036854775808, -1))",
        "9223372036854775807\n",
    );
}

#[test]
fn wrapping_mul() {
    expect_output("println(wrapping_mul(9223372036854775807, 2))", "-2\n");
    expect_output(
        "println(wrapping_mul(-9223372036854775808, -1))",
        "-9223372036854775808\n",
    );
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
fn numeric_conversions() {
    let src = r#"
println((42).to_float())
println(float_from_int(-42))
println(float_from_int(9007199254740993) == 9007199254740992.0)
println(3.9.to_int())
println(int_from_float(-3.9))
println(int_from_float(0.0))
println(int_from_float(0.75))
println(int_from_float(sqrt(-1.0)))
println(int_from_float(10.0 ^ 100.0))
println(int_from_float(-(10.0 ^ 100.0)))
println(int_from_float(10.0 ^ 1000.0))
println(int_from_float(-(10.0 ^ 1000.0)))
println(int_from_float(9223372036854774784.0))
println(int_from_float(-9223372036854775808.0))
"#;
    expect_output(
        src,
        concat!(
            "42\n-42\ntrue\n3\n-3\n0\n0\n0\n",
            "9223372036854775807\n-9223372036854775808\n",
            "9223372036854775807\n-9223372036854775808\n",
            "9223372036854774784\n-9223372036854775808\n",
        ),
    );
}

#[test]
fn float_math() {
    let src = r#"
println(1.25.ceil())
println(floor(-1.25))
println(ceil(-0.25))
println(round(2.5))
println((-2.5).round())
println(round(0.499))
println(round(-0.25))
println(9.0.sqrt())
println(sqrt(-1.0))
println(near(sin(0.5), 0.479425538604203))
println(near(cos(0.5), 0.8775825618903728))
println(near(tan(0.5), 0.5463024898437905))
println(near(asin(0.5), 0.5235987755982989))
println(near(acos(0.5), 1.0471975511965979))
println(near(atan(0.5), 0.4636476090008061))
println(near(atan2(-1.0, 2.0), -0.4636476090008061))
println(near(log(2.0), 0.6931471805599453))
println(log2(8.0))
println(log10(100.0))
println(log(0.0))
println(log(-1.0))
println(asin(2.0))
println(acos(2.0))

fn near(actual: float, expected: float) -> bool {
    actual > expected - 0.000000000001 and actual < expected + 0.000000000001
}
"#;
    expect_output(
        src,
        concat!(
            "2\n-2\n-0\n3\n-3\n0\n-0\n3\nNaN\n",
            "true\ntrue\ntrue\ntrue\ntrue\ntrue\ntrue\ntrue\n",
            "3\n2\n-inf\nNaN\nNaN\nNaN\n",
        ),
    );
}

#[test]
fn string_bytes() {
    let src = r#"
println(string_count_bytes(''))
let text = 'A\x00é' .. '!'
println(string_count_bytes(text))
var index = 0
while index < string_count_bytes(text) {
    println(string_nth_byte(text, index))
    index += 1
}
println(string_nth_byte({ print('s'); 'ab' }, { print('i'); 1 }))
"#;
    expect_output(src, "0\n5\n65\n0\n195\n169\n33\nsi98\n");
}

#[test]
fn string_byte_out_of_bounds() {
    for (src, error) in [
        (
            "string_nth_byte('abc', -1)",
            "String byte index -1 is out of bounds for 3 bytes\n",
        ),
        (
            "string_nth_byte('abc', 3)",
            "String byte index 3 is out of bounds for 3 bytes\n",
        ),
        (
            "string_nth_byte('', 0)",
            "String byte index 0 is out of bounds for 0 bytes\n",
        ),
    ] {
        expect_error(src, error);
    }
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
fn if_else_with_exit_branch() {
    let src = r#"
let value = if false { exit(1) } else { 9 }
println(value)
"#;
    expect_output(src, "9\n");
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
fn void_assignment() {
    let src = r#"
var value = nil
value = nil
value = println('assigned')
println(value)
"#;
    expect_output(src, "assigned\nnil\n");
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
fn while_break_and_continue() {
    let src = r#"
var value = 0
var sum = 0
while value < 6 {
    value += 1
    if value % 2 == 0 { continue }
    if value == 5 { break }
    sum += value
}
println(value)
println(sum)
while value < 10 {
    value += 1
    if value < 8 { continue } else { break }
    println('unreachable')
}
println(value)
"#;
    expect_output(src, "5\n4\n8\n");
}

#[test]
fn while_nested_break_and_continue() {
    let src = r#"
var outer = 0
var sum = 0
while outer < 3 {
    outer += 1
    var inner = 0
    while inner < 5 {
        inner += 1
        if inner == 1 { continue }
        if inner == 3 { break }
        sum += outer * 10 + inner
    }
    println(inner)
    sum += 100
    if outer < 3 { continue } else { break }
}
println(outer)
println(sum)
"#;
    expect_output(src, "3\n3\n3\n3\n366\n");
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
fn for_iteration_and_patterns() {
    let src = r#"
var sum = 0
for i in 5 { sum += i }
println(sum)
for i in range(-2, 2) { println(i) }
for _ in 0 { panic('empty integer') }
let empty: array<int> = []
for _ in empty { panic('empty array') }
for (n, (unit, flag)) in [(1, (nil, true))] {
    println((n, unit, flag))
}
type Pair<T> = { value: T, unit: void }
for Pair(unit = _, value = value) in [Pair(7, nil)] {
    println(value)
}
"#;
    expect_output(src, "10\n-2\n-1\n0\n1\n(1, nil, true)\n7\n");
}

#[test]
fn for_custom_generic_iterable() {
    let src = r#"
type Repeated<T> = { value: T, remaining: int, calls: int = 0 }
implement Iterable for Repeated<T> {
    fn make_iterator(self) -> Repeated<T> { print('make '); self }
}
implement Iterator for Repeated<T> {
    fn next(self) -> option<T> {
        self.calls += 1
        if self.remaining == 0 { .none } else {
            self.remaining -= 1
            .some(self.value)
        }
    }
}
fn consume(xs: Repeated<T>) {
    var count = 0
    for _ in xs { count += 1 }
    count
}
let xs = Repeated((3, true), 2)
println(consume(xs))
println(xs.calls)
"#;
    expect_output(src, "make 2\n3\n");
}

#[test]
fn for_control_flow() {
    let src = r#"
var sum = 0
for i in 3 {
    if i == 1 { continue }
    for j in 4 {
        if j == 2 { break }
        sum += j
    }
}
println(sum)
fn find(stop: int) {
    for i in 5 {
        if i == stop { return i }
    }
    -1
}
fn early_iterable() {
    for _ in { return 7; 3 } { panic('unreachable') }
    0
}
println(find(3))
println(find(9))
println(early_iterable())
"#;
    expect_output(src, "2\n3\n-1\n7\n");
}

#[test]
fn match_literals_and_arm_order() {
    let src = r#"
fn classify(n: int) {
    match n {
        7 -> 'seven'
        1 | 2 -> 'small'
        value -> 'other ' .. value
    }
}
for n in [7, 1, 2, -7] { println(classify(n)) }
var calls = 0
println(match { calls += 1; (1.5, true, 'hello', nil) } {
    (0.0, _, _, _) -> panic('unselected arm')
    (_, false, _, _) -> panic('unselected arm')
    (_, _, 'other', _) -> panic('unselected arm')
    (1.5, true, 'hello', nil) -> 'matched'
    _ -> 'fallback'
})
println(calls)
println(match (2.0, false, 'goodbye', nil) {
    (1.5, true, 'hello', nil) -> 'wrong'
    _ -> 'fallback'
})
"#;
    expect_output(src, "seven\nsmall\nsmall\nother -7\nmatched\n1\nfallback\n");
}

#[test]
fn match_nested_and_alternative_bindings() {
    let src = r#"
type Event<T> = Data(payload: T, unit: void, count: int) | Empty
type Box<T> = { value: T }
fn describe(box: Box<option<Event<T ToString>>>) {
    match box {
        Box(value = .some(.Data(count = 0, payload = _, unit = nil))) -> 'zero'
        Box(value = .some(.Data(unit = _, payload = value, count = n))) -> value .. ':' .. n
        Box(.some(.Empty)) | Box(.none) -> 'empty'
    }
}
println(describe(Box(option.some(Event.Data((2.5, true), nil, 3)))))
println(describe(Box(option.some(Event.Data(9, nil, 0)))))
let empty: Box<option<Event<int>>> = Box(option.some(Event.Empty))
let none: Box<option<Event<int>>> = Box(option.none)
println(describe(empty))
println(describe(none))
type Pair = Left(int, int) | Right(int, int)
fn swap(value: Pair) {
    match value { .Left(x, y) | .Right(y, x) -> (x, y) }
}
println(swap(.Left(3, 7)))
println(swap(.Right(3, 7)))
println(match ((0, 7), false) {
    ((x, 0) | (0, x), true) -> x + 100
    ((0, x) | (x, 0), false) -> x
    _ -> -1
})
println(option.some((9, nil)).unwrap())
"#;
    expect_output(
        src,
        "(2.5, true):3\nzero\nempty\nempty\n(3, 7)\n(7, 3)\n7\n(9, nil)\n",
    );
}

#[test]
fn match_control_flow() {
    let src = r#"
fn choose(flag: bool) {
    match flag {
        true -> return (7, nil)
        false -> (9, nil)
    }
}
fn all_return(flag: bool) {
    match flag { true -> return 1, false -> return 2 }
}
fn early() {
    match { return 3; true } { true -> 0, false -> 1 }
}
println(choose(true))
println(choose(false))
println(all_return(true))
println(all_return(false))
println(early())
var total = 0
for n in 5 {
    match n {
        0 -> continue
        3 -> break
        n -> total += n
    }
}
println(total)
println(match true { true -> nil, false -> nil })
println(match nil { nil -> (nil, nil) })
"#;
    expect_output(src, "(7, nil)\n(9, nil)\n1\n2\n3\n3\nnil\n(nil, nil)\n");
}

#[test]
fn unwrap_values_and_custom_implementation() {
    let src = r#"
fn extract(value: option<T>) { value! }
println(option.some(7)!)
let ok: result<(int, bool), string> = .ok((9, true))
println(ok!)
println(extract(option.some((1, nil))))
println(option.some(nil)!)
type Box<T> = { value: T }
implement Unwrap for Box<T> {
    fn unwrap(self) -> T { self.value }
}
println(Box('custom')!)
var calls = 0
println({ calls += 1; option.some(5) }!)
println(calls)
"#;
    expect_output(src, "7\n(9, true)\n(1, nil)\nnil\ncustom\n5\n1\n");
}

#[test]
fn unwrap_failures() {
    expect_error(
        "let value: option<int> = .none\nvalue!",
        "panic: `cannot unwrap option.none`\n",
    );
    expect_error(
        "let value: result<int, int> = .err(42)\nvalue!",
        "panic: `cannot unwrap result.err: 42`\n",
    );
}

#[test]
fn try_option_and_result() {
    let src = r#"
fn option_value(value: option<int>) -> option<int> {
    let n = { print('eval '); value }?
    print('continued ')
    .some(n + 1)
}
println(option_value(.some(4)))
println(option_value(.none))
fn result_value(value: result<(int, void), string>) -> result<int, string> {
    let (n, _) = value?
    .ok(n + 1)
}
println(result_value(.ok((4, nil))))
println(result_value(.err('bad')))
fn nested(value: option<option<T>>) -> option<T> {
    .some((value?)?)
}
println(nested(option.some(option.some((7, true)))))
let inner_none: option<option<int>> = option.some(option.none)
println(nested(inner_none))
let outer_none: option<option<int>> = option.none
println(nested(outer_none))
fn unit(value: option<void>) -> option<void> {
    value?
    .some(nil)
}
println(unit(.some(nil)))
println(unit(.none))
"#;
    expect_output(
        src,
        "eval continued some(5)\neval none\nok(5)\nerr(bad)\nsome((7, true))\nnone\nnone\nsome(nil)\nnone\n",
    );
}

#[test]
fn try_custom_residual_conversion() {
    let src = r#"
type Step<T> = Value(T) | Stop((int, string))
implement Try for Step<T> {
    fn branch(self) -> ControlFlow<(int, string), T> {
        print('branch ')
        match self {
            .Value(value) -> .Continue(value)
            .Stop(error) -> .Break(error)
        }
    }
    fn from_residual(error: (int, string)) -> Step<T> {
        print('residual ')
        let (code, message) = error
        .Stop((code + 1, message .. '!'))
    }
}
fn convert(value: Step<int>) -> Step<(int, bool)> {
    .Value((value?, { print('tail '); true }))
}
match convert(.Value(4)) {
    .Value(value) -> println(value)
    .Stop(_) -> panic('unexpected failure')
}
match convert(.Stop((7, 'bad'))) {
    .Value(_) -> panic('unexpected success')
    .Stop(error) -> println(error)
}
"#;
    expect_output(src, "branch tail (4, true)\nbranch residual (8, bad!)\n");
}

#[test]
fn function_values() {
    let src = r#"
fn add_one(x: int) { x + 1 }
fn apply(f: int -> int, x: int) { f(x) }
fn choose(flag: bool) -> int -> int {
    if flag { add_one } else { x -> x * 2 }
}
let offset = 3
let functions = [add_one, x -> x + offset, x -> x * 2]
for f in functions { println(apply(f, 5)) }
var f = add_one
f = x -> x * 3
println(f(4))
println(choose(true)(7))
println(choose(false)(7))
type Holder = { f: int -> int }
let field = Holder(add_one).f
println(field(8))
let stringify: int -> string = ToString.str
println(stringify(42))
let subtract = subtract_int
println(subtract(9, 4))
let push: (array<int>, int) -> void = array.push
let values = [1]
push(values, 2)
println(values)
let sortable = [3, 1, 2]
sortable.sort_by_key(x -> -x)
println(sortable)
let die = panic
let value: int = if false { die('unreachable') } else { 9 }
println(value)
"#;
    expect_output(
        src,
        "6\n8\n10\n12\n8\n14\n9\n42\n5\n[ 1, 2 ]\n[ 3, 2, 1 ]\n9\n",
    );
}

#[test]
fn closures_capture_values() {
    let src = r#"
fn make(base: int) -> int -> int { x -> x + base }
let add = make(7)
println(add(3))
var n = 1
let read = (x: int) -> n + x
n = 10
println(read(0))
let increment = (x: int) -> { n += x; n }
println(increment(1))
println(increment(1))
println(n)
let values = [1]
let append = (x: int) -> values.push(x)
append(2)
println(values)
let selected: option<int> = .some(5)
let select = (x: int) -> match selected { .some(n) -> n + x, .none -> 0 }
println(select(2))
var assigned = 0
let assign = (x: int) -> { assigned = x }
assign(9)
println(assigned)
"#;
    expect_output(src, "10\n1\n11\n11\n10\n[ 1, 2 ]\n7\n0\n");
}

#[test]
fn closures_nested_and_generic() {
    let src = r#"
fn label(value: T ToString) -> int -> string {
    (n: int) -> value .. ':' .. n
}
let number = label(7)
let word = label('hi')
println(number(2))
println(word(3))
fn nested(value: int) -> int -> int -> int {
    (x: int) -> (y: int) -> value + x + y
}
let add = nested(10)(2)
println(add(3))
let outside = 9
let outer = (x: int) -> {
    let local = x + 1
    (y: int) -> local + y + outside
}
println(outer(2)(3))
fn compose(f: int -> int, g: int -> int) -> int -> int {
    x -> f(g(x))
}
let combined = compose(x -> x + 1, x -> x * 2)
println(combined(4))
"#;
    expect_output(src, "7:2\nhi:3\n15\n15\n9\n");
}

#[test]
fn closures_calling_convention() {
    let src = r#"
fn make_pair(base: (int, float)) -> (void, int, void) -> (int, float) {
    (a: void, x: int, b: void) -> {
        let (n, f) = base
        (n + x, f)
    }
}
fn call_pair(f: (void, int, void) -> (int, float)) { f(nil, 2, nil) }
println(call_pair(make_pair((10, 2.5))))
fn make_void(unit: void) -> int -> void { (x: int) -> unit }
let unit = make_void(nil)
println(unit(1))
let early = (x: int) -> { if x > 0 { return x }; 0 }
println(early(7))
println(early(0))
fn factory() -> int -> int { print('callee '); x -> x }
println(factory()({ print('arg '); 5 }))
"#;
    expect_output(src, "(12, 2.5)\nnil\n7\n0\narg callee 5\n");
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
fn functions_argument_evaluation_order() {
    let src = r#"
println(twice(touch('a', 3)))
println(first(touch('b', 7), touch('c', 9)))
println(nested(touch('d', 5)))

fn twice(x: int) -> int { x + x }
fn first(x: int, unused: int) -> int { x }
fn nested(x: int) -> int { twice(x) }
fn touch(label: string, value: int) -> int { print(label); value }
"#;
    expect_output(src, "a6\nbc7\nd10\n");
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
fn functions_mutually_recursive() {
    let src = r#"
println(even(20))
println(even(21))

fn even(n: int) -> bool { if n == 0 { true } else { odd(n - 1) } }
fn odd(n: int) -> bool { if n == 0 { false } else { even(n - 1) } }
"#;
    expect_output(src, "true\nfalse\n");
}

#[test]
fn explicit_return() {
    let src = r#"
println(identity(7))
empty()
void_value()
return println('unreachable')
println('unreachable')

fn identity(value: T) -> T {
    return value
    print('unreachable')
    value
}
fn empty() {
    return
    println('unreachable')
}
fn void_value() { return println('done') }
"#;
    expect_output(src, "7\ndone\n");
}

#[test]
fn return_from_branches() {
    let src = r#"
println(guard(true))
println(guard(false))
println(choose(true))
println(choose(false))
println(other(true))
println(other(false))
println(both(true))
println(both(false))
println(short_circuit(false))
println(short_circuit(true))

fn guard(flag: bool) -> int {
    if flag { return 1 }
    2
}
fn choose(flag: bool) -> int {
    let value = if flag { return 7 } else { 9 }
    value
}
fn other(flag: bool) -> int {
    if flag { 11 } else { return 13 }
}
fn both(flag: bool) -> int {
    if flag { return 15 } else { return 17 }
}
fn short_circuit(flag: bool) -> bool {
    flag and { return true }
}
"#;
    expect_output(src, "1\n2\n7\n9\n11\n13\n15\n17\nfalse\ntrue\n");
}

#[test]
fn return_from_loops() {
    let src = r#"
println(find(2))
println(find(8))
println(first())
println(condition())

fn find(stop: int) -> int {
    var value = 0
    while value < 4 {
        if value == stop { return value }
        value += 1
    }
    -1
}
fn first() -> int {
    while true { return 7 }
    0
}
fn condition() -> int {
    while { return 9 } { println('unreachable') }
    0
}
"#;
    expect_output(src, "2\n-1\n7\n9\n");
}

#[test]
fn return_from_nested_expressions() {
    let src = r#"
println(assign(true))
println(assign(false))
println(intrinsic())

fn assign(flag: bool) -> int {
    var value = 0
    value = if flag { return 5 } else { 20 }
    add({ print('a'); 1 }, { return value }, { print('unreachable'); 3 })
}
fn add(a: int, b: int, c: int) -> int { a + b + c }
fn intrinsic() -> int {
    int_from_float({ return 3 })
}
"#;
    expect_output(src, "5\na20\n3\n");
}

#[test]
fn tuple_destructuring() {
    let src = r#"
let value = (7, (true, 1.5), 'hello', nil)
let (a, (b, c), d, e) = value
println(a)
println(b)
println(c)
println(d)
println(e)
let (_, (_, f), _, _) = value
println(f)
let (_, last) = ((1, (2, 3)), 4)
println(last)
let (nil, x) = (nil, 5)
println(x)
"#;
    expect_output(src, "7\ntrue\n1.5\nhello\nnil\n1.5\n4\n5\n");
}

#[test]
fn tuple_functions() {
    let src = r#"
println(choose(true, identity((7, 'hello')), 2.5))
println(choose(false, (9, 'goodbye'), 3.5))
let ((a, b), (c, (d, e))) = pair(identity((1, 2)), (3, (4, 5)))
println(a + b + c + d + e)
println(recurse(3))

fn identity(value: T) -> T { value }
fn pair(left: T, right: U) -> (T, U) { (left, right) }
fn choose(flag: bool, value: (int, string), number: float) -> (int, (string, float, bool)) {
    let (n, text) = value
    if flag { (n, (text, number, flag)) } else { (n + 1, (text, number, flag)) }
}
fn recurse(n: int) -> (int, string) {
    if n == 0 { return (7, 'done') }
    recurse(n - 1)
}
"#;
    expect_output(
        src,
        "(7, (hello, 2.5, true))\n(10, (goodbye, 3.5, false))\n15\n(7, done)\n",
    );
}

#[test]
fn tuple_parameter_ranges_with_void() {
    let src = r#"
println(combine(print('a'), (7, print('b')), print('c'), (true, ('hello', 2.5)), print('d')))

fn combine(before: void, left: (int, void), middle: void,
           right: (bool, (string, float)), after: void) -> (int, (bool, string, float)) {
    let (number, _) = left
    let (flag, (text, decimal)) = right
    (number, (flag, text, decimal))
}
"#;
    expect_output(src, "abcd(7, (true, hello, 2.5))\n");
}

#[test]
fn tuple_zero_and_one_components() {
    let src = r#"
let empty = identity((nil, (nil, nil)))
let (a, (b, c)) = empty
println(a)
println(b)
println(c)
let one = identity((nil, 42, nil))
let (_, n, _) = one
println(n)
println(identity((nil, false)))
var zero = (nil, nil)
zero = if false { (print('bad'), nil) } else { (print('z'), nil) }
println(zero)

fn identity(value: T) -> T { value }
"#;
    expect_output(src, "nil\nnil\nnil\n42\n(nil, false)\nz(nil, nil)\n");
}

#[test]
fn tuple_assignment_and_loops() {
    let src = r#"
var value = (0, true)
let saved = value
var count = 0
while count < 4 {
    count += 1
    if count == 2 { continue }
    let (n, flag) = value
    value = if flag { (n + 1, false) } else { (n + 2, true) }
    if count == 4 { break }
}
println(value)
println(saved)
var other = value
value = (99, true)
other = other
println(other)
println(value)
"#;
    expect_output(src, "(4, false)\n(0, true)\n(4, false)\n(99, true)\n");
}

#[test]
fn tuple_evaluation_order_and_returns() {
    let src = r#"
let _ = (print('a'), { print('b'); 2 }, (print('c'), print('d')))
println('!')
println(make(true))
println(make(false))
println(guard(true))
println(guard(false))

fn make(early: bool) -> (int, int) {
    let _ = ({ print('x'); 1 }, {
        if early { return (7, 8) }
        print('y')
        2
    }, { print('z'); 3 })
    (9, 10)
}
fn guard(flag: bool) -> (int, int) {
    let value = if flag { (1, 2) } else { return (3, 4) }
    if flag { return value } else { return (5, 6) }
}
"#;
    expect_output(src, "abcd!\nx(7, 8)\nxyz(9, 10)\n(1, 2)\n(3, 4)\n");
}

#[test]
fn tuple_large_function_result() {
    let src = r#"
let (a, b, c, d, e, f, g, h, i, j) = identity((1, 2, 3, 4, 5, 6, 7, 8, 9, 10))
println(a + b + c + d + e + f + g + h + i + j)

fn identity(value: T) -> T { value }
"#;
    expect_output(src, "55\n");
}

#[test]
fn tuple_interfaces_and_diverging_branch() {
    let src = r#"
let value = if true { (1, 'x') } else { panic('unreachable') }
println(value)
println(value == (1, 'x'))
println(value != (1, 'y'))
println((1, 2) < (2, 3))
let other = if false { exit(1) } else { (false, 2.5) }
println(other)
"#;
    expect_output(src, "(1, x)\ntrue\ntrue\ntrue\n(false, 2.5)\n");
}

#[test]
fn struct_fields_and_aliases() {
    let src = r#"
type Record = { unit: void, count: int, ratio: float, enabled: bool, name: string }
type Outer = { record: Record }
var record = Record(nil, 7, 1.5, true, 'hello')
let alias = record
let outer = Outer(record)
println((record.unit, (record.count, record.ratio), record.enabled, record.name))
outer.record.count += 3
record.ratio = 2.5
record.enabled = false
record.name = 'goodbye' .. '!'
record.unit = nil
println((alias.count, alias.ratio, alias.enabled, alias.name))
record = Record(nil, 42, 0.0, true, 'new')
println(alias.count)
outer.record = record
outer.record.count = 43
println(record.count)
"#;
    expect_output(
        src,
        "(nil, (7, 1.5), true, hello)\n(10, 2.5, false, goodbye!)\n10\n43\n",
    );
}

#[test]
fn struct_defaults_and_named_fields() {
    let src = r#"
type Cell = { value: int }
type Record = { name: string, count: int = 5, cell: Cell = Cell(0) }
let a = Record('a')
let b = Record(cell = Cell(2), name = 'b', count = 9)
let c = Record('c')
a.cell.value = 1
println((a.name, a.count, a.cell.value))
println((b.name, b.count, b.cell.value))
println(c.cell.value)
"#;
    expect_output(src, "(a, 5, 1)\n(b, 9, 2)\n0\n");
}

#[test]
fn struct_generics_functions_and_methods() {
    let src = r#"
type Box<T> = { before: bool, value: T, after: string }
extend Box<T> {
    fn get(self) -> T { self.value }
    fn replace(self, value: T) { self.value = value }
}
implement ToString for Box<T ToString> {
    fn str(self) -> string { 'Box(' .. self.value .. ')' }
}
fn unpack(box: Box<T>) -> T {
    let Box(_, value, _) = box
    value
}
fn make(n: int) -> (Box<int>, int) {
    if n == 0 { return (Box(true, 0, 'integer'), 7) }
    let (box, number) = make(n - 1)
    box.value += 1
    (box, number)
}
let (integer, number) = make(3)
let tuple = Box(false, (2.5, (true, 'hello')), 'tuple')
let unit = Box(true, (nil, nil), 'unit')
tuple.replace((3.5, (false, 'goodbye')))
unit.replace((nil, nil))
println((integer, number))
println(unpack(tuple))
println((unit.get(), unit.after))
println(tuple.after)
let nested = Box(false, integer, 'nested')
nested.value.replace(9)
println(integer)
"#;
    expect_output(
        src,
        "(Box(3), 7)\n(3.5, (false, goodbye))\n((nil, nil), unit)\ntuple\nBox(9)\n",
    );
}

#[test]
fn struct_destructuring_and_empty_storage() {
    let src = r#"
type Empty = {}
type Box<T> = { value: T, unit: void, flag: bool }
let Empty() = Empty()
let box = Box((7, 'hello'), nil, true)
let Box((number, text), nil, flag) = box
println((number, text, flag))
let Box(flag = enabled, value = (_, name), unit = _) = box
println((enabled, name))
let Box(Box(value, _, _), _, _) = Box(box, nil, false)
println(value)
let Box(unit, _, _) = Box(nil, nil, true)
println(unit)
"#;
    expect_output(src, "(7, hello, true)\n(true, hello)\n(7, hello)\nnil\n");
}

#[test]
fn struct_control_flow_and_evaluation() {
    let src = r#"
type Pair = { first: int, second: int }
fn build(early: bool) -> Pair {
    Pair({ print('a'); 1 }, { if early { return Pair(7, 8) }; print('b'); 2 })
}
fn receiver(pair: Pair) -> Pair { print('r'); pair }
let pair = if true { build(true) } else { panic('unreachable') }
println(pair.first)
println(build(false).second)
receiver(pair).first = { print('v'); 3 }
println(pair.first)
receiver(pair).first += { print('v'); 4 }
println(pair.first)
var index = 0
while index < 3 {
    pair.first += index
    index += 1
}
println(pair.first)
"#;
    expect_output(src, "a7\nab2\nvr3\nrvr7\n10\n");
}

#[test]
fn enum_constructors() {
    let src = r#"
type Event =
    | Empty
    | Data(number: int = 1, label: string = 'default', enabled: bool = true)
    | Values(int, void, (bool, float), string)
    | Unit(void)
fn number(label: string, value: int) -> int { print(label); value }
let _ = Event.Empty
let _: Event = .Empty
let _ = Event.Data()
let _: Event = .Data(label = { print('l'); 'override' }, number = number('v', 2))
let _ = Event.Values(number('i', 3), print('u'), ({ print('b'); true }, { print('f'); 2.5 }), 'text')
let _: Event = .Unit(print('z'))
println('!')
"#;
    expect_output(src, "vliubfz!\n");
}

#[test]
fn enum_functions_and_aggregate_storage() {
    let src = r#"
type Choice<T> = Empty | Value(T) | Nested(Choice<T>)
type Holder<T> = { value: Choice<T> }
fn identity(value: T) -> T { value }
fn wrap(value: T) -> Choice<T> { .Value(value) }
fn make(n: int) -> Choice<int> {
    if n == 0 { return .Empty }
    .Nested(make(n - 1))
}
extend Choice<T> {
    fn nested(self) -> Choice<T> { .Nested(self) }
}
let integer = wrap(7)
let tuple = wrap((true, 2.5, 'hello'))
let unit = wrap((nil, nil))
let holder = Holder(integer)
holder.value = make(3).nested()
var choice = if true { identity(holder.value) } else { .Empty }
choice = wrap(9)
let _ = identity((choice, tuple, unit))
let _: option<Choice<int>> = .some(identity(integer))
let _: result<Choice<int>, string> = .err('error')
let _ = wrap(Holder(wrap('nested struct')))
println('constructed')
"#;
    expect_output(src, "constructed\n");
}

#[test]
fn array_scalars_and_growth() {
    let src = r#"
let values: array<int> = []
let alias = values
var index = 0
while index < 80 {
    values.push(index)
    index += 1
}
alias[0] = 9
values[1] += 10
println((values.len(), alias[0], values[1], values.pop()))
println(alias.len())
array_set(values, 2, 99)
println(array_get(values, 2))
let numbers = [1.5]
numbers.push(2.5)
numbers[0] = 3.5
println(numbers.pop() + numbers[0])
let flags = [true, false]
flags[1] = true
println(flags)
let words = ['a']
words.push('b')
println(words)
"#;
    expect_output(
        src,
        "(80, 9, 11, 79)\n79\n99\n6\n[ true, true ]\n[ a, b ]\n",
    );
}

#[test]
fn array_nested_and_void_elements() {
    let src = r#"
fn append_pop(values: array<T>, value: T) -> T { values.push(value); values.pop() }
let tuples = [(1, (true, 2.5))]
println(append_pop(tuples, (9, (false, 3.5))))
tuples[0] = (7, (true, 4.5))
println(tuples[0])
let singles = [(nil, 1, nil)]
println(append_pop(singles, (nil, 2, nil)))
type Cell = { value: int }
let cell = Cell(1)
let cells = [cell]
cells.push(cell)
cells[1].value = 9
println(cell.value)
println(cells.pop().value)
let rows = [[1], [2, 3]]
rows[0].push(4)
rows[1][0] = 5
println(rows)
let empty: array<void> = []
empty.push(print('p'))
println(empty.pop())
println(empty.len())
empty.push(nil)
println(empty[0])
let units = [(nil, nil)]
println(append_pop(units, (nil, nil)))
units[0] = (nil, nil)
println(units.len())
"#;
    expect_output(
        src,
        "(9, (false, 3.5))\n(7, (true, 4.5))\n(nil, 2, nil)\n9\n9\n[ [ 1, 4 ], [ 5, 3 ] ]\npnil\n0\nnil\n(nil, nil)\n1\n",
    );
}

#[test]
fn array_evaluation_order() {
    let src = r#"
fn receiver(values: array<int>) -> array<int> { print('a'); values }
fn index() -> int { print('i'); 0 }
let values = [1]
receiver(values)[index()] = {
    print('v')
    var count = 0
    while count < 80 { values.push(count); count += 1 }
    3
}
println(values[0])
receiver(values)[index()] += { print('v'); 2 }
println(values[0])
values.push({ values.push(7); 8 })
println((values.pop(), values.pop()))
let other = [1]
other[1] = { other.push(2); 3 }
println(other)
fn early() -> array<int> { [1, { return [9] }, 3] }
println(early())
"#;
    expect_output(src, "aiv3\naiaiv5\n(8, 7)\n[ 1, 3 ]\n[ 9 ]\n");
}

#[test]
fn array_errors() {
    for (src, error) in [
        (
            "[1][-1]",
            "error: array index -1 out of bounds for length 1\n",
        ),
        (
            "[1][1]",
            "error: array index 1 out of bounds for length 1\n",
        ),
        (
            "let values = [1]; values[1] = 2",
            "error: array index 1 out of bounds for length 1\n",
        ),
        (
            "let values: array<void> = []; values[0]",
            "error: array index 0 out of bounds for length 0\n",
        ),
        (
            "let values: array<int> = []; values.pop()",
            "error: cannot pop an empty array\n",
        ),
    ] {
        expect_error(src, error);
    }
}

#[test]
fn hello_world() {
    let src = r#"
println('hello world')
"#;
    expect_output(src, "hello world\n");
}
