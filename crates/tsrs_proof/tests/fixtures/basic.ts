// @requires x >= 0
// @ensures result >= 0
// @total
function abs(x: number): number {
  if (x < 0) {
    return -x;
  }
  return x;
}

// @requires a >= 0 && b >= 0
// @ensures result >= a && result >= b
// @total
function max(a: number, b: number): number {
  if (a < b) {
    return b;
  }
  return a;
}

// @requires n >= 0
// @ensures result >= 0
// @total
function sum(n: number): number {
  let i = 0;
  let total = 0;
  // @invariant i >= 0 && i <= n && total >= 0
  // @decreases n - i
  while (i + 1 <= n) {
    total = total + i;
    i = i + 1;
  }
  return total;
}

// @requires x > 0
// @ensures result == (x > 0)
function isPositive(x: number): boolean {
  return x > 0;
}

// @requires x >= 0
// @ensures result == old(x)
function identity(x: number): number {
  return x;
}

// @requires x >= 0
// @ensures result >= 0
function asserted(x: number): number {
  // @assert x >= 0
  return x;
}

// @requires x >= 0
// @ensures result >= 0
function assumed(x: number): number {
  // @assume x >= 0
  return x;
}

// @requires d != 0
// @never_panics
function divide(a: number, d: number): number {
  return a / d;
}

// @verified
function sign(x: number): number {
  if (x < 0) {
    return -1;
  } else {
    return 1;
  }
}

// @verified
function choose(flag: boolean, x: number, y: number): number {
  if (flag) {
    return x;
  } else {
    return y;
  }
}

// @verified
function rawDivide(a: number, d: number): number {
  return a / d;
}

// @requires n >= 0
// @ensures result >= 0
// @total
function forSum(n: number): number {
  let total = 0;
  // @invariant i >= 0 && i <= n && total >= 0
  // @decreases n - i
  for (let i = 0; i + 1 <= n; i = i + 1) {
    total = total + i;
  }
  return total;
}

// @requires n >= 1
// @ensures result >= 0
// @total
function doSum(n: number): number {
  let i = 0;
  let total = 0;
  // @invariant i >= 0 && i <= n && total >= 0
  // @decreases n - i
  do {
    total = total + i;
    ++i;
  } while (i + 1 <= n);
  return total;
}

// @requires n >= 0
// @ensures result >= 0
// @total
function breakSum(n: number): number {
  let i = 0;
  let total = 0;
  // @invariant i >= 0 && i <= n && total >= 0
  // @decreases n - i
  while (i + 1 <= n) {
    total = total + i;
    i = i + 1;
    if (i >= 3) {
      break;
    }
  }
  return total;
}

// @requires n >= 0
// @ensures result >= 0
// @total
function continueSum(n: number): number {
  let i = 0;
  let total = 0;
  // @invariant i >= 0 && i <= n && total >= 0
  // @decreases n - i
  while (i + 1 <= n) {
    i = i + 1;
    if (i >= 3) {
      continue;
    }
    total = total + i;
  }
  return total;
}

// @requires n >= 0
// @ensures result >= 0
// @total
function forBreakSum(n: number): number {
  let total = 0;
  // @invariant i >= 0 && i <= n && total >= 0
  // @decreases n - i
  for (let i = 0; i + 1 <= n; i = i + 1) {
    total = total + i;
    if (i >= 3) {
      break;
    }
  }
  return total;
}

// @requires n >= 0
// @ensures result >= 0
// @total
function forContinueSum(n: number): number {
  let total = 0;
  // @invariant i >= 0 && i <= n && total >= 0
  // @decreases n - i
  for (let i = 0; i + 1 <= n; i = i + 1) {
    if (i >= 3) {
      continue;
    }
    total = total + i;
  }
  return total;
}

// @requires n >= 1
// @ensures result >= 0
// @total
function doContinueSum(n: number): number {
  let i = 0;
  let total = 0;
  // @invariant i >= 0 && i <= n && total >= 0
  // @decreases n - i
  do {
    ++i;
    if (i >= 3) {
      continue;
    }
    total = total + i;
  } while (i + 1 <= n);
  return total;
}

// @requires x >= 0
// @ensures result >= 0
// @total
function switchAbs(x: number): number {
  switch (x) {
    case 0:
      return 0;
    case 1:
      return 1;
    default:
      return x;
  }
}

// @requires x >= 0
// @ensures result >= 0
// @total
function switchBreak(x: number): number {
  let result = 0;
  switch (x) {
    case 0:
      result = 1;
      break;
    case 1:
      result = 2;
      break;
    default:
      result = x;
      break;
  }
  return result;
}

// @requires x >= 0
// @ensures result >= 0
// @total
function switchFallthrough(x: number): number {
  let result = 0;
  switch (x) {
    case 0:
    case 1:
      result = 1;
      break;
    default:
      result = x;
      break;
  }
  return result;
}

// @requires x >= 0
// @ensures result >= 0
// @total
function switchFallthroughGeneral(x: number): number {
  let result = 0;
  switch (x) {
    case 0:
      result = 1;
    case 1:
      result = result + 1;
      break;
    default:
      result = x;
      break;
  }
  return result;
}

// @requires x >= 0
// @ensures result >= 0
// @total
function switchDefaultMiddle(x: number): number {
  let result = 0;
  switch (x) {
    case 0:
      result = 1;
      break;
    default:
      result = 2;
    case 1:
      result = result + 1;
      break;
  }
  return result;
}

// @requires x >= 0
// @ensures result >= 0
// @total
function switchBool(flag: boolean, x: number): number {
  switch (flag) {
    case true:
      return x;
    case false:
      return 0;
    default:
      return 0;
  }
}

// @requires x >= 0
// @ensures result >= 0
// @total
function conditionalReturn(x: number): number {
  return x > 0 ? x : 0;
}

// @requires x >= 0
// @ensures result >= 0
// @total
function conditionalLet(x: number): number {
  let a = x;
  let b = 0;
  let y: number = x > 0 ? a : b;
  return y;
}

// @requires x >= 0
// @ensures result >= 0
// @total
function conditionalInfer(x: number): number {
  let y = x > 0 ? 1 : 0;
  return y;
}

// @requires x >= 0
// @ensures result >= 0
// @total
function conditionalAssign(x: number): number {
  let y = 0;
  y = x > 0 ? x : 0;
  return y;
}

// @requires x >= 0
// @ensures result == (x > 0)
// @total
function conditionalBool(x: number): boolean {
  let flag: boolean = x > 0 ? true : false;
  return flag;
}

// @requires x >= 0
// @ensures result >= 0
// @total
function conditionalExprStmt(x: number): number {
  let y = 0;
  x > 0 ? (y = x) : (y = 0);
  return y;
}

// @requires x >= 0
// @ensures result >= 0
// @total
function throwOnNegative(x: number): number {
  if (x < 0) {
    throw new Error("negative");
  }
  return x;
}

// @requires x >= 0
// @ensures result >= 0
// @total
function throwValue(x: number): number {
  if (x < 0) {
    throw x;
  }
  return x;
}

// @ensures result >= 0
// @total
function throwUnchecked(x: number): number {
  if (x < 0) {
    throw new Error("negative");
  }
  return x;
}

// @requires x >= 0
// @ensures result >= 0
// @total
function tryCatchNumber(x: number): number {
  let result = 0;
  try {
    if (x < 0) {
      throw x;
    }
    result = x;
  } catch (e: any) {
    result = e;
  }
  return result;
}

// @ensures result >= 0
// @total
function tryCatchReachable(x: number): number {
  let result = 0;
  try {
    if (x < 0) {
      throw x;
    }
    result = x;
  } catch (e: any) {
    result = 0;
  }
  return result;
}

// @ensures result >= 0
// @total
function tryCatchNoParam(x: number): number {
  let result = 0;
  try {
    if (x < 0) {
      throw x;
    }
    result = x;
  } catch {
    result = 0;
  }
  return result;
}

// @requires flag
// @ensures result
// @total
function tryCatchBoolean(flag: boolean): boolean {
  let result = false;
  try {
    if (!flag) {
      throw flag;
    }
    result = flag;
  } catch (e: any) {
    result = e;
  }
  return result;
}

// @ensures result >= 0
// @total
function tryCatchError(x: number): number {
  let result = 0;
  try {
    if (x < 0) {
      throw new Error("negative");
    }
    result = x;
  } catch (e: any) {
    result = 0;
  }
  return result;
}

// @ensures result >= 0
// @total
function tryCatchParam(x: number): number {
  let result = 0;
  try {
    if (x < 0) {
      throw x;
    }
    result = x;
  } catch (e: any) {
    result = e - e;
  }
  return result;
}

// @ensures result
// @total
function tryCatchBooleanParam(flag: boolean): boolean {
  let result = false;
  try {
    if (!flag) {
      throw flag;
    }
    result = flag;
  } catch (e: any) {
    result = !e == !e;
  }
  return result;
}

// @requires x >= 0
// @ensures result >= 0
// @total
function tryFinally(x: number): number {
  let result = 0;
  try {
    result = x;
  } finally {
    result = result + 1;
  }
  return result;
}

// @ensures result >= 0
// @total
function tryCatchFinally(x: number): number {
  let result = 0;
  try {
    if (x < 0) {
      throw x;
    }
    result = x;
  } catch (e: any) {
    result = 0;
  } finally {
    result = result + 1;
  }
  return result;
}

// @ensures result >= 0
// @total
function tryFinallyThrow(x: number): number {
  let result = 0;
  try {
    if (x < 0) {
      throw x;
    }
    result = x;
  } finally {
    result = result + 1;
  }
  return result;
}

// @requires x >= 0
// @ensures result >= 0
// @total
function tryFinallyAssert(x: number): number {
  let result = 0;
  try {
    result = x;
  } finally {
    // @assert result >= 0
    result = result;
  }
  return result;
}

// @requires x >= 0
// @ensures result >= 0
function tryFinallyBreak(x: number): number {
  let result = 0;
  // @invariant result >= 0
  while (x > 0) {
    try {
      result = result + 1;
      break;
    } finally {
      result = result + 1;
    }
  }
  return result;
}

// @requires x >= 0
// @ensures result >= 0
function tryFinallyContinue(x: number): number {
  let result = 0;
  let i = 0;
  // @invariant result >= 0
  while (i < x) {
    i = i + 1;
    try {
      continue;
    } finally {
      result = result + 1;
    }
  }
  return result;
}

// @requires x >= 0
// @ensures result >= 0
// @total
function tryFinallyReturn(x: number): number {
  let result = 0;
  try {
    return x;
  } finally {
    result = result + 1;
  }
}

// @ensures result >= 0
// @total
function tryCatchFinallyReturn(x: number): number {
  let result = 0;
  try {
    if (x < 0) {
      throw x;
    }
    return x;
  } catch (e: any) {
    return 0;
  } finally {
    result = result + 1;
  }
}

// @ensures result == 0
// @total
function finallyReturnOverride(x: number): number {
  try {
    return x;
  } finally {
    return 0;
  }
}

// @ensures result >= 0
// @total
function finallyThrowOverride(x: number): number {
  try {
    return x;
  } finally {
    throw x;
  }
}

// @requires x >= 0
// @ensures result == x
function finallyBreakOverride(x: number): number {
  while (x > 0) {
    try {
      break;
    } finally {
      break;
    }
  }
  return x;
}

// @requires x >= 0
// @ensures result >= 0
function finallyContinueOverride(x: number): number {
  let result = 0;
  while (x > 0) {
    x = x - 1;
    try {
      continue;
    } finally {
      continue;
    }
  }
  return result;
}

// @ensures result == 0
// @total
function finallyNestedTry(x: number): number {
  try {
    return x;
  } finally {
    try {
      return 0;
    } catch {
      return 1;
    }
  }
}

// @ensures result >= 0
// @total
function mathAbs(x: number): number {
  return Math.abs(x);
}

// @ensures result <= a
// @ensures result <= b
// @total
function mathMin(a: number, b: number): number {
  return Math.min(a, b);
}

// @ensures result >= a
// @ensures result >= b
// @total
function mathMax(a: number, b: number): number {
  return Math.max(a, b);
}

// @requires x >= 0
// @ensures result == x
// @total
function mathAbsCall(x: number): number {
  return Math.abs(x);
}

// @requires a <= b
// @ensures result == a
// @total
function mathMinCall(a: number, b: number): number {
  return Math.min(a, b);
}

// @requires a <= b
// @ensures result == b
// @total
function mathMaxCall(a: number, b: number): number {
  return Math.max(a, b);
}

// @ensures result <= x
// @total
function mathFloor(x: number): number {
  return Math.floor(x);
}

// @ensures result >= x
// @total
function mathCeil(x: number): number {
  return Math.ceil(x);
}

// @ensures 2 * result >= 2 * x - 1
// @ensures 2 * result <= 2 * x + 1
// @total
function mathRound(x: number): number {
  return Math.round(x);
}

// @ensures result == -1 || result == 0 || result == 1
// @total
function mathSign(x: number): number {
  return Math.sign(x);
}

// @requires x > 0
// @ensures result == 1
// @total
function mathSignPositive(x: number): number {
  return Math.sign(x);
}

// @requires x >= 0
// @ensures result <= x
// @total
function mathTrunc(x: number): number {
  return Math.trunc(x);
}

// @requires x < 0
// @ensures result >= x
// @total
function mathTruncNegative(x: number): number {
  return Math.trunc(x);
}

// @requires x >= 0
// @ensures result >= 0
// @total
function mathSqrt(x: number): number {
  return Math.sqrt(x);
}

// @requires x >= 0
// @ensures result >= 0
// @total
function mathCbrt(x: number): number {
  return Math.cbrt(x);
}

// @ensures result > 0
// @total
function mathExp(x: number): number {
  return Math.exp(x);
}

// @ensures result >= -1
// @ensures result <= 1
// @total
function mathSin(x: number): number {
  return Math.sin(x);
}

// @ensures result >= -1
// @ensures result <= 1
// @total
function mathCos(x: number): number {
  return Math.cos(x);
}

// @requires x >= 1
// @ensures result >= 0
// @total
function mathLog(x: number): number {
  return Math.log(x);
}

// @requires x >= 1
// @ensures result >= 0
// @total
function mathLog2(x: number): number {
  return Math.log2(x);
}

// @requires x >= 1
// @ensures result >= 0
// @total
function mathLog10(x: number): number {
  return Math.log10(x);
}

// @requires x >= 0
// @ensures result >= 0
// @total
function mathLog1p(x: number): number {
  return Math.log1p(x);
}

// @ensures result == 6
// @total
function arraySum(): number {
  let a: number[] = [1, 2, 3];
  return a[0] + a[1] + a[2];
}

// @ensures result == 3
// @total
function arrayLength(): number {
  let a: number[] = [1, 2, 3];
  return a.length;
}

// @ensures result == 5
// @total
function arrayAssign(): number {
  let a: number[] = [1, 2, 3];
  a[1] = 5;
  return a[1];
}

// @ensures result == 4
// @total
function arrayInfer(): number {
  let a = [1, 2, 3];
  return a[0] + a.length;
}

// @ensures result == 0
// @total
function arrayEmpty(): number {
  let a: number[] = [];
  return a.length;
}

// @ensures result == 2
// @total
function arrayVariableElement(): number {
  let x = 2;
  let a: number[] = [1, x, 3];
  return a[1];
}

// @ensures result == 2
// @total
function arrayCallElement(): number {
  let a: number[] = [Math.abs(-2), 3];
  return a[0];
}

// @ensures result == 7
// @total
function arrayAssignVariable(): number {
  let x = 7;
  let a: number[] = [1, 2];
  a[0] = x;
  return a[0];
}

// @ensures result > 2
// @total
function arrayLoopRead(): number {
  let a: number[] = [1, 2, 3];
  let i = 0;
  let sum = 0;
  // @invariant sum == i && i <= 3
  // @decreases 4 - i
  while (i + 1 <= 3) {
    sum = sum + a[0];
    i = i + 1;
  }
  return sum;
}

// @ensures result > -2
// @ensures result < 2
// @total
function mathAtan(x: number): number {
  return Math.atan(x);
}

// @ensures result >= -2
// @ensures result <= 2
// @total
function mathAsin(x: number): number {
  return Math.asin(x);
}

// @ensures result >= 0
// @ensures result <= 4
// @total
function mathAcos(x: number): number {
  return Math.acos(x);
}

// @ensures result >= -4
// @ensures result <= 4
// @total
function mathAtan2(y: number, x: number): number {
  return Math.atan2(y, x);
}

// @ensures result >= 0
// @ensures result >= x
// @ensures result >= y
// @total
function mathHypot(x: number, y: number): number {
  return Math.hypot(x, y);
}

// @ensures result >= -x
// @ensures result >= -y
// @total
function mathHypotNegative(x: number, y: number): number {
  return Math.hypot(x, y);
}

// @ensures result > 3
// @ensures result < 4
// @total
function mathPi(): number {
  return Math.PI;
}

// @ensures result > 2
// @ensures result < 3
// @total
function mathE(): number {
  return Math.E;
}

// @ensures result > 6
// @total
function mathPiExpr(): number {
  return Math.PI + Math.PI;
}

// @ensures result > 3
// @total
function mathPiCall(): number {
  return Math.abs(Math.PI);
}

// @ensures result > 1
// @ensures result < 2
// @total
function mathSqrt2(): number {
  return Math.SQRT2;
}

// @ensures result > 0
// @ensures result < 1
// @total
function mathSqrt1_2(): number {
  return Math.SQRT1_2;
}

// @ensures result > 0
// @ensures result < 1
// @total
function mathLn2(): number {
  return Math.LN2;
}

// @ensures result > 2
// @ensures result < 3
// @total
function mathLn10(): number {
  return Math.LN10;
}

// @ensures result > 1
// @ensures result < 2
// @total
function mathLog2E(): number {
  return Math.LOG2E;
}

// @ensures result > 0
// @ensures result < 1
// @total
function mathLog10E(): number {
  return Math.LOG10E;
}

// @ensures result == 6
// @total
function forOfSum(): number {
  let sum = 0;
  for (const x of [1, 2, 3]) {
    sum = sum + x;
  }
  return sum;
}

// @ensures result == 3
// @total
function forOfBreak(): number {
  let sum = 0;
  for (const x of [1, 2, 3]) {
    sum = sum + x;
    if (x == 2) {
      break;
    }
  }
  return sum;
}

// @ensures result == 4
// @total
function forOfContinue(): number {
  let sum = 0;
  for (const x of [1, 2, 3]) {
    if (x == 2) {
      continue;
    }
    sum = sum + x;
  }
  return sum;
}

// @ensures result == 0
// @total
function forOfEmpty(): number {
  let sum = 0;
  for (const x of []) {
    sum = sum + x;
  }
  return sum;
}

// @ensures result == 6
// @total
function forOfVariableElement(): number {
  let a = 2;
  let sum = 0;
  for (const x of [1, a, 3]) {
    sum = sum + x;
  }
  return sum;
}

// @ensures result == 3
// @total
function forOfCallElement(): number {
  let sum = 0;
  for (const x of [Math.abs(-1), 2]) {
    sum = sum + x;
  }
  return sum;
}

// @ensures result >= 0
// @total
function forOfReturn(): number {
  for (const x of [1, 2, 3]) {
    if (x == 2) {
      return x;
    }
  }
  return 0;
}

// @ensures result == 20
// @total
function forOfNested(): number {
  let sum = 0;
  for (const x of [1, 2]) {
    for (const y of [3, 4]) {
      sum = sum + x + y;
    }
  }
  return sum;
}

// @ensures result == 3
// @total
function stringLength(): number {
  let s = "abc";
  return s.length;
}

// @ensures result == 1
// @total
function stringEq(): number {
  let s = "abc";
  if (s == "abc") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringNe(): number {
  let s = "abc";
  if (s != "def") {
    return 1;
  }
  return 0;
}

// @ensures result == 3
// @total
function stringAssign(): number {
  let s = "abc";
  s = "def";
  return s.length;
}

// @ensures result == 0
// @total
function stringEmpty(): number {
  let s = "";
  return s.length;
}

// @ensures result == 2
// @total
function stringUnicode(): number {
  let s = "😀";
  return s.length;
}

// @ensures result == 1
// @total
function stringConditional(flag: boolean): number {
  let s: string = flag ? "a" : "b";
  return s.length;
}

// @ensures result == 1
// @total
function stringCompareLiteral(): number {
  if ("abc" == "abc") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringCompareNot(): number {
  if (("abc" as string) != "def") {
    return 1;
  }
  return 0;
}

// @ensures result == 3
// @total
function stringAssignVariable(): number {
  let a = "abc";
  let b = a;
  return b.length;
}

// @ensures result >= 1
// @total
function stringConditionalAssign(flag: boolean): number {
  let s = "a";
  if (flag) {
    s = "ab";
  }
  return s.length;
}

// @ensures result == 3
// @total
function stringLoopRead(): number {
  let s = "abc";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  return s.length;
}

// @ensures result == 5
// @total
function stringConcat(): number {
  let s = "ab" + "cde";
  return s.length;
}

// @ensures result == 4
// @total
function stringConcatVariable(): number {
  let a = "ab";
  let s = a + "cd";
  return s.length;
}

// @ensures result == 3
// @total
function stringConcatLiteralLeft(): number {
  let s = "a" + "bc";
  return s.length;
}

// @ensures result == 2
// @total
function stringConcatConditional(flag: boolean): number {
  let s: string = flag ? "a" + "b" : "c" + "d";
  return s.length;
}

// @ensures result == 3
// @total
function stringConcatEmpty(): number {
  let s = "" + "abc";
  return s.length;
}

// @ensures result == 5
// @total
function stringConcatAssign(): number {
  let s = "ab";
  s = s + "cde";
  return s.length;
}

// @ensures result == 1
// @total
function stringConcatCompare(): number {
  let s = "a" + "b";
  if (s == "ab") {
    return 1;
  }
  return 0;
}

// @ensures result == 5
// @total
function stringConcatNested(): number {
  let s = "a" + ("b" + "cde");
  return s.length;
}

// @ensures result == 4
// @total
function stringConcatVariableLeft(): number {
  let a = "ab";
  let s = "cd" + a;
  return s.length;
}

// @ensures result >= 1
// @total
function stringConcatConditionalAssign(flag: boolean): number {
  let s = "a";
  if (flag) {
    s = s + "bc";
  }
  return s.length;
}

// @ensures result == 3
// @total
function stringConcatLoopRead(): number {
  let s = "a" + "bc";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  return s.length;
}

// @ensures result == 1
// @total
function stringIndex(): number {
  let s = "abc";
  let c: string = s[0];
  return c.length;
}

// @ensures result == 1
// @total
function stringIndexCompare(): number {
  let s = "abc";
  if (s[1] == "b") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringIndexAssign(): number {
  let s = "abc";
  let c: string = s[2];
  return c.length;
}

// @ensures result == 2
// @total
function stringIndexConcat(): number {
  let s = "abc";
  let c: string = s[0] + "x";
  return c.length;
}

// @ensures result == 1
// @total
function stringIndexConditional(flag: boolean): number {
  let s = "abc";
  let c: string = flag ? s[0] : s[1];
  return c.length;
}

// @ensures result == 1
// @total
function stringIndexLoopRead(): number {
  let s = "abc";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  let c: string = s[0];
  return c.length;
}

// @ensures result == 1
// @total
function stringIndexInfer(): number {
  let s = "abc";
  let c = s[0];
  return c.length;
}

// @ensures result == 1
// @total
function stringMethodCharAt(): number {
  let s = "abc";
  let c: string = s.charAt(0);
  return c.length;
}

// @ensures result == 0
// @total
function stringMethodCharAtOutOfBounds(): number {
  let s = "abc";
  let c: string = s.charAt(3);
  return c.length;
}

// @ensures result == 1
// @total
function stringMethodStartsWith(): number {
  let s = "abc";
  if (s.startsWith("a")) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodEndsWith(): number {
  let s = "abc";
  if (s.endsWith("c")) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodIncludes(): number {
  let s = "abc";
  if (s.includes("b")) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodIndexOf(): number {
  let s = "abc";
  return s.indexOf("b");
}

// @ensures result == -1
// @total
function stringMethodIndexOfMissing(): number {
  let s = "abc";
  return s.indexOf("z");
}

// @ensures result == 1
// @total
function stringMethodLastIndexOf(): number {
  let s = "abc";
  return s.lastIndexOf("b");
}

// @ensures result == 3
// @total
function stringMethodToUpperCase(): number {
  let s = "abc";
  let u: string = s.toUpperCase();
  return u.length;
}

// @ensures result == 3
// @total
function stringMethodToLowerCase(): number {
  let s = "ABC";
  let u: string = s.toLowerCase();
  return u.length;
}

// @ensures result == 3
// @total
function stringMethodTrim(): number {
  let s = " abc ";
  let t: string = s.trim();
  return t.length;
}

// @ensures result == 4
// @total
function stringMethodTrimStart(): number {
  let s = " abc ";
  let t: string = s.trimStart();
  return t.length;
}

// @ensures result == 4
// @total
function stringMethodTrimEnd(): number {
  let s = " abc ";
  let t: string = s.trimEnd();
  return t.length;
}

// @ensures result == 1
// @total
function stringMethodSubstring(): number {
  let s = "abc";
  let t: string = s.substring(1, 2);
  return t.length;
}

// @ensures result == 1
// @total
function stringMethodSubstringSwap(): number {
  let s = "abc";
  let t: string = s.substring(2, 1);
  return t.length;
}

// @ensures result == 1
// @total
function stringMethodSlice(): number {
  let s = "abc";
  let t: string = s.slice(1, 2);
  return t.length;
}

// @ensures result == 2
// @total
function stringMethodSliceNegative(): number {
  let s = "abc";
  let t: string = s.slice(-2);
  return t.length;
}

// @ensures result == 6
// @total
function stringMethodRepeat(): number {
  let s = "abc";
  let t: string = s.repeat(2);
  return t.length;
}

// @ensures result == 4
// @total
function stringMethodConcat(): number {
  let s = "abc";
  let t: string = s.concat("d");
  return t.length;
}

// @ensures result == 3
// @total
function stringMethodReplace(): number {
  let s = "abc";
  let t: string = s.replace("a", "x");
  return t.length;
}

// @ensures result == 3
// @total
function stringMethodReplaceAll(): number {
  let s = "aba";
  let t: string = s.replaceAll("a", "x");
  return t.length;
}

// @ensures result == 5
// @total
function stringMethodPadStart(): number {
  let s = "abc";
  let t: string = s.padStart(5, "0");
  return t.length;
}

// @ensures result == 5
// @total
function stringMethodPadEnd(): number {
  let s = "abc";
  let t: string = s.padEnd(5, "0");
  return t.length;
}

// @ensures result == 97
// @total
function stringMethodCharCodeAt(): number {
  let s = "abc";
  return s.charCodeAt(0);
}

// @ensures result == 0
// @total
function stringMethodLocaleCompare(): number {
  let s = "abc";
  return s.localeCompare("abc");
}

// @ensures result == 3
// @total
function stringMethodToString(): number {
  let s = "abc";
  let t: string = s.toString();
  return t.length;
}

// @ensures result == 3
// @total
function stringMethodValueOf(): number {
  let s = "abc";
  let t: string = s.valueOf();
  return t.length;
}

// @ensures result == 1
// @total
function stringMethodConditional(): number {
  let s = "abc";
  if (s.startsWith("a") && s.endsWith("c")) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodNumericCompare(): number {
  let s = "abc";
  if (s.indexOf("b") == 1) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodLoopRead(): number {
  let s = "abc";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  if (s.startsWith("a")) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodResultEquality(): number {
  let s = "abc";
  if (s.charAt(0) == "a") {
    return 1;
  }
  return 0;
}

// @ensures result == 2
// @total
function stringMethodResultConcat(): number {
  let s = "abc";
  let t: string = s.charAt(0) + "x";
  return t.length;
}

// @ensures result == 1
// @total
function stringMethodResultUpperCaseEquality(): number {
  let s = "abc";
  if (s.toUpperCase() == "ABC") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodResultSubstringEquality(): number {
  let s = "abc";
  if (s.substring(1, 2) == "b") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodResultTrimEquality(): number {
  let s = " abc ";
  if (s.trim() == "abc") {
    return 1;
  }
  return 0;
}

// @ensures result == 3
// @total
function stringMethodResultConcatChain(): number {
  let s = "abc";
  let t: string = s.charAt(0) + "x" + "y";
  return t.length;
}

// @ensures result == 1
// @total
function stringMethodResultCompare(): number {
  let s = "abc";
  if (s.charAt(0) + "x" == "ax") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodResultNotEqual(): number {
  let s = "abc";
  if (s.charAt(0) != "z") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodResultConditional(flag: boolean): number {
  let s = "abc";
  let t: string = flag ? s.charAt(0) : s.charAt(1);
  return t.length;
}

// @ensures result == 1
// @total
function stringMethodResultLoopRead(): number {
  let s = "abc";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  if (s.charAt(0) == "a") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodLengthCharAt(): number {
  let s = "abc";
  return s.charAt(0).length;
}

// @ensures result == 3
// @total
function stringMethodLengthUpperCase(): number {
  let s = "abc";
  return s.toUpperCase().length;
}

// @ensures result == 1
// @total
function stringMethodLengthSubstring(): number {
  let s = "abc";
  return s.substring(1, 2).length;
}

// @ensures result == 3
// @total
function stringMethodLengthTrim(): number {
  let s = " abc ";
  return s.trim().length;
}

// @ensures result == 6
// @total
function stringMethodLengthRepeat(): number {
  let s = "abc";
  return s.repeat(2).length;
}

// @ensures result == 4
// @total
function stringMethodLengthConcat(): number {
  let s = "abc";
  return s.concat("d").length;
}

// @ensures result == 3
// @total
function stringMethodLengthReplace(): number {
  let s = "abc";
  return s.replace("a", "x").length;
}

// @ensures result == 5
// @total
function stringMethodLengthPadStart(): number {
  let s = "abc";
  return s.padStart(5, "0").length;
}

// @ensures result == 3
// @total
function stringMethodLengthToString(): number {
  let s = "abc";
  return s.toString().length;
}

// @ensures result == 3
// @total
function stringMethodLengthValueOf(): number {
  let s = "abc";
  return s.valueOf().length;
}

// @ensures result == 2
// @total
function stringMethodLengthSliceNegative(): number {
  let s = "abc";
  return s.slice(-2).length;
}

// @ensures result == 3
// @total
function stringMethodLengthConcatChain(): number {
  let s = "abc";
  return (s.charAt(0) + "x" + "y").length;
}

// @ensures result == 1
// @total
function stringIndexLength(): number {
  let s = "abc";
  return s[0].length;
}

// @ensures result == 1
// @total
function stringMethodLengthCompare(): number {
  let s = "abc";
  if (s.charAt(0).length == 1) {
    return 1;
  }
  return 0;
}

// @ensures result == 2
// @total
function stringMethodLengthArithmetic(): number {
  let s = "abc";
  return s.charAt(0).length + 1;
}

// @ensures result == 1
// @total
function stringMethodLengthLoopRead(): number {
  let s = "abc";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  return s.charAt(0).length;
}

// @ensures result == 3
// @total
function stringLiteralLength(): number {
  return "abc".length;
}

// @ensures result == 2
// @total
function stringConcatLength(): number {
  return ("a" + "b").length;
}

// @ensures result == 1
// @total
function throwNewErrorVariable(): number {
  let s = "abc";
  try {
    throw new Error(s);
  } catch {
    return 1;
  }
}

// @ensures result == 1
// @total
function throwNewErrorConcat(): number {
  try {
    throw new Error("a" + "b");
  } catch {
    return 1;
  }
}

// @ensures result == 1
// @total
function throwNewErrorMethod(): number {
  let s = "abc";
  try {
    throw new Error(s.toUpperCase());
  } catch {
    return 1;
  }
}

// @ensures result == 1
// @total
function throwNewErrorIndex(): number {
  let s = "abc";
  try {
    throw new Error(s[0]);
  } catch {
    return 1;
  }
}

// @ensures result == 1
// @total
function throwNewErrorEmpty(): number {
  try {
    throw new Error();
  } catch {
    return 1;
  }
}

// @ensures result == 1
// @total
function throwNewErrorLiteral(): number {
  try {
    throw new Error("x");
  } catch {
    return 1;
  }
}

// @ensures result == 1
// @total
function throwNewErrorConcatMethod(): number {
  let s = "abc";
  try {
    throw new Error(s.charAt(0) + "x");
  } catch {
    return 1;
  }
}

// @ensures result == 1
// @total
function throwNewErrorSubstring(): number {
  let s = "abc";
  try {
    throw new Error(s.substring(1, 2));
  } catch {
    return 1;
  }
}

// @ensures result == 1
// @total
function throwNewErrorTrim(): number {
  let s = " abc ";
  try {
    throw new Error(s.trim());
  } catch {
    return 1;
  }
}

// @ensures result == 1
// @total
function throwNewErrorRepeat(): number {
  let s = "abc";
  try {
    throw new Error(s.repeat(2));
  } catch {
    return 1;
  }
}

// @ensures result == 1
// @total
function nestedStringMethodCharAtUpper(): number {
  let s = "abc";
  let u: string = s.charAt(0).toUpperCase();
  return u.length;
}

// @ensures result == 1
// @total
function nestedStringMethodUpperCharAt(): number {
  let s = "abc";
  let c: string = s.toUpperCase().charAt(0);
  return c.length;
}

// @ensures result == 3
// @total
function nestedStringMethodTrimLower(): number {
  let s = " ABC ";
  let u: string = s.trim().toLowerCase();
  return u.length;
}

// @ensures result == 1
// @total
function nestedStringMethodIndexUpper(): number {
  let s = "abc";
  let u: string = s[0].toUpperCase();
  return u.length;
}

// @ensures result == 1
// @total
function nestedStringMethodSubstringUpper(): number {
  let s = "abc";
  let u: string = s.substring(1, 2).toUpperCase();
  return u.length;
}

// @ensures result == 1
// @total
function nestedStringMethodLength(): number {
  let s = "abc";
  return s.charAt(0).toUpperCase().length;
}

// @ensures result == 1
// @total
function nestedStringMethodEquality(): number {
  let s = "abc";
  if (s.charAt(0).toUpperCase() == "A") {
    return 1;
  }
  return 0;
}

// @ensures result == 2
// @total
function nestedStringMethodConcat(): number {
  let s = "abc";
  let t: string = s.charAt(0).toUpperCase() + "!";
  return t.length;
}

// @ensures result == 1
// @total
function nestedStringMethodChain(): number {
  let s = "abc";
  let u: string = s.toUpperCase().charAt(0).toLowerCase();
  return u.length;
}

// @ensures result == 1
// @total
function nestedStringMethodChainEquality(): number {
  let s = "abc";
  if (s.toUpperCase().charAt(0).toLowerCase() == "a") {
    return 1;
  }
  return 0;
}

// @ensures result == 2
// @total
function nestedStringMethodChainConcat(): number {
  let s = "abc";
  let t: string = s.toUpperCase().charAt(0).toLowerCase() + "!";
  return t.length;
}

// @ensures result == 1
// @total
function nestedStringMethodChainLength(): number {
  let s = "abc";
  return s.toUpperCase().charAt(0).toLowerCase().length;
}

// @ensures result == 1
// @total
function nestedStringMethodConditional(flag: boolean): number {
  let s = "abc";
  let u: string = flag ? s.charAt(0).toUpperCase() : s.charAt(1).toUpperCase();
  return u.length;
}

// @ensures result == 1
// @total
function nestedStringMethodLoopRead(): number {
  let s = "abc";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  if (s.charAt(0).toUpperCase() == "A") {
    return 1;
  }
  return 0;
}

// @ensures result == 3
// @total
function nestedStringMethodLiteralLength(): number {
  return "abc".toUpperCase().length;
}

// @ensures result == 1
// @total
function nestedStringMethodLiteralEquality(): number {
  if ("abc".toUpperCase() == "ABC") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function nestedStringMethodStartsWith(): number {
  let s = "abc";
  if (s.charAt(0).startsWith("a")) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function nestedStringMethodEndsWith(): number {
  let s = "abc";
  if (s.toUpperCase().endsWith("C")) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function nestedStringMethodIncludes(): number {
  let s = "abc";
  if (s.toUpperCase().includes("B")) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function nestedStringMethodIndexOf(): number {
  let s = "abc";
  return s.toUpperCase().indexOf("B");
}

// @ensures result == 1
// @total
function nestedStringMethodLastIndexOf(): number {
  let s = "abc";
  return s.toUpperCase().lastIndexOf("B");
}

// @ensures result == 65
// @total
function nestedStringMethodCharCodeAt(): number {
  let s = "abc";
  return s.toUpperCase().charCodeAt(0);
}

// @ensures result == 0
// @total
function nestedStringMethodLocaleCompare(): number {
  let s = "abc";
  return s.toUpperCase().localeCompare("ABC");
}

// @ensures result == 1
// @total
function nestedStringMethodBooleanConditional(): number {
  let s = "abc";
  if (s.charAt(0).startsWith("a") && s.toUpperCase().endsWith("C")) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function nestedStringMethodNumberCompare(): number {
  let s = "abc";
  if (s.toUpperCase().indexOf("B") == 1) {
    return 1;
  }
  return 0;
}

// @ensures result == 2
// @total
function nestedStringMethodNumberArithmetic(): number {
  let s = "abc";
  return s.toUpperCase().indexOf("B") + 1;
}

// @ensures result == 1
// @total
function nestedStringMethodBooleanNot(): number {
  let s = "abc";
  if (!s.charAt(0).startsWith("z")) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function nestedStringMethodBooleanConditionalExpr(flag: boolean): number {
  let s = "abc";
  let b: boolean = flag ? s.charAt(0).startsWith("a") : s.toUpperCase().endsWith("C");
  if (b) {
    return 1;
  }
  return 0;
}

// @ensures result >= 0
// @total
function nestedStringMethodNumberConditionalExpr(flag: boolean): number {
  let s = "abc";
  let n: number = flag ? s.toUpperCase().indexOf("B") : s.toUpperCase().charCodeAt(0);
  return n;
}

// @ensures result == 1
// @total
function nestedStringMethodBooleanLoopRead(): number {
  let s = "abc";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  if (s.charAt(0).startsWith("a")) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function nestedStringMethodNumberLoopRead(): number {
  let s = "abc";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  return s.toUpperCase().indexOf("B");
}

// @ensures result == 1
// @total
function nestedStringMethodBooleanLiteral(): number {
  if ("abc".toUpperCase().startsWith("A")) {
    return 1;
  }
  return 0;
}

// @ensures result == 65
// @total
function nestedStringMethodNumberLiteral(): number {
  return "abc".toUpperCase().charCodeAt(0);
}

// @ensures result == 1
// @total
function switchString(): number {
  let s = "abc";
  switch (s) {
    case "abc":
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 0
// @total
function switchStringDefault(): number {
  let s = "abc";
  switch (s) {
    case "x":
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 2
// @total
function switchStringFallthrough(): number {
  let s = "abc";
  switch (s) {
    case "abc":
    case "x":
      return 2;
    default:
      return 0;
  }
}

// @ensures result == 1
// @total
function switchStringBreak(): number {
  let s = "abc";
  switch (s) {
    case "abc":
      return 1;
      break;
    default:
      return 0;
  }
}

// @ensures result == 1
// @total
function switchStringBreakAssign(): number {
  let s = "abc";
  let r = 0;
  switch (s) {
    case "abc":
      r = 1;
      break;
    default:
      r = 2;
  }
  return r;
}

// @ensures result == 1
// @total
function switchStringDefaultMiddle(): number {
  let s = "y";
  switch (s) {
    case "x":
      return 0;
    default:
      return 1;
    case "abc":
      return 2;
  }
}

// @ensures result == 2
// @total
function switchStringDefaultMiddleMatch(): number {
  let s = "abc";
  switch (s) {
    case "x":
      return 0;
    default:
      return 1;
    case "abc":
      return 2;
  }
}

// @ensures result == 1
// @total
function switchStringMethod(): number {
  let s = "abc";
  switch (s.charAt(0)) {
    case "a":
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 1
// @total
function switchStringMethodUpper(): number {
  let s = "abc";
  switch (s.toUpperCase().charAt(0)) {
    case "A":
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 1
// @total
function switchStringIndex(): number {
  let s = "abc";
  switch (s[0]) {
    case "a":
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 1
// @total
function switchStringConcat(): number {
  let s = "abc";
  switch (s + "x") {
    case "abcx":
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 1
// @total
function switchStringLiteral(): number {
  switch ("abc") {
    case "abc":
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 2
// @total
function switchStringFallthroughDefault(): number {
  let s = "abc";
  switch (s) {
    case "abc":
    default:
      return 2;
  }
}

// @ensures result == 2
// @total
function switchStringDefaultFallthrough(): number {
  let s = "y";
  switch (s) {
    default:
    case "abc":
      return 2;
  }
}

// @ensures result == 1
// @total
function switchStringLoopRead(): number {
  let s = "abc";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  switch (s) {
    case "abc":
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 1
// @total
function switchStringCaseConcat(): number {
  let s = "abc";
  switch (s) {
    case "a" + "bc":
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 1
// @total
function switchStringCaseMethod(): number {
  let s = "abc";
  switch (s) {
    case s.charAt(0) + "bc":
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 1
// @total
function switchStringCaseMethodDirect(): number {
  let s = "ABC";
  switch (s) {
    case s.toUpperCase():
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 1
// @total
function switchStringCaseNestedMethod(): number {
  let s = "abc";
  switch (s.toUpperCase()) {
    case s.toUpperCase().charAt(0) + "BC":
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 1
// @total
function switchStringCaseConcatChain(): number {
  let s = "abc";
  switch (s) {
    case "a" + "b" + "c":
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 1
// @total
function switchStringCaseMethodConcat(): number {
  let s = "abc";
  switch (s) {
    case s.toUpperCase().charAt(0).toLowerCase() + "bc":
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 1
// @total
function switchStringCaseLoopRead(): number {
  let s = "abc";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  switch (s) {
    case s.charAt(0) + "bc":
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 1
// @total
function switchStringCaseVariable(): number {
  let s = "abc";
  let t = "abc";
  switch (s) {
    case t:
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 1
// @total
function switchStringCaseIndex(): number {
  let s = "abc";
  switch (s[0]) {
    case s[0]:
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 1
// @total
function switchStringCaseIndexLiteral(): number {
  let s = "abc";
  switch (s[0]) {
    case "a":
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 0
// @total
function switchStringCaseVariableDifferent(): number {
  let s = "abc";
  let t = "x";
  switch (s) {
    case t:
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 1
// @total
function switchStringCaseVariableLoopRead(): number {
  let s = "abc";
  let t = "abc";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  switch (s) {
    case t:
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 1
// @total
function switchStringCaseIndexLoopRead(): number {
  let s = "abc";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  switch (s[0]) {
    case s[0]:
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 1
// @total
function switchStringCaseTypedVariable(): number {
  let s = "abc";
  let t: string = s.toUpperCase();
  switch (s.toUpperCase()) {
    case t:
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 1
// @total
function switchStringCaseTypedIndex(): number {
  let s = "abc";
  let c: string = s[0];
  switch (s[0]) {
    case c:
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 1
// @total
function switchStringCaseNumberVariable(): number {
  let n = 1;
  let m = 1;
  switch (n) {
    case m:
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 1
// @total
function switchStringCaseArrayIndex(): number {
  let a: number[] = [1, 2];
  switch (a[0]) {
    case a[1]:
      return 0;
    default:
      return 1;
  }
}

// @ensures result == 1
// @total
function switchStringCaseArrayIndexMatch(): number {
  let a: number[] = [1, 2];
  switch (a[0]) {
    case a[0]:
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 1
// @total
function stringVariableEquality(): number {
  let s = "abc";
  let t = "abc";
  if (s == t) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringVariableNotEqual(): number {
  let s = "abc";
  let t = "x";
  if (s != t) {
    return 1;
  }
  return 0;
}

// @ensures result == 6
// @total
function stringVariableConcat(): number {
  let s = "abc";
  let t = "def";
  let u: string = s + t;
  return u.length;
}

// @ensures result == 1
// @total
function stringVariableConcatCompare(): number {
  let s = "abc";
  let t = "def";
  if (s + t == "abcdef") {
    return 1;
  }
  return 0;
}

// @ensures result == 7
// @total
function stringVariableConcatChain(): number {
  let s = "abc";
  let t = "def";
  let u: string = s + t + "!";
  return u.length;
}

// @ensures result == 6
// @total
function stringVariableConcatMethod(): number {
  let s = "abc";
  let t = "def";
  let u: string = s + t.toUpperCase();
  return u.length;
}

// @ensures result == 1
// @total
function stringVariableEqualityMethod(): number {
  let s = "abc";
  let t = "ABC";
  if (s.toUpperCase() == t) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringVariableEqualityIndex(): number {
  let s = "abc";
  let t = "a";
  if (s[0] == t) {
    return 1;
  }
  return 0;
}

// @ensures result == 4
// @total
function stringVariableConcatIndex(): number {
  let s = "abc";
  let t = "d";
  let u: string = s + t;
  return u.length;
}

// @ensures result == 2
// @total
function stringVariableConcatIndexChar(): number {
  let s = "abc";
  let u: string = s[0] + s[1];
  return u.length;
}

// @ensures result == 1
// @total
function stringVariableEqualityChar(): number {
  let s = "abc";
  if (s[0] == s[0]) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringVariableEqualityMethodResult(): number {
  let s = "abc";
  if (s.charAt(0) == s.charAt(0)) {
    return 1;
  }
  return 0;
}

// @ensures result == 2
// @total
function stringVariableConcatMethodResult(): number {
  let s = "abc";
  let u: string = s.charAt(0) + s.charAt(1);
  return u.length;
}

// @ensures result == 1
// @total
function stringVariableEqualityConditional(flag: boolean): number {
  let s = "abc";
  let t = "abc";
  let b: boolean = flag ? s == t : s == t;
  if (b) {
    return 1;
  }
  return 0;
}

// @ensures result == 6
// @total
function stringVariableConcatConditional(flag: boolean): number {
  let s = "abc";
  let t = "def";
  let u: string = flag ? s + t : t + s;
  return u.length;
}

// @ensures result == 1
// @total
function stringVariableEqualityLoopRead(): number {
  let s = "abc";
  let t = "abc";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  if (s == t) {
    return 1;
  }
  return 0;
}

// @ensures result == 6
// @total
function stringVariableConcatLoopRead(): number {
  let s = "abc";
  let t = "def";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  let u: string = s + t;
  return u.length;
}

// @ensures result == 1
// @total
function booleanVariableEquality(): number {
  let a = true;
  let b = true;
  if (a == b) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function booleanVariableNotEqual(): number {
  let a: boolean = true;
  let b: boolean = false;
  if ((a as boolean) != (b as boolean)) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function booleanVariableEqualityMethod(): number {
  let s = "abc";
  let b = true;
  if (b == s.startsWith("a")) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function booleanVariableEqualityConditional(flag: boolean): number {
  let a = true;
  let b = true;
  let c: boolean = flag ? a == b : a == b;
  if (c) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function booleanVariableEqualityLoopRead(): number {
  let a = true;
  let b = true;
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  if (a == b) {
    return 1;
  }
  return 0;
}

// @ensures result == 2
// @total
function stringMethodSubstr(): number {
  let s = "abc";
  let t: string = s.substr(1, 2);
  return t.length;
}

// @ensures result == 2
// @total
function stringMethodSubstrNegative(): number {
  let s = "abc";
  let t: string = s.substr(-2);
  return t.length;
}

// @ensures result == 0
// @total
function stringMethodSubstrZero(): number {
  let s = "abc";
  let t: string = s.substr(1, 0);
  return t.length;
}

// @ensures result == 0
// @total
function stringMethodSubstrOutOfBounds(): number {
  let s = "abc";
  let t: string = s.substr(5, 2);
  return t.length;
}

// @ensures result == 2
// @total
function stringMethodSubstrNegativeOutOfBounds(): number {
  let s = "abc";
  let t: string = s.substr(-5, 2);
  return t.length;
}

// @ensures result == 2
// @total
function stringMethodSubstrLongLength(): number {
  let s = "abc";
  let t: string = s.substr(1, 100);
  return t.length;
}

// @ensures result == 97
// @total
function stringMethodCodePointAt(): number {
  let s = "abc";
  return s.codePointAt(0)!;
}

// @ensures result == 3
// @total
function stringMethodNormalize(): number {
  let s = "abc";
  let t: string = s.normalize();
  return t.length;
}

// @ensures result == 4
// @total
function stringMethodTrimLeft(): number {
  let s = " abc ";
  let t: string = s.trimLeft();
  return t.length;
}

// @ensures result == 4
// @total
function stringMethodTrimRight(): number {
  let s = " abc ";
  let t: string = s.trimRight();
  return t.length;
}

// @ensures result == 3
// @total
function stringMethodSubstrConcat(): number {
  let s = "abc";
  let t: string = s.substr(1, 2) + "!";
  return t.length;
}

// @ensures result == 1
// @total
function stringMethodCodePointAtCompare(): number {
  let s = "abc";
  if (s.codePointAt(0) == 97) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodNormalizeEquality(): number {
  let s = "abc";
  if (s.normalize() == "abc") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodTrimLeftEquality(): number {
  let s = " abc ";
  if (s.trimLeft() == "abc ") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodTrimRightEquality(): number {
  let s = " abc ";
  if (s.trimRight() == " abc") {
    return 1;
  }
  return 0;
}

// @ensures result == 2
// @total
function stringMethodSubstrLoopRead(): number {
  let s = "abc";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  let t: string = s.substr(1, 2);
  return t.length;
}

// @ensures result == 97
// @total
function stringMethodCodePointAtLoopRead(): number {
  let s = "abc";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  return s.codePointAt(0)!;
}

// @ensures result == 3
// @total
function stringMethodNormalizeLoopRead(): number {
  let s = "abc";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  let t: string = s.normalize();
  return t.length;
}

// @ensures result == 4
// @total
function stringMethodTrimLeftLoopRead(): number {
  let s = " abc ";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  let t: string = s.trimLeft();
  return t.length;
}

// @ensures result == 4
// @total
function stringMethodTrimRightLoopRead(): number {
  let s = " abc ";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  let t: string = s.trimRight();
  return t.length;
}

// @ensures result == 1
// @total
function stringMethodStartsWithPosition(): number {
  let s = "abc";
  if (s.startsWith("b", 1)) {
    return 1;
  }
  return 0;
}

// @ensures result == 0
// @total
function stringMethodStartsWithPositionFalse(): number {
  let s = "abc";
  if (s.startsWith("a", 1)) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodStartsWithPositionOutOfBounds(): number {
  let s = "abc";
  if (s.startsWith("", 4)) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodStartsWithNegativePosition(): number {
  let s = "abc";
  if (s.startsWith("a", -1)) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodEndsWithPosition(): number {
  let s = "abc";
  if (s.endsWith("b", 2)) {
    return 1;
  }
  return 0;
}

// @ensures result == 0
// @total
function stringMethodEndsWithPositionFalse(): number {
  let s = "abc";
  if (s.endsWith("c", 2)) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodEndsWithNegativePosition(): number {
  let s = "abc";
  if (s.endsWith("", -1)) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodIncludesPosition(): number {
  let s = "abc";
  if (s.includes("b", 1)) {
    return 1;
  }
  return 0;
}

// @ensures result == 0
// @total
function stringMethodIncludesPositionFalse(): number {
  let s = "abc";
  if (s.includes("a", 1)) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodIncludesPositionOutOfBounds(): number {
  let s = "abc";
  if (s.includes("", 4)) {
    return 1;
  }
  return 0;
}

// @ensures result == 0
// @total
function stringMethodStartsWithPositionOutOfBoundsNonEmpty(): number {
  let s = "abc";
  if (s.startsWith("a", 4)) {
    return 1;
  }
  return 0;
}

// @ensures result == 0
// @total
function stringMethodIncludesPositionOutOfBoundsNonEmpty(): number {
  let s = "abc";
  if (s.includes("a", 4)) {
    return 1;
  }
  return 0;
}

// @ensures result == 2
// @total
function stringMethodIndexOfPosition(): number {
  let s = "abcabc";
  return s.indexOf("c", 2);
}

// @ensures result == -1
// @total
function stringMethodIndexOfPositionMissing(): number {
  let s = "abc";
  return s.indexOf("a", 1);
}

// @ensures result == 3
// @total
function stringMethodIndexOfEmptyPosition(): number {
  let s = "abc";
  return s.indexOf("", 4);
}

// @ensures result == 0
// @total
function stringMethodIndexOfNegativePosition(): number {
  let s = "abc";
  return s.indexOf("a", -1);
}

// @ensures result == 0
// @total
function stringMethodIndexOfEmptyNegativePosition(): number {
  let s = "abc";
  return s.indexOf("", -1);
}

// @ensures result == 3
// @total
function stringMethodLastIndexOfPosition(): number {
  let s = "abcabc";
  return s.lastIndexOf("abc", 4);
}

// @ensures result == 0
// @total
function stringMethodLastIndexOfPositionZero(): number {
  let s = "abcabc";
  return s.lastIndexOf("abc", 2);
}

// @ensures result == -1
// @total
function stringMethodLastIndexOfPositionMissing(): number {
  let s = "abc";
  return s.lastIndexOf("bc", 0);
}

// @ensures result == 3
// @total
function stringMethodLastIndexOfEmptyPosition(): number {
  let s = "abc";
  return s.lastIndexOf("", 4);
}

// @ensures result == 0
// @total
function stringMethodLastIndexOfNegativePosition(): number {
  let s = "abc";
  return s.lastIndexOf("a", -1);
}

// @ensures result == 0
// @total
function stringMethodLastIndexOfEmptyNegativePosition(): number {
  let s = "abc";
  return s.lastIndexOf("", -1);
}

// @ensures result == 1
// @total
function stringMethodStartsWithPositionLoopRead(): number {
  let s = "abc";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  if (s.startsWith("b", 1)) {
    return 1;
  }
  return 0;
}

// @ensures result == 2
// @total
function stringMethodIndexOfPositionLoopRead(): number {
  let s = "abcabc";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  return s.indexOf("c", 2);
}

// @ensures result == 3
// @total
function stringMethodLastIndexOfPositionLoopRead(): number {
  let s = "abcabc";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  return s.lastIndexOf("abc", 4);
}

// @ensures result == 1
// @total
function stringMethodEndsWithPositionLoopRead(): number {
  let s = "abc";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  if (s.endsWith("b", 2)) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodIncludesPositionLoopRead(): number {
  let s = "abc";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  if (s.includes("b", 1)) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodAt(): number {
  let s = "abc";
  if (s.at(0) == "a") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodAtNegative(): number {
  let s = "abc";
  if (s.at(-1) == "c") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodAtNegativeStart(): number {
  let s = "abc";
  if (s.at(-3) == "a") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodAtLength(): number {
  let s = "abc";
  let t: string = s.at(1)!;
  return t.length;
}

// @ensures result == 2
// @total
function stringMethodAtConcat(): number {
  let s = "abc";
  let t: string = s.at(0)! + s.at(-1)!;
  return t.length;
}

// @ensures result == 1
// @total
function stringMethodAtEquality(): number {
  let s = "abc";
  if (s.at(0) == s.at(-3)) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodAtLoopRead(): number {
  let s = "abc";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  if (s.at(-1) == "c") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodAtLengthLoopRead(): number {
  let s = "abc";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  let t: string = s.at(1)!;
  return t.length;
}

// @ensures result == 3
// @total
function stringMethodConcatZero(): number {
  let s = "abc";
  let t: string = s.concat();
  return t.length;
}

// @ensures result == 6
// @total
function stringMethodConcatMultiple(): number {
  let s = "abc";
  let t: string = s.concat("d", "e", "f");
  return t.length;
}

// @ensures result == 6
// @total
function stringMethodConcatVariable(): number {
  let s = "abc";
  let t = "def";
  let u: string = s.concat(t);
  return u.length;
}

// @ensures result == 7
// @total
function stringMethodConcatMixed(): number {
  let s = "abc";
  let t = "def";
  let u: string = s.concat(t, "!");
  return u.length;
}

// @ensures result == 6
// @total
function stringMethodConcatLoopRead(): number {
  let s = "abc";
  let t = "def";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  let u: string = s.concat(t);
  return u.length;
}

// @ensures result == 1
// @total
function stringMethodReplaceDollarSearch(): number {
  let s = "a$c";
  let t: string = s.replace("$", "x");
  if (t == "axc") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodReplaceAllDollarSearch(): number {
  let s = "a$c$";
  let t: string = s.replaceAll("$", "x");
  if (t == "axcx") {
    return 1;
  }
  return 0;
}

// @ensures result == 3
// @total
function stringMethodNormalizeNfc(): number {
  let s = "abc";
  let t: string = s.normalize("NFC");
  return t.length;
}

// @ensures result == 3
// @total
function stringMethodNormalizeNfd(): number {
  let s = "abc";
  let t: string = s.normalize("NFD");
  return t.length;
}

// @ensures result == 3
// @total
function stringMethodNormalizeNfkc(): number {
  let s = "abc";
  let t: string = s.normalize("NFKC");
  return t.length;
}

// @ensures result == 3
// @total
function stringMethodNormalizeNfkd(): number {
  let s = "abc";
  let t: string = s.normalize("NFKD");
  return t.length;
}

// @ensures result == 3
// @total
function stringMethodNormalizeFormVariable(): number {
  let s = "abc";
  let f = "NFC";
  let t: string = s.normalize(f);
  return t.length;
}

// @ensures result == 3
// @total
function stringMethodNormalizeFormLoopRead(): number {
  let s = "abc";
  let f = "NFC";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  let t: string = s.normalize(f);
  return t.length;
}

// @ensures result == 1
// @total
function stringMethodNormalizeFormEquality(): number {
  let s = "abc";
  if (s.normalize("NFC") == "abc") {
    return 1;
  }
  return 0;
}

// @ensures result == 4
// @total
function stringMethodNormalizeFormConcat(): number {
  let s = "abc";
  let t: string = s.normalize("NFC") + "!";
  return t.length;
}

// @ensures result == 1
// @total
function stringMethodReplaceAmpersand(): number {
  let s = "abc";
  let t: string = s.replace("b", "$&");
  if (t == "abc") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodReplaceDollarDollar(): number {
  let s = "abc";
  let t: string = s.replace("b", "$$");
  if (t == "a$c") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodReplacePrefix(): number {
  let s = "abc";
  let t: string = s.replace("b", "$`");
  if (t == "aac") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodReplaceSuffix(): number {
  let s = "abc";
  let t: string = s.replace("b", "$'");
  if (t == "acc") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodReplaceDigitLiteral(): number {
  let s = "abc";
  let t: string = s.replace("b", "$1");
  if (t == "a$1c") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodReplaceAngleLiteral(): number {
  let s = "abc";
  let t: string = s.replace("b", "$<x>");
  if (t == "a$<x>c") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodReplaceAllAmpersand(): number {
  let s = "abcabc";
  let t: string = s.replaceAll("b", "$&");
  if (t == "abcabc") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodReplaceAllDollarDollar(): number {
  let s = "abcabc";
  let t: string = s.replaceAll("b", "$$");
  if (t == "a$ca$c") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodReplaceAllPrefix(): number {
  let s = "abcabc";
  let t: string = s.replaceAll("b", "$`");
  if (t == "aacaabcac") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodReplaceAllSuffix(): number {
  let s = "abcabc";
  let t: string = s.replaceAll("b", "$'");
  if (t == "acabccacc") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodReplaceAllDigitLiteral(): number {
  let s = "abcabc";
  let t: string = s.replaceAll("b", "$1");
  if (t == "a$1ca$1c") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodReplaceAllAngleLiteral(): number {
  let s = "abcabc";
  let t: string = s.replaceAll("b", "$<x>");
  if (t == "a$<x>ca$<x>c") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodReplaceEmptyAmpersand(): number {
  let s = "abc";
  let t: string = s.replace("", "$&");
  if (t == "abc") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodReplaceEmptyPrefix(): number {
  let s = "abc";
  let t: string = s.replace("", "$`");
  if (t == "abc") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodReplaceEmptySuffix(): number {
  let s = "abc";
  let t: string = s.replace("", "$'");
  if (t == "abcabc") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodReplaceEmptyDollarDollar(): number {
  let s = "abc";
  let t: string = s.replace("", "$$");
  if (t == "$abc") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodReplaceAllEmptyAmpersand(): number {
  let s = "abc";
  let t: string = s.replaceAll("", "$&");
  if (t == "abc") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodReplaceAllEmptyPrefix(): number {
  let s = "abc";
  let t: string = s.replaceAll("", "$`");
  if (t == "aababcabc") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodReplaceAllEmptySuffix(): number {
  let s = "abc";
  let t: string = s.replaceAll("", "$'");
  if (t == "abcabcbcc") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodReplaceAllEmptyDollarDollar(): number {
  let s = "abc";
  let t: string = s.replaceAll("", "$$");
  if (t == "$a$b$c$") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodReplacePatternVariable(): number {
  let s = "abc";
  let r = "$&";
  let t: string = s.replace("b", r);
  if (t == "abc") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodReplaceAllPatternVariable(): number {
  let s = "abcabc";
  let r = "$$";
  let t: string = s.replaceAll("b", r);
  if (t == "a$ca$c") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodReplacePatternConcat(): number {
  let s = "abc";
  let t: string = s.replace("b", "$" + "&");
  if (t == "abc") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodReplaceAllPatternConcat(): number {
  let s = "abcabc";
  let t: string = s.replaceAll("b", "$" + "&");
  if (t == "abcabc") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodReplacePatternLoopRead(): number {
  let s = "abc";
  let r = "$&";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  let t: string = s.replace("b", r);
  if (t == "abc") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringMethodReplaceAllPatternLoopRead(): number {
  let s = "abcabc";
  let r = "$$";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  let t: string = s.replaceAll("b", r);
  if (t == "a$ca$c") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringArrayLiteral(): number {
  let a: string[] = ["a", "b"];
  if (a[0] == "a") {
    return 1;
  }
  return 0;
}

// @ensures result == 2
// @total
function stringArrayLiteralLength(): number {
  let a: string[] = ["a", "b"];
  return a.length;
}

// @ensures result == 1
// @total
function stringArrayLiteralIndex(): number {
  let a: string[] = ["a", "b"];
  return a[1].length;
}

// @ensures result == 2
// @total
function stringArrayLiteralConcat(): number {
  let a: string[] = ["a", "b"];
  let t: string = a[0] + a[1];
  return t.length;
}

// @ensures result == 1
// @total
function stringArrayLiteralEquality(): number {
  let a: string[] = ["a", "a"];
  if (a[0] == a[1]) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringArrayLiteralMethod(): number {
  let a: string[] = ["abc", "def"];
  if (a[0].startsWith("a")) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringArrayLiteralMethodNumber(): number {
  let a: string[] = ["abc", "def"];
  return a[0].indexOf("b");
}

// @ensures result == 3
// @total
function stringArrayLiteralMethodString(): number {
  let a: string[] = ["abc", "def"];
  let t: string = a[0].toUpperCase();
  return t.length;
}

// @ensures result == 2
// @total
function stringArrayLiteralLoopRead(): number {
  let a: string[] = ["a", "b"];
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  return a.length;
}

// @ensures result == 1
// @total
function stringArrayLiteralIndexLoopRead(): number {
  let a: string[] = ["a", "b"];
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  if (a[0] == "a") {
    return 1;
  }
  return 0;
}

// @ensures result == 2
// @total
function stringSplitLiteral(): number {
  let s = "a,b";
  let parts: string[] = s.split(",");
  return parts.length;
}

// @ensures result == 1
// @total
function stringSplitLiteralIndex(): number {
  let s = "a,b";
  let parts: string[] = s.split(",");
  if (parts[0] == "a") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringSplitLiteralSecond(): number {
  let s = "a,b";
  let parts: string[] = s.split(",");
  if (parts[1] == "b") {
    return 1;
  }
  return 0;
}

// @ensures result == 3
// @total
function stringSplitEmptySeparator(): number {
  let s = "abc";
  let parts: string[] = s.split("");
  return parts.length;
}

// @ensures result == 1
// @total
function stringSplitEmptySeparatorIndex(): number {
  let s = "abc";
  let parts: string[] = s.split("");
  if (parts[1] == "b") {
    return 1;
  }
  return 0;
}

// @ensures result == 2
// @total
function stringSplitLimit(): number {
  let s = "a,b,c";
  let parts: string[] = s.split(",", 2);
  return parts.length;
}

// @ensures result == 0
// @total
function stringSplitLimitZero(): number {
  let s = "a,b,c";
  let parts: string[] = s.split(",", 0);
  return parts.length;
}

// @ensures result == 1
// @total
function stringSplitNoSeparator(): number {
  let s = "abc";
  let parts: string[] = s.split("z");
  return parts.length;
}

// @ensures result == 1
// @total
function stringSplitNoSeparatorIndex(): number {
  let s = "abc";
  let parts: string[] = s.split("z");
  if (parts[0] == "abc") {
    return 1;
  }
  return 0;
}

// @ensures result == 2
// @total
function stringSplitVariableSeparator(): number {
  let s = "a,b";
  let sep = ",";
  let parts: string[] = s.split(sep);
  return parts.length;
}

// @ensures result == 2
// @total
function stringSplitInferredType(): number {
  let s = "a,b";
  let parts = s.split(",");
  return parts.length;
}

// @ensures result == 1
// @total
function stringSplitInferredIndex(): number {
  let s = "a,b";
  let parts = s.split(",");
  if (parts[0] == "a") {
    return 1;
  }
  return 0;
}

// @ensures result == 2
// @total
function stringSplitConcat(): number {
  let s = "a,b";
  let parts: string[] = s.split(",");
  let t: string = parts[0] + parts[1];
  return t.length;
}

// @ensures result == 1
// @total
function stringSplitEquality(): number {
  let s = "a,a";
  let parts: string[] = s.split(",");
  if (parts[0] == parts[1]) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringSplitMethod(): number {
  let s = "abc,def";
  let parts: string[] = s.split(",");
  if (parts[0].startsWith("a")) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringSplitMethodNumber(): number {
  let s = "abc,def";
  let parts: string[] = s.split(",");
  return parts[0].indexOf("b");
}

// @ensures result == 3
// @total
function stringSplitMethodString(): number {
  let s = "abc,def";
  let parts: string[] = s.split(",");
  let t: string = parts[0].toUpperCase();
  return t.length;
}

// @ensures result == 2
// @total
function stringSplitLoopRead(): number {
  let s = "a,b";
  let parts: string[] = s.split(",");
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  return parts.length;
}

// @ensures result == 1
// @total
function stringSplitIndexLoopRead(): number {
  let s = "a,b";
  let parts: string[] = s.split(",");
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  if (parts[0] == "a") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringSplitSwitch(): number {
  let s = "a,b";
  let parts: string[] = s.split(",");
  switch (parts[0]) {
    case "a":
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 1
// @total
function stringSplitSwitchVariable(): number {
  let s = "a,b";
  let parts: string[] = s.split(",");
  let t = "a";
  switch (parts[0]) {
    case t:
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 1
// @total
function stringSplitSwitchIndex(): number {
  let s = "a,a";
  let parts: string[] = s.split(",");
  switch (parts[0]) {
    case parts[1]:
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 2
// @total
function stringArrayAssignment(): number {
  let a: string[] = ["a"];
  a = ["b", "c"];
  return a.length;
}

// @ensures result == 1
// @total
function stringArrayAssignmentIndex(): number {
  let a: string[] = ["a"];
  a = ["b", "c"];
  if (a[0] == "b") {
    return 1;
  }
  return 0;
}

// @ensures result == 2
// @total
function stringArrayAssignmentLoopRead(): number {
  let a: string[] = ["a"];
  a = ["b", "c"];
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  return a.length;
}

// @ensures result == 2
// @total
function stringArrayAssignmentConditional(flag: boolean): number {
  let a: string[] = ["a"];
  if (flag) {
    a = ["b", "c"];
  } else {
    a = ["d", "e"];
  }
  return a.length;
}

// @ensures result == 2
// @total
function stringArrayAssignmentConditionalExpression(flag: boolean): number {
  let a: string[] = ["a"];
  a = flag ? ["b", "c"] : ["d", "e"];
  return a.length;
}

// @ensures result == 2
// @total
function stringArrayAssignmentSplit(): number {
  let s = "a,b";
  let a: string[] = ["x"];
  a = s.split(",");
  return a.length;
}

// @ensures result == 1
// @total
function stringArrayAssignmentSplitIndex(): number {
  let s = "a,b";
  let a: string[] = ["x"];
  a = s.split(",");
  if (a[0] == "a") {
    return 1;
  }
  return 0;
}

// @ensures result == 2
// @total
function stringArrayAssignmentSplitLoopRead(): number {
  let s = "a,b";
  let a: string[] = ["x"];
  a = s.split(",");
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  return a.length;
}

// @ensures result == 2
// @total
function stringArrayAssignmentSplitConditional(flag: boolean): number {
  let s = "a,b";
  let a: string[] = ["x"];
  if (flag) {
    a = s.split(",");
  } else {
    a = s.split(",");
  }
  return a.length;
}

// @ensures result == 2
// @total
function stringArrayAssignmentSplitConditionalExpression(flag: boolean): number {
  let s = "a,b";
  let a: string[] = ["x"];
  a = flag ? s.split(",") : s.split(",");
  return a.length;
}

// @ensures result == 1
// @total
function stringArrayElementAssignment(): number {
  let a: string[] = ["a", "b"];
  a[0] = "c";
  if (a[0] == "c") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringArrayElementAssignmentSecond(): number {
  let a: string[] = ["a", "b"];
  a[1] = "c";
  if (a[1] == "c") {
    return 1;
  }
  return 0;
}

// @ensures result == 2
// @total
function stringArrayElementAssignmentLength(): number {
  let a: string[] = ["a", "b"];
  a[0] = "c";
  return a.length;
}

// @ensures result == 2
// @total
function stringArrayElementAssignmentConcat(): number {
  let a: string[] = ["a", "b"];
  a[0] = "c";
  let t: string = a[0] + a[1];
  return t.length;
}

// @ensures result == 1
// @total
function stringArrayElementAssignmentMethod(): number {
  let a: string[] = ["a", "b"];
  a[0] = "abc";
  if (a[0].startsWith("a")) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringArrayElementAssignmentVariable(): number {
  let a: string[] = ["a", "b"];
  let s = "c";
  a[0] = s;
  if (a[0] == "c") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringArrayElementAssignmentConcatValue(): number {
  let a: string[] = ["a", "b"];
  let s = "c";
  a[0] = s + "d";
  if (a[0] == "cd") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringArrayElementAssignmentMethodValue(): number {
  let a: string[] = ["a", "b"];
  let s = "c";
  a[0] = s.toUpperCase();
  if (a[0] == "C") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringArrayElementAssignmentIndexValue(): number {
  let a: string[] = ["a", "b"];
  a[0] = a[1];
  if (a[0] == "b") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringArrayElementAssignmentSplitValue(): number {
  let s = "a,b";
  let parts: string[] = s.split(",");
  let a: string[] = ["x", "y"];
  a[0] = parts[1];
  if (a[0] == "b") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringArrayElementAssignmentLoopRead(): number {
  let a: string[] = ["a", "b"];
  a[0] = "c";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  if (a[0] == "c") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringArrayElementAssignmentConditional(flag: boolean): number {
  let a: string[] = ["a", "b"];
  if (flag) {
    a[0] = "c";
  } else {
    a[0] = "d";
  }
  if (a[0] == "c" || a[0] == "d") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringArrayElementAssignmentSwitch(): number {
  let a: string[] = ["a", "b"];
  a[0] = "c";
  switch (a[0]) {
    case "c":
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 2
// @total
function stringArrayElementAssignmentSplit(): number {
  let s = "a,b";
  let a: string[] = s.split(",");
  a[0] = "c";
  return a.length;
}

// @ensures result == 1
// @total
function stringArrayElementAssignmentSplitIndex(): number {
  let s = "a,b";
  let a: string[] = s.split(",");
  a[0] = "c";
  if (a[0] == "c") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringArrayElementAssignmentSplitSecond(): number {
  let s = "a,b";
  let a: string[] = s.split(",");
  a[1] = "c";
  if (a[1] == "c") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringArrayElementAssignmentSplitLoopRead(): number {
  let s = "a,b";
  let a: string[] = s.split(",");
  a[0] = "c";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  if (a[0] == "c") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringArrayElementAssignmentSplitConditional(flag: boolean): number {
  let s = "a,b";
  let a: string[] = s.split(",");
  if (flag) {
    a[0] = "c";
  } else {
    a[0] = "d";
  }
  if (a[0] == "c" || a[0] == "d") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringArrayElementAssignmentSplitSwitch(): number {
  let s = "a,b";
  let a: string[] = s.split(",");
  a[0] = "c";
  switch (a[0]) {
    case "c":
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 2
// @total
function stringArrayElementAssignmentSplitConcat(): number {
  let s = "a,b";
  let a: string[] = s.split(",");
  a[0] = "c";
  let t: string = a[0] + a[1];
  return t.length;
}

// @ensures result == 1
// @total
function stringArrayElementAssignmentSplitMethod(): number {
  let s = "a,b";
  let a: string[] = s.split(",");
  a[0] = "abc";
  if (a[0].startsWith("a")) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringArrayElementAssignmentSplitVariable(): number {
  let s = "a,b";
  let a: string[] = s.split(",");
  let t = "c";
  a[0] = t;
  if (a[0] == "c") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringArrayElementAssignmentSplitConcatValue(): number {
  let s = "a,b";
  let a: string[] = s.split(",");
  let t = "c";
  a[0] = t + "d";
  if (a[0] == "cd") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringArrayElementAssignmentSplitMethodValue(): number {
  let s = "a,b";
  let a: string[] = s.split(",");
  let t = "c";
  a[0] = t.toUpperCase();
  if (a[0] == "C") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringArrayElementAssignmentSplitIndexValue(): number {
  let s = "a,b";
  let a: string[] = s.split(",");
  a[0] = a[1];
  if (a[0] == "b") {
    return 1;
  }
  return 0;
}

// @ensures result == 2
// @total
function forOfStringLiteral(): number {
  let count = 0;
  for (const x of ["a", "b"]) {
    if (x == "a" || x == "b") {
      count = count + 1;
    }
  }
  return count;
}

// @ensures result == 3
// @total
function forOfStringLiteralLength(): number {
  let sum = 0;
  for (const x of ["a", "bc"]) {
    sum = sum + x.length;
  }
  return sum;
}

// @ensures result == 1
// @total
function forOfStringLiteralMethod(): number {
  let count = 0;
  for (const x of ["abc", "def"]) {
    if (x.startsWith("a")) {
      count = count + 1;
    }
  }
  return count;
}

// @ensures result == 0
// @total
function forOfStringLiteralMethodNumber(): number {
  let sum = 0;
  for (const x of ["abc", "def"]) {
    sum = sum + x.indexOf("b");
  }
  return sum;
}

// @ensures result == 6
// @total
function forOfStringLiteralMethodString(): number {
  let sum = 0;
  for (const x of ["abc", "def"]) {
    let t: string = x.toUpperCase();
    sum = sum + t.length;
  }
  return sum;
}

// @ensures result == 4
// @total
function forOfStringLiteralConcat(): number {
  let sum = 0;
  for (const x of ["a", "b"]) {
    let t: string = x + "!";
    sum = sum + t.length;
  }
  return sum;
}

// @ensures result == 2
// @total
function forOfStringLiteralIndex(): number {
  let sum = 0;
  for (const x of ["ab", "cd"]) {
    let c: string = x[0];
    sum = sum + c.length;
  }
  return sum;
}

// @ensures result == 1
// @total
function forOfStringLiteralBreak(): number {
  let count = 0;
  for (const x of ["a", "b"]) {
    if (x == "b") {
      break;
    }
    count = count + 1;
  }
  return count;
}

// @ensures result == 1
// @total
function forOfStringLiteralContinue(): number {
  let count = 0;
  for (const x of ["a", "b"]) {
    if (x == "a") {
      continue;
    }
    count = count + 1;
  }
  return count;
}

// @ensures result == 1
// @total
function forOfStringLiteralSwitch(): number {
  let count = 0;
  for (const x of ["a", "b"]) {
    switch (x) {
      case "a":
        count = count + 1;
        break;
      default:
        break;
    }
  }
  return count;
}

// @ensures result == 2
// @total
function forOfStringLiteralVariable(): number {
  let a = "a";
  let b = "b";
  let count = 0;
  for (const x of [a, b]) {
    if (x == "a" || x == "b") {
      count = count + 1;
    }
  }
  return count;
}

// @ensures result == 2
// @total
function forOfStringLiteralConcatElement(): number {
  let a = "a";
  let count = 0;
  for (const x of [a + "!", "b!"]) {
    if (x == "a!" || x == "b!") {
      count = count + 1;
    }
  }
  return count;
}

// @ensures result == 2
// @total
function forOfStringLiteralMethodElement(): number {
  let a = "a";
  let count = 0;
  for (const x of [a.toUpperCase(), "B"]) {
    if (x == "A" || x == "B") {
      count = count + 1;
    }
  }
  return count;
}

// @ensures result == 2
// @total
function forOfStringLiteralIndexElement(): number {
  let a = "ab";
  let count = 0;
  for (const x of [a[0], "c"]) {
    if (x == "a" || x == "c") {
      count = count + 1;
    }
  }
  return count;
}

// @ensures result == 2
// @total
function forOfStringLiteralAnnotated(): number {
  let count = 0;
  for (const x of ["a", "b"]) {
    if (x == "a" || x == "b") {
      count = count + 1;
    }
  }
  return count;
}

// @ensures result == 2
// @total
function forOfStringLiteralLoopRead(): number {
  let count = 0;
  for (const x of ["a", "b"]) {
    if (x == "a" || x == "b") {
      count = count + 1;
    }
  }
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  return count;
}

// @ensures result == 2
// @total
function forOfStringLiteralNested(): number {
  let count = 0;
  for (const x of ["a", "b"]) {
    for (const y of ["a", "b"]) {
      if (x == y) {
        count = count + 1;
      }
    }
  }
  return count;
}

// @ensures result == 2
// @total
function forOfStringLiteralNestedBreak(): number {
  let count = 0;
  for (const x of ["a", "b"]) {
    for (const y of ["a", "b"]) {
      if (x == y) {
        count = count + 1;
        break;
      }
    }
  }
  return count;
}

// @ensures result == 2
// @total
function forOfStringLiteralNestedBreakInner(): number {
  let count = 0;
  for (const x of ["a", "b"]) {
    for (const y of ["a", "b"]) {
      if (x == y) {
        count = count + 1;
        break;
      }
    }
  }
  return count;
}

// @ensures result == 2
// @total
function stringSplitNestedLiteral(): number {
  let parts: string[] = "a,b".split(",");
  return parts.length;
}

// @ensures result == 1
// @total
function stringSplitNestedLiteralIndex(): number {
  let parts: string[] = "a,b".split(",");
  if (parts[0] == "a") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringSplitNestedLiteralSecond(): number {
  let parts: string[] = "a,b".split(",");
  if (parts[1] == "b") {
    return 1;
  }
  return 0;
}

// @ensures result == 2
// @total
function stringSplitNestedLiteralLimit(): number {
  let parts: string[] = "a,b,c".split(",", 2);
  return parts.length;
}

// @ensures result == 3
// @total
function stringSplitNestedLiteralEmptySeparator(): number {
  let parts: string[] = "abc".split("");
  return parts.length;
}

// @ensures result == 1
// @total
function stringSplitNestedLiteralNoSeparator(): number {
  let parts: string[] = "abc".split("z");
  return parts.length;
}

// @ensures result == 1
// @total
function stringSplitNestedLiteralNoSeparatorIndex(): number {
  let parts: string[] = "abc".split("z");
  if (parts[0] == "abc") {
    return 1;
  }
  return 0;
}

// @ensures result == 0
// @total
function stringSplitNestedLiteralLimitZero(): number {
  let parts: string[] = "a,b,c".split(",", 0);
  return parts.length;
}

// @ensures result == 1
// @total
function stringSplitNestedLiteralEmptyString(): number {
  let parts: string[] = "".split(",");
  return parts.length;
}

// @ensures result == 0
// @total
function stringSplitNestedLiteralEmptyStringEmptySeparator(): number {
  let parts: string[] = "".split("");
  return parts.length;
}

// @ensures result == 3
// @total
function stringSplitNestedLiteralTrailing(): number {
  let parts: string[] = "a,b,".split(",");
  return parts.length;
}

// @ensures result == 1
// @total
function stringSplitNestedLiteralNoMatch(): number {
  let parts: string[] = "abc".split("x");
  return parts.length;
}

// @ensures result == 2
// @total
function stringSplitNestedLiteralVariableSeparator(): number {
  let sep = ",";
  let parts: string[] = "a,b".split(sep);
  return parts.length;
}

// @ensures result == 1
// @total
function stringSplitNestedLiteralVariableSeparatorIndex(): number {
  let sep = ",";
  let parts: string[] = "a,b".split(sep);
  if (parts[0] == "a") {
    return 1;
  }
  return 0;
}

// @ensures result == 2
// @total
function stringSplitNestedLiteralInferred(): number {
  let parts = "a,b".split(",");
  return parts.length;
}

// @ensures result == 1
// @total
function stringSplitNestedLiteralInferredIndex(): number {
  let parts = "a,b".split(",");
  if (parts[0] == "a") {
    return 1;
  }
  return 0;
}

// @ensures result == 2
// @total
function stringSplitNestedLiteralConcat(): number {
  let parts: string[] = "a,b".split(",");
  let t: string = parts[0] + parts[1];
  return t.length;
}

// @ensures result == 1
// @total
function stringSplitNestedLiteralEquality(): number {
  let parts: string[] = "a,a".split(",");
  if (parts[0] == parts[1]) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringSplitNestedLiteralMethod(): number {
  let parts: string[] = "abc,def".split(",");
  if (parts[0].startsWith("a")) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringSplitNestedLiteralMethodNumber(): number {
  let parts: string[] = "abc,def".split(",");
  return parts[0].indexOf("b");
}

// @ensures result == 3
// @total
function stringSplitNestedLiteralMethodString(): number {
  let parts: string[] = "abc,def".split(",");
  let t: string = parts[0].toUpperCase();
  return t.length;
}

// @ensures result == 2
// @total
function stringSplitNestedLiteralLoopRead(): number {
  let parts: string[] = "a,b".split(",");
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  return parts.length;
}

// @ensures result == 1
// @total
function stringSplitNestedLiteralIndexLoopRead(): number {
  let parts: string[] = "a,b".split(",");
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  if (parts[0] == "a") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringSplitNestedLiteralSwitch(): number {
  let parts: string[] = "a,b".split(",");
  switch (parts[0]) {
    case "a":
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 1
// @total
function stringSplitNestedLiteralSwitchVariable(): number {
  let parts: string[] = "a,b".split(",");
  let t = "a";
  switch (parts[0]) {
    case t:
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 1
// @total
function stringSplitNestedLiteralSwitchIndex(): number {
  let parts: string[] = "a,a".split(",");
  switch (parts[0]) {
    case parts[1]:
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 2
// @total
function stringSplitNestedLiteralAssignment(): number {
  let parts: string[] = ["x"];
  parts = "a,b".split(",");
  return parts.length;
}

// @ensures result == 1
// @total
function stringSplitNestedLiteralAssignmentIndex(): number {
  let parts: string[] = ["x"];
  parts = "a,b".split(",");
  if (parts[0] == "a") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringSplitNestedLiteralElementAssignment(): number {
  let parts: string[] = "a,b".split(",");
  parts[0] = "c";
  if (parts[0] == "c") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringSplitNestedLiteralElementAssignmentSecond(): number {
  let parts: string[] = "a,b".split(",");
  parts[1] = "c";
  if (parts[1] == "c") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringSplitNestedLiteralElementAssignmentLoopRead(): number {
  let parts: string[] = "a,b".split(",");
  parts[0] = "c";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  if (parts[0] == "c") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringSplitNestedLiteralElementAssignmentSwitch(): number {
  let parts: string[] = "a,b".split(",");
  parts[0] = "c";
  switch (parts[0]) {
    case "c":
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 2
// @total
function stringSplitNestedLiteralElementAssignmentConcat(): number {
  let parts: string[] = "a,b".split(",");
  parts[0] = "c";
  let t: string = parts[0] + parts[1];
  return t.length;
}

// @ensures result == 1
// @total
function stringSplitNestedLiteralElementAssignmentMethod(): number {
  let parts: string[] = "a,b".split(",");
  parts[0] = "abc";
  if (parts[0].startsWith("a")) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringSplitResultIndex(): number {
  if ("a,b".split(",")[0] == "a") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringSplitResultIndexSecond(): number {
  if ("a,b".split(",")[1] == "b") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringSplitResultIndexLength(): number {
  return "a,b".split(",")[0].length;
}

// @ensures result == 2
// @total
function stringSplitResultIndexConcat(): number {
  let t: string = "a,b".split(",")[0] + "x";
  return t.length;
}

// @ensures result == 1
// @total
function stringSplitResultIndexMethod(): number {
  if ("abc,def".split(",")[0].startsWith("a")) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringSplitResultIndexMethodNumber(): number {
  return "abc,def".split(",")[0].indexOf("b");
}

// @ensures result == 3
// @total
function stringSplitResultIndexMethodString(): number {
  let t: string = "abc,def".split(",")[0].toUpperCase();
  return t.length;
}

// @ensures result == 1
// @total
function stringSplitResultIndexVariable(): number {
  let s = "a,b";
  if (s.split(",")[0] == "a") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringSplitResultIndexVariableSecond(): number {
  let s = "a,b";
  if (s.split(",")[1] == "b") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringSplitResultIndexVariableLength(): number {
  let s = "a,b";
  return s.split(",")[0].length;
}

// @ensures result == 2
// @total
function stringSplitResultIndexVariableConcat(): number {
  let s = "a,b";
  let t: string = s.split(",")[0] + "x";
  return t.length;
}

// @ensures result == 1
// @total
function stringSplitResultIndexVariableMethod(): number {
  let s = "abc,def";
  if (s.split(",")[0].startsWith("a")) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringSplitResultIndexVariableMethodNumber(): number {
  let s = "abc,def";
  return s.split(",")[0].indexOf("b");
}

// @ensures result == 3
// @total
function stringSplitResultIndexVariableMethodString(): number {
  let s = "abc,def";
  let t: string = s.split(",")[0].toUpperCase();
  return t.length;
}

// @ensures result == 1
// @total
function stringSplitResultIndexParts(): number {
  let parts: string[] = "a,b".split(",");
  if (parts[0].split(",")[0] == "a") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringSplitResultIndexPartsSecond(): number {
  let parts: string[] = "a,b".split(",");
  if (parts[1].split(",")[0] == "b") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringSplitResultIndexPartsLength(): number {
  let parts: string[] = "a,b".split(",");
  return parts[0].split(",")[0].length;
}

// @ensures result == 2
// @total
function stringSplitResultIndexPartsConcat(): number {
  let parts: string[] = "a,b".split(",");
  let t: string = parts[0].split(",")[0] + "x";
  return t.length;
}

// @ensures result == 1
// @total
function stringSplitResultIndexPartsMethod(): number {
  let parts: string[] = "abc,def".split(",");
  if (parts[0].split(",")[0].startsWith("a")) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringSplitResultIndexPartsMethodNumber(): number {
  let parts: string[] = "abc,def".split(",");
  return parts[0].split(",")[0].indexOf("b");
}

// @ensures result == 3
// @total
function stringSplitResultIndexPartsMethodString(): number {
  let parts: string[] = "abc,def".split(",");
  let t: string = parts[0].split(",")[0].toUpperCase();
  return t.length;
}

// @ensures result == 1
// @total
function stringSplitResultIndexUpper(): number {
  let s = "a,b";
  if (s.toUpperCase().split(",")[0] == "A") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringSplitResultIndexUpperSecond(): number {
  let s = "a,b";
  if (s.toUpperCase().split(",")[1] == "B") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringSplitResultIndexUpperLength(): number {
  let s = "a,b";
  return s.toUpperCase().split(",")[0].length;
}

// @ensures result == 2
// @total
function stringSplitResultIndexUpperConcat(): number {
  let s = "a,b";
  let t: string = s.toUpperCase().split(",")[0] + "x";
  return t.length;
}

// @ensures result == 1
// @total
function stringSplitResultIndexUpperMethod(): number {
  let s = "abc,def";
  if (s.toUpperCase().split(",")[0].startsWith("A")) {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringSplitResultIndexUpperMethodNumber(): number {
  let s = "abc,def";
  return s.toUpperCase().split(",")[0].indexOf("B");
}

// @ensures result == 3
// @total
function stringSplitResultIndexUpperMethodString(): number {
  let s = "abc,def";
  let t: string = s.toUpperCase().split(",")[0].toLowerCase();
  return t.length;
}

// @ensures result == 1
// @total
function stringSplitResultIndexLoopRead(): number {
  let s = "a,b";
  let sum = 0;
  // @decreases 4 - sum
  while (sum < 3) {
    sum = sum + 1;
  }
  if (s.split(",")[0] == "a") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringSplitResultIndexSwitch(): number {
  let s = "a,b";
  switch (s.split(",")[0]) {
    case "a":
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 1
// @total
function stringSplitResultIndexSwitchVariable(): number {
  let s = "a,b";
  let t = "a";
  switch (s.split(",")[0]) {
    case t:
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 1
// @total
function stringSplitResultIndexSwitchIndex(): number {
  let s = "a,a";
  switch (s.split(",")[0]) {
    case s.split(",")[1]:
      return 1;
    default:
      return 0;
  }
}

// @ensures result == 1
// @total
function stringSplitResultIndexAssignment(): number {
  let x: string = "b";
  x = "a,b".split(",")[0];
  if (x == "a") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringSplitResultIndexAssignmentVariable(): number {
  let s = "a,b";
  let x: string = "b";
  x = s.split(",")[0];
  if (x == "a") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringSplitResultIndexAssignmentParts(): number {
  let parts: string[] = "a,b".split(",");
  let x: string = "b";
  x = parts[0].split(",")[0];
  if (x == "a") {
    return 1;
  }
  return 0;
}

// @ensures result == 1
// @total
function stringSplitResultIndexAssignmentUpper(): number {
  let s = "a,b";
  let x: string = "b";
  x = s.toUpperCase().split(",")[0];
  if (x == "A") {
    return 1;
  }
  return 0;
}
