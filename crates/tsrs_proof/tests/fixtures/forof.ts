// @ensures result == 6
// @total
function forOfArrayVariableSum(): number {
  let a: number[] = [1, 2, 3];
  let sum = 0;
  for (const x of a) {
    sum = sum + x;
  }
  return sum;
}

// @ensures result == 3
// @total
function forOfArrayVariableBreak(): number {
  let a: number[] = [1, 2, 3];
  let sum = 0;
  for (const x of a) {
    sum = sum + x;
    if (x == 2) {
      break;
    }
  }
  return sum;
}

// @ensures result == 4
// @total
function forOfArrayVariableContinue(): number {
  let a: number[] = [1, 2, 3];
  let sum = 0;
  for (const x of a) {
    if (x == 2) {
      continue;
    }
    sum = sum + x;
  }
  return sum;
}

// @ensures result == 2
// @total
function forOfArrayVariableReturn(): number {
  let a: number[] = [1, 2, 3];
  for (const x of a) {
    if (x == 2) {
      return x;
    }
  }
  return 0;
}

// @ensures result == 0
// @total
function forOfArrayVariableEmpty(): number {
  let a: number[] = [];
  let sum = 0;
  for (const x of a) {
    sum = sum + x;
  }
  return sum;
}

// @ensures result == 1 + x
// @total
function forOfArrayVariableParam(x: number): number {
  let a: number[] = [1, x];
  let sum = 0;
  for (const y of a) {
    sum = sum + y;
  }
  return sum;
}

// @ensures result == 20
// @total
function forOfArrayVariableNested(): number {
  let a: number[] = [1, 2];
  let b: number[] = [3, 4];
  let sum = 0;
  for (const x of a) {
    for (const y of b) {
      sum = sum + x + y;
    }
  }
  return sum;
}

// @ensures result == 6
// @total
function forOfArrayVariableNestedBreak(): number {
  let a: number[] = [1, 2];
  let b: number[] = [3, 4];
  let sum = 0;
  for (const x of a) {
    for (const y of b) {
      sum = sum + y;
      break;
    }
    if (x == 2) {
      break;
    }
  }
  return sum;
}

// @ensures result == 9
// @total
function forOfArrayVariableNestedContinue(): number {
  let a: number[] = [1, 2];
  let b: number[] = [3, 4];
  let sum = 0;
  for (const x of a) {
    for (const y of b) {
      if (y == 4) {
        continue;
      }
      sum = sum + x + y;
    }
  }
  return sum;
}

// @ensures result == 13
// @total
function forOfArrayVariableBreakGuard(): number {
  let a: number[] = [1, 2, 3];
  let sum = 0;
  for (const x of a) {
    sum = sum + x;
    if (x == 2) {
      break;
    }
    sum = sum + 10;
  }
  return sum;
}

// @ensures result == 3
// @total
function forOfArrayVariableOtherArrayMutation(): number {
  let a: number[] = [1, 2];
  let b: number[] = [3, 4];
  let sum = 0;
  for (const x of a) {
    b[0] = x;
    sum = sum + b[0];
  }
  return sum;
}

// @ensures result == 6
// @total
function forOfArrayVariableArithmetic(): number {
  let a: number[] = [1 + 1, 2 + 2];
  let sum = 0;
  for (const x of a) {
    sum = sum + x;
  }
  return sum;
}

// @ensures result == 1
// @total
function forOfArrayVariableThrow(): number {
  let a: number[] = [1, 2];
  try {
    for (const x of a) {
      if (x == 2) {
        throw x;
      }
    }
  } catch (e: any) {
    return e - e + 1;
  }
  return 0;
}

// @ensures result == 5
// @total
function forOfArrayVariableTryFinally(): number {
  let a: number[] = [1, 2];
  let sum = 0;
  for (const x of a) {
    try {
      sum = sum + x;
      if (x == 1) {
        continue;
      }
    } finally {
      sum = sum + 1;
    }
  }
  return sum;
}

// @ensures result > 1
// @total
function forOfArrayVariableWhile(): number {
  let a: number[] = [1, 2];
  let sum = 0;
  for (const x of a) {
    let i = 0;
    let count = 0;
    // @invariant i >= 0 && i <= x && count == i
    // @decreases x + 1 - i
    while (i + 1 <= x) {
      count = count + 1;
      i = i + 1;
    }
    sum = sum + count;
  }
  return sum;
}

// @ensures result > 1
// @total
function forOfArrayVariableFor(): number {
  let a: number[] = [1, 2];
  let sum = 0;
  for (const x of a) {
    let count = 0;
    // @invariant i >= 0 && i <= x && count == i
    // @decreases x + 1 - i
    for (let i = 0; i + 1 <= x; i = i + 1) {
      count = count + 1;
    }
    sum = sum + count;
  }
  return sum;
}

// @ensures result == 2
// @total
function forOfArrayVariableDo(): number {
  let a: number[] = [1, 2];
  let sum = 0;
  for (const x of a) {
    let i = 0;
    // @invariant i >= 0 && i <= x
    // @decreases x + 1 - i
    do {
      i = i + 1;
    } while (i + 1 <= x);
    sum = sum + 1;
  }
  return sum;
}

// @ensures result == 1
// @total
function forOfArrayVariableAssert(): number {
  let a: number[] = [1, 2];
  let sum = 0;
  for (const x of a) {
    // @assert x >= 1
    sum = sum + x;
  }
  return sum - 2;
}

// @ensures result == 3
// @total
function forOfArrayVariableAssume(): number {
  let a: number[] = [1, 2];
  let sum = 0;
  for (const x of a) {
    // @assume x >= 1
    sum = sum + x;
  }
  return sum;
}

// @ensures result == 3
// @total
function forOfArrayVariableDivision(): number {
  let a: number[] = [2, 4];
  let sum = 0;
  for (const x of a) {
    sum = sum + x / 2;
  }
  return sum;
}

// @ensures result == 1
// @total
function forOfArrayVariableSwitch(): number {
  let a: number[] = [1, 2];
  let count = 0;
  for (const x of a) {
    switch (x) {
      case 2:
        count = count + 1;
        break;
      default:
        break;
    }
  }
  return count;
}

// @ensures result == 1
// @total
function forOfArrayVariableIf(): number {
  let a: number[] = [1, 2];
  let count = 0;
  for (const x of a) {
    if (x == 2) {
      count = count + 1;
    } else {
      count = count + 0;
    }
  }
  return count;
}

// @ensures result == 3
// @total
function forOfArrayVariableBlock(): number {
  let a: number[] = [1, 2];
  let sum = 0;
  for (const x of a) {
    {
      sum = sum + x;
    }
  }
  return sum;
}

// @ensures result == 4
// @total
function forOfArrayVariableNestedSame(): number {
  let a: number[] = [1, 2];
  let count = 0;
  for (const x of a) {
    for (const y of a) {
      count = count + 1;
    }
  }
  return count;
}

// @ensures result == 4
// @total
function forOfArrayVariableNestedStringArray(): number {
  let a: number[] = [1, 2];
  let b: string[] = ["x", "y"];
  let count = 0;
  for (const x of a) {
    for (const y of b) {
      count = count + 1;
    }
  }
  return count;
}

// @ensures result == 2
// @total
function forOfStringArrayVariableCount(): number {
  let a: string[] = ["a", "b"];
  let count = 0;
  for (const x of a) {
    count = count + 1;
  }
  return count;
}

// @ensures result == 2
// @total
function forOfStringArrayVariableConcat(): number {
  let a: string[] = ["a", "b"];
  let s = "";
  for (const x of a) {
    s = s + x;
  }
  return s.length;
}

// @ensures result == 1
// @total
function forOfStringArrayVariableMethod(): number {
  let a: string[] = ["abc", "def"];
  let count = 0;
  for (const x of a) {
    if (x.startsWith("a")) {
      count = count + 1;
    }
  }
  return count;
}

// @ensures result == 1
// @total
function forOfStringArrayVariableSwitch(): number {
  let a: string[] = ["a", "b"];
  let count = 0;
  for (const x of a) {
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

// @ensures result == 1
// @total
function forOfStringArrayVariableBreak(): number {
  let a: string[] = ["a", "b"];
  let count = 0;
  for (const x of a) {
    count = count + 1;
    if (x == "a") {
      break;
    }
  }
  return count;
}

// @ensures result == 1
// @total
function forOfStringArrayVariableContinue(): number {
  let a: string[] = ["a", "b"];
  let count = 0;
  for (const x of a) {
    if (x == "a") {
      continue;
    }
    count = count + 1;
  }
  return count;
}

// @ensures result == 2
// @total
function forOfStringArrayVariableSplit(): number {
  let s = "a,b";
  let parts = s.split(",");
  let count = 0;
  for (const x of parts) {
    count = count + 1;
  }
  return count;
}

// @ensures result == 2
// @total
function forOfStringArrayVariableSplitMethod(): number {
  let s = "a,b";
  let parts = s.split(",");
  let count = 0;
  for (const x of parts) {
    if (x.length == 1) {
      count = count + 1;
    }
  }
  return count;
}

// @ensures result == 2
// @total
function forOfStringArrayVariableReassign(): number {
  let a: string[] = ["a", "b"];
  let count = 0;
  for (const x of a) {
    count = count + 1;
    a = ["z"];
  }
  return count;
}

// @ensures flag => result == 2
// @ensures !flag => result == 1
// @total
function forOfStringArrayVariableConditional(flag: boolean): number {
  let a: string[] = ["a"];
  if (flag) {
    a = ["b", "c"];
  }
  let count = 0;
  for (const x of a) {
    count = count + 1;
  }
  return count;
}

// @ensures result == 1
// @total
function forOfStringArrayVariableReturn(): number {
  let a: string[] = ["a", "b"];
  for (const x of a) {
    if (x == "b") {
      return 1;
    }
  }
  return 0;
}

// @ensures result == 1
// @total
function forOfStringArrayVariableThrow(): number {
  let a: string[] = ["a", "b"];
  try {
    for (const x of a) {
      if (x == "b") {
        throw new Error(x);
      }
    }
  } catch {
    return 1;
  }
  return 0;
}

// @ensures result == 2
// @total
function forOfStringArrayVariableAssert(): number {
  let a: string[] = ["a", "b"];
  let count = 0;
  for (const x of a) {
    // @assert count >= 0
    count = count + 1;
  }
  return count;
}

// @ensures result == 2
// @total
function forOfStringArrayVariableAssume(): number {
  let a: string[] = ["a", "b"];
  let count = 0;
  for (const x of a) {
    // @assume count >= 0
    count = count + 1;
  }
  return count;
}

// @ensures result == 4
// @total
function forOfStringArrayVariableTryFinally(): number {
  let a: string[] = ["a", "b"];
  let count = 0;
  for (const x of a) {
    try {
      count = count + 1;
      if (x == "a") {
        continue;
      }
    } finally {
      count = count + 1;
    }
  }
  return count;
}

// @ensures result == 4
// @total
function forOfStringArrayVariableNestedSame(): number {
  let a: string[] = ["x", "y"];
  let count = 0;
  for (const x of a) {
    for (const y of a) {
      count = count + 1;
    }
  }
  return count;
}

// @ensures result == 4
// @total
function forOfStringArrayVariableNestedArray(): number {
  let a: string[] = ["x", "y"];
  let b: number[] = [1, 2];
  let count = 0;
  for (const x of a) {
    for (const y of b) {
      count = count + 1;
    }
  }
  return count;
}

// @ensures result == 3
// @total
function forOfStringArrayVariableNestedString(): number {
  let a: string[] = ["ab", "c"];
  let count = 0;
  for (const x of a) {
    for (const c of x) {
      count = count + 1;
    }
  }
  return count;
}

// @ensures result == 3
// @total
function forOfStringVariableCount(): number {
  let s = "abc";
  let count = 0;
  for (const c of s) {
    count = count + 1;
  }
  return count;
}

// @ensures result == 3
// @total
function forOfStringVariableConcat(): number {
  let s = "abc";
  let t = "";
  for (const c of s) {
    t = t + c;
  }
  return t.length;
}

// @ensures result == 1
// @total
function forOfStringVariableMethod(): number {
  let s = "aBc";
  let count = 0;
  for (const c of s) {
    if (c == "B") {
      count = count + 1;
    }
  }
  return count;
}

// @ensures result == 3
// @total
function forOfStringVariableMethodChain(): number {
  let s = "abc";
  let t = "";
  for (const c of s) {
    t = t + c.toUpperCase();
  }
  return t.length;
}

// @ensures result == 1
// @total
function forOfStringVariableSwitch(): number {
  let s = "abc";
  let count = 0;
  for (const c of s) {
    switch (c) {
      case "b":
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
function forOfStringVariableSwitchContinue(): number {
  let s = "abc";
  let count = 0;
  for (const c of s) {
    switch (c) {
      case "b":
        continue;
      default:
        count = count + 1;
        break;
    }
  }
  return count;
}

// @ensures result == 1
// @total
function forOfStringVariableBreak(): number {
  let s = "abc";
  let count = 0;
  for (const c of s) {
    count = count + 1;
    if (c == "a") {
      break;
    }
  }
  return count;
}

// @ensures result == 2
// @total
function forOfStringVariableContinue(): number {
  let s = "abc";
  let count = 0;
  for (const c of s) {
    if (c == "b") {
      continue;
    }
    count = count + 1;
  }
  return count;
}

// @ensures result == 2
// @total
function forOfStringVariableReassign(): number {
  let s = "ab";
  let count = 0;
  for (const c of s) {
    count = count + 1;
    s = "xyz";
  }
  return count;
}

// @ensures flag => result == 2
// @ensures !flag => result == 1
// @total
function forOfStringVariableConditional(flag: boolean): number {
  let s = "a";
  if (flag) {
    s = "bc";
  }
  let count = 0;
  for (const c of s) {
    count = count + 1;
  }
  return count;
}

// @ensures result == 1
// @total
function forOfStringVariableReturn(): number {
  let s = "abc";
  for (const c of s) {
    if (c == "b") {
      return 1;
    }
  }
  return 0;
}

// @ensures result == 1
// @total
function forOfStringVariableThrow(): number {
  let s = "ab";
  try {
    for (const c of s) {
      if (c == "b") {
        throw new Error(c);
      }
    }
  } catch {
    return 1;
  }
  return 0;
}

// @ensures result == 3
// @total
function forOfStringVariableAssert(): number {
  let s = "abc";
  let count = 0;
  for (const c of s) {
    // @assert count >= 0
    count = count + 1;
  }
  return count;
}

// @ensures result == 3
// @total
function forOfStringVariableAssume(): number {
  let s = "abc";
  let count = 0;
  for (const c of s) {
    // @assume count >= 0
    count = count + 1;
  }
  return count;
}

// @ensures result == 2
// @total
function forOfStringVariableTryFinally(): number {
  let s = "abc";
  let count = 0;
  for (const c of s) {
    try {
      count = count + 1;
      if (c == "a") {
        break;
      }
    } finally {
      count = count + 1;
    }
  }
  return count;
}

// @ensures result == 4
// @total
function forOfStringVariableNestedSame(): number {
  let s = "ab";
  let count = 0;
  for (const c of s) {
    for (const d of s) {
      count = count + 1;
    }
  }
  return count;
}

// @ensures result == 4
// @total
function forOfStringVariableNestedStringArray(): number {
  let s = "ab";
  let a: string[] = ["x", "y"];
  let count = 0;
  for (const c of s) {
    for (const x of a) {
      count = count + 1;
    }
  }
  return count;
}

// @ensures result == 6
// @total
function forOfStringVariableNestedLiteral(): number {
  let s = "ab";
  let count = 0;
  for (const c of s) {
    for (const d of "xyz") {
      count = count + 1;
    }
  }
  return count;
}

// @ensures result == 3
// @total
function forOfStringLiteralCount(): number {
  let count = 0;
  for (const c of "abc") {
    count = count + 1;
  }
  return count;
}

// @ensures result == 3
// @total
function forOfStringLiteralConcat(): number {
  let t = "";
  for (const c of "abc") {
    t = t + c;
  }
  return t.length;
}

// @ensures result == 1
// @total
function forOfStringLiteralBreak(): number {
  let count = 0;
  for (const c of "abc") {
    count = count + 1;
    if (c == "a") {
      break;
    }
  }
  return count;
}

// @ensures result == 0
// @total
function forOfStringLiteralEmpty(): number {
  let count = 0;
  for (const c of "") {
    count = count + 1;
  }
  return count;
}

// @ensures result == 3
// @total
function forOfStringUnicode(): number {
  let total = 0;
  for (const c of "😀a") {
    total = total + c.length;
  }
  return total;
}

// @ensures result == 6
// @total
function forOfStringLiteralNestedVariable(): number {
  let s = "ab";
  let count = 0;
  for (const c of "xyz") {
    for (const d of s) {
      count = count + 1;
    }
  }
  return count;
}
