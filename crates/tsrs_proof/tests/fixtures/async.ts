// @requires x >= 0
// @ensures result == old(x) + 1
// @total
export async function increment(x: number): Promise<number> {
  return (await x) + 1;
}

// @ensures result == (x > 0)
// @total
async function positive(x: number): Promise<boolean> {
  return (await x) > (await 0);
}

// @verified
// @total
async function pause(): Promise<void> {
  await 0;
}

// @ensures result == x
// @total
function identity(x: number): number {
  return x;
}

// @requires x >= 0
// @ensures result == x + 4
// @never_panics
async function wrappedCalls(x: number): Promise<number> {
  await pause();
  let n = await (increment(x));
  n = (await increment(n)) as number;
  n = await increment(n)!;
  return await await increment(await identity(n));
}

// @requires x >= 0
// @ensures result >= 0
// @total
async function magnitude(x: number): Promise<number> {
  return Math.abs((await increment(x)) - (await 2));
}

// @requires x > 0
// @ensures result
// @total
async function checkPositive(x: number): Promise<boolean> {
  return (await positive(x)) && !(await false);
}

// @ensures flag => result == 3
// @ensures !flag => result == 5
// @total
async function choose(flag: boolean): Promise<number> {
  let n = await flag ? await 1 : await 2;
  n = await flag ? await n : await (n + 1);
  flag ? await pause() : await 0;
  return await flag ? await increment(n + 1) : await (n + 2);
}

// @ensures result == 3
// @total
async function strings(): Promise<number> {
  let start = await "a";
  let text = (await start) + (await ",b");
  let parts = (await text).split(await ",", await 2);
  if ((await parts[0]).toUpperCase() == (await "A") && (await parts[1]).startsWith(await "b")) {
    return (await text).length;
  }
  return 0;
}

// @ensures flag => result == 4
// @ensures !flag => result == 6
// @total
async function elements(flag: boolean): Promise<number> {
  let nums: number[] = [await increment(0), await 2];
  let labels: string[] = [await "a", await "bb"];
  nums[0] = await flag ? await 3 : await 4;
  labels[0] = await flag ? await "a" : await "bb";
  return (await nums[0]) + (await labels[0]).length;
}

// @ensures result == 7
// @total
async function numericSwitch(): Promise<number> {
  switch (await 2) {
    case await 2:
      return await 7;
    default:
      return 0;
  }
}

// @ensures result == 2
// @total
async function countUp(): Promise<number> {
  let i = 0;
  // @invariant i == 0 || i == 1 || i == 2
  // @decreases 3 - i
  while (await (i < 2)) {
    i += await 1;
  }
  return i;
}

// @ensures result == 1
// @total
async function caught(flag: boolean): Promise<number> {
  try {
    if (await flag) {
      throw await 1;
    }
    throw new Error(await "failed");
  } catch {
    return await 1;
  }
}

// @ensures result == 3
// @total
async function arrayResults(): Promise<number> {
  let items: number[] = [await increment(0), await increment(1)];
  let sum = 0;
  for await (const item of items) {
    sum += item;
  }
  return sum;
}

// @ensures result == 12
// @total
async function awaitedAccess(): Promise<number> {
  let numbers = [await 1, await 2];
  (await numbers)[await 0] = await 3;
  let labels = await "abc,de".split(await ",");
  let sum = (await numbers).length + (await numbers)[await 0];
  for await (const label of await labels) {
    sum += label.length;
  }
  for (const n of await [await 1, await 1]) {
    sum += n;
  }
  return sum;
}

// @ensures result == 9
// @total
async function literals(): Promise<number> {
  let sum = 0;
  for (const n of [await increment(0), await 2]) {
    sum += n;
  }
  for await (const k of [await increment(1), await 1]) {
    sum += k;
  }
  for await (const s of [await "a", await "bc"]) {
    sum += s.length;
  }
  return sum;
}

// @ensures result == 5
// @total
async function loopControl(): Promise<number> {
  let values = [await 1, await 2, await 3, await 4];
  let sum = 0;
  for await (const n of values) {
    try {
      if (n == 1) {
        continue;
      }
      if (n == 3) {
        break;
      }
      sum += await n;
    } finally {
      sum += await 1;
    }
  }
  return sum;
}

// @ensures result == 2
// @total
async function nestedStrings(): Promise<number> {
  let words = [await "ab", await "ca"];
  let count = 0;
  for await (const word of words) {
    words = ["x"];
    let chars: string = word;
    for await (const c of chars) {
      chars = "";
      switch (await c.toUpperCase()) {
        case await "A":
          count++;
          break;
      }
    }
  }
  return count;
}

// @ensures flag => result == 7
// @ensures !flag => result == 2
// @total
async function snapshot(flag: boolean): Promise<number> {
  let values = ["a"];
  if (await flag) {
    values = ["ab", "abc"];
  }
  let sum = 0;
  for await (const label of values) {
    values = ["reassigned"];
    let n = label.length;
    // @assert n > 0
    // @assume n <= 3
    sum += await increment(Math.abs(await n));
  }
  return sum;
}

// @ensures result == 1
// @total
async function firstMatch(): Promise<number> {
  for await (const c of "abc") {
    if (await (c == "b")) {
      return await c.length;
    }
  }
  return 0;
}
