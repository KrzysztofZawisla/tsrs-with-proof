// @ensures result == 1234
export async function turns(): Promise<number> {
  let trace = 0;
  queueMicrotask(() => {
    trace = trace * 10 + 1;
    queueMicrotask(() => { trace = trace * 10 + 4; });
  });
  Promise.resolve(0).then(() => { trace = trace * 10 + 2; });
  await Promise.resolve(0);
  trace = trace * 10 + 3;
  await 0;
  return trace;
}
