// @ensures result == 12345678
export async function deferred(): Promise<number> {
  let trace = 0;
  const source = {
    get then() {
      trace = trace * 10 + 1;
      return (resolve: any, reject: any) => {
        trace = trace * 10 + 3;
        queueMicrotask(() => {
          trace = trace * 10 + 5;
          resolve(0);
          queueMicrotask(() => { trace = trace * 10 + 8; reject(1); });
          trace = trace * 10 + 6;
        });
      };
    }
  };
  const saved = source;
  Promise.resolve(saved as any).then(
    () => { trace = trace * 10 + 7; },
    () => { trace = 0; }
  );
  trace = trace * 10 + 2;
  await 0;
  trace = trace * 10 + 4;
  await 0;
  await 0;
  return trace;
}

// @ensures result == 123456
export async function adopted(): Promise<number> {
  let trace = 0;
  const inner = {
    get then() {
      trace = trace * 10 + 2;
      return (done: any) => {
        trace = trace * 10 + 4;
        Promise.resolve(0).then(() => { trace = trace * 10 + 5; done(0); });
      };
    }
  };
  const outer = {
    then(done: any, fail: any) {
      trace = trace * 10 + 1;
      done(inner);
      fail(0);
      trace = trace * 10 + 3;
    }
  };
  Promise.resolve(outer as any).then(() => { trace = trace * 10 + 6; });
  await 0;
  await 0;
  await 0;
  await 0;
  return trace;
}

// @ensures result == 123
export async function getterThrows(): Promise<number> {
  let trace = 0;
  const input = {
    get then(): any { trace = trace * 10 + 1; throw 0; }
  };
  Promise.resolve(input).catch(() => { trace = trace * 10 + 3; });
  trace = trace * 10 + 2;
  await 0;
  return trace;
}

// @ensures result == 1134
export async function independent(): Promise<number> {
  let trace = 0;
  const source = {
    then: (finish: any) => {
      trace = trace * 10 + 1;
      queueMicrotask(() => finish(1));
    }
  };
  Promise.resolve(source as any).then(() => { trace = trace * 10 + 3; });
  Promise.resolve(source as any).then(() => { trace = trace * 10 + 4; });
  await 0;
  await 0;
  await 0;
  return trace;
}

// @ensures result == 123
export async function delayedRace(): Promise<number> {
  let trace = 0;
  const source = {
    then(resolve: any, reject: any) {
      Promise.resolve(1).then(() => { trace = trace * 10 + 1; reject(0); });
      queueMicrotask(() => { trace = trace * 10 + 2; resolve(0); });
    }
  };
  Promise.resolve(source as any).then(() => { trace = 0; }).catch(() => { trace = trace * 10 + 3; });
  await 0;
  await 0;
  await 0;
  await 0;
  return trace;
}

// @ensures result == 12345
export async function waiting(): Promise<number> {
  let trace = 0;
  const item = {
    then(done: any) {
      trace = trace * 10 + 2;
      queueMicrotask(() => {
        trace = trace * 10 + 3;
        done();
        queueMicrotask(() => { trace = trace * 10 + 5; });
      });
    }
  };
  queueMicrotask(() => { trace = trace * 10 + 1; });
  await (item as any);
  trace = trace * 10 + 4;
  await 0;
  return trace;
}

// @ensures result == 123456
export async function suspendedMethod(): Promise<number> {
  let trace = 0;
  const item = {
    async then(done: any, fail: any) {
      trace = trace * 10 + 1;
      queueMicrotask(() => { trace = trace * 10 + 3; fail(0); });
      await Promise.resolve(0);
      trace = trace * 10 + 4;
      await 0;
      trace = trace * 10 + 6;
      return done(1);
    }
  };
  Promise.resolve(item as any).then(
    () => { trace = 0; },
    () => { trace = trace * 10 + 5; }
  );
  await 0;
  trace = trace * 10 + 2;
  await 0;
  await 0;
  return trace;
}

// @ensures result == 30
export async function forwardNonCallable(): Promise<number> {
  let reads = 0;
  const item = { get then() { reads += 1; return 0; } };
  Promise.resolve(item).catch(() => { reads = 10; })
    .catch(() => { reads = 11; })
    .then(() => { reads = reads * 10; });
  await 0;
  await 0;
  await 0;
  return reads;
}
