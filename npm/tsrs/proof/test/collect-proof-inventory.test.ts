import { expect, test } from "vite-plus/test";
import checkProofWiring from "../src/check-proof-wiring";
import collectProofInventory from "../src/collect-proof-inventory";
import describeProofFailure from "../src/describe-proof-failure";
import getProofReachability from "../src/get-proof-reachability";
import fixture from "./proof-workspace.fixture";

const contract = [
  "// @ensures (result => enabled)",
  "// @ensures (enabled => result)",
  "// @total",
].join("\n");
const policy = `export type Flags={enabled:boolean};
${contract}
const activate=({enabled}:Flags):boolean=>{return enabled;};
export default activate;`;
const inspect = (text: string) => {
  return collectProofInventory(
    fixture({
      "/rule.tsx": policy,
      "/caller.tsx": `import check from "./rule";${text}`,
    }),
  );
};

test("projects the actual synchronous body and resolves aliases across module boundaries", () => {
  const inventory = collectProofInventory(
    fixture({
      "/rule.tsx": policy,
      "/caller.tsx":
        'import call from "./rule"; export const foo=()=>{return call({enabled:true});};',
      "/entry.tsx": 'export {foo} from "./caller";',
      "/fake.tsx": "const activate=()=>{return false;};activate();",
      "/rule.test.tsx": 'import check from "./rule";check({enabled:false});',
    }),
  );
  expect(inventory.units).toHaveLength(1);
  expect(inventory.units[0].input).toContain(
    "export function activate(enabled: boolean): boolean {return enabled;}",
  );
  const distances = getProofReachability(inventory.modules);
  expect(distances.get("/rule.tsx")).toBe(0);
  expect(distances.get("/caller.tsx")).toBe(1);
  expect(distances.get("/entry.tsx")).toBe(2);
  expect(distances.has("/fake.tsx")).toBe(false);
  expect(distances.has("/rule.test.tsx")).toBe(false);
});

test.each([
  {
    name: "captured state",
    body:
      "const option=true;" +
      String.fromCharCode(10) +
      policy.replace("return enabled;", "return option;"),
  },
  {
    name: "calls",
    body: policy.replace("return enabled;", "return Boolean(enabled);"),
  },
  {
    name: "casts",
    body: policy.replace("return enabled;", "return enabled as boolean;"),
  },
  {
    name: "optional fields",
    body: policy.replace("enabled:boolean", "enabled?:boolean"),
  },
  {
    name: "async functions",
    body: policy.replace("=({enabled}", "=async({enabled}"),
  },
  {
    name: "new trust",
    body: policy.replace("// @total", "// @assume enabled\n// @total"),
  },
  { name: "trusted blocks", body: "/* @trusted */\n" + policy },
  {
    name: "preconditions in nested blocks",
    body: policy + "\nif (true){\n// @requires false\nvoid 0;\n}",
  },
  { name: "assumptions on another line", body: policy + "\n// @assume false" },
  {
    name: "dynamic property access",
    body: policy.replace("return enabled;", "return [enabled][0];"),
  },
  { name: "orphaned clauses", body: policy + "\n// @ensures (false)" },
  { name: "partial functions", body: policy.replace("// @total", "") },
  {
    name: "defaulted arguments",
    body: policy.replace("{enabled}:Flags", "{enabled=false}:Flags"),
  },
  {
    name: "nested assertions",
    body: policy.replace(
      "return enabled;",
      "// @assume enabled\nreturn enabled;",
    ),
  },
])("rejects $name before invoking a solver", ({ body }) => {
  expect(() => {
    return collectProofInventory(fixture({ "/rule.tsx": body }));
  }).toThrow();
});

test("detects reversed branches and altered arguments even when call counts are unchanged", () => {
  const moduleFor = (text: string) => {
    return inspect(text).modules.find((module) => {
      return module.path === "/caller.tsx";
    });
  };
  const initial = moduleFor("if(check({enabled:true})){start();}");
  const formatted = moduleFor(
    "if ( check({ enabled: true, }) ) { /* comment */ start(); }",
  );
  const changed = moduleFor("if(check({enabled:false})){start();}");
  const reversed = moduleFor("if(!check({enabled:true})){start();}");
  expect(initial?.calls).toEqual({ activate: 1 });
  expect(initial?.guardFingerprint).toBe(formatted?.guardFingerprint);
  expect(initial?.callFingerprints).toEqual(formatted?.callFingerprints);
  for (const other of [changed, reversed]) {
    expect(initial?.calls).toEqual(other?.calls);
    expect(initial?.guardFingerprint).not.toBe(other?.guardFingerprint);
    expect(initial?.callFingerprints).not.toEqual(other?.callFingerprints);
  }
});

test("counts loops, optional chains, logical assignments, switches and short circuits", () => {
  const inventory = inspect(
    "for(const x of xs){while(x?.ok && work()){result??=x;}}switch(mode){case 0: break;}const value=flag ? a : b;",
  );
  expect(
    inventory.modules.find((module) => {
      return module.path === "/caller.tsx";
    })?.decisions,
  ).toBe(7);
});

test("points diagnostics to the contract in the original file", () => {
  const { units } = inspect("check({enabled:true});");
  const output = JSON.stringify({
    report: {
      functions: [
        {
          name: "activate",
          status: "Failed",
          span: { line: 30 },
          obligations: [
            { proved: false, clause_span: { line: 27 }, goal: "invalid" },
          ],
        },
      ],
    },
  });
  expect(describeProofFailure({ units, output })).toContain(
    "/rule.tsx(2) - activate Failed: invalid",
  );
});

test("tracks a dropped result even when the arguments are identical", () => {
  const fingerprint = (body: string) => {
    return inspect("const run=()=>{" + body + "};").modules.find(({ path }) => {
      return path === "/caller.tsx";
    })?.callFingerprints.activate;
  };
  const returned = fingerprint("return check({enabled:true});");
  expect(returned).toBeDefined();
  expect(fingerprint("check({enabled:true});")).not.toBe(returned);
  expect(fingerprint("return (check({ enabled: true }));")).toBe(returned);
});
test("type-only imports and reexports do not imply runtime reachability", () => {
  const inventory = collectProofInventory(
    fixture({
      "/rule.tsx": policy,
      "/type.tsx": 'import type {Flags} from "./rule";',
      "/mixed.tsx": 'import {type Flags} from "./rule";',
      "/export.tsx": 'export {type Flags} from "./rule";',
      "/actual.tsx":
        'import run,{type Flags} from "./rule";run({enabled:true});',
    }),
  );
  const distances = getProofReachability(inventory.modules);
  expect(new Set(distances.keys())).toEqual(
    new Set(["/actual.tsx", "/rule.tsx"]),
  );
});
test("notices changed iteration settings, catch blocks and infinite loops", () => {
  const scan = (text: string) => {
    return inspect(text).modules.find(({ path }) => {
      return path === "/caller.tsx";
    });
  };
  const initial = scan("for(let i=0;i<5;i++){try{}catch{}}for(;;){}");
  expect(initial?.decisions).toBe(3);
  expect(
    scan("for(let i=0;i<5;i--){try{}catch{}}for(;;){}")?.guardFingerprint,
  ).not.toBe(initial?.guardFingerprint);
});

test("tracks changed effects and fallbacks with identical policy calls and conditions", () => {
  const run = (source: string) => {
    return inspect("const run=()=>{" + source + "};").modules.find(
      ({ path }) => {
        return path === "/caller.tsx";
      },
    );
  };
  const initial = run("if(check({enabled:true})){start();}return 10;");
  const formatted = run(
    "if (check({enabled: true,})) { /* guard */ start() } return 10",
  );
  expect(initial?.guardFingerprint).toBe(formatted?.guardFingerprint);
  expect(initial?.callFingerprints).toEqual(formatted?.callFingerprints);
  for (const body of [
    "if(check({enabled:true})){stop();}return 10;",
    "if(check({enabled:true})){start();}return 11;",
  ]) {
    const other = run(body);
    expect(other?.calls).toEqual(initial?.calls);
    expect(other?.decisions).toBe(initial?.decisions);
    expect(other?.guardFingerprint).not.toEqual(initial?.guardFingerprint);
    expect(other?.callFingerprints).not.toEqual(initial?.callFingerprints);
  }
});
test.each([
  "check({enabled:true});",
  "void (check({enabled:true}));",
  "(check({enabled:true}), start());",
  "for(;active;check({enabled:true})){}",
  "const ignored=check({enabled:true});",
  "const ignored=check({enabled:true});void ignored;",
  "const ignored=check({enabled:true});const copy=ignored; void copy;",
  "const ignored=check({enabled:true});{const ignored=true;consume(ignored);}",
  "const unused=check({enabled:true});type Result=typeof unused;",
  "let ignored=check({enabled:true});ignored=false;",
  "!!check({enabled:true});",
  "let ignored;ignored=check({enabled:true});",
  "const ignored=check({enabled:true})===true;",
  "const ignored=check({enabled:true});export type { ignored };",
  "enabled && check({enabled:true});",
  "(start(),check({enabled:true}));",
  "enabled ? check({enabled:true}) : false;",
])(
  "rejects a discarded runtime decision in %s before reading the baseline",
  (source) => {
    const inventory = collectProofInventory(
      fixture({
        "/rule.tsx": policy,
        "/caller.tsx": 'import check from "./rule";' + source,
        "/rule.test.tsx":
          'import check from "./rule";expect(check({enabled:true})).toBe(true);',
      }),
    );
    expect(() => {
      checkProofWiring({ inventory, saveCandidate: false, localContracts: {} });
    }).toThrow("Discarded proof result");
  },
);
test("distinguishes consuming a decision as a function argument from discarding it", () => {
  const module = inspect(
    "activateService(check({enabled:true}));",
  ).modules.find(({ path }) => {
    return path === "/caller.tsx";
  });
  expect(module?.discardedCalls).toEqual([]);
});

test("allows scoped package names in a scalar expression but rejects comment directives", () => {
  const literal = policy.replace(
    "return enabled;",
    'return enabled && "@scope/core" !== "";',
  );
  const inventory = collectProofInventory(fixture({ "/rule.tsx": literal }));
  expect(inventory.units[0].input).toContain('"@scope/core"');
  expect(() => {
    collectProofInventory(
      fixture({
        "/rule.tsx": literal.replace(
          "return enabled &&",
          "/* @unknown */ return enabled &&",
        ),
      }),
    );
  }).toThrow("annotation");
});

test.each([
  "export const active=check({enabled:true});",
  "const active=check({enabled:true}); export {active as state};",
  "const active=check({enabled:true}); export default {active};",
  "const active=check({enabled:true}); const forward=active; if(forward){start();}",
  "const active=check({enabled:true}); void active; register(()=>{return active;});",
  "check({enabled:true}) && start();",
  "check({enabled:true}) ? start() : stop();",
  "const active=check({enabled:true}); register({active});",
])(
  "keeps local aliases, exported results and actual controls in %s",
  (source) => {
    const caller = inspect(source).modules.find((module) => {
      return module.path === "/caller.tsx";
    });
    expect(caller?.discardedCalls).toEqual([]);
  },
);

const guardedSources = {
  "/leaf.tsx": [
    "// @requires a >= 1 && b >= 1",
    "// @ensures result > 0",
    "// @total",
    "const leaf=({a,b}:{a:number;b:number}):number=>{return a+b;};",
    "export default leaf;",
  ].join("\n"),
  "/guard.tsx": [
    'import leaf from "./leaf";',
    "// @ensures result >= 0",
    "// @total",
    "const guard=({a,b}:{a:number;b:number}):number=>{if(a<1||b<1){return 0;} return leaf({a,b});};",
    "export default guard;",
  ].join("\n"),
};
test("links a guarded call to the original policy and reports its source line", () => {
  const { units } = collectProofInventory(fixture(guardedSources));
  const caller = units.find((unit) => {
    return unit.name === "guard";
  });
  const leaf = units.find((unit) => {
    return unit.name === "leaf";
  });
  expect(caller?.call?.target).toBe(leaf?.symbol);
  expect(caller?.input).toContain("return leaf(a, b);");
  const output = JSON.stringify({
    report: {
      functions: [
        {
          name: "guard",
          status: "Failed",
          span: { line: 87 },
          obligations: [
            {
              name: "call-requires",
              proved: false,
              clause_span: { line: 2 },
              goal: "a >= 1",
            },
          ],
        },
      ],
    },
  });
  expect(describeProofFailure({ output, units })).toContain("/guard.tsx(4)");
});
test.each([
  ["leaf({a,b})", "leaf({b,a})"],
  ["leaf({a,b})", "leaf({a,a})"],
  ["leaf({a,b})", "leaf({a})"],
  ["a:number;b:number", "a:boolean;b:number"],
  ["import leaf", "import type leaf"],
  ["// @total", "// @requires a > 1\n// @total"],
  ["leaf({a,b})", "other({a,b})"],
])(
  "rejects altered call shapes or bindings in %s replaced by %s",
  (from, to) => {
    const sources = {
      ...guardedSources,
      "/guard.tsx": guardedSources["/guard.tsx"].replace(from, to),
    };
    expect(() => {
      collectProofInventory(fixture(sources));
    }).toThrow();
  },
);
test("rejects an unguarded direct invocation even with a separate verified use", () => {
  expect(() => {
    collectProofInventory(
      fixture({
        ...guardedSources,
        "/unsafe.tsx":
          'import call from "./leaf";export const value=call({a:1,b:1});',
      }),
    );
  }).toThrow("Unverified direct precondition");
});
test("rejects a local or external function that lacks a verified contract", () => {
  expect(() => {
    collectProofInventory(
      fixture({
        ...guardedSources,
        "/leaf.tsx": "const leaf=()=>1;export default leaf;",
      }),
    );
  }).toThrow("verified leaf");
});

test("does not mistake a string containing @requires for a precondition", () => {
  const data = policy.replace(
    "return enabled;",
    'return enabled && "// @requires false" !== "";',
  );
  const { units } = collectProofInventory(
    fixture({
      "/rule.tsx": data,
      "/main.tsx":
        'import activate from "./rule"; export const result=activate({enabled:true});',
    }),
  );
  expect(units[0].hasPrecondition).toBe(false);
});

test.each([
  'import leaf from "./leaf";const alias=leaf;export const value=alias({a:0,b:0});',
  'import invoke from "./leaf";register(invoke);',
  'import {default as f} from "./leaf";export const options={f};',
  'import run from "./leaf";export const value=run.call(null,{a:0,b:1});',
  'import run from "./leaf";export default run;',
  'import run from "./leaf";export {run as direct};',
  'import leaf from "./leaf";export const value=(leaf)({a:1,b:0});',
  'import leaf from "./leaf";export const lazy=()=>leaf;',
  'import * as rules from "./leaf";export const direct=rules.default;',
  'export {default as unchecked} from "./leaf";',
  'export * as unchecked from "./leaf";',
  'export const deferred=import("./leaf");',
])("rejects an indirect use of a guarded policy in %s", (source) => {
  expect(() => {
    collectProofInventory(
      fixture({ ...guardedSources, "/bypass.tsx": source }),
    );
  }).toThrow(/Indirect policy reference .*leaf/);
});
test("rejects a second reference to a guarded binding inside its defining module", () => {
  expect(() => {
    collectProofInventory(
      fixture({
        ...guardedSources,
        "/leaf.tsx":
          guardedSources["/leaf.tsx"] + "\nexport const copy = leaf;",
      }),
    );
  }).toThrow(/Indirect policy reference .*leaf/);
});
test("allows type references, shadowed names, tests, and unguarded callbacks", () => {
  const inventory = collectProofInventory(
    fixture({
      ...guardedSources,
      "/safe.tsx":
        'import leaf from "./leaf";import guard from "./guard";export type T=typeof leaf;const safe=(leaf: number)=>({leaf});register(guard);',
      "/type.tsx":
        'import type * as rules from "./leaf";export type Public=typeof rules.default;',
      "/fixture.test.tsx":
        'import call from "./leaf";const run=call;expect(run({a:1,b:1})).toBe(2);',
    }),
  );
  expect(inventory.units).toHaveLength(2);
});
