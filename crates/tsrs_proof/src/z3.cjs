// Invoked with node -e by the proof backend. Only the configured module path is loaded.
const { readFileSync } = require("node:fs");
const { init } = require(process.argv[1]);
async function check() {
    const { Z3 } = await init();
    const context = Z3.mk_context(Z3.mk_config());
    const result = await Z3.eval_smtlib2_string(context, readFileSync(0, "utf8"));
    process.stdout.write(result, () => process.exit(0));
}
check().catch(() => process.exit(1));
