// Convert the formulas of the statements in words to MathML when a site is built, so that the pages need no scripts.
// Reads a JSON array of {tex, display} from standard input and writes the MathML strings.
"use strict";
const katex = require("katex");

let input = "";
process.stdin.setEncoding("utf8");
process.stdin.on("data", chunk => { input += chunk; });
process.stdin.on("end", () => {
  const formulas = JSON.parse(input);
  const output = formulas.map(({tex, display}) => {
    try {
      return katex.renderToString(tex, {output: "mathml", displayMode: display, throwOnError: true, strict: "error"});
    } catch (error) {
      process.stderr.write(`Cannot typeset ${JSON.stringify(tex)}: ${error.message}\n`);
      process.exit(1);
    }
  });
  process.stdout.write(JSON.stringify(output));
});
