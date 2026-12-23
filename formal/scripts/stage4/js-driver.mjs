import * as m from "./dec_all.js";
import fs from "node:fs";
const lines = fs.readFileSync("../cases.txt","utf8").trim().split("\n");
let bad = 0;
for (const l of lines) { const [i,op,a,b,e] = l.split("|"); let got;
  try { got = "OK:" + m["c"+i](); } catch (err) { got = "ERR:" + err.message; }
  if (got !== e) { bad++; if (bad <= 10) console.log("DIFF", l, "got", got); } }
console.log("cases=" + lines.length + " diffs=" + bad);
