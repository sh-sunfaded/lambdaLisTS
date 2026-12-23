const [file, fn] = process.argv.slice(2);
const m = await import(file);
const calls = [];
const host = { log: async (s) => { calls.push(s); return null; } };
let r;
try { r = await m[fn](host); } catch (e) { r = "ERR " + e.message; }
console.log(fn, "result:", JSON.stringify(r), "host calls:", JSON.stringify(calls));
