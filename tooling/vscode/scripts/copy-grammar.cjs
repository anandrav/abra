const { copyFileSync, mkdirSync } = require("node:fs");
const { dirname, resolve } = require("node:path");

const source = resolve(__dirname, "../../abra.tmLanguage.json");
const destination = resolve(__dirname, "../out/abra.tmLanguage.json");

mkdirSync(dirname(destination), { recursive: true });
copyFileSync(source, destination);
