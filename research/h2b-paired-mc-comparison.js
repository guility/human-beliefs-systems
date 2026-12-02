// Compare full H2b recovery runs with matched data-generation seeds.
// Usage: node research/h2b-paired-mc-comparison.js
const fs = require("node:fs");
const path = require("node:path");

const dir = __dirname;
const low = JSON.parse(fs.readFileSync(path.join(dir, "h2b-full-recovery-mc400-paired.json"), "utf8"));
const high = JSON.parse(fs.readFileSync(path.join(dir, "h2b-full-recovery-results.json"), "utf8"));
const assert = (condition, message) => { if (!condition) throw new Error(message); };

assert(low.dataSeed === high.dataSeed, "Data seeds differ.");
assert(low.raw.length === high.raw.length, "Raw result counts differ.");
assert(low.mcPerCell === 400 && high.mcPerCell === 4000, "Unexpected lookup budgets.");

const pairedFields = [
  "design", "generator", "gateTruth", "gateEstimate", "trueLcaThreshold", "trueLcaNoise",
  "trueLcaLeak", "trueLcaInhibition", "trueLcaStart", "trueLcaNondecision",
  "gateError", "measurementSd", "split", "itemPairs", "observed", "censored",
  "logisticChoiceBrier"
];
let mismatches = 0;
let regressionScoreMismatches = 0;
const paired = low.raw.map((a, i) => {
  const b = high.raw[i];
  assert(a.design === b.design && a.generator === b.generator, `Pair order differs at row ${i}.`);
  for (const field of pairedFields) if (a[field] !== b[field]) mismatches++;
  if (a.scores.gated !== b.scores.gated || a.scores.noGate !== b.scores.noGate) regressionScoreMismatches++;
  return { a, b };
});

function wilson(k, n) {
  const z = 1.95996398454005, p = k / n, z2 = z * z;
  const den = 1 + z2 / n;
  const center = (p + z2 / (2 * n)) / den;
  const half = z * Math.sqrt((p * (1 - p) + z2 / (4 * n)) / n) / den;
  return `[${(100 * (center - half)).toFixed(1)}–${(100 * (center + half)).toFixed(1)}%]`;
}
function pct(k, n) { return `${(100 * k / n).toFixed(1)}% ${wilson(k, n)}`; }
function winnerRows(rows, key) {
  const generators = ["gated", "noGate", "lca"];
  const winners = ["gated", "noGate", "lca"];
  const counts = Object.fromEntries(generators.map(g => [g, Object.fromEntries(winners.map(w => [w, 0]))]));
  for (const row of rows) counts[row[key].generator][row[key].winner]++;
  return generators.map(g => {
    const n = winners.reduce((sum, w) => sum + counts[g][w], 0);
    return `| ${g} | ${winners.map(w => pct(counts[g][w], n)).join(" | ")} |`;
  });
}
const transitions = Object.fromEntries(["gated", "noGate", "lca"].map(g => [g, {}]));
for (const { a, b } of paired) {
  if (!transitions[a.generator][a.winner]) transitions[a.generator][a.winner] = {};
  transitions[a.generator][a.winner][b.winner] = (transitions[a.generator][a.winner][b.winner] || 0) + 1;
}
const switchCounts = Object.fromEntries(["gated", "noGate", "lca"].map(g => [g,
  paired.filter(({ a, b }) => a.generator === g && a.winner !== b.winner).length]));

const lcaPairs = paired.filter(({ a }) => a.generator === "lca");
const parameterFields = {
  threshold: "trueLcaThreshold", noise: "trueLcaNoise", leak: "trueLcaLeak",
  inhibition: "trueLcaInhibition", start: "trueLcaStart", nondecision: "trueLcaNondecision"
};
function paramExactRate(results, runKey, field) {
  const k = results.filter(({ [runKey]: r }) => r.lcaParamsHat[field] === r[parameterFields[field]]).length;
  return pct(k, results.length);
}
function jointExactRate(results, runKey) {
  const k = results.filter(({ [runKey]: r }) => Object.entries(parameterFields)
    .every(([p, trueField]) => r.lcaParamsHat[p] === r[trueField])).length;
  return pct(k, results.length);
}
function mean(results, runKey, field) {
  return results.reduce((s, x) => s + x[runKey][field], 0) / results.length;
}

const lines = [
  "# Парное сравнение H2b recovery при MC=400 и MC=4000",
  "",
  `Оба запуска использовали одинаковый поток генерации данных (data seed ${low.dataSeed}) и одинаковый набор из ${paired.length.toLocaleString("ru-RU")} синтетических наборов. Отличались lookup-бюджет (400 против 4 000 траекторий на ячейку) и связанные с ним предсказания LCA. Совпадение заранее выбранных полей данных: ${mismatches === 0 ? "полное" : `обнаружено ${mismatches} несовпадений`}; несовпадений gated/no-gate regression scores: ${regressionScoreMismatches}.`,
  "",
  "Lookup-поток фиксирован отдельным seed, но в текущей реализации общий для последовательности ячеек, поэтому MC=400-подвыборки не вложены в соответствующие MC=4000-ячейки. Сравнение парное по датасетам, но разность также включает новую Monte Carlo-реализацию по ячейкам; это не чистая оценка вложенной ошибки MC. Следующий вариант анализа может закрепить отдельный seed за каждой ячейкой и использовать nested paths.",
  "",
  "## Pooled forced-winner confusion matrices",
  "",
  "95% интервалы Wilson описывают повторную случайность при равном весе 25 заданных сценариев.",
  "",
  "### MC=400",
  "",
  "| Истинный генератор | Выбран gated | Выбран no-gate | Выбрана LCA |",
  "|---|---:|---:|---:|",
  ...winnerRows(paired, "a"),
  "",
  "### MC=4000",
  "",
  "| Истинный генератор | Выбран gated | Выбран no-gate | Выбрана LCA |",
  "|---|---:|---:|---:|",
  ...winnerRows(paired, "b"),
  "",
  "## Парные переходы победителя",
  "",
  `Победитель изменился на ${switchCounts.gated} из 750 gated, ${switchCounts.noGate} из 750 no-gate и ${switchCounts.lca} из 750 LCA-наборов. Это описательная чувствительность модельного выбора к Monte Carlo lookup при фиксированных данных, а не оценка ошибки на реальных данных.`,
  "",
  "| Генератор | Победитель при MC=400 | Переход при MC=4000 | N |",
  "|---|---|---|---:|"
];
for (const g of ["gated", "noGate", "lca"]) for (const from of ["gated", "noGate", "lca"]) {
  const n = transitions[g][from] ? Object.values(transitions[g][from]).reduce((s, x) => s + x, 0) : 0;
  if (!n) continue;
  for (const to of ["gated", "noGate", "lca"]) {
    const count = transitions[g][from]?.[to] || 0;
    if (count) lines.push(`| ${g} | ${from} | ${to} | ${count} |`);
  }
}
lines.push(
  "",
  "## Восстановление параметров LCA",
  "",
  "| Параметр | MC=400 exact | MC=4000 exact |",
  "|---|---:|---:|"
);
for (const p of Object.keys(parameterFields)) lines.push(`| ${p} | ${paramExactRate(lcaPairs, "a", p)} | ${paramExactRate(lcaPairs, "b", p)} |`);
lines.push(`| Все шесть одновременно | ${jointExactRate(lcaPairs, "a")} | ${jointExactRate(lcaPairs, "b")} |`);
lines.push(
  "",
  `Средний choice Brier на LCA-генерациях (LCA / logistic): MC=400 ${(mean(lcaPairs, "a", "lcaChoiceBrier")).toFixed(4)} / ${(mean(lcaPairs, "a", "logisticChoiceBrier")).toFixed(4)}; MC=4000 ${(mean(lcaPairs, "b", "lcaChoiceBrier")).toFixed(4)} / ${(mean(lcaPairs, "b", "logisticChoiceBrier")).toFixed(4)}.`,
  "",
  "## Интерпретация",
  "",
  "Интервалы здесь условны на выбранных генераторах, параметрах, измерительных ошибках, сетке моделей и сценариях. Принудительный максимум held-out log-RT всегда назначает победителя и не учитывает неопределённость разностей score. Ни одна цифра не является оценкой валидности психологической гипотезы или поведения людей.",
  ""
);

const out = path.join(dir, "h2b-paired-mc-comparison.md");
fs.writeFileSync(out, lines.join("\n"), "utf8");
console.log(`Wrote ${path.basename(out)}; paired field mismatches=${mismatches}; regression score mismatches=${regressionScoreMismatches}.`);
