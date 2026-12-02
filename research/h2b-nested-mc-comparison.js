// Compare full H2b recovery runs with matched data-generation seeds.
// Usage: node research/h2b-paired-mc-comparison.js
const fs = require("node:fs");
const path = require("node:path");

const dir = __dirname;
const low = JSON.parse(fs.readFileSync(path.join(dir, "h2b-full-recovery-nested-mc400-results.json"), "utf8"));
const high = JSON.parse(fs.readFileSync(path.join(dir, "h2b-full-recovery-results.json"), "utf8"));
const assert = (condition, message) => { if (!condition) throw new Error(message); };

assert(low.dataSeed === high.dataSeed, "Data seeds differ.");
assert(low.raw.length === high.raw.length, "Raw result counts differ.");
assert(low.mcPerCell === 400 && high.mcPerCell === 4000, "Unexpected lookup budgets.");
assert(low.lookupSeedScheme === high.lookupSeedScheme, "Lookup seed schemes differ.");

const pairedFields = [
  "design", "generator", "gateTruth", "gateEstimate", "trueLcaThreshold", "trueLcaNoise",
  "trueLcaLeak", "trueLcaInhibition", "trueLcaStart", "trueLcaNondecision",
  "gateError", "measurementSd", "split", "itemPairs", "observed", "censored",
  "logisticChoiceBrier"
];
let mismatches = 0;
let regressionScoreMismatches = 0;
let datasetMismatches = 0;
const paired = low.raw.map((a, i) => {
  const b = high.raw[i];
  assert(a.design === b.design && a.generator === b.generator, `Pair order differs at row ${i}.`);
  for (const field of pairedFields) if (a[field] !== b[field]) datasetMismatches++;
  if (a.scores.gated !== b.scores.gated || a.scores.noGate !== b.scores.noGate) regressionScoreMismatches++;
  if (a.scores.lca !== b.scores.lca) mismatches++;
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
function meanLcaScore(results, runKey) {
  return results.reduce((s, x) => s + x[runKey].scores.lca, 0) / results.length;
}
function meanCI(values) {
  const m = values.reduce((s, x) => s + x, 0) / values.length;
  const variance = values.reduce((s, x) => s + (x - m) ** 2, 0) / Math.max(1, values.length - 1);
  const half = 1.96 * Math.sqrt(variance / values.length);
  return `${m.toFixed(4)} [${(m - half).toFixed(4)}, ${(m + half).toFixed(4)}]`;
}

const lines = [
  "# Вложенное сравнение binary gate-indicator recovery при MC=400 и MC=4000",
  "",
  `Оба запуска использовали одинаковый поток генерации данных (data seed ${low.dataSeed}) и одинаковый набор из ${paired.length.toLocaleString("ru-RU")} синтетических наборов. Отличались lookup-бюджет (400 против 4 000 траекторий на ячейку) и предсказания LCA. Совпадение полей данных и их подгонок: ${datasetMismatches === 0 ? "полное" : `обнаружено ${datasetMismatches} несовпадений`}; несовпадений gated/no-gate regression scores: ${regressionScoreMismatches}; различий LCA held-out scores: ${mismatches}.`,
  "",
  `Lookup использует master seed ${low.lookupSeed} и отдельный поток для каждой ячейки с seed, детерминированным по порядковому номеру ячейки в фиксированной сетке. Поэтому первые 400 траекторий каждой ячейки MC=4000 совпадают с MC=400; это вложенное сравнение Monte Carlo-бюджетов при фиксированных синтетических наборах.`,
  "",
  "Ограничение конструкта: регрессионный gate задан готовой бинарной меткой conflictTrue, которая перебирается независимо от K, активации, action sets и требования выбора; gated-генератор добавляет gateEffect × conflictTrue к log-RT. Сравнение проверяет восстановление бинарного индикатора и LCA при заданном генераторе, но не восстановление четырёхусловной операциональной конъюнкции.",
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
  "## Парное изменение held-out score",
  "",
  "Для каждого синтетического набора рассчитано изменение LCA log score (MC=4000 минус MC=400). Интервалы 95% — нормальные интервалы по стандартной ошибке среднего изменения между наборами данного генератора; они характеризуют повторную вариацию синтетических наборов при фиксированном nested lookup, а не неопределённость реального эксперимента.",
  "",
  "| Генератор | Средний LCA score, MC=400 | Средний LCA score, MC=4000 | Парное изменение LCA score (95% CI) |",
  "|---|---:|---:|---:|"
);
for (const g of ["gated", "noGate", "lca"]) {
  const rows = paired.filter(({ a }) => a.generator === g);
  lines.push(`| ${g} | ${meanLcaScore(rows, "a").toFixed(4)} | ${meanLcaScore(rows, "b").toFixed(4)} | ${meanCI(rows.map(({ a, b }) => b.scores.lca - a.scores.lca))} |`);
}
lines.push(
  "",
  "## Межмодельные разности held-out scores",
  "",
  "Для каждого генератора показана средняя разность log-RT score на общей тестовой выборке одного синтетического набора. 95% интервалы рассчитаны по повторным синтетическим наборам (750 на генератор) и описывают среднее по заданным сценариям; они не заменяют uncertainty estimate конкретного score difference внутри отдельного набора.",
  "",
  "| MC | Генератор | gated − no-gate | LCA − gated | LCA − no-gate |",
  "|---:|---|---:|---:|---:|"
);
for (const [budget, key] of [[400, "a"], [4000, "b"]]) {
  for (const g of ["gated", "noGate", "lca"]) {
    const rows = paired.filter(({ a }) => a.generator === g);
    const differences = f => rows.map(pair => f(pair[key].scores));
    lines.push(`| ${budget} | ${g} | ${meanCI(differences(s => s.gated - s.noGate))} | ${meanCI(differences(s => s.lca - s.gated))} | ${meanCI(differences(s => s.lca - s.noGate))} |`);
  }
}
lines.push(
  "",
  `Средний choice Brier на LCA-генерациях (LCA / logistic): MC=400 ${(mean(lcaPairs, "a", "lcaChoiceBrier")).toFixed(4)} / ${(mean(lcaPairs, "a", "logisticChoiceBrier")).toFixed(4)}; MC=4000 ${(mean(lcaPairs, "b", "lcaChoiceBrier")).toFixed(4)} / ${(mean(lcaPairs, "b", "logisticChoiceBrier")).toFixed(4)}.`,
  "",
  "## Интерпретация",
  "",
  "Интервалы здесь условны на выбранных генераторах, параметрах, измерительных ошибках, сетке моделей и сценариях. Межмодельные интервалы описывают вариацию среднего score по симуляциям, но точечный принудительный максимум в каждой репликации по-прежнему не учитывает неопределённость разности для конкретного набора; нужен trial-level uncertainty analysis до подтверждающего применения. Ни одна цифра не является оценкой валидности психологической гипотезы или поведения людей.",
  ""
);

const out = path.join(dir, "h2b-nested-mc-comparison.md");
fs.writeFileSync(out, lines.join("\n"), "utf8");
console.log(`Wrote ${path.basename(out)}; LCA score differences=${mismatches}; regression score mismatches=${regressionScoreMismatches}; data mismatches=${datasetMismatches}.`);
