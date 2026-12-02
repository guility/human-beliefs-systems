// Fixed-bank participant-population recovery for the H2b K×A×D latency contrast.
// This is a synthetic method diagnostic, not an analysis of human data.
// Usage: node research/h2b-fixed-bank-participant-bootstrap.js [outer] [bootstrap] [N] [J] [participant-KAD-slope-SD]
const fs = require("node:fs");
const path = require("node:path");
const { CUTOFF, fitCensoredAft, makeItemCounts, mean, mulberry32, normalGenerator } = require("./h2b-kad-recovery.js");

const OUTER = Math.max(20, Number(process.argv[2] || 500));
const BOOT = Math.max(49, Number(process.argv[3] || 199));
const N = Math.max(20, Number(process.argv[4] || 160));
const J = Math.max(8, Number(process.argv[5] || 32));
const KAD_SLOPE_SD = Math.max(0, Number(process.argv[6] || 0));
const TAUS = [0, 0.10, 0.20];
const PARTICIPANT_SD = 0.25;
const ITEM_SD = 0.25;
const RESIDUAL_SD = 0.45;
const SEED = 20261219 + N * 1009 + J * 31 + Math.round(KAD_SLOPE_SD * 10000);
const TAG = `n${N}-j${J}-kad${String(KAD_SLOPE_SD).replace(".", "p")}-r${OUTER}-b${BOOT}`;
const OUTPUT = path.join(__dirname, `h2b-fixed-bank-participant-bootstrap-${TAG}.json`);
const REPORT = path.join(__dirname, `h2b-fixed-bank-participant-bootstrap-${TAG}.md`);

if (!Number.isInteger(N) || !Number.isInteger(J) || J % 8 !== 0) {
  throw new Error("N must be an integer >=20; J must be an integer >=8 and divisible by 8");
}

function quantile(values, probability) {
  const sorted = values.slice().sort((a, b) => a - b);
  const position = (sorted.length - 1) * probability;
  const lower = Math.floor(position);
  const upper = Math.ceil(position);
  return sorted[lower] + (sorted[upper] - sorted[lower]) * (position - lower);
}

function wilson(successes, n) {
  if (!n) return [null, null];
  const z = 1.959963984540054;
  const p = successes / n;
  const denominator = 1 + z * z / n;
  const center = (p + z * z / (2 * n)) / denominator;
  const half = z * Math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / denominator;
  return [center - half, center + half];
}

function cellContrast(theta) {
  let value = 0;
  for (let cell = 0; cell < 8; cell++) {
    const k = cell >> 2;
    const a = (cell >> 1) & 1;
    const d = cell & 1;
    value += (2 * k - 1) * (2 * a - 1) * (2 * d - 1) * theta[cell];
  }
  return value;
}

function shuffled(values, rng) {
  const result = values.slice();
  for (let i = result.length - 1; i > 0; i--) {
    const j = Math.floor(rng() * (i + 1));
    [result[i], result[j]] = [result[j], result[i]];
  }
  return result;
}

function generateDataset(tau, seed) {
  const rng = mulberry32(seed);
  const normal = normalGenerator(rng);
  const itemCounts = makeItemCounts("balanced", J);
  const items = [];
  for (let kd = 0; kd < 4; kd++) {
    const k = kd >> 1;
    const d = kd & 1;
    for (let index = 0; index < itemCounts[kd]; index++) {
      items.push({ id: items.length, k, d, kd, intercept: normal() * ITEM_SD });
    }
  }

  const participants = Array.from({ length: N }, () => ({
    intercept: normal() * PARTICIPANT_SD,
    kadSlope: normal() * KAD_SLOPE_SD
  }));
  const itemsByKd = Array.from({ length: 4 }, (_, kd) => items.filter(item => item.kd === kd));
  const rows = [];
  let censorCount = 0;

  for (let person = 0; person < N; person++) {
    for (let kd = 0; kd < 4; kd++) {
      const group = itemsByKd[kd];
      const assignmentOrder = shuffled(group.map(item => item.id), rng);
      const aByItem = new Map(assignmentOrder.map((itemId, index) => [itemId, index < group.length / 2 ? 1 : 0]));
      for (const item of group) {
        const a = aByItem.get(item.id);
        const { k, d } = item;
        const mu = 0.40 + 0.06 * k - 0.04 * a + 0.03 * d
          + 0.04 * k * a - 0.03 * k * d + 0.02 * a * d
          + (tau + participants[person].kadSlope) * k * a * d
          + participants[person].intercept + item.intercept;
        const latentLogTime = mu + RESIDUAL_SD * normal();
        const censored = latentLogTime > CUTOFF;
        if (censored) censorCount++;
        rows.push({
          person,
          item: item.id,
          cell: (k << 2) | (a << 1) | d,
          y: censored ? CUTOFF : latentLogTime,
          censored
        });
      }
    }
  }
  return { rows, censorRate: censorCount / rows.length };
}

function participantBootstrapWeights(rows, seed) {
  const rng = mulberry32(seed);
  const counts = Array(N).fill(0);
  for (let draw = 0; draw < N; draw++) counts[Math.floor(rng() * N)]++;
  return rows.map(row => counts[row.person]);
}

function oneOuter(tau, tauIndex, replicate) {
  const seed = SEED + tauIndex * 1000003 + replicate * 1009;
  const generated = generateDataset(tau, seed);
  const fit = fitCensoredAft(generated.rows);
  if (!fit) return { failed: true, reason: "original_fit", seed, censorRate: generated.censorRate };
  const estimate = cellContrast(fit.theta);
  const bootstrap = [];
  let bootstrapFailures = 0;
  for (let draw = 0; draw < BOOT; draw++) {
    const weights = participantBootstrapWeights(generated.rows, seed + 7000001 + draw * 104729);
    const bootstrapFit = fitCensoredAft(generated.rows, weights);
    if (!bootstrapFit) {
      bootstrapFailures++;
      continue;
    }
    bootstrap.push(cellContrast(bootstrapFit.theta));
  }
  if (bootstrap.length < Math.ceil(0.90 * BOOT)) {
    return { failed: true, reason: "bootstrap_fit", seed, estimate, bootstrapFailures, censorRate: generated.censorRate };
  }
  const low = quantile(bootstrap, 0.025);
  const high = quantile(bootstrap, 0.975);
  return {
    failed: false,
    seed,
    tau,
    estimate,
    low,
    high,
    width: high - low,
    rejectsZero: low > 0 || high < 0,
    coversTruth: low <= tau && tau <= high,
    censorRate: generated.censorRate,
    bootstrapFailures
  };
}

const summaries = [];
for (let tauIndex = 0; tauIndex < TAUS.length; tauIndex++) {
  const tau = TAUS[tauIndex];
  const replicates = Array.from({ length: OUTER }, (_, replicate) => oneOuter(tau, tauIndex, replicate));
  const valid = replicates.filter(row => !row.failed);
  const rejects = valid.filter(row => row.rejectsZero).length;
  const covers = valid.filter(row => row.coversTruth).length;
  const summary = {
    tau,
    valid: valid.length,
    failed: replicates.length - valid.length,
    failedOriginalFits: replicates.filter(row => row.failed && row.reason === "original_fit").length,
    failedBootstrapFits: replicates.filter(row => row.failed && row.reason === "bootstrap_fit").length,
    rejectionRate: valid.length ? rejects / valid.length : null,
    rejectionWilson95: wilson(rejects, valid.length),
    coverage: valid.length ? covers / valid.length : null,
    coverageWilson95: wilson(covers, valid.length),
    meanEstimate: valid.length ? mean(valid.map(row => row.estimate)) : null,
    bias: valid.length ? mean(valid.map(row => row.estimate - tau)) : null,
    rmse: valid.length ? Math.sqrt(mean(valid.map(row => (row.estimate - tau) ** 2))) : null,
    meanIntervalWidth: valid.length ? mean(valid.map(row => row.width)) : null,
    meanCensorRate: mean(replicates.filter(row => row.censorRate !== undefined).map(row => row.censorRate)),
    meanBootstrapFailures: valid.length ? mean(valid.map(row => row.bootstrapFailures)) : null,
    replicates
  };
  summaries.push(summary);
  console.log(`tau=${tau} valid=${summary.valid}/${OUTER} reject=${summary.rejectionRate?.toFixed(3)} coverage=${summary.coverage?.toFixed(3)} failed=${summary.failed}`);
}

const result = {
  title: "Exploratory participant-cluster bootstrap for a fixed-bank censored-AFT K×A×D contrast",
  status: "Synthetic method diagnostic; not human-data validation and not a confirmatory procedure.",
  seed: SEED,
  design: {
    nParticipants: N,
    nFixedItems: J,
    itemMix: "balanced across four fixed K×D strata",
    randomization: "For each participant, exactly half of the fixed items in each K×D stratum receive A=1; the remainder receive A=0.",
    allRequiredChoice: true,
    timeoutSeconds: Math.exp(CUTOFF),
    participantInterceptSD: PARTICIPANT_SD,
    participantKADSlopeSD: KAD_SLOPE_SD,
    itemInterceptSD: ITEM_SD,
    residualSD: RESIDUAL_SD,
    tauLevels: TAUS,
    outerReplicationsPerTau: OUTER,
    participantBootstrapReplications: BOOT
  },
  method: "Fit eight cell means and one common scale with censored-normal AFT likelihood; compute the treatment-coded K×A×D contrast; form a percentile interval by resampling participant IDs and refitting the AFT model. The finite pair bank is held fixed; no item bootstrap is used.",
  limits: [
    "The simulated K, D, and A labels are exact; there is no manipulation noncompliance, coding error, missingness, or carryover.",
    "The participant bootstrap targets repeated sampling of participants with independently randomized within-participant schedules; it is not a conditional randomization test for a fixed participant sample.",
    "The censored-normal AFT likelihood has eight cell means and one common scale; the generator uses additive normal participant and item intercepts, with an optional participant K×A×D random slope.",
    "No model-selection comparison with no-gate or LCA is performed; the tested target is only the direct fixed-bank K×A×D contrast.",
    "All values are analyst-selected scenarios, not pilot estimates or evidence about human behavior."
  ],
  summaries
};
fs.writeFileSync(OUTPUT, JSON.stringify(result, null, 2) + "\n");

const fmt = value => value === null ? "—" : Number(value).toFixed(3);
const fmtInterval = interval => interval[0] === null ? "—" : `[${fmt(interval[0])}, ${fmt(interval[1])}]`;
const report = [
  "# H2b: participant bootstrap для фиксированного банка",
  "",
  "## Цель и границы",
  "",
  "Синтетическая recovery-диагностика одного способа оценивания прямого контраста `K×A×D` при обязательном выборе (`R=1`). Она фиксирует конечный банк пар сценариев и переносит выборочную неопределённость на участников. Результат не подтверждает психологический механизм и не является готовым подтверждающим методом.",
  "",
  "## План",
  "",
  `- На каждую внешнюю репликацию генерируются N=${N} участников и J=${J} фиксированных пар, равномерно распределённых по четырём стратам K×D.`,
  "- Для каждого участника ровно половина пар в каждой K×D-страте случайно получает A=1; каждая пара предъявляется участнику один раз.",
  `- В log-время входят главные и парные эффекты, заданный контраст τ∈{${TAUS.join(", ")}}, случайные интерсепты участника (SD=${PARTICIPANT_SD}) и пары (SD=${ITEM_SD}), остаток (SD=${RESIDUAL_SD}), а также участник-специфический K×A×D наклон (SD=${KAD_SLOPE_SD}).`,
  `- Тайм-аут ${Math.exp(CUTOFF).toFixed(1)} s учитывается как правое цензурирование; все метки точные, пропусков и несоблюдения индукции A нет.`,
  `- На каждой выборке переоцениваются восемь клеточных средних и общий масштаб censored-normal AFT. Percentile-интервал строится из ${BOOT} перевыборок участников с повторной подгонкой; фиксированные пары не перевыбираются.`,
  `- Выполнено ${OUTER} независимых внешних репликаций на каждом уровне τ; доли сопровождаются 95% Wilson-интервалами. Seed: ${SEED}.`,
  "",
  "## Результаты",
  "",
  "| Истинный τ | Валидных fit | Отклонение нуля (Wilson 95%) | Покрытие (Wilson 95%) | Смещение | RMSE | Средняя ширина | Цензура |",
  "|---:|---:|---:|---:|---:|---:|---:|---:|",
  ...summaries.map(row => `| ${fmt(row.tau)} | ${row.valid}/${OUTER} | ${fmt(row.rejectionRate)} ${fmtInterval(row.rejectionWilson95)} | ${fmt(row.coverage)} ${fmtInterval(row.coverageWilson95)} | ${fmt(row.bias)} | ${fmt(row.rmse)} | ${fmt(row.meanIntervalWidth)} | ${fmt(row.meanCensorRate)} |`),
  "",
  "## Интерпретация",
  "",
  "Эти значения характеризуют только указанную генеративную конфигурацию и реализацию percentile participant bootstrap. Проверка при τ=0 использует нулевое среднее участник-специфических K×A×D наклонов, если SD наклона положительно; это более слабый нуль, чем отсутствие эффекта у каждого участника. До пилота нельзя считать сценарные SD, долю цензурирования или предполагаемые значения τ реалистичными.",
  "",
  "Условие на конечный фиксированный банк исключает неопределённость переноса на новые пары, но не доказывает корректность bootstrap-процедуры для реального расписания. Для подтверждающего анализа остаются пилотная калибровка, ошибки измерения и кодирования, пропуски, carryover, проверка слабого нуля, альтернативные хвосты и воспроизведение фактического механизма назначения A. Отдельно нужен модельный recovery no-gate и LCA; данный скрипт оценивает только прямой контраст.",
  "",
  "## Артефакты",
  "",
  `- Скрипт: [h2b-fixed-bank-participant-bootstrap.js](h2b-fixed-bank-participant-bootstrap.js)`,
  `- Машинные результаты: [${path.basename(OUTPUT)}](${path.basename(OUTPUT)})`,
  "- Источник AFT likelihood и первичный аудит fixed-bank estimand: [h2b-kad-recovery.js](h2b-kad-recovery.js), [h2b-fixed-bank-inference.md](h2b-fixed-bank-inference.md).",
  ""
].join("\n");
fs.writeFileSync(REPORT, report, "utf8");
console.log(`Wrote ${OUTPUT}`);
console.log(`Wrote ${REPORT}`);
