// Joint nuisance-parameter recovery for a two-alternative LCA.
// Run: node research/h2b-nuisance-recovery.js [replications]
// This is a synthetic diagnostic, not evidence for the psychological model.
const fs = require("node:fs");
const path = require("node:path");

const REPS = Math.max(10, Number(process.argv[2] || 120));
const SEED = 20261203;
const N_PARTICIPANTS = 160;
const N_ITEMS = 20;
const TRIALS = 4;
const MISSING_RATE = 0.05;
const TIMEOUT = 6;
const MAX_SIM_TIME = 8;
const DT = 0.01;
const MC_PER_CELL = 600;
const RANDOM_EFFECT_SD = Math.hypot(0.12, 0.08);
const Q_LEVELS = [0.2, 0.4, 0.6];
const BIAS_LEVELS = [-0.05, 0, 0.05];
const PARAMETER_LEVELS = {
  threshold: [0.55, 0.65, 0.75],
  noise: [0.25, 0.35, 0.45],
  leak: [0.35, 0.5, 0.65],
  inhibition: [0.1, 0.25, 0.4],
  start: [0, 0.1],
  nondecision: [0.1, 0.2, 0.3]
};
const PARAMETER_NAMES = Object.keys(PARAMETER_LEVELS);
const RT_LOG_MIN = Math.log(0.2);
const RT_LOG_BIN_WIDTH = 0.1;
const RT_BINS = Math.floor((Math.log(TIMEOUT) - RT_LOG_MIN) / RT_LOG_BIN_WIDTH) + 1;
const ALPHA = 0.5;

function makeRandom(seed) {
  let state = seed >>> 0;
  let spare = null;
  function uniform() {
    let t = state += 0x6d2b79f5;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  }
  function normal() {
    if (spare !== null) {
      const value = spare;
      spare = null;
      return value;
    }
    let u = 0;
    while (u === 0) u = uniform();
    const v = uniform();
    const radius = Math.sqrt(-2 * Math.log(u));
    const angle = 2 * Math.PI * v;
    spare = radius * Math.sin(angle);
    return radius * Math.cos(angle);
  }
  return { uniform, normal };
}

function clamp(x, lo, hi) { return Math.max(lo, Math.min(hi, x)); }
function inputKey(q1, q2, bias) { return [q1.toFixed(2), q2.toFixed(2), bias.toFixed(2)].join("|"); }
function makeInputs() {
  const inputs = [];
  for (const q1 of Q_LEVELS) for (const q2 of Q_LEVELS) for (const bias of BIAS_LEVELS) {
    inputs.push({ q1, q2, bias, key: inputKey(q1, q2, bias) });
  }
  return inputs;
}
const INPUTS = makeInputs();

function makeParameterGrid() {
  const grid = [];
  for (const threshold of PARAMETER_LEVELS.threshold)
    for (const noise of PARAMETER_LEVELS.noise)
      for (const leak of PARAMETER_LEVELS.leak)
        for (const inhibition of PARAMETER_LEVELS.inhibition)
          for (const start of PARAMETER_LEVELS.start)
            for (const nondecision of PARAMETER_LEVELS.nondecision)
              grid.push({ threshold, noise, leak, inhibition, start, nondecision });
  return grid;
}
const PARAMETER_GRID = makeParameterGrid();

function simulateLca(input, params, rng, randomEffectSd = 0) {
  const i1 = input.q1 + input.bias / 2;
  const i2 = input.q2 - input.bias / 2;
  let x1 = params.start;
  let x2 = params.start;
  const sqrtDt = Math.sqrt(DT);
  const steps = Math.floor(MAX_SIM_TIME / DT);
  for (let step = 1; step <= steps; step++) {
    const old1 = x1;
    const old2 = x2;
    x1 = Math.max(0, old1 + DT * (i1 - params.leak * old1 - params.inhibition * old2)
      + params.noise * sqrtDt * rng.normal());
    x2 = Math.max(0, old2 + DT * (i2 - params.leak * old2 - params.inhibition * old1)
      + params.noise * sqrtDt * rng.normal());
    if (x1 >= params.threshold || x2 >= params.threshold) {
      const choice = x1 === x2 ? (rng.uniform() < 0.5 ? 1 : 0) : (x1 > x2 ? 1 : 0);
      let rt = params.nondecision + step * DT;
      if (randomEffectSd > 0) rt *= Math.exp(randomEffectSd * rng.normal());
      return { rt, choice };
    }
  }
  return { rt: MAX_SIM_TIME, choice: null };
}

function binIndex(logRt) {
  return clamp(Math.floor((logRt - RT_LOG_MIN) / RT_LOG_BIN_WIDTH), 0, RT_BINS - 1);
}

function buildPredictionCache() {
  const cache = new Map();
  const rng = makeRandom(SEED + 1);
  let done = 0;
  const total = INPUTS.length * PARAMETER_GRID.length;
  for (const params of PARAMETER_GRID) {
    for (const input of INPUTS) {
      const counts = [Array(RT_BINS).fill(0), Array(RT_BINS).fill(0)];
      let censored = 0;
      let chosen1 = 0;
      let responded = 0;
      for (let sample = 0; sample < MC_PER_CELL; sample++) {
        const trial = simulateLca(input, params, rng, RANDOM_EFFECT_SD);
        if (trial.rt >= TIMEOUT || trial.choice === null) {
          censored++;
          continue;
        }
        counts[trial.choice][binIndex(Math.log(trial.rt))]++;
        responded++;
        chosen1 += trial.choice;
      }
      const denominator = MC_PER_CELL + ALPHA * (2 * RT_BINS + 1);
      const jointProb = counts.map(choiceCounts => choiceCounts.map(count => (count + ALPHA) / denominator));
      const rtProb = counts[0].map((count, bin) => (count + counts[1][bin] + 2 * ALPHA) / denominator);
      const pCensored = (censored + ALPHA) / denominator;
      const pChoice1 = (chosen1 + 2 * ALPHA) / (responded + 4 * ALPHA);
      cache.set(input.key + "|" + paramsKey(params), { rtProb, jointProb, pCensored, pChoice1 });
      done++;
      if (done % 3000 === 0) console.log("Prediction cells " + done + "/" + total);
    }
  }
  return cache;
}

function paramsKey(params) { return PARAMETER_NAMES.map(name => params[name]).join("|"); }
function aggregate(rows) {
  const cells = new Map();
  for (const row of rows) {
    if (row.missing) continue;
    if (!cells.has(row.input.key)) cells.set(row.input.key, {
      bins: Array(RT_BINS).fill(0),
      choiceBins: [Array(RT_BINS).fill(0), Array(RT_BINS).fill(0)],
      censored: 0, choices: []
    });
    const cell = cells.get(row.input.key);
    if (row.censored) cell.censored++;
    else {
      const bin = binIndex(Math.log(row.rt));
      cell.bins[bin]++;
      cell.choiceBins[row.choice][bin]++;
      cell.choices.push(row.choice);
    }
  }
  return cells;
}
function logLikelihood(cells, params, cache, useChoice) {
  let score = 0;
  for (const [key, observed] of cells) {
    const pred = cache.get(key + "|" + paramsKey(params));
    for (let i = 0; i < RT_BINS; i++) {
      if (useChoice) {
        for (let choice = 0; choice <= 1; choice++) {
          if (observed.choiceBins[choice][i]) score += observed.choiceBins[choice][i] * Math.log(pred.jointProb[choice][i]);
        }
      } else if (observed.bins[i]) score += observed.bins[i] * Math.log(pred.rtProb[i]);
    }
    if (observed.censored) score += observed.censored * Math.log(pred.pCensored);
  }
  return score;
}
function fitParameters(trainRows, cache, useChoice) {
  const cells = aggregate(trainRows);
  let best = null;
  const profile = [];
  for (const params of PARAMETER_GRID) {
    const score = logLikelihood(cells, params, cache, useChoice);
    profile.push({ params, score });
    if (!best || score > best.score) best = { params, score };
  }
  profile.sort((a, b) => b.score - a.score);
  return { ...best, nearBest: profile.filter(entry => best.score - entry.score <= 2).length,
    secondBestDelta: best.score - profile[1].score };
}

function pearson(a, b) {
  const ma = a.reduce((s, x) => s + x, 0) / a.length;
  const mb = b.reduce((s, x) => s + x, 0) / b.length;
  let cov = 0, va = 0, vb = 0;
  for (let i = 0; i < a.length; i++) {
    cov += (a[i] - ma) * (b[i] - mb);
    va += (a[i] - ma) ** 2;
    vb += (b[i] - mb) ** 2;
  }
  return cov / Math.sqrt(Math.max(1e-12, va * vb));
}
function wilson(successes, n) {
  const z = 1.96, p = successes / n, den = 1 + z * z / n;
  const mid = (p + z * z / (2 * n)) / den;
  const half = z * Math.sqrt((p * (1 - p) + z * z / (4 * n)) / n) / den;
  return [Math.max(0, mid - half), Math.min(1, mid + half)];
}
function recoveryParams(rep) {
  const multipliers = [1, 7, 11, 13, 17, 19];
  const out = {};
  for (let j = 0; j < PARAMETER_NAMES.length; j++) {
    const name = PARAMETER_NAMES[j];
    const levels = PARAMETER_LEVELS[name];
    const stratum = (rep * multipliers[j]) % REPS;
    out[name] = levels[Math.floor(stratum * levels.length / REPS)];
  }
  return out;
}

function makeDataset(rep, trueParams, rng) {
  const participantEffects = Array.from({ length: N_PARTICIPANTS }, () => 0.12 * rng.normal());
  const itemEffects = Array.from({ length: N_ITEMS }, () => 0.08 * rng.normal());
  const rows = [];
  for (let participant = 0; participant < N_PARTICIPANTS; participant++) {
    const bias = BIAS_LEVELS[participant % BIAS_LEVELS.length];
    for (const q1 of Q_LEVELS) for (const q2 of Q_LEVELS) {
      for (let conflict = 0; conflict <= 1; conflict++) for (let trialIndex = 0; trialIndex < TRIALS; trialIndex++) {
        const item = Math.floor(rng.uniform() * N_ITEMS);
        const input = { q1, q2, bias, key: inputKey(q1, q2, bias) };
        const process = simulateLca(input, trueParams, rng, 0);
        const latentRt = process.rt * Math.exp(participantEffects[participant] + itemEffects[item]);
        const censored = process.choice === null || latentRt >= TIMEOUT;
        const rt = censored ? TIMEOUT : latentRt;
        rows.push({ participant, item, conflict, input, rt, censored,
          choice: censored ? null : process.choice, missing: rng.uniform() < MISSING_RATE });
      }
    }
  }
  return rows;
}
function splitRows(rows) {
  const train = [], test = [];
  for (const row of rows) {
    const heldout = row.participant % 5 === 0 || row.item % 5 === 0;
    (heldout ? test : train).push(row);
  }
  return { train, test };
}
function scoreRows(rows, params, cache) {
  const cells = aggregate(rows);
  let score = 0, n = 0, brier = 0, nChoice = 0;
  for (const [key, cell] of cells) {
    const pred = cache.get(key + "|" + paramsKey(params));
    for (let i = 0; i < RT_BINS; i++) {
      score += cell.bins[i] * Math.log(pred.rtProb[i]);
      n += cell.bins[i];
    }
    score += cell.censored * Math.log(pred.pCensored);
    n += cell.censored;
    for (const choice of cell.choices) {
      brier += (pred.pChoice1 - choice) ** 2;
      nChoice++;
    }
  }
  return { heldoutLogScore: score / Math.max(1, n), choiceBrier: brier / Math.max(1, nChoice), n, nChoice };
}

function estimateMeasurementReliability(sd, n = 100000) {
  const rng = makeRandom(SEED + Math.round(sd * 10000) + 7);
  const pairs = Object.fromEntries(["p", "a", "q", "m", "chi", "bias"].map(k => [k, [[], []]]));
  for (let i = 0; i < n; i++) {
    const q = Q_LEVELS[Math.floor(rng.uniform() * Q_LEVELS.length)];
    const p = 0.65 + 0.30 * rng.uniform();
    const a = q / p;
    const m = 0.1 + 0.8 * rng.uniform();
    const chi = 0.45 + 0.5 * rng.uniform();
    const bias = BIAS_LEVELS[Math.floor(rng.uniform() * BIAS_LEVELS.length)];
    const pObs = clamp(p + sd * rng.normal(), 0.4, 0.99);
    const aObs = clamp(a + sd * rng.normal(), 0.01, 1);
    const qObs = clamp(pObs * aObs, 0.1, 0.7);
    const mObs = clamp(m + sd * rng.normal(), 0.01, 0.99);
    const chiObs = clamp(chi + sd * rng.normal(), 0.01, 0.99);
    const biasObs = clamp(bias + sd * rng.normal(), -0.1, 0.1);
    for (const [key, truth, obs] of [["p", p, pObs], ["a", a, aObs], ["q", q, qObs], ["m", m, mObs], ["chi", chi, chiObs], ["bias", bias, biasObs]]) {
      pairs[key][0].push(truth); pairs[key][1].push(obs);
    }
  }
  return Object.fromEntries(Object.entries(pairs).map(([key, pair]) => [key, pearson(pair[0], pair[1]) ** 2]));
}
function measurementTable() {
  return [0, 0.05, 0.1].map(sd => ({ sd, reliability: estimateMeasurementReliability(sd) }));
}

function summarizeMode(raw, mode) {
  const summary = {};
  for (const name of PARAMETER_NAMES) {
    const trueValues = raw.map(row => row.trueParams[name]);
    const estimates = raw.map(row => row[mode].estimate[name]);
    const successes = raw.filter(row => row[mode].estimate[name] === row.trueParams[name]).length;
    summary[name] = {
      exactRate: successes / raw.length,
      exactWilson: wilson(successes, raw.length),
      mae: raw.reduce((sum, row) => sum + Math.abs(row[mode].estimate[name] - row.trueParams[name]), 0) / raw.length,
      correlation: pearson(trueValues, estimates)
    };
  }
  const joint = raw.filter(row => PARAMETER_NAMES.every(name => row.trueParams[name] === row[mode].estimate[name])).length;
  const pairs = [];
  for (let i = 0; i < PARAMETER_NAMES.length; i++) for (let j = i + 1; j < PARAMETER_NAMES.length; j++) {
    const a = PARAMETER_NAMES[i], b = PARAMETER_NAMES[j];
    const corr = pearson(raw.map(row => row[mode].estimate[a] - row.trueParams[a]), raw.map(row => row[mode].estimate[b] - row.trueParams[b]));
    pairs.push({ a, b, errorCorrelation: corr });
  }
  pairs.sort((a, b) => Math.abs(b.errorCorrelation) - Math.abs(a.errorCorrelation));
  return {
    replications: raw.length,
    jointExactRate: joint / raw.length,
    jointExactWilson: wilson(joint, raw.length),
    meanNearBest: raw.reduce((sum, row) => sum + row[mode].nearBest, 0) / raw.length,
    fractionNearBestNonUnique: raw.filter(row => row[mode].nearBest > 1).length / raw.length,
    meanSecondBestDelta: raw.reduce((sum, row) => sum + row[mode].secondBestDelta, 0) / raw.length,
    parameters: summary,
    largestErrorCorrelations: pairs.slice(0, 5),
    meanHeldoutLogScore: raw.reduce((sum, row) => sum + row[mode].heldoutLogScore, 0) / raw.length,
    meanChoiceBrier: raw.reduce((sum, row) => sum + row[mode].choiceBrier, 0) / raw.length
  };
}
function summarize(raw) {
  return { rtOnly: summarizeMode(raw, "rtOnly"), jointTraining: summarizeMode(raw, "jointTraining") };
}

function pct(x) { return (100 * x).toFixed(1) + "%"; }
function renderReport(payload) {
  const s = payload.summary;
  const lines = [
    "# H2b: nuisance-aware parameter recovery LCA",
    "",
    "Результаты ниже получены только на синтетических данных. Они проверяют вычислительную идентифицируемость конкретной упрощённой LCA-подгонки, а не психологическую истинность модели.",
    "",
    "## Спецификация диагностического recovery",
    "",
    "- Сопоставлены два режима оценки LCA-параметров: только marginal log-RT и совместный training likelihood выбора × RT. В обоих режимах первичный held-out score остаётся marginal log-RT; choice Brier — вторичная проверка.",
    "- Совместно варьируются threshold, noise, leak, lateral inhibition, starting activity и mean nondecision time: " + PARAMETER_GRID.length + " комбинаций на 27 сочетаниях p×a-входов и pre-cue bias.",
    "- Синтетические данные имитируют N = " + N_PARTICIPANTS + " участников, " + N_ITEMS + " пар содержаний, " + TRIALS + " повторов на клетку, " + pct(MISSING_RATE) + " MCAR и тайм-аут " + TIMEOUT + " s; split по participant ∪ item.",
    "- В данных есть participant/item random intercepts (SD .12/.08 на log-RT). Фиттер интегрирует известную маргинальную SD " + RANDOM_EFFECT_SD.toFixed(3) + "; индивидуальные random effects не оцениваются.",
    "- " + REPS + " Latin-hypercube наборов параметров с равным покрытием значений каждого из шести параметров; prediction likelihood использует " + MC_PER_CELL + " simulation paths per input/parameter cell и log-RT bins ширины " + RT_LOG_BIN_WIDTH + ".",
    "",
    "## Восстановление параметров",
    "",
    "### RT-only fit",
    "",
    "| Параметр | Exact | 95% Wilson | MAE | Corr(true, estimate) |",
    "|---|---:|---:|---:|---:|"
  ];
  for (const name of PARAMETER_NAMES) {
    const x = s.rtOnly.parameters[name];
    lines.push("| " + name + " | " + pct(x.exactRate) + " | " + pct(x.exactWilson[0]) + "–" + pct(x.exactWilson[1])
      + " | " + x.mae.toFixed(3) + " | " + x.correlation.toFixed(3) + " |");
  }
  lines.push(
    "",
    "Совместное точное восстановление всех шести параметров: " + pct(s.rtOnly.jointExactRate) + " (95% Wilson " + pct(s.rtOnly.jointExactWilson[0]) + "–" + pct(s.rtOnly.jointExactWilson[1]) + "). Среднее число grid-кандидатов с ΔlogLik ≤ 2: " + s.rtOnly.meanNearBest.toFixed(2) + "; доля наборов с несколькими такими кандидатами: " + pct(s.rtOnly.fractionNearBestNonUnique) + ". Средний разрыв между лучшим и вторым grid-кандидатом: " + s.rtOnly.meanSecondBestDelta.toFixed(2) + " log-likelihood единиц.",
    "",
    "### Joint choice × RT fit",
    "",
    "| Параметр | Exact | 95% Wilson | MAE | Corr(true, estimate) |",
    "|---|---:|---:|---:|---:|"
  );
  for (const name of PARAMETER_NAMES) {
    const x = s.jointTraining.parameters[name];
    lines.push("| " + name + " | " + pct(x.exactRate) + " | " + pct(x.exactWilson[0]) + "–" + pct(x.exactWilson[1])
      + " | " + x.mae.toFixed(3) + " | " + x.correlation.toFixed(3) + " |");
  }
  lines.push(
    "",
    "Совместное точное восстановление всех шести параметров: " + pct(s.jointTraining.jointExactRate) + " (95% Wilson " + pct(s.jointTraining.jointExactWilson[0]) + "–" + pct(s.jointTraining.jointExactWilson[1]) + "). Среднее число grid-кандидатов с ΔlogLik ≤ 2: " + s.jointTraining.meanNearBest.toFixed(2) + "; доля наборов с несколькими такими кандидатами: " + pct(s.jointTraining.fractionNearBestNonUnique) + ". Средний разрыв между лучшим и вторым grid-кандидатом: " + s.jointTraining.meanSecondBestDelta.toFixed(2) + " log-likelihood единиц.",
    "",
    "## Пары параметров с наиболее коррелированными ошибками",
    "",
    "| Режим fit | Пара | Corr(error estimates) |",
    "|---|---|---:|"
  );
  for (const mode of ["rtOnly", "jointTraining"]) for (const x of s[mode].largestErrorCorrelations) {
    lines.push("| " + mode + " | " + x.a + " / " + x.b + " | " + x.errorCorrelation.toFixed(3) + " |");
  }
  lines.push(
    "",
    "## Измерительная надёжность в сценариях предыдущего стресс-теста",
    "",
    "Это Monte Carlo расчёт implied reliability (corr² latent, observed) при заданной генерации ошибок и clipping; значения не являются оценками надёжности в человеческой выборке.",
    "",
    "| SD ошибки | p | a | p×a | m | χ | bias |",
    "|---:|---:|---:|---:|---:|---:|---:|"
  );
  for (const row of payload.measurementReliability) {
    const r = row.reliability;
    lines.push("| " + row.sd.toFixed(2) + " | " + r.p.toFixed(3) + " | " + r.a.toFixed(3) + " | " + r.q.toFixed(3)
      + " | " + r.m.toFixed(3) + " | " + r.chi.toFixed(3) + " | " + r.bias.toFixed(3) + " |");
  }
  lines.push(
    "",
    "Для отдельной ошибки кодирования шлюза вероятность сохранения истинной метки равна 1−ε: 100%, 90% и 80% при заданных flip rates 0%, 10% и 20% соответственно.",
    "",
    "## Holdout и вторичная проверка выбора",
    "",
    "| Режим обучения параметров | Held-out marginal log-RT | Choice Brier (secondary) |",
    "|---|---:|---:|",
    "| RT-only | " + s.rtOnly.meanHeldoutLogScore.toFixed(4) + " | " + s.rtOnly.meanChoiceBrier.toFixed(4) + " |",
    "| Joint choice × RT | " + s.jointTraining.meanHeldoutLogScore.toFixed(4) + " | " + s.jointTraining.meanChoiceBrier.toFixed(4) + " |",
    "",
    "## Ограничения и интерпретация",
    "",
    "1. Это conditional parameter recovery для одной LCA-структуры и известной маргинальной participant/item SD. Восстановление случайных эффектов и их корреляционной структуры не проверялось.",
    "2. Подгонка использует точные симулированные p×a и bias. Таблица надёжности показывает только последствия заданных шумов, но fitting пока не интегрирует ошибку измерения как latent-variable модель.",
    "3. Grid покрывает шесть параметров совместно, но остаётся дискретным и задан до симуляции; успешное восстановление на этих точках не доказывает идентифицируемость между ними.",
    "4. Histogram likelihood конечна по Monte Carlo и bin width. До пререгистрации требуется оценить Monte Carlo error для полной nuisance-grid и проверить альтернативные ширины бинов.",
    "5. Joint choice × RT likelihood использует вторичный choice outcome только для оценки параметров; кандидаты всё равно ранжируются по held-out log-RT. До пререгистрации нужно заранее выбрать, допускается ли такое использование choice в fitting.",
    "6. Одни лишь LCA parameter-recovery результаты не заменяют генератор × fitted-model comparison между gated, no-gate и LCA моделями при полной nuisance-подгонке.",
    "",
    "Стресс-тест #9 уже показал, что текущий gated/no-gate анализ с общим latency score не готов к подтверждению. Этот отчёт продвигает nuisance-aware recovery LCA, но подтверждающий H2b-дизайн требует ещё интеграции ошибок измерения и повторной полной model-recovery матрицы.",
    ""
  );
  return lines.join("\n");
}

function main() {
  console.log("Building joint LCA nuisance-parameter prediction grid: " + PARAMETER_GRID.length + " × " + INPUTS.length + " × " + MC_PER_CELL + " paths...");
  const cache = buildPredictionCache();
  const rng = makeRandom(SEED + 2);
  const raw = [];
  for (let rep = 0; rep < REPS; rep++) {
    const trueParams = recoveryParams(rep);
    const rows = makeDataset(rep, trueParams, rng);
    const { train, test } = splitRows(rows);
    const fitRt = fitParameters(train, cache, false);
    const fitJoint = fitParameters(train, cache, true);
    const heldoutRt = scoreRows(test, fitRt.params, cache);
    const heldoutJoint = scoreRows(test, fitJoint.params, cache);
    raw.push({ rep, trueParams,
      rtOnly: { estimate: fitRt.params, trainScore: fitRt.score, nearBest: fitRt.nearBest,
        secondBestDelta: fitRt.secondBestDelta, heldoutLogScore: heldoutRt.heldoutLogScore, choiceBrier: heldoutRt.choiceBrier },
      jointTraining: { estimate: fitJoint.params, trainScore: fitJoint.score, nearBest: fitJoint.nearBest,
        secondBestDelta: fitJoint.secondBestDelta, heldoutLogScore: heldoutJoint.heldoutLogScore, choiceBrier: heldoutJoint.choiceBrier },
      nTrain: train.filter(row => !row.missing).length, nTest: heldoutRt.n });
    if ((rep + 1) % 5 === 0) console.log("Recovery replicate " + (rep + 1) + "/" + REPS);
  }
  const payload = {
    seed: SEED, replications: REPS, parameterLevels: PARAMETER_LEVELS,
    parameterGridSize: PARAMETER_GRID.length, inputCells: INPUTS.length,
    mcPerCell: MC_PER_CELL, randomEffectSd: RANDOM_EFFECT_SD,
    measurementReliability: measurementTable(), summary: summarize(raw), raw
  };
  const reportPath = path.join(__dirname, "h2b-nuisance-recovery-report.md");
  const resultsPath = path.join(__dirname, "h2b-nuisance-recovery-results.json");
  fs.writeFileSync(resultsPath, JSON.stringify(payload, null, 2) + "\n", "utf8");
  fs.writeFileSync(reportPath, renderReport(payload), "utf8");
  console.log("Wrote " + reportPath + " and " + resultsPath);
}
main();
