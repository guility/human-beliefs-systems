// Exploratory H2b parameter/model recovery; dependency-free Node.js.
// Run: node research/h2b-recovery.js [replications]
const fs = require("node:fs");
const path = require("node:path");

const REPS = Math.max(2, Number(process.argv[2] || 36));
const SEED = 20261202;
const ITEMS = 20;
const Q_LEVELS = [0.2, 0.4, 0.6];
const BIAS_LEVELS = [-0.05, 0, 0.05];
const THRESHOLDS = [0.55, 0.65, 0.75];
const NOISES = [0.25, 0.35, 0.45];
const GATE_EFFECTS = [0.05, 0.15, 0.30];
const LCA_FIXED = { leak: 0.5, inhibition: 0.25, nondecision: 0.2 };
const DT = 0.01;
const MAX_SIM_TIME = 8;
const MC_PER_CELL = 4000;
const RT_LOG_MIN = Math.log(0.2);
const RT_LOG_BIN_WIDTH = 0.1;
const RT_BINS = Math.ceil((Math.log(MAX_SIM_TIME) - RT_LOG_MIN) / RT_LOG_BIN_WIDTH) + 1;
const HISTOGRAM_ALPHA = 0.5;

function mulberry32(seed) {
  return function () {
    let t = (seed += 0x6d2b79f5);
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}
const random = mulberry32(SEED);
let spareNormal = null;
function normal() {
  if (spareNormal !== null) {
    const value = spareNormal;
    spareNormal = null;
    return value;
  }
  let u = 0;
  while (u === 0) u = random();
  const v = random();
  const radius = Math.sqrt(-2 * Math.log(u));
  const angle = 2 * Math.PI * v;
  spareNormal = radius * Math.sin(angle);
  return radius * Math.cos(angle);
}
function logistic(x) {
  if (x >= 0) return 1 / (1 + Math.exp(-x));
  const e = Math.exp(x);
  return e / (1 + e);
}
function normalCdf(x) {
  const z = Math.abs(x) / Math.sqrt(2);
  const t = 1 / (1 + 0.3275911 * z);
  const erf = 1 - (((((1.061405429 * t - 1.453152027) * t) + 1.421413741) * t - 0.284496736) * t + 0.254829592) * t * Math.exp(-z * z);
  return x >= 0 ? (1 + erf) / 2 : (1 - erf) / 2;
}
function logNormalDensity(y, mean, sd) {
  const z = (y - mean) / sd;
  return -Math.log(sd) - 0.5 * z * z - 0.9189385332046727;
}
function logNormalSurvival(cut, mean, sd) {
  const z = (cut - mean) / sd;
  return Math.log(Math.max(1e-12, 1 - normalCdf(z)));
}
function solve(A, b) {
  const n = b.length;
  const m = A.map((row, i) => row.slice().concat([b[i]]));
  for (let col = 0; col < n; col++) {
    let pivot = col;
    for (let r = col + 1; r < n; r++) {
      if (Math.abs(m[r][col]) > Math.abs(m[pivot][col])) pivot = r;
    }
    if (Math.abs(m[pivot][col]) < 1e-10) m[pivot][col] += 1e-7;
    [m[col], m[pivot]] = [m[pivot], m[col]];
    const d = m[col][col];
    for (let j = col; j <= n; j++) m[col][j] /= d;
    for (let r = 0; r < n; r++) {
      if (r === col) continue;
      const f = m[r][col];
      for (let j = col; j <= n; j++) m[r][j] -= f * m[col][j];
    }
  }
  return m.map(row => row[n]);
}
function feature(row, includeGate) {
  const xs = [1];
  if (includeGate) xs.push(row.conflict);
  xs.push(
    row.p1, row.p2, row.a1, row.a2, row.m1, row.m2,
    row.chi1, row.chi2, row.q1, row.q2, row.bias, row.trialPosition
  );
  return xs;
}
function fitOls(rows, includeGate) {
  const use = rows.filter(r => !r.missing && !r.censored);
  const k = includeGate ? 14 : 13;
  const xtx = Array.from({ length: k }, () => Array(k).fill(0));
  const xty = Array(k).fill(0);
  for (const row of use) {
    const x = feature(row, includeGate);
    for (let i = 0; i < k; i++) {
      xty[i] += x[i] * row.y;
      for (let j = 0; j <= i; j++) xtx[i][j] += x[i] * x[j];
    }
  }
  for (let i = 0; i < k; i++) {
    for (let j = 0; j < i; j++) xtx[j][i] = xtx[i][j];
    if (i > 0) xtx[i][i] += 1e-8;
  }
  const beta = solve(xtx, xty);
  let ss = 0;
  for (const row of use) {
    const x = feature(row, includeGate);
    let mu = 0;
    for (let i = 0; i < k; i++) mu += beta[i] * x[i];
    ss += (row.y - mu) ** 2;
  }
  const sd = Math.max(0.04, Math.sqrt(ss / Math.max(1, use.length - k)));
  return { beta, sd };
}
function predictOls(row, fit, includeGate) {
  const x = feature(row, includeGate);
  let mu = 0;
  for (let i = 0; i < x.length; i++) mu += fit.beta[i] * x[i];
  return { mean: mu, sd: fit.sd };
}
function inputPair(row) {
  return [row.q1 + row.bias / 2, row.q2 - row.bias / 2];
}
function simulateLca(row, params, deadlineForSimulation = MAX_SIM_TIME) {
  const [i1, i2] = inputPair(row);
  let x1 = 0;
  let x2 = 0;
  const sqrtDt = Math.sqrt(DT);
  const maxSteps = Math.floor(deadlineForSimulation / DT);
  for (let step = 1; step <= maxSteps; step++) {
    const old1 = x1;
    const old2 = x2;
    x1 = Math.max(0, old1 + DT * (i1 - params.leak * old1 - params.inhibition * old2) + params.noise * sqrtDt * normal());
    x2 = Math.max(0, old2 + DT * (i2 - params.leak * old2 - params.inhibition * old1) + params.noise * sqrtDt * normal());
    if (x1 >= params.threshold || x2 >= params.threshold) {
      const choice = x1 === x2 ? (random() < 0.5 ? 1 : 0) : (x1 > x2 ? 1 : 0);
      return { rt: params.nondecision + step * DT, choice, censoredAtMax: false };
    }
  }
  return { rt: deadlineForSimulation, choice: null, censoredAtMax: true };
}
function qIndex(q) {
  return Math.max(0, Math.min(2, Math.round((q - 0.2) / 0.2)));
}
function biasIndex(b) {
  return Math.max(0, Math.min(2, Math.round((b + 0.05) / 0.05)));
}
function cacheKey(row, theta, noise) {
  return [qIndex(row.q1), qIndex(row.q2), biasIndex(row.bias), theta, noise].join("|");
}
function rtBinIndex(y) {
  return Math.max(0, Math.min(RT_BINS - 1, Math.floor((y - RT_LOG_MIN) / RT_LOG_BIN_WIDTH)));
}
function buildLcaCache() {
  const cache = new Map();
  for (const q1 of Q_LEVELS) {
    for (const q2 of Q_LEVELS) {
      for (const bias of BIAS_LEVELS) {
        const fake = { q1, q2, bias };
        for (const threshold of THRESHOLDS) {
          for (const noise of NOISES) {
            const params = { ...LCA_FIXED, threshold, noise };
            const counts = [Array(RT_BINS).fill(0), Array(RT_BINS).fill(0)];
            let wins = 0;
            let noResponse = 0;
            let censoredAt4 = 0;
            let censoredAt6 = 0;
            for (let j = 0; j < MC_PER_CELL; j++) {
              const trial = simulateLca(fake, params);
              if (trial.censoredAtMax) {
                noResponse++;
                censoredAt4++;
                censoredAt6++;
                continue;
              }
              const y = Math.log(trial.rt);
              counts[trial.choice][rtBinIndex(y)]++;
              wins += trial.choice;
              if (trial.rt >= 4) censoredAt4++;
              if (trial.rt >= 6) censoredAt6++;
            }
            const denominator = MC_PER_CELL + HISTOGRAM_ALPHA * (2 * RT_BINS + 1);
            const jointProb = [[], []];
            const rtProb = [];
            for (let bin = 0; bin < RT_BINS; bin++) {
              const count0 = counts[0][bin];
              const count1 = counts[1][bin];
              jointProb[0][bin] = (count0 + HISTOGRAM_ALPHA) / denominator;
              jointProb[1][bin] = (count1 + HISTOGRAM_ALPHA) / denominator;
              rtProb[bin] = (count0 + count1 + 2 * HISTOGRAM_ALPHA) / denominator;
            }
            const responded = MC_PER_CELL - noResponse;
            cache.set(cacheKey(fake, threshold, noise), {
              jointProb,
              rtProb,
              pChoice1: (wins + HISTOGRAM_ALPHA * RT_BINS) / Math.max(1, responded + 2 * HISTOGRAM_ALPHA * RT_BINS),
              pCensoredAt4: (censoredAt4 + HISTOGRAM_ALPHA) / (MC_PER_CELL + 2 * HISTOGRAM_ALPHA),
              pCensoredAt6: (censoredAt6 + HISTOGRAM_ALPHA) / (MC_PER_CELL + 2 * HISTOGRAM_ALPHA),
              maxCensorRate: noResponse / MC_PER_CELL
            });
          }
        }
      }
    }
  }
  return cache;
}
function getLcaPrediction(cache, row, threshold, noise) {
  return cache.get(cacheKey(row, threshold, noise));
}
function fitLca(rows, cache) {
  let best = null;
  for (const threshold of THRESHOLDS) {
    for (const noise of NOISES) {
      let score = 0;
      let count = 0;
      for (const row of rows) {
        if (row.missing) continue;
        const prediction = getLcaPrediction(cache, row, threshold, noise);
        if (row.censored) score += Math.log(row.deadline <= 4 ? prediction.pCensoredAt4 : prediction.pCensoredAt6);
        else {
          const choiceIndex = row.choice === 1 || row.choice === true ? 1
            : row.choice === 0 || row.choice === false ? 0 : -1;
          if (choiceIndex < 0 || !prediction.jointProb[choiceIndex]) {
            throw new Error("Invalid choice category in LCA fit: " + String(row.choice)
              + "; censored=" + String(row.censored) + "; deadline=" + String(row.deadline)
              + "; rt=" + String(row.rt));
          }
          score += Math.log(prediction.jointProb[choiceIndex][rtBinIndex(row.y)]);
        }
        count++;
      }
      if (!best || score > best.score) best = { threshold, noise, score, count };
    }
  }
  return best;
}
function fitChoiceLogit(rows) {
  const use = rows.filter(r => !r.missing && !r.censored && r.choice !== null);
  let a = 0;
  let b = 1;
  for (let iteration = 0; iteration < 50; iteration++) {
    let g0 = 0, g1 = 0, h00 = 1e-6, h01 = 0, h11 = 1e-6;
    for (const row of use) {
      const [i1, i2] = inputPair(row);
      const x = i1 - i2;
      const p = logistic(a + b * x);
      const e = row.choice - p;
      const w = p * (1 - p);
      g0 += e; g1 += e * x;
      h00 += w; h01 += w * x; h11 += w * x * x;
    }
    const det = h00 * h11 - h01 * h01;
    const da = (h11 * g0 - h01 * g1) / det;
    const db = (-h01 * g0 + h00 * g1) / det;
    a += da; b += db;
    if (Math.abs(da) + Math.abs(db) < 1e-7) break;
  }
  return { intercept: a, slope: b };
}
function meanHeldoutScore(rows, predictor) {
  let score = 0, n = 0;
  for (const row of rows) {
    if (row.missing) continue;
    const pred = predictor(row);
    if (row.censored) score += logNormalSurvival(Math.log(row.deadline), pred.mean, pred.sd);
    else score += logNormalDensity(row.y, pred.mean, pred.sd);
    n++;
  }
  return score / Math.max(1, n);
}
function meanHeldoutLcaScore(rows, cache, threshold, noise) {
  let score = 0, n = 0;
  for (const row of rows) {
    if (row.missing) continue;
    const prediction = getLcaPrediction(cache, row, threshold, noise);
    if (row.censored) score += Math.log(row.deadline <= 4 ? prediction.pCensoredAt4 : prediction.pCensoredAt6);
    else score += Math.log(prediction.rtProb[rtBinIndex(row.y)] / RT_LOG_BIN_WIDTH);
    n++;
  }
  return score / Math.max(1, n);
}
function brier(rows, predictChoice) {
  let sum = 0, n = 0;
  for (const row of rows) {
    if (row.missing || row.censored || row.choice === null) continue;
    const p = predictChoice(row);
    sum += (p - row.choice) ** 2;
    n++;
  }
  return sum / Math.max(1, n);
}
function generateDataset(design, generator, rep, gateEffect, trueLca) {
  const partEffects = Array.from({ length: design.n }, () => normal() * 0.12);
  const itemEffects = Array.from({ length: ITEMS }, () => normal() * 0.08);
  const rows = [];
  for (let participant = 0; participant < design.n; participant++) {
    const bias = BIAS_LEVELS[participant % BIAS_LEVELS.length];
    for (let i = 0; i < Q_LEVELS.length; i++) {
      for (let j = 0; j < Q_LEVELS.length; j++) {
        for (let conflict = 0; conflict <= 1; conflict++) {
          for (let r = 0; r < design.trials; r++) {
            const item = Math.floor(random() * ITEMS);
            const q1 = Q_LEVELS[i];
            const q2 = Q_LEVELS[j];
            const p1 = 0.65 + 0.30 * random();
            const p2 = 0.65 + 0.30 * random();
            const a1 = q1 / p1;
            const a2 = q2 / p2;
            const m1 = 0.1 + 0.8 * random();
            const m2 = 0.1 + 0.8 * random();
            const chi1 = 0.45 + 0.5 * random();
            const chi2 = 0.45 + 0.5 * random();
            const trialPosition = random() - 0.5;
            const row = {
              participant, item, conflict, q1, q2, p1, p2, a1, a2, m1, m2,
              chi1, chi2, bias, trialPosition, deadline: design.timeout,
              missing: random() < design.missing, censored: false, choice: null
            };
            let rt;
            if (generator === "lca") {
              const trial = simulateLca(row, trueLca);
              if (trial.censoredAtMax) {
                rt = design.timeout;
                row.choice = null;
              } else {
                rt = trial.rt * Math.exp(partEffects[participant] + itemEffects[item]);
                row.choice = trial.choice;
              }
            } else {
              const gate = generator === "gated" ? gateEffect * conflict : 0;
              const mu = 0.2 + gate
                + 0.05 * p1 - 0.05 * p2 + 0.03 * a1 - 0.03 * a2
                + 0.025 * m1 + 0.025 * m2 + 0.02 * chi1 + 0.02 * chi2
                - 0.1 * q1 - 0.1 * q2 + 0.04 * bias;
              const y = mu + partEffects[participant] + itemEffects[item] + 0.22 * normal();
              rt = Math.exp(y);
              const [input1, input2] = inputPair(row);
              row.choice = random() < logistic(5 * (input1 - input2)) ? 1 : 0;
            }
            row.rt = rt;
            row.censored = rt >= design.timeout;
            row.y = Math.log(Math.min(rt, design.timeout));
            if (row.censored) row.choice = null;
            rows.push(row);
          }
        }
      }
    }
  }
  return rows;
}
function splitRows(rows) {
  const train = [];
  const test = [];
  for (const row of rows) {
    if (row.participant % 5 === 0 || row.item % 5 === 0) test.push(row);
    else train.push(row);
  }
  return { train, test };
}
function runOne(design, designIndex, generator, rep, cache) {
  const gateEffect = generator === "gated" ? GATE_EFFECTS[rep % GATE_EFFECTS.length] : 0;
  const lcaIndex = (rep + designIndex * 3) % (THRESHOLDS.length * NOISES.length);
  const trueLca = {
    ...LCA_FIXED,
    threshold: THRESHOLDS[lcaIndex % THRESHOLDS.length],
    noise: NOISES[Math.floor(lcaIndex / THRESHOLDS.length)]
  };
  const rows = generateDataset(design, generator, rep, gateEffect, trueLca);
  const { train, test } = splitRows(rows);
  const full = fitOls(train, true);
  const noGate = fitOls(train, false);
  const choiceFit = fitChoiceLogit(train);
  const lca = fitLca(train, cache);
  const scores = {
    gated: meanHeldoutScore(test, row => predictOls(row, full, true)),
    noGate: meanHeldoutScore(test, row => predictOls(row, noGate, false)),
    lca: meanHeldoutLcaScore(test, cache, lca.threshold, lca.noise)
  };
  const winner = Object.entries(scores).sort((a, b) => b[1] - a[1])[0][0];
  const lcaChoice = row => getLcaPrediction(cache, row, lca.threshold, lca.noise).pChoice1;
  const logisticChoice = row => {
    const [i1, i2] = inputPair(row);
    return logistic(choiceFit.intercept + choiceFit.slope * (i1 - i2));
  };
  return {
    generator, design: design.name, winner, scores,
    gateTruth: gateEffect, gateEstimate: full.beta[1],
    trueLcaThreshold: trueLca.threshold, trueLcaNoise: trueLca.noise,
    lcaThresholdHat: lca.threshold, lcaNoiseHat: lca.noise,
    lcaChoiceBrier: brier(test, lcaChoice),
    logisticChoiceBrier: brier(test, logisticChoice),
    observed: rows.filter(r => !r.missing).length,
    censored: rows.filter(r => !r.missing && r.censored).length
  };
}
function makeDesigns() {
  const designs = [];
  for (const n of [80, 160, 320]) {
    for (const trials of [2, 4, 8]) {
      designs.push({ name: "N" + n + "_T" + trials + "_M05_D6", n, trials, missing: 0.05, timeout: 6 });
    }
  }
  for (const missing of [0, 0.1]) {
    for (const timeout of [4, 6]) {
      if (missing === 0.05 && timeout === 6) continue;
      designs.push({ name: "N160_T4_M" + Math.round(missing * 100) + "_D" + timeout, n: 160, trials: 4, missing, timeout });
    }
  }
  return designs;
}
function summarize(results) {
  const groups = new Map();
  for (const r of results) {
    const key = r.design + "|" + r.generator;
    if (!groups.has(key)) groups.set(key, []);
    groups.get(key).push(r);
  }
  const out = [];
  for (const [key, rows] of groups) {
    const [design, generator] = key.split("|");
    const winners = { gated: 0, noGate: 0, lca: 0 };
    const scores = { gated: [], noGate: [], lca: [] };
    let gateMean = 0, thresholdExact = 0, noiseExact = 0, jointExact = 0;
    let thresholdAbsError = 0, noiseAbsError = 0, lcaBrier = 0, logitBrier = 0, observed = 0, censored = 0;
    for (const r of rows) {
      winners[r.winner]++;
      for (const model of Object.keys(scores)) scores[model].push(r.scores[model]);
      gateMean += r.gateEstimate;
      if (generator === "lca") {
        const thetaExact = r.lcaThresholdHat === r.trueLcaThreshold;
        const noiseIsExact = r.lcaNoiseHat === r.trueLcaNoise;
        thresholdExact += thetaExact ? 1 : 0;
        noiseExact += noiseIsExact ? 1 : 0;
        jointExact += thetaExact && noiseIsExact ? 1 : 0;
        thresholdAbsError += Math.abs(r.lcaThresholdHat - r.trueLcaThreshold);
        noiseAbsError += Math.abs(r.lcaNoiseHat - r.trueLcaNoise);
      }
      lcaBrier += r.lcaChoiceBrier;
      logitBrier += r.logisticChoiceBrier;
      observed += r.observed;
      censored += r.censored;
    }
    const avg = xs => xs.reduce((a, b) => a + b, 0) / xs.length;
    out.push({
      design, generator, replications: rows.length,
      winnerRate: Object.fromEntries(Object.entries(winners).map(([k, v]) => [k, v / rows.length])),
      heldoutLogScore: Object.fromEntries(Object.entries(scores).map(([k, v]) => [k, avg(v)])),
      meanGateEstimate: gateMean / rows.length,
      meanGateTruth: avg(rows.map(r => r.gateTruth)),
      meanGateBias: avg(rows.map(r => r.gateEstimate - r.gateTruth)),
      lcaThresholdExactRate: generator === "lca" ? thresholdExact / rows.length : null,
      lcaNoiseExactRate: generator === "lca" ? noiseExact / rows.length : null,
      lcaJointExactRate: generator === "lca" ? jointExact / rows.length : null,
      lcaThresholdMae: generator === "lca" ? thresholdAbsError / rows.length : null,
      lcaNoiseMae: generator === "lca" ? noiseAbsError / rows.length : null,
      lcaChoiceBrier: lcaBrier / rows.length,
      logisticChoiceBrier: logitBrier / rows.length,
      censorRate: censored / Math.max(1, observed)
    });
  }
  return out;
}
function renderReport(summary, cacheEntries) {
  const lines = [
    "# Предварительный recovery-анализ H2b",
    "",
    "Этот отчёт получен синтетически; он не является эмпирическим подтверждением H2b и не оценивает психологическую валидность модели.",
    "",
    "## Спецификация расчёта",
    "",
    "- Три генератора: gated Gaussian log-RT regression (истинный эффект шлюза варьируется по {0.05, 0.15, 0.30} log-секунды), та же модель с эффектом 0, и двухальтернативная LCA. Индикатор шлюза считается известным без ошибки; это благоприятное упрощение.",
    "- Регрессионные модели используют одинаковые covariates: отдельные p, a, m, χ для двух содержаний, p×a, baseline bias и позицию пробы; абляция удаляет только индикатор шлюза.",
    "- Входы LCA — p×a ∈ {0.20, 0.40, 0.60} плюс отдельно заданный action-bias ∈ {−0.05, 0, 0.05}; начальные состояния аккумуляторов равны нулю.",
    "- LCA: Euler–Maruyama, dt = 0.01 s, rectified activity, фиксированные leak = 0.50, lateral inhibition = 0.25 и nondecision time = 0.20 s; истинные threshold ∈ {0.55, 0.65, 0.75} и noise ∈ {0.25, 0.35, 0.45} варьируются по сетке и оцениваются на той же сетке.",
    "- LCA оценивается конечновыборочным simulation-based histogram likelihood для совместных выбора и log-RT (ширина бина log-RT = 0.10, 4000 симуляций на ячейку); цензурирование входит отдельным событием.",
    "- В каждую синтетическую выборку добавлены случайные intercepts участника и пары содержаний; holdout выделяет участников или пары, не попавшие в обучение. Отсутствие MCAR и правое цензурирование варьируются по планам ниже.",
    "- Выбор модели — по среднему holdout log score log-RT; Brier score выбора — диагностический вторичный показатель.",
    "- Фиксированный seed = " + SEED + "; Monte Carlo-кэш LCA содержит " + cacheEntries + " ячеек.",
    "",
    "## Результаты по планам",
    "",
    "| План | Генератор | Повторения | Выбор gated | Выбор no-gate | Выбор LCA | Средний δ̂ | Средний δ ист. | Смещение δ̂ | Точный threshold | Точный noise | Brier LCA | Brier logit | Цензурировано |",
    "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|"
  ];
  for (const r of summary) {
    lines.push("| " + r.design + " | " + r.generator + " | " + r.replications
      + " | " + (100 * r.winnerRate.gated).toFixed(0) + "%"
      + " | " + (100 * r.winnerRate.noGate).toFixed(0) + "%"
      + " | " + (100 * r.winnerRate.lca).toFixed(0) + "%"
      + " | " + r.meanGateEstimate.toFixed(3)
      + " | " + r.meanGateTruth.toFixed(3)
      + " | " + r.meanGateBias.toFixed(3)
      + " | " + (r.lcaThresholdExactRate === null ? "—" : (100 * r.lcaThresholdExactRate).toFixed(0) + "%")
      + " | " + (r.lcaNoiseExactRate === null ? "—" : (100 * r.lcaNoiseExactRate).toFixed(0) + "%")
      + " | " + r.lcaChoiceBrier.toFixed(3)
      + " | " + r.logisticChoiceBrier.toFixed(3)
      + " | " + (100 * r.censorRate).toFixed(1) + "% |");
  }
  lines.push(
    "",
    "## Сводная матрица ошибок по всем планам",
    "",
    "Доли ниже усреднены по планам с равным весом; это условные частоты выбора кандидата в заданной симуляции, а не оценки его реальной вероятности.",
    "",
    "| Истинный генератор | Выбран gated | Выбран no-gate | Выбрана LCA | Joint exact LCA | MAE threshold | MAE noise |",
    "|---|---:|---:|---:|---:|---:|---:|"
  );
  for (const generator of ["gated", "noGate", "lca"]) {
    const rows = summary.filter(r => r.generator === generator);
    const avg = key => rows.reduce((sum, row) => sum + (row[key] ?? 0), 0) / rows.length;
    const avgWinner = model => rows.reduce((sum, row) => sum + row.winnerRate[model], 0) / rows.length;
    lines.push("| " + generator
      + " | " + (100 * avgWinner("gated")).toFixed(1) + "%"
      + " | " + (100 * avgWinner("noGate")).toFixed(1) + "%"
      + " | " + (100 * avgWinner("lca")).toFixed(1) + "%"
      + " | " + (generator === "lca" ? (100 * avg("lcaJointExactRate")).toFixed(1) + "%" : "—")
      + " | " + (generator === "lca" ? avg("lcaThresholdMae").toFixed(3) : "—")
      + " | " + (generator === "lca" ? avg("lcaNoiseMae").toFixed(3) : "—")
      + " |");
  }
  const noGateSummary = summary.filter(r => r.generator === "noGate");
  const lcaSummary = summary.filter(r => r.generator === "lca");
  const meanNoGateFalseGate = noGateSummary.reduce((sum, row) => sum + row.winnerRate.gated, 0) / noGateSummary.length;
  const meanLcaJointRecovery = lcaSummary.reduce((sum, row) => sum + (row.lcaJointExactRate ?? 0), 0) / lcaSummary.length;
  lines.push(
    "",
    "В этом сценарном наборе полная модель выбирала шлюз примерно в " + (100 * meanNoGateFalseGate).toFixed(1)
      + "% симуляций, сгенерированных моделью без шлюза; совместно threshold и noise LCA точно восстанавливались в "
      + (100 * meanLcaJointRecovery).toFixed(1) + "% LCA-наборов. Это условные результаты текущих генераторов и аппроксимации."
  );
  lines.push(
    "",
    "## Ограничения интерпретации",
    "",
    "1. Генерирующие модели и численные диапазоны заданы авторами симуляции; они не откалиброваны на пилотных данных.",
    "2. Формальный индикатор шлюза назначается без ошибки кодирования, а конфликт и значения p×a рандомизированы ортогонально. Это облегчённый сценарий; реальная классификация содержаний и action-set mappings добавит неопределённость.",
    "3. В LCA не оцениваются leak, inhibition и nondecision time. Таблица показывает только условное восстановление threshold/noise при их фиксации на истинных значениях.",
    "4. Histogram likelihood зависит от ширины бина, псевдосчёта и конечного числа 4000 симуляций в ячейке. Нужны численная проверка чувствительности к этим настройкам и независимая проверка калибровки; результат не равен аналитическому first-passage likelihood.",
    "5. Частота выбора лучшей модели зависит от выбранных параметров, генераторов, holdout и числа репликаций; это не мощность и не прогноз результата человеческого эксперимента.",
    "6. Для решения о подтверждающей роли LCA нужны независимая реализация, проверка численной калибровки и чувствительности к misspecification, а затем пилотные оценки масштаба шума/эффекта.",
    "",
    "## Правило обновления статьи",
    "",
    "До выполнения перечисленных проверок LCA остаётся кандидатом; никакие строки этого отчёта не следует цитировать как эмпирическое свидетельство в пользу психологической гипотезы."
  );
  return lines.join("\n") + "\n";
}
function main() {
  if (process.argv[2] === "--render-only") {
    const resultPath = path.join(__dirname, "h2b-recovery-results.json");
    const previous = JSON.parse(fs.readFileSync(resultPath, "utf8"));
    previous.summary = summarize(previous.raw);
    fs.writeFileSync(resultPath, JSON.stringify(previous, null, 2) + "\n", "utf8");
    fs.writeFileSync(path.join(__dirname, "h2b-recovery-report.md"), renderReport(previous.summary, 243), "utf8");
    console.log("Re-rendered research/h2b-recovery-report.md from saved results.");
    return;
  }
  console.log("Precomputing LCA conditional moments...");
  const cache = buildLcaCache();
  const designs = makeDesigns();
  const results = [];
  const generators = ["gated", "noGate", "lca"];
  for (let designIndex = 0; designIndex < designs.length; designIndex++) {
      const design = designs[designIndex];
    console.log("Design " + design.name);
    for (const generator of generators) {
      for (let rep = 0; rep < REPS; rep++) {
        results.push(runOne(design, designIndex, generator, rep, cache));
      }
    }
  }
  const summary = summarize(results);
  const root = path.resolve(__dirname);
  fs.writeFileSync(path.join(root, "h2b-recovery-results.json"), JSON.stringify({
    seed: SEED, replicationsPerGeneratorDesign: REPS, fixedLca: LCA_FIXED,
    lcaThresholdGrid: THRESHOLDS, lcaNoiseGrid: NOISES, gateEffectGrid: GATE_EFFECTS,
    designs, summary, raw: results
  }, null, 2) + "\n", "utf8");
  fs.writeFileSync(path.join(root, "h2b-recovery-report.md"), renderReport(summary, cache.size), "utf8");
  console.log("Wrote research/h2b-recovery-report.md and research/h2b-recovery-results.json");
}
main();
