// Exploratory H2b parameter/model recovery; dependency-free Node.js.
// Run: node research/h2b-recovery.js [replications]
const fs = require("node:fs");
const path = require("node:path");

const REPS = Math.max(2, Number(process.argv[2] || 30));
const SEED = 20261202;
const ITEMS = 20;
const Q_LEVELS = [0.2, 0.4, 0.6];
const LCA_Q_GRID = [0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7];
const BIAS_LEVELS = [-0.05, 0, 0.05];
const LCA_BIAS_GRID = [-0.1, -0.05, 0, 0.05, 0.1];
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
function clamp(x, low, high) {
  return Math.max(low, Math.min(high, x));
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
function inputPair(row, latent = false) {
  const q1 = latent ? row.q1True : row.q1;
  const q2 = latent ? row.q2True : row.q2;
  const bias = latent ? row.biasTrue : row.bias;
  return [q1 + bias / 2, q2 - bias / 2];
}
function simulateLca(row, params, deadlineForSimulation = MAX_SIM_TIME, latent = false) {
  const [i1, i2] = inputPair(row, latent);
  let x1 = params.start || 0;
  let x2 = params.start || 0;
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
  return Math.max(0, Math.min(LCA_Q_GRID.length - 1, Math.round((q - 0.1) / 0.1)));
}
function biasIndex(b) {
  return Math.max(0, Math.min(LCA_BIAS_GRID.length - 1, Math.round((b + 0.1) / 0.05)));
}
function cacheKey(row, theta, noise) {
  return [qIndex(row.q1), qIndex(row.q2), biasIndex(row.bias), theta, noise].join("|");
}
function rtBinIndex(y) {
  return Math.max(0, Math.min(RT_BINS - 1, Math.floor((y - RT_LOG_MIN) / RT_LOG_BIN_WIDTH)));
}
function buildLcaCache() {
  const cache = new Map();
  for (const q1 of LCA_Q_GRID) {
    for (const q2 of LCA_Q_GRID) {
      for (const bias of LCA_BIAS_GRID) {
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
        else score += Math.log(prediction.rtProb[rtBinIndex(row.y)]);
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
  const itemPairs = design.itemPairs || ITEMS;
  const measurementSd = design.measurementSd || 0;
  const gateError = design.gateError || 0;
  const partEffects = Array.from({ length: design.n }, () => normal() * 0.12);
  const itemEffects = Array.from({ length: itemPairs }, () => normal() * 0.08);
  const rows = [];
  for (let participant = 0; participant < design.n; participant++) {
    const biasTrue = BIAS_LEVELS[participant % BIAS_LEVELS.length];
    for (let i = 0; i < Q_LEVELS.length; i++) {
      for (let j = 0; j < Q_LEVELS.length; j++) {
        for (let conflictTrue = 0; conflictTrue <= 1; conflictTrue++) {
          for (let r = 0; r < design.trials; r++) {
            const item = Math.floor(random() * itemPairs);
            const q1True = Q_LEVELS[i];
            const q2True = Q_LEVELS[j];
            const p1True = 0.65 + 0.30 * random();
            const p2True = 0.65 + 0.30 * random();
            const a1True = q1True / p1True;
            const a2True = q2True / p2True;
            const m1True = 0.1 + 0.8 * random();
            const m2True = 0.1 + 0.8 * random();
            const chi1True = 0.45 + 0.5 * random();
            const chi2True = 0.45 + 0.5 * random();
            const p1 = clamp(p1True + measurementSd * normal(), 0.4, 0.99);
            const p2 = clamp(p2True + measurementSd * normal(), 0.4, 0.99);
            const a1 = clamp(a1True + measurementSd * normal(), 0.01, 1);
            const a2 = clamp(a2True + measurementSd * normal(), 0.01, 1);
            const m1 = clamp(m1True + measurementSd * normal(), 0.01, 0.99);
            const m2 = clamp(m2True + measurementSd * normal(), 0.01, 0.99);
            const chi1 = clamp(chi1True + measurementSd * normal(), 0.01, 0.99);
            const chi2 = clamp(chi2True + measurementSd * normal(), 0.01, 0.99);
            const q1 = clamp(p1 * a1, 0.1, 0.7);
            const q2 = clamp(p2 * a2, 0.1, 0.7);
            const bias = clamp(biasTrue + measurementSd * normal(), -0.1, 0.1);
            const conflict = random() < gateError ? 1 - conflictTrue : conflictTrue;
            const trialPosition = random() - 0.5;
            const row = {
              participant, item, conflict, conflictTrue, q1, q2, q1True, q2True,
              p1, p2, p1True, p2True, a1, a2, a1True, a2True,
              m1, m2, m1True, m2True, chi1, chi2, chi1True, chi2True,
              bias, biasTrue, trialPosition, deadline: design.timeout,
              splitFold: random() < 0.2,
              missing: random() < design.missing, censored: false, choice: null
            };
            let rt;
            if (generator === "lca") {
              const trial = simulateLca(row, trueLca, MAX_SIM_TIME, true);
              if (trial.censoredAtMax) {
                rt = design.timeout;
                row.choice = null;
              } else {
                rt = Math.max(0.05, trial.rt + (design.ndtSd || 0) * normal())
                  * Math.exp(partEffects[participant] + itemEffects[item]);
                row.choice = trial.choice;
              }
            } else {
              const gate = generator === "gated" ? gateEffect * conflictTrue : 0;
              const mu = 0.2 + gate
                + 0.05 * p1True - 0.05 * p2True + 0.03 * a1True - 0.03 * a2True
                + 0.025 * m1True + 0.025 * m2True + 0.02 * chi1True + 0.02 * chi2True
                - 0.1 * q1True - 0.1 * q2True + 0.04 * biasTrue;
              const y = mu + partEffects[participant] + itemEffects[item] + 0.22 * normal();
              rt = Math.exp(y);
              const [input1, input2] = inputPair(row, true);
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
function splitRows(rows, splitMode = "union") {
  const train = [];
  const test = [];
  for (const row of rows) {
    const holdoutParticipant = row.participant % 5 === 0;
    const holdoutItem = row.item % 5 === 0;
    const heldOut = splitMode === "participant" ? holdoutParticipant
      : splitMode === "item" ? holdoutItem
      : splitMode === "intersection" ? holdoutParticipant && holdoutItem
      : splitMode === "trial" ? row.splitFold
      : holdoutParticipant || holdoutItem;
    if (heldOut) test.push(row);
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
    noise: NOISES[Math.floor(lcaIndex / THRESHOLDS.length)],
    leak: design.leak ?? LCA_FIXED.leak,
    inhibition: design.inhibition ?? LCA_FIXED.inhibition,
    start: design.start ?? 0,
    nondecision: design.nondecision ?? LCA_FIXED.nondecision
  };
  const rows = generateDataset(design, generator, rep, gateEffect, trueLca);
  const { train, test } = splitRows(rows, design.split);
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
    trueLcaLeak: trueLca.leak, trueLcaInhibition: trueLca.inhibition,
    trueLcaStart: trueLca.start, trueLcaNondecision: trueLca.nondecision,
    gateError: design.gateError || 0, measurementSd: design.measurementSd || 0,
    split: design.split || "union", itemPairs: design.itemPairs || ITEMS,
    lcaThresholdHat: lca.threshold, lcaNoiseHat: lca.noise,
    lcaChoiceBrier: brier(test, lcaChoice),
    logisticChoiceBrier: brier(test, logisticChoice),
    observed: rows.filter(r => !r.missing).length,
    censored: rows.filter(r => !r.missing && r.censored).length
  };
}
function makeDesigns() {
  const base = { n: 160, trials: 4, missing: 0.05, timeout: 6, itemPairs: 20, gateError: 0, measurementSd: 0, split: "union" };
  const designs = [{ ...base, name: "baseline" }];
  for (const gateError of [0.1, 0.2]) {
    designs.push({ ...base, gateError, name: "gateError_" + Math.round(gateError * 100) });
  }
  for (const measurementSd of [0.05, 0.1]) {
    designs.push({ ...base, measurementSd, name: "measurementSD_" + Math.round(measurementSd * 100) });
  }
  for (const [gateError, measurementSd] of [[0.1, 0.05], [0.2, 0.1]]) {
    designs.push({
      ...base, gateError, measurementSd,
      name: "gateError_" + Math.round(gateError * 100) + "_measurementSD_" + Math.round(measurementSd * 100)
    });
  }
  for (const leak of [0.35, 0.65]) designs.push({ ...base, leak, name: "LCA_leak_" + leak });
  for (const inhibition of [0.1, 0.4]) designs.push({ ...base, inhibition, name: "LCA_inhibition_" + inhibition });
  designs.push({ ...base, start: 0.1, name: "LCA_start_0.1" });
  for (const nondecision of [0.1, 0.3]) designs.push({ ...base, nondecision, name: "LCA_nondecision_" + nondecision });
  designs.push({ ...base, ndtSd: 0.15, name: "LCA_nondecisionSD_0.15" });
  for (const split of ["participant", "item", "intersection", "trial"]) {
    designs.push({ ...base, split, name: "split_" + split });
  }
  for (const itemPairs of [10, 40]) designs.push({ ...base, itemPairs, name: "itemPairs_" + itemPairs });
  designs.push({ ...base, n: 80, trials: 2, name: "small_N80_T2" });
  designs.push({ ...base, n: 320, trials: 8, name: "large_N320_T8" });
  designs.push({ ...base, missing: 0.1, timeout: 4, name: "missing10_timeout4" });
  designs.push({ ...base, missing: 0, timeout: 6, name: "missing0_timeout6" });
  return designs;
}
function wilsonInterval(successes, n) {
  if (n <= 0) return [0, 1];
  const z = 1.96;
  const p = successes / n;
  const denom = 1 + z * z / n;
  const center = (p + z * z / (2 * n)) / denom;
  const half = z * Math.sqrt((p * (1 - p) + z * z / (4 * n)) / n) / denom;
  return [Math.max(0, center - half), Math.min(1, center + half)];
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
      winnerCI: Object.fromEntries(Object.entries(winners).map(([k, v]) => [k, wilsonInterval(v, rows.length)])),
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
function marginalRtHistogram(samples, binWidth) {
  const binCount = Math.ceil((Math.log(MAX_SIM_TIME) - RT_LOG_MIN) / binWidth) + 1;
  const counts = Array(binCount + 1).fill(HISTOGRAM_ALPHA);
  for (const sample of samples) {
    if (sample.censoredAtMax) counts[binCount]++;
    else {
      const bin = Math.max(0, Math.min(binCount - 1, Math.floor((Math.log(sample.rt) - RT_LOG_MIN) / binWidth)));
      counts[bin]++;
    }
  }
  const total = counts.reduce((sum, count) => sum + count, 0);
  return counts.map(count => count / total);
}
function simulateLikelihoodSensitivity() {
  const referenceN = 20000;
  const fake = { q1: 0.4, q2: 0.4, bias: 0 };
  const params = { ...LCA_FIXED, threshold: 0.65, noise: 0.35 };
  const samples = [];
  for (let i = 0; i < referenceN; i++) samples.push(simulateLca(fake, params));
  const results = [];
  for (const mc of [500, 1000, 4000]) {
    for (const binWidth of [0.05, 0.1, 0.2]) {
      const estimate = marginalRtHistogram(samples.slice(0, mc), binWidth);
      const reference = marginalRtHistogram(samples, binWidth);
      const tv = 0.5 * estimate.reduce((sum, p, i) => sum + Math.abs(p - reference[i]), 0);
      results.push({ mc, binWidth, tvDistance: tv, referencePaths: referenceN });
    }
  }
  return results;
}
function percent(value) {
  return (100 * value).toFixed(1) + "%";
}
function rateWithCI(rate, ci) {
  return percent(rate) + " [" + percent(ci[0]) + "–" + percent(ci[1]) + "]";
}
function renderReport(summary, designs, cacheEntries, likelihoodSensitivity, replications) {
  const designByName = new Map(designs.map(design => [design.name, design]));
  const lines = [
    "# H2b: стресс-тест различимости моделей",
    "",
    "Все результаты синтетические. Они проверяют вычислительную идентифицируемость при заданных генераторах, но не подтверждают психологическую гипотезу.",
    "",
    "## План и вариации",
    "",
    "- " + designs.length + " сценариев; " + replications + " повторов на сценарий и генератор; всего " + (designs.length * replications * 3) + " наборов данных.",
    "- Сценарии включают ошибку кодирования шлюза 0–20%, шум измерений p/a/m/χ и уклона выбора SD 0–0.10, их совместные уровни, 10/20/40 пар содержаний, N = 80/160/320, 2/4/8 повторов на ячейку, 0/5/10% MCAR, дедлайны 4/6 s и пять схем holdout.",
    "- Для LCA генераторы варьируют threshold/noise по сетке, а также leak, lateral inhibition, начальную активность, среднее nondecision time и его trial-level SD. Fitting-кандидат по-прежнему оценивает только threshold/noise при фиксированных остальных параметрах, чтобы проверить misspecification.",
    "- Для регрессий генератор использует латентные значения; модели получают зашумлённые p, a, m, χ, bias, произведение p×a и возможный ошибочный gate label. LCA lookup округляет наблюдаемое p×a к сетке 0.10–0.70 с шагом 0.10, bias — к сетке −0.10…0.10 с шагом 0.05.",
    "- Сравниваются gated-регрессия, вложенная no-gate абляция с теми же остальными covariates и двухальтернативная LCA. LCA оценивается по marginal log-RT, как и регрессии; holdout log-RT — единственный первичный критерий выбора модели. Вероятности выбора оцениваются отдельно как вторичная проверка (Brier score). 95% интервалы долей выбора — Wilson intervals.",
    "- Сетка LCA fitting: " + cacheEntries + " input/parameter cells, " + MC_PER_CELL + " симуляций на ячейку, histogram width " + RT_LOG_BIN_WIDTH + "; seed " + SEED + ".",
    "",
    "## Матрица ошибок по сценариям",
    "",
    "| Сценарий | Генератор | N | Пар | Повторы/ячейку | Err gate | SD измерения | Holdout | Выбран gated | Выбран no-gate | Выбрана LCA | RT log score G/N/L | δ смещение | Joint LCA exact | Brier LCA/logit | Censor |",
    "|---|---|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|"
  ];
  for (const r of summary) {
    const d = designByName.get(r.design);
    lines.push("| " + r.design + " | " + r.generator + " | " + d.n + " | " + d.itemPairs + " | " + d.trials
      + " | " + percent(d.gateError || 0) + " | " + (d.measurementSd || 0).toFixed(2) + " | " + (d.split || "union")
      + " | " + rateWithCI(r.winnerRate.gated, r.winnerCI.gated)
      + " | " + rateWithCI(r.winnerRate.noGate, r.winnerCI.noGate)
      + " | " + rateWithCI(r.winnerRate.lca, r.winnerCI.lca)
      + " | " + r.heldoutLogScore.gated.toFixed(3) + "/" + r.heldoutLogScore.noGate.toFixed(3) + "/" + r.heldoutLogScore.lca.toFixed(3)
      + " | " + r.meanGateBias.toFixed(3)
      + " | " + (r.lcaJointExactRate === null ? "—" : percent(r.lcaJointExactRate))
      + " | " + r.lcaChoiceBrier.toFixed(3) + "/" + r.logisticChoiceBrier.toFixed(3)
      + " | " + percent(r.censorRate) + " |");
  }
  lines.push(
    "",
    "## Pooled confusion matrix",
    "",
    "Доли объединяют сценарии с равным числом повторов; Wilson intervals здесь описывают только повторную случайность при выбранном наборе сценариев, а не неопределённость переноса на реальные данные.",
    "",
    "| Истинный генератор | gated | no-gate | LCA |",
    "|---|---:|---:|---:|"
  );
  for (const generator of ["gated", "noGate", "lca"]) {
    const rows = summary.filter(row => row.generator === generator);
    const total = rows.reduce((sum, row) => sum + row.replications, 0);
    const pooled = model => rows.reduce((sum, row) => sum + row.winnerRate[model] * row.replications, 0);
    lines.push("| " + generator + " | "
      + rateWithCI(pooled("gated") / total, wilsonInterval(pooled("gated"), total)) + " | "
      + rateWithCI(pooled("noGate") / total, wilsonInterval(pooled("noGate"), total)) + " | "
      + rateWithCI(pooled("lca") / total, wilsonInterval(pooled("lca"), total)) + " |");
  }
  lines.push(
    "",
    "## Восстановление параметров LCA",
    "",
    "Показано точное восстановление grid-значений порога и шума, их средняя абсолютная ошибка, а также доля наборов, где оба параметра восстановлены точно. Leak, inhibition, starting state и nondecision time фиксированы в fitted-модели на базовых значениях; их изменения в генераторе поэтому диагностируют смещение/конфундацию порога и шума, а не полное восстановление этих nuisance-параметров.",
    "",
    "| Сценарий LCA-генератора | Порог: exact / MAE | Шум: exact / MAE | Оба exact |",
    "|---|---:|---:|---:|"
  );
  for (const r of summary.filter(row => row.generator === "lca")) {
    lines.push("| " + r.design + " | " + percent(r.lcaThresholdExactRate) + " / " + r.lcaThresholdMae.toFixed(3)
      + " | " + percent(r.lcaNoiseExactRate) + " / " + r.lcaNoiseMae.toFixed(3)
      + " | " + percent(r.lcaJointExactRate) + " |");
  }
  lines.push(
    "",
    "## Ошибка histogram likelihood",
    "",
    "Для одной репрезентативной ячейки (p×a = 0.40 против 0.40, нулевой bias, базовые LCA-параметры) сравнивается marginal histogram log-RT подвыборок с reference на 20,000 симуляций, включая отдельную категорию отсутствия ответа. Это диагностирует Monte Carlo error для первичного latency likelihood.",
    "",
    "| Monte Carlo N | Ширина log-RT бина | TV distance к reference |",
    "|---:|---:|---:|"
  );
  for (const row of likelihoodSensitivity) {
    lines.push("| " + row.mc + " | " + row.binWidth.toFixed(2) + " | " + row.tvDistance.toFixed(4) + " |");
  }
  lines.push(
    "",
    "## Ограничения",
    "",
    "1. Гиперпараметры и диапазоны заданы для sensitivity-анализа и не откалиброваны на пилотных человеческих данных.",
    "2. Гейт остаётся бинарной симулированной меткой; ошибки кодирования моделируются случайной инверсией, а не реальным процессом слепого кодирования логики и action sets.",
    "3. Ошибка p×a аппроксимируется округлением к дискретной сетке LCA. Это диагностический proxy измерительного канала, а не полноценная latent-variable модель.",
    "4. LCA fitting фиксирует leak, inhibition, starting state и nondecision time. В сценариях, где они изменены в генераторе, показатели показывают чувствительность порога/шума к misspecification; они не подтверждают идентифицируемость или восстановление nuisance-параметров.",
    "5. Разные holdout схемы дают разные целевые обобщения; проценты между схемами не являются прямой оценкой одного универсального риска.",
    "6. Histogram likelihood конечна по Monte Carlo и бинам. Нужна проверка на пилотных данных и расширенная совместная parameter-recovery модель с nuisance-параметрами, прежде чем делать подтверждающий выбор.",
    "",
    "## Вывод для проекта",
    "",
    "Этот стресс-тест показывает, что gated/no-gate сравнение остаётся недостаточно различимым, а LCA чувствительна к фиксированным nuisance-параметрам. Текущая H2b-спецификация не готова к подтверждающему выбору модели. Даже благоприятный результат останется вычислительной проверкой, а не эмпирическим подтверждением модели убеждений."
  );
  return lines.join("\n") + "\n";
}
function main() {
  const resultPath = path.join(__dirname, "h2b-robustness-results.json");
  const reportPath = path.join(__dirname, "h2b-robustness-report.md");
  if (process.argv[2] === "--render-only") {
    const previous = JSON.parse(fs.readFileSync(resultPath, "utf8"));
    previous.summary = summarize(previous.raw);
    fs.writeFileSync(resultPath, JSON.stringify(previous, null, 2) + "\n", "utf8");
    fs.writeFileSync(reportPath, renderReport(previous.summary, previous.designs, previous.cacheEntries, previous.likelihoodSensitivity, previous.replicationsPerGeneratorDesign), "utf8");
    console.log("Re-rendered the H2b robustness report from saved results.");
    return;
  }
  console.log("Estimating histogram-likelihood Monte Carlo/bin sensitivity...");
  const likelihoodSensitivity = simulateLikelihoodSensitivity();
  console.log("Building LCA input/parameter prediction cache...");
  const cache = buildLcaCache();
  const designs = makeDesigns();
  const results = [];
  const generators = ["gated", "noGate", "lca"];
  for (let designIndex = 0; designIndex < designs.length; designIndex++) {
    const design = designs[designIndex];
    console.log("Scenario " + design.name);
    for (const generator of generators) {
      for (let rep = 0; rep < REPS; rep++) {
        results.push(runOne(design, designIndex, generator, rep, cache));
      }
    }
  }
  const summary = summarize(results);
  const payload = {
    seed: SEED, replicationsPerGeneratorDesign: REPS, cacheEntries: cache.size,
    fixedLca: LCA_FIXED, lcaThresholdGrid: THRESHOLDS, lcaNoiseGrid: NOISES,
    gateEffectGrid: GATE_EFFECTS, designs, likelihoodSensitivity, summary, raw: results
  };
  fs.writeFileSync(resultPath, JSON.stringify(payload, null, 2) + "\n", "utf8");
  fs.writeFileSync(reportPath, renderReport(summary, designs, cache.size, likelihoodSensitivity, REPS), "utf8");
  console.log("Wrote research/h2b-robustness-report.md and research/h2b-robustness-results.json");
}
main();
