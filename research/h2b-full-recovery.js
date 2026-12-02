// Full H2b model recovery with nuisance-aware LCA and calibrated measurement correction.
// Run: node research/h2b-full-recovery.js [replications]. Optional environment variable HBS_MC_PER_CELL controls lookup precision (default 400).
const fs = require("node:fs");
const path = require("node:path");

const REPS = Math.max(2, Number(process.argv[2] || 30));
const SEED = 20261204;
const DATA_SEED = SEED + 1;
const LOOKUP_SEED = SEED + 2;
const SENSITIVITY_SEED = SEED + 3;
const OUTPUT_SUFFIX = String(process.env.HBS_OUTPUT_SUFFIX || "").replace(/[^a-zA-Z0-9-]/g, "");
const ITEMS = 20;
const Q_LEVELS = [0.2, 0.4, 0.6];
const LCA_Q_GRID = [0.2, 0.3, 0.4, 0.5, 0.6];
const BIAS_LEVELS = [-0.05, 0, 0.05];
const LCA_BIAS_GRID = [-0.05, 0, 0.05];
const THRESHOLDS = [0.55, 0.65, 0.75];
const NOISES = [0.25, 0.35, 0.45];
const LEAKS = [0.35, 0.5, 0.65];
const INHIBITIONS = [0.1, 0.25, 0.4];
const STARTS = [0, 0.1];
const NONDECISIONS = [0.1, 0.2, 0.3];
const GATE_EFFECTS = [0.05, 0.15, 0.30];
const LCA_BASE = { leak: 0.5, inhibition: 0.25, start: 0, nondecision: 0.2 };
const DT = 0.01;
const MAX_SIM_TIME = 8;
const FIT_DEADLINE = 6;
const MC_PER_CELL = Math.max(100, Number(process.env.HBS_MC_PER_CELL || 400));
const RANDOM_EFFECT_SD = Math.hypot(0.12, 0.08);
const RT_LOG_MIN = Math.log(0.2);
const RT_LOG_BIN_WIDTH = 0.1;
const RT_BINS = Math.ceil((Math.log(FIT_DEADLINE) - RT_LOG_MIN) / RT_LOG_BIN_WIDTH) + 1;
const HISTOGRAM_ALPHA = 0.5;
const LCA_PARAMETER_NAMES = ["threshold", "noise", "leak", "inhibition", "start", "nondecision"];

function makeLcaGrid() {
  const grid = [];
  for (const threshold of THRESHOLDS) for (const noise of NOISES)
    for (const leak of LEAKS) for (const inhibition of INHIBITIONS)
      for (const start of STARTS) for (const nondecision of NONDECISIONS)
        grid.push({ threshold, noise, leak, inhibition, start, nondecision });
  return grid;
}
const LCA_PARAMETER_GRID = makeLcaGrid();

function mulberry32(seed) {
  return function () {
    let t = (seed += 0x6d2b79f5);
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}
const random = mulberry32(DATA_SEED);
const sensitivityRandom = mulberry32(SENSITIVITY_SEED);
function normalGenerator(rng) {
  let spare = null;
  return function normal() {
    if (spare !== null) {
      const value = spare;
      spare = null;
      return value;
    }
    let u = 0;
    while (u === 0) u = rng();
    const v = rng();
    const radius = Math.sqrt(-2 * Math.log(u));
    const angle = 2 * Math.PI * v;
    spare = radius * Math.sin(angle);
    return radius * Math.cos(angle);
  };
}
const normal = normalGenerator(random);
const sensitivityNormal = normalGenerator(sensitivityRandom);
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
function normalDensity(x, mean, sd) {
  const z = (x - mean) / sd;
  return Math.exp(-0.5 * z * z) / (sd * Math.sqrt(2 * Math.PI));
}
function clippedNormalLikelihood(observed, mean, sd, observedLow, observedHigh) {
  if (observed <= observedLow) return Math.max(1e-12, normalCdf((observedLow - mean) / sd));
  if (observed >= observedHigh) return Math.max(1e-12, 1 - normalCdf((observedHigh - mean) / sd));
  return Math.max(1e-12, normalDensity(observed, mean, sd));
}
function posteriorUniformMean(observed, sd, priorLow, priorHigh, observedLow = 0.01, observedHigh = 0.99, steps = 100) {
  if (sd <= 1e-12) return clamp(observed, priorLow, priorHigh);
  let weighted = 0, weightSum = 0;
  for (let i = 0; i <= steps; i++) {
    const value = priorLow + (priorHigh - priorLow) * i / steps;
    const weight = clippedNormalLikelihood(observed, value, sd, observedLow, observedHigh);
    weighted += value * weight;
    weightSum += weight;
  }
  return weightSum > 0 ? weighted / weightSum : clamp(observed, priorLow, priorHigh);
}
function posteriorBiasMean(observed, sd) {
  if (sd <= 1e-12) return BIAS_LEVELS.reduce((a, b) => Math.abs(b - observed) < Math.abs(a - observed) ? b : a);
  let weighted = 0, weightSum = 0;
  for (const value of BIAS_LEVELS) {
    const weight = clippedNormalLikelihood(observed, value, sd, -0.1, 0.1);
    weighted += value * weight;
    weightSum += weight;
  }
  return weighted / weightSum;
}
function posteriorBeliefInputs(pObserved, aObserved, sd) {
  if (sd <= 1e-12) return { p: pObserved, a: aObserved, q: clamp(pObserved * aObserved, 0.1, 0.7) };
  let weightSum = 0, pSum = 0, aSum = 0, qSum = 0;
  const pSteps = 40;
  for (const q of Q_LEVELS) for (let j = 0; j <= pSteps; j++) {
    const p = 0.65 + 0.30 * j / pSteps;
    const a = q / p;
    const weight = clippedNormalLikelihood(pObserved, p, sd, 0.4, 0.99)
      * clippedNormalLikelihood(aObserved, a, sd, 0.01, 1);
    weightSum += weight;
    pSum += p * weight;
    aSum += a * weight;
    qSum += q * weight;
  }
  if (weightSum <= 1e-20) return { p: pObserved, a: aObserved, q: clamp(pObserved * aObserved, 0.1, 0.7) };
  return { p: pSum / weightSum, a: aSum / weightSum, q: qSum / weightSum };
}
function addMeasurementPosterior(row, measurementSd, gateError) {
  const first = posteriorBeliefInputs(row.p1, row.a1, measurementSd);
  const second = posteriorBeliefInputs(row.p2, row.a2, measurementSd);
  row.p1Fit = first.p; row.a1Fit = first.a; row.q1Fit = first.q;
  row.p2Fit = second.p; row.a2Fit = second.a; row.q2Fit = second.q;
  row.m1Fit = posteriorUniformMean(row.m1, measurementSd, 0.1, 0.9);
  row.m2Fit = posteriorUniformMean(row.m2, measurementSd, 0.1, 0.9);
  row.chi1Fit = posteriorUniformMean(row.chi1, measurementSd, 0.45, 0.95);
  row.chi2Fit = posteriorUniformMean(row.chi2, measurementSd, 0.45, 0.95);
  row.biasFit = posteriorBiasMean(row.bias, measurementSd);
  row.conflictFit = gateError + (1 - 2 * gateError) * row.conflict;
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
  if (includeGate) xs.push(row.conflictFit ?? row.conflict);
  xs.push(
    row.p1Fit ?? row.p1, row.p2Fit ?? row.p2,
    row.a1Fit ?? row.a1, row.a2Fit ?? row.a2,
    row.m1Fit ?? row.m1, row.m2Fit ?? row.m2,
    row.chi1Fit ?? row.chi1, row.chi2Fit ?? row.chi2,
    row.q1Fit ?? row.q1, row.q2Fit ?? row.q2,
    row.biasFit ?? row.bias, row.trialPosition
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
  const q1 = latent ? row.q1True : (row.q1Fit ?? row.q1);
  const q2 = latent ? row.q2True : (row.q2Fit ?? row.q2);
  const bias = latent ? row.biasTrue : (row.biasFit ?? row.bias);
  return [q1 + bias / 2, q2 - bias / 2];
}
function simulateLca(row, params, deadlineForSimulation = MAX_SIM_TIME, latent = false, rng = random, drawNormal = normal) {
  const [i1, i2] = inputPair(row, latent);
  let x1 = params.start || 0;
  let x2 = params.start || 0;
  const sqrtDt = Math.sqrt(DT);
  const maxSteps = Math.floor(deadlineForSimulation / DT);
  for (let step = 1; step <= maxSteps; step++) {
    const old1 = x1;
    const old2 = x2;
    x1 = Math.max(0, old1 + DT * (i1 - params.leak * old1 - params.inhibition * old2) + params.noise * sqrtDt * drawNormal());
    x2 = Math.max(0, old2 + DT * (i2 - params.leak * old2 - params.inhibition * old1) + params.noise * sqrtDt * drawNormal());
    if (x1 >= params.threshold || x2 >= params.threshold) {
      const choice = x1 === x2 ? (rng() < 0.5 ? 1 : 0) : (x1 > x2 ? 1 : 0);
      return { rt: params.nondecision + step * DT, choice, censoredAtMax: false };
    }
  }
  return { rt: deadlineForSimulation, choice: null, censoredAtMax: true };
}
function qIndex(q) {
  let best = 0;
  for (let i = 1; i < LCA_Q_GRID.length; i++) if (Math.abs(LCA_Q_GRID[i] - q) < Math.abs(LCA_Q_GRID[best] - q)) best = i;
  return best;
}
function biasIndex(b) {
  let best = 0;
  for (let i = 1; i < LCA_BIAS_GRID.length; i++) if (Math.abs(LCA_BIAS_GRID[i] - b) < Math.abs(LCA_BIAS_GRID[best] - b)) best = i;
  return best;
}
function rtNormalizer(prediction, deadline) {
  const maxBin = rtBinIndex(Math.log(deadline));
  let total = 0;
  for (let bin = 0; bin <= maxBin; bin++) total += prediction.rtProb[bin];
  return Math.max(1e-12, total);
}
function jointNormalizer(prediction, deadline) {
  const maxBin = rtBinIndex(Math.log(deadline));
  let total = 0;
  for (let bin = 0; bin <= maxBin; bin++) {
    total += prediction.jointProb[0][bin] + prediction.jointProb[1][bin];
  }
  return Math.max(1e-12, total);
}
function paramsKey(params) { return LCA_PARAMETER_NAMES.map(name => params[name]).join("|"); }
function cacheKey(row, params) {
  return [qIndex(row.q1Fit ?? row.q1), qIndex(row.q2Fit ?? row.q2),
    biasIndex(row.biasFit ?? row.bias), paramsKey(params)].join("|");
}
function rtBinIndex(y) {
  return Math.max(0, Math.min(RT_BINS - 1, Math.floor((y - RT_LOG_MIN) / RT_LOG_BIN_WIDTH)));
}
function buildLcaCache() {
  const cache = new Map();
  const total = LCA_Q_GRID.length * LCA_Q_GRID.length * LCA_BIAS_GRID.length * LCA_PARAMETER_GRID.length;
  let done = 0;
  for (const q1 of LCA_Q_GRID) {
    for (const q2 of LCA_Q_GRID) {
      for (const bias of LCA_BIAS_GRID) {
        const fake = { q1, q2, bias };
        for (const params of LCA_PARAMETER_GRID) {
          // A stable cell-specific stream makes every smaller-MC run a prefix
          // of the corresponding larger-MC cell, independent of other cells.
          const cellSeed = (LOOKUP_SEED + done) >>> 0;
          const lookupRandom = mulberry32(cellSeed);
          const lookupNormal = normalGenerator(lookupRandom);
          const counts = [Array(RT_BINS).fill(0), Array(RT_BINS).fill(0)];
          let wins = 0, responded = 0, noResponse = 0, censoredAt4 = 0, censoredAt6 = 0;
          for (let j = 0; j < MC_PER_CELL; j++) {
            const trial = simulateLca(fake, params, MAX_SIM_TIME, false, lookupRandom, lookupNormal);
            const rt = trial.censoredAtMax ? MAX_SIM_TIME : trial.rt * Math.exp(RANDOM_EFFECT_SD * lookupNormal());
            if (trial.censoredAtMax) noResponse++;
            if (trial.censoredAtMax || rt >= 4) censoredAt4++;
            if (trial.censoredAtMax || rt >= FIT_DEADLINE) {
              censoredAt6++;
              continue;
            }
            counts[trial.choice][rtBinIndex(Math.log(rt))]++;
            responded++;
            wins += trial.choice;
          }
          const jointDenominator = responded + HISTOGRAM_ALPHA * (2 * RT_BINS);
          const rtDenominator = responded + HISTOGRAM_ALPHA * RT_BINS;
          const jointProb = [[], []], rtProb = [];
          for (let bin = 0; bin < RT_BINS; bin++) {
            const count0 = counts[0][bin], count1 = counts[1][bin];
            jointProb[0][bin] = (count0 + HISTOGRAM_ALPHA) / jointDenominator;
            jointProb[1][bin] = (count1 + HISTOGRAM_ALPHA) / jointDenominator;
            rtProb[bin] = (count0 + count1 + HISTOGRAM_ALPHA) / rtDenominator;
          }
          cache.set(cacheKey(fake, params), {
            jointProb, rtProb,
            pChoice1: (wins + HISTOGRAM_ALPHA) / Math.max(1, responded + 2 * HISTOGRAM_ALPHA),
            pCensoredAt4: (censoredAt4 + HISTOGRAM_ALPHA) / (MC_PER_CELL + 2 * HISTOGRAM_ALPHA),
            pCensoredAt6: (censoredAt6 + HISTOGRAM_ALPHA) / (MC_PER_CELL + 2 * HISTOGRAM_ALPHA),
            maxCensorRate: noResponse / MC_PER_CELL
          });
          done++;
          if (done % 10000 === 0) console.log("Prediction cells " + done + "/" + total);
        }
      }
    }
  }
  return cache;
}
function getLcaPrediction(cache, row, params) {
  return cache.get(cacheKey(row, params));
}
function fitLca(rows, cache) {
  const cells = new Map();
  for (const row of rows) {
    if (row.missing) continue;
    const key = cacheKey(row, { threshold: 0.55, noise: 0.25, leak: 0.35, inhibition: 0.1, start: 0, nondecision: 0.1 }).split("|").slice(0, 3).join("|");
    if (!cells.has(key)) cells.set(key, { q1: row.q1Fit ?? row.q1, q2: row.q2Fit ?? row.q2,
      bias: row.biasFit ?? row.bias, deadline: row.deadline, bins: Array(RT_BINS).fill(0), censored4: 0, censored6: 0 });
    const cell = cells.get(key);
    if (row.censored) {
      if (row.deadline <= 4) cell.censored4++;
      else cell.censored6++;
    } else cell.bins[rtBinIndex(row.y)]++;
  }
  let best = null;
  for (const params of LCA_PARAMETER_GRID) {
    let score = 0, count = 0;
    for (const [key, cell] of cells) {
      const prediction = cache.get(key + "|" + paramsKey(params));
      const censoredProbability = cell.deadline <= 4 ? prediction.pCensoredAt4 : prediction.pCensoredAt6;
      const responseProbability = Math.max(1e-12, 1 - censoredProbability);
      const normalizer = rtNormalizer(prediction, cell.deadline);
      for (let bin = 0; bin < RT_BINS; bin++) if (cell.bins[bin]) {
        score += cell.bins[bin] * (Math.log(responseProbability) + Math.log(prediction.rtProb[bin] / normalizer));
        count += cell.bins[bin];
      }
      if (cell.censored4) { score += cell.censored4 * Math.log(prediction.pCensoredAt4); count += cell.censored4; }
      if (cell.censored6) { score += cell.censored6 * Math.log(prediction.pCensoredAt6); count += cell.censored6; }
    }
    if (!best || score > best.score) best = { ...params, params, score, count };
  }
  return best;
}
function fitLcaJoint(rows, cache) {
  const cells = new Map();
  for (const row of rows) {
    if (row.missing) continue;
    const key = cacheKey(row, { threshold: 0.55, noise: 0.25, leak: 0.35, inhibition: 0.1, start: 0, nondecision: 0.1 }).split("|").slice(0, 3).join("|");
    if (!cells.has(key)) cells.set(key, { q1: row.q1Fit ?? row.q1, q2: row.q2Fit ?? row.q2,
      bias: row.biasFit ?? row.bias, deadline: row.deadline, jointBins: [Array(RT_BINS).fill(0), Array(RT_BINS).fill(0)], censored4: 0, censored6: 0 });
    const cell = cells.get(key);
    if (row.censored) {
      if (row.deadline <= 4) cell.censored4++;
      else cell.censored6++;
    } else cell.jointBins[row.choice][rtBinIndex(row.y)]++;
  }
  let best = null;
  for (const params of LCA_PARAMETER_GRID) {
    let score = 0, count = 0;
    for (const [key, cell] of cells) {
      const prediction = cache.get(key + "|" + paramsKey(params));
      const censoredProbability = cell.deadline <= 4 ? prediction.pCensoredAt4 : prediction.pCensoredAt6;
      const responseProbability = Math.max(1e-12, 1 - censoredProbability);
      const normalizer = jointNormalizer(prediction, cell.deadline);
      for (let choice = 0; choice <= 1; choice++) for (let bin = 0; bin < RT_BINS; bin++) {
        const n = cell.jointBins[choice][bin];
        if (!n) continue;
        score += n * (Math.log(responseProbability)
          + Math.log(Math.max(1e-12, prediction.jointProb[choice][bin] / normalizer)));
        count += n;
      }
      if (cell.censored4) { score += cell.censored4 * Math.log(prediction.pCensoredAt4); count += cell.censored4; }
      if (cell.censored6) { score += cell.censored6 * Math.log(prediction.pCensoredAt6); count += cell.censored6; }
    }
    if (!best || score > best.score) best = { ...params, params, score, count };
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
function meanHeldoutLcaScore(rows, cache, params) {
  let score = 0, n = 0;
  for (const row of rows) {
    if (row.missing) continue;
    const prediction = getLcaPrediction(cache, row, params);
    if (row.censored) score += Math.log(row.deadline <= 4 ? prediction.pCensoredAt4 : prediction.pCensoredAt6);
    else {
      const censoredProbability = row.deadline <= 4 ? prediction.pCensoredAt4 : prediction.pCensoredAt6;
      score += Math.log(Math.max(1e-12, 1 - censoredProbability))
        + Math.log(prediction.rtProb[rtBinIndex(row.y)] / rtNormalizer(prediction, row.deadline) / RT_LOG_BIN_WIDTH);
    }
    n++;
  }
  return score / Math.max(1, n);
}
function meanHeldoutJointScore(rows, predictor, predictChoice) {
  let score = 0, n = 0;
  for (const row of rows) {
    if (row.missing) continue;
    const pred = predictor(row);
    if (row.censored) score += logNormalSurvival(Math.log(row.deadline), pred.mean, pred.sd);
    else {
      const p1 = Math.max(1e-12, Math.min(1 - 1e-12, predictChoice(row)));
      score += logNormalDensity(row.y, pred.mean, pred.sd)
        + Math.log(row.choice === 1 ? p1 : 1 - p1);
    }
    n++;
  }
  return score / Math.max(1, n);
}
function meanHeldoutLcaJointScore(rows, cache, params) {
  let score = 0, n = 0;
  for (const row of rows) {
    if (row.missing) continue;
    const prediction = getLcaPrediction(cache, row, params);
    if (row.censored) score += Math.log(row.deadline <= 4 ? prediction.pCensoredAt4 : prediction.pCensoredAt6);
    else {
      const censoredProbability = row.deadline <= 4 ? prediction.pCensoredAt4 : prediction.pCensoredAt6;
      const normalizer = jointNormalizer(prediction, row.deadline);
      const binProbability = prediction.jointProb[row.choice][rtBinIndex(row.y)] / normalizer;
      score += Math.log(Math.max(1e-12, 1 - censoredProbability))
        + Math.log(Math.max(1e-12, binProbability / RT_LOG_BIN_WIDTH));
    }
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
  // This recovery treats conflictTrue as a precomputed binary gate surrogate.
  // It does not generate K, coactivation, action-set disjointness, or R separately.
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
              participantEffect: partEffects[participant], itemEffect: itemEffects[item],
              p1, p2, p1True, p2True, a1, a2, a1True, a2True,
              m1, m2, m1True, m2True, chi1, chi2, chi1True, chi2True,
              bias, biasTrue, trialPosition, deadline: design.timeout,
              splitFold: random() < 0.2,
              missing: random() < design.missing, censored: false, choice: null
            };
            addMeasurementPosterior(row, measurementSd, gateError);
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
    ...LCA_BASE,
    threshold: THRESHOLDS[lcaIndex % THRESHOLDS.length],
    noise: NOISES[Math.floor(lcaIndex / THRESHOLDS.length)],
    leak: design.leak ?? LCA_BASE.leak,
    inhibition: design.inhibition ?? LCA_BASE.inhibition,
    start: design.start ?? 0,
    nondecision: design.nondecision ?? LCA_BASE.nondecision
  };
  const rows = generateDataset(design, generator, rep, gateEffect, trueLca);
  const { train, test } = splitRows(rows, design.split);
  const full = fitOls(train, true);
  const noGate = fitOls(train, false);
  const choiceFit = fitChoiceLogit(train);
  const lca = fitLca(train, cache);
  const jointLca = fitLcaJoint(train, cache);
  const scores = {
    gated: meanHeldoutScore(test, row => predictOls(row, full, true)),
    noGate: meanHeldoutScore(test, row => predictOls(row, noGate, false)),
    lca: meanHeldoutLcaScore(test, cache, lca.params)
  };
  const winner = Object.entries(scores).sort((a, b) => b[1] - a[1])[0][0];
  const lcaChoice = row => getLcaPrediction(cache, row, lca.params).pChoice1;
  const logisticChoice = row => {
    const [i1, i2] = inputPair(row);
    return logistic(choiceFit.intercept + choiceFit.slope * (i1 - i2));
  };
  const jointScores = {
    gated: meanHeldoutJointScore(test, row => predictOls(row, full, true), logisticChoice),
    noGate: meanHeldoutJointScore(test, row => predictOls(row, noGate, false), logisticChoice),
    lca: meanHeldoutLcaJointScore(test, cache, jointLca.params)
  };
  const jointWinner = Object.entries(jointScores).sort((a, b) => b[1] - a[1])[0][0];
  return {
    generator, design: design.name, winner, scores, jointWinner, jointScores,
    gateTruth: gateEffect, gateEstimate: full.beta[1],
    trueLcaThreshold: trueLca.threshold, trueLcaNoise: trueLca.noise,
    trueLcaLeak: trueLca.leak, trueLcaInhibition: trueLca.inhibition,
    trueLcaStart: trueLca.start, trueLcaNondecision: trueLca.nondecision,
    gateError: design.gateError || 0, measurementSd: design.measurementSd || 0,
    split: design.split || "union", itemPairs: design.itemPairs || ITEMS,
    lcaThresholdHat: lca.threshold, lcaNoiseHat: lca.noise,
    lcaLeakHat: lca.leak, lcaInhibitionHat: lca.inhibition,
    lcaStartHat: lca.start, lcaNondecisionHat: lca.nondecision,
    trueLca: { ...trueLca }, lcaParamsHat: { ...lca.params },
    lcaJointParamsHat: { ...jointLca.params },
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
    const jointWinners = { gated: 0, noGate: 0, lca: 0 };
    const jointScores = { gated: [], noGate: [], lca: [] };
    let gateMean = 0, jointExact = 0, jointFitExact = 0;
    const parameterRecovery = Object.fromEntries(LCA_PARAMETER_NAMES.map(name => [name, { exact: 0, absoluteError: 0 }]));
    let lcaBrier = 0, logitBrier = 0, observed = 0, censored = 0;
    for (const r of rows) {
      winners[r.winner]++;
      for (const model of Object.keys(scores)) scores[model].push(r.scores[model]);
      if (r.jointWinner && r.jointScores) {
        jointWinners[r.jointWinner]++;
        for (const model of Object.keys(jointScores)) jointScores[model].push(r.jointScores[model]);
      }
      gateMean += r.gateEstimate;
      if (generator === "lca") {
        let allExact = true;
        for (const name of LCA_PARAMETER_NAMES) {
          const exact = r.lcaParamsHat[name] === r.trueLca[name];
          parameterRecovery[name].exact += exact ? 1 : 0;
          parameterRecovery[name].absoluteError += Math.abs(r.lcaParamsHat[name] - r.trueLca[name]);
          allExact = allExact && exact;
        }
        jointExact += allExact ? 1 : 0;
        if (r.lcaJointParamsHat && LCA_PARAMETER_NAMES.every(name => r.lcaJointParamsHat[name] === r.trueLca[name])) jointFitExact++;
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
      jointWinnerRate: rows.every(r => r.jointWinner && r.jointScores)
        ? Object.fromEntries(Object.entries(jointWinners).map(([k, v]) => [k, v / rows.length])) : null,
      jointWinnerCI: rows.every(r => r.jointWinner && r.jointScores)
        ? Object.fromEntries(Object.entries(jointWinners).map(([k, v]) => [k, wilsonInterval(v, rows.length)])) : null,
      jointHeldoutLogScore: rows.every(r => r.jointWinner && r.jointScores)
        ? Object.fromEntries(Object.entries(jointScores).map(([k, v]) => [k, avg(v)])) : null,
      meanGateEstimate: gateMean / rows.length,
      meanGateTruth: avg(rows.map(r => r.gateTruth)),
      meanGateBias: avg(rows.map(r => r.gateEstimate - r.gateTruth)),
      lcaParameterRecovery: generator === "lca" ? Object.fromEntries(LCA_PARAMETER_NAMES.map(name => [name, {
        exactRate: parameterRecovery[name].exact / rows.length,
        exactCI: wilsonInterval(parameterRecovery[name].exact, rows.length),
        mae: parameterRecovery[name].absoluteError / rows.length
      }])) : null,
      lcaJointExactRate: generator === "lca" ? jointExact / rows.length : null,
      lcaJointExactCI: generator === "lca" ? wilsonInterval(jointExact, rows.length) : null,
      lcaJointFitAllExactRate: generator === "lca" && rows.every(r => r.lcaJointParamsHat)
        ? jointFitExact / rows.length : null,
      lcaJointFitAllExactCI: generator === "lca" && rows.every(r => r.lcaJointParamsHat)
        ? wilsonInterval(jointFitExact, rows.length) : null,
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
  const params = { ...LCA_BASE, threshold: 0.65, noise: 0.35 };
  const samples = [];
  for (let i = 0; i < referenceN; i++) samples.push(simulateLca(fake, params, MAX_SIM_TIME, false, sensitivityRandom, sensitivityNormal));
  const results = [];
  for (const mc of [400, 500, 1000, 4000]) {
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
  const hasJointScores = summary.every(row => row.jointWinnerRate && row.jointHeldoutLogScore);
  const hasJointLcaFitRecovery = summary.some(row => row.generator === "lca" && row.lcaJointFitAllExactRate !== null);
  const pooledRateText = (generator, model) => {
    const rows = summary.filter(row => row.generator === generator);
    const n = rows.reduce((sum, row) => sum + row.replications, 0);
    const successes = rows.reduce((sum, row) => sum + row.winnerRate[model] * row.replications, 0);
    return rateWithCI(successes / n, wilsonInterval(successes, n));
  };
  const pooledJointRateText = (generator, model) => {
    const rows = summary.filter(row => row.generator === generator);
    const n = rows.reduce((sum, row) => sum + row.replications, 0);
    const successes = rows.reduce((sum, row) => sum + row.jointWinnerRate[model] * row.replications, 0);
    return rateWithCI(successes / n, wilsonInterval(successes, n));
  };
  const lcaRows = summary.filter(row => row.generator === "lca");
  const lcaN = lcaRows.reduce((sum, row) => sum + row.replications, 0);
  const lcaJointCount = lcaRows.reduce((sum, row) => sum + row.lcaJointExactRate * row.replications, 0);
  const lcaJointText = rateWithCI(lcaJointCount / lcaN, wilsonInterval(lcaJointCount, lcaN));
  const lcaJointFitCount = lcaRows.reduce((sum, row) => sum + (row.lcaJointFitAllExactRate || 0) * row.replications, 0);
  const lcaJointFitText = hasJointLcaFitRecovery
    ? rateWithCI(lcaJointFitCount / lcaN, wilsonInterval(lcaJointFitCount, lcaN)) : null;
  const largeLca = summary.find(row => row.design === "large_N320_T8" && row.generator === "lca");
  const largeLcaTargetText = largeLca.winnerRate.lca >= 0.8
    ? "точечная оценка достигает предлагаемого порога 80%"
    : "точечная оценка ниже предлагаемого порога 80%";
  const lines = [
    "# H2b: восстановление бинарного индикатора шлюза",
    "",
    "Все результаты синтетические. Они проверяют вычислительную идентифицируемость при заданных генераторах, но не подтверждают психологическую гипотезу.",
    "Ограничение конструкта: conflictTrue задаётся генератором как готовая бинарная метка и независимо от неё добавляется к log-RT как gateEffect × conflictTrue. Метка не вычисляется из логической несовместимости, коактивации, множеств действий или требования выбора; ошибки gate-label моделируются отдельным переворотом этой метки. Recovery относится к упрощённому бинарному индикатору, а не к восстановлению полной четырёхусловной конъюнкции.",
    "",
    "## План и вариации",
    "",
    "- " + designs.length + " сценариев; " + replications + " повторов на сценарий и генератор; всего " + (designs.length * replications * 3) + " наборов данных.",
    "- Сценарии включают ошибку кодирования шлюза 0–20%, шум измерений p/a/m/χ и уклона выбора SD 0–0.10, их совместные уровни, 10/20/40 пар содержаний, N = 80/160/320, 2/4/8 повторов на ячейку, 0/5/10% MCAR, дедлайны 4/6 s и пять схем holdout.",
    "- Для LCA генераторы варьируют шесть параметров: threshold, noise, leak, lateral inhibition, начальную активность и среднее nondecision time. Кандидат оценивает их по сетке из " + LCA_PARAMETER_GRID.length + " комбинаций: отдельно по RT-only и по joint training likelihood выбора × RT.",
    "- Для регрессий генератор использует латентные значения; модели получают зашумлённые p, a, m, χ, bias, произведение p×a и возможный ошибочный gate label. Исправление измерений — plug-in posterior mean при известных SD и заданных генеративных priors, а не совместная оценка latent-variable модели. LCA использует 75 input cells: q1/q2 = 0.20–0.60 с шагом 0.10 и bias = −0.05, 0, 0.05.",
    "- Сравниваются gated-регрессия, вложенная no-gate абляция и двухальтернативная LCA. RT-only рейтинг сохранён как прежний baseline. Дополнительный joint score складывает censored lognormal RT score с логарифмической вероятностью бинарного выбора; для двух регрессий выбор задаёт общая отдельная логистическая модель. Это предполагает условную независимость выбора и RT при заданных предикторах. Для LCA joint likelihood одновременно использует choice × RT histogram и цензурирование. Joint рейтинг — исследовательская диагностика, не подтверждающий тест H2b; первичный исход H2b остаётся log(T). Brier выбора приводится отдельно. 95% интервалы долей выбора — Wilson intervals.",
    "- Lookup: " + cacheEntries + " input/parameter cells, " + MC_PER_CELL + " симуляций на ячейку (" + (cacheEntries * MC_PER_CELL).toLocaleString("en-US") + " траекторий), histogram width " + RT_LOG_BIN_WIDTH + ".",
    "- Раздельные воспроизводимые seed-потоки: datasets " + DATA_SEED + ", master lookup seed " + LOOKUP_SEED + " (отдельный детерминированный поток на каждую ячейку в фиксированном порядке сетки), sensitivity diagnostic " + SENSITIVITY_SEED + ". MC=400 использует префикс траекторий MC=4000 внутри каждой ячейки; изменение MC_PER_CELL не меняет синтетические наборы данных.",
    "",
    "## Матрица ошибок по сценариям",
    "",
    "## RT-only восстановление (сохранённый baseline)",
    "",
    "| Сценарий | Генератор | N | Пар | Повторы/ячейку | Err gate | SD измерения | Holdout | Выбран gated | Выбран no-gate | Выбрана LCA | RT log score G/N/L | δ смещение | RT-fit LCA exact | Brier LCA/logit | Censor |",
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
  if (hasJointScores) {
    lines.push(
      "",
      "## Совместный прогноз выбора и времени (исследовательский)",
      "",
      "Регрессионные кандидаты используют RT-модель из RT-only fit и один общий choice-logit, оценённый по тренировочным ответам. Поскольку логистическая компонента идентична для gated и no-gate, она сокращается в их разности joint scores: выборка выбора не добавляет различающей информации для шлюза, и относительная разность остаётся RT-only. LCA оценивается по совместным выбору и бину log-RT. Сравнение зависит от факторизации регрессионных likelihood и не является единственным нейтральным сравнением процессов.",
      "",
      "| Сценарий | Генератор | Выбран gated | Выбран no-gate | Выбрана LCA | Joint log score G/N/L |",
      "|---|---|---:|---:|---:|---:|"
    );
    for (const r of summary) {
      lines.push("| " + r.design + " | " + r.generator
        + " | " + rateWithCI(r.jointWinnerRate.gated, r.jointWinnerCI.gated)
        + " | " + rateWithCI(r.jointWinnerRate.noGate, r.jointWinnerCI.noGate)
        + " | " + rateWithCI(r.jointWinnerRate.lca, r.jointWinnerCI.lca)
        + " | " + r.jointHeldoutLogScore.gated.toFixed(3) + "/" + r.jointHeldoutLogScore.noGate.toFixed(3) + "/" + r.jointHeldoutLogScore.lca.toFixed(3) + " |");
    }
  }
  lines.push(
    "",
    "## RT-only pooled confusion matrix",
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
  if (hasJointScores) {
    lines.push(
      "",
      "## Joint pooled confusion matrix",
      "",
      "Агрегированные доли выбора модели по joint heldout score; интервалы охватывают только повторы внутри заданного набора генеративных сценариев.",
      "",
      "| Истинный генератор | gated | no-gate | LCA |",
      "|---|---:|---:|---:|"
    );
    for (const generator of ["gated", "noGate", "lca"]) {
      const rows = summary.filter(row => row.generator === generator);
      const total = rows.reduce((sum, row) => sum + row.replications, 0);
      const pooled = model => rows.reduce((sum, row) => sum + row.jointWinnerRate[model] * row.replications, 0);
      lines.push("| " + generator + " | "
        + rateWithCI(pooled("gated") / total, wilsonInterval(pooled("gated"), total)) + " | "
        + rateWithCI(pooled("noGate") / total, wilsonInterval(pooled("noGate"), total)) + " | "
        + rateWithCI(pooled("lca") / total, wilsonInterval(pooled("lca"), total)) + " |");
    }
  }
  lines.push(
    "",
    "## Восстановление параметров LCA",
    "",
    "Показано точное восстановление grid-значений и MAE каждого из шести параметров для RT-fit, а также доля наборов, где вся шестёрка восстановлена точно. Отдельный joint-fit оценивает параметры по choice × RT likelihood; интервалы Wilson отражают только синтетические повторы.",
    "",
    "| Сценарий | Порог | Шум | Leak | Inhibition | Start | Nondecision | Все 6 RT-fit exact |"
      + (hasJointLcaFitRecovery ? " Все 6 joint-fit exact |" : ""),
    "|---|---:|---:|---:|---:|---:|---:|---:|"
      + (hasJointLcaFitRecovery ? "---:|" : "")
  );
  for (const r of summary.filter(row => row.generator === "lca")) {
    const cell = name => rateWithCI(r.lcaParameterRecovery[name].exactRate, r.lcaParameterRecovery[name].exactCI)
      + " / " + r.lcaParameterRecovery[name].mae.toFixed(3);
    lines.push("| " + r.design + " | " + cell("threshold") + " | " + cell("noise") + " | " + cell("leak")
      + " | " + cell("inhibition") + " | " + cell("start") + " | " + cell("nondecision")
      + " | " + rateWithCI(r.lcaJointExactRate, r.lcaJointExactCI)
      + (hasJointLcaFitRecovery ? " | " + rateWithCI(r.lcaJointFitAllExactRate, r.lcaJointFitAllExactCI) : "") + " |");
  }
  lines.push(
    "",
    "## Ошибка histogram likelihood",
    "",
    "Для одной репрезентативной ячейки (p×a = 0.40 против 0.40, нулевой bias, базовые LCA-параметры) сравнивается marginal histogram log-RT подвыборок с reference на 20,000 симуляций. Это диагностирует Monte Carlo error для первичного latency likelihood.",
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
    "3. Коррекция измерений использует известные симулятору SD, конечные сетки входов и plug-in posterior means. Это создаёт благоприятные условия по сравнению с реальным анализом, где SD и priors пришлось бы оценивать или калибровать.",
    "4. LCA оценивает шесть средних/динамических параметров на конечной сетке; trial-level SD nondecision time не оценивается, random-effect SD задана заранее, а параметры вне сетки и непрерывные индивидуальные различия не проверены.",
    "5. Разные holdout схемы дают разные целевые обобщения; проценты между схемами не являются прямой оценкой одного универсального риска.",
    "6. Histogram likelihood конечна по Monte Carlo и бинам; input cells округляются к ближайшим узлам. TV-distance в sensitivity-таблице основана на одной nested подвыборке для одной input-cell, а не на повторных Monte Carlo запусках или всей сетке.",
    "7. Матрица принудительно назначает победителя по максимальному score: она не выделяет случаи, где разность held-out log score слишком мала относительно её неопределённости. Wilson intervals отражают вариацию наборов данных, но не Monte Carlo-ошибку lookup.",
    "",
    "## Рекомендация для следующего этапа",
    "",
    "Не использовать текущую трёхмодельную классификацию как подтверждающий критерий H2b: pooled forced-winner частота выбора gated-модели при no-gate составляет " + pooledRateText("noGate", "gated") + ", а распознавание LCA при LCA-генераторе — " + pooledRateText("lca", "lca") + ". В сценарии N=320/T=8 последнее составляет " + rateWithCI(largeLca.winnerRate.lca, largeLca.winnerCI.lca) + "; " + largeLcaTargetText + ". Сначала провести пилот независимых измерений p, a, m, χ и предвыборного bias, оценить согласие слепого кодирования шлюза/action sets и интервалы разности held-out scores. Для будущего go/no-go анализа заранее зафиксировать, например, верхнюю допустимую частоту ложного выбора gated-модели при no-gate в 5% и правильную классификацию каждого генератора не ниже 80%; это предлагаемые проектные пороги, а не вывод из текущих данных. Если они не выполняются после упрощения nuisance-структуры, H2b следует переформулировать как прямой тест заранее заданного эффекта шлюза, а процессную классификацию оставить исследовательской.",
    "",
    "## Вывод для проекта",
    "",
    "Вложенное сравнение MC=400 и MC=4000 на одинаковых данных приведено в [отдельном отчёте](h2b-nested-mc-comparison.md); поля данных и regression scores совпали, а MC=400 использует первые 400 draws каждой MC=4000 lookup-ячейки. В матрице выше pooled forced-winner результаты составили для бинарного gate-indicator: gated при gated-генераторе " + pooledRateText("gated", "gated") + ", gated при no-gate " + pooledRateText("noGate", "gated") + ", LCA при LCA " + pooledRateText("lca", "lca") + ". RT-fit одновременно восстановил все шесть LCA-параметров точно в " + lcaJointText + ". Даже если высокая lookup-точность улучшает восстановление LCA, ложный выбор gated-модели при no-gate превышает предложенный 5%-й предел; процессную классификацию пока нельзя заявлять как подтверждающий тест. Требуются пилотная калибровка, оценка score-неопределённости на уровне отдельных наборов и предзарегистрированные критерии. Эти результаты не проверяют восстановление бинарного индикатора из четырёх условий шлюза и не подтверждают психологическую гипотезу."
  );
  if (hasJointLcaFitRecovery) {
    lines.push("Joint-fit одновременно восстановил все шесть LCA-параметров точно в " + lcaJointFitText + ".");
  }
  if (hasJointScores) {
    lines.push(
      "",
      "Совместный диагностический score выбирал gated-кандидат при gated-генераторе в " + pooledJointRateText("gated", "gated")
        + " и при no-gate генераторе в " + pooledJointRateText("noGate", "gated")
        + "; LCA правильно выбиралась при LCA-генераторе в " + pooledJointRateText("lca", "lca")
        + ". Это принудительная классификация, чувствительная к общей логистической choice-модели и факторизации likelihood; она не служит подтверждением психологического механизма."
    );
  }
  return lines.join("\n") + "\n";
}
function trueLogRtMean(row, generator, gateEffect) {
  const gate = generator === "gated" ? gateEffect * row.conflictTrue : 0;
  return 0.2 + gate
    + 0.05 * row.p1True - 0.05 * row.p2True + 0.03 * row.a1True - 0.03 * row.a2True
    + 0.025 * row.m1True + 0.025 * row.m2True + 0.02 * row.chi1True + 0.02 * row.chi2True
    - 0.1 * row.q1True - 0.1 * row.q2True + 0.04 * row.biasTrue;
}
function expectedCensoredNormalScore(muTrue, sdTrue, deadline, pred) {
  const cutoff = Math.log(deadline);
  const z = (cutoff - muTrue) / sdTrue;
  const pUncensored = normalCdf(z);
  const phi = Math.exp(-0.5 * z * z) / Math.sqrt(2 * Math.PI);
  const delta = muTrue - pred.mean;
  const truncatedSquaredError = pUncensored * (delta * delta + sdTrue * sdTrue)
    - sdTrue * phi * (2 * delta + sdTrue * z);
  const uncensoredPart = pUncensored * (-Math.log(pred.sd) - 0.9189385332046727)
    - 0.5 * truncatedSquaredError / (pred.sd * pred.sd);
  const censoredPart = (1 - pUncensored) * logNormalSurvival(cutoff, pred.mean, pred.sd);
  return uncensoredPart + censoredPart;
}
function twoWayClusterSe(rows, differences) {
  const n = differences.length;
  const mean = differences.reduce((sum, value) => sum + value, 0) / Math.max(1, n);
  const participantSums = new Map();
  const itemSums = new Map();
  const intersectionSums = new Map();
  for (let i = 0; i < n; i++) {
    const residual = differences[i] - mean;
    const row = rows[i];
    participantSums.set(row.participant, (participantSums.get(row.participant) || 0) + residual);
    itemSums.set(row.item, (itemSums.get(row.item) || 0) + residual);
    const key = row.participant + ":" + row.item;
    intersectionSums.set(key, (intersectionSums.get(key) || 0) + residual);
  }
  function componentVariance(sums) {
    const clusters = sums.size;
    if (clusters < 2) return NaN;
    let squared = 0;
    for (const value of sums.values()) squared += value * value;
    return clusters / (clusters - 1) * squared;
  }
  const g = participantSums.size, h = itemSums.size;
  const participant = componentVariance(participantSums);
  const item = componentVariance(itemSums);
  const intersection = componentVariance(intersectionSums);
  const variance = (participant + item - intersection) / (n * n);
  return {
    mean, se: variance > 0 && Number.isFinite(variance) ? Math.sqrt(variance) : null,
    variance, participants: g, items: h, intersections: intersectionSums.size,
    df: Math.max(1, Math.min(g, h) - 1)
  };
}
function tCritical975(df) {
  const table = [null, 12.706, 4.303, 3.182, 2.776, 2.571, 2.447, 2.365, 2.306, 2.262,
    2.228, 2.201, 2.179, 2.160, 2.145, 2.131, 2.120, 2.110, 2.101, 2.093,
    2.086, 2.080, 2.074, 2.069, 2.064, 2.060, 2.056, 2.052, 2.048, 2.045, 2.042];
  return df < table.length ? table[df] : 1.96;
}
function scoreDifference(predA, predB, y, deadline) {
  if (y >= Math.log(deadline)) {
    return logNormalSurvival(Math.log(deadline), predA.mean, predA.sd)
      - logNormalSurvival(Math.log(deadline), predB.mean, predB.sd);
  }
  return logNormalDensity(y, predA.mean, predA.sd) - logNormalDensity(y, predB.mean, predB.sd);
}
function runGateScoreCoverage() {
  const fitReps = Math.max(2, Number(process.env.HBS_COVERAGE_FIT_REPS || 12));
  const outcomeReps = Math.max(100, Number(process.argv[3] || process.env.HBS_COVERAGE_OUTCOME_REPS || 500));
  const split = String(process.env.HBS_COVERAGE_SPLIT || "union");
  const itemPairs = Math.max(5, Number(process.env.HBS_COVERAGE_ITEM_PAIRS || 20));
  const design = { n: 160, trials: 4, missing: 0.05, timeout: 6, itemPairs, gateError: 0, measurementSd: 0, split };
  const generators = ["gated", "noGate"];
  const rowsOut = [];
  for (let genIndex = 0; genIndex < generators.length; genIndex++) {
    const generator = generators[genIndex];
    console.log("Coverage generator " + generator);
    const aggregate = { generator, draws: 0, normalValid: 0, tValid: 0, normalCovered: 0, tCovered: 0,
      normalRejectGate: 0, tRejectGate: 0, negativeVariance: 0, widthsNormal: [], widthsT: [],
      trueDifference: [], observedDifference: [], fitSummaries: [], testRows: 0, participants: 0, items: 0 };
    for (let fitRep = 0; fitRep < fitReps; fitRep++) {
      const gateEffect = generator === "gated" ? GATE_EFFECTS[fitRep % GATE_EFFECTS.length] : 0;
      const dataset = generateDataset(design, generator, fitRep, gateEffect, LCA_BASE);
      const { train, test } = splitRows(dataset, design.split);
      const full = fitOls(train, true), noGate = fitOls(train, false);
      const testRows = test.filter(row => !row.missing);
      const trainParticipantIds = new Set(train.map(row => row.participant));
      const trainItemIds = new Set(train.map(row => row.item));
      const prepared = testRows.map(row => {
        const participantSeenInTrain = trainParticipantIds.has(row.participant);
        const itemSeenInTrain = trainItemIds.has(row.item);
        return { row, participantSeenInTrain, itemSeenInTrain,
        trueMean: trueLogRtMean(row, generator, gateEffect)
          + (participantSeenInTrain ? row.participantEffect : 0)
          + (itemSeenInTrain ? row.itemEffect : 0),
        trueSd: Math.sqrt(0.22 ** 2 + (participantSeenInTrain ? 0 : 0.12 ** 2) + (itemSeenInTrain ? 0 : 0.08 ** 2)),
        predGate: predictOls(row, full, true), predNoGate: predictOls(row, noGate, false) };
      });
      const theta = prepared.reduce((sum, x) => sum
        + expectedCensoredNormalScore(x.trueMean, x.trueSd, x.row.deadline, x.predGate)
        - expectedCensoredNormalScore(x.trueMean, x.trueSd, x.row.deadline, x.predNoGate), 0) / prepared.length;
      const partIds = [...new Set(testRows.map(row => row.participant))];
      const itemIds = [...new Set(testRows.map(row => row.item))];
      aggregate.trueDifference.push(theta);
      aggregate.testRows = testRows.length;
      aggregate.participants = partIds.length;
      aggregate.items = itemIds.length;
      aggregate.newParticipants = partIds.filter(id => !trainParticipantIds.has(id)).length;
      aggregate.newItems = itemIds.filter(id => !trainItemIds.has(id)).length;
      const rng = mulberry32(20261210 + genIndex * 1000000 + fitRep * 1000);
      const drawNormal = normalGenerator(rng);
      let fitValid = 0, fitCoveredNormal = 0, fitCoveredT = 0, fitNegative = 0;
      let fitMeanSum = 0, fitMeanSquaredSum = 0, fitSeSum = 0;
      for (let draw = 0; draw < outcomeReps; draw++) {
        const partEffects = new Map(partIds.filter(id => !trainParticipantIds.has(id)).map(id => [id, 0.12 * drawNormal()]));
        const itemEffects = new Map(itemIds.filter(id => !trainItemIds.has(id)).map(id => [id, 0.08 * drawNormal()]));
        const diffs = new Array(prepared.length), rows = new Array(prepared.length);
        for (let i = 0; i < prepared.length; i++) {
          const x = prepared[i];
          const participantEffect = x.participantSeenInTrain ? x.row.participantEffect : partEffects.get(x.row.participant);
          const itemEffect = x.itemSeenInTrain ? x.row.itemEffect : itemEffects.get(x.row.item);
          const y = trueLogRtMean(x.row, generator, gateEffect) + participantEffect + itemEffect + 0.22 * drawNormal();
          diffs[i] = scoreDifference(x.predGate, x.predNoGate, y, x.row.deadline);
          rows[i] = x.row;
        }
        const estimate = twoWayClusterSe(rows, diffs);
        aggregate.draws++;
        if (estimate.se === null) { aggregate.negativeVariance++; fitNegative++; continue; }
        const zWidth = 1.96 * estimate.se, tWidth = tCritical975(estimate.df) * estimate.se;
        aggregate.normalValid++; aggregate.tValid++;
        fitValid++;
        fitMeanSum += estimate.mean; fitMeanSquaredSum += estimate.mean * estimate.mean; fitSeSum += estimate.se;
        if (estimate.mean - zWidth <= theta && theta <= estimate.mean + zWidth) { aggregate.normalCovered++; fitCoveredNormal++; }
        if (estimate.mean - tWidth <= theta && theta <= estimate.mean + tWidth) { aggregate.tCovered++; fitCoveredT++; }
        if (generator === "noGate" && estimate.mean - zWidth > 0) aggregate.normalRejectGate++;
        if (generator === "noGate" && estimate.mean - tWidth > 0) aggregate.tRejectGate++;
        aggregate.widthsNormal.push(2 * zWidth); aggregate.widthsT.push(2 * tWidth);
      }
      const empiricalSd = fitValid > 1
        ? Math.sqrt(Math.max(0, (fitMeanSquaredSum - fitMeanSum * fitMeanSum / fitValid) / (fitValid - 1)))
        : null;
      aggregate.fitSummaries.push({ fitRep, trueDifference: theta, valid: fitValid, negativeVariance: fitNegative,
        coverageNormal: fitValid ? fitCoveredNormal / fitValid : null,
        coverageT: fitValid ? fitCoveredT / fitValid : null,
        meanClusterSe: fitValid ? fitSeSum / fitValid : null,
        empiricalSdOfEstimate: empiricalSd,
        seToEmpiricalSd: empiricalSd > 0 ? (fitSeSum / fitValid) / empiricalSd : null });
      aggregate.observedDifference.push(prepared.reduce((sum, x) => sum
        + scoreDifference(x.predGate, x.predNoGate, x.row.y, x.row.deadline), 0) / prepared.length);
      console.log("  fit " + (fitRep + 1) + "/" + fitReps + ", held-out rows=" + testRows.length + ", θ=" + theta.toFixed(4));
    }
    const avg = values => values.length ? values.reduce((a, b) => a + b, 0) / values.length : null;
    aggregate.coverageNormal = aggregate.normalValid ? aggregate.normalCovered / aggregate.normalValid : null;
    aggregate.coverageT = aggregate.tValid ? aggregate.tCovered / aggregate.tValid : null;
    aggregate.falsePositiveNormal = generator === "noGate" && aggregate.normalValid ? aggregate.normalRejectGate / aggregate.normalValid : null;
    aggregate.falsePositiveT = generator === "noGate" && aggregate.tValid ? aggregate.tRejectGate / aggregate.tValid : null;
    aggregate.meanTrueDifference = avg(aggregate.trueDifference);
    aggregate.meanObservedDifference = avg(aggregate.observedDifference);
    aggregate.meanWidthNormal = avg(aggregate.widthsNormal);
    aggregate.meanWidthT = avg(aggregate.widthsT);
    aggregate.meanSeRatio = avg(aggregate.fitSummaries.map(x => x.seToEmpiricalSd).filter(x => x !== null));
    function meanTInterval(values) {
      const use = values.filter(value => value !== null && Number.isFinite(value));
      if (use.length < 2) return null;
      const mean = avg(use);
      const sd = Math.sqrt(use.reduce((sum, value) => sum + (value - mean) ** 2, 0) / (use.length - 1));
      const half = tCritical975(use.length - 1) * sd / Math.sqrt(use.length);
      return { mean, low: mean - half, high: mean + half, n: use.length };
    }
    aggregate.coverageNormalAcrossFits = meanTInterval(aggregate.fitSummaries.map(x => x.coverageNormal));
    aggregate.coverageTAcrossFits = meanTInterval(aggregate.fitSummaries.map(x => x.coverageT));
    delete aggregate.widthsNormal;
    delete aggregate.widthsT;
    delete aggregate.trueDifference;
    delete aggregate.observedDifference;
    rowsOut.push(aggregate);
  }
  const payload = { design, fitReps, outcomeReps, contrast: "gated minus noGate held-out log score",
    intervalTarget: "expected score difference conditional on fitted training sample, fixed random effects for participant/item clusters represented in training, and the held-out covariate schedule; random effects are redrawn only for held-out clusters absent from training",
    standardErrors: "two-way participant/item inclusion-exclusion CR1; compare normal 1.96 and t critical with df=min(cluster counts)-1",
    results: rowsOut };
  const tag = String(process.env.HBS_COVERAGE_TAG || (split + "-items" + itemPairs)).replace(/[^a-zA-Z0-9-]/g, "");
  const jsonPath = path.join(__dirname, "h2b-gate-score-coverage-" + tag + "-results.json");
  const reportPath = path.join(__dirname, "h2b-gate-score-coverage-" + tag + "-report.md");
  fs.writeFileSync(jsonPath, JSON.stringify(payload, null, 2) + "\n", "utf8");
  const lines = ["# Калибровка интервальной оценки H2b: gated против no-gate", "",
    "Для каждого синтетического train/test разделения модели один раз подгонялись на train. В каждом тестовом прогоне сохраняются эффекты кластеров, уже представленных в train; эффекты кластеров, отсутствующих в train, заново генерируются из заданных распределений. Остаток пробы симулируется с SD=0.22. Истинная ожидаемая разность θ вычислена аналитически для нормального генератора с правым цензурированием, условно на fit и на истинные эффекты кластеров, присутствующих в train. Это калибровка неопределённости held-out исходов, а не полного pipeline: неопределённость параметров, кодировки шлюза, LCA lookup и структуры генератора не включена.", "",
    "Кластерная дисперсия — двухсторонняя CR1 inclusion-exclusion оценка по participant и item pair. Сравниваются нормальный множитель 1.96 и t-множитель с `df=min(G,H)-1`. Это кандидаты, а не универсально валидные методы при малом числе кластеров.", "",
    "| Генератор | Условные fit-ы | Outcomes на fit | Test rows | Все test P / пары | Новые P / пары | Mean θ | Mean observed Δ | Coverage z | Coverage t | Coverage t: mean [95% CI по fit-ам] | Mean width z / t | Mean(SE / empirical SD) | False positive z / t при no-gate | Negative variance |", "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|"];
  for (const r of rowsOut) {
    const f = v => v === null ? "—" : (typeof v === "number" ? v.toFixed(3) : String(v));
    const coverageTByFit = r.coverageTAcrossFits
      ? f(r.coverageTAcrossFits.mean) + " [" + f(r.coverageTAcrossFits.low) + ", " + f(r.coverageTAcrossFits.high) + "]" : "—";
    lines.push("| " + r.generator + " | " + fitReps + " | " + outcomeReps + " | " + r.testRows + " | " + r.participants + " / " + r.items
      + " | " + r.newParticipants + " / " + r.newItems + " | " + f(r.meanTrueDifference) + " | " + f(r.meanObservedDifference) + " | " + f(r.coverageNormal) + " | " + f(r.coverageT)
      + " | " + coverageTByFit + " | " + f(r.meanWidthNormal) + " / " + f(r.meanWidthT) + " | " + f(r.meanSeRatio) + " | " + f(r.falsePositiveNormal) + " / " + f(r.falsePositiveT)
      + " | " + r.negativeVariance + "/" + r.draws + " |");
  }
  lines.push("", "При малом числе item-кластеров оценку покрытия следует интерпретировать как диагностическую калибровку данного генератора и holdout-схемы. Для полного pipeline нужны повторные подгонки, пилотные распределения измерений и проверка при альтернативных случайных структурах. Синтетический результат не устанавливает психологическую валидность.", "");
  fs.writeFileSync(reportPath, lines.join("\n"), "utf8");
  console.log("Wrote " + path.basename(reportPath) + " and " + path.basename(jsonPath));
}
function main() {
  if (process.argv[2] === "--gate-score-coverage") {
    runGateScoreCoverage();
    return;
  }
  const suffix = OUTPUT_SUFFIX ? "-" + OUTPUT_SUFFIX : "";
  const resultPath = path.join(__dirname, "h2b-full-recovery" + suffix + "-results.json");
  const reportPath = path.join(__dirname, "h2b-full-recovery" + suffix + "-report.md");
  if (process.argv[2] === "--sensitivity-only") {
    const payload = JSON.parse(fs.readFileSync(resultPath, "utf8"));
    payload.likelihoodSensitivity = simulateLikelihoodSensitivity();
    fs.writeFileSync(resultPath, JSON.stringify(payload, null, 2) + "\n", "utf8");
    console.log("Updated Monte Carlo sensitivity diagnostics in saved recovery results.");
    return;
  }
  if (process.argv[2] === "--render-only") {
    const previous = JSON.parse(fs.readFileSync(resultPath, "utf8"));
    previous.summary = summarize(previous.raw);
    fs.writeFileSync(resultPath, JSON.stringify(previous, null, 2) + "\n", "utf8");
    fs.writeFileSync(reportPath, renderReport(previous.summary, previous.designs, previous.cacheEntries, previous.likelihoodSensitivity, previous.replicationsPerGeneratorDesign), "utf8");
    console.log("Re-rendered the full H2b recovery report from saved results.");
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
    seed: SEED, dataSeed: DATA_SEED, lookupSeed: LOOKUP_SEED,
    lookupSeedScheme: "per-cache-cell; cell seed = (master seed + stable cell ordinal) mod 2^32; draws are nested prefixes across MC budgets",
    sensitivitySeed: SENSITIVITY_SEED,
    replicationsPerGeneratorDesign: REPS, cacheEntries: cache.size,
    lcaBaseline: LCA_BASE, lcaParameterGrid: LCA_PARAMETER_GRID,
    qGrid: LCA_Q_GRID, biasGrid: LCA_BIAS_GRID, mcPerCell: MC_PER_CELL,
    gateEffectGrid: GATE_EFFECTS, designs, likelihoodSensitivity, summary, raw: results
  };
  fs.writeFileSync(resultPath, JSON.stringify(payload, null, 2) + "\n", "utf8");
  fs.writeFileSync(reportPath, renderReport(summary, designs, cache.size, likelihoodSensitivity, REPS), "utf8");
  console.log("Wrote " + path.basename(reportPath) + " and " + path.basename(resultPath));
}
main();
