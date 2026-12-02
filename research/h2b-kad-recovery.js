// Conditional recovery diagnostic for the H2b K x A x D log-latency contrast.
// This is a synthetic design analysis, not a test of human behavior.
// Usage: node research/h2b-kad-recovery.js [replications]
const fs = require("node:fs");
const path = require("node:path");

const REPS = Math.max(20, Number(process.argv[2] || 300));
const SEED = 20261208;
const N_LEVELS = [80, 160, 320];
const ITEM_COUNT_LEVELS = [32, 64];
const ITEM_MIXES = ["balanced", "aligned"];
const CODING_ERROR_LEVELS = [0, 0.10];
const TAU_LEVELS = [0, 0.10, 0.20];
const ITEMS = 32;
const PARTICIPANT_SD = 0.25;
const ITEM_SD = 0.25;
const RESIDUAL_SD = 0.45;
const MARGINAL_SD = Math.sqrt(PARTICIPANT_SD ** 2 + ITEM_SD ** 2 + RESIDUAL_SD ** 2);
const DEADLINE_SECONDS = 4;
const CUTOFF = Math.log(DEADLINE_SECONDS);
const ALPHA_Z = 1.959963984540054;
const OUTPUT = path.join(__dirname, "h2b-kad-recovery-results.json");

function mulberry32(seed) {
  return function () {
    let t = (seed += 0x6d2b79f5);
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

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
    const angle = 2 * Math.PI * rng();
    const radius = Math.sqrt(-2 * Math.log(u));
    spare = radius * Math.sin(angle);
    return radius * Math.cos(angle);
  };
}

function erfc(x) {
  // Numerical Recipes approximation; adequate for this design diagnostic.
  const z = Math.abs(x);
  const t = 1 / (1 + 0.5 * z);
  let polynomial = 0.17087277;
  for (const coefficient of [-0.82215223, 1.48851587, -1.13520398, 0.27886807, -0.18628806, 0.09678418, 0.37409196, 1.00002368]) {
    polynomial = coefficient + t * polynomial;
  }
  const ans = t * Math.exp(-z * z - 1.26551223 + t * polynomial);
  return x >= 0 ? ans : 2 - ans;
}

function logSurvivalNormal(z) {
  if (z > 8) {
    const inv = 1 / (z * z);
    const correction = Math.max(1e-12, 1 - inv + 3 * inv * inv - 15 * inv ** 3);
    return -0.5 * z * z - Math.log(z) - 0.5 * Math.log(2 * Math.PI) + Math.log(correction);
  }
  return Math.log(Math.max(1e-300, 0.5 * erfc(z / Math.SQRT2)));
}

function inverseMills(z) {
  const logPdf = -0.5 * z * z - 0.5 * Math.log(2 * Math.PI);
  return Math.exp(Math.min(40, logPdf - logSurvivalNormal(z)));
}

function solveLinear(matrix, vector) {
  const n = vector.length;
  const m = matrix.map((row, i) => row.slice().concat(vector[i]));
  for (let col = 0; col < n; col++) {
    let pivot = col;
    for (let r = col + 1; r < n; r++) if (Math.abs(m[r][col]) > Math.abs(m[pivot][col])) pivot = r;
    if (Math.abs(m[pivot][col]) < 1e-12) throw new Error("Singular information matrix");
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

function invert(matrix) {
  const n = matrix.length;
  const out = Array.from({ length: n }, () => Array(n).fill(0));
  for (let j = 0; j < n; j++) {
    const basis = Array(n).fill(0);
    basis[j] = 1;
    const column = solveLinear(matrix, basis);
    for (let i = 0; i < n; i++) out[i][j] = column[i];
  }
  return out;
}

function logLikelihoodAndDerivatives(rows, theta, weights = null) {
  const dim = 9;
  const sigma = Math.exp(theta[8]);
  if (!Number.isFinite(sigma) || sigma < 0.05 || sigma > 3) return null;
  const invSigma = 1 / sigma;
  const invSigma2 = invSigma * invSigma;
  const score = Array(dim).fill(0);
  const information = Array.from({ length: dim }, () => Array(dim).fill(0));
  let ll = 0;
  for (let index = 0; index < rows.length; index++) {
    const row = rows[index];
    const weight = weights ? weights[index] : 1;
    if (weight <= 0) continue;
    const cell = row.cell;
    const mu = theta[cell];
    const z = ((row.censored ? CUTOFF : row.y) - mu) * invSigma;
    let sm, ss, hmm, hms, hss;
    if (!row.censored) {
      ll += weight * (-theta[8] - 0.5 * z * z - 0.9189385332046727);
      sm = z * invSigma;
      ss = z * z - 1;
      hmm = invSigma2;
      hms = 2 * z * invSigma;
      hss = 2 * z * z;
    } else {
      ll += weight * logSurvivalNormal(z);
      const lambda = inverseMills(z);
      const lambdaPrime = lambda * (lambda - z);
      sm = lambda * invSigma;
      ss = z * lambda;
      hmm = lambdaPrime * invSigma2;
      hms = (lambda + z * lambdaPrime) * invSigma;
      hss = z * (lambda + z * lambdaPrime);
    }
    score[cell] += weight * sm;
    score[8] += weight * ss;
    information[cell][cell] += weight * hmm;
    information[cell][8] += weight * hms;
    information[8][cell] += weight * hms;
    information[8][8] += weight * hss;
  }
  return { ll, score, information };
}

function fitCensoredAft(rows, weights = null) {
  const cellMeans = Array(8).fill(0);
  const cellCounts = Array(8).fill(0);
  const cellUncensored = Array(8).fill(0);
  let totalWeight = 0;
  for (let index = 0; index < rows.length; index++) {
    const row = rows[index];
    const weight = weights ? weights[index] : 1;
    if (weight <= 0) continue;
    totalWeight += weight;
    cellCounts[row.cell] += weight;
    if (!row.censored) {
      cellMeans[row.cell] += weight * row.y;
      cellUncensored[row.cell] += weight;
    }
  }
  if (cellCounts.some(n => n === 0) || cellUncensored.some(n => n === 0)) return null;
  const theta = cellMeans.map((sum, j) => sum / cellUncensored[j]);
  theta.push(Math.log(0.6));
  let converged = false;
  let fit;
  for (let iter = 0; iter < 80; iter++) {
    fit = logLikelihoodAndDerivatives(rows, theta, weights);
    if (!fit) return null;
    const n = totalWeight;
    const scoreNorm = Math.max(...fit.score.map(Math.abs)) / n;
    if (scoreNorm < 2e-7) { converged = true; break; }
    let delta;
    let ridge = 0;
    for (let attempt = 0; attempt < 12; attempt++) {
      const adjusted = fit.information.map((row, i) => row.map((v, j) => v + (i === j ? ridge : 0)));
      try {
        delta = solveLinear(adjusted, fit.score);
        if (fit.score.reduce((sum, value, i) => sum + value * delta[i], 0) > 0) break;
        delta = null;
      } catch {
        delta = null;
      }
      ridge = ridge === 0 ? 1e-5 : ridge * 10;
    }
    if (!delta) return null;
    let scale = 1;
    let accepted = false;
    for (let line = 0; line < 30; line++) {
      const candidate = theta.map((v, i) => v + scale * delta[i]);
      const next = logLikelihoodAndDerivatives(rows, candidate, weights);
      if (next && next.ll >= fit.ll - 1e-10) {
        for (let j = 0; j < theta.length; j++) theta[j] = candidate[j];
        accepted = true;
        break;
      }
      scale *= 0.5;
    }
    if (!accepted) {
      if (scoreNorm < 5e-5) { converged = true; break; }
      return null;
    }
    if (Math.max(...delta.map(x => Math.abs(x * scale))) < 1e-9) { converged = true; break; }
  }
  fit = logLikelihoodAndDerivatives(rows, theta, weights);
  if (!fit || !converged) return null;
  let informationInverse;
  try { informationInverse = invert(fit.information); } catch { return null; }
  return { theta, fit, informationInverse };
}

function outerAdd(target, vector, factor = 1) {
  for (let i = 0; i < vector.length; i++) {
    if (vector[i] === 0) continue;
    for (let j = 0; j < vector.length; j++) target[i][j] += factor * vector[i] * vector[j];
  }
}

function matrixMultiply(a, b) {
  const out = Array.from({ length: a.length }, () => Array(b[0].length).fill(0));
  for (let i = 0; i < a.length; i++) for (let k = 0; k < b.length; k++) {
    if (a[i][k] === 0) continue;
    for (let j = 0; j < b[0].length; j++) out[i][j] += a[i][k] * b[k][j];
  }
  return out;
}

function twoWayClusterCovariance(rows, fit, nParticipants, nItems) {
  const dim = 9;
  const sigma = Math.exp(fit.theta[8]);
  const invSigma = 1 / sigma;
  const participantScores = Array.from({ length: nParticipants }, () => Array(dim).fill(0));
  const itemScores = Array.from({ length: nItems }, () => Array(dim).fill(0));
  const intersectionMeat = Array.from({ length: dim }, () => Array(dim).fill(0));
  for (const row of rows) {
    const z = ((row.censored ? CUTOFF : row.y) - fit.theta[row.cell]) * invSigma;
    let scoreMu, scoreSigma;
    if (!row.censored) {
      scoreMu = z * invSigma;
      scoreSigma = z * z - 1;
    } else {
      const lambda = inverseMills(z);
      scoreMu = lambda * invSigma;
      scoreSigma = z * lambda;
    }
    participantScores[row.person][row.cell] += scoreMu;
    participantScores[row.person][8] += scoreSigma;
    itemScores[row.item][row.cell] += scoreMu;
    itemScores[row.item][8] += scoreSigma;
    const rowScore = Array(dim).fill(0);
    rowScore[row.cell] = scoreMu;
    rowScore[8] = scoreSigma;
    outerAdd(intersectionMeat, rowScore);
  }
  const participantMeat = Array.from({ length: dim }, () => Array(dim).fill(0));
  const itemMeat = Array.from({ length: dim }, () => Array(dim).fill(0));
  for (const scores of participantScores) outerAdd(participantMeat, scores);
  for (const scores of itemScores) outerAdd(itemMeat, scores);
  const clusterCorrection = (g) => g / (g - 1);
  const pCorrection = clusterCorrection(nParticipants);
  const iCorrection = clusterCorrection(nItems);
  const piCorrection = clusterCorrection(nParticipants * nItems);
  const meat = Array.from({ length: dim }, (_, r) => Array.from({ length: dim }, (_, c) =>
    pCorrection * participantMeat[r][c] + iCorrection * itemMeat[r][c] - piCorrection * intersectionMeat[r][c]));
  return matrixMultiply(matrixMultiply(fit.informationInverse, meat), fit.informationInverse);
}

function makeItemCounts(mix, nItems) {
  return mix === "balanced"
    ? [nItems / 4, nItems / 4, nItems / 4, nItems / 4]
    : [3 * nItems / 8, nItems / 8, nItems / 8, 3 * nItems / 8];
}

function makeItems(mix, nItems, rng) {
  const counts = makeItemCounts(mix, nItems);
  const normal = normalGenerator(rng);
  const items = [];
  for (let kd = 0; kd < 4; kd++) {
    const k = kd >> 1;
    const d = kd & 1;
    for (let j = 0; j < counts[kd]; j++) items.push({ id: items.length, k, d, intercept: normal() * ITEM_SD });
  }
  return items;
}

function trueMean(k, a, d, tau) {
  return 0.40 + 0.06 * k - 0.04 * a + 0.03 * d + 0.04 * k * a - 0.03 * k * d + 0.02 * a * d + tau * k * a * d;
}

function simulateOne({ nParticipants, nItems, mix, codingError, tau, seed, retain = false }) {
  const rng = mulberry32(seed);
  const normal = normalGenerator(rng);
  const items = makeItems(mix, nItems, rng);
  const rows = [];
  let censored = 0;
  const participantEffects = Array.from({ length: nParticipants }, () => normal() * PARTICIPANT_SD);
  const observedLabels = items.map(item => ({
    k: rng() < codingError ? 1 - item.k : item.k,
    d: rng() < codingError ? 1 - item.d : item.d
  }));
  for (let person = 0; person < nParticipants; person++) {
    for (const item of items) {
      const aTrue = (person + item.id) & 1;
      const aObserved = rng() < codingError ? 1 - aTrue : aTrue;
      const kTrue = item.k;
      const dTrue = item.d;
      const mu = trueMean(kTrue, aTrue, dTrue, tau) + participantEffects[person] + item.intercept;
      const latent = mu + normal() * RESIDUAL_SD;
      const isCensored = latent > CUTOFF;
      if (isCensored) censored++;
      const { k: kObserved, d: dObserved } = observedLabels[item.id];
      const cell = (kObserved << 2) | (aObserved << 1) | dObserved;
      rows.push({ person, item: item.id, cell, y: isCensored ? CUTOFF : latent, censored: isCensored });
    }
  }
  const fitted = fitCensoredAft(rows);
  if (!fitted) return { failed: true, censoredRate: censored / rows.length, ...(retain ? { rows } : {}) };
  const covariance = twoWayClusterCovariance(rows, fitted, nParticipants, nItems);
  const weights = Array.from({ length: 8 }, (_, cell) => {
    const k = cell >> 2, a = (cell >> 1) & 1, d = cell & 1;
    return (2 * k - 1) * (2 * a - 1) * (2 * d - 1);
  });
  const estimate = weights.reduce((sum, weight, cell) => sum + weight * fitted.theta[cell], 0);
  let variance = 0;
  for (let i = 0; i < 8; i++) for (let j = 0; j < 8; j++) variance += weights[i] * covariance[i][j] * weights[j];
  if (!Number.isFinite(variance) || variance <= 0) return { failed: true, censoredRate: censored / rows.length, ...(retain ? { rows, fitted } : {}) };
  const se = Math.sqrt(variance);
  const z = estimate / se;
  const degreesOfFreedom = Math.min(nParticipants - 1, nItems - 1);
  const z975 = ALPHA_Z;
  const t975 = z975 + (z975 ** 3 + z975) / (4 * degreesOfFreedom)
    + (5 * z975 ** 5 + 16 * z975 ** 3 + 3 * z975) / (96 * degreesOfFreedom ** 2)
    + (3 * z975 ** 7 + 19 * z975 ** 5 + 17 * z975 ** 3 - 15 * z975) / (384 * degreesOfFreedom ** 3);
  const output = {
    failed: false,
    estimate,
    se,
    rejectedZ: Math.abs(z) > z975,
    coveredZ: estimate - z975 * se <= tau && tau <= estimate + z975 * se,
    rejectedT: Math.abs(z) > t975,
    coveredT: estimate - t975 * se <= tau && tau <= estimate + t975 * se,
    t975,
    censoredRate: censored / rows.length,
    sigmaHat: Math.exp(fitted.theta[8])
  };
  return retain ? { ...output, rows, fitted, weights, covariance } : output;
}

function mean(xs) { return xs.reduce((s, x) => s + x, 0) / Math.max(1, xs.length); }
function wilson(k, n) {
  if (!n) return [null, null];
  const z = 1.959963984540054, p = k / n, z2 = z * z, den = 1 + z2 / n;
  const center = (p + z2 / (2 * n)) / den;
  const half = z * Math.sqrt((p * (1 - p) + z2 / (4 * n)) / n) / den;
  return [center - half, center + half];
}

if (require.main === module) {
const raw = [];
let counter = 0;
const scenarioCount = N_LEVELS.length * ITEM_COUNT_LEVELS.length * ITEM_MIXES.length * CODING_ERROR_LEVELS.length * TAU_LEVELS.length;
for (const nParticipants of N_LEVELS) for (const nItems of ITEM_COUNT_LEVELS) for (const mix of ITEM_MIXES)
  for (const codingError of CODING_ERROR_LEVELS) for (const tau of TAU_LEVELS) {
    const outcomes = [];
    for (let rep = 0; rep < REPS; rep++) {
      const seed = SEED + counter * 10007 + rep * 101;
      outcomes.push(simulateOne({ nParticipants, nItems, mix, codingError, tau, seed }));
    }
    const valid = outcomes.filter(x => !x.failed);
    const rejectedT = valid.filter(x => x.rejectedT).length;
    const rejectedZ = valid.filter(x => x.rejectedZ).length;
    const coverT = valid.filter(x => x.coveredT).length;
    const coverZ = valid.filter(x => x.coveredZ).length;
    const record = {
      nParticipants, nItems, mix, codingError, tau, replications: REPS,
      valid: valid.length, failed: outcomes.length - valid.length,
      rejectionRate: valid.length ? rejectedT / valid.length : null,
      rejectionWilson95: wilson(rejectedT, valid.length),
      rejectionNormalRate: valid.length ? rejectedZ / valid.length : null,
      rejectionNormalWilson95: wilson(rejectedZ, valid.length),
      coverage: valid.length ? coverT / valid.length : null,
      coverageWilson95: wilson(coverT, valid.length),
      coverageNormal: valid.length ? coverZ / valid.length : null,
      bias: valid.length ? mean(valid.map(x => x.estimate - tau)) : null,
      rmse: valid.length ? Math.sqrt(mean(valid.map(x => (x.estimate - tau) ** 2))) : null,
      meanSe: valid.length ? mean(valid.map(x => x.se)) : null,
      meanCensorRate: mean(outcomes.map(x => x.censoredRate)),
      meanSigmaHat: valid.length ? mean(valid.map(x => x.sigmaHat)) : null
    };
    raw.push(record);
    counter++;
    console.log(`${counter}/${scenarioCount} N=${nParticipants} J=${nItems} mix=${mix} coding=${codingError} tau=${tau} rejectT=${record.rejectionRate?.toFixed(3)} rejectZ=${record.rejectionNormalRate?.toFixed(3)} covT=${record.coverage?.toFixed(3)} fail=${record.failed}`);
  }

const result = {
  title: "Conditional synthetic recovery for the H2b K x A x D contrast",
  seed: SEED,
  replicationsPerScenario: REPS,
  factors: { nParticipants: N_LEVELS, nItems: ITEM_COUNT_LEVELS, itemMixes: ITEM_MIXES, codingErrorLevels: CODING_ERROR_LEVELS, tauLevels: TAU_LEVELS },
  generator: {
    design: "All participants see each item pair once; a deterministic parity schedule balances A within participant and item; R=1 on every trial.",
    itemCounts: Object.fromEntries(ITEM_COUNT_LEVELS.map(j => [j, { balanced: makeItemCounts("balanced", j), aligned: makeItemCounts("aligned", j) }])),
    itemMixInterpretation: "The aligned mix is a stress scenario in which K and D coincide more often, while every K x D cell remains populated.",
    coding: "K and D labels are flipped once per item pair and A is flipped per trial at the specified independent rate; the analysis uses observed labels without correction.",
    meanModel: "log(T*) = 0.40 + 0.06K - 0.04A + 0.03D + 0.04KA - 0.03KD + 0.02AD + tau*KAD + participant intercept + item intercept + residual.",
    randomEffectsSd: { participant: PARTICIPANT_SD, item: ITEM_SD, residual: RESIDUAL_SD },
    deadlineSeconds: DEADLINE_SECONDS,
    censoring: "Right-censored observations enter the lognormal AFT likelihood through the normal survival function at the common deadline.",
    fit: "Eight cell-specific log-time locations and one common residual scale are estimated by censored-normal maximum likelihood.",
    inference: "Two-way participant/item cluster sandwich covariance with participant x item intersection subtracted; two-sided Wald tests use both normal and approximate t critical values with df=min(N-1,J-1), alpha=.05.",
    estimand: "tau is the saturated 0/1-coded K x A x D difference-in-difference-in-differences on marginal mean log latency among forced-response trials.",
    limitations: [
      "All outputs are conditional synthetic design diagnostics, not human evidence.",
      "The simulation assumes independent symmetric coding errors and a correctly specified common-scale lognormal AFT likelihood.",
      "The deterministic A schedule has no modeled order, practice, fatigue, or carry-over effects; a real study needs randomized/counterbalanced presentation.",
      "R is fixed to one and its necessity is not tested; deferral and time pressure are outside this H2b simulation.",
      "The LCA process-model comparison, full measurement model, pilot-derived parameter uncertainty, counterbalancing of paired-action mappings, missingness, and full resampling uncertainty are not included.",
      "Thirty-two content pairs may be too few for reliable item-population inference; empirical type-I error and interval coverage must be judged from the reported repeated simulations, not assumed from asymptotic theory."
    ]
  },
  raw
};
fs.writeFileSync(OUTPUT, JSON.stringify(result, null, 2) + "\n");
console.log(`Wrote ${OUTPUT}`);
}

module.exports = {
  ALPHA_Z,
  CUTOFF,
  MARGINAL_SD,
  fitCensoredAft,
  inverseMills,
  makeItemCounts,
  mean,
  mulberry32,
  normalGenerator,
  simulateOne,
  wilson
};
