// Exploratory, stratified two-way pigeonhole bootstrap for the H2b K×A×D
// contrast in the censored-normal AFT model. This is a method candidate, not a
// calibrated confirmatory procedure.
// Usage: node research/h2b-kad-pigeonhole-bootstrap.js [outer-reps] [bootstrap-draws] [participants] [items]
const fs = require("node:fs");
const path = require("node:path");
const { CUTOFF, fitCensoredAft, makeItemCounts, mean, mulberry32, normalGenerator, wilson } = require("./h2b-kad-recovery.js");

const N = Math.max(20, Number(process.argv[4] || 160));
const J = Math.max(8, Number(process.argv[5] || 32));
if (!Number.isInteger(N) || !Number.isInteger(J) || J % 4 !== 0) {
  throw new Error("participants must be an integer >=20; items must be an integer >=8 divisible by 4");
}
const MIX = "balanced";
const CODING_ERROR = 0;
const TAU_LEVELS = [0, 0.10, 0.20];
const OUTER_REPS = Math.max(2, Number(process.argv[2] || 100));
const BOOT_REPS = Math.max(19, Number(process.argv[3] || 199));
const SEED = 20261215 + (N === 160 && J === 32 ? 0 : N * 100 + J);
const SIZE_SUFFIX = N === 160 && J === 32 ? "" : `-n${N}-j${J}`;
const REP_SUFFIX = OUTER_REPS === 150 && BOOT_REPS === 199 ? "" : `-r${OUTER_REPS}-b${BOOT_REPS}`;
const OUTPUT_SUFFIX = `${SIZE_SUFFIX}${REP_SUFFIX}`;
const OUTPUT = path.join(__dirname, `h2b-kad-pigeonhole-bootstrap-results${OUTPUT_SUFFIX}.json`);
const PARTICIPANT_SD = 0.25;
const ITEM_SD = 0.25;
const RESIDUAL_SD = 0.45;
const CONTRAST = Array.from({ length: 8 }, (_, cell) => {
  const k = cell >> 2;
  const a = (cell >> 1) & 1;
  const d = cell & 1;
  return (2 * k - 1) * (2 * a - 1) * (2 * d - 1);
});

function quantile(values, probability) {
  const sorted = values.slice().sort((a, b) => a - b);
  if (!sorted.length) return null;
  const position = (sorted.length - 1) * probability;
  const lower = Math.floor(position);
  const upper = Math.ceil(position);
  return sorted[lower] + (sorted[upper] - sorted[lower]) * (position - lower);
}

function contrastEstimate(theta) {
  return CONTRAST.reduce((sum, weight, cell) => sum + weight * theta[cell], 0);
}

function generateRandomizedDataset({ tau, seed }) {
  const rng = mulberry32(seed);
  const normal = normalGenerator(rng);
  const counts = makeItemCounts(MIX, J);
  const items = [];
  for (let kd = 0; kd < 4; kd++) {
    const k = kd >> 1;
    const d = kd & 1;
    for (let j = 0; j < counts[kd]; j++) {
      const kObserved = rng() < CODING_ERROR ? 1 - k : k;
      const dObserved = rng() < CODING_ERROR ? 1 - d : d;
      items.push({ id: items.length, k, d, kObserved, dObserved, intercept: normal() * ITEM_SD });
    }
  }
  const participantEffects = Array.from({ length: N }, () => normal() * PARTICIPANT_SD);
  const rows = [];
  let censoredCount = 0;
  for (let person = 0; person < N; person++) {
    const order = items.map(item => item.id);
    for (let i = order.length - 1; i > 0; i--) {
      const j = Math.floor(rng() * (i + 1));
      [order[i], order[j]] = [order[j], order[i]];
    }
    const assignedA = Array(J);
    order.forEach((itemId, index) => { assignedA[itemId] = index < J / 2 ? 1 : 0; });
    for (const item of items) {
      const aTrue = assignedA[item.id];
      const aObserved = rng() < CODING_ERROR ? 1 - aTrue : aTrue;
      const mu = 0.40 + 0.06 * item.k - 0.04 * aTrue + 0.03 * item.d
        + 0.04 * item.k * aTrue - 0.03 * item.k * item.d
        + 0.02 * aTrue * item.d + tau * item.k * aTrue * item.d
        + participantEffects[person] + item.intercept;
      const latent = mu + RESIDUAL_SD * normal();
      const censored = latent > CUTOFF;
      if (censored) censoredCount++;
      const cell = (item.kObserved << 2) | (aObserved << 1) | item.dObserved;
      rows.push({ person, item: item.id, cell, y: censored ? CUTOFF : latent, censored });
    }
  }
  return { rows, censoredRate: censoredCount / rows.length };
}

function drawCounts(ids, rng, counts) {
  for (let i = 0; i < ids.length; i++) {
    const selected = ids[Math.floor(rng() * ids.length)];
    counts[selected]++;
  }
}

function itemStrata(rows) {
  const labels = Array(J).fill(null);
  for (const row of rows) {
    if (labels[row.item] === null) {
      const kObserved = row.cell >> 2;
      const dObserved = row.cell & 1;
      labels[row.item] = 2 * kObserved + dObserved;
    }
  }
  const strata = Array.from({ length: 4 }, () => []);
  for (let item = 0; item < J; item++) {
    if (labels[item] === null) throw new Error(`Missing K×D label for item ${item}`);
    strata[labels[item]].push(item);
  }
  if (strata.some(items => items.length === 0)) throw new Error("At least one observed K×D item stratum is empty");
  return strata;
}

function pigeonholeWeights(rows, nParticipants, itemGroups, seed) {
  const rng = mulberry32(seed);
  const personCounts = Array(nParticipants).fill(0);
  const itemCounts = Array(J).fill(0);
  drawCounts(Array.from({ length: nParticipants }, (_, i) => i), rng, personCounts);
  // Condition on the observed K×D composition so that cluster resampling does
  // not empty or overpopulate a content stratum by construction.
  for (const group of itemGroups) drawCounts(group, rng, itemCounts);
  return rows.map(row => personCounts[row.person] * itemCounts[row.item]);
}

function summarize(values, truth) {
  const low = quantile(values, 0.025);
  const high = quantile(values, 0.975);
  return {
    low,
    high,
    width: high - low,
    rejectsZero: low > 0 || high < 0,
    coversTruth: low <= truth && truth <= high
  };
}

const allResults = [];
for (let tauIndex = 0; tauIndex < TAU_LEVELS.length; tauIndex++) {
  const tau = TAU_LEVELS[tauIndex];
  const outcomes = [];
  for (let rep = 0; rep < OUTER_REPS; rep++) {
    const seed = SEED + tauIndex * 1000003 + rep * 1009;
    const generated = generateRandomizedDataset({ tau, seed });
    const rows = generated.rows;
    if (!rows || rows.length !== N * J) {
      outcomes.push({ failed: true, reason: "generation", seed });
      continue;
    }
    const original = fitCensoredAft(rows);
    if (!original) {
      outcomes.push({ failed: true, reason: "original_fit", seed });
      continue;
    }
    const estimate = contrastEstimate(original.theta);
    const groups = itemStrata(rows);
    const rng = mulberry32(seed + 7000001);
    const bootstrapEstimates = [];
    let bootstrapFailures = 0;
    for (let draw = 0; draw < BOOT_REPS; draw++) {
      const weights = pigeonholeWeights(rows, N, groups, Math.floor(rng() * 0x7fffffff));
      const fit = fitCensoredAft(rows, weights);
      if (!fit) {
        bootstrapFailures++;
        continue;
      }
      bootstrapEstimates.push(contrastEstimate(fit.theta));
    }
    if (bootstrapEstimates.length < Math.ceil(0.9 * BOOT_REPS)) {
      outcomes.push({ failed: true, reason: "bootstrap_fit", bootstrapFailures, seed });
      continue;
    }
    const interval = summarize(bootstrapEstimates, tau);
    outcomes.push({
      failed: false, estimate, interval, bootstrapFailures, seed,
      censorRate: generated.censoredRate,
      observedItemStratumCounts: groups.map(group => group.length)
    });
  }
  const valid = outcomes.filter(row => !row.failed);
  const rejects = valid.filter(row => row.interval.rejectsZero).length;
  const covers = valid.filter(row => row.interval.coversTruth).length;
  allResults.push({
    nParticipants: N, nItems: J, mix: MIX, codingError: CODING_ERROR, tau,
    outerReplications: OUTER_REPS, bootstrapReplications: BOOT_REPS,
    valid: valid.length, failed: outcomes.length - valid.length,
    failedByReason: Object.fromEntries(["generation", "original_fit", "bootstrap_fit"].map(reason =>
      [reason, outcomes.filter(row => row.failed && row.reason === reason).length])),
    rejectionRate: valid.length ? rejects / valid.length : null,
    rejectionWilson95: wilson(rejects, valid.length),
    coverage: valid.length ? covers / valid.length : null,
    coverageWilson95: wilson(covers, valid.length),
    meanEstimate: valid.length ? mean(valid.map(row => row.estimate)) : null,
    bias: valid.length ? mean(valid.map(row => row.estimate - tau)) : null,
    rmse: valid.length ? Math.sqrt(mean(valid.map(row => (row.estimate - tau) ** 2))) : null,
    meanIntervalWidth: valid.length ? mean(valid.map(row => row.interval.width)) : null,
    meanCensorRate: mean(outcomes.filter(row => row.censorRate !== undefined).map(row => row.censorRate)),
    meanBootstrapFailures: mean(valid.map(row => row.bootstrapFailures)),
    replicateResults: outcomes
  });
  const summary = allResults.at(-1);
  console.log(`tau=${tau} valid=${summary.valid}/${OUTER_REPS} reject=${summary.rejectionRate?.toFixed(3)} coverage=${summary.coverage?.toFixed(3)} failures=${summary.failed}`);
}

const result = {
  title: "Exploratory stratified pigeonhole-bootstrap recovery for the censored-AFT K×A×D contrast",
  sourceMethod: "Participant and content-pair clusters are independently resampled with product multiplicities; this is a candidate adaptation of the multiway pigeonhole bootstrap, not a claim of inherited validity for this design.",
  design: {
    nParticipants: N, nItems: J, itemMix: MIX, codingError: CODING_ERROR,
    tauLevels: TAU_LEVELS, allRequiredChoice: true, deadlineSeconds: Math.exp(CUTOFF),
    activationAssignment: "Within each participant, a random permutation assigns exactly J/2 item pairs to A=1 and J/2 to A=0."
  },
  algorithm: {
    fit: "For each replicate, refit the censored-normal AFT likelihood with eight cell means and one common residual scale using product weights.",
    participants: "Resample N participant IDs with replacement.",
    contentPairs: "Resample item IDs with replacement separately within each observed K×D class, keeping each class count fixed.",
    trialWeights: "The multiplicity for a trial is its participant multiplicity times its content-pair multiplicity; all A assignments within selected clusters are retained.",
    interval: "Percentile interval from the bootstrap distribution of the refitted saturated K×A×D contrast."
  },
  limitations: [
    "Synthetic results only; no human observations or empirical validation.",
    "This tests inference for the primary K×A×D coefficient only, not held-out model classification or LCA recovery.",
    "The randomized A schedule is balanced within participant but not constrained to balance within each item; the generator has no pilot-calibrated random slopes, missingness, or model-selection uncertainty.",
    "Stimulus resampling is stratified on observed K×D labels. This is a design-preserving candidate, not a theorem-backed guarantee for fixed strata or trial-level randomized A.",
    `Calibration is limited to N=${N}, J=${J}, a balanced item mix, and the listed synthetic contrast values.`
  ],
  raw: allResults
};
fs.writeFileSync(OUTPUT, JSON.stringify(result, null, 2) + "\n");
console.log(`Wrote ${OUTPUT}`);
