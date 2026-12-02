// Exploratory Menzel-inspired bootstrap of the scalar influence array for H2b.
// This is an unproven adaptation to a censored nonlinear AFT fit; calibration
// below is conditional on the included synthetic generator.
// Usage: node research/h2b-kad-score-bootstrap.js [replications-per-tau] [bootstrap-draws]
const fs = require("node:fs");
const path = require("node:path");
const { CUTOFF, inverseMills, mean, mulberry32, normalGenerator, simulateOne, wilson } = require("./h2b-kad-recovery.js");

const N = 160;
const J = 32;
const MIX = "balanced";
const CODING_ERROR = 0;
const TAU_LEVELS = [0, 0.10];
const REPS = Math.max(20, Number(process.argv[2] || 150));
const BOOT_REPS = Math.max(99, Number(process.argv[3] || 199));
const SEED = 20261209;
const KAPPAS = [0, Math.log(J), 8];
const OUTPUT = path.join(__dirname, "h2b-kad-score-bootstrap-results.json");

function dot(a, b) { return a.reduce((s, v, i) => s + v * b[i], 0); }

function scoreInfluenceArray(rows, fitted, nParticipants, nItems, weights) {
  const hInv = fitted.informationInverse;
  const contrast = weights.concat([0]);
  const direction = hInv.map(row => dot(row, contrast));
  const sigma = Math.exp(fitted.theta[8]);
  const invSigma = 1 / sigma;
  const n = nParticipants * nItems;
  const grid = new Float64Array(n);
  for (const row of rows) {
    const y = row.censored ? CUTOFF : row.y;
    const z = (y - fitted.theta[row.cell]) * invSigma;
    let scoreMu, scoreSigma;
    if (row.censored) {
      const lambda = inverseMills(z);
      scoreMu = lambda * invSigma;
      scoreSigma = z * lambda;
    } else {
      scoreMu = z * invSigma;
      scoreSigma = z * z - 1;
    }
    grid[row.person * nItems + row.item] = n * (direction[row.cell] * scoreMu + direction[8] * scoreSigma);
  }
  return grid;
}

function components(grid, nRows, nCols) {
  const grand = mean(Array.from(grid));
  const row = Array(nRows).fill(0);
  const col = Array(nCols).fill(0);
  for (let i = 0; i < nRows; i++) for (let j = 0; j < nCols; j++) {
    const x = grid[i * nCols + j];
    row[i] += x / nCols;
    col[j] += x / nRows;
  }
  const a = row.map(x => x - grand);
  const g = col.map(x => x - grand);
  const w = new Float64Array(nRows * nCols);
  let wSumSquares = 0;
  for (let i = 0; i < nRows; i++) for (let j = 0; j < nCols; j++) {
    const x = grid[i * nCols + j] - grand - a[i] - g[j];
    w[i * nCols + j] = x;
    wSumSquares += x * x;
  }
  const va = a.reduce((s, x) => s + x * x, 0) / Math.max(1, nRows - 1);
  const vg = g.reduce((s, x) => s + x * x, 0) / Math.max(1, nCols - 1);
  const vw = wSumSquares / Math.max(1, nRows * nCols - nRows - nCols);
  const sigmaA2 = Math.max(0, va - vw / nCols);
  const sigmaG2 = Math.max(0, vg - vw / nRows);
  return { a, g, w, sigmaA2, sigmaG2, sigmaW2: vw, grand };
}

function mammenMultiplier(rng) {
  const root5 = Math.sqrt(5);
  const low = (1 - root5) / 2;
  const pLow = (root5 + 1) / (2 * root5);
  return rng() < pLow ? low : (1 + root5) / 2;
}

function quantile(values, p) {
  const xs = values.slice().sort((a, b) => a - b);
  const index = (xs.length - 1) * p;
  const lo = Math.floor(index), hi = Math.ceil(index);
  return xs[lo] + (xs[hi] - xs[lo]) * (index - lo);
}

function bootstrapDeltas(grid, nRows, nCols, reps, seed, kappas) {
  const rng = mulberry32(seed);
  const comp = components(grid, nRows, nCols);
  const deltas = kappas.map(() => []);
  const pivots = kappas.map(() => []);
  const originalSes = kappas.map(kappa => {
    const useA = nCols * comp.sigmaA2 >= kappa;
    const useG = nRows * comp.sigmaG2 >= kappa;
    const scale2 = (useA ? nCols * comp.sigmaA2 : 0) + (useG ? nRows * comp.sigmaG2 : 0) + comp.sigmaW2;
    return Math.sqrt(Math.max(1e-20, scale2 / (nRows * nCols)));
  });
  for (let b = 0; b < reps; b++) {
    const ri = Array.from({ length: nRows }, () => Math.floor(rng() * nRows));
    const cj = Array.from({ length: nCols }, () => Math.floor(rng() * nCols));
    const omegaR = Array.from({ length: nRows }, () => mammenMultiplier(rng));
    const omegaC = Array.from({ length: nCols }, () => mammenMultiplier(rng));
    let aMean = 0, gMean = 0, residualMean = 0;
    const gStar = new Float64Array(nRows * nCols);
    for (const i of ri) aMean += comp.a[i] / nRows;
    for (const j of cj) gMean += comp.g[j] / nCols;
    for (let i = 0; i < nRows; i++) for (let j = 0; j < nCols; j++) {
      const residual = omegaR[i] * omegaC[j] * comp.w[ri[i] * nCols + cj[j]];
      residualMean += residual / (nRows * nCols);
      gStar[i * nCols + j] = residual;
    }
    for (let k = 0; k < kappas.length; k++) {
      const kappa = kappas[k];
      const useA = nCols * comp.sigmaA2 >= kappa;
      const useG = nRows * comp.sigmaG2 >= kappa;
      const lambdaA = useA ? nCols * comp.sigmaA2 / (nCols * comp.sigmaA2 + comp.sigmaW2 + 1e-20) : 0;
      const lambdaG = useG ? nRows * comp.sigmaG2 / (nRows * comp.sigmaG2 + comp.sigmaW2 + 1e-20) : 0;
      const aScale = Math.sqrt(lambdaA), gScale = Math.sqrt(lambdaG);
      for (let i = 0; i < nRows; i++) for (let j = 0; j < nCols; j++) {
        gStar[i * nCols + j] += aScale * comp.a[ri[i]] + gScale * comp.g[cj[j]];
      }
      const delta = aScale * aMean + gScale * gMean + residualMean;
      deltas[k].push(delta);
      const bootComp = components(gStar, nRows, nCols);
      const bootUseA = nCols * bootComp.sigmaA2 >= kappa;
      const bootUseG = nRows * bootComp.sigmaG2 >= kappa;
      const bootScale2 = (bootUseA ? nCols * bootComp.sigmaA2 : 0) + (bootUseG ? nRows * bootComp.sigmaG2 : 0) + bootComp.sigmaW2;
      const bootSe = Math.sqrt(bootScale2 / (nRows * nCols));
      pivots[k].push(bootSe > 1e-8 && Number.isFinite(bootSe) ? delta / bootSe : NaN);
      gStar.fill(0);
    }
  }
  return { deltas, pivots, originalSes, components: { sigmaA2: comp.sigmaA2, sigmaG2: comp.sigmaG2, sigmaW2: comp.sigmaW2, grand: comp.grand } };
}

function basicInterval(estimate, deltas) {
  const q025 = quantile(deltas, 0.025);
  const q975 = quantile(deltas, 0.975);
  return { low: estimate - q975, high: estimate - q025, q025, q975 };
}

function pivotalInterval(estimate, se, pivots) {
  if (pivots.some(value => !Number.isFinite(value)) || !Number.isFinite(se) || se <= 0) return null;
  const q025 = quantile(pivots, 0.025);
  const q975 = quantile(pivots, 0.975);
  return { low: estimate - q975 * se, high: estimate - q025 * se, q025, q975 };
}

const rowsOut = [];
for (const tau of TAU_LEVELS) {
  const outcomes = [];
  for (let rep = 0; rep < REPS; rep++) {
    const dataSeed = SEED + Math.round(tau * 10000) + rep * 1009;
    const fit = simulateOne({ nParticipants: N, nItems: J, mix: MIX, codingError: CODING_ERROR, tau, seed: dataSeed, retain: true });
    if (fit.failed) {
      outcomes.push({ failed: true });
      continue;
    }
    const grid = scoreInfluenceArray(fit.rows, fit.fitted, N, J, fit.weights);
    const boot = bootstrapDeltas(grid, N, J, BOOT_REPS, dataSeed + 7000001, KAPPAS);
    const intervals = boot.deltas.map(d => basicInterval(fit.estimate, d));
    const pivotalIntervals = boot.pivots.map((t, k) => pivotalInterval(fit.estimate, boot.originalSes[k], t));
    outcomes.push({
      failed: false,
      estimate: fit.estimate,
      sandwichRejected: fit.rejectedT,
      sandwichCovered: fit.coveredT,
      bootstrapRejected: intervals.map(ci => ci.low > 0 || ci.high < 0),
      bootstrapCovered: intervals.map(ci => ci.low <= tau && tau <= ci.high),
      bootstrapWidths: intervals.map(ci => ci.high - ci.low),
      pivotalRejected: pivotalIntervals.map(ci => ci ? ci.low > 0 || ci.high < 0 : null),
      pivotalCovered: pivotalIntervals.map(ci => ci ? ci.low <= tau && tau <= ci.high : null),
      pivotalWidths: pivotalIntervals.map(ci => ci ? ci.high - ci.low : null),
      components: boot.components,
      censorRate: fit.censoredRate
    });
  }
  const valid = outcomes.filter(x => !x.failed);
  const row = {
    nParticipants: N, nItems: J, mix: MIX, codingError: CODING_ERROR, tau,
    outerReplications: REPS, bootstrapReplications: BOOT_REPS, kappaValues: KAPPAS,
    valid: valid.length, failed: outcomes.length - valid.length,
    methods: ["sandwich-t", ...KAPPAS.map(k => `Menzel-score-basic-kappa-${k.toFixed(3)}`), ...KAPPAS.map(k => `Menzel-score-pivotal-kappa-${k.toFixed(3)}`)].map((name, m) => {
      if (m === 0) {
        const rejected = valid.filter(x => x.sandwichRejected).length;
        const covered = valid.filter(x => x.sandwichCovered).length;
        return { name, rejectionRate: rejected / Math.max(1, valid.length), rejectionWilson95: wilson(rejected, valid.length), coverage: covered / Math.max(1, valid.length), coverageWilson95: wilson(covered, valid.length) };
      }
      const isPivotal = m > KAPPAS.length;
      const index = isPivotal ? m - 1 - KAPPAS.length : m - 1;
      const methodRows = isPivotal ? valid.filter(x => x.pivotalRejected[index] !== null) : valid;
      const rejected = methodRows.filter(x => isPivotal ? x.pivotalRejected[index] : x.bootstrapRejected[index]).length;
      const covered = methodRows.filter(x => isPivotal ? x.pivotalCovered[index] : x.bootstrapCovered[index]).length;
      return {
        name,
        validIntervals: methodRows.length,
        undefinedIntervals: valid.length - methodRows.length,
        rejectionRate: methodRows.length ? rejected / methodRows.length : null,
        rejectionWilson95: wilson(rejected, methodRows.length),
        coverage: methodRows.length ? covered / methodRows.length : null,
        coverageWilson95: wilson(covered, methodRows.length),
        meanIntervalWidth: methodRows.length ? mean(methodRows.map(x => isPivotal ? x.pivotalWidths[index] : x.bootstrapWidths[index])) : null
      };
    }),
    meanCensorRate: mean(valid.map(x => x.censorRate)),
    meanEstimatedScoreComponents: {
      participantVariance: mean(valid.map(x => x.components.sigmaA2)),
      itemVariance: mean(valid.map(x => x.components.sigmaG2)),
      interactionVariance: mean(valid.map(x => x.components.sigmaW2))
    }
  };
  rowsOut.push(row);
  console.log(`tau=${tau} valid=${valid.length}/${REPS} sandwich=${row.methods[0].rejectionRate.toFixed(3)} bootstrap=${row.methods.slice(1).map(x => x.rejectionRate.toFixed(3)).join("/")}`);
}

const result = {
  title: "Exploratory multiway bootstrap calibration for the H2b censored-AFT influence array",
  sourceMethod: "Menzel (2021), adapted to the scalar influence array of the censored-normal AFT contrast; this adaptation is exploratory and has no inherited validity guarantee.",
  design: { nParticipants: N, nItems: J, mix: MIX, codingError: CODING_ERROR, tauLevels: TAU_LEVELS, allR1: true, deadlineSeconds: 4 },
  algorithm: {
    influence: "For each participant-item observation, compute n * c' H^{-1} score, where c is the K×A×D contrast and H is the observed information of the 8 cell means plus common log-scale.",
    decomposition: "Project the scalar influence array onto participant and item means; take the remaining cell residual.",
    resampling: "Resample row and column projections independently, and draw residual cells at resampled row/column indices multiplied by independent Mammen two-point wild weights; apply a finite-sample kappa selector to estimated row/column variance components.",
    interval: "Both a basic percentile interval and a pivotal interval using the bootstrap score-array variance estimator are reported.",
    kappas: KAPPAS,
    caveats: [
      "Menzel (2021) Supplement §C.2 covers nonlinear Z-estimators in general; it does not provide an AFT-specific or finite-sample guarantee for this implementation.",
      "For one fixed contrast, scalarization follows from first-order linearization; this version does not preserve the K×D item strata or condition on the quota-balanced A assignment.",
      "Finite kappa values are exploratory choices, not the asymptotic sequences in the source paper.",
      "Only one participant/item size and balanced item mix are included; this is a method prototype, not a preregistration-ready procedure."
    ]
  },
  raw: rowsOut
};
fs.writeFileSync(OUTPUT, JSON.stringify(result, null, 2) + "\n");
console.log(`Wrote ${OUTPUT}`);
