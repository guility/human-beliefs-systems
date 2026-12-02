// Paired comparison of 199 vs 999 bootstrap draws on identical outer datasets.
// Usage: node research/h2b-kad-pigeonhole-bootstrap-compare.js
const fs = require("node:fs");
const path = require("node:path");

const read = name => JSON.parse(fs.readFileSync(path.join(__dirname, name), "utf8"));
const lowerBudget = read("h2b-kad-pigeonhole-bootstrap-results-n320-j64-r50-b199.json");
const higherBudget = read("h2b-kad-pigeonhole-bootstrap-results-n320-j64-r50-b999.json");

function wilson(successes, n, z = 1.959963984540054) {
  if (n === 0) return [null, null];
  const p = successes / n;
  const z2 = z * z;
  const denominator = 1 + z2 / n;
  const center = (p + z2 / (2 * n)) / denominator;
  const radius = z * Math.sqrt(p * (1 - p) / n + z2 / (4 * n * n)) / denominator;
  return [Math.max(0, center - radius), Math.min(1, center + radius)];
}

function mean(values) {
  return values.reduce((sum, value) => sum + value, 0) / values.length;
}

if (lowerBudget.design.nParticipants !== higherBudget.design.nParticipants ||
    lowerBudget.design.nItems !== higherBudget.design.nItems) {
  throw new Error("The two files must use the same participant and item design");
}

const pairedResults = lowerBudget.raw.map(lower => {
  const higher = higherBudget.raw.find(row => row.tau === lower.tau);
  if (!higher) throw new Error("Missing matching tau level: " + lower.tau);
  const x = lower.replicateResults;
  const y = higher.replicateResults;
  if (x.length !== y.length) throw new Error("Paired files have different outer replication counts");
  for (let i = 0; i < x.length; i++) {
    if (x[i].seed !== y[i].seed) throw new Error("Outer seed mismatch at tau " + lower.tau + ", replication " + i);
    if (x[i].failed || y[i].failed) throw new Error("A failed outer fit prevents paired comparison");
  }
  const lowerReject = x.filter(row => row.interval.rejectsZero).length;
  const higherReject = y.filter(row => row.interval.rejectsZero).length;
  const endpointDiffs = y.map((row, i) => ({
    low: Math.abs(row.interval.low - x[i].interval.low),
    high: Math.abs(row.interval.high - x[i].interval.high)
  }));
  const estimateDifferences = y.map((row, i) => Math.abs(row.estimate - x[i].estimate));
  const rejectedOnlyAt199 = x.filter((row, i) => row.interval.rejectsZero && !y[i].interval.rejectsZero).length;
  const rejectedOnlyAt999 = x.filter((row, i) => !row.interval.rejectsZero && y[i].interval.rejectsZero).length;
  return {
    tau: lower.tau,
    outerReplications: x.length,
    rejection199: lowerReject / x.length,
    rejection199Wilson95: wilson(lowerReject, x.length),
    rejection999: higherReject / y.length,
    rejection999Wilson95: wilson(higherReject, y.length),
    coverage199: x.filter(row => row.interval.coversTruth).length / x.length,
    coverage999: y.filter(row => row.interval.coversTruth).length / y.length,
    meanWidth199: mean(x.map(row => row.interval.width)),
    meanWidth999: mean(y.map(row => row.interval.width)),
    meanAbsoluteLowerEndpointChange: mean(endpointDiffs.map(row => row.low)),
    meanAbsoluteUpperEndpointChange: mean(endpointDiffs.map(row => row.high)),
    rejectedOnlyAt199,
    rejectedOnlyAt999,
    maxAbsolutePointEstimateDifference: Math.max(...estimateDifferences)
  };
});

process.stdout.write(JSON.stringify({
  design: lowerBudget.design,
  comparison: "Same outer seeds; first 199 bootstrap draws are nested in the 999-draw run.",
  results: pairedResults
}, null, 2) + "\n");
