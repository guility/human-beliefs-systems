"use strict";

// Reproduce the retrospective Poscountry share-forecast benchmark.
// Usage:
//   node research/brexit-poscountry-exploratory-benchmark.js <file.sav> <node_modules_dir>
// Tested with @irbisadm/statfmt 0.1.1 and datareader-spss 0.2.1.

const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const assert = require("node:assert/strict");

const [inputPath, moduleDir] = process.argv.slice(2);
if (!inputPath || !moduleDir) {
  console.error("Usage: node <script.js> <file.sav> <node_modules_dir>");
  process.exit(2);
}

const statfmt = require(path.join(moduleDir, "@irbisadm", "statfmt"));
const datareader = require(path.join(moduleDir, "datareader-spss"));
const bytes = fs.readFileSync(inputPath);

async function main() {
  const stat = statfmt.readSav(new Uint8Array(bytes));
  const backing = bytes.buffer.slice(bytes.byteOffset, bytes.byteOffset + bytes.byteLength);
  const parsed = await datareader.readSav(backing);
  const sheet = parsed.sheets[0];

  const statNames = stat.variables.map((v) => v.name);
  const names = sheet.variables.map((v) => v.name);
  assert.deepEqual(names, statNames, "Parser variable names/order differ");
  assert.equal(sheet.rows.length, stat.rows.length, "Parser row counts differ");

  const dateFields = new Set(["starttime", "endtime"]);
  let comparedCells = 0;
  let differingCells = 0;
  for (let row = 0; row < sheet.rows.length; row += 1) {
    for (let col = 0; col < names.length; col += 1) {
      if (dateFields.has(names[col])) continue;
      comparedCells += 1;
      if (sheet.rows[row][col] !== stat.rows[row][col]) differingCells += 1;
    }
  }
  assert.equal(differingCells, 0, "Non-date parser cell values differ");

  const ix = Object.fromEntries(names.map((name, index) => [name, index]));
  for (const name of ["Wave", "ID", "Weight", "Poscountry", "starttime"]) {
    assert.ok(Number.isInteger(ix[name]), `Required variable missing: ${name}`);
  }

  const waves = [...new Set(sheet.rows.map((row) => row[ix.Wave]))].sort((a, b) => a - b);
  assert.deepEqual(waves, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10], "Unexpected wave coverage");

  function dateMillis(value) {
    const millis = value instanceof Date ? value.getTime() : new Date(value).getTime();
    assert.ok(Number.isFinite(millis), "Could not parse interview start date");
    return millis;
  }

  function projectToSimplex(values) {
    const sorted = values.slice().sort((a, b) => b - a);
    let cumulative = 0;
    let theta = 0;
    for (let i = 0; i < sorted.length; i += 1) {
      cumulative += sorted[i];
      const candidate = (cumulative - 1) / (i + 1);
      if (sorted[i] > candidate) theta = candidate;
    }
    const projected = values.map((value) => Math.max(value - theta, 0));
    const total = projected.reduce((sum, value) => sum + value, 0);
    assert.ok(Math.abs(total - 1) < 1e-10, "Simplex projection failed");
    return projected;
  }

  function shareVector(rows, weighted) {
    const totals = Array(6).fill(0);
    let denominator = 0;
    for (const row of rows) {
      const code = row[ix.Poscountry];
      assert.ok(Number.isInteger(code) && code >= 1 && code <= 6, `Unexpected Poscountry code ${code}`);
      const weight = weighted ? row[ix.Weight] : 1;
      assert.ok(Number.isFinite(weight) && weight > 0, "Weight must be positive and finite");
      totals[code - 1] += weight;
      denominator += weight;
    }
    return totals.map((value) => value / denominator);
  }

  const byWave = waves.map((wave) => {
    const rows = sheet.rows.filter((row) => row[ix.Wave] === wave);
    const validRows = rows.filter((row) => {
      const code = row[ix.Poscountry];
      return Number.isInteger(code) && code >= 1 && code <= 6;
    });
    assert.equal(validRows.length, rows.length, `Poscountry coverage differs in wave ${wave}`);

    const weights = validRows.map((row) => row[ix.Weight]);
    assert.ok(weights.every((weight) => Number.isFinite(weight) && weight > 0), `Invalid Weight in wave ${wave}`);
    const sumW = weights.reduce((sum, value) => sum + value, 0);
    const sumW2 = weights.reduce((sum, value) => sum + value * value, 0);
    const times = validRows.map((row) => dateMillis(row[ix.starttime])).sort((a, b) => a - b);
    const medianStart = times[Math.floor(times.length / 2)];

    return {
      wave,
      n: rows.length,
      valid: validRows.length,
      medianStart,
      kishEffectiveN: (sumW * sumW) / sumW2,
      weightedShares: shareVector(validRows, true),
      unweightedShares: shareVector(validRows, false),
    };
  });

  function score(forecast, observed) {
    return forecast.reduce((sum, value, index) => sum + (value - observed[index]) ** 2, 0);
  }

  const origins = [];
  // The first target is wave 3 so both methods use the same two-wave history.
  for (let targetIndex = 2; targetIndex < byWave.length; targetIndex += 1) {
    const previous = byWave[targetIndex - 2];
    const current = byWave[targetIndex - 1];
    const target = byWave[targetIndex];
    const elapsedPreviousDays = (current.medianStart - previous.medianStart) / 86_400_000;
    const elapsedTargetDays = (target.medianStart - current.medianStart) / 86_400_000;
    const ratio = elapsedTargetDays / elapsedPreviousDays;

    const scorePair = (key) => {
      const last = current[key];
      const rawTrend = last.map((value, index) => value + ratio * (value - previous[key][index]));
      const trend = projectToSimplex(rawTrend);
      return {
        carryForward: score(last, target[key]),
        timeAdjustedTrend: score(trend, target[key]),
      };
    };

    origins.push({
      trainThroughWave: current.wave,
      forecastWave: target.wave,
      medianStartDate: new Date(target.medianStart).toISOString().slice(0, 10),
      elapsedPreviousDays,
      elapsedForecastDays: elapsedTargetDays,
      weighted: scorePair("weightedShares"),
      unweightedSensitivity: scorePair("unweightedShares"),
    });
  }

  function summarize(key) {
    const carry = origins.map((origin) => origin[key].carryForward);
    const trend = origins.map((origin) => origin[key].timeAdjustedTrend);
    const differences = trend.map((value, index) => value - carry[index]);
    const mean = (values) => values.reduce((sum, value) => sum + value, 0) / values.length;
    return {
      meanCarryForwardLoss: mean(carry),
      meanTimeAdjustedTrendLoss: mean(trend),
      meanPairedDifferenceTrendMinusCarry: mean(differences),
      trendLowerLossOrigins: differences.filter((value) => value < 0).length,
      carryLowerLossOrigins: differences.filter((value) => value > 0).length,
      ties: differences.filter((value) => value === 0).length,
    };
  }

  const poscountry = sheet.variables.find((variable) => variable.name === "Poscountry");
  console.log(JSON.stringify({
    source: {
      file: path.basename(inputPath),
      bytes: bytes.length,
      sha256: crypto.createHash("sha256").update(bytes).digest("hex").toUpperCase(),
      rows: sheet.rows.length,
      variables: names.length,
      nonDateParserCellsCompared: comparedCells,
      nonDateParserCellDifferences: differingCells,
      poscountryLabel: poscountry.label,
      poscountryCategories: poscountry.valueLabels,
    },
    target: "six-category weighted Poscountry response shares in the next tracker wave",
    origins: origins.length,
    summaries: {
      weightedPrimary: summarize("weighted"),
      unweightedSensitivity: summarize("unweightedSensitivity"),
    },
    waves: byWave.map((wave) => ({
      wave: wave.wave,
      n: wave.n,
      validPoscountry: wave.valid,
      medianStartDate: new Date(wave.medianStart).toISOString(),
      kishEffectiveN: wave.kishEffectiveN,
    })),
    forecastOrigins: origins,
    interpretationBoundary: "Exploratory repeated-cross-section benchmark only; no fixed-cohort, network, causal, population-truth, or individual-prediction claim.",
  }, null, 2));
}

main().catch((error) => {
  console.error(error.stack || error.message || String(error));
  process.exit(1);
});
