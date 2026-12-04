"use strict";

// Reproducible, non-empirical illustration of p/m/a separation and the choice gate.
// Node: node research/social-cohort-illustration.js

const N = 200;
const STEPS = 12;
const REPORT_STEPS = [0, 2, 3, 12];

const PARAMS = {
  dt: 1,
  lambdaAccessibility: 0.15,
  exposureGain: 0.20,
  lambdaEndorsement: 0,
  endorsementBaselineLogit: 0,
  initialAccessibility: 0.90,
  highCredence: 0.80,
  lowCredence: 0.15,
  activationIntercept: -1.20,
  betaCredence: 2.0,
  betaAccessibility: 1.5,
  betaSocial: 0,
  betaExposureOnCredence: 0,
  sourceTrust: 0.8,
  activationThreshold: 0.60,
  contactWeight: 0.25,
  contactOffsets: [-2, -1, 1, 2],
  sendingOffsets: [-1, 1],
};

function sigmoid(x) {
  return 1 / (1 + Math.exp(-x));
}

function clip01(x) {
  return Math.max(0, Math.min(1, x));
}

function makeAgent(index) {
  // Exact 40/30/30 mixture: co-endorse both incompatible propositions,
  // endorse only proposition 1, or endorse only proposition 2.
  const cell = index % 10;
  const p1 = cell < 7 ? PARAMS.highCredence : PARAMS.lowCredence;
  const p2 = cell < 4 || cell >= 7 ? PARAMS.highCredence : PARAMS.lowCredence;
  return {
    p: [p1, p2],
    m: [PARAMS.initialAccessibility, PARAMS.initialAccessibility],
    a: [0, 0],
  };
}

function activation(p, m) {
  return sigmoid(
    PARAMS.activationIntercept
      + PARAMS.betaCredence * (2 * p - 1)
      + PARAMS.betaAccessibility * (2 * m - 1),
  );
}

function socialSignals(recipient, content, agents, mode) {
  let exposure = 0;
  let weightedPosition = 0;
  let trustedMass = 0;
  for (const offset of PARAMS.contactOffsets) {
    const senderIndex = (recipient + offset + N) % N;
    const weight = PARAMS.contactWeight;
    trustedMass += weight * PARAMS.sourceTrust;
    const sends = PARAMS.sendingOffsets.includes(offset);
    const message = mode === "recurrent-exposure" && sends
      ? (agents[senderIndex].p[content] >= 0.5 ? 1 : -1)
      : 0;
    if (message !== 0) exposure += weight;
    weightedPosition += weight * PARAMS.sourceTrust * message;
  }
  return {
    x: clip01(exposure),
    nu: trustedMass > 0 ? weightedPosition / trustedMass : 0,
  };
}

function simulate(mode) {
  let agents = Array.from({ length: N }, (_, i) => makeAgent(i));
  for (const agent of agents) {
    agent.a = agent.p.map((p, i) => activation(p, agent.m[i]));
  }
  const history = [];

  for (let t = 0; t <= STEPS; t += 1) {
    const coaccept = agents.filter(a => a.p[0] >= 0.6 && a.p[1] >= 0.6).length / N;
    const activePair = agents.filter(a =>
      a.a[0] >= PARAMS.activationThreshold && a.a[1] >= PARAMS.activationThreshold,
    ).length / N;
    const meanP1 = agents.reduce((sum, a) => sum + a.p[0], 0) / N;
    const meanP2 = agents.reduce((sum, a) => sum + a.p[1], 0) / N;
    history.push({
      step: t,
      coaccept,
      meanP1,
      meanP2,
      gateWhenChoiceRequired: activePair,
      gateWhenChoiceOptional: 0,
    });
    if (t === STEPS) break;

    const next = agents.map(a => ({ p: [...a.p], m: [...a.m], a: [...a.a] }));
    for (let recipient = 0; recipient < N; recipient += 1) {
      for (let content = 0; content < 2; content += 1) {
        const { x, nu } = socialSignals(recipient, content, agents, mode);
        next[recipient].m[content] = clip01(
          agents[recipient].m[content] * Math.exp(-PARAMS.lambdaAccessibility * PARAMS.dt)
            + PARAMS.exposureGain * x,
        );
        // λ_E=0, no other evidence, and β_S=β_X=0 isolate accessibility.
        const p = agents[recipient].p[content];
        const z = Math.log(p / (1 - p));
        const zNext = PARAMS.endorsementBaselineLogit
          + Math.exp(-PARAMS.lambdaEndorsement * PARAMS.dt)
            * (z - PARAMS.endorsementBaselineLogit)
          + PARAMS.betaSocial * nu
          + PARAMS.betaExposureOnCredence * x;
        next[recipient].p[content] = sigmoid(zNext);
        next[recipient].a[content] = activation(
          agents[recipient].p[content],
          next[recipient].m[content],
        );
      }
    }
    agents = next;
  }
  return history;
}

const noReinforcement = simulate("no-reinforcement");
const recurrentExposure = simulate("recurrent-exposure");
const rows = REPORT_STEPS.map(step => ({
  step,
  coacceptance: noReinforcement[step].coaccept,
  meanCredenceP1: noReinforcement[step].meanP1,
  meanCredenceP2: noReinforcement[step].meanP2,
  gateR1NoReinforcement: noReinforcement[step].gateWhenChoiceRequired,
  gateR1RecurrentExposure: recurrentExposure[step].gateWhenChoiceRequired,
  gateR0: noReinforcement[step].gateWhenChoiceOptional,
}));

process.stdout.write(`${JSON.stringify({ parameters: PARAMS, rows }, null, 2)}\n`);
