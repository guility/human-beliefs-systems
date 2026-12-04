# H2b: randomized cue assignment versus realized activation

## Scope and manuscript-specific issue

This audit addresses a treatment-definition issue in H2b. The pilot protocol randomizes a context-cue condition: `Z_A=1` presents cues for both positions and `Z_A=0` cues one position, with the cued side counterbalanced. It proposes an observed measure `W` of activation before the target choice; cue assignment does not establish that both contents actually crossed the latent activation threshold defining `A*`. An earlier manuscript draft named the randomized factorial term `K×A×D` and described it as “joint activation.” The current manuscript and protocol now distinguish randomized assignment `Z_A`, latent realized coactivation `A*`, and its observed measure `W`; the primary randomized contrast is `K×Z_A×D`, interpreted as ITT. This resolves the notation issue in the current prose, but not the causal effect of realized activation: cue assignment may affect latency through attention, retrieval, expectancy, or other pathways, and a first-stage effect on `W` does not identify mediation. See [the pilot protocol](h2b-feasibility-pilot-protocol.md), [the current H2b manuscript](../manuscript/dynamic-belief-graph-ru.md), and [the confirmatory design decision](h2b-confirmatory-design-decision.md).

The distinction is causal, not just notational. A separate, blinded, or pre-choice measure can improve measurement independence from the outcome. It remains post-assignment if it is taken after the cue, and it does not turn realized activation into a randomized treatment.

## Recommended notation

Use distinct symbols throughout the protocol, model, analysis plan, and manuscript:

- `Z_A`: randomized cue assignment (`Z_A=1` cues both positions; `Z_A=0` cues one position, with side counterbalanced).
- `A*`: the theoretical realized coactivation state, defined as both underlying activation values crossing the prespecified threshold.
- `W`: the observed continuous activation measure or measures collected after `Z_A` and before the target choice.
- `A_obs`: any thresholded indicator constructed from `W`. State its measurement rule and threshold explicitly.

Keep `K` and `D` as the manuscript’s coded content/action properties. In particular, do not use `A` for both the assigned cue and the achieved coactivation state. “Independent measurement” should mean measured through a separately specified and validated procedure, preferably blind to outcome and collected before the choice; it should not be described as statistically independent of assignment or of causes of the outcome.

## What randomization identifies

Let `Y=log(T/T_ref)` be the specified choice-latency outcome, with an appropriate plan for timeouts. If `Z_A` is randomized within the relevant stimulus or `K×D` strata, and randomized trials are retained under the outcome/censoring plan, randomization identifies the intention-to-treat (ITT) effect of assignment to the cue condition. It also identifies the effect of `Z_A` on the measured activation distribution, such as the mean shift in `W` or the change in `P(A_obs=1)`. These are separate causal contrasts:

1. **Outcome ITT:** the difference in mean `Y` under assignment to `Z_A=1` versus `Z_A=0`.
2. **Activation first stage / manipulation check:** the difference in `W` (or the probability of `A_obs=1`) under `Z_A=1` versus `Z_A=0`.

Randomization does not, by itself, identify the causal effect of `A*` or `A_obs` on `Y`. The cue is an intervention on the cue package. If it changes attention, retrieval, comprehension, expectancy, or another process in addition to activation, its ITT includes those routes. A successful first stage establishes that assignment changed the measured activation outcome; it does not establish that the latency effect was caused by activation.

For the current fixed-bank H2b design, define `μ^{Z_A}_{kzd} = E[Y(z_A) | K=k, D=d]` over the prespecified participant/stimulus target. The defensible primary factorial contrast is `τ_{K,Z_A,D}`, the difference in the `Z_A×D` interaction between the `K=1` and `K=0` strata:

```text
τ_{K,Z_A,D} = (μ^{Z_A}_{111} − μ^{Z_A}_{110} − μ^{Z_A}_{101} + μ^{Z_A}_{100})
       − (μ^{Z_A}_{011} − μ^{Z_A}_{010} − μ^{Z_A}_{001} + μ^{Z_A}_{000})
```

Here the cell indices are `(k,z_A,d)`. This is a causal contrast of the randomized cue assignment across the coded `K×D` strata, provided cue assignment is randomized and supported within those strata. Since `K` and `D` are properties of the content/action mapping in the current design, the contrast does not make `K` or `D` causal interventions. It is also not the causal effect of realized coactivation.

## Why conditioning on realized activation changes the estimand

`W` and `A_obs` are measured after assignment. Assignment may affect them, and unmeasured participant/trial factors may affect both realized activation and latency. Consequently, comparing outcomes only among trials with `A_obs=1`, adding `A_obs` as an ordinary adjustment covariate, or interpreting an `A_obs×K×D` coefficient as randomized can break the balance created by `Z_A`. Conditioning can induce post-treatment selection/collider bias and generally changes the target from the assignment effect to an observational conditional contrast. A threshold chosen on an independent pilot avoids choosing the cut point from the target latency data, but it does not remove post-treatment status, mediator-outcome confounding, or classification error.

Thresholding also discards activation magnitude and makes the result depend on the cut point and the reliability of `W`. Retain the continuous activation measure for the manipulation check, report the prespecified thresholded rate as a secondary operational check if useful, and report uncertainty/measurement reliability. Do not exclude trials or participants for failing the post-cue activation threshold in the primary ITT analysis. If activation is unmeasured for some assigned trials, report that missingness and avoid complete-case selection unless its assumptions and estimand are explicitly defended.

## Defensible estimands and wording

**Recommended confirmatory target:** make the primary H2b `K×Z_A×D` contrast on log latency, described as the effect of assignment to the joint-cue condition versus the one-cue condition across the coded `K×D` strata. Preserve the current target population, fixed-bank weights, and censoring definition. Report the randomized first-stage effect of `Z_A` on the continuous activation measure (and, if prespecified, on `A_obs`) separately.

**Mechanism language:** if `Z_A` shifts `W` in the expected direction and the latency pattern is observed, say that the results are “consistent with the proposed coactivation account.” Do not say that randomization shows “the causal effect of realized coactivation” or that activation mediated the cue effect unless a mediation estimand and its identifying assumptions are specified and defended.

**Associational secondary analysis:** an outcome association with measured `W` or `A_obs` may be reported as such, preferably with measurement error and post-treatment limitations stated. It must not replace the randomized primary contrast or be called a causal activation effect.

**If the paper must make a causal claim about realized activation:** randomize a well-defined intervention that sets activation with sufficiently clear treatment versions, or propose a separate causal mediation/IV design. Mediation analysis needs assumptions beyond randomization of `Z_A`, including control of mediator–outcome confounding and a defensible intervention/measurement interpretation for the mediator. Treating `Z_A` as an instrument for `A*` requires relevance, exclusion, monotonicity, and other IV assumptions; the exclusion restriction is especially nontrivial here because a context cue could affect choice latency through pathways other than realized coactivation. Under the standard binary noncompliance setup, an IV estimand is generally a local effect for compliers under those assumptions, not an average effect for everyone. Principal-stratum effects based on activation under both assignments are another possible target, but observed `A_obs` groups are not those strata and identification needs additional assumptions.

## Implementation status and remaining work

- **Implemented in the current prose:** the manuscript, pilot protocol, and decision note use `Z_A` for cue assignment, `A*` for latent coactivation, and `W` for its observed measure. The primary factorial term is `K×Z_A×D` and is described as an ITT contrast; measured `W` is not treated as a randomized cause.
- **Still open in the measurement design:** validate a pre-choice activation measure and the first stage `Z_A→W`, distinguish `W` from memory accessibility `m` and endorsement `p`, and quantify reliability and missingness in pilot data. A separately collected calibration probe and a measure on every target trial have different estimands and possible reactivity.
- **Still open in the recovery generator:** the current model-comparison simulation uses `conflictTrue` as a precomputed surrogate and does not generate `K`, `Z_A`, realized `a_i`, `A*`, singleton action mapping `D`, and `R` separately. It must be replaced or extended before the ITT estimator and process comparison can be calibrated on the actual bank schedule.
- **Interpretation rule:** retain trials by randomized assignment in the primary ITT analysis, including trials with low or missing post-cue activation; handle timeouts under the prespecified censored-outcome estimand. Treat `W` or `A_obs` outcome associations as secondary and associational unless a separate mediation/IV estimand and its assumptions are justified.
- **Stimulus candidate:** the [visual cue-presentation prototype](h2b-cue-presentation-prototype.md) keeps both contents visible while distributing two neutral markers across both positions or concentrating them on one. It remains a feasibility candidate: spatial attention may affect latency through paths other than belief activation.

## Primary methodological sources

- Montgomery, J. M., Nyhan, B., & Torres, M. (2018). “How Conditioning on Posttreatment Variables Can Ruin Your Experiment and What to Do about It.” *American Journal of Political Science, 62*(3), 760–775. The authors show that adjusting for, excluding, or subsetting on variables affected by assignment can bias randomized treatment effect estimates. [DOI](https://doi.org/10.1111/ajps.12357).
- Rosenbaum, P. R. (1984). “The Consequences of Adjustment for a Concomitant Variable that Has Been Affected by the Treatment.” *Journal of the Royal Statistical Society: Series A, 147*(5), 656–666. The analysis shows that adjustment for a treatment-affected covariate can contribute bias even in randomized experiments. [DOI](https://doi.org/10.2307/2981697).
- Angrist, J. D., Imbens, G. W., & Rubin, D. B. (1996). “Identification of Causal Effects Using Instrumental Variables.” *Journal of the American Statistical Association, 91*(434), 444–455. Randomized assignment with imperfect treatment receipt identifies an ITT contrast; a causal effect of received treatment needs additional IV assumptions, and the standard estimand is local to compliers. [DOI](https://doi.org/10.1080/01621459.1996.10476902).
- Frangakis, C. E., & Rubin, D. B. (2002). “Principal Stratification in Causal Inference.” *Biometrics, 58*(1), 21–29. Principal strata are defined by joint potential values of the post-treatment variable under each assignment, not by the observed post-treatment value. [DOI](https://doi.org/10.1111/j.0006-341X.2002.00021.x).
- Imai, K., Keele, L., & Tingley, D. (2010). “A General Approach to Causal Mediation Analysis.” *Psychological Methods, 15*(4), 309–334. Causal mediation requires an explicit estimand and identification assumptions; randomizing the treatment does not randomize the mediator. [DOI](https://doi.org/10.1037/a0020761).
- Hernán, M. A., & Robins, J. M. *Causal Inference: What If*. The authors distinguish the causal effect of assignment from the effect of treatment received and discuss the assumptions required for per-protocol and instrumental-variable effects. [Author-hosted book PDF](https://www.hsph.harvard.edu/miguel-hernan/wp-content/uploads/sites/1268/2024/04/hernanrobins_WhatIf_26apr24.pdf).
