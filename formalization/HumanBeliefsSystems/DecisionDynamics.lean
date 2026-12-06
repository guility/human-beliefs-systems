module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
  A small probabilistic consequence of the manuscript's deferral softmax.
  The aggregate exponentiated utility of object-level actions is represented by
  its log and held fixed while cost or time pressure varies. These theorems
  check a conditional mathematical implication; they do not constrain fitted
  coefficients or establish the psychological hypothesis H3b.
-/

namespace HumanBeliefsSystems

/-! ## Candidate belief-to-action input -/

/--
The support contribution to one candidate action in the binary H2b task.
`mapsTo` is the pre-specified single action associated with each belief node.
The finite sum is the proposed interface between the belief graph and an
accumulator process; it is not part of the standard LCA specification.
-/
def beliefSupportForAction {ι : Type*} (beliefs : Finset ι) (action : Nat)
    (mapsTo : ι → Nat) (endorsement activation : ι → ℝ) : ℝ :=
  ∑ i ∈ beliefs, if mapsTo i = action then endorsement i * activation i else 0

/-- A pre-cue action bias plus the support mapped to that action. -/
def candidateActionInput {ι : Type*} (beliefs : Finset ι) (action : Nat)
    (mapsTo : ι → Nat) (endorsement activation : ι → ℝ) (baseline : ℝ) : ℝ :=
  baseline + beliefSupportForAction beliefs action mapsTo endorsement activation

/-!
## Consequence of the v2 singleton action mapping

In the current fictional-task draft, each position maps to exactly one of two
actions. This small model makes explicit that the mapping itself changes the
accumulator inputs, even when both belief supports and both baselines are equal.
-/

/-- Input to one of two actions from two belief positions with singleton routes. -/
def twoPositionActionInput (baseline support₀ support₁ : ℝ)
    (route : Fin 2 → Fin 2) (action : Fin 2) : ℝ :=
  baseline
    + (if route 0 = action then support₀ else 0)
    + (if route 1 = action then support₁ else 0)

/-- The two positions support different alternatives. -/
def splitRoute (position : Fin 2) : Fin 2 := position

/-- Both positions support the first alternative. -/
def commonFirstRoute (_position : Fin 2) : Fin 2 := 0

/-- With equal baselines and supports, split routes give equal alternative inputs. -/
theorem split_routes_equal_inputs (baseline support : ℝ) :
    twoPositionActionInput baseline support support splitRoute 0 =
      twoPositionActionInput baseline support support splitRoute 1 := by
  simp [twoPositionActionInput, splitRoute]

/-- With equal baselines and supports, a shared route creates a `2 * support` input margin. -/
theorem common_route_input_margin (baseline support : ℝ) :
    twoPositionActionInput baseline support support commonFirstRoute 0 -
      twoPositionActionInput baseline support support commonFirstRoute 1 =
        2 * support := by
  simp [twoPositionActionInput, commonFirstRoute]
  ring

theorem belief_support_for_action_nonneg {ι : Type*} (beliefs : Finset ι)
    (action : Nat) (mapsTo : ι → Nat) (endorsement activation : ι → ℝ)
    (hEndorsement : ∀ i ∈ beliefs, 0 ≤ endorsement i)
    (hActivation : ∀ i ∈ beliefs, 0 ≤ activation i) :
    0 ≤ beliefSupportForAction beliefs action mapsTo endorsement activation := by
  unfold beliefSupportForAction
  apply Finset.sum_nonneg
  intro i hi
  by_cases hMap : mapsTo i = action
  · simpa [hMap] using mul_nonneg (hEndorsement i hi) (hActivation i hi)
  · simp [hMap]

theorem belief_support_for_action_mono_endorsement {ι : Type*} (beliefs : Finset ι)
    (action : Nat) (mapsTo : ι → Nat) (endorsement₁ endorsement₂ activation : ι → ℝ)
    (hEndorsement : ∀ i ∈ beliefs, endorsement₁ i ≤ endorsement₂ i)
    (hActivation : ∀ i ∈ beliefs, 0 ≤ activation i) :
    beliefSupportForAction beliefs action mapsTo endorsement₁ activation ≤
      beliefSupportForAction beliefs action mapsTo endorsement₂ activation := by
  unfold beliefSupportForAction
  apply Finset.sum_le_sum
  intro i hi
  by_cases hMap : mapsTo i = action
  · simpa [hMap] using
      mul_le_mul_of_nonneg_right (hEndorsement i hi) (hActivation i hi)
  · simp [hMap]

theorem belief_support_for_action_mono_activation {ι : Type*} (beliefs : Finset ι)
    (action : Nat) (mapsTo : ι → Nat) (endorsement activation₁ activation₂ : ι → ℝ)
    (hEndorsement : ∀ i ∈ beliefs, 0 ≤ endorsement i)
    (hActivation : ∀ i ∈ beliefs, activation₁ i ≤ activation₂ i) :
    beliefSupportForAction beliefs action mapsTo endorsement activation₁ ≤
      beliefSupportForAction beliefs action mapsTo endorsement activation₂ := by
  unfold beliefSupportForAction
  apply Finset.sum_le_sum
  intro i hi
  by_cases hMap : mapsTo i = action
  · simpa [hMap] using
      mul_le_mul_of_nonneg_left (hActivation i hi) (hEndorsement i hi)
  · simp [hMap]

theorem belief_support_for_action_zero_if_unmapped {ι : Type*}
    (beliefs : Finset ι) (action : Nat) (mapsTo : ι → Nat)
    (endorsement activation : ι → ℝ)
    (hUnmapped : ∀ i ∈ beliefs, mapsTo i ≠ action) :
    beliefSupportForAction beliefs action mapsTo endorsement activation = 0 := by
  unfold beliefSupportForAction
  apply Finset.sum_eq_zero
  intro i hi
  simp [hUnmapped i hi]

theorem candidate_action_input_ge_baseline {ι : Type*} (beliefs : Finset ι)
    (action : Nat) (mapsTo : ι → Nat) (endorsement activation : ι → ℝ)
    (baseline : ℝ)
    (hEndorsement : ∀ i ∈ beliefs, 0 ≤ endorsement i)
    (hActivation : ∀ i ∈ beliefs, 0 ≤ activation i) :
    baseline ≤ candidateActionInput beliefs action mapsTo endorsement activation baseline := by
  unfold candidateActionInput
  exact le_add_of_nonneg_right
    (belief_support_for_action_nonneg beliefs action mapsTo endorsement activation
      hEndorsement hActivation)

theorem sigmoid_sub_eq_binary_softmax (logit logActionMass : ℝ) :
    Real.sigmoid (logit - logActionMass) =
      Real.exp logit / (Real.exp logit + Real.exp logActionMass) := by
  rw [Real.sigmoid_def, show -(logit - logActionMass) = logActionMass - logit by ring,
    Real.exp_sub]
  field_simp [Real.exp_ne_zero]

theorem sigmoid_sub_log_eq_binary_softmax (logit actionMass : ℝ)
    (hActionMass : 0 < actionMass) :
    Real.sigmoid (logit - Real.log actionMass) =
      Real.exp logit / (Real.exp logit + actionMass) := by
  rw [sigmoid_sub_eq_binary_softmax, Real.exp_log hActionMass]

/-- Softmax probability of deferral, written as a sigmoid of the log odds.
`logActionMass` is the log of the summed exponentiated utilities of the
object-level actions and is fixed as deferral cost and pressure vary. -/
noncomputable def softmaxDeferralProbability
    (base betaCost betaPressure cost pressure temperature logActionMass : ℝ) : ℝ :=
  Real.sigmoid
    ((base + betaCost * cost + betaPressure * pressure) / temperature - logActionMass)

/-- Normalize time remaining to a deadline so that shorter reserves mean higher pressure. -/
noncomputable def normalizedDeadlinePressure (minimum maximum remainingTime : ℝ) : ℝ :=
  (maximum - remainingTime) / (maximum - minimum)

theorem normalized_deadline_pressure_bounds
    (minimum maximum remainingTime : ℝ)
    (hBounds : minimum < maximum)
    (hRemainingLower : minimum ≤ remainingTime)
    (hRemainingUpper : remainingTime ≤ maximum) :
    0 ≤ normalizedDeadlinePressure minimum maximum remainingTime ∧
      normalizedDeadlinePressure minimum maximum remainingTime ≤ 1 := by
  have hDenominator : 0 < maximum - minimum := sub_pos.mpr hBounds
  have hNumeratorLower : 0 ≤ maximum - remainingTime := by linarith
  have hNumeratorUpper : maximum - remainingTime ≤ maximum - minimum := by linarith
  constructor
  · unfold normalizedDeadlinePressure
    exact div_nonneg hNumeratorLower (le_of_lt hDenominator)
  · unfold normalizedDeadlinePressure
    have h := div_le_div_of_nonneg_right hNumeratorUpper (le_of_lt hDenominator)
    have hOne : (maximum - minimum) / (maximum - minimum) = 1 :=
      div_self (ne_of_gt hDenominator)
    rw [hOne] at h
    exact h

theorem normalized_deadline_pressure_antitone
    (minimum maximum remaining₁ remaining₂ : ℝ)
    (hBounds : minimum < maximum)
    (hRemaining : remaining₁ ≤ remaining₂) :
    normalizedDeadlinePressure minimum maximum remaining₂ ≤
      normalizedDeadlinePressure minimum maximum remaining₁ := by
  unfold normalizedDeadlinePressure
  have hNumerator : maximum - remaining₂ ≤ maximum - remaining₁ := by linarith
  exact div_le_div_of_nonneg_right hNumerator
    (le_of_lt (sub_pos.mpr hBounds))

/--
An exact threshold condition for a deferral probability under the binary
softmax parameterization. This is an algebraic property of the model, not an
empirical claim about how often people defer.
-/
theorem softmax_deferral_above_threshold_iff
    (base betaCost betaPressure cost pressure temperature logActionMass rho : ℝ)
    (hTemperature : 0 < temperature)
    (hRhoPos : 0 < rho)
    (hRhoLtOne : rho < 1) :
    softmaxDeferralProbability base betaCost betaPressure cost pressure temperature
        logActionMass > rho ↔
      base + betaCost * cost + betaPressure * pressure - temperature * logActionMass >
        temperature * Real.log (rho / (1 - rho)) := by
  have hRatio : 0 < rho / (1 - rho) :=
    div_pos hRhoPos (sub_pos.mpr hRhoLtOne)
  have hSigmoid : Real.sigmoid (Real.log (rho / (1 - rho))) = rho := by
    rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log hRatio]
    field_simp
    ring
  have hScale :
      temperature * ((base + betaCost * cost + betaPressure * pressure) / temperature -
          logActionMass) =
        base + betaCost * cost + betaPressure * pressure - temperature * logActionMass := by
    field_simp [ne_of_gt hTemperature]
  unfold softmaxDeferralProbability
  constructor
  · intro h
    have hSigmoidLt :
        Real.sigmoid (Real.log (rho / (1 - rho))) <
          Real.sigmoid ((base + betaCost * cost + betaPressure * pressure) / temperature -
            logActionMass) := by
      rw [hSigmoid]
      exact h
    have hLogitLt := Real.sigmoid_lt_iff.mp hSigmoidLt
    have hScaled := mul_lt_mul_of_pos_left hLogitLt hTemperature
    rw [hScale] at hScaled
    exact hScaled
  · intro h
    have hScaled :
        temperature * Real.log (rho / (1 - rho)) <
          temperature * ((base + betaCost * cost + betaPressure * pressure) / temperature -
            logActionMass) := by
      rw [hScale]
      exact h
    have hLogitLt := (mul_lt_mul_iff_of_pos_left hTemperature).mp hScaled
    have hSigmoidLt := Real.sigmoid_lt_iff.mpr hLogitLt
    rw [hSigmoid] at hSigmoidLt
    exact hSigmoidLt

theorem softmax_deferral_nonincreasing_in_cost
    (base betaCost betaPressure cost₁ cost₂ pressure temperature logActionMass : ℝ)
    (hTemperature : 0 < temperature)
    (hBeta : betaCost ≤ 0)
    (hCost : cost₁ ≤ cost₂) :
    softmaxDeferralProbability base betaCost betaPressure cost₂ pressure temperature
        logActionMass ≤
      softmaxDeferralProbability base betaCost betaPressure cost₁ pressure temperature
        logActionMass := by
  have hCostTerm : betaCost * cost₂ ≤ betaCost * cost₁ :=
    mul_le_mul_of_nonpos_left hCost hBeta
  have hNumerator :
      base + betaCost * cost₂ + betaPressure * pressure ≤
        base + betaCost * cost₁ + betaPressure * pressure := by
    linarith
  have hScaled := div_le_div_of_nonneg_right hNumerator (le_of_lt hTemperature)
  change Real.sigmoid
      ((base + betaCost * cost₂ + betaPressure * pressure) / temperature - logActionMass) ≤
    Real.sigmoid
      ((base + betaCost * cost₁ + betaPressure * pressure) / temperature - logActionMass)
  rw [Real.sigmoid_le_iff]
  linarith

theorem softmax_deferral_nonincreasing_in_pressure
    (base betaCost betaPressure cost pressure₁ pressure₂ temperature logActionMass : ℝ)
    (hTemperature : 0 < temperature)
    (hBeta : betaPressure ≤ 0)
    (hPressure : pressure₁ ≤ pressure₂) :
    softmaxDeferralProbability base betaCost betaPressure cost pressure₂ temperature
        logActionMass ≤
      softmaxDeferralProbability base betaCost betaPressure cost pressure₁ temperature
        logActionMass := by
  have hPressureTerm : betaPressure * pressure₂ ≤ betaPressure * pressure₁ :=
    mul_le_mul_of_nonpos_left hPressure hBeta
  have hNumerator :
      base + betaCost * cost + betaPressure * pressure₂ ≤
        base + betaCost * cost + betaPressure * pressure₁ := by
    linarith
  have hScaled := div_le_div_of_nonneg_right hNumerator (le_of_lt hTemperature)
  change Real.sigmoid
      ((base + betaCost * cost + betaPressure * pressure₂) / temperature - logActionMass) ≤
    Real.sigmoid
      ((base + betaCost * cost + betaPressure * pressure₁) / temperature - logActionMass)
  rw [Real.sigmoid_le_iff]
  linarith

/--
If pressure is coded as the inverse of time remaining, a nonpositive pressure
coefficient makes deferral probability nondecreasing in the available reserve.
-/
theorem softmax_deferral_nondecreasing_in_time_reserve
    (base betaCost betaPressure cost minimum maximum remaining₁ remaining₂ temperature
      logActionMass : ℝ)
    (hBounds : minimum < maximum)
    (hTemperature : 0 < temperature)
    (hBeta : betaPressure ≤ 0)
    (hRemaining : remaining₁ ≤ remaining₂) :
    softmaxDeferralProbability base betaCost betaPressure cost
        (normalizedDeadlinePressure minimum maximum remaining₁) temperature logActionMass ≤
      softmaxDeferralProbability base betaCost betaPressure cost
        (normalizedDeadlinePressure minimum maximum remaining₂) temperature logActionMass := by
  exact softmax_deferral_nonincreasing_in_pressure base betaCost betaPressure cost
    (normalizedDeadlinePressure minimum maximum remaining₂)
    (normalizedDeadlinePressure minimum maximum remaining₁) temperature logActionMass
    hTemperature hBeta
    (normalized_deadline_pressure_antitone minimum maximum remaining₁ remaining₂
      hBounds hRemaining)

end HumanBeliefsSystems
