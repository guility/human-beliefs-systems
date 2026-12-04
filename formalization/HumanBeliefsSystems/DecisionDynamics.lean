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

end HumanBeliefsSystems
