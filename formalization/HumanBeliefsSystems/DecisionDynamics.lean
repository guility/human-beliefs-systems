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
