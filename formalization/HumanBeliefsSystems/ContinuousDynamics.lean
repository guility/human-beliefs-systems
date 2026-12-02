module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Topology.MetricSpace.Contracting

/-!
  Continuous mathematical companion to the finite executable specification.
  It formalizes a single-node exponential accessibility threshold time and a
  sufficient contraction condition for fixed-offset logistic graph activation.
  These are conditional properties of the equations, not validation of the
  psychological interpretation or fitted parameters.
-/

namespace HumanBeliefsSystems

open Filter
open scoped Topology

theorem sigmoid_lipschitz_quarter :
    LipschitzWith (1 / 4 : NNReal) Real.sigmoid := by
  apply lipschitzWith_of_nnNorm_deriv_le differentiable_sigmoid
  intro x
  rw [Real.deriv_sigmoid]
  have hs0 : 0 ≤ Real.sigmoid x := Real.sigmoid_nonneg x
  have hs1 : Real.sigmoid x ≤ 1 := Real.sigmoid_le_one x
  have hp0 : 0 ≤ Real.sigmoid x * (1 - Real.sigmoid x) := by positivity
  have hp1 : Real.sigmoid x * (1 - Real.sigmoid x) ≤ (1 / 4 : ℝ) := by
    nlinarith [sq_nonneg (Real.sigmoid x - 1 / 2)]
  rw [Real.nnNorm_of_nonneg hp0]
  apply NNReal.coe_le_coe.mp
  simpa using hp1

noncomputable def continuousActivationOperator {n : ℕ}
    (offset : Fin n → ℝ) (weight : Fin n → Fin n → ℝ) :
    (Fin n → ℝ) → (Fin n → ℝ) :=
  fun activation i => Real.sigmoid
    (offset i + ∑ j, weight j i * activation j)

theorem continuousActivationOperator_lipschitz
    {n : ℕ} (offset : Fin n → ℝ) (weight : Fin n → Fin n → ℝ)
    (rowBound : ℝ) (hBoundNonneg : 0 ≤ rowBound)
    (hRows : ∀ i, ∑ j, |weight j i| ≤ rowBound) :
    LipschitzWith (Real.toNNReal (rowBound / 4))
      (continuousActivationOperator offset weight) := by
  have hBound : 0 ≤ rowBound / 4 := by positivity
  have hCoeff :
      ((Real.toNNReal (rowBound / 4) : NNReal) : ℝ) = rowBound / 4 :=
    Real.coe_toNNReal _ hBound
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [dist_eq_norm, dist_eq_norm]
  rw [hCoeff]
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hBound (norm_nonneg (a - b)))]
  intro i
  have hArg :
      dist (offset i + ∑ j, weight j i * a j)
        (offset i + ∑ j, weight j i * b j) ≤ rowBound * dist a b := by
    rw [dist_eq_norm]
    have hIdentity :
        (offset i + ∑ j, weight j i * a j) -
            (offset i + ∑ j, weight j i * b j) =
          ∑ j, weight j i * (a j - b j) := by
      simp only [add_sub_add_left_eq_sub]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hIdentity]
    calc
      ‖∑ j, weight j i * (a j - b j)‖ ≤
          ∑ j, ‖weight j i * (a j - b j)‖ := norm_sum_le _ _
      _ = ∑ j, |weight j i| * ‖a j - b j‖ := by
        simp [norm_mul, Real.norm_eq_abs]
      _ ≤ ∑ j, |weight j i| * ‖a - b‖ := by
        apply Finset.sum_le_sum
        intro j _
        have hCoordinate : ‖(a - b) j‖ ≤ ‖a - b‖ := norm_le_pi_norm (a - b) j
        simpa only [Pi.sub_apply] using
          mul_le_mul_of_nonneg_left hCoordinate (abs_nonneg (weight j i))
      _ ≤ rowBound * dist a b := by
        rw [dist_eq_norm]
        calc
          (∑ j, |weight j i| * ‖a - b‖) =
              (∑ j, |weight j i|) * ‖a - b‖ := by rw [Finset.sum_mul]
          _ ≤ rowBound * ‖a - b‖ :=
            mul_le_mul_of_nonneg_right (hRows i) (norm_nonneg _)
  have hSigmoid := sigmoid_lipschitz_quarter.dist_le_mul
    (offset i + ∑ j, weight j i * a j)
    (offset i + ∑ j, weight j i * b j)
  have hComponent :
      dist
        (continuousActivationOperator offset weight a i)
        (continuousActivationOperator offset weight b i) ≤
          (rowBound / 4) * dist a b := by
    calc
      _ ≤ (1 / 4 : NNReal) *
          dist (offset i + ∑ j, weight j i * a j)
            (offset i + ∑ j, weight j i * b j) := hSigmoid
      _ ≤ (1 / 4 : ℝ) * (rowBound * dist a b) := by
        rw [NNReal.coe_div, NNReal.coe_ofNat]
        exact mul_le_mul_of_nonneg_left hArg (by norm_num)
      _ = (rowBound / 4) * dist a b := by ring
  simpa only [dist_eq_norm, Pi.sub_apply] using hComponent

theorem continuousActivationOperator_has_unique_attractor
    {n : ℕ} (offset : Fin n → ℝ) (weight : Fin n → Fin n → ℝ)
    (rowBound : ℝ) (hBoundNonneg : 0 ≤ rowBound)
    (hRows : ∀ i, ∑ j, |weight j i| ≤ rowBound)
    (hContractive : rowBound < 4) (initial : Fin n → ℝ) :
    ∃ fixedPoint,
      Function.IsFixedPt (continuousActivationOperator offset weight) fixedPoint ∧
      Filter.Tendsto
        (fun steps => (continuousActivationOperator offset weight)^[steps] initial)
        Filter.atTop (𝓝 fixedPoint) ∧
      ∀ other,
        Function.IsFixedPt (continuousActivationOperator offset weight) other →
          other = fixedPoint := by
  let contractionFactor : NNReal := Real.toNNReal (rowBound / 4)
  have hFactor : contractionFactor < 1 := by
    apply NNReal.coe_lt_coe.mp
    rw [Real.coe_toNNReal _ (by positivity)]
    apply (div_lt_iff₀ (by norm_num : 0 < (4 : ℝ))).2
    simpa using hContractive
  have hLipschitz : LipschitzWith contractionFactor
      (continuousActivationOperator offset weight) := by
    simpa [contractionFactor] using
      continuousActivationOperator_lipschitz offset weight rowBound hBoundNonneg hRows
  let hContracting : ContractingWith contractionFactor
      (continuousActivationOperator offset weight) := ⟨hFactor, hLipschitz⟩
  refine ⟨hContracting.fixedPoint _, hContracting.fixedPoint_isFixedPt, ?_, ?_⟩
  · exact hContracting.tendsto_iterate_fixedPoint initial
  · intro other hOther
    exact hContracting.fixedPoint_unique hOther

noncomputable def thresholdLogit (threshold : ℝ) : ℝ :=
  Real.log (threshold / (1 - threshold))

noncomputable def criticalAccessibility
    (threshold offset memoryGain : ℝ) : ℝ :=
  (thresholdLogit threshold - offset + memoryGain) / (2 * memoryGain)

theorem sigmoid_logit_eq_threshold
    (threshold : ℝ) (hThresholdPos : 0 < threshold)
    (hThresholdLtOne : threshold < 1) :
    Real.sigmoid (thresholdLogit threshold) = threshold := by
  rw [thresholdLogit, Real.sigmoid, Real.exp_neg,
    Real.exp_log (div_pos hThresholdPos (sub_pos.mpr hThresholdLtOne))]
  field_simp
  ring

theorem sigmoid_above_threshold_iff_logit
    (threshold x : ℝ) (hThresholdPos : 0 < threshold)
    (hThresholdLtOne : threshold < 1) :
    threshold ≤ Real.sigmoid x ↔ thresholdLogit threshold ≤ x := by
  have hLogit := sigmoid_logit_eq_threshold threshold hThresholdPos hThresholdLtOne
  nth_rw 1 [← hLogit]
  rw [Real.sigmoid_le_iff]

theorem activation_above_threshold_iff_critical_accessibility
    (threshold offset memoryGain accessibility : ℝ)
    (hMemoryGain : 0 < memoryGain)
    (hThresholdPos : 0 < threshold) (hThresholdLtOne : threshold < 1) :
    threshold ≤
      Real.sigmoid (offset + memoryGain * (2 * accessibility - 1)) ↔
      criticalAccessibility threshold offset memoryGain ≤ accessibility := by
  rw [sigmoid_above_threshold_iff_logit threshold _ hThresholdPos hThresholdLtOne]
  unfold criticalAccessibility thresholdLogit
  have hDenom : 0 < 2 * memoryGain := by positivity
  have hIff :
      (Real.log (threshold / (1 - threshold)) - offset + memoryGain) /
          (2 * memoryGain) ≤ accessibility ↔
        Real.log (threshold / (1 - threshold)) ≤
          offset + memoryGain * (2 * accessibility - 1) := by
    constructor
    · intro h
      have hMul := (div_le_iff₀ hDenom).1 h
      nlinarith
    · intro h
      apply (div_le_iff₀ hDenom).2
      nlinarith
  exact hIff.symm

theorem exponential_accessibility_threshold_iff
    (initial critical rate time : ℝ)
    (hInitial : 0 < initial) (hCritical : 0 < critical)
    (hRate : 0 < rate) :
    critical ≤ initial * Real.exp (-rate * time) ↔
      time ≤ Real.log (initial / critical) / rate := by
  have hRatio :
      critical ≤ initial * Real.exp (-rate * time) ↔
        critical / initial ≤ Real.exp (-rate * time) := by
    constructor
    · intro h
      apply (div_le_iff₀ hInitial).2
      simpa [mul_comm] using h
    · intro h
      have h' := (div_le_iff₀ hInitial).1 h
      simpa [mul_comm] using h'
  have hLogRatio :
      Real.log (critical / initial) = -Real.log (initial / critical) := by
    rw [Real.log_div hCritical.ne' hInitial.ne',
      Real.log_div hInitial.ne' hCritical.ne']
    ring
  rw [hRatio, ← Real.exp_log (div_pos hCritical hInitial),
    Real.exp_le_exp, hLogRatio]
  constructor
  · intro h
    rw [le_div_iff₀ hRate]
    nlinarith
  · intro h
    have h' := (le_div_iff₀ hRate).1 h
    nlinarith

theorem temporal_activation_threshold_crossing_time
    (threshold offset memoryGain initial critical rate : ℝ)
    (hMemoryGain : 0 < memoryGain)
    (hThresholdPos : 0 < threshold) (hThresholdLtOne : threshold < 1)
    (hInitial : 0 < initial) (hCriticalPos : 0 < critical)
    (hCriticalLtInitial : critical < initial)
    (hCriticalFormula :
      critical = criticalAccessibility threshold offset memoryGain)
    (hRate : 0 < rate) :
    0 < Real.log (initial / critical) / rate ∧
      ∀ time : ℝ,
        threshold ≤ Real.sigmoid
          (offset + memoryGain *
            (2 * (initial * Real.exp (-rate * time)) - 1)) ↔
          time ≤ Real.log (initial / critical) / rate := by
  constructor
  · apply div_pos
    · apply Real.log_pos
      rw [lt_div_iff₀ hCriticalPos]
      simpa using hCriticalLtInitial
    · exact hRate
  · intro time
    calc
      threshold ≤ Real.sigmoid
          (offset + memoryGain *
            (2 * (initial * Real.exp (-rate * time)) - 1)) ↔
        criticalAccessibility threshold offset memoryGain ≤
          initial * Real.exp (-rate * time) :=
        activation_above_threshold_iff_critical_accessibility
          threshold offset memoryGain (initial * Real.exp (-rate * time))
          hMemoryGain hThresholdPos hThresholdLtOne
      _ ↔ time ≤ Real.log (initial / critical) / rate := by
        rw [← hCriticalFormula]
        exact exponential_accessibility_threshold_iff
          initial critical rate time hInitial hCriticalPos hRate

theorem both_thresholds_until_minimum_iff
    (time crossingI crossingJ : ℝ) :
    (time ≤ crossingI ∧ time ≤ crossingJ) ↔
      time ≤ min crossingI crossingJ := by
  by_cases h : crossingI ≤ crossingJ
  · rw [min_eq_left h]
    constructor
    · exact And.left
    · intro hI
      exact ⟨hI, hI.trans h⟩
  · have hJI : crossingJ ≤ crossingI :=
      (le_total crossingI crossingJ).resolve_left h
    rw [min_eq_right hJI]
    constructor
    · exact And.right
    · intro hJ
      exact ⟨hJ.trans hJI, hJ⟩

theorem paired_activation_window_iff_minimum_time
    (thresholdI offsetI memoryGainI initialI criticalI rateI
      thresholdJ offsetJ memoryGainJ initialJ criticalJ rateJ : ℝ)
    (hMemoryGainI : 0 < memoryGainI)
    (hThresholdPosI : 0 < thresholdI) (hThresholdLtOneI : thresholdI < 1)
    (hInitialI : 0 < initialI) (hCriticalPosI : 0 < criticalI)
    (hCriticalLtInitialI : criticalI < initialI)
    (hCriticalFormulaI :
      criticalI = criticalAccessibility thresholdI offsetI memoryGainI)
    (hRateI : 0 < rateI)
    (hMemoryGainJ : 0 < memoryGainJ)
    (hThresholdPosJ : 0 < thresholdJ) (hThresholdLtOneJ : thresholdJ < 1)
    (hInitialJ : 0 < initialJ) (hCriticalPosJ : 0 < criticalJ)
    (hCriticalLtInitialJ : criticalJ < initialJ)
    (hCriticalFormulaJ :
      criticalJ = criticalAccessibility thresholdJ offsetJ memoryGainJ)
    (hRateJ : 0 < rateJ) :
    ∀ time : ℝ,
      (thresholdI ≤ Real.sigmoid
          (offsetI + memoryGainI *
            (2 * (initialI * Real.exp (-rateI * time)) - 1)) ∧
        thresholdJ ≤ Real.sigmoid
          (offsetJ + memoryGainJ *
            (2 * (initialJ * Real.exp (-rateJ * time)) - 1))) ↔
        time ≤ min (Real.log (initialI / criticalI) / rateI)
          (Real.log (initialJ / criticalJ) / rateJ) := by
  have hI := temporal_activation_threshold_crossing_time
    thresholdI offsetI memoryGainI initialI criticalI rateI
    hMemoryGainI hThresholdPosI hThresholdLtOneI hInitialI
    hCriticalPosI hCriticalLtInitialI hCriticalFormulaI hRateI
  have hJ := temporal_activation_threshold_crossing_time
    thresholdJ offsetJ memoryGainJ initialJ criticalJ rateJ
    hMemoryGainJ hThresholdPosJ hThresholdLtOneJ hInitialJ
    hCriticalPosJ hCriticalLtInitialJ hCriticalFormulaJ hRateJ
  intro time
  rw [hI.2 time, hJ.2 time]
  exact both_thresholds_until_minimum_iff time
    (Real.log (initialI / criticalI) / rateI)
    (Real.log (initialJ / criticalJ) / rateJ)

end HumanBeliefsSystems
