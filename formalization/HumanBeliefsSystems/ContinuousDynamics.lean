module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Topology.MetricSpace.Contracting

/-!
  Continuous and discrete mathematical companions to the finite executable
  specification. The module formalizes a single-node exponential accessibility
  threshold time, a sufficient contraction condition for fixed-offset logistic
  graph activation, and convergence of a sampled graph with geometrically
  decaying memory input under that contraction condition. These are conditional
  properties of the equations, not validation of their psychological
  interpretation or fitted parameters.
-/

namespace HumanBeliefsSystems

open Filter
open scoped Topology

/-! ### Passive endorsement relaxation

This sampled no-input recurrence isolates the candidate relaxation of a latent
endorsement state toward a fixed baseline. Positive exponential decay over a
positive sampling interval gives a retention factor in `(0, 1)`; the theorem
also includes the degenerate immediate-reset boundary `retention = 0`. -/

def endorsementRelaxationTrajectory
    (baseline initial retention : ℝ) : ℕ → ℝ
  | 0 => initial
  | step + 1 => baseline + retention *
      (endorsementRelaxationTrajectory baseline initial retention step - baseline)

theorem endorsementRelaxationTrajectory_closed_form
    (baseline initial retention : ℝ) (step : ℕ) :
    endorsementRelaxationTrajectory baseline initial retention step =
      baseline + retention ^ step * (initial - baseline) := by
  induction step with
  | zero => simp [endorsementRelaxationTrajectory]
  | succ step ih =>
      simp [endorsementRelaxationTrajectory, ih, pow_succ]
      ring

theorem endorsementRelaxationTrajectory_converges_to_baseline
    (baseline initial retention : ℝ)
    (hRetentionNonneg : 0 ≤ retention) (hRetentionLtOne : retention < 1) :
    Tendsto (fun step => endorsementRelaxationTrajectory baseline initial retention step)
      atTop (𝓝 baseline) := by
  have hPower : Tendsto (fun step : ℕ => retention ^ step) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hRetentionNonneg hRetentionLtOne
  have hDeviation : Tendsto
      (fun step : ℕ => retention ^ step * (initial - baseline)) atTop (𝓝 0) := by
    simpa using hPower.mul_const (initial - baseline)
  have hBase : Tendsto (fun _ : ℕ => baseline) atTop (𝓝 baseline) := tendsto_const_nhds
  have hSum := hBase.add hDeviation
  simpa only [endorsementRelaxationTrajectory_closed_form, add_zero] using hSum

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

noncomputable def decayingMemoryActivationStep {n : ℕ}
    (offset : Fin n → ℝ) (weight : Fin n → Fin n → ℝ)
    (memoryGain : ℝ) (initialMemory decayFactor : Fin n → ℝ)
    (step : ℕ) (activation : Fin n → ℝ) : Fin n → ℝ :=
  fun i => Real.sigmoid
    (offset i + ∑ j, weight j i * activation j +
      2 * memoryGain * initialMemory i * decayFactor i ^ step)

noncomputable def decayingMemoryActivationTrajectory {n : ℕ}
    (offset : Fin n → ℝ) (weight : Fin n → Fin n → ℝ)
    (memoryGain : ℝ) (initialMemory decayFactor : Fin n → ℝ)
    (initialActivation : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => initialActivation
  | k + 1 => decayingMemoryActivationStep offset weight memoryGain
      initialMemory decayFactor k
      (decayingMemoryActivationTrajectory offset weight memoryGain
        initialMemory decayFactor initialActivation k)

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

theorem decayingMemoryActivationStep_error_bound
    {n : ℕ} (offset : Fin n → ℝ) (weight : Fin n → Fin n → ℝ)
    (memoryGain maximumMemory sharedDecay : ℝ)
    (initialMemory decayFactor : Fin n → ℝ) (step : ℕ)
    (activation : Fin n → ℝ)
    (hGain : 0 ≤ memoryGain) (hMaximumMemory : 0 ≤ maximumMemory)
    (hInitialMemory : ∀ i, 0 ≤ initialMemory i ∧ initialMemory i ≤ maximumMemory)
    (hSharedDecay : 0 ≤ sharedDecay)
    (hDecayFactor : ∀ i, 0 ≤ decayFactor i ∧ decayFactor i ≤ sharedDecay) :
    dist (decayingMemoryActivationStep offset weight memoryGain initialMemory
        decayFactor step activation)
      (continuousActivationOperator offset weight activation) ≤
        (memoryGain * maximumMemory / 2) * sharedDecay ^ step := by
  have hUpperNonneg : 0 ≤ (memoryGain * maximumMemory / 2) * sharedDecay ^ step := by
    positivity
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hUpperNonneg]
  intro i
  let base := offset i + ∑ j, weight j i * activation j
  let memory := 2 * memoryGain * initialMemory i * decayFactor i ^ step
  have hMemoryNonneg : 0 ≤ memory := by
    dsimp [memory]
    have hDecay : 0 ≤ decayFactor i := (hDecayFactor i).1
    have hInitial : 0 ≤ initialMemory i := (hInitialMemory i).1
    positivity
  have hMemoryBound : memory ≤ 2 * memoryGain * maximumMemory * sharedDecay ^ step := by
    dsimp [memory]
    have hPow := pow_le_pow_left₀ (hDecayFactor i).1 (hDecayFactor i).2 step
    have hInitial := hInitialMemory i
    calc
      2 * memoryGain * initialMemory i * decayFactor i ^ step =
          2 * memoryGain * (initialMemory i * decayFactor i ^ step) := by ring
      _ ≤ 2 * memoryGain * (maximumMemory * decayFactor i ^ step) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hInitial.2 (pow_nonneg (hDecayFactor i).1 step))
          (by positivity)
      _ = 2 * memoryGain * maximumMemory * decayFactor i ^ step := by ring
      _ ≤ 2 * memoryGain * maximumMemory * sharedDecay ^ step :=
        mul_le_mul_of_nonneg_left hPow (by positivity)
  have hSigmoid := sigmoid_lipschitz_quarter.dist_le_mul
    (base + memory) base
  have hOutputBound :
      dist (Real.sigmoid (base + memory)) (Real.sigmoid base) ≤
        (memoryGain * maximumMemory / 2) * sharedDecay ^ step := by
    calc
      dist (Real.sigmoid (base + memory)) (Real.sigmoid base) ≤
          (1 / 4 : ℝ) * dist (base + memory) base := hSigmoid
      _ = (1 / 4 : ℝ) * memory := by
        rw [dist_eq_norm, Real.norm_eq_abs]
        rw [show base + memory - base = memory by ring]
        rw [abs_of_nonneg hMemoryNonneg]
      _ ≤ (1 / 4 : ℝ) * (2 * memoryGain * maximumMemory * sharedDecay ^ step) :=
        mul_le_mul_of_nonneg_left hMemoryBound (by norm_num)
      _ = (memoryGain * maximumMemory / 2) * sharedDecay ^ step := by ring
  simpa [base, decayingMemoryActivationStep, continuousActivationOperator, memory,
    dist_eq_norm, Real.norm_eq_abs, Pi.sub_apply] using
    hOutputBound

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

/- A contracting scalar recurrence with geometrically vanishing forcing
converges to zero. The explicit envelope is `rho^k * delta 0 +
(c / q) * k * q^k`, where `q = max rho r`. -/
theorem tending_zero_of_contracting_geometric_forcing
    (rho c r : ℝ) (hRhoNonneg : 0 ≤ rho) (hRhoLtOne : rho < 1)
    (hCNonneg : 0 ≤ c) (hRPos : 0 < r) (hRLtOne : r < 1)
    (delta : ℕ → ℝ) (hDeltaNonneg : ∀ k, 0 ≤ delta k)
    (hRecurrence : ∀ k, delta (k + 1) ≤ rho * delta k + c * r ^ k) :
    Tendsto delta atTop (𝓝 0) := by
  let q := max rho r
  have hQPos : 0 < q := lt_of_lt_of_le hRPos (le_max_right rho r)
  have hQNonneg : 0 ≤ q := hQPos.le
  have hQLtOne : q < 1 := max_lt hRhoLtOne hRLtOne
  have hRhoLeQ : rho ≤ q := le_max_left rho r
  have hRLeQ : r ≤ q := le_max_right rho r
  let C := c / q
  have hCNonneg' : 0 ≤ C := div_nonneg hCNonneg hQNonneg
  have hCmulQ : C * q = c := by
    dsimp [C]
    field_simp
  have hEnvelope : ∀ k, delta k ≤ rho ^ k * delta 0 + C * (k : ℝ) * q ^ k := by
    intro k
    induction k with
    | zero => simp [C]
    | succ k ih =>
        have hLinear : rho * (C * (k : ℝ) * q ^ k) ≤
            C * (k : ℝ) * q ^ (k + 1) := by
          have hMul := mul_le_mul_of_nonneg_right hRhoLeQ
            (mul_nonneg hCNonneg' (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hQNonneg k)))
          calc
            rho * (C * (k : ℝ) * q ^ k) ≤ q * (C * (k : ℝ) * q ^ k) := by
              simpa [mul_assoc] using hMul
            _ = C * (k : ℝ) * q ^ (k + 1) := by rw [pow_succ]; ring
        have hForcing : c * r ^ k ≤ C * q ^ (k + 1) := by
          calc
            c * r ^ k = C * q * r ^ k := by rw [hCmulQ]
            _ ≤ C * q * q ^ k := by gcongr
            _ = C * q ^ (k + 1) := by rw [pow_succ]; ring
        calc
          delta (k + 1) ≤ rho * delta k + c * r ^ k := hRecurrence k
          _ ≤ rho * (rho ^ k * delta 0 + C * (k : ℝ) * q ^ k) + c * r ^ k := by
            exact add_le_add (mul_le_mul_of_nonneg_left ih hRhoNonneg) le_rfl
          _ ≤ rho ^ (k + 1) * delta 0 +
              (C * (k : ℝ) * q ^ (k + 1) + C * q ^ (k + 1)) := by
            calc
              rho * (rho ^ k * delta 0 + C * (k : ℝ) * q ^ k) + c * r ^ k =
                  rho ^ (k + 1) * delta 0 +
                    (rho * (C * (k : ℝ) * q ^ k) + c * r ^ k) := by
                      rw [pow_succ]
                      ring
              _ ≤ rho ^ (k + 1) * delta 0 +
                  (C * (k : ℝ) * q ^ (k + 1) + C * q ^ (k + 1)) := by
                    exact add_le_add_right (add_le_add hLinear hForcing) _
          _ = rho ^ (k + 1) * delta 0 + C * ((k + 1 : ℕ) : ℝ) * q ^ (k + 1) := by
            push_cast
            ring
  have hRhoPow : Tendsto (fun k : ℕ => rho ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hRhoNonneg hRhoLtOne
  have hRhoTerm : Tendsto (fun k : ℕ => rho ^ k * delta 0) atTop (𝓝 0) :=
    by simpa using hRhoPow.mul_const (delta 0)
  have hQLinear : Tendsto (fun k : ℕ => (k : ℝ) * q ^ k) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one hQNonneg hQLtOne
  have hQTerm : Tendsto (fun k : ℕ => C * (k : ℝ) * q ^ k) atTop (𝓝 0) := by
    simpa [← mul_assoc] using hQLinear.const_mul C
  have hUpper : Tendsto (fun k : ℕ => rho ^ k * delta 0 + C * (k : ℝ) * q ^ k)
      atTop (𝓝 0) := by simpa using hRhoTerm.add hQTerm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
    hDeltaNonneg hEnvelope

/-- A trajectory that follows a contraction up to geometrically decaying
one-step errors converges to that contraction's fixed point. -/
theorem tending_trajectory_to_fixed_point_of_geometric_error
    {α : Type*} [PseudoMetricSpace α] (operator : α → α)
    (rho c r : ℝ) (hRhoNonneg : 0 ≤ rho) (hRhoLtOne : rho < 1)
    (hCNonneg : 0 ≤ c) (hRPos : 0 < r) (hRLtOne : r < 1)
    (hLipschitz : ∀ x y, dist (operator x) (operator y) ≤ rho * dist x y)
    (fixedPoint : α) (hFixedPoint : operator fixedPoint = fixedPoint)
    (trajectory : ℕ → α)
    (hStepError : ∀ k, dist (trajectory (k + 1)) (operator (trajectory k)) ≤ c * r ^ k) :
    Tendsto trajectory atTop (𝓝 fixedPoint) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tending_zero_of_contracting_geometric_forcing rho c r
    hRhoNonneg hRhoLtOne hCNonneg hRPos hRLtOne
    (fun k => dist (trajectory k) fixedPoint)
    (fun _ => dist_nonneg)
  intro k
  have hLip := hLipschitz (trajectory k) fixedPoint
  rw [hFixedPoint] at hLip
  calc
    dist (trajectory (k + 1)) fixedPoint ≤
        dist (trajectory (k + 1)) (operator (trajectory k)) +
          dist (operator (trajectory k)) fixedPoint := dist_triangle _ _ _
    _ ≤ c * r ^ k + rho * dist (trajectory k) fixedPoint :=
      add_le_add (hStepError k) hLip
    _ = rho * dist (trajectory k) fixedPoint + c * r ^ k := by ring

/-- The fixed point of the signed logistic graph remains the limit of a
trajectory whose one-step perturbation decays geometrically. -/
theorem continuousActivationOperator_perturbed_trajectory_converges
    {n : ℕ} (offset : Fin n → ℝ) (weight : Fin n → Fin n → ℝ)
    (rowBound : ℝ) (hBoundNonneg : 0 ≤ rowBound)
    (hRows : ∀ i, ∑ j, |weight j i| ≤ rowBound)
    (hContractive : rowBound < 4)
    (forcingMagnitude decayRatio : ℝ)
    (hForcingNonneg : 0 ≤ forcingMagnitude)
    (hDecayPos : 0 < decayRatio) (hDecayLtOne : decayRatio < 1)
    (trajectory : ℕ → Fin n → ℝ)
    (hStepError : ∀ k, dist (trajectory (k + 1))
      (continuousActivationOperator offset weight (trajectory k)) ≤
        forcingMagnitude * decayRatio ^ k) :
    ∃ fixedPoint,
      Function.IsFixedPt (continuousActivationOperator offset weight) fixedPoint ∧
      Tendsto trajectory atTop (𝓝 fixedPoint) := by
  obtain ⟨fixedPoint, hFixedPoint, _, _⟩ :=
    continuousActivationOperator_has_unique_attractor offset weight rowBound
      hBoundNonneg hRows hContractive (trajectory 0)
  have hRhoNonneg : 0 ≤ rowBound / 4 := by positivity
  have hRhoLtOne : rowBound / 4 < 1 := by
    apply (div_lt_iff₀ (by norm_num : 0 < (4 : ℝ))).2
    simpa using hContractive
  have hCoefficient :
      ((Real.toNNReal (rowBound / 4) : NNReal) : ℝ) = rowBound / 4 :=
    Real.coe_toNNReal _ hRhoNonneg
  have hMapLipschitz := continuousActivationOperator_lipschitz
    offset weight rowBound hBoundNonneg hRows
  have hMapLipschitzReal : ∀ x y,
      dist (continuousActivationOperator offset weight x)
        (continuousActivationOperator offset weight y) ≤
          (rowBound / 4) * dist x y := by
    intro x y
    have h := hMapLipschitz.dist_le_mul x y
    rw [hCoefficient] at h
    exact h
  refine ⟨fixedPoint, hFixedPoint, ?_⟩
  exact tending_trajectory_to_fixed_point_of_geometric_error
    (continuousActivationOperator offset weight) (rowBound / 4)
    forcingMagnitude decayRatio hRhoNonneg hRhoLtOne
    hForcingNonneg hDecayPos hDecayLtOne hMapLipschitzReal
    fixedPoint hFixedPoint trajectory hStepError

/-- In a finite signed logistic graph, geometric decay of each memory input
leaves convergence to the no-memory graph's fixed point when the graph map is
contractive. -/
theorem decayingMemoryActivationTrajectory_converges
    {n : ℕ} (offset : Fin n → ℝ) (weight : Fin n → Fin n → ℝ)
    (rowBound : ℝ) (hBoundNonneg : 0 ≤ rowBound)
    (hRows : ∀ i, ∑ j, |weight j i| ≤ rowBound)
    (hContractive : rowBound < 4)
    (memoryGain maximumMemory sharedDecay : ℝ)
    (initialMemory decayFactor initialActivation : Fin n → ℝ)
    (hGain : 0 ≤ memoryGain) (hMaximumMemory : 0 ≤ maximumMemory)
    (hInitialMemory : ∀ i, 0 ≤ initialMemory i ∧ initialMemory i ≤ maximumMemory)
    (hSharedDecayPos : 0 < sharedDecay) (hSharedDecayLtOne : sharedDecay < 1)
    (hDecayFactor : ∀ i, 0 ≤ decayFactor i ∧ decayFactor i ≤ sharedDecay) :
    ∃ fixedPoint,
      Function.IsFixedPt (continuousActivationOperator offset weight) fixedPoint ∧
      Tendsto (decayingMemoryActivationTrajectory offset weight memoryGain
        initialMemory decayFactor initialActivation) atTop (𝓝 fixedPoint) := by
  have hForcingNonneg : 0 ≤ memoryGain * maximumMemory / 2 := by positivity
  have hStepError : ∀ k, dist
      (decayingMemoryActivationTrajectory offset weight memoryGain
        initialMemory decayFactor initialActivation (k + 1))
      (continuousActivationOperator offset weight
        (decayingMemoryActivationTrajectory offset weight memoryGain
          initialMemory decayFactor initialActivation k)) ≤
        (memoryGain * maximumMemory / 2) * sharedDecay ^ k := by
    intro k
    change dist (decayingMemoryActivationStep offset weight memoryGain
        initialMemory decayFactor k
        (decayingMemoryActivationTrajectory offset weight memoryGain
          initialMemory decayFactor initialActivation k))
      (continuousActivationOperator offset weight
        (decayingMemoryActivationTrajectory offset weight memoryGain
          initialMemory decayFactor initialActivation k)) ≤ _
    exact decayingMemoryActivationStep_error_bound offset weight memoryGain
      maximumMemory sharedDecay initialMemory decayFactor k
      (decayingMemoryActivationTrajectory offset weight memoryGain
        initialMemory decayFactor initialActivation k)
      hGain hMaximumMemory hInitialMemory hSharedDecayPos.le hDecayFactor
  exact continuousActivationOperator_perturbed_trajectory_converges
    offset weight rowBound hBoundNonneg hRows hContractive
    (memoryGain * maximumMemory / 2) sharedDecay hForcingNonneg
    hSharedDecayPos hSharedDecayLtOne
    (decayingMemoryActivationTrajectory offset weight memoryGain
      initialMemory decayFactor initialActivation) hStepError

theorem eventually_not_coactive_of_limit_below_threshold
    {n : ℕ} (trajectory : ℕ → Fin n → ℝ) (fixedPoint : Fin n → ℝ)
    (hConverges : Tendsto trajectory atTop (𝓝 fixedPoint))
    (threshold : ℝ) (i j : Fin n) (hBelow : fixedPoint i < threshold) :
    ∀ᶠ k in atTop,
      ¬ (threshold ≤ trajectory k i ∧ threshold ≤ trajectory k j) := by
  have hCoordinate : Tendsto (fun k => trajectory k i) atTop (𝓝 (fixedPoint i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hConverges
  have hEventuallyBelow : ∀ᶠ k in atTop, trajectory k i < threshold :=
    hCoordinate.eventually (Iio_mem_nhds hBelow)
  filter_upwards [hEventuallyBelow] with k hk
  intro hCoactive
  exact (not_lt_of_ge hCoactive.1) hk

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
