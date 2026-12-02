module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Topology.MetricSpace.Contracting

/-!
  Continuous mathematical companion to the finite executable specification.
  This module formalizes the sigmoid contraction condition in the manuscript;
  it does not validate the psychological interpretation or fitted parameters.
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

end HumanBeliefsSystems
