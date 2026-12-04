module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin

/-!
  Algebraic properties of the cohort-level categorical forecast in the
  manuscript. Individual forecasts and cohort weights are inputs here; this
  module does not model social transmission or establish predictive accuracy.
-/

namespace HumanBeliefsSystems

/-- Weighted probability assigned to one response category in a fixed cohort. -/
def weightedCategoryShare {n j : Nat}
    (weight : Fin n → ℝ) (forecast : Fin n → Fin j → ℝ) (r : Fin j) : ℝ :=
  ∑ k : Fin n, weight k * forecast k r

theorem weightedCategoryShare_nonneg {n j : Nat}
    (weight : Fin n → ℝ) (forecast : Fin n → Fin j → ℝ) (r : Fin j)
    (weight_nonneg : ∀ k, 0 ≤ weight k)
    (forecast_nonneg : ∀ k r, 0 ≤ forecast k r) :
    0 ≤ weightedCategoryShare weight forecast r := by
  unfold weightedCategoryShare
  apply Finset.sum_nonneg
  intro k _
  exact mul_nonneg (weight_nonneg k) (forecast_nonneg k r)

theorem weightedCategoryShare_le_one {n j : Nat}
    (weight : Fin n → ℝ) (forecast : Fin n → Fin j → ℝ) (r : Fin j)
    (weight_nonneg : ∀ k, 0 ≤ weight k)
    (weight_sum_one : (∑ k : Fin n, weight k) = 1)
    (forecast_le_one : ∀ k r, forecast k r ≤ 1) :
    weightedCategoryShare weight forecast r ≤ 1 := by
  unfold weightedCategoryShare
  calc
    (∑ k : Fin n, weight k * forecast k r) ≤ ∑ k : Fin n, weight k := by
      apply Finset.sum_le_sum
      intro k _
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (forecast_le_one k r) (weight_nonneg k)
    _ = 1 := weight_sum_one

theorem weightedCategoryShares_sum_one {n j : Nat}
    (weight : Fin n → ℝ) (forecast : Fin n → Fin j → ℝ)
    (weight_sum_one : (∑ k : Fin n, weight k) = 1)
    (forecast_sum_one : ∀ k, (∑ r : Fin j, forecast k r) = 1) :
    (∑ r : Fin j, weightedCategoryShare weight forecast r) = 1 := by
  unfold weightedCategoryShare
  rw [Finset.sum_comm]
  calc
    (∑ k : Fin n, ∑ r : Fin j, weight k * forecast k r) =
        ∑ k : Fin n, weight k * (∑ r : Fin j, forecast k r) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
    _ = ∑ k : Fin n, weight k := by
      apply Finset.sum_congr rfl
      intro k _
      simp [forecast_sum_one k]
    _ = 1 := weight_sum_one

end HumanBeliefsSystems
