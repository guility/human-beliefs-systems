import HumanBeliefsSystems.SocialAggregation

/-!
  Bounded deterministic aggregation of perceived messages into exposure and
  social-position inputs. Message production and perception are supplied as
  inputs and are not modeled here.
-/

namespace HumanBeliefsSystems

/-- Total contact exposure before clipping, counting nonzero perceived messages. -/
def socialExposureMass {n : Nat} (contact : Fin n → ℝ)
    (received : Fin n → Bool) : ℝ :=
  ∑ j : Fin n, if received j then contact j else 0

/-- Normalized exposure input, clipped to the unit interval. -/
def socialExposure {n : Nat} (contact : Fin n → ℝ)
    (received : Fin n → Bool) : ℝ :=
  min 1 (socialExposureMass contact received)

theorem socialExposure_nonneg {n : Nat} (contact : Fin n → ℝ)
    (received : Fin n → Bool) (contact_nonneg : ∀ j, 0 ≤ contact j) :
    0 ≤ socialExposure contact received := by
  unfold socialExposure
  apply le_min
  · exact zero_le_one
  · unfold socialExposureMass
    apply Finset.sum_nonneg
    intro j _
    by_cases h : received j
    · simp [h, contact_nonneg j]
    · simp [h]

theorem socialExposure_le_one {n : Nat} (contact : Fin n → ℝ)
    (received : Fin n → Bool) :
    socialExposure contact received ≤ 1 := by
  unfold socialExposure
  exact min_le_left _ _

/-- Total trusted contact weight used to normalize the social-position signal. -/
def socialSignalMass {n : Nat} (contact trust : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, contact j * trust j

/-- Weighted sum of perceived positions, with zero denoting no message. -/
def socialSignalTotal {n : Nat} (contact trust message : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, (contact j * trust j) * message j

/-- Mean perceived position, or zero when the total trusted weight is zero. -/
noncomputable def socialPositionSignal {n : Nat} (contact trust message : Fin n → ℝ) : ℝ :=
  if 0 < socialSignalMass contact trust then
    socialSignalTotal contact trust message / socialSignalMass contact trust
  else 0

theorem socialSignalMass_nonneg {n : Nat} (contact trust : Fin n → ℝ)
    (contact_nonneg : ∀ j, 0 ≤ contact j)
    (trust_nonneg : ∀ j, 0 ≤ trust j) :
    0 ≤ socialSignalMass contact trust := by
  unfold socialSignalMass
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (contact_nonneg j) (trust_nonneg j)

theorem socialSignalTotal_le_mass {n : Nat} (contact trust message : Fin n → ℝ)
    (contact_nonneg : ∀ j, 0 ≤ contact j)
    (trust_nonneg : ∀ j, 0 ≤ trust j)
    (message_le_one : ∀ j, message j ≤ 1) :
    socialSignalTotal contact trust message ≤ socialSignalMass contact trust := by
  unfold socialSignalTotal socialSignalMass
  apply Finset.sum_le_sum
  intro j _
  have hw : 0 ≤ contact j * trust j :=
    mul_nonneg (contact_nonneg j) (trust_nonneg j)
  simpa only [mul_one] using
    (mul_le_mul_of_nonneg_left (message_le_one j) hw)

theorem neg_socialSignalMass_le_total {n : Nat} (contact trust message : Fin n → ℝ)
    (contact_nonneg : ∀ j, 0 ≤ contact j)
    (trust_nonneg : ∀ j, 0 ≤ trust j)
    (message_lower : ∀ j, -1 ≤ message j) :
    -socialSignalMass contact trust ≤ socialSignalTotal contact trust message := by
  unfold socialSignalMass socialSignalTotal
  have hsum :
      (∑ j : Fin n, -(contact j * trust j)) ≤
        ∑ j : Fin n, (contact j * trust j) * message j := by
    apply Finset.sum_le_sum
    intro j _
    have hw : 0 ≤ contact j * trust j :=
      mul_nonneg (contact_nonneg j) (trust_nonneg j)
    simpa only [mul_neg_one] using
      (mul_le_mul_of_nonneg_left (message_lower j) hw)
  rw [Finset.sum_neg_distrib] at hsum
  exact hsum

theorem socialPositionSignal_mem_unitInterval {n : Nat}
    (contact trust message : Fin n → ℝ)
    (contact_nonneg : ∀ j, 0 ≤ contact j)
    (trust_nonneg : ∀ j, 0 ≤ trust j)
    (message_lower : ∀ j, -1 ≤ message j)
    (message_upper : ∀ j, message j ≤ 1) :
    -1 ≤ socialPositionSignal contact trust message ∧
      socialPositionSignal contact trust message ≤ 1 := by
  have hmass_nonneg := socialSignalMass_nonneg contact trust contact_nonneg trust_nonneg
  have htotal_lower := neg_socialSignalMass_le_total contact trust message
    contact_nonneg trust_nonneg message_lower
  have htotal_upper := socialSignalTotal_le_mass contact trust message
    contact_nonneg trust_nonneg message_upper
  by_cases hmass_pos : 0 < socialSignalMass contact trust
  · constructor
    · unfold socialPositionSignal
      simp [hmass_pos]
      rw [le_div_iff₀ hmass_pos]
      simpa only [neg_one_mul] using htotal_lower
    · unfold socialPositionSignal
      simp [hmass_pos]
      rw [div_le_iff₀ hmass_pos]
      simpa only [one_mul] using htotal_upper
  · have hmass_zero : socialSignalMass contact trust = 0 :=
      le_antisymm (le_of_not_gt hmass_pos) hmass_nonneg
    simp [socialPositionSignal, hmass_zero]

end HumanBeliefsSystems
