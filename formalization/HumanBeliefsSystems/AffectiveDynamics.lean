import HumanBeliefsSystems.ContinuousDynamics

/-!
  Typed candidate affect-state transition and ordinal SAM observation layer.

  The definitions formalize the manuscript's proposed two-dimensional affect
  state, finite sensor-feature vector, affine transition, and cumulative
  ordinal measurement link. The transition coefficients are intentionally
  unconstrained. These definitions and range proofs do not establish a
  psychological law, causal direction, or empirical validity.
-/

namespace HumanBeliefsSystems

abbrev Valence := {x : ℝ // -1 ≤ x ∧ x ≤ 1}
abbrev Arousal := {x : ℝ // 0 ≤ x ∧ x ≤ 1}

def clipValence (x : ℝ) : Valence := by
  refine ⟨max (-1) (min x 1), ?_⟩
  constructor
  · exact le_max_left _ _
  · exact max_le_iff.mpr ⟨by norm_num, min_le_right _ _⟩

def clipArousal (x : ℝ) : Arousal := by
  refine ⟨max 0 (min x 1), ?_⟩
  constructor
  · exact le_max_left _ _
  · exact max_le_iff.mpr ⟨by norm_num, min_le_right _ _⟩

structure AffectState where
  valence : Valence
  arousal : Arousal

def clipAffect (valence arousal : ℝ) : AffectState :=
  { valence := clipValence valence
    arousal := clipArousal arousal }

inductive AffectDimension where
  | valence
  | arousal
  deriving DecidableEq, Repr

def AffectState.component (state : AffectState) (dimension : AffectDimension) : ℝ :=
  match dimension with
  | .valence => state.valence.val
  | .arousal => state.arousal.val

/-- A finite vector of normalized, externally defined sensor features. -/
structure SensoryFeatureVector (n : Nat) where
  value : Fin n → ℝ

structure AffectExogenousInput (n : Nat) where
  sensory : SensoryFeatureVector n
  contextValence : ℝ
  contextArousal : ℝ
  noiseValence : ℝ
  noiseArousal : ℝ

/--
  Coefficients have no sign or magnitude restrictions, matching the manuscript:
  they must be estimated rather than inferred from the formalization.
-/
structure AffectTransitionParameters (n : Nat) where
  valenceFromValence : ℝ
  valenceFromArousal : ℝ
  arousalFromValence : ℝ
  arousalFromArousal : ℝ
  sensoryToValence : Fin n → ℝ
  sensoryToArousal : Fin n → ℝ

def weightedSensorInput {n : Nat} (weights : Fin n → ℝ)
    (features : SensoryFeatureVector n) : ℝ :=
  ∑ i, weights i * features.value i

/-- Raw affine state-space candidate before projection to the affect domain. -/
def candidateAffectRaw {n : Nat} (parameters : AffectTransitionParameters n)
    (state : AffectState) (input : AffectExogenousInput n) : ℝ × ℝ :=
  ( parameters.valenceFromValence * state.valence.val
      + parameters.valenceFromArousal * state.arousal.val
      + weightedSensorInput parameters.sensoryToValence input.sensory
      + input.contextValence + input.noiseValence
  , parameters.arousalFromValence * state.valence.val
      + parameters.arousalFromArousal * state.arousal.val
      + weightedSensorInput parameters.sensoryToArousal input.sensory
      + input.contextArousal + input.noiseArousal )

/-- Candidate transition from the manuscript, with componentwise clipping. -/
def candidateAffectStep {n : Nat} (parameters : AffectTransitionParameters n)
    (state : AffectState) (input : AffectExogenousInput n) : AffectState :=
  let raw := candidateAffectRaw parameters state input
  clipAffect raw.1 raw.2

theorem candidateAffectStep_valence_bounded {n : Nat}
    (parameters : AffectTransitionParameters n) (state : AffectState)
    (input : AffectExogenousInput n) :
    -1 ≤ (candidateAffectStep parameters state input).valence.val ∧
      (candidateAffectStep parameters state input).valence.val ≤ 1 := by
  exact (candidateAffectStep parameters state input).valence.property

theorem candidateAffectStep_arousal_bounded {n : Nat}
    (parameters : AffectTransitionParameters n) (state : AffectState)
    (input : AffectExogenousInput n) :
    0 ≤ (candidateAffectStep parameters state input).arousal.val ∧
      (candidateAffectStep parameters state input).arousal.val ≤ 1 := by
  exact (candidateAffectStep parameters state input).arousal.property

/-- A nine-category SAM response, encoded internally by `Fin 9` (zero-based). -/
structure SamResponse where
  rating : Fin 9
  deriving Repr

def SamResponse.numeric (response : SamResponse) : Nat := response.rating.val + 1

theorem SamResponse.numeric_in_one_to_nine (response : SamResponse) :
    1 ≤ response.numeric ∧ response.numeric ≤ 9 := by
  constructor
  · simp [SamResponse.numeric]
  · have h := response.rating.isLt
    simp only [SamResponse.numeric]
    omega

/-- Ordered cutpoints and a positive loading for one SAM dimension. -/
structure SamMeasurementParameters where
  thresholds : Fin 8 → ℝ
  loading : ℝ
  loading_pos : 0 < loading
  thresholds_ordered : ∀ i j : Fin 8, i.val < j.val → thresholds i < thresholds j

/--
  Cumulative ordinal link for one valence/arousal dimension. SAM is represented
  as an observation of the affect state; it is deliberately absent from the
  transition-input type above.
-/
noncomputable def samCumulativeProbability (parameters : SamMeasurementParameters)
    (state : AffectState) (dimension : AffectDimension) (cutpoint : Fin 8) : ℝ :=
  Real.sigmoid
    (parameters.thresholds cutpoint - parameters.loading * state.component dimension)

theorem samCumulativeProbability_bounded (parameters : SamMeasurementParameters)
    (state : AffectState) (dimension : AffectDimension) (cutpoint : Fin 8) :
    0 ≤ samCumulativeProbability parameters state dimension cutpoint ∧
      samCumulativeProbability parameters state dimension cutpoint ≤ 1 := by
  constructor
  · exact Real.sigmoid_nonneg _
  · exact Real.sigmoid_le_one _

theorem samCumulativeProbability_strictMono_cutpoints
    (parameters : SamMeasurementParameters) (state : AffectState)
    (dimension : AffectDimension) {lower upper : Fin 8}
    (h : lower.val < upper.val) :
    samCumulativeProbability parameters state dimension lower <
      samCumulativeProbability parameters state dimension upper := by
  have hThresholds := parameters.thresholds_ordered lower upper h
  unfold samCumulativeProbability
  apply Real.sigmoid_strictMono
  linarith

theorem samCumulativeProbability_antitone_in_latent
    (parameters : SamMeasurementParameters) (lowerState upperState : AffectState)
    (dimension : AffectDimension) (cutpoint : Fin 8)
    (h : lowerState.component dimension ≤ upperState.component dimension) :
    samCumulativeProbability parameters upperState dimension cutpoint ≤
      samCumulativeProbability parameters lowerState dimension cutpoint := by
  have hLoading : 0 ≤ parameters.loading := le_of_lt parameters.loading_pos
  have hProduct := mul_le_mul_of_nonneg_left h hLoading
  unfold samCumulativeProbability
  apply Real.sigmoid_monotone
  linarith

end HumanBeliefsSystems
