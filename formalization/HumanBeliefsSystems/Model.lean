import Lean

/-!
  A small, executable specification of selected definitions in the manuscript.
  The finite score scale and discrete update operators are formal conveniences;
  they are not fitted psychological laws or evidence for the empirical claims.
-/

namespace HumanBeliefsSystems

abbrev Score := { n : Nat // n ≤ 100 }

def scoreOf (n : Nat) : Score := ⟨min n 100, by omega⟩

def decayScore (s : Score) (amount : Nat) : Score :=
  scoreOf (s.val - amount)

def reinforceScore (s : Score) (amount : Nat) : Score :=
  scoreOf (s.val + amount)

theorem decay_never_increases (s : Score) (amount : Nat) :
    (decayScore s amount).val ≤ s.val := by
  simp [decayScore, scoreOf]
  omega

theorem reinforcement_never_decreases (s : Score) (amount : Nat) :
    s.val ≤ (reinforceScore s amount).val := by
  simp [reinforceScore, scoreOf]
  omega

def passiveEndorsementStep (p : Score) (rate elapsed : Nat) : Score :=
  scoreOf (p.val - rate * elapsed)

theorem zero_passive_rate_is_stable (p : Score) (elapsed : Nat) :
    passiveEndorsementStep p 0 elapsed = p := by
  apply Subtype.ext
  simp [passiveEndorsementStep, scoreOf]
  omega

inductive Stance where
  | accept
  | reject
  deriving DecidableEq, BEq, Repr

inductive RelationSign where
  | support
  | inhibit
  deriving DecidableEq, BEq, Repr

inductive NodeRef where
  | belief (id : Nat)
  | input (id : Nat)
  deriving DecidableEq, BEq, Repr

theorem belief_and_input_refs_are_disjoint (p q : Nat) :
    NodeRef.belief p ≠ NodeRef.input q := by
  simp

structure Belief where
  id : Nat
  /-- Canonical key for normalized content together with its scope of applicability;
      the current task context is supplied separately. -/
  proposition : Nat
  stance : Stance
  endorsement : Score
  reportConfidence : Score
  accessibility : Score
  activation : Score
  deriving Repr

structure Association where
  source : NodeRef
  target : NodeRef
  sign : RelationSign
  weight : Score
  deriving Repr

inductive InputKind where
  | sensory
  | interoceptive
  | affective
  deriving DecidableEq, Repr

structure InputNode where
  id : Nat
  kind : InputKind
  signal : Score
  activation : Score
  deriving Repr

structure BeliefGraph where
  beliefs : List Belief
  inputNodes : List InputNode
  associations : List Association
  /-- Proposition-key pairs judged incompatible under a shared interpretation/scope. -/
  incompatibleContents : List (Nat × Nat)
  deriving Repr

/-
  This finite update keeps the sign semantics of the manuscript's weighted
  activation equation. The baseline is supplied by the non-graph terms
  (belief state, context, and/or exogenous sensory input); incoming edges add
  weighted source activity. Clipping is a proof-friendly approximation, not
  the manuscript's calibrated logistic transition.
-/
def weightedActivationMagnitude (weight sourceActivation : Score) : Nat :=
  weight.val * sourceActivation.val / 100

def edgeInfluence (sign : RelationSign) (weight sourceActivation : Score) : Int :=
  match sign with
  | .support => Int.ofNat (weightedActivationMagnitude weight sourceActivation)
  | .inhibit => -(Int.ofNat (weightedActivationMagnitude weight sourceActivation))

def activationOf (g : BeliefGraph) : NodeRef → Score
  | .belief id =>
      match g.beliefs.find? (fun b => b.id == id) with
      | some b => b.activation
      | none => scoreOf 0
  | .input id =>
      match g.inputNodes.find? (fun n => n.id == id) with
      | some n => n.activation
      | none => scoreOf 0

def incomingInfluence (g : BeliefGraph) (target : NodeRef) : Int :=
  g.associations.foldl
    (fun total edge =>
      if edge.target == target then
        total + edgeInfluence edge.sign edge.weight (activationOf g edge.source)
      else total)
    0

def graphAdjustedActivation (g : BeliefGraph) (target : NodeRef)
    (baseline : Score) : Score :=
  scoreOf (Int.toNat (Int.ofNat baseline.val + incomingInfluence g target))

/-
  All targets read source activity from the old graph state. Belief baselines
  are supplied by the rest of the activation equation; raw sensory/interoceptive/
  affective signal initializes each corresponding input-node baseline.
-/
def graphActivationStep (g : BeliefGraph) (beliefBaseline : Belief → Score) : BeliefGraph :=
  { g with
    beliefs := g.beliefs.map (fun b =>
      { b with activation :=
          graphAdjustedActivation g (.belief b.id) (beliefBaseline b) })
    inputNodes := g.inputNodes.map (fun node =>
      { node with activation :=
          graphAdjustedActivation g (.input node.id) node.signal }) }

theorem support_influence_nonnegative
    (weight sourceActivation : Score) :
    0 ≤ edgeInfluence .support weight sourceActivation := by
  exact Int.natCast_nonneg _

theorem inhibit_influence_nonpositive
    (weight sourceActivation : Score) :
    edgeInfluence .inhibit weight sourceActivation ≤ 0 := by
  simp [edgeInfluence]

theorem graph_adjusted_activation_is_bounded
    (g : BeliefGraph) (target : NodeRef) (baseline : Score) :
    (graphAdjustedActivation g target baseline).val ≤ 100 := by
  exact (graphAdjustedActivation g target baseline).property

def incompatible (g : BeliefGraph) (x y : Belief) : Bool :=
  (x.proposition == y.proposition && decide (x.stance ≠ y.stance)) ||
    g.incompatibleContents.contains (x.proposition, y.proposition) ||
    g.incompatibleContents.contains (y.proposition, x.proposition)

def activeAt (threshold : Score) (b : Belief) : Bool :=
  decide (threshold.val ≤ b.activation.val)

def actionSetsDisjoint (left right : List Nat) : Bool :=
  left.all (fun action => decide (action ∉ right))

def actionSetsConflict (left right : List Nat) : Bool :=
  !left.isEmpty && !right.isEmpty && actionSetsDisjoint left right

theorem action_set_conflict_requires_nonempty_disjoint_lists
    (left right : List Nat)
    (h : actionSetsConflict left right = true) :
    left ≠ [] ∧ right ≠ [] ∧
      actionSetsDisjoint left right = true := by
  simp [actionSetsConflict] at h
  rcases h with ⟨⟨hLeft, hRight⟩, hDisjoint⟩
  exact ⟨hLeft, hRight, hDisjoint⟩

/-! The threshold is applied to representation activation, not directly to
endorsement. In the manuscript's candidate transition, endorsement may affect
activation indirectly; the decision input also uses endorsement times activation.
This predicate therefore formalizes a coactivation gate, not a minimum-belief
strength rule. -/
def conflictPotential (g : BeliefGraph) (x y : Belief) (threshold : Score)
    (leftActions rightActions : List Nat) : Bool :=
  incompatible g x y &&
    activeAt threshold x && activeAt threshold y &&
    actionSetsConflict leftActions rightActions

/-! A generalized variant allows each representation to have its own
calibrated activation threshold. The preceding definition is its equal-
threshold special case. -/
def conflictPotentialWithThresholds (g : BeliefGraph) (x y : Belief)
    (thresholdX thresholdY : Score)
    (leftActions rightActions : List Nat) : Bool :=
  incompatible g x y &&
    activeAt thresholdX x && activeAt thresholdY y &&
    actionSetsConflict leftActions rightActions

theorem conflict_potential_shared_threshold_is_special_case
    (g : BeliefGraph) (x y : Belief) (threshold : Score)
    (leftActions rightActions : List Nat) :
    conflictPotentialWithThresholds g x y threshold threshold
      leftActions rightActions =
    conflictPotential g x y threshold leftActions rightActions := by
  rfl

theorem conflict_potential_unchanged_when_endorsement_field_changes
    (g : BeliefGraph) (x y : Belief) (threshold : Score)
    (leftActions rightActions : List Nat) (newEndorsement : Score) :
    conflictPotential g { x with endorsement := newEndorsement } y threshold
      leftActions rightActions =
    conflictPotential g x y threshold leftActions rightActions := by
  simp [conflictPotential, incompatible, activeAt, actionSetsConflict,
    actionSetsDisjoint]

def conflictGate (g : BeliefGraph) (x y : Belief) (threshold : Score)
    (leftActions rightActions : List Nat) (decisionRequired : Bool) : Bool :=
  conflictPotential g x y threshold leftActions rightActions && decisionRequired

def conflictGateWithThresholds (g : BeliefGraph) (x y : Belief)
    (thresholdX thresholdY : Score) (leftActions rightActions : List Nat)
    (decisionRequired : Bool) : Bool :=
  conflictPotentialWithThresholds g x y thresholdX thresholdY
    leftActions rightActions && decisionRequired

theorem conflict_gate_shared_threshold_is_special_case
    (g : BeliefGraph) (x y : Belief) (threshold : Score)
    (leftActions rightActions : List Nat) (decisionRequired : Bool) :
    conflictGateWithThresholds g x y threshold threshold leftActions
      rightActions decisionRequired =
    conflictGate g x y threshold leftActions rightActions decisionRequired := by
  rfl

theorem conflict_gate_with_thresholds_true_requires_all_conditions
    (g : BeliefGraph) (x y : Belief) (thresholdX thresholdY : Score)
    (leftActions rightActions : List Nat) (decisionRequired : Bool)
    (h : conflictGateWithThresholds g x y thresholdX thresholdY
      leftActions rightActions decisionRequired = true) :
    incompatible g x y = true ∧
      activeAt thresholdX x = true ∧
      activeAt thresholdY y = true ∧
      actionSetsConflict leftActions rightActions = true ∧
      decisionRequired = true := by
  simp [conflictGateWithThresholds, conflictPotentialWithThresholds] at h
  rcases h with ⟨⟨⟨⟨hIncompatible, hXActive⟩, hYActive⟩, hActions⟩,
    hRequired⟩
  exact ⟨hIncompatible, hXActive, hYActive, hActions, hRequired⟩

theorem no_conflict_with_thresholds_without_required_choice
    (g : BeliefGraph) (x y : Belief) (thresholdX thresholdY : Score)
    (leftActions rightActions : List Nat) :
    conflictGateWithThresholds g x y thresholdX thresholdY leftActions
      rightActions false = false := by
  simp [conflictGateWithThresholds]

theorem conflict_gate_unchanged_when_endorsement_field_changes
    (g : BeliefGraph) (x y : Belief) (threshold : Score)
    (leftActions rightActions : List Nat) (decisionRequired : Bool)
    (newEndorsement : Score) :
    conflictGate g { x with endorsement := newEndorsement } y threshold
      leftActions rightActions decisionRequired =
    conflictGate g x y threshold leftActions rightActions decisionRequired := by
  simp [conflictGate, conflict_potential_unchanged_when_endorsement_field_changes]

theorem conflict_gate_is_potential_and_required
    (g : BeliefGraph) (x y : Belief) (threshold : Score)
    (leftActions rightActions : List Nat) (decisionRequired : Bool) :
    conflictGate g x y threshold leftActions rightActions decisionRequired =
      (conflictPotential g x y threshold leftActions rightActions && decisionRequired) := by
  rfl

theorem conflict_gate_true_requires_all_conditions
    (g : BeliefGraph) (x y : Belief) (threshold : Score)
    (leftActions rightActions : List Nat) (decisionRequired : Bool)
    (h : conflictGate g x y threshold leftActions rightActions decisionRequired = true) :
    incompatible g x y = true ∧
      activeAt threshold x = true ∧
      activeAt threshold y = true ∧
      actionSetsConflict leftActions rightActions = true ∧
      decisionRequired = true := by
  simp [conflictGate, conflictPotential] at h
  rcases h with ⟨⟨⟨⟨hIncompatible, hXActive⟩, hYActive⟩, hActions⟩, hRequired⟩
  exact ⟨hIncompatible, hXActive, hYActive, hActions, hRequired⟩

theorem no_conflict_without_required_choice
    (g : BeliefGraph) (x y : Belief) (threshold : Score)
    (leftActions rightActions : List Nat) :
    conflictGate g x y threshold leftActions rightActions false = false := by
  simp [conflictGate]

theorem no_conflict_when_action_sets_are_not_disjoint
    (g : BeliefGraph) (x y : Belief) (threshold : Score)
    (leftActions rightActions : List Nat)
    (decisionRequired : Bool)
    (hOverlap : actionSetsDisjoint leftActions rightActions = false) :
    conflictGate g x y threshold leftActions rightActions decisionRequired = false := by
  simp [conflictGate, conflictPotential, actionSetsConflict, hOverlap]

theorem no_conflict_when_left_action_set_is_empty
    (g : BeliefGraph) (x y : Belief) (threshold : Score)
    (rightActions : List Nat) (decisionRequired : Bool) :
    conflictGate g x y threshold [] rightActions decisionRequired = false := by
  simp [conflictGate, conflictPotential, actionSetsConflict]

theorem no_conflict_when_right_action_set_is_empty
    (g : BeliefGraph) (x y : Belief) (threshold : Score)
    (leftActions : List Nat) (decisionRequired : Bool) :
    conflictGate g x y threshold leftActions [] decisionRequired = false := by
  simp [conflictGate, conflictPotential, actionSetsConflict]

theorem common_action_implies_not_disjoint
    (left right : List Nat) (action : Nat)
    (hLeft : action ∈ left) (hRight : action ∈ right) :
    actionSetsDisjoint left right = false := by
  induction left with
  | nil => simp at hLeft
  | cons head tail ih =>
      simp only [List.mem_cons] at hLeft
      rcases hLeft with hHead | hTail
      · subst head
        change (decide (action ∉ right) && actionSetsDisjoint tail right) = false
        simp [hRight]
      · have hTailNotDisjoint := ih hTail
        change (decide (head ∉ right) && actionSetsDisjoint tail right) = false
        rw [hTailNotDisjoint]
        simp

theorem overlapping_action_lists_are_not_disjoint :
    actionSetsDisjoint [1, 2] [2, 3] = false := by
  decide

theorem disjoint_action_sets_must_both_be_nonempty :
    actionSetsConflict [1] [2] = true ∧
      actionSetsConflict [] [2] = false ∧
      actionSetsConflict [1] [] = false := by
  decide

def hasOppositePositions (beliefs : List Belief) (p : Nat) : Bool :=
  beliefs.any (fun b => b.proposition == p && decide (b.stance = Stance.accept)) &&
    beliefs.any (fun b => b.proposition == p && decide (b.stance = Stance.reject))

def exampleBelief (id p : Nat) (stance : Stance) : Belief :=
  { id := id
    proposition := p
    stance := stance
    endorsement := scoreOf 50
    reportConfidence := scoreOf 50
    accessibility := scoreOf 50
    activation := scoreOf 50 }

def emptyBeliefGraph : BeliefGraph :=
  { beliefs := [], inputNodes := [], associations := [], incompatibleContents := [] }

theorem opposite_stances_on_same_proposition_are_incompatible (p : Nat) :
    incompatible emptyBeliefGraph
      (exampleBelief 0 p .accept) (exampleBelief 1 p .reject) = true := by
  simp [incompatible, emptyBeliefGraph, exampleBelief, scoreOf]

theorem same_content_opposite_stances_fire_gate_when_choice_is_required (p : Nat) :
    conflictGate emptyBeliefGraph
      (exampleBelief 0 p .accept) (exampleBelief 1 p .reject)
      (scoreOf 50) [10] [20] true = true := by
  simp [conflictGate, conflictPotential, incompatible, emptyBeliefGraph, exampleBelief,
    scoreOf, activeAt, actionSetsConflict, actionSetsDisjoint]

def exampleConflictGraph : BeliefGraph :=
  { beliefs := [exampleBelief 0 1 .accept, exampleBelief 1 2 .accept]
    inputNodes := [],
    associations := [],
    incompatibleContents := [(1, 2)] }

theorem example_potential_without_required_choice :
    conflictPotential exampleConflictGraph
      (exampleBelief 0 1 .accept) (exampleBelief 1 2 .accept)
      (scoreOf 50) [10] [20] = true ∧
    conflictGate exampleConflictGraph
      (exampleBelief 0 1 .accept) (exampleBelief 1 2 .accept)
      (scoreOf 50) [10] [20] false = false := by
  decide

theorem example_conflict_gate_fires_when_choice_is_required :
    conflictGate exampleConflictGraph
      (exampleBelief 0 1 .accept) (exampleBelief 1 2 .accept)
      (scoreOf 50) [10] [20] true = true := by
  decide

theorem opposite_positions_can_be_represented (p : Nat) :
    hasOppositePositions
    [exampleBelief 0 p .accept, exampleBelief 1 p .reject] p = true := by
  simp [hasOppositePositions, exampleBelief, scoreOf]

inductive EvidenceEffect where
  | supports (amount : Nat)
  | challenges (amount : Nat)
  deriving Repr

structure NodeInput where
  elapsed : Nat
  endorsementRate : Nat
  evidence : Option EvidenceEffect
  accessibilityLoss : Nat
  exposure : Nat
  retrieval : Nat
  deriving Repr

def updateEndorsement (p : Score) : Option EvidenceEffect → Score
  | none => p
  | some (.supports amount) => reinforceScore p amount
  | some (.challenges amount) => decayScore p amount

def updateAccessibility (m : Score) (loss exposure retrieval : Nat) : Score :=
  reinforceScore (decayScore m loss) (exposure + retrieval)

def updateBelief (b : Belief) (input : NodeInput) : Belief :=
  { b with
    endorsement := updateEndorsement
      (passiveEndorsementStep b.endorsement input.endorsementRate input.elapsed)
      input.evidence
    accessibility := updateAccessibility b.accessibility input.accessibilityLoss
      input.exposure input.retrieval }

structure StepInput where
  beliefInputs : Nat → NodeInput
  inputSignals : Nat → Score
  beliefBaselines : Belief → Score

def setInputSignals (g : BeliefGraph) (signals : Nat → Score) : BeliefGraph :=
  { g with
    inputNodes := g.inputNodes.map (fun node =>
      { node with signal := signals node.id }) }

/-
  A finite synchronous transition. Activation at t+1 reads the old node
  activities, the current exogenous input signals, and baselines computed from
  the old beliefs. Endorsement and accessibility then receive their interval
  updates. This is an executable discrete specification, not the manuscript's
  continuous-time or logistic transition.
-/
def advanceGraph (g : BeliefGraph) (input : StepInput) : BeliefGraph :=
  let signalState := setInputSignals g input.inputSignals
  let activationState := graphActivationStep signalState input.beliefBaselines
  { activationState with
    beliefs := activationState.beliefs.map (fun b =>
      updateBelief b (input.beliefInputs b.id)) }

structure TemporalGraph where
  initial : BeliefGraph
  stepInputAt : Nat → StepInput

def exampleTemporalInput : StepInput where
  beliefInputs := fun _ =>
    { elapsed := 1
      endorsementRate := 0
      evidence := none
      accessibilityLoss := 10
      exposure := 0
      retrieval := 0 }
  inputSignals := fun _ => scoreOf 0
  beliefBaselines := fun b => b.activation

def exampleTemporalGraph : TemporalGraph where
  initial := { emptyBeliefGraph with
    beliefs := [exampleBelief 0 7 .accept] }
  stepInputAt := fun _ => exampleTemporalInput

def graphAt (g : TemporalGraph) : Nat → BeliefGraph
  | 0 => g.initial
  | t + 1 => advanceGraph (graphAt g t) (g.stepInputAt t)

theorem graphAt_is_generated_by_step (g : TemporalGraph) (t : Nat) :
    graphAt g (t + 1) = advanceGraph (graphAt g t) (g.stepInputAt t) := by
  rfl

theorem temporal_example_updates_accessibility_and_holds_endorsement :
    Option.map (fun b => b.endorsement.val)
        (graphAt exampleTemporalGraph 1 |>.beliefs.head?) = some 50 ∧
      Option.map (fun b => b.accessibility.val)
        (graphAt exampleTemporalGraph 1 |>.beliefs.head?) = some 40 := by
  decide

theorem advanceGraph_associations_are_invariant
    (g : BeliefGraph) (input : StepInput) :
    (advanceGraph g input).associations = g.associations := by
  rfl

theorem advanceGraph_incompatibility_is_invariant
    (g : BeliefGraph) (input : StepInput) :
    (advanceGraph g input).incompatibleContents = g.incompatibleContents := by
  rfl

theorem graphAt_associations_match_initial
    (g : TemporalGraph) (t : Nat) :
    (graphAt g t).associations = g.initial.associations := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [graphAt]
      rw [advanceGraph_associations_are_invariant]
      exact ih

theorem graphAt_incompatibility_matches_initial
    (g : TemporalGraph) (t : Nat) :
    (graphAt g t).incompatibleContents = g.initial.incompatibleContents := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [graphAt]
      rw [advanceGraph_incompatibility_is_invariant]
      exact ih

theorem graphAt_associations_are_time_invariant
    (g : TemporalGraph) (t₁ t₂ : Nat) :
    (graphAt g t₁).associations = (graphAt g t₂).associations := by
  rw [graphAt_associations_match_initial, graphAt_associations_match_initial]

theorem graphAt_incompatibility_is_time_invariant
    (g : TemporalGraph) (t₁ t₂ : Nat) :
    (graphAt g t₁).incompatibleContents =
      (graphAt g t₂).incompatibleContents := by
  rw [graphAt_incompatibility_matches_initial,
    graphAt_incompatibility_matches_initial]

theorem endorsement_stable_without_evidence_at_zero_rate
    (b : Belief) (input : NodeInput)
    (hRate : input.endorsementRate = 0)
    (hEvidence : input.evidence = none) :
    (updateBelief b input).endorsement = b.endorsement := by
  simp [updateBelief, updateEndorsement, hRate, hEvidence,
    zero_passive_rate_is_stable]

theorem accessibility_nonincreasing_without_reinforcement
    (m : Score) (loss : Nat) :
    (updateAccessibility m loss 0 0).val ≤ m.val := by
  simp [updateAccessibility, reinforceScore, decayScore, scoreOf]
  omega

/-! Repeated passive updates have an exact closed form in this finite
quantized specification. This is a discrete linear decrement, not the
continuous exponential accessibility equation in the manuscript. -/
def passiveAccessibilityTrajectory (m : Score) (loss : Nat) : Nat → Score
  | 0 => m
  | steps + 1 =>
      updateAccessibility (passiveAccessibilityTrajectory m loss steps) loss 0 0

theorem passive_accessibility_trajectory_closed_form
    (m : Score) (loss steps : Nat) :
    (passiveAccessibilityTrajectory m loss steps).val = m.val - loss * steps := by
  induction steps with
  | zero => simp [passiveAccessibilityTrajectory]
  | succ steps ih =>
      simp [passiveAccessibilityTrajectory, updateAccessibility,
        decayScore, reinforceScore, scoreOf, ih, Nat.mul_succ]
      omega

theorem passive_accessibility_trajectory_nonincreasing
    (m : Score) (loss steps : Nat) :
    (passiveAccessibilityTrajectory m loss (steps + 1)).val ≤
      (passiveAccessibilityTrajectory m loss steps).val := by
  rw [passive_accessibility_trajectory_closed_form,
    passive_accessibility_trajectory_closed_form]
  rw [Nat.mul_succ]
  omega

theorem positive_passive_loss_reaches_floor_by_100_steps
    (m : Score) (loss : Nat) (hLoss : 1 ≤ loss) :
    (passiveAccessibilityTrajectory m loss 100).val = 0 := by
  rw [passive_accessibility_trajectory_closed_form]
  have hBound := m.property
  omega

theorem positive_passive_loss_stays_at_floor_after_100_steps
    (m : Score) (loss steps : Nat) (hLoss : 1 ≤ loss)
    (hSteps : 100 ≤ steps) :
    (passiveAccessibilityTrajectory m loss steps).val = 0 := by
  rw [passive_accessibility_trajectory_closed_form]
  have hBound := m.property
  have hProduct := Nat.mul_le_mul hLoss hSteps
  have hLossSteps : 100 ≤ loss * steps := by omega
  omega

/-! A reduced finite analogue couples accessibility to activation while
holding all other inputs fixed. The monotone score map is a proof-friendly
stand-in for the manuscript's logistic activation equation; it is not that
continuous equation or a fitted psychological function. -/
def accessibilityDrivenActivation
    (baseline gain accessibility : Score) : Score :=
  scoreOf (baseline.val + gain.val * accessibility.val / 100)

def reducedBeliefAt (b : Belief) (baseline gain : Score)
    (loss steps : Nat) : Belief :=
  let m := passiveAccessibilityTrajectory b.accessibility loss steps
  { b with
    accessibility := m
    activation := accessibilityDrivenActivation baseline gain m }

theorem passive_accessibility_trajectory_antitone
    (m : Score) (loss earlier later : Nat)
    (hTime : earlier ≤ later) :
    (passiveAccessibilityTrajectory m loss later).val ≤
      (passiveAccessibilityTrajectory m loss earlier).val := by
  rw [passive_accessibility_trajectory_closed_form,
    passive_accessibility_trajectory_closed_form]
  have hLoss := Nat.mul_le_mul_left loss hTime
  omega

theorem accessibilityDrivenActivation_monotone
    (baseline gain : Score) (m₁ m₂ : Score)
    (hAccessibility : m₁.val ≤ m₂.val) :
    (accessibilityDrivenActivation baseline gain m₁).val ≤
      (accessibilityDrivenActivation baseline gain m₂).val := by
  unfold accessibilityDrivenActivation scoreOf
  have hProduct := Nat.mul_le_mul_left gain.val hAccessibility
  have hQuotient :
      gain.val * m₁.val / 100 ≤ gain.val * m₂.val / 100 :=
    Nat.div_le_div_right hProduct
  have hSum :
      baseline.val + gain.val * m₁.val / 100 ≤
        baseline.val + gain.val * m₂.val / 100 :=
    Nat.add_le_add_left hQuotient baseline.val
  by_cases hLeft :
      baseline.val + gain.val * m₁.val / 100 ≤ 100
  · by_cases hRight :
        baseline.val + gain.val * m₂.val / 100 ≤ 100
    · simpa [Nat.min_eq_left hLeft, Nat.min_eq_left hRight] using hSum
    · have hRightBound :
          100 ≤ baseline.val + gain.val * m₂.val / 100 := by omega
      simp [Nat.min_eq_left hLeft, Nat.min_eq_right hRightBound] <;> omega
  · have hLeftBound :
        100 ≤ baseline.val + gain.val * m₁.val / 100 := by omega
    have hRightBound :
        100 ≤ baseline.val + gain.val * m₂.val / 100 := by omega
    simp [Nat.min_eq_right hLeftBound, Nat.min_eq_right hRightBound] <;> omega

theorem reducedBelief_activation_antitone
    (b : Belief) (baseline gain : Score) (loss earlier later : Nat)
    (hTime : earlier ≤ later) :
    (reducedBeliefAt b baseline gain loss later).activation.val ≤
      (reducedBeliefAt b baseline gain loss earlier).activation.val := by
  unfold reducedBeliefAt
  apply accessibilityDrivenActivation_monotone
  exact passive_accessibility_trajectory_antitone
    b.accessibility loss earlier later hTime

theorem reducedBelief_endorsement_is_invariant
    (b : Belief) (baseline gain : Score) (loss steps : Nat) :
    (reducedBeliefAt b baseline gain loss steps).endorsement = b.endorsement := by
  rfl

theorem reducedBelief_activation_at_zero_accessibility
    (b : Belief) (baseline gain : Score) (loss : Nat)
    (hLoss : 1 ≤ loss) :
    (reducedBeliefAt b baseline gain loss 100).activation = baseline := by
  apply Subtype.ext
  have hFloor :=
    positive_passive_loss_reaches_floor_by_100_steps b.accessibility loss hLoss
  simp [reducedBeliefAt, accessibilityDrivenActivation, scoreOf, hFloor,
    Nat.min_eq_left baseline.property]

theorem reducedBelief_activation_at_floor_after_100_steps
    (b : Belief) (baseline gain : Score) (loss steps : Nat)
    (hLoss : 1 ≤ loss) (hSteps : 100 ≤ steps) :
    (reducedBeliefAt b baseline gain loss steps).activation = baseline := by
  apply Subtype.ext
  have hFloor :=
    positive_passive_loss_stays_at_floor_after_100_steps
      b.accessibility loss steps hLoss hSteps
  simp [reducedBeliefAt, accessibilityDrivenActivation, scoreOf, hFloor,
    Nat.min_eq_left baseline.property]

theorem reduced_conflict_gate_closed_after_100_steps
    (g : BeliefGraph) (x y : Belief) (threshold baselineX baselineY gain : Score)
    (lossX lossY : Nat) (leftActions rightActions : List Nat)
    (hLossX : 1 ≤ lossX) (hLossY : 1 ≤ lossY)
    (hBaselineX : baselineX.val < threshold.val)
    (hBaselineY : baselineY.val < threshold.val) :
    conflictGate g
      (reducedBeliefAt x baselineX gain lossX 100)
      (reducedBeliefAt y baselineY gain lossY 100)
      threshold leftActions rightActions true = false := by
  have hActivationX :=
    reducedBelief_activation_at_zero_accessibility x baselineX gain lossX hLossX
  have hActivationY :=
    reducedBelief_activation_at_zero_accessibility y baselineY gain lossY hLossY
  have hInactiveX :
      activeAt threshold (reducedBeliefAt x baselineX gain lossX 100) = false := by
    simp [activeAt, hActivationX]
    omega
  have hInactiveY :
      activeAt threshold (reducedBeliefAt y baselineY gain lossY 100) = false := by
    simp [activeAt, hActivationY]
    omega
  simp [conflictGate, conflictPotential, hInactiveX, hInactiveY]

theorem reduced_conflict_gate_stays_closed_after_100_steps
    (g : BeliefGraph) (x y : Belief) (threshold baselineX baselineY gain : Score)
    (lossX lossY steps : Nat) (leftActions rightActions : List Nat)
    (hLossX : 1 ≤ lossX) (hLossY : 1 ≤ lossY)
    (hBaselineX : baselineX.val < threshold.val)
    (hBaselineY : baselineY.val < threshold.val)
    (hSteps : 100 ≤ steps) :
    conflictGate g
      (reducedBeliefAt x baselineX gain lossX steps)
      (reducedBeliefAt y baselineY gain lossY steps)
      threshold leftActions rightActions true = false := by
  have hActivationX := reducedBelief_activation_at_floor_after_100_steps
    x baselineX gain lossX steps hLossX hSteps
  have hActivationY := reducedBelief_activation_at_floor_after_100_steps
    y baselineY gain lossY steps hLossY hSteps
  have hInactiveX :
      activeAt threshold (reducedBeliefAt x baselineX gain lossX steps) = false := by
    simp [activeAt, hActivationX]
    omega
  have hInactiveY :
      activeAt threshold (reducedBeliefAt y baselineY gain lossY steps) = false := by
    simp [activeAt, hActivationY]
    omega
  simp [conflictGate, conflictPotential, hInactiveX, hInactiveY]

theorem reduced_conflict_window_opens_then_closes_by_100_steps
    (g : BeliefGraph) (x y : Belief) (threshold baselineX baselineY gain : Score)
    (lossX lossY : Nat) (leftActions rightActions : List Nat)
    (hInitiallyOpen :
      conflictGate g
        (reducedBeliefAt x baselineX gain lossX 0)
        (reducedBeliefAt y baselineY gain lossY 0)
        threshold leftActions rightActions true = true)
    (hLossX : 1 ≤ lossX) (hLossY : 1 ≤ lossY)
    (hBaselineX : baselineX.val < threshold.val)
    (hBaselineY : baselineY.val < threshold.val) :
    conflictGate g
        (reducedBeliefAt x baselineX gain lossX 0)
        (reducedBeliefAt y baselineY gain lossY 0)
        threshold leftActions rightActions true = true ∧
      conflictGate g
        (reducedBeliefAt x baselineX gain lossX 100)
        (reducedBeliefAt y baselineY gain lossY 100)
        threshold leftActions rightActions true = false := by
  exact ⟨hInitiallyOpen,
    reduced_conflict_gate_closed_after_100_steps g x y threshold baselineX
      baselineY gain lossX lossY leftActions rightActions hLossX hLossY
      hBaselineX hBaselineY⟩

theorem example_reduced_conflict_window_opens_then_closes :
    conflictGate exampleConflictGraph
        (reducedBeliefAt (exampleBelief 0 1 .accept)
          (scoreOf 10) (scoreOf 90) 1 0)
        (reducedBeliefAt (exampleBelief 1 2 .accept)
          (scoreOf 10) (scoreOf 90) 1 0)
        (scoreOf 50) [10] [20] true = true ∧
      conflictGate exampleConflictGraph
        (reducedBeliefAt (exampleBelief 0 1 .accept)
          (scoreOf 10) (scoreOf 90) 1 100)
        (reducedBeliefAt (exampleBelief 1 2 .accept)
          (scoreOf 10) (scoreOf 90) 1 100)
        (scoreOf 50) [10] [20] true = false := by
  apply reduced_conflict_window_opens_then_closes_by_100_steps
  · decide
  · decide
  · decide
  · decide
  · decide

end HumanBeliefsSystems
