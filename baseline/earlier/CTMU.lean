/-
Five local tests of arguments from Curt Jaimungal's interview with Chris
Langan (YouTube N-bRM1kYuNA). Run with Lean 4 using   lean CTMU.lean
No Mathlib required. All philosophical premises are explicit parameters.
These tests concern the readings given below, not the whole CTMU.
-/
namespace CTMU

/- 32:40–33:00, 34:06–34:21 and 38:16–38:35
   A proposed planning interpretation of telic recursion. A goal constrains
   possible present choices. We choose a fixed number of actions and an
   ordinary transition relation. No physical influence from the future
   is assumed. The accompanying Prolog example adds costs and chooses a plan.
-/
namespace Planning
variable {α : Type}

-- Forward description of a path from x to z in exactly n steps.
inductive Path (step : α → α → Prop) : Nat → α → α → Prop where
  | stop (x : α) : Path step 0 x x
  | move {n : Nat} {x y z : α} :
      step x y → Path step n y z → Path step (n + 1) x z

-- Backward description. Start with the goal states. At each round, take
-- their predecessors, i.e., the states from which a step can reach them.
def viable (step : α → α → Prop) (goal : α → Prop) : Nat → α → Prop
  | 0, x => goal x
  | n + 1, x => ∃ y, step x y ∧ viable step goal n y

theorem viable_iff_path (step : α → α → Prop) (goal : α → Prop)
    (n : Nat) (x : α) :
    viable step goal n x ↔ ∃ z, Path step n x z ∧ goal z := by
  induction n generalizing x with
  | zero =>
    constructor
    · intro hx
      exact ⟨x, .stop x, hx⟩
    · rintro ⟨z, path, hz⟩
      cases path
      exact hz
  | succ n ih =>
    constructor
    · rintro ⟨y, edge, rest⟩
      obtain ⟨z, path, hz⟩ := (ih y).mp rest
      exact ⟨z, .move edge path, hz⟩
    · rintro ⟨z, path, hz⟩
      cases path with
      | move edge rest => exact ⟨_, edge, (ih _).mpr ⟨z, rest, hz⟩⟩
end Planning

/- 25:39–25:53 and 1:03:35–1:03:55
   A candidate is something we can discuss. Inside x means x is real.
   Affects x means x affects reality. Explains x means x explains why
   reality as a whole exists. We distinguish explanation from influence.
-/
section Closure
variable {α : Type} (Inside Affects Explains : α → Prop)

def Closed (inside relevant : α → Prop) : Prop :=
  ∀ x, relevant x → inside x

def InternalExplanation (inside explains : α → Prop) : Prop :=
  ∃ x, inside x ∧ explains x

theorem no_outside_influence (closed : Closed Inside Affects)
    (x : α) (outside : ¬ Inside x) : ¬ Affects x :=
  fun acts => outside (closed x acts)

-- Even granting that every explanation must influence reality, the
-- existence of an internal explanation is equivalent to the existence
-- of some explanation. Closure supplies its location, not its existence.
theorem internal_iff_some_explanation (closed : Closed Inside Affects)
    (bridge : ∀ x, Explains x → Affects x) :
    InternalExplanation Inside Explains ↔ ∃ x, Explains x := by
  constructor
  · intro h
    obtain ⟨x, _, explains⟩ := h
    exact ⟨x, explains⟩
  · intro h
    obtain ⟨x, explains⟩ := h
    exact ⟨x, closed x (bridge x explains), explains⟩

-- An internal influence exists. Keep that fact fixed while varying whether
-- anything explains the whole. Both assignments respect the bridge.
inductive Candidate where
  | active
  | inactive
  | outsider

def isReal (x : Candidate) : Prop := x ≠ .outsider
def influences (x : Candidate) : Prop := x = .active

def respectsBridge (e : Candidate → Prop) : Prop := ∀ x, e x → influences x

theorem closure_leaves_explanation_open :
    Closed isReal influences ∧
    (∃ x, influences x) ∧
    (∃ e, respectsBridge e ∧ ¬ InternalExplanation isReal e) ∧
    (∃ e, respectsBridge e ∧ InternalExplanation isReal e) := by
  have activeReal : isReal .active := by intro h; cases h
  have closed : Closed isReal influences := by
    intro x hx
    change x = .active at hx
    exact hx.symm ▸ activeReal
  refine ⟨closed, ⟨.active, rfl⟩, ?_, ?_⟩
  · refine ⟨fun _ => False, fun _ h => False.elim h, ?_⟩
    intro h
    obtain ⟨_, _, impossible⟩ := h
    exact impossible
  · exact ⟨influences, fun _ h => h, ⟨.active, activeReal, rfl⟩⟩
end Closure

/- 21:37–21:59
   Read "correspond" as "causally linked in at least one direction".
   Read causal symmetry as the converse of each causal edge. This is
   a claim about pairs of events, not time-reversal invariance of laws.
-/
section Symmetry
variable {α : Type}
def Symmetric (r : α → α → Prop) : Prop := ∀ x y, r x y → r y x
def Linked (r : α → α → Prop) (x y : α) : Prop := r x y ∨ r y x

theorem link_symmetric (r : α → α → Prop) : Symmetric (Linked r) :=
  fun _ _ h => h.elim Or.inr Or.inl

inductive Event where
  | press
  | flash

def causes (x y : Event) : Prop := x = .press ∧ y = .flash

theorem connection_without_reverse_cause :
    Symmetric (Linked causes) ∧ ¬ Symmetric causes := by
  refine ⟨link_symmetric causes, ?_⟩
  intro reverse
  have h := reverse .press .flash ⟨rfl, rfl⟩
  cases h.1
end Symmetry

/- 3:18:21–3:19:22
   "Conscious" means the generic form Langan attributes to each quantum.
   The last implication is a separate premise. It could instead be made a
   definition, in which case its interpretation would be the central issue.
-/
section Recognition
variable {α : Type} (Quantum Syntactor Recognizes Conscious : α → Prop)

theorem generic_consciousness
    (units : ∀ x, Quantum x → Syntactor x)
    (process : ∀ x, Syntactor x → Recognizes x)
    (bridge : ∀ x, Syntactor x → Recognizes x → Conscious x) :
    ∀ x, Quantum x → Conscious x :=
  fun x q => bridge x (units x q) (process x (units x q))

-- One abstract unit. All processing premises hold. Consciousness remains
-- unconstrained unless we add a principle connecting it to processing.
theorem recognition_alone_insufficient :
    ∃ q s r c : Unit → Prop,
      (∀ x, q x → s x) ∧ (∀ x, s x → r x) ∧ (∃ x, q x ∧ ¬ c x) :=
  ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => False,
    fun _ h => h, fun _ h => h, ⟨(), True.intro, fun h => h⟩⟩
end Recognition

/- 3:26:12–3:27:10
   On the pairwise reading, two distinct infinite bit streams can be
   distinguished at a finite index. No enumeration covers them all.
   A unique finite *name* for every stream would be a stronger condition.
-/
namespace Streams
abbrev Bits := Nat → Bool

theorem pairwise_distinguishable (a b : Bits) (hne : a ≠ b) :
    ∃ n, a n ≠ b n := by
  apply Classical.byContradiction
  intro noWitness
  apply hne
  funext n
  exact Classical.byContradiction (fun h => noWitness ⟨n, h⟩)

def diagonal (rows : Nat → Bits) : Bits := fun n => !(rows n n)

theorem no_enumeration : ¬ ∃ rows : Nat → Bits, ∀ s : Bits, ∃ n, rows n = s := by
  intro h
  obtain ⟨rows, covers⟩ := h
  obtain ⟨n, hn⟩ := covers (diagonal rows)
  have clash : rows n n = !(rows n n) := congrFun hn n
  cases hbit : rows n n <;> rw [hbit] at clash <;> cases clash
end Streams

#print axioms Planning.viable_iff_path
#print axioms no_outside_influence
#print axioms internal_iff_some_explanation
#print axioms closure_leaves_explanation_open
#print axioms link_symmetric
#print axioms connection_without_reverse_cause
#print axioms generic_consciousness
#print axioms recognition_alone_insufficient
#print axioms Streams.pairwise_distinguishable
#print axioms Streams.no_enumeration
end CTMU
