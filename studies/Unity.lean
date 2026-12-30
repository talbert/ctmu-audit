/-
2002, pp. 22–24. One reconstruction of descriptive inclusion and
global coherence. An instance carries every rule in its description.
The overlap test distinguishes a shared syntax of constraint from a
single compatible realization. No claim about CTMU geometry is assumed.
-/
namespace CTMU.Unity
variable {I R : Type}
def common (has : I → R → Prop) (parts : I → Prop) (r : R) :=
  ∀ i, parts i → has i r
def instances (has : I → R → Prop) (rules : R → Prop) (i : I) :=
  ∀ r, rules r → has i r
theorem duality (has : I → R → Prop) (parts : I → Prop) (rules : R → Prop) :
    (∀ i, parts i → instances has rules i) ↔ (∀ r, rules r → common has parts r) :=
  ⟨fun h r hr i hi => h i hi r hr, fun h i hi r hr => h r hr i hi⟩

-- More instances leave no more shared properties.
theorem reverses (has : I → R → Prop) (s t : I → Prop)
    (incl : ∀ i, s i → t i) : ∀ r, common has t r → common has s r :=
  fun _ h i hi => h i (incl i hi)

-- Positive gluing theorem. Each local witness commits to a Boolean value
-- only where it has a view. Simultaneous agreement on overlaps suffices.
variable {V P : Type}
def Agrees (sees : P → V → Prop) (localValue : P → V → Bool) :=
  ∀ p q v, sees p v → sees q v → localValue p v = localValue q v

def Glues (sees : P → V → Prop) (localValue : P → V → Bool) :=
  ∃ globalValue : V → Bool, ∀ p v, sees p v → globalValue v = localValue p v

theorem gluing (sees : P → V → Prop) (localValue : P → V → Bool) :
    Agrees sees localValue ↔ Glues sees localValue := by
  classical
  constructor
  · intro h
    refine ⟨fun v => decide (∃ p, sees p v ∧ localValue p v = true), ?_⟩
    intro p v hp
    cases val : localValue p v with
    | true => exact decide_eq_true ⟨p, hp, val⟩
    | false =>
      apply decide_eq_false
      rintro ⟨q, hq, ht⟩
      have bad := (val.symm.trans (h p q v hp hq)).trans ht
      cases bad
  · rintro ⟨g, hg⟩ p q v hp hq
    exact (hg p v hp).symm.trans (hg q v hq)

-- A weaker reading. Each pair can find SOME mutually compatible values.
-- Three instances of the very same Boolean rule on a triangle.
inductive Edge where | ab | bc | ca
open Edge
def ok : Edge → Bool → Bool → Bool → Prop
  | ab, x, y, _ => x ≠ y
  | bc, _, y, z => y ≠ z
  | ca, x, _, z => z ≠ x

theorem pairwise :
    ∀ p q, ∃ x y z, ok p x y z ∧ ok q x y z := by
  intro p q
  cases p <;> cases q
  all_goals first
    | exact ⟨false,true,false, by unfold ok; decide⟩
    | exact ⟨false,true,true, by unfold ok; decide⟩
    | exact ⟨true,true,false, by unfold ok; decide⟩

theorem no_global : ¬ ∃ x y z, ∀ p, ok p x y z := by
  rintro ⟨x,y,z,h⟩
  have bad : ¬ (ok ab x y z ∧ ok bc x y z ∧ ok ca x y z) := by
    cases x <;> cases y <;> cases z <;> unfold ok <;> decide
  exact bad ⟨h ab, h bc, h ca⟩
#print axioms duality
#print axioms reverses
#print axioms gluing
#print axioms pairwise
#print axioms no_global
end CTMU.Unity
