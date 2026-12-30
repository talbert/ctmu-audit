/-
  An audit of the selection reading of Langan (2017), E.2, pp. 321–322.
  A g x means that g is an adequate ground for x. The domain can include
  proposed grounds that never qualify. No part order, answer, or selection
  rule is implicit in A. E here selects a ground. The equations below do
  not identify an operator with an operand.

  Theorems about all selectors quantify over mathematical functions.
  Additional computational or metaphysical restrictions change that class.
-/
namespace CTMU.Adequacy

variable {X : Type} (A : X → X → Prop) (L : X)

def Total := ∀ x, ∃ g, A g x
def AtMostOne := ∀ g h, A g L → A h L → g = h
def Sound (E : X → X) := ∀ x, A (E x) x
def Idem (E : X → X) := ∀ x, E (E x) = E x
def Transitive := ∀ g h x, A g h → A h x → A g x

-- Every adequate choice at one argument can be extended to a sound
-- selector on all arguments if the rest of the questions have answers.
theorem selectable_iff (g : X) :
    (∃ E, Sound A E ∧ E L = g) ↔ Total A ∧ A g L := by
  constructor
  · rintro ⟨E, ok, picked⟩
    exact ⟨fun x => ⟨E x, ok x⟩, picked ▸ ok L⟩
  · classical
    rintro ⟨total, ground⟩
    let E := fun x => if x = L then g else Classical.choose (total x)
    refine ⟨E, ?_, if_pos rfl⟩
    intro x
    unfold E
    split
    · next eq => exact eq.symm ▸ ground
    · exact Classical.choose_spec (total x)

theorem some_fix_iff (total : Total A) :
    (∃ E, Sound A E ∧ E L = L) ↔ A L L :=
  (selectable_iff A L L).trans ⟨And.right, fun h => ⟨total, h⟩⟩

theorem all_fix_iff (total : Total A) :
    (∀ E, Sound A E → E L = L) ↔ A L L ∧ AtMostOne A L := by
  constructor
  · intro forced
    have only : ∀ g, A g L → g = L := by
      intro g hg
      obtain ⟨E, ok, pick⟩ := (selectable_iff A L g).mpr ⟨total, hg⟩
      exact pick.symm.trans (forced E ok)
    obtain ⟨g, hg⟩ := total L
    exact ⟨(only g hg) ▸ hg, fun a b ha hb => (only a ha).trans (only b hb).symm⟩
  · exact fun ⟨self, unique⟩ E ok => unique _ _ (ok L) self

theorem self_at_output {E : X → X} (ok : Sound A E) (idem : Idem E)
    (x : X) : A (E x) (E x) := by
  have h := ok (E x)
  rw [idem x] at h
  exact h

/- Requiring idempotence changes the range of choices. Every output h
   must explain itself. Selecting g ≠ L at L also removes L from the
   possible outputs everywhere else. The last clause expresses precisely
   this restriction, including when some other target would be stranded. -/
theorem idempotent_pick_iff (g : X) :
    (∃ E, Sound A E ∧ Idem E ∧ E L = g) ↔
    A g L ∧ A g g ∧ (∀ x, ∃ h, A h x ∧ A h h ∧ (h = L → g = L)) := by
  constructor
  · rintro ⟨E, ok, idem, rfl⟩
    have stable := self_at_output A ok idem
    refine ⟨ok L, stable L, fun x => ⟨E x, ok x, stable x, ?_⟩⟩
    intro eq
    exact (congrArg E eq).symm.trans ((idem x).trans eq)
  · classical
    rintro ⟨atL, atG, cover⟩
    let E := fun x => if x = L then g else
      if A x x then x else Classical.choose (cover x)
    have pick : E L = g := if_pos rfl
    have output : ∀ x, A (E x) x ∧ A (E x) (E x) ∧ (E x = L → g = L) := by
      intro x
      by_cases eq : x = L
      · rw [eq, pick]
        exact ⟨atL, atG, id⟩
      · unfold E
        rw [if_neg eq]
        split
        · next h => exact ⟨h, h, fun same => (eq same).elim⟩
        · exact Classical.choose_spec (cover x)
    refine ⟨E, fun x => (output x).1, ?_, pick⟩
    intro x
    by_cases eq : E x = L
    · rw [eq, pick]
      exact (output x).2.2 eq
    · exact (if_neg eq).trans (if_pos (output x).2.1)

-- Transitivity lets g take over every target that used to rely on L.
-- Require a working selector so that this is not a vacuous restriction.
theorem idempotent_range (g : X) (chain : Transitive A)
    (existsE : ∃ E, Sound A E ∧ Idem E) :
    (∃ E, Sound A E ∧ Idem E ∧ E L = g) ↔ A g L ∧ A g g := by
  rw [idempotent_pick_iff]
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · rintro ⟨atL, atG⟩
    obtain ⟨E, ok, idem⟩ := existsE
    refine ⟨atL, atG, ?_⟩
    intro x
    by_cases eq : E x = L
    · exact ⟨g, chain g L x atL (eq ▸ ok x), atG, id⟩
    · exact ⟨E x, ok x, self_at_output A ok idem x, fun h => (eq h).elim⟩

theorem all_idempotent_fix_iff (chain : Transitive A)
    (existsE : ∃ E, Sound A E ∧ Idem E) :
    (∀ E, Sound A E → Idem E → E L = L) ↔
    (∀ g, A g L → A g g → g = L) := by
  constructor
  · intro forced g hg gg
    obtain ⟨E, ok, idem, eq⟩ := (idempotent_range A L g chain existsE).mpr ⟨hg, gg⟩
    exact eq.symm.trans (forced E ok idem)
  · intro only E ok idem
    exact only _ (ok L) (self_at_output A ok idem L)

/- Two rival readings of the ground. In g ⊆ h, g is contained in h.
   Upward closure treats grounds as resources from which an explanation
   can be drawn. Minimality asks which resources have to be used.
   For the intended inclusion reading, use a partial order. The displayed
   implications need no extra order laws. -/
variable (inside : X → X → Prop)

def Internal := ∀ g, A g L → inside g L
def Upward := ∀ g h, A g L → inside g h → A h L
def ExtendToWhole := ∀ g, A g L → inside g L → A L L
def Minimal (g : X) := A g L ∧ ∀ h, A h L → inside h g → h = g

theorem whole_suffices (witness : ∃ g, A g L ∧ inside g L)
    (up : Upward A L inside) : A L L := by
  obtain ⟨g, hg, sub⟩ := witness
  exact up g L hg sub

-- Restricting the upgrade rule to one destination can hide the conclusion.
theorem extension_iff (witness : ∃ g, A g L ∧ inside g L) :
    ExtendToWhole A L inside ↔ A L L := by
  obtain ⟨g, hg, sub⟩ := witness
  exact ⟨fun ext => ext g hg sub, fun self _ _ _ => self⟩

theorem minimal_whole_iff (locality : Internal A L inside) :
    Minimal A L inside L ↔ A L L ∧ AtMostOne A L := by
  constructor
  · rintro ⟨self, minimal⟩
    have only : ∀ g, A g L → g = L := fun g h => minimal g h (locality g h)
    exact ⟨self, fun g h ag ah => (only g ag).trans (only h ah).symm⟩
  · exact fun ⟨self, unique⟩ => ⟨self, fun h ah _ => unique h L ah self⟩

theorem all_fix_iff_minimal (total : Total A) (locality : Internal A L inside) :
    (∀ E, Sound A E → E L = L) ↔ Minimal A L inside L :=
  (all_fix_iff A L total).trans (minimal_whole_iff A L inside locality).symm

/- Finite witnesses. In the first three examples, 0 is a proper part of
   1. In the last two, 0 is contained in 1, which is contained in 2. -/
namespace Examples

def missing (g x : Fin 2) := g = 0 ∧ x = 0

theorem vacuity :
    Internal missing 1 (· ≤ ·) ∧ (¬ ∃ g, missing g 1) ∧
    (¬ ∃ E, Sound missing E) ∧ (∀ E, Sound missing E → E 1 = 1) := by
  have gap : ∀ g, ¬ missing g 1 := fun _ h => (by decide : (1 : Fin 2) ≠ 0) h.2
  have none : ∀ E, ¬ Sound missing E := fun E ok => gap (E 1) (ok 1)
  exact ⟨fun g h => (gap g h).elim, fun ⟨g,h⟩ => gap g h,
    fun ⟨E,h⟩ => none E h, fun E h => (none E h).elim⟩

abbrev justPart (g _x : Fin 2) := g = 0

theorem unique_internal_part :
    Total justPart ∧ Internal justPart 1 (· ≤ ·) ∧ AtMostOne justPart 1 ∧
    Transitive justPart ∧ (∃ E, Sound justPart E ∧ Idem E) ∧
    ¬ justPart 1 1 := by
  refine ⟨fun _ => ⟨0, rfl⟩, fun _ _ => by omega, ?_, fun _ _ _ h _ => h,
    ⟨fun _ => 0, fun _ => rfl, fun _ => rfl⟩, by decide⟩
  intro g h ag ah
  exact Eq.trans ag (Eq.symm ah)

def sufficient (g x : Fin 2) := g = 0 ∨ g = x

-- The same data support two idempotent selectors. Minimality rules out
-- the one which returns the whole at 1.
theorem two_selectors :
    Internal sufficient 1 (· ≤ ·) ∧ Upward sufficient 1 (· ≤ ·) ∧
    Transitive sufficient ∧ sufficient 1 1 ∧
    Sound sufficient id ∧ Idem (@id (Fin 2)) ∧
    Sound sufficient (fun _ => 0) ∧ Idem (fun _ : Fin 2 => 0) ∧
    Minimal sufficient 1 (· ≤ ·) 0 ∧ ¬ Minimal sufficient 1 (· ≤ ·) 1 := by
  refine ⟨fun _ _ => by omega, ?_, ?_, Or.inr rfl,
    fun _ => Or.inr rfl, fun _ => rfl, fun _ => Or.inl rfl, fun _ => rfl,
    ⟨Or.inl rfl, fun _ _ _ => by omega⟩, ?_⟩
  · intro g h _ _
    unfold sufficient
    omega
  · intro g h x gh hx
    rcases gh with part | same
    · exact Or.inl part
    · exact same.symm ▸ hx
  · intro m
    exact (by decide : (0 : Fin 2) ≠ 1) (m.2 0 (Or.inl rfl) (by decide))

abbrev endpoints (g _x : Fin 3) := g ≠ 1

theorem whole_without_upward :
    Total endpoints ∧ Internal endpoints 2 (· ≤ ·) ∧ endpoints 2 2 ∧
    ExtendToWhole endpoints 2 (· ≤ ·) ∧ ¬ Upward endpoints 2 (· ≤ ·) :=
  ⟨fun _ => ⟨0, (by decide : (0 : Fin 3) ≠ 1)⟩, fun _ _ => by omega, by decide, fun _ _ _ => by decide,
    fun up => up 0 1 (by decide) (by decide) rfl⟩

-- Candidate 0 answers 2 and itself. Candidate 2 alone answers 1.
-- An idempotent selector must therefore fix 2. A general selector can
-- choose 0 at 2. Transitivity would also let 0 answer 1.
abbrev reliance (g x : Fin 3) := if x = 1 then g = 2 else g = 0 ∨ g = x

theorem forced_without_transitivity :
    reliance 0 2 ∧ reliance 0 0 ∧ ¬ Transitive reliance ∧
    (∃ E, Sound reliance E ∧ Idem E) ∧
    (∀ E, Sound reliance E → Idem E → E 2 = 2) ∧
    (∃ E, Sound reliance E ∧ E 2 = 0) := by
  let E := fun x : Fin 3 => if x = 1 then (2 : Fin 3) else x
  have ok : Sound reliance E := by
    intro x
    unfold E reliance
    split <;> simp_all
  refine ⟨by decide, by decide,
    fun tr => (by decide : ¬ reliance 0 1) (tr 0 2 1 (by decide) (by decide)),
    ⟨E, ok, ?_⟩, ?_, ?_⟩
  · intro x
    by_cases h : x = 1
    · subst x
      rfl
    · simp [E, h]
  · intro F good idem
    have atOne : F 1 = 2 := good 1
    exact atOne ▸ idem 1
  · exact (selectable_iff reliance 2 0).mpr ⟨fun x => ⟨E x, ok x⟩, by decide⟩

end Examples

#print axioms selectable_iff
#print axioms some_fix_iff
#print axioms all_fix_iff
#print axioms self_at_output
#print axioms idempotent_pick_iff
#print axioms idempotent_range
#print axioms all_idempotent_fix_iff
#print axioms whole_suffices
#print axioms extension_iff
#print axioms minimal_whole_iff
#print axioms all_fix_iff_minimal
#print axioms Examples.vacuity
#print axioms Examples.unique_internal_part
#print axioms Examples.two_selectors
#print axioms Examples.whole_without_upward
#print axioms Examples.forced_without_transitivity

end CTMU.Adequacy
