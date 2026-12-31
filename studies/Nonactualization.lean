/-
  Phase 17. A total preorder on the possible forms records all comparisons,
  including ties. The audit adds Option.none as a possible competitor.
  Neither the extra option nor exact maximization is attributed to Langan.
  There is no numerical zero, and no assumed time ordering.
-/
namespace CTMU.Nonactualization

structure Ranking (T : Type) where
  le : T → T → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  total : ∀ x y, le x y ∨ le y x

variable {F : Type} (r : Ranking F) (e : Ranking (Option F))

def Top (x : F) := ∀ y, r.le y x
def Preserves := ∀ x y, e.le (some x) (some y) ↔ r.le x y
def Beats (x : F) := e.le none (some x) ∧ ¬ e.le (some x) none

-- A solution is required, so a failure of attainment cannot count as
-- establishing that every optimum is realized in the form of some x.
def ForcesForm := (∃ z, Top e z) ∧ ∀ z, Top e z → z ≠ none

theorem top_form (ok : Preserves r e) (x : F) :
    Top e (some x) ↔ Top r x ∧ e.le none (some x) := by
  constructor
  · exact fun h => ⟨fun y => (ok y x).mp (h (some y)), h none⟩
  · rintro ⟨h,above⟩ (_|y)
    · exact above
    · exact (ok y x).mpr (h y)

theorem forces_iff (ok : Preserves r e) :
    ForcesForm e ↔ ∃ x, Top r x ∧ Beats e x := by
  constructor
  · rintro ⟨⟨_|x,h⟩,all⟩
    · exact (all none h rfl).elim
    · have pair := (top_form r e ok x).mp h
      exact ⟨x,pair.1,pair.2,fun below =>
        all none (fun y => e.trans (h y) below) rfl⟩
  · rintro ⟨x,best,above,strict⟩
    refine ⟨⟨some x,(top_form r e ok x).mpr ⟨best,above⟩⟩,?_⟩
    rintro _ h rfl
    exact strict (h (some x))

-- In particular, once a best form exists it suffices that *any* form
-- strictly outrank none. That comparison is additional information.
theorem comparison_iff (ok : Preserves r e) :
    ForcesForm e ↔ (∃ x, Top r x) ∧ (∃ x, Beats e x) := by
  rw [forces_iff r e ok]
  constructor
  · exact fun ⟨x,h,b⟩ => ⟨⟨x,h⟩,⟨x,b⟩⟩
  · rintro ⟨⟨x,top⟩,⟨y,above,strict⟩⟩
    have le := (ok y x).mpr (top y)
    exact ⟨x,top,e.trans above le,fun h => strict (e.trans le h)⟩

-- Extend the same ranking by placing none above or below every form.
def extreme (high : Bool) : Ranking (Option F) where
  le
    | none, none => True
    | none, some _ => high = false
    | some _, none => high = true
    | some x, some y => r.le x y
  refl := by rintro (_|x); exact trivial; exact r.refl x
  trans := by
    rintro (_|x) (_|y) (_|z) h k <;> cases high <;> simp_all
    all_goals exact r.trans h k
  total := by
    rintro (_|x) (_|y) <;> cases high <;> simp
    all_goals exact r.total x y

theorem extreme_preserves (high : Bool) : Preserves r (extreme r high) :=
  fun _ _ => Iff.rfl

theorem high_only (z : Option F) : Top (extreme r true) z ↔ z = none := by
  cases z with
  | none =>
    exact ⟨fun _ => rfl,fun _ => by rintro (_|x); exact trivial; rfl⟩
  | some x =>
    rw [top_form r _ (extreme_preserves r true)]
    simp [extreme]

theorem low_forms (a : F) (z : Option F) :
    Top (extreme r false) z ↔ ∃ x, z = some x ∧ Top r x := by
  cases z with
  | none =>
    exact ⟨fun h => False.elim (Bool.false_ne_true (h (some a))),
      by rintro ⟨x,h,_⟩; cases h⟩
  | some x =>
    rw [top_form r _ (extreme_preserves r false)]
    simp [extreme]

-- Give none the rank of a named form. If that form is best,
-- none ties with every best form and has exactly the same comparisons.
def copied (a : F) : Ranking (Option F) where
  le x y := r.le (x.getD a) (y.getD a)
  refl _ := r.refl _
  trans := r.trans
  total _ _ := r.total _ _

theorem copied_preserves (a : F) : Preserves r (copied r a) :=
  fun _ _ => Iff.rfl

theorem tie_at_top {a : F} (best : Top r a) :
    Top (copied r a) none ∧
    (∀ x, Top (copied r a) (some x) ↔ Top r x) ∧
    ¬ ForcesForm (copied r a) := by
  have nullTop : Top (copied r a) none := fun y => best (y.getD a)
  refine ⟨nullTop,fun x => ?_,fun f => f.2 none nullTop rfl⟩
  rw [top_form r _ (copied_preserves r a)]
  exact ⟨And.left,fun h => ⟨h,h a⟩⟩

-- The natural numbers have no maximum. Even putting none below
-- every number cannot yield a winning number under exact maximization.
def increasing : Ranking Nat where
  le := Nat.le
  refl := Nat.le_refl
  trans := Nat.le_trans
  total := Nat.le_total

theorem unattained :
    (∀ n, Beats (extreme increasing false) n) ∧
    ¬ ∃ z, Top (extreme increasing false) z := by
  refine ⟨fun _ => ⟨rfl,Bool.false_ne_true⟩,?_⟩
  rintro ⟨z,h⟩
  obtain ⟨n,_,best⟩ := (low_forms increasing 0 z).mp h
  exact Nat.not_succ_le_self n (best (n+1))

-- A predicate marks which options are selected. An empty predicate
-- (no selection) is different from selecting the option none.
def OptimalOnly (chosen : Option F → Prop) := ∀ z, chosen z → Top e z

theorem silent :
    ∃ chosen, OptimalOnly e chosen ∧ ¬ ∃ z, chosen z :=
  ⟨fun _ => False, fun _ h => False.elim h, fun ⟨_,h⟩ => h⟩

theorem gives_form (force : ForcesForm e) (chosen : Option F → Prop)
    (sound : OptimalOnly e chosen) (acts : ∃ z, chosen z) :
    ∃ x, chosen (some x) := by
  obtain ⟨_|x,h⟩ := acts
  · exact (force.2 none (sound none h) rfl).elim
  · exact ⟨x,h⟩

-- For an attained optimum, test every nonempty optimal selection.
-- If none is itself a winner, choosing just none defeats the guarantee.
theorem guarantee_iff (attained : ∃ z, Top e z) :
    (∀ chosen, OptimalOnly e chosen → (∃ z, chosen z) → ∃ x, chosen (some x))
      ↔ ForcesForm e := by
  constructor
  · intro all
    refine ⟨attained, ?_⟩
    rintro _ h rfl
    obtain ⟨x,bad⟩ := all (fun z => z = none)
      (by rintro _ rfl; exact h) ⟨none,rfl⟩
    contradiction
  · exact gives_form e

#print axioms silent
#print axioms gives_form
#print axioms guarantee_iff
#print axioms top_form
#print axioms forces_iff
#print axioms comparison_iff
#print axioms extreme_preserves
#print axioms high_only
#print axioms low_forms
#print axioms copied_preserves
#print axioms tie_at_top
#print axioms unattained

end CTMU.Nonactualization
