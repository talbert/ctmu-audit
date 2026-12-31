/-
  Phase 16. One reading of "absolute priority" (2002, p. 42).
  The audit supplies a common type for reality and candidate acts.
  prior x y means that y constitutively presupposes x. This is a
  preorder, allowing mutual support without an earlier moment.
  S a means that act a selects the existence of the whole.
-/
namespace CTMU.Priority

structure Frame (T : Type) where
  whole : T
  inside : T → Prop
  prior : T → T → Prop
  refl : ∀ x, prior x x
  trans : ∀ {x y z}, prior x y → prior y z → prior x z
  first : ∀ x, inside x → prior whole x

variable {T : Type} (d : Frame T) (S : T → Prop)

def Eligible := ∀ a, S a → d.inside a ∧ d.prior a d.whole

def SameProfile (x y : T) :=
  (∀ z, d.prior z x ↔ d.prior z y) ∧ (∀ z, d.prior x z ↔ d.prior y z)

theorem profile_iff (x y : T) :
    SameProfile d x y ↔ d.prior x y ∧ d.prior y x := by
  constructor
  · exact fun h => ⟨(h.1 x).mp (d.refl x), (h.1 y).mpr (d.refl y)⟩
  · rintro ⟨xy,yx⟩
    exact ⟨fun _ => ⟨fun h => d.trans h xy, fun h => d.trans h yx⟩,
           fun _ => ⟨fun h => d.trans yx h, fun h => d.trans xy h⟩⟩

theorem selector_profile (ok : Eligible d S) {a : T} (ha : S a) :
    SameProfile d a d.whole :=
  (profile_iff d _ _).mpr ⟨(ok a ha).2, d.first a (ok a ha).1⟩

-- Local antisymmetry with the whole, only for internal candidates.
def Separated :=
  ∀ a, d.inside a → d.prior a d.whole → d.prior d.whole a → a = d.whole

theorem each_is_whole (sep : Separated d) (ok : Eligible d S) :
    ∀ a, S a → a = d.whole :=
  fun a h => sep a (ok a h).1 (ok a h).2 (d.first a (ok a h).1)

-- Exact for claims uniform over all nonempty eligible interpretations
-- of selection. Necessity uses singleton roles, unavailable if the
-- source supplies constraints that restrict the choice of S.
theorem uniform_iff :
    (∀ P, Eligible d P → (∃ a, P a) → P d.whole) ↔ Separated d := by
  constructor
  · intro all a inside before _
    have ok : Eligible d (fun x => x = a) := by
      rintro _ rfl
      exact ⟨inside,before⟩
    exact (all _ ok ⟨a,rfl⟩).symm
  · rintro sep P ok ⟨a,h⟩
    exact each_is_whole d P sep ok a h ▸ h

-- For one fixed predicate, a different positive route. Require that
-- selection depend only on priority profiles, and supply an actual act.
def Invariant := ∀ x y, SameProfile d x y → (S x ↔ S y)

theorem whole_selects (ok : Eligible d S) (acts : ∃ a, S a)
    (inv : Invariant d S) : S d.whole := by
  obtain ⟨a,h⟩ := acts
  exact (inv a _ (selector_profile d S ok h)).mp h

theorem each_iff_unique (ok : Eligible d S) (acts : ∃ a, S a)
    (inv : Invariant d S) :
    (∀ a, S a → a = d.whole) ↔ (∀ a b, S a → S b → a = b) :=
  ⟨fun eq a b ha hb => (eq a ha).trans (eq b hb).symm,
   fun one a ha => one a _ ha (whole_selects d S ok acts inv)⟩

-- Three internal items. Whole 0 and act 1 precede each other and
-- item 2. The latter is strictly downstream, so the order is nontrivial.
def level (x : Fin 3) : Nat := if x = 2 then 1 else 0

def exampleFrame : Frame (Fin 3) where
  whole := 0
  inside _ := True
  prior x y := level x ≤ level y
  refl _ := Nat.le_refl _
  trans := Nat.le_trans
  first x _ := Nat.zero_le (level x)

def lone (x : Fin 3) := x = 1

theorem distinct_act :
    (∀ x, exampleFrame.inside x) ∧ ¬ exampleFrame.prior 2 0 ∧
    Eligible exampleFrame lone ∧ lone 1 ∧
    (∀ a b, lone a → lone b → a = b) ∧
    SameProfile exampleFrame 1 0 ∧ ¬ lone 0 ∧ ¬ Separated exampleFrame := by
  have ok : Eligible exampleFrame lone := by
    intro a h
    change a = 1 at h
    subst a
    exact ⟨trivial,Nat.le_refl 0⟩
  refine ⟨fun _ => trivial, Nat.not_succ_le_zero 0, ok, rfl,
          fun _ _ ha hb => Eq.trans ha (Eq.symm hb), selector_profile _ _ ok rfl,
          by unfold lone; decide, ?_⟩
  intro sep
  exact (by decide : (1 : Fin 3) ≠ 0) (each_is_whole _ _ sep ok 1 rfl)

-- Same preorder, now grant selection to every item on the first level.
def joint (x : Fin 3) := level x = 0

theorem shared_role :
    Eligible exampleFrame joint ∧ Invariant exampleFrame joint ∧
    joint 0 ∧ joint 1 ∧ ¬ (∀ a, joint a → a = exampleFrame.whole) := by
  have ok : Eligible exampleFrame joint :=
    fun _ h => ⟨trivial,Nat.le_of_eq h⟩
  have inv : Invariant exampleFrame joint := by
    intro x y same
    obtain ⟨xy,yx⟩ := (profile_iff _ _ _).mp same
    have eq : level x = level y := Nat.le_antisymm xy yx
    unfold joint
    rw [eq]
  exact ⟨ok, inv, whole_selects _ _ ok ⟨1,rfl⟩ inv, rfl,
         fun all => (by decide : (1 : Fin 3) ≠ 0) (all 1 rfl)⟩

-- Separating the first two levels gives a consistent case in which
-- every nonempty eligible role has to include the whole.
def ranked : Frame (Fin 3) where
  whole := 0
  inside _ := True
  prior x y := x.val ≤ y.val
  refl _ := Nat.le_refl _
  trans := Nat.le_trans
  first x _ := Nat.zero_le x.val

theorem separated_case :
    Separated ranked ∧ Eligible ranked (fun x => x = 0) ∧
    (∀ P, Eligible ranked P → (∃ a, P a) → P ranked.whole) := by
  have sep : Separated ranked := fun _ _ xy yx => Fin.ext (Nat.le_antisymm xy yx)
  refine ⟨sep, ?_, (uniform_iff ranked).mpr sep⟩
  rintro _ rfl
  exact ⟨trivial, ranked.refl _⟩

#print axioms profile_iff
#print axioms selector_profile
#print axioms each_is_whole
#print axioms uniform_iff
#print axioms whole_selects
#print axioms each_iff_unique
#print axioms distinct_act
#print axioms shared_role
#print axioms separated_case

end CTMU.Priority
