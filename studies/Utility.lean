/-
  Phase 17. Which outcomes can be excluded by ordinal comparisons alone?
  Higher natural numbers mean higher rank. Only order and ties matter.
  All assignments respecting the stated constraints are allowed.
-/
namespace CTMU.Utility

structure Rules (X : Type) where
  weak : X → X → Prop
  strict : X → X → Prop

variable {X : Type} {r : Rules X} {x y : X} {u : X → Nat} {m : Nat}

def Edge (r : Rules X) (a b : X) := r.weak a b ∨ r.strict a b

inductive Reach (r : Rules X) (a : X) : X → Prop where
  | refl : Reach r a a
  | step {b c : X} : Reach r a b → Edge r b c → Reach r a c

structure Fits (r : Rules X) (u : X → Nat) : Prop where
  weak : ∀ a b, r.weak a b → u a ≤ u b
  strict : ∀ a b, r.strict a b → u a < u b

def Top (u : X → Nat) (x : X) := ∀ y, u y ≤ u x
def Sole (u : X → Nat) (x : X) := ∀ y, y ≠ x → u y < u x
def Coherent (r : Rules X) := ∃ u m, Fits r u ∧ ∀ x, u x ≤ m
def Outdone (r : Rules X) (x : X) := ∃ a b, Reach r x a ∧ r.strict a b

theorem nondecreasing (ok : Fits r u) (p : Reach r x y) : u x ≤ u y := by
  induction p with
  | refl => exact Nat.le_refl _
  | step _ h ih =>
    cases h with
    | inl w => exact Nat.le_trans ih (ok.weak _ _ w)
    | inr s => exact Nat.le_trans ih (Nat.le_of_lt (ok.strict _ _ s))

theorem excludes (ok : Fits r u) (h : Outdone r x) : ¬ Top u x := by
  obtain ⟨a,b,p,s⟩ := h
  exact fun t => Nat.not_lt_of_ge (t b)
    (Nat.lt_of_le_of_lt (nondecreasing ok p) (ok.strict a b s))

-- Lift every vertex reachable from x above the old ceiling. Collapsing
-- this upper region into a tie is allowed only if it has no strict edge.
noncomputable def liftRanks (r : Rules X) (x : X) (u : X → Nat)
    (m : Nat) (tie : Bool) : X → Nat := by
  classical
  exact fun y => if Reach r x y then m + 1 + (if tie then 0 else u y) else u y

theorem lift_fits (ok : Fits r u) (bound : ∀ y, u y ≤ m)
    (tie : Bool) (safe : tie = true → ¬ Outdone r x) :
    Fits r (liftRanks r x u m tie) := by
  classical
  constructor
  · intro a b w
    have le := ok.weak a b w
    have ba := bound a
    by_cases ha : Reach r x a
    · have hb := ha.step (Or.inl w)
      cases tie <;> simp [liftRanks,ha,hb,le]
    · by_cases hb : Reach r x b <;> simp [liftRanks,ha,hb] <;> omega
  · intro a b s
    have lt := ok.strict a b s
    have ba := bound a
    by_cases ha : Reach r x a
    · have hb := ha.step (Or.inr s)
      cases tie with
      | true => exact (safe rfl ⟨a,b,ha,s⟩).elim
      | false => simp [liftRanks,ha,hb,lt]
    · by_cases hb : Reach r x b <;> simp [liftRanks,ha,hb] <;> omega

theorem possible_iff (c : Coherent r) :
    (∃ v, Fits r v ∧ Top v x) ↔ ¬ Outdone r x := by
  constructor
  · exact fun ⟨_,ok,t⟩ h => excludes ok h t
  · intro h
    obtain ⟨v,b,ok,bound⟩ := c
    refine ⟨_,lift_fits ok bound true (fun _ => h),?_⟩
    intro a
    have ba := bound a
    by_cases p : Reach r x a <;> simp [liftRanks,p,Reach.refl] <;> omega

theorem sole_iff (c : Coherent r) :
    (∃ v, Fits r v ∧ Sole v x) ↔ ∀ y, Reach r x y → y = x := by
  constructor
  · rintro ⟨_,ok,s⟩ a p
    exact Classical.byContradiction fun ne =>
      Nat.not_lt_of_ge (nondecreasing ok p) (s a ne)
  · intro h
    obtain ⟨v,b,ok,bound⟩ := c
    refine ⟨_,lift_fits (x := x) ok bound false (by simp),?_⟩
    intro a ne
    have ha : ¬ Reach r x a := fun p => ne (h a p)
    have ba := bound a
    simp [liftRanks,ha,Reach.refl]
    omega

theorem forced_iff (c : Coherent r) :
    (∀ v, Fits r v → Top v x) ↔ ∀ y, Reach r y x := by
  constructor
  · intro h a
    apply Classical.byContradiction
    intro ha
    obtain ⟨v,b,ok,bound⟩ := c
    have bad := h _ (lift_fits (x := a) ok bound false (by simp)) a
    have bx := bound x
    simp [liftRanks,ha,Reach.refl] at bad
    omega
  · exact fun h _ ok a => nondecreasing ok (h a)

-- A form and its comparisons may be determined together. No assumption
-- about which comes first in time is needed.
def Compatible (rules : X → Rules X) (x : X) :=
  ∃ v, Fits (rules x) v ∧ Top v x

theorem joint_iff (rules : X → Rules X) (c : Coherent (rules x)) :
    Compatible rules x ↔ ¬ Outdone (rules x) x := possible_iff c

-- Control case. Conditional on form x, all other forms rank below f x.
-- The same function f applies to every proposal.
def prefer (f : X → X) (x : X) : Rules X where
  weak _ _ := False
  strict a b := a ≠ f x ∧ b = f x

theorem prefer_coherent (f : X → X) (a : X) : Coherent (prefer f a) := by
  classical
  refine ⟨fun z => if z = f a then 1 else 0, 1, ⟨?_,?_⟩,?_⟩
  · exact fun _ _ h => False.elim h
  · rintro i j ⟨hi,hj⟩
    simp [hi,hj]
  · intro z
    by_cases h : z = f a <;> simp [h]

theorem prefer_iff (f : X → X) : Compatible (prefer f) x ↔ f x = x := by
  constructor
  · rintro ⟨v,ok,t⟩
    exact Classical.byContradiction fun ne =>
      Nat.not_lt_of_ge (t (f x)) (ok.strict x (f x) ⟨Ne.symm ne,rfl⟩)
  · intro eq
    obtain ⟨v,_,ok,_⟩ := prefer_coherent f x
    refine ⟨v,ok,fun a => ?_⟩
    by_cases ha : a = f x
    · exact Nat.le_of_eq (congrArg v (ha.trans eq))
    · exact Nat.le_of_lt (ok.strict a x ⟨ha,eq.symm⟩)

theorem joint_examples :
    (∀ a : Bool, Compatible (prefer id) a) ∧
    (∀ a : Bool, Compatible (prefer (fun _ => true)) a ↔ a = true) ∧
    ¬ ∃ a : Bool, Compatible (prefer Bool.not) a := by
  refine ⟨fun _ => (prefer_iff id).mpr rfl,?_,?_⟩
  · intro a
    rw [prefer_iff, eq_comm]
  · rintro ⟨a,h⟩
    have h' := (prefer_iff Bool.not).mp h
    cases a <;> contradiction

#print axioms nondecreasing
#print axioms excludes
#print axioms lift_fits
#print axioms possible_iff
#print axioms sole_iff
#print axioms forced_iff
#print axioms joint_iff
#print axioms prefer_coherent
#print axioms prefer_iff
#print axioms joint_examples

end CTMU.Utility
