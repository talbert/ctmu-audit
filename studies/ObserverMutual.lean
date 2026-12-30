/-
  Phase 13. Two participants update each other simultaneously. A pair
  gives their states, so equal entries can still describe two participants.
  After preparation there is no intervention. At each tick each incoming
  state acts on its partner's old state. The observer's memory is passive.
-/
namespace CTMU.ObserverMutual

section General
variable {X : Type} (t u : X → X → X)

def tick (p : X × X) : X × X := (t p.2 p.1, t p.1 p.2)

def atTime (p : X × X) : Nat → X × X
  | 0 => p
  | n+1 => tick t (atTime p n)

-- This direction of phase 12's reciprocal test E suffices.
def Reciprocal := ∀ x y, t x y = t y x → x = y

def OffDiagonal := ∀ x y, x ≠ y → t x y = u x y

theorem separate (h : Reciprocal t) {p : X × X} (diff : p.1 ≠ p.2) (n : Nat) :
    (atTime t p n).1 ≠ (atTime t p n).2 := by
  induction n with
  | zero => exact diff
  | succ n ih => exact fun same => ih (h _ _ same.symm)

-- Agreement off the diagonal suffices when the first rule keeps it out of reach.
theorem same_trajectory (h : Reciprocal t) (off : OffDiagonal t u)
    {p : X × X} (diff : p.1 ≠ p.2) (n : Nat) :
    atTime t p n = atTime u p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have d := separate t h diff n
    change tick t (atTime t p n) = tick u (atTime u p n)
    rw [← ih]
    exact Prod.ext (off _ _ (Ne.symm d)) (off _ _ d)

theorem together (x : X) (n : Nat) :
    (atTime t (x,x) n).1 = (atTime t (x,x) n).2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [atTime, tick, ih]

variable [DecidableEq X]

def changes (p : X × X) (n : Nat) : Bool × Bool :=
  let q := atTime t p n
  let r := tick t q
  (decide (r.1 ≠ q.1), decide (r.2 ≠ q.2))

def returned (p : X × X) (n : Nat) : Bool := decide ((atTime t p n).1 = p.1)

theorem both_change (move : ∀ x, t x x ≠ x) (x : X) (n : Nat) :
    changes t (x,x) n = (true,true) := by
  simp only [changes, tick, together t x n]
  exact Prod.ext (decide_eq_true (move _)) (decide_eq_true (move _))

theorem same_changes (h : Reciprocal t) (off : OffDiagonal t u)
    (mt : ∀ x, t x x ≠ x) (mu : ∀ x, u x x ≠ x) (p : X × X) (n : Nat) :
    changes t p n = changes u p n := by
  obtain ⟨x,y⟩ := p
  by_cases eq : x = y
  · subst y
    rw [both_change t mt, both_change u mu]
  · have paths := same_trajectory t u h off (p := (x,y)) eq
    have next : tick t (atTime t (x,y) n) = tick u (atTime u (x,y) n) := paths (n+1)
    simp only [changes, next]
    rw [paths n]

end General

-- Rows 112 / 021 / 100 and 212 / 021 / 100 from phase 12.
abbrev C := Fin 3

def op (e : Bool) (a x : C) : C :=
  if a = 0 then (if x = 0 then (if e then 2 else 1) else x)
  else if a = 1 then (if x = 0 then 0 else if x = 1 then 2 else 1)
  else if x = 0 then 1 else 0

abbrev L := op false
abbrev R := op true

theorem hypotheses : Reciprocal L ∧ OffDiagonal L R ∧
    (∀ x, L x x ≠ x) ∧ (∀ x, R x x ≠ x) := by
  unfold Reciprocal OffDiagonal
  decide

-- Even the full sequence of both change indicators agrees from every start.
theorem flags (p : C × C) (n : Nat) : changes L p n = changes R p n :=
  same_changes L R hypotheses.1 hypotheses.2.1 hypotheses.2.2.1 hypotheses.2.2.2 p n

-- With different starting values even perfect access to the two evolving
-- states leaves the rules indistinguishable.
theorem unequal {p : C × C} (diff : p.1 ≠ p.2) (n : Nat) :
    atTime L p n = atTime R p n :=
  same_trajectory L R hypotheses.1 hypotheses.2.1 diff n

-- Comparing to the initial local value is different from comparing to
-- the previous value. A calibrated readout of the whole pair is unnecessary.
theorem two_ticks :
    returned L (0,0) 1 = false ∧ returned R (0,0) 1 = false ∧
    returned L (0,0) 2 = false ∧ returned R (0,0) 2 = true := by decide

theorem distinguish_iff (p : C × C) :
    (∃ n, n ≤ 3 ∧ returned L p n ≠ returned R p n) ↔ p.1 = p.2 := by
  constructor
  · rintro ⟨n, _, diff⟩
    by_cases same : p.1 = p.2
    · exact same
    · exact False.elim (diff (by simp only [returned, unequal same n]))
  · obtain ⟨x,y⟩ := p
    intro eq
    change x = y at eq
    subst y
    have times : ∀ z : C, let k := if z = 1 then 3 else 2
                         k ≤ 3 ∧ returned L (z,z) k ≠ returned R (z,z) k := by decide
    exact ⟨_, times x⟩

theorem identical_iff (p : C × C) :
    (∀ n, atTime L p n = atTime R p n) ↔ p.1 ≠ p.2 := by
  constructor
  · intro same eq
    obtain ⟨n, _, diff⟩ := (distinguish_iff p).mpr eq
    exact diff (by simp only [returned, same n])
  · exact unequal

#print axioms separate
#print axioms same_trajectory
#print axioms together
#print axioms both_change
#print axioms same_changes
#print axioms hypotheses
#print axioms flags
#print axioms unequal
#print axioms two_ticks
#print axioms distinguish_iff
#print axioms identical_iff

end CTMU.ObserverMutual
