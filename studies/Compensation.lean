/- Phase 29. How much can the rest of a history restore?
   Acts are compared at one background. A response can include other choices,
   changes in resources and changes of law. No temporal order is imposed. -/
namespace Compensation

variable {A R V : Type}

structure Frame (A R V : Type) where
  ok : A → R → Prop
  value : A → R → V
  le : V → V → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z

namespace Frame

variable (m : Frame A R V) (a b : A)

def Upward (g : V → Prop) : Prop :=
  ∀ x y, m.le x y → g x → g y

def Can (g : V → Prop) (act : A) : Prop :=
  ∃ r, m.ok act r ∧ g (m.value act r)

-- B covers A. A different response can be used for each comparison.
def Covers (src dst : A) : Prop :=
  ∀ r, m.ok src r → ∃ s, m.ok dst s ∧ m.le (m.value src r) (m.value dst s)

theorem covers_iff : m.Covers a b ↔
    ∀ g, m.Upward g → m.Can g a → m.Can g b := by
  constructor
  · rintro h g up ⟨r, hr, good⟩
    obtain ⟨s, hs, hle⟩ := h r hr
    exact ⟨s, hs, up _ _ hle good⟩
  · intro h r hr
    exact h (m.le (m.value a r)) (fun _ _ xy vx => m.trans vx xy)
      ⟨r, hr, m.refl _⟩

-- The actual responses may be selected by a mechanism. Robustness under
-- every feasible response is a different requirement from availability.
def Must (g : V → Prop) (act : A) : Prop :=
  ∀ r, m.ok act r → g (m.value act r)

theorem robust_iff : (∀ g, m.Upward g → m.Can g a → m.Must g b) ↔
    ∀ r s, m.ok a r → m.ok b s → m.le (m.value a r) (m.value b s) := by
  constructor
  · intro h r s hr hs
    exact h (m.le (m.value a r)) (fun _ _ xy vx => m.trans vx xy)
      ⟨r, hr, m.refl _⟩ s hs
  · rintro h g up ⟨r, hr, good⟩ s hs
    exact up _ _ (h r s hr hs) good

def Best (act : A) (r : R) : Prop :=
  m.ok act r ∧ ∀ x t, m.ok x t → m.le (m.value x t) (m.value act r)

-- A global best that is already attainable under one act.
theorem restore_best (ha : ∃ r, m.Best a r) :
    m.Covers a b ↔ ∃ s, m.Best b s := by
  obtain ⟨r, hr, top⟩ := ha
  constructor
  · intro h
    obtain ⟨s, hs, rs⟩ := h r hr
    exact ⟨s, hs, fun x t ht => m.trans (top x t ht) rs⟩
  · rintro ⟨s, hs, best⟩ t ht
    exact ⟨s, hs, best a t ht⟩

theorem mutual_iff (h : ∃ x r, m.Best x r) :
    (∀ x y, m.Covers x y) ↔ ∀ x, ∃ r, m.Best x r := by
  obtain ⟨x, hx⟩ := h
  constructor
  · exact fun all y => (m.restore_best x y hx).mp (all x y)
  · intro all y z
    exact (m.restore_best y z (all y)).mpr (all z)

-- Local maximality only rules out a strict improvement under this act.
def Maximal (act : A) (r : R) : Prop :=
  m.ok act r ∧ ∀ s, m.ok act s → m.le (m.value act r) (m.value act s) →
    m.le (m.value act s) (m.value act r)

def BetterAt (x y : A) (r : R) : Prop :=
  m.le (m.value y r) (m.value x r) ∧ ¬m.le (m.value x r) (m.value y r)

-- Only one transferable maximal response is needed. It exposes the lost goal.
theorem lost_goal {r : R} (hm : m.Maximal b r) (hr : m.ok a r)
    (hd : m.BetterAt a b r) :
    m.Can (m.le (m.value a r)) a ∧ ¬m.Can (m.le (m.value a r)) b := by
  refine ⟨⟨r, hr, m.refl _⟩, ?_⟩
  rintro ⟨s, hs, rs⟩
  exact hd.2 (m.trans rs (hm.2 s hs (m.trans hd.1 rs)))

theorem no_cover {r : R} (hm : m.Maximal b r) (hr : m.ok a r)
    (hd : m.BetterAt a b r) : ¬m.Covers a b :=
  fun h => (m.lost_goal a b hm hr hd).2 (h r hr)

-- The comparison must preserve the interest in question if we want to
-- transfer it simply on the strength of a weakly higher global value.
theorem protected_interest (h : m.Covers a b) (interest : A → R → Prop)
    (respect : ∀ r s, m.ok a r → m.ok b s →
      m.le (m.value a r) (m.value b s) → interest a r → interest b s)
    (ha : ∃ r, m.ok a r ∧ interest a r) : ∃ s, m.ok b s ∧ interest b s := by
  obtain ⟨r, hr, good⟩ := ha
  obtain ⟨s, hs, le⟩ := h r hr
  exact ⟨s, hs, respect r s hr hs le good⟩

end Frame

-- All responses are reusable. The comparison is bounded above by a point
-- (none) unavailable to either act. The strict loss holds at EVERY label.
def below : Option Nat → Option Nat → Prop
  | _, none => True
  | none, some _ => False
  | some x, some y => x ≤ y

def ladder : Frame Bool Nat (Option Nat) where
  ok := fun _ _ => True
  value := fun act r => some (if act then r+1 else r)
  le := below
  refl := by intro x; cases x <;> simp [below]
  trans := by
    intro x y z xy yz
    cases x <;> cases y <;> cases z <;> simp [below] at *
    exact Nat.le_trans xy yz

theorem ceiling : ∀ a r, ladder.le (ladder.value a r) none ∧
    ¬ladder.le none (ladder.value a r) := by
  intro a r
  exact ⟨True.intro, id⟩

theorem strict_everywhere : ∀ r, ladder.ok true r ∧ ladder.ok false r ∧
    ladder.BetterAt true false r := by
  intro r
  exact ⟨True.intro, True.intro, Nat.le_succ r, Nat.not_succ_le_self r⟩

theorem repairable : ladder.Covers true false ∧ ladder.Covers false true := by
  constructor
  · exact fun r _ => ⟨r+1, True.intro, Nat.le_refl (r+1)⟩
  · exact fun r _ => ⟨r, True.intro, Nat.le_succ r⟩

theorem no_peak (r : Nat) : ¬ladder.Maximal false r :=
  fun h => ladder.no_cover true false h True.intro (strict_everywhere r).2.2 repairable.1

-- A finite witness. Every feasible continuation preserves a floor.
-- Even a single further unit of value cannot be recovered under B.
def floorCase : Frame Bool Unit Nat where
  ok := fun _ _ => True
  value := fun act _ => if act then 2 else 1
  le := Nat.le
  refl := Nat.le_refl
  trans := Nat.le_trans

theorem floor_without_recovery :
    (∀ x, floorCase.Can (fun v => 1 ≤ v) x ∧ floorCase.Must (fun v => 1 ≤ v) x) ∧
    ¬floorCase.Covers true false := by
  constructor
  · intro x
    cases x <;> exact ⟨⟨(), True.intro, by decide⟩, fun t _ => by cases t; decide⟩
  · intro h
    obtain ⟨_, _, ge⟩ := h () True.intro
    exact Nat.not_succ_le_self 1 ge

-- Aggregate value can be fully restored while a person loses under
-- every response. It is possible for everyone else to receive the gain.
def first (a : Bool) : Nat := if a then 1 else 0
def second (a : Bool) : Nat := if a then 0 else 1
def total : Frame Bool Unit Nat where
  ok := fun _ _ => True
  value := fun x _ => first x + second x
  le := Nat.le
  refl := Nat.le_refl
  trans := Nat.le_trans

theorem redistribution : (∀ x, total.Best x ()) ∧
    (∀ x y, total.Covers x y) ∧ first false < first true := by
  have best : ∀ x, total.Best x () := by
    intro x
    refine ⟨True.intro, ?_⟩
    intro y r _
    cases x <;> cases y <;> exact Nat.le_refl 1
  exact ⟨best, (total.mutual_iff ⟨true, (), best true⟩).mpr (fun x => ⟨(), best x⟩),
    Nat.lt_succ_self 0⟩

#print axioms Frame.covers_iff
#print axioms Frame.robust_iff
#print axioms Frame.restore_best
#print axioms Frame.mutual_iff
#print axioms Frame.lost_goal
#print axioms Frame.no_cover
#print axioms Frame.protected_interest
#print axioms ceiling
#print axioms strict_everywhere
#print axioms repairable
#print axioms no_peak
#print axioms floor_without_recovery
#print axioms redistribution

end Compensation
