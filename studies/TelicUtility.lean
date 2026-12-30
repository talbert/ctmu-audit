/-
  Phase 11. Comparing candidate structures.
  A context c may include a generated law and its own ranking.
  The admissibility test can restrict comparison to self-consistent pairs.
  Natural numbers are a modeling choice, including for discrepancy.
-/
namespace CTMU.TelicUtility

variable {C H : Type}

def Within (ok : C → H → Prop) (u : C → H → Nat) (c : C) (h : H) :=
  ok c h ∧ ∀ k, ok c k → u c k ≤ u c h

def Across (ok : C → H → Prop) (u : C → H → Nat) (c : C) (h : H) :=
  ok c h ∧ ∀ d k, ok d k → u d k ≤ u c h

theorem across_within {ok : C → H → Prop} {u : C → H → Nat} {c : C} {h : H}
    (best : Across ok u c h) : Within ok u c h :=
  ⟨best.1, best.2 c⟩

def offset (u : C → H → Nat) (b : C → Nat) (c : C) (h : H) := b c + u c h

theorem offset_preserves (ok : C → H → Prop) (u : C → H → Nat) (b : C → Nat)
    (c : C) (h : H) : Within ok (offset u b) c h ↔ Within ok u c h := by
  simp only [Within, offset, Nat.add_le_add_iff_left]

theorem same_feedback (ok : C → H → Prop) (u : C → H → Nat) (b : C → Nat)
    (returns : H → C) (c : C) (h : H) :
    (Within ok (offset u b) c h ∧ returns h = c) ↔
      (Within ok u c h ∧ returns h = c) := by
  rw [offset_preserves]

-- Every context with a best candidate can be made the sole winning context.
-- This uses freedom to change the zero of each scale independently.
theorem can_favor [DecidableEq C] {ok : C → H → Prop} {u : C → H → Nat}
    {M : Nat} (bounded : ∀ c h, ok c h → u c h ≤ M)
    {target : C} {w : H} (win : Within ok u target w) :
    ∃ b : C → Nat, ∀ c h, Across ok (offset u b) c h ↔ c = target ∧ Within ok u c h := by
  let b : C → Nat := fun c => if c = target then M + 1 else 0
  have higher (d : C) (x y : H) (hd : d ≠ target) (hx : ok d x) :
      offset u b d x < offset u b target y := by
    have := bounded d x hx
    simp only [offset, b, if_neg hd, if_true]
    omega
  refine ⟨b, fun c h => ⟨fun top => ?_, ?_⟩⟩
  · refine ⟨?_, (offset_preserves ok u b c h).mp (across_within top)⟩
    by_cases eq : c = target
    · exact eq
    · exact False.elim (Nat.not_le.mpr (higher c h w eq top.1) (top.2 target w win.1))
  · rintro ⟨rfl, best⟩
    refine ⟨best.1, fun d k hk => ?_⟩
    by_cases eq : d = c
    · subst d
      exact Nat.add_le_add_left (best.2 k hk) _
    · exact Nat.le_of_lt (higher d k h eq hk)

-- A genuinely common scale behaves differently.
theorem common_scale (ok : C → H → Prop) (u : C → H → Nat)
    (f : Nat → Nat) (order : ∀ x y, f x ≤ f y ↔ x ≤ y) (c : C) (h : H) :
    Across ok (fun d k => f (u d k)) c h ↔ Across ok u c h := by
  simp only [Across, order]

-- Compare two law/state discrepancies in common units, smaller is better.
-- Both weights must be strictly positive and the same across all candidates.
def cost (p q : Nat) (x : Nat × Nat) := p * x.1 + q * x.2

theorem robust_iff (x y : Nat × Nat) :
    (∀ p q : Nat, 0 < p → 0 < q → cost p q x ≤ cost p q y) ↔
      x.1 ≤ y.1 ∧ x.2 ≤ y.2 := by
  constructor
  · intro robust
    constructor
    · have test := robust (y.2 + 1) 1 (by omega) (by omega)
      simp only [cost, Nat.one_mul] at test
      apply Nat.le_of_not_gt
      intro worse
      have t := Nat.mul_le_mul_left (y.2 + 1) (show y.1 + 1 ≤ x.1 from worse)
      rw [Nat.mul_add, Nat.mul_one] at t
      omega
    · have test := robust 1 (y.1 + 1) (by omega) (by omega)
      simp only [cost, Nat.one_mul] at test
      apply Nat.le_of_not_gt
      intro worse
      have t := Nat.mul_le_mul_left (y.1 + 1) (show y.2 + 1 ≤ x.2 from worse)
      rw [Nat.mul_add, Nat.mul_one] at t
      omega
  · rintro ⟨h₁, h₂⟩ p q _ _
    exact Nat.add_le_add (Nat.mul_le_mul_left p h₁) (Nat.mul_le_mul_left q h₂)

-- Under an unweighted total, the *definition* of unit discrepancy still matters.
def total (f : Nat → Nat) (x : Nat × Nat) := f x.1 + f x.2

theorem same_units_reversal :
    total id (0, 3) < total id (2, 2) ∧
    total (fun n => n * n) (2, 2) < total (fun n => n * n) (0, 3) ∧
    cost 1 2 (0, 3) = cost 1 2 (2, 2) ∧
    cost 1 3 (2, 2) < cost 1 3 (0, 3) := by decide

#print axioms across_within
#print axioms offset_preserves
#print axioms same_feedback
#print axioms can_favor
#print axioms common_scale
#print axioms robust_iff
#print axioms same_units_reversal

end CTMU.TelicUtility
