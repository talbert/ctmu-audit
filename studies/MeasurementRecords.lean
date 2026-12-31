/-
  Phase 14. Finite binary records for a fixed preparation.
  Newest (action, answer) first. A policy can use the entire visible past.
  The next-answer law can encode memory, disturbance and prior interventions.
  It must be well defined from that past and the current action alone.
  All conditional weights share a positive denominator d.
-/
namespace CTMU.MeasurementRecords

abbrev History (A : Type) := List (A × Bool)

structure Law (A : Type) (d : Nat) where
  positive : 0 < d
  weight : History A → A → Bool → Nat
  total : ∀ h a, weight h a false + weight h a true = d

variable {A : Type} [DecidableEq A] {d : Nat}
variable (X Y : Law A d) (ask : History A → A)

-- Numerator over d ^ h.length. Include only actions the policy requested.
def mass : History A → Nat
  | [] => 1
  | (a, b) :: h => if ask h = a then mass h * X.weight h a b else 0

-- Equality of every finite record law is exactly equality of the next
-- answer law after histories that the policy can actually reach.
theorem records_iff :
    (∀ h, mass X ask h = mass Y ask h) ↔
    ∀ h, 0 < mass X ask h →
      ∀ b, X.weight h (ask h) b = Y.weight h (ask h) b := by
  constructor
  · intro same h pos b
    apply Nat.eq_of_mul_eq_mul_left pos
    have step := same ((ask h, b) :: h)
    simpa only [mass, if_true, same h] using step
  · intro next h
    induction h with
    | nil => rfl
    | cons pair h ih =>
      obtain ⟨a,b⟩ := pair
      simp only [mass, ← ih]
      split
      · subst a
        by_cases z : mass X ask h = 0
        · simp [z]
        · rw [next h (Nat.pos_of_ne_zero z) b]
      · rfl

-- In one fixed experiment, a zero-error decision exists exactly when
-- no possible final record is shared. The judge sees only the record.
-- The two predicates can also describe possibilities without probabilities.
theorem decision_iff {R : Type} (left right : R → Prop) :
    (∃ judge : R → Bool, (∀ r, left r → judge r = false) ∧
      (∀ r, right r → judge r = true)) ↔
    ∀ r, left r → ¬ right r := by
  classical
  constructor
  · rintro ⟨judge, l, r⟩ h hl hr
    exact Bool.false_ne_true ((l h hl).symm.trans (r h hr))
  · intro disjoint
    refine ⟨fun r => decide (right r), ?_, ?_⟩
    · intro r hl
      exact decide_eq_false (disjoint r hl)
    · intro r hr
      exact decide_eq_true hr

-- Fresh uniform hidden bit for every response, at one fixed apparatus.
def fresh (f : Bool → Bool → Bool) : Law Bool 2 where
  positive := by decide
  weight _ a b := (if f a false = b then 1 else 0) + (if f a true = b then 1 else 0)
  total _ a := by
    cases hn : f a false <;> cases hy : f a true <;> simp [hn, hy]

theorem fresh_match (policy : History Bool → Bool) (h : History Bool) :
    mass (fresh (fun a u => a ^^ u)) policy h =
    mass (fresh (fun _ u => u)) policy h := by
  apply (records_iff _ _ policy).mpr _ h
  intro past _ b
  cases policy past <;> cases b <;> rfl

-- Even conditional on both inputs, both answers can remain possible.
-- With equal hidden weights, swapping two interior probabilities leaves
-- the marginal k/d unchanged. A rival can always use the first row.
def up (k gap : Nat) (a u : Bool) := if a = u then k - gap else k + gap

theorem open_match (k gap : Nat) (lo : gap < k) (hi : k + gap < d)
    (pos : 0 < gap) (a u : Bool) :
    0 < up k gap a u ∧ up k gap a u < d ∧
    up k gap false u ≠ up k gap true u ∧
    up k gap a false + up k gap a true = 2 * k := by
  cases a <;> cases u <;> simp [up] <;> omega

#print axioms records_iff
#print axioms decision_iff
#print axioms fresh_match
#print axioms open_match

end CTMU.MeasurementRecords
