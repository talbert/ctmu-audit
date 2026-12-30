/-
A constructive sufficient condition for the C2 transfer reading.
All members of Q are questions in the chosen scope. The rank and
verification premises are our proposal, not axioms attributed to Langan.
Unlike bare coverage, the starting questions are marked independently.
-/
namespace CTMU.Grounding
variable {G Q : Type} (answers : G → Q → Prop)
  (seed : Q → Prop) (pred link : Q → Q → Prop) (rank : Q → Nat)

-- Even on an infinite set of questions, progress of this kind suffices.
-- The proof lets rank vary without a global upper bound.
theorem grounded
    (verified : ∀ p, seed p → ∃ g, answers g p)
    (progress : ∀ q, seed q ∨ ∃ p, pred p q)
    (licensed : ∀ p q, pred p q → link p q)
    (decreases : ∀ p q, pred p q → rank p < rank q)
    (transfer : ∀ g p q, answers g p → link p q → answers g q) :
    ∀ q, ∃ g, answers g q := by
  suffices h : ∀ n q, rank q < n → ∃ g, answers g q from
    fun q => h (rank q + 1) q (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun q h => False.elim (Nat.not_lt_zero (rank q) h)
  | succ n ih =>
    intro q h
    rcases progress q with initial | ⟨p, prior⟩
    · exact verified q initial
    · obtain ⟨g, hp⟩ := ih p (Nat.lt_of_lt_of_le (decreases p q prior) (Nat.le_of_lt_succ h))
      exact ⟨g, transfer g p q hp (licensed p q prior)⟩

-- In classical logic there is a correct truth value for the question
-- "Is there an explanation of q?". This implies neither a positive
-- answer nor an effective procedure to decide the problem.
def TruthValue (q : Q) : Prop := ∃ b : Bool, b = true ↔ ∃ g, answers g q

theorem bivalent (q : Q) : TruthValue answers q := by
  rcases Classical.em (∃ g, answers g q) with yes | no
  · exact ⟨true, fun _ => yes, fun _ => rfl⟩
  · exact ⟨false, (fun h => by cases h), fun h => False.elim (no h)⟩

def small (g q : Bool) : Prop := g = true ∧ q = false

theorem bivalent_with_a_gap :
    (∀ q, TruthValue small q) ∧ (∃ g, small g false) ∧ ¬ ∃ g, small g true :=
  ⟨bivalent small, ⟨true, rfl, rfl⟩, by rintro ⟨_, _, h⟩; cases h⟩

#print axioms grounded
#print axioms bivalent
#print axioms bivalent_with_a_gap

end CTMU.Grounding
