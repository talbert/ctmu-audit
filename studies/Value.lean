-- Ordinal test of the move from local gains to a net improvement.
-- X consists of complete alternatives. Each criterion i gives a local order.
namespace Value
variable {I X : Type}

def NoLoss (u : I → X → Nat) (a b : X) := ∀ i, u i a ≤ u i b
def Gain (u : I → X → Nat) (a b : X) :=
  NoLoss u a b ∧ ∃ i, u i a < u i b

-- r a b means b is at least as good overall as a.
structure Scale (u : I → X → Nat) where
  r : X → X → Prop
  total : ∀ a b, r a b ∨ r b a
  trans : ∀ a b c, r a b → r b c → r a c
  weak : ∀ a b, NoLoss u a b → r a b
  strict : ∀ a b, Gain u a b → ¬ r b a

variable {u : I → X → Nat}

-- Refine by one criterion, using a given scale for all ties.
def priority (s : Scale u) (i : I) : Scale u where
  r a b := u i a ≤ u i b ∧ (u i b ≤ u i a → s.r a b)
  total a b := by
    by_cases h : u i a ≤ u i b
    · rcases s.total a b with hab | hba
      · exact .inl ⟨h, fun _ => hab⟩
      · by_cases k : u i b ≤ u i a
        · exact .inr ⟨k, fun _ => hba⟩
        · exact .inl ⟨h, fun e => (k e).elim⟩
    · exact .inr ⟨Nat.le_of_not_le h, fun e => (h e).elim⟩
  trans a b c ab bc := by
    refine ⟨Nat.le_trans ab.1 bc.1, fun ca => ?_⟩
    exact s.trans a b c (ab.2 (Nat.le_trans bc.1 ca)) (bc.2 (Nat.le_trans ca ab.1))
  weak a b h := ⟨h i, fun _ => s.weak a b h⟩
  strict a b h rev := s.strict a b h (rev.2 (h.1 i))

-- A base scale prevents vacuous unanimity, also for infinite index types.
theorem unanimous_weak (base : Scale u) (a b : X) :
    (∀ s : Scale u, s.r a b) ↔ NoLoss u a b :=
  ⟨fun h i => (h (priority base i)).1, fun h s => s.weak a b h⟩

theorem unanimous_strict (base : Scale u) (a b : X) :
    (∀ s : Scale u, ¬ s.r b a) ↔ Gain u a b := by
  constructor
  · intro h
    refine ⟨(unanimous_weak base a b).mp (fun s => (s.total a b).resolve_right (h s)), ?_⟩
    apply Classical.byContradiction
    intro no
    apply h base
    apply base.weak
    intro i
    have e : ¬ u i a < u i b := fun lt => no ⟨i,lt⟩
    exact Nat.le_of_not_lt e
  · exact fun g s => s.strict a b g

theorem conflict (base : Scale u) {a b : X} {i j : I}
    (up : u i a < u i b) (down : u j b < u j a) :
    (∃ s : Scale u, ¬ s.r b a) ∧ (∃ t : Scale u, ¬ t.r a b) :=
  ⟨⟨priority base i, fun h => Nat.not_le_of_lt up h.1⟩,
   ⟨priority base j, fun h => Nat.not_le_of_lt down h.1⟩⟩

-- A freely adopted end may be realized in several ways.
theorem necessary_improvement (base : Scale u) (way : X → Prop) (a : X) :
    (∀ s : Scale u, ∀ b, way b → ¬ s.r b a) ↔ (∀ b, way b → Gain u a b) :=
  ⟨fun h b hb => (unanimous_strict base a b).mp (fun s => h s b hb),
   fun h s b hb => (unanimous_strict base a b).mpr (h b hb) s⟩

#print axioms unanimous_weak
#print axioms unanimous_strict
#print axioms conflict
#print axioms necessary_improvement
end Value
