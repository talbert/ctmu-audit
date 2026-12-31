/-
  Phase 14. One fixed probe. The first input is a participant factor.
  The second is a hidden context, sampled with the same weights under
  both interventions. A nonempty list encodes finite rational weights
  by multiplicity. All tallies have the common denominator xs.length.
  The counting identities also hold for the empty list, which has no
  probability interpretation. No assumption about repeated trials.
-/
namespace CTMU.Participation

variable {H : Type} (f : Bool → H → Bool) (xs : List H)

def tally (g : H → Bool) (y : Bool) : Nat :=
  xs.countP fun h => g h == y

def rise : Nat := xs.countP fun h => !f false h && f true h
def fall : Nat := xs.countP fun h => f false h && !f true h

-- Can some selector using only the hidden context reproduce all counts?
def HasRival : Prop :=
  ∃ g : H → Bool, ∀ a y, tally xs (f a) y = tally xs g y

theorem balance :
    tally xs (f true) true + fall f xs = tally xs (f false) true + rise f xs := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    unfold tally fall rise at *
    cases h₀ : f false h <;> cases h₁ : f true h <;>
      simp [List.countP_cons, h₀, h₁] at ih ⊢ <;> omega

theorem total (g : H → Bool) :
    tally xs g false + tally xs g true = xs.length := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    unfold tally at *
    cases e : g h <;> simp [List.countP_cons, e] at ih ⊢ <;> omega

theorem rival_iff : HasRival f xs ↔ rise f xs = fall f xs := by
  have counts := balance f xs
  constructor
  · rintro ⟨g, eq⟩
    rw [eq true true, eq false true] at counts
    omega
  · intro balanced
    refine ⟨f false, ?_⟩
    have t := total xs (f true)
    have s := total xs (f false)
    intro a y
    cases a <;> cases y <;> omega

-- One context gives deterministic outcomes. The comparison reduces
-- to equality of the two displayed answers.
theorem singleton_limit (h : H) : HasRival f [h] ↔ f false h = f true h := by
  rw [rival_iff]
  unfold rise fall
  cases a : f false h <;> cases b : f true h <;> simp [a, b]

-- An increase somewhere forces a difference in the outcome law if
-- changing the participant factor can never produce a decrease.
theorem monotone_effect
    (mono : ∀ h ∈ xs, f false h = true → f true h = true)
    (change : ∃ h ∈ xs, f false h ≠ f true h) :
    tally xs (f false) true < tally xs (f true) true ∧ ¬ HasRival f xs := by
  have noFall : fall f xs = 0 := by
    apply List.countP_eq_zero.mpr
    intro h hh
    simpa using mono h hh
  have up : 0 < rise f xs := by
    obtain ⟨h, hh, diff⟩ := change
    refine List.countP_pos_iff.mpr ⟨h, hh, ?_⟩
    have m := mono h hh
    cases a : f false h <;> cases b : f true h <;> simp [a, b] at m diff ⊢
  rw [rival_iff]
  have counts := balance f xs
  omega

-- With matching marginals, each change in one direction requires
-- an opposite change, consuming one yes and one no in the first column.
theorem change_bound {k : Nat}
    (h₀ : tally xs (f false) true = k) (h₁ : tally xs (f true) true = k) :
    rise f xs = fall f xs ∧ rise f xs + fall f xs ≤ 2 * min k (xs.length - k) := by
  have capacity (t : List H) :
      fall f t ≤ tally t (f false) true ∧ rise f t ≤ tally t (f false) false := by
    induction t with
    | nil => exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
    | cons h t ih =>
      unfold tally fall rise at *
      cases a : f false h <;> cases b : f true h <;>
        simp [List.countP_cons, a, b] at ih ⊢ <;> omega
  have counts := balance f xs
  have size := total xs (f false)
  have cap := capacity xs
  omega

-- A context stores both answers. Any allowable number of swaps
-- realizes the same marginals on this four-element context type.
def answer (a : Bool) (h : Bool × Bool) := if a then h.2 else h.1

theorem realize_changes (n k m : Nat) (valid : k ≤ n) (room : m ≤ min k (n - k)) :
    ∃ t : List (Bool × Bool), t.length = n ∧
      tally t (answer false) true = k ∧ tally t (answer true) true = k ∧
      rise answer t = m ∧ fall answer t = m := by
  refine ⟨List.replicate m (false, true) ++ List.replicate m (true, false) ++
    List.replicate (k - m) (true, true) ++ List.replicate (n - k - m) (false, false), ?_⟩
  simp [tally, rise, fall, answer, List.countP_append, List.countP_replicate]
  omega

-- XOR depends on both inputs at every fixed value of the other.
def joint (a h : Bool) := a ^^ h

theorem both_inputs :
    (∀ h, joint false h ≠ joint true h) ∧
    (∀ a, joint a false ≠ joint a true) := by decide

-- The rival returns the hidden bit. Each answer has weight one half.
theorem fair_match (a y : Bool) :
    tally [false, true] (joint a) y = 1 ∧
    tally [false, true] (fun h => h) y = 1 := by
  cases a <;> cases y <;> decide

-- A difference in weights can expose the effect even with both directions of change.
theorem unequal_weights :
    tally [false, false, false, true] (joint false) true = 1 ∧
    tally [false, false, false, true] (joint true) true = 3 ∧
    rise joint [false, false, false, true] = 3 ∧
    fall joint [false, false, false, true] = 1 ∧
    ¬ HasRival joint [false, false, false, true] := by
  rw [rival_iff]
  decide

#print axioms balance
#print axioms total
#print axioms rival_iff
#print axioms singleton_limit
#print axioms monotone_effect
#print axioms change_bound
#print axioms realize_changes
#print axioms both_inputs
#print axioms fair_match
#print axioms unequal_weights

end CTMU.Participation
