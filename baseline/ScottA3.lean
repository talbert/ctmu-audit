/-
Can we replace Scott's A3 by the conclusion?
Run with Lean 4.15.0 using   lean ScottA3.lean   (no imports).

This file uses the definitions of Scott.lean from CTMU-Audit and removes
A3 from the background. Properties can vary across worlds. Individuals
range over a fixed domain. A1, A2, A4 and A5 hold at every world.
The relation R is symmetric where explicitly specified (modal logic KB).

For the formulation of Scott's definitions and postulates see
Benzmüller and Scott (2025), §5, doi:10.1007/s00605-025-02078-x.
The equivalences and the finite test below are checked in this file.

Start with a3_iff_necessary and majority_without_A3. A3 at one world
suffices for the local result. The global version is then immediate.
Logical equivalence under background assumptions does not decide whether
there is an independent philosophical justification for either side.
-/
namespace A3Test

abbrev Property (W I : Type) := W → I → Prop
abbrev Positivity (W I : Type) := W → Property W I → Prop

variable {W I : Type}

def Symmetric (R : W → W → Prop) : Prop :=
  ∀ w v, R w v → R v w

def Box (R : W → W → Prop) (w : W) (p : W → Prop) : Prop :=
  ∀ v, R w v → p v

def Diamond (R : W → W → Prop) (w : W) (p : W → Prop) : Prop :=
  ∃ v, R w v ∧ p v

def Instantiated (F : Property W I) (w : W) : Prop :=
  ∃ x, F w x

def Complement (F : Property W I) : Property W I :=
  fun w x => ¬ F w x

def Entails (R : W → W → Prop) (w : W) (F Q : Property W I) : Prop :=
  Box R w (fun v => ∀ y, F v y → Q v y)

def Godlike (P : Positivity W I) : Property W I :=
  fun w x => ∀ F, P w F → F w x

def Essence (R : W → W → Prop) (w : W) (F : Property W I) (x : I) : Prop :=
  F w x ∧ ∀ Q : Property W I, Q w x → Entails R w F Q

def NE (R : W → W → Prop) : Property W I :=
  fun w x => ∀ F, Essence R w F x → Box R w (Instantiated F)

structure Background (R : W → W → Prop) (P : Positivity W I) : Prop where
  A1 : ∀ w F, (¬ P w F) ↔ P w (Complement F)
  A2 : ∀ w F Q, P w F ∧ Entails R w F Q → P w Q
  A4 : ∀ w F, P w F → Box R w (fun v => P v F)
  A5 : ∀ w, P w (NE R)

variable {R : W → W → Prop} {P : Positivity W I}

-- T1. If F were impossible, it would entail its complement.
theorem positive_possible (h : Background R P) (w : W) (F : Property W I)
    (pos : P w F) : Diamond R w (Instantiated F) := by
  apply Classical.byContradiction
  intro impossible
  have entails : Entails R w F (Complement F) := by
    intro v edge y hy
    exact fun _ => impossible ⟨v, edge, y, hy⟩
  exact (h.A1 w F).mpr (h.A2 w F (Complement F) ⟨pos, entails⟩) pos

-- T2. Any property of a Godlike individual must be positive here.
-- A4 then passes that positivity to each accessible world.
theorem godlike_essence (h : Background R P) (w : W) (x : I)
    (gx : Godlike P w x) : Essence R w (Godlike P) x := by
  refine ⟨gx, ?_⟩
  intro Q qx v edge y gy
  have pos : P w Q := by
    apply Classical.byContradiction
    intro neg
    exact gx (Complement Q) ((h.A1 w Q).mp neg) qx
  exact gy Q (h.A4 w Q pos v edge)

-- The witness at w need not be the witness at any particular successor.
theorem instance_implies_necessary (h : Background R P) (w : W)
    (here : Instantiated (Godlike P) w) :
    Box R w (Instantiated (Godlike P)) := by
  obtain ⟨x, gx⟩ := here
  have ne : NE R w x := gx (NE R) (h.A5 w)
  exact ne (Godlike P) (godlike_essence h w x gx)

-- Possibility implies A3. If Godlikeness were not positive, A1 would
-- make its negation positive. A4 would export the negation's positivity
-- to the possible witness's world, contradicting its Godlikeness.
theorem a3_iff_possible (h : Background R P) (w : W) :
    P w (Godlike P) ↔ Diamond R w (Instantiated (Godlike P)) := by
  constructor
  · exact positive_possible h w (Godlike P)
  · rintro ⟨v, edge, x, gx⟩
    apply Classical.byContradiction
    intro neg
    have other := (h.A1 w (Godlike P)).mp neg
    exact gx (Complement (Godlike P)) (h.A4 w _ other v edge) gx

-- If there is a Godlike being at w, it must have every positive property.
-- A1 alone rules out the positivity of being non-Godlike at w.
theorem a3_iff_here (h : Background R P) (sym : Symmetric R) (w : W) :
    P w (Godlike P) ↔ Instantiated (Godlike P) w := by
  constructor
  · intro a3
    obtain ⟨v, edge, witness⟩ := (a3_iff_possible h w).mp a3
    exact instance_implies_necessary h v witness w (sym w v edge)
  · rintro ⟨x, gx⟩
    apply Classical.byContradiction
    intro neg
    exact gx (Complement (Godlike P)) ((h.A1 w _).mp neg) gx

-- Neither side of the equivalence is part of Background. The converse
-- uses the fact that accessible worlds exist. A5 and T1 guarantee this,
-- so the box cannot be true just because no world is accessible.
theorem a3_iff_necessary (h : Background R P) (sym : Symmetric R) (w : W) :
    P w (Godlike P) ↔ Box R w (Instantiated (Godlike P)) := by
  constructor
  · intro a3
    exact instance_implies_necessary h w ((a3_iff_here h sym w).mp a3)
  · intro necessary
    obtain ⟨v, edge, _⟩ := positive_possible h w (NE R) (h.A5 w)
    exact (a3_iff_possible h w).mpr ⟨v, edge, necessary v edge⟩

theorem global_equivalence (h : Background R P) (sym : Symmetric R) :
    (∀ w, P w (Godlike P)) ↔ (∀ w, Box R w (Instantiated (Godlike P))) :=
  ⟨fun a w => (a3_iff_necessary h sym w).mp (a w),
   fun t w => (a3_iff_necessary h sym w).mpr (t w)⟩

-- Independence check. A single world accesses itself. Exactly three
-- individuals live there. Call a property positive if at least two have it.
-- This is an interpretation for testing the axioms, not an ethical theory.
inductive Person where
  | a | b | c
open Person

def edge : Unit → Unit → Prop := fun _ _ => True

def majority : Positivity Unit Person :=
  fun w F => (F w a ∧ F w b) ∨ (F w a ∧ F w c) ∨ (F w b ∧ F w c)

theorem symmetric_edge : Symmetric edge := fun _ _ _ => True.intro

theorem majority_background : Background edge majority := by
  constructor
  · intro w F
    by_cases ha : F w a <;> by_cases hb : F w b <;> by_cases hc : F w c <;>
      simp [majority, Complement, ha, hb, hc]
  · intro w F Q hyp
    have inc := hyp.2 w True.intro
    rcases hyp.1 with ⟨ha,hb⟩ | ⟨ha,hc⟩ | ⟨hb,hc⟩
    · exact Or.inl ⟨inc a ha, inc b hb⟩
    · exact Or.inr (Or.inl ⟨inc a ha, inc c hc⟩)
    · exact Or.inr (Or.inr ⟨inc b hb, inc c hc⟩)
  · intro w F pos v _
    cases w
    cases v
    exact pos
  · intro w
    have ne : ∀ x : Person, NE edge w x := by
      intro x F ess v _
      cases v
      cases w
      exact ⟨x, ess.1⟩
    exact Or.inl ⟨ne a, ne b⟩

-- For each x the other two have the property "different from x".
-- That property is positive and x lacks it.
theorem nobody_godlike : ¬ Instantiated (Godlike majority) () := by
  rintro ⟨x, gx⟩
  have pos : majority () (fun _ y => y ≠ x) := by
    cases x <;> simp [majority]
  exact gx _ pos rfl

theorem majority_without_A3 :
    Symmetric edge ∧ Background edge majority ∧
    ¬ majority () (Godlike majority) ∧
    ¬ Box edge () (Instantiated (Godlike majority)) := by
  exact ⟨symmetric_edge, majority_background,
    fun a3 => nobody_godlike ((a3_iff_here majority_background symmetric_edge ()).mp a3),
    fun nec => nobody_godlike (nec () True.intro)⟩

-- Keep the same world and people. Change only the choice of positive
-- properties to those possessed by a. The background and A3 now hold.
def atA : Positivity Unit Person := fun w F => F w a

theorem other_interpretation : Background edge atA ∧
    atA () (Godlike atA) ∧ Box edge () (Instantiated (Godlike atA)) := by
  have bg : Background edge atA := by
    constructor
    · intro _ _; exact Iff.rfl
    · intro w F Q hyp; exact hyp.2 w True.intro a hyp.1
    · intro w F pos v _; cases w; cases v; exact pos
    · intro w F ess v _; cases w; cases v; exact ⟨a, ess.1⟩
  have a3 : atA () (Godlike atA) := fun _ hf => hf
  exact ⟨bg, a3, (a3_iff_necessary bg symmetric_edge ()).mp a3⟩

#print axioms a3_iff_possible
#print axioms a3_iff_here
#print axioms a3_iff_necessary
#print axioms global_equivalence
#print axioms majority_without_A3
#print axioms other_interpretation
end A3Test
