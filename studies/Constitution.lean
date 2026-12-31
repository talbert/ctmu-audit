/-
  Phase 15. What do the proposed constraints settle?
  A sufficient contrastive reason may require much more than entailment.
  "Settles" tests only entailment by one of the supplied grounds which
  also holds in the designated case. No restriction against feedback.
-/
namespace CTMU.Constitution

variable {W I : Type}

def Forces (k p : W → Prop) := ∀ w, k w → p w

def Settles (grounds : I → W → Prop) (a : W) (p : W → Prop) :=
  ∃ i, grounds i a ∧ Forces (grounds i) p

theorem truth_transfer {p s : W → Prop} (dep : ∀ w, p w → s w)
    {K : I → W → Prop} {a : W} (ok : Settles K a p) : Settles K a s := by
  obtain ⟨i, actual, enough⟩ := ok
  exact ⟨i, actual, fun w h => dep w (enough w h)⟩

-- Sharp only for unrestricted tests. P itself is allowed as a test
-- constraint in the reverse proof, with no claim of explanatory merit.
theorem transfer_iff (p s : W → Prop) :
    (∀ (K : Unit → W → Prop) (a : W), Settles K a p → Settles K a s) ↔
    ∀ w, p w → s w := by
  constructor
  · intro transfer w hw
    obtain ⟨_, actual, result⟩ := transfer (fun _ => p) w ⟨(), hw, fun _ h => h⟩
    exact result w actual
  · exact fun dep _ _ => truth_transfer dep

-- A different argument, independent of the proposed test for grounds.
-- Fix one prerequisite (e.g. logic). If one successfully explained fact
-- needs it for formulation, how strong is the transfer principle for it?
theorem formulation_cost {Fact : Type} (needs explained : Fact → Prop)
    (supportExplained : Prop) (success : ∃ p, needs p ∧ explained p) :
    (∀ p, needs p → explained p → supportExplained) ↔ supportExplained := by
  obtain ⟨p, req, ok⟩ := success
  exact ⟨fun transfer => transfer p req ok, fun h _ _ _ => h⟩

-- Two sorts. Taking them as counts below is an audit example only.
variable {L U : Type} (f : U → L) (g : L → U)

def Joint (c : L × U) := c.1 = f c.2 ∧ c.2 = g c.1

theorem round_trip (p : L × U → Prop) :
    Forces (Joint f g) p ↔ ∀ l, f (g l) = l → p (l, g l) := by
  constructor
  · exact fun h l fixed => h (l, g l) ⟨fixed.symm, rfl⟩
  · rintro h ⟨l,u⟩ ⟨(hl : l = f u), (hu : u = g l)⟩
    subst u
    exact h l hl.symm

-- Allow a distinct "off" value in each sort. This covers solutions
-- with only one role active as well as a fully dormant solution.
def Active (offL : L) (offU : U) (c : L × U) := c.1 ≠ offL ∧ c.2 ≠ offU

theorem dormant_iff (offL : L) (offU : U) :
    Joint f g (offL,offU) ↔ f offU = offL ∧ g offL = offU :=
  ⟨fun h => ⟨h.1.symm,h.2.symm⟩, fun h => ⟨h.1.symm,h.2.symm⟩⟩

theorem both_active_iff (offL : L) (offU : U) :
    Forces (Joint f g) (Active offL offU) ↔
    f (g offL) ≠ offL ∧ g (f offU) ≠ offU := by
  constructor
  · intro h
    exact ⟨fun e => (h (offL,g offL) ⟨e.symm, rfl⟩).1 rfl,
           fun e => (h (f offU,offU) ⟨rfl,e.symm⟩).2 rfl⟩
  · rintro ⟨left,right⟩ c ⟨hl,hu⟩
    constructor
    · intro e
      apply left
      rw [← e, ← hu, ← hl]
    · intro e
      apply right
      rw [← e, ← hl, ← hu]

abbrev Count := Fin 3
abbrev Pair := Count × Count
def flipCount (x : Count) : Count := ⟨2 - x.val, by omega⟩
def live : Pair → Prop := Active 0 0
def matched (c : Pair) := c.1 = c.2
def equalLaws : Pair → Prop := Joint id id

-- Each side responds with 1 to exactly one channel and 0 otherwise.
-- No single equation guarantees simultaneous activity or inactivity.
def respond (n : Count) : Count := if n = 1 then 1 else 0
def coordinated (c : Pair) := c.1 = 0 ↔ c.2 = 0
def paired (_ : Unit) : Pair → Prop := Joint respond respond

theorem both_needed :
    ¬ Forces (fun c : Pair => c.1 = respond c.2) coordinated ∧
    ¬ Forces (fun c : Pair => c.2 = respond c.1) coordinated := by
  exact ⟨fun h => (by unfold coordinated; decide : ¬ coordinated (0,2)) (h _ rfl),
         fun h => (by unfold coordinated; decide : ¬ coordinated (2,0)) (h _ rfl)⟩

-- Every act needs live roles where it occurs. Every pair is describable.
-- The only allowed ground here is the two response laws together.
def canState (k : Pair → Prop) (here _about : Pair) := k here ∧ live here

theorem formulation_example :
    (∀ here about, canState (paired ()) here about → live here) ∧
    (∀ about, canState (paired ()) (1,1) about) ∧
    Settles paired (1,1) coordinated ∧
    live (1,1) ∧ ¬ Settles paired (1,1) live := by
  refine ⟨fun _ _ h => h.2, fun _ => ⟨⟨rfl,rfl⟩, by unfold live Active; decide⟩,
          ⟨(), ⟨rfl,rfl⟩, ?_⟩, by unfold live Active; decide, ?_⟩
  · unfold paired
    rw [round_trip]
    unfold coordinated
    decide
  · rintro ⟨_, _, force⟩
    exact (force (0,0) ⟨rfl,rfl⟩).1 rfl

-- Even restricting attention to actual speakers leaves a choice.
theorem two_live :
    canState equalLaws (1,1) (1,1) ∧ canState equalLaws (2,2) (2,2) ∧
    ¬ Forces (fun c => equalLaws c ∧ live c) (fun c => c = (1,1)) := by
  have other : canState equalLaws (2,2) (2,2) := ⟨⟨rfl,rfl⟩, by unfold live Active; decide⟩
  exact ⟨⟨⟨rfl,rfl⟩, by unfold live Active; decide⟩, other,
         fun h => (by decide : ((2,2) : Pair) ≠ (1,1)) (h _ other)⟩

theorem two_flips :
    ¬ Joint flipCount flipCount (0,0) ∧
    Joint flipCount flipCount (1,1) ∧
    ¬ Forces (Joint flipCount flipCount) live := by
  refine ⟨by unfold Joint; decide, by unfold Joint; decide, ?_⟩
  intro h
  exact (h (0,2) (by unfold Joint; decide)).1 rfl

-- A genuinely determining cyclic system. Neither equation alone suffices.
theorem one_flip :
    Joint id flipCount (1,1) ∧
    Forces (Joint id flipCount) (fun c => c = (1,1)) ∧
    ¬ Forces matched live ∧
    ¬ Forces (fun c : Pair => c.2 = flipCount c.1) live := by
  refine ⟨by unfold Joint; decide, ?_, ?_, ?_⟩
  · rw [round_trip]
    decide
  · exact fun h => (h (0,0) rfl).1 rfl
  · exact fun h => (h (0,2) rfl).1 rfl

#print axioms truth_transfer
#print axioms transfer_iff
#print axioms formulation_cost
#print axioms round_trip
#print axioms dormant_iff
#print axioms both_active_iff
#print axioms both_needed
#print axioms formulation_example
#print axioms two_live
#print axioms two_flips
#print axioms one_flip

end CTMU.Constitution
