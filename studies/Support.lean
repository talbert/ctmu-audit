/-
Phase 10. An account is a collection of internal resources, S → Prop.
Need a b means that using a in a complete account requires including b.
The requirement is a modeling decision. It is stronger than co-occurrence.
Coverage may allow a joint answer that no resource can provide separately.
This file does not assume any adequate account exists.
-/
namespace CTMU.Support
variable {S : Type}
abbrev Bundle (S : Type) := S → Prop
def AllS : Bundle S := fun _ => True
def Sub (B C : Bundle S) := ∀ s, B s → C s
def Monotone (enough : Bundle S → Prop) :=
  ∀ B C, Sub B C → enough B → enough C

variable (need : S → S → Prop)
inductive Reach : S → S → Prop where
  | refl (a : S) : Reach a a
  | step {a b c : S} : need a b → Reach b c → Reach a c

def Closed (B : Bundle S) := ∀ a b, B a → need a b → B b
def Avoid (i : S) : Bundle S := fun s => ¬ Reach need s i

theorem inherits {B : Bundle S} (closed : Closed need B) {a b : S}
    (path : Reach need a b) (ha : B a) : B b := by
  induction path with
  | refl => exact ha
  | step edge _ ih => exact ih (closed _ _ ha edge)

theorem avoid_closed (i : S) : Closed need (Avoid need i) :=
  fun _ _ ha edge path => ha (.step edge path)

theorem avoids_own (i : S) : ¬ Avoid need i i :=
  fun h => h (.refl i)

-- This is the largest closed bundle that can omit i.
theorem avoid_maximal (i : S) {B : Bundle S} (cl : Closed need B) (omits : ¬ B i) :
    Sub B (Avoid need i) :=
  fun _ h path => omits (inherits need cl path h)

variable (enough : Bundle S → Prop)
def Adequate (B : Bundle S) := Closed need B ∧ enough B
def UniqueWhole := Adequate need enough AllS ∧
  ∀ B, Adequate need enough B → B = AllS

theorem exists_iff (mono : Monotone enough) :
    (∃ B, Adequate need enough B) ↔ enough AllS :=
  ⟨fun ⟨B, _, h⟩ => mono B AllS (fun _ _ => trivial) h,
   fun h => ⟨AllS, fun _ _ _ _ => trivial, h⟩⟩

-- No finiteness assumptions. The second conjunct alone could hold vacuously.
theorem unique_iff_deletion (mono : Monotone enough) :
    UniqueWhole need enough ↔
      enough AllS ∧ ∀ i, ¬ enough (Avoid need i) := by
  constructor
  · rintro ⟨⟨_, ok⟩, uniq⟩
    refine ⟨ok, fun i hi => ?_⟩
    have eq := uniq _ ⟨avoid_closed need i, hi⟩
    exact avoids_own need i (by rw [eq]; trivial)
  · rintro ⟨ok, fails⟩
    refine ⟨⟨fun _ _ _ _ => trivial, ok⟩, fun B h => ?_⟩
    funext i
    apply propext
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    exact Classical.byContradiction fun miss =>
      fails i (mono B _ (avoid_maximal need i h.1 miss) h.2)

-- An independent graph condition can give uniqueness. It cannot create answers.
def Linked := ∀ a b, Reach need a b

theorem linked_suffices (linked : Linked need) (ok : enough AllS)
    (uses : ∀ B, enough B → ∃ s, B s) : UniqueWhole need enough := by
  refine ⟨⟨fun _ _ _ _ => trivial, ok⟩, fun B h => ?_⟩
  obtain ⟨s, hs⟩ := uses B h.2
  funext i
  exact propext ⟨fun _ => trivial, fun _ => inherits need h.1 (linked s i) hs⟩

-- If this graph argument is required to work for *every* nonempty
-- closed bundle, the graph condition is exactly what it requires.
theorem linked_iff :
    Linked need ↔ ∀ B, Closed need B → (∃ s, B s) → B = AllS := by
  constructor
  · rintro paths B cl ⟨a, ha⟩
    funext b
    exact propext ⟨fun _ => trivial, fun _ => inherits need cl (paths a b) ha⟩
  · intro h a b
    exact Classical.byContradiction fun no =>
      avoids_own need b (by rw [h _ (avoid_closed need b) ⟨a, no⟩]; trivial)

-- A concrete notion of determination. Two alternatives can have the
-- same readings but disagree on a fact the account is meant to settle.
section Records
variable {W Q V : Type} (readout : S → W → V) (answer : Q → W → Bool)
def Settles (B : Bundle S) (q : Q) :=
  ∀ u v, (∀ s, B s → readout s u = readout s v) → answer q u = answer q v
def Covers (B : Bundle S) := ∀ q, Settles readout answer B q

theorem cover_mono : Monotone (Covers readout answer) :=
  fun _ _ sub orig q u v same => orig q u v (fun s hs => same s (sub s hs))

-- The witnesses for different questions need not be the same bundle.
theorem pool_iff :
    Covers readout answer AllS ↔ ∀ q, ∃ B, Settles readout answer B q :=
  ⟨fun h q => ⟨AllS, h q⟩, by
    intro h q u v same
    obtain ⟨B, hb⟩ := h q
    exact hb u v (fun s _ => same s trivial)⟩

-- Exact contrastive test. Deleting each resource, along with everything
-- that depends on it, must hide a real difference on at least one question.
theorem unique_iff_contrasts :
    UniqueWhole need (Covers readout answer) ↔
      (∀ q, ∃ B, Settles readout answer B q) ∧
      ∀ i, ∃ q u v, (∀ s, Avoid need i s → readout s u = readout s v) ∧
        answer q u ≠ answer q v := by
  rw [unique_iff_deletion need _ (cover_mono readout answer), pool_iff]
  constructor
  · rintro ⟨ok, fails⟩
    refine ⟨ok, fun i => ?_⟩
    apply Classical.byContradiction
    intro no
    apply fails i
    intro q u v same
    exact Classical.byContradiction fun diff => no ⟨q,u,v,same,diff⟩
  · rintro ⟨ok, witnesses⟩
    refine ⟨ok, fun i hi => ?_⟩
    obtain ⟨q,u,v,same,diff⟩ := witnesses i
    exact diff (hi q u v same)
end Records

-- Coded application at the whole. L is itself the program and the input.
-- Equality of supports can establish literal equality of outputs only
-- given an identity criterion for codes (here only at full support).
section Codes
variable {C : Type} (members : C → Bundle S) (run : C → C → C) (L : C)
theorem computed_whole (uniq : UniqueWhole need enough)
    (faithful : ∀ c, members c = AllS → c = L)
    (sound : Adequate need enough (members (run L L))) : run L L = L :=
  faithful _ (uniq.2 _ sound)

-- A positive structural criterion for a program that can produce a
-- nonempty, dependency-closed bundle. It proves shape, not coverage.
theorem output_shape (linked : Linked need) (cl : Closed need (members (run L L)))
    (uses : ∃ s, members (run L L) s) :
    members (run L L) = AllS := (linked_iff need).mp linked _ cl uses
end Codes

-- Two resources. A and B require one another for a complete account.
def both (a b : Bool) := a ≠ b
theorem both_linked : Linked both := by
  intro a b
  by_cases h : a = b
  · exact h ▸ Reach.refl _
  · exact .step h (.refl _)

-- With both resources available, the rule can still be invisible.
theorem rules_hidden :
    Linked both ∧ ¬ ∃ B, Adequate both
      (Covers (fun (_ : Bool) (w : Bool × Bool) => w.1)
              (fun (q : Bool) w => if q then w.2 else w.1)) B := by
  refine ⟨both_linked, ?_⟩
  rintro ⟨B, _, h⟩
  have absurd : false = true := h true (false,false) (false,true) (fun _ _ => rfl)
  cases absurd

-- Full dependence is sufficient but unnecessary. With no edges, reading
-- both independently varying bits still requires both resources.
def pick (s : Bool) (w : Bool × Bool) := if s then w.2 else w.1
theorem no_edges_needed :
    ¬ Linked (fun (_ _ : Bool) => False) ∧
    UniqueWhole (fun _ _ => False) (Covers pick pick) := by
  constructor
  · intro h
    have path := h false true
    cases path with | step edge _ => cases edge
  · refine ⟨⟨fun _ _ _ _ => trivial, fun q _ _ same => same q trivial⟩, ?_⟩
    rintro B ⟨_, hb⟩
    funext s
    refine propext ⟨fun _ => trivial, fun _ => ?_⟩
    cases s
    · apply Classical.byContradiction
      intro miss
      have absurd : false = true := hb false (false,false) (true,false)
        (by intro i hi; cases i; exact (miss hi).elim; rfl)
      cases absurd
    · apply Classical.byContradiction
      intro miss
      have absurd : false = true := hb true (false,false) (false,true)
        (by intro i hi; cases i; rfl; exact (miss hi).elim)
      cases absurd

#print axioms inherits
#print axioms avoid_closed
#print axioms avoids_own
#print axioms avoid_maximal
#print axioms exists_iff
#print axioms unique_iff_deletion
#print axioms linked_suffices
#print axioms linked_iff
#print axioms cover_mono
#print axioms pool_iff
#print axioms unique_iff_contrasts
#print axioms computed_whole
#print axioms output_shape
#print axioms both_linked
#print axioms rules_hidden
#print axioms no_edges_needed
end CTMU.Support
