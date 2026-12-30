/-
Tests inspired by Langan (2017), E.2 and E.4–6. A code can serve as
program, input and result. The evaluation law is given from outside the
model. A program that returns itself may still give no reason for anything.
The candidate laws in this file are reconstructions, not quotations.
-/
namespace CTMU.Identification

section Program
variable {C V : Type} (run : C → C → C) (L : C) (view : C → V)

-- A decoder can reconstruct the input profile from the output profile.
-- We only need the implication about equality of profiles below.
def Recovers (decode : V → V) :=
  ∀ x, decode (view (run L x)) = view x
def Preserves :=
  ∀ x y, view (run L x) = view (run L y) → view x = view y
def Stable :=
  ∀ x, view (run L (run L x)) = view (run L x)

theorem preserves_of_decoder {decode : V → V}
    (h : Recovers run L view decode) : Preserves run L view :=
  fun x y same => (h x).symm.trans ((congrArg decode same).trans (h y))

-- The two independent conditions imply identity on *all* profiles.
theorem stable_preserves_iff :
    (Stable run L view ∧ Preserves run L view) ↔
      ∀ x, view (run L x) = view x := by
  constructor
  · exact fun ⟨stable, keep⟩ x => keep _ _ (stable x)
  · intro h
    exact ⟨fun x => h _, fun x y eq => (h x).symm.trans (eq.trans (h y))⟩

-- Only stability on this particular input is needed.
theorem self_profile (keep : Preserves run L view)
    (stable : view (run L (run L L)) = view (run L L)) :
    view (run L L) = view L := keep _ _ stable

theorem self_code (keep : Preserves run L view)
    (stable : view (run L (run L L)) = view (run L L))
    (canonical : ∀ x, view x = view L → x = L) :
    run L L = L := canonical _ (self_profile run L view keep stable)

-- On the alternative reading where a result includes the *whole*
-- implementing program, and that program is L, the issue shifts to
-- whether it is legitimate to count all its resources as used.
theorem includes_program (inside : C → C → Prop)
    (antisymm : ∀ a b, inside a b → inside b a → a = b)
    (internal : inside (run L L) L)
    (trace : ∀ p x, inside p (run p x)) :
    run L L = L := antisymm _ _ internal (trace L L)

-- Merely demanding the missing direction at L repackages the goal.
theorem local_trace_iff (inside : C → C → Prop) (refl : inside L L)
    (antisymm : ∀ a b, inside a b → inside b a → a = b)
    (internal : inside (run L L) L) :
    inside L (run L L) ↔ run L L = L :=
  ⟨antisymm _ _ internal, fun e => e.symm ▸ refl⟩
end Program

-- Reapplying the program still loses no more information after the
-- first erasure. Idempotence alone does not prevent the first loss.
def erase (_p _x : Bool) := false
def flipBit (_p x : Bool) := !x

theorem erased :
    Stable erase true id ∧ ¬ Preserves erase true id ∧ erase true true ≠ true :=
  ⟨fun _ => rfl, fun keep => (by decide : false ≠ true) (keep false true rfl),
    by decide⟩

theorem reversible :
    Recovers flipBit true id Bool.not ∧ ¬ Stable flipBit true id ∧
      flipBit true true ≠ true :=
  ⟨by intro x; cases x <;> rfl,
   fun st => (by decide : true ≠ false) (st true), by decide⟩

-- A code has a functional bit and a tag. A true program bit passes
-- the data bit, a false one negates it. Both drop the tag. Codes with
-- identical bits have interchangeable behavior in either position.
abbrev Code := Bool × Bool
def bit (x : Code) := x.1
def execute (p x : Code) : Code := (if bit p then bit x else !bit x, false)
def global : Code := (true, true)

theorem respects_roles (p p' x x' : Code) (hp : bit p = bit p') (hx : bit x = bit x') :
    execute p x = execute p' x' := by unfold execute; rw [hp, hx]

theorem same_profile_different_code :
    Recovers execute global bit id ∧
    (∀ x, execute global (execute global x) = execute global x) ∧
    bit (execute global global) = bit global ∧
    execute global global ≠ global ∧
    execute (false,true) global ≠ execute global global :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, by decide, by decide⟩

-- Fixing the designated input says far less than the global joint law.
def constantTop (_p _x : Bool) := true
theorem fixed_without_preservation :
    constantTop true true = true ∧ Stable constantTop true id ∧
      ¬ Preserves constantTop true id :=
  ⟨rfl, fun _ => rfl, fun h => (by decide : false ≠ true) (h false true rfl)⟩

section Denial
variable {W V : Type} (expressible thesis : W → Prop) (profile : W → V)

-- A challenge may be impossible within the language even when an
-- unexpressed alternative would falsify the target. One sufficient
-- condition is representation up to thesis-relevant distinctions.
theorem transfer (accepted : ∀ w, expressible w → thesis w)
    (represents : ∀ w, ∃ v, expressible v ∧ profile w = profile v)
    (invariant : ∀ w v, profile w = profile v → (thesis w ↔ thesis v)) :
    ∀ w, thesis w := by
  intro w
  obtain ⟨v, hv, eq⟩ := represents w
  exact (invariant w v eq).mpr (accepted v hv)

-- Given acceptance, postulating that a refuter can always be expressed
-- whenever one exists has exactly the force of the universal conclusion.
theorem refuter_iff (accepted : ∀ w, expressible w → thesis w) :
    ((∃ w, ¬ thesis w) → ∃ v, expressible v ∧ ¬ thesis v) ↔
      ∀ w, thesis w := by
  constructor
  · intro h w
    apply Classical.byContradiction
    intro no
    obtain ⟨v, hv, against⟩ := h ⟨w, no⟩
    exact against (accepted v hv)
  · rintro all ⟨w, hw⟩
    exact (hw (all w)).elim
end Denial

-- E.4 fragment only. For either rule the percept and the language bit
-- determine one another. U alone cannot tell which coupling is in force.
-- The alternatives are models being compared, not external causes.
structure Case where
  reversed : Bool
  percept : Bool
def translate (r b : Bool) : Bool := if r then !b else b
def language (w : Case) := translate w.reversed w.percept
def Direct (w : Case) := language w = w.percept
def admitted (w : Case) := w.reversed = false

theorem mutual_coupling (w : Case) :
    language w = translate w.reversed w.percept ∧
    w.percept = translate w.reversed (language w) := by
  cases w with | mk r b => cases r <;> cases b <;> exact ⟨rfl,rfl⟩

theorem restriction :
    (∀ w, admitted w → Direct w) ∧
    (∀ w : Case, ∃ v, admitted v ∧ w.percept = v.percept) ∧
    (∃ w v : Case, w.percept = v.percept ∧ Direct w ∧ ¬ Direct v) := by
  refine ⟨?_, fun w => ⟨⟨false,w.percept⟩,rfl,rfl⟩,
    ⟨false,false⟩, ⟨true,false⟩, rfl, rfl, ?_⟩
  · intro w h
    unfold admitted at h
    unfold Direct language
    rw [h]
    rfl
  · exact (by decide : true ≠ false)

-- Grant access to both registers. The rule is now determined exactly.
theorem reads_rule (w : Case) :
    (language w != w.percept) = w.reversed := by
  cases w with | mk r b => cases r <;> cases b <;> rfl

#print axioms preserves_of_decoder
#print axioms stable_preserves_iff
#print axioms self_profile
#print axioms self_code
#print axioms includes_program
#print axioms local_trace_iff
#print axioms erased
#print axioms reversible
#print axioms respects_roles
#print axioms same_profile_different_code
#print axioms fixed_without_preservation
#print axioms transfer
#print axioms refuter_iff
#print axioms mutual_coupling
#print axioms restriction
#print axioms reads_rule
end CTMU.Identification
