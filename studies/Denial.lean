/-
  Phase 15. Each element of A is an intelligible denial actually made
  in its own context. A can be empty. W indexes contexts, R indexes
  conditions a speaker might use or challenge. A token asserts that
  a particular condition fails in the context it describes. We test
  its truth separately from its occurrence and from its prerequisites.
-/
namespace CTMU.Denial

structure Debate (W R A : Type) where
  here : A → W
  about : A → W
  denied : A → R
  uses : A → R → Prop

variable {W R A : Type} (d : Debate W R A)
variable (laws : (R → Prop) → R → Prop) (holds : W → R → Prop)

def TrueDenial (a : A) := ¬ holds (d.about a) (d.denied a)

-- A law gives sufficient conditions for a further requirement.
-- Scope is positive implication within each context.
structure Compatible : Prop where
  actual : ∀ a r, d.uses a r → holds (d.here a) r
  closed : ∀ w S r, laws S r → (∀ i, S i → holds w i) → holds w r

-- Even if the speaker gets the content wrong, the act establishes
-- the presence of at least one rule when some rule is used.
theorem actual_rule (ok : Compatible d laws holds) (a : A)
    (needs : ∃ r, d.uses a r) : ∃ r, holds (d.here a) r := by
  obtain ⟨r, use⟩ := needs
  exact ⟨r, ok.actual a r use⟩

theorem local_denial (ok : Compatible d laws holds) (a : A)
    (same : d.about a = d.here a) (use : d.uses a (d.denied a)) :
    ¬ TrueDenial d holds a := by
  intro claim
  exact claim (same.symm ▸ ok.actual _ _ use : holds (d.about a) (d.denied a))

-- Under full local challenge coverage, excluding every true local
-- denial of a proposed requirement already commits one to it.
def Covers (P : R → Prop) :=
  ∀ w r, P r → ∃ a, d.here a = w ∧ d.about a = w ∧ d.denied a = r

theorem no_true_iff (P : R → Prop) (coverage : Covers d P) :
    (∀ a, d.about a = d.here a → P (d.denied a) → ¬ TrueDenial d holds a) ↔
    ∀ w r, P r → holds w r := by
  constructor
  · intro exclude w r req
    obtain ⟨a, here, about, denied⟩ := coverage w r req
    apply Classical.byContradiction
    intro fails
    apply exclude a (about.trans here.symm) (denied.symm ▸ req)
    simpa only [TrueDenial, about, denied] using fails
  · exact fun all a _ req claim => claim (all _ _ req)

-- What can be derived independently of that exclusion? Pool actual
-- uses across all speakers in one context, then close under the laws.
inductive Required (w : W) : R → Prop where
  | used (a : A) (r : R) (atW : d.here a = w) (use : d.uses a r) : Required w r
  | step (S : R → Prop) (r : R) (law : laws S r)
      (premises : ∀ i, S i → Required w i) : Required w r

theorem consistent : Compatible d laws (Required d laws) :=
  ⟨fun a r use => .used a r rfl use, fun _ S r law prem => .step S r law prem⟩

theorem least (ok : Compatible d laws holds) (w : W) (r : R)
    (needed : Required d laws w r) : holds w r := by
  induction needed with
  | used a i atW use => exact atW ▸ ok.actual a i use
  | step S i law _ ih => exact ok.closed w S i law ih

-- The profile P can stand for one specified condition or a whole theory.
-- This characterization ranges over all interpretations satisfying the
-- displayed assumptions. Stronger constraints can narrow that class.
theorem forced_iff (P : R → Prop) :
    (∀ I, Compatible d laws I → ∀ w r, P r → I w r) ↔
    ∀ w r, P r → Required d laws w r :=
  ⟨fun force => force _ (consistent d laws),
   fun justified I ok w r req => least d laws I ok w r (justified w r req)⟩

-- Two contexts, two candidate rules. A token names its location, the
-- context described and the rule challenged. Every triple occurs.
abbrev Token := Bool × Bool × Bool

def talk (u : Bool → Bool → Prop) : Debate Bool Bool Token where
  here a := a.1
  about a := a.2.1
  denied a := a.2.2
  uses a := u a.1

def noneGiven (_ : Bool → Prop) (_ : Bool) := False

theorem every_challenge (u : Bool → Bool → Prop) (w v r : Bool) :
    ∃ a, (talk u).here a = w ∧ (talk u).about a = v ∧ (talk u).denied a = r :=
  ⟨(w,v,r), rfl, rfl, rfl⟩

-- Every act uses a rule. No single rule holds in both contexts.
theorem different_rules :
    Compatible (talk Eq) noneGiven Eq ∧
    (∀ a, ∃ r, (talk Eq).uses a r) ∧ ¬ (∃ r, ∀ w : Bool, w = r) := by
  refine ⟨⟨fun _ _ use => use, fun _ _ _ no => no.elim⟩, fun a => ⟨a.1, rfl⟩, ?_⟩
  rintro ⟨r, all⟩
  exact Bool.false_ne_true ((all false).trans (all true).symm)

-- Rule 0 is shared. Rule 1 is present only in context 1.
def shared (w r : Bool) := r = false ∨ w = true

theorem shared_example :
    Compatible (talk shared) noneGiven shared ∧
    (∀ a, (talk shared).uses a false) ∧
    ¬ TrueDenial (talk shared) shared (false,false,false) ∧
    TrueDenial (talk shared) shared (false,false,true) ∧
    ((talk shared).uses (true,false,true) true ∧
      TrueDenial (talk shared) shared (true,false,true)) := by
  refine ⟨⟨fun _ _ use => use, fun _ _ _ no => no.elim⟩, fun _ => .inl rfl, ?_⟩
  simp [TrueDenial, talk, shared]

-- Conversely, a rule may hold everywhere without being needed by
-- everyone. With the extra rule of inference, both conditions follow.
def addRule (S : Bool → Prop) (r : Bool) := S false ∧ r = true

theorem extra_step :
    (¬ (talk shared).uses (false,false,true) true) ∧
    (∀ I, Compatible (talk shared) addRule I → ∀ w r, I w r) := by
  refine ⟨by simp [talk, shared], ?_⟩
  intro I ok w r
  have base : I w false := ok.actual (w,w,false) false (.inl rfl)
  cases r with
  | false => exact base
  | true =>
    exact ok.closed w (fun i => i = false) true ⟨rfl, rfl⟩
      (fun _ e => e.symm ▸ base)

#print axioms actual_rule
#print axioms local_denial
#print axioms no_true_iff
#print axioms consistent
#print axioms least
#print axioms forced_iff
#print axioms every_challenge
#print axioms different_rules
#print axioms shared_example
#print axioms extra_step

end CTMU.Denial
