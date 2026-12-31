-- Phase 22. O is what the chooser can use, C the possible acts.
-- R o c means some admissible completion realizes this observation and act.
namespace Foreknowledge
variable {O C B K : Type}

def Robust (R : O → C → Prop) := ∀ p : O → C, ∃ o, R o (p o)

-- Classical direction: if each observation excludes an act, select an
-- excluded act at every observation. This policy has no completion.
theorem robust_iff (R : O → C → Prop) :
    Robust R ↔ ∃ o, ∀ c, R o c := by
  classical
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have missing : ∀ o, ∃ c, ¬ R o c := by
      intro o
      apply Classical.byContradiction
      intro allHere
      exact no ⟨o, fun c => Classical.byContradiction (fun nc => allHere ⟨c, nc⟩)⟩
    obtain ⟨o, ho⟩ := h (fun o => Classical.choose (missing o))
    exact Classical.choose_spec (missing o) ho
  · rintro ⟨o, h⟩ p
    exact ⟨o, h (p o)⟩

-- A separate completion per act can amount to an already visible answer.
theorem separate_insufficient (x y : C) (hne : x ≠ y) :
    (∀ c : C, ∃ o : C, o = c) ∧ ¬ Robust (fun o c : C => o = c) := by
  refine ⟨fun c => ⟨c, rfl⟩, ?_⟩
  intro h
  obtain ⟨_, a⟩ := (robust_iff _).mp h
  exact hne ((a x).symm.trans (a y))

theorem no_visible_forecast (R : O → C → Prop) (h : Robust R)
    (x y : C) (hne : x ≠ y) :
    ¬ ∃ predict : O → C, ∀ o c, R o c → predict o = c := by
  rintro ⟨predict, right⟩
  obtain ⟨o, a⟩ := (robust_iff R).mp h
  exact hne ((right o x (a x)).symm.trans (right o y (a y)))

-- t specifies the required filling for each act. See is the actor's trace.
def Fits (t : C → B) (see : B → O) (p : O → C) (b : B) :=
  b = t (p (see b))

theorem filling_iff (t : C → B) (see : B → O) :
    (∀ p, ∃ b, Fits t see p b) ↔ ∃ o, ∀ c, see (t c) = o := by
  constructor
  · intro h
    apply (robust_iff (fun o c => see (t c) = o)).mp
    intro p
    obtain ⟨b, hb⟩ := h p
    exact ⟨see b, congrArg see (Eq.symm hb)⟩
  · rintro ⟨o, h⟩ p
    refine ⟨t (p o), ?_⟩
    unfold Fits
    rw [h]

theorem unique_filling (t : C → B) (see : B → O)
    (allFit : ∀ p, ∃ b, Fits t see p b) (p : O → C)
    {a b : B} (ha : Fits t see p a) (hb : Fits t see p b) : a = b := by
  obtain ⟨o, h⟩ := (filling_iff t see).mp allFit
  have eq : see a = see b := by
    rw [show a = _ from ha, show b = _ from hb, h, h]
  exact Eq.trans ha ((congrArg (fun v => t (p v)) eq).trans (Eq.symm hb))

-- Keep includes records the chooser never sees. The update is made
-- after getting p (see start). The trace before that act must survive.
theorem preserve_iff (t : C → B) (see : B → O) (keep : B → K) (start : B) :
    (∀ p : O → C, keep (t (p (see start))) = keep start) ↔
      ∀ c, keep (t c) = keep start :=
  ⟨fun h c => h (fun _ => c), fun h p => h (p (see start))⟩

theorem preserved_fits (t : C → B) (see : B → O) (keep : B → K) (start : B)
    (visible : ∀ a b, keep a = keep b → see a = see b)
    (p : O → C) (same : keep (t (p (see start))) = keep start) :
    Fits t see p (t (p (see start))) := by
  unfold Fits
  rw [visible _ _ same]

-- A private earlier label can encode the act without being available
-- to the actor. Holding the entire label fixed changes the comparison.
theorem label_fixes (t : C → B) (decode : B → C) (right : ∀ c, decode (t c) = c)
    {a b : C} (same : t a = t b) : a = b :=
  (right a).symm.trans ((congrArg decode same).trans (right b))

#print axioms robust_iff
#print axioms separate_insufficient
#print axioms no_visible_forecast
#print axioms filling_iff
#print axioms unique_filling
#print axioms preserve_iff
#print axioms preserved_fits
#print axioms label_fixes
end Foreknowledge
