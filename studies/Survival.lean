/-
  Individual identity across embodiments, reconstructed for the interview
  at 1:25:11–1:26:45, 2:18:56–2:20:31 and 3:16:19–3:18:07.
  A and B index separate sets of body sites. These are comparison stages,
  without an assumption about time between them. R indexes records.
  This file analyzes conditional tracking, not a physical transfer mechanism.
-/
namespace CTMU.Survival

-- What a comparison might reveal, apart from who the individuals are.
structure Evidence (A B R G : Type) where
  earlierGlobal : A → G
  laterGlobal : B → G
  history : A → R → Prop
  archived : G → R → Prop
  hasSite : B → Prop
  recalls : B → R → Prop
  possible : A → B → Prop

-- I indexes individuals. Many individuals can project to one global level G.
structure Assignment (A B I G : Type) where
  earlier : A → I
  later : B → I
  project : I → G

variable {A B R G I : Type} (e : Evidence A B R G) (w : Assignment A B I G)

def Retained := ∀ a r, e.history a r → e.archived (e.earlierGlobal a) r
def Sited := ∀ b r, e.recalls b r → e.hasSite b
def Match (a : A) (b : B) := ∀ r, e.history a r ↔ e.recalls b r
def Same (a : A) (b : B) := w.earlier a = w.later b
def Survives (a : A) := ∃ b, Same w a b
def HasPast (b : B) := ∃ a, Same w a b

-- Distinct sites within a stage bear distinct individual identities.
-- A candidate relation may include copies or other false positives.
structure Fits : Prop where
  oldGlobal : ∀ a, w.project (w.earlier a) = e.earlierGlobal a
  newGlobal : ∀ b, w.project (w.later b) = e.laterGlobal b
  oldDistinct : ∀ a a', w.earlier a = w.earlier a' → a = a'
  newDistinct : ∀ b b', w.later b = w.later b' → b = b'
  allowed : ∀ a b, Same w a b → e.possible a b

variable {e w}

theorem no_site_no_recall (h : Sited e) (b : B) (none : ¬ e.hasSite b) :
    ∀ r, ¬ e.recalls b r := fun r recall => none (h b r recall)

theorem shared_projection (fit : Fits e w) {a : A} {b : B} (same : Same w a b) :
    e.earlierGlobal a = e.laterGlobal b :=
  (fit.oldGlobal a).symm.trans ((congrArg w.project same).trans (fit.newGlobal b))

theorem nonbranching (fit : Fits e w) {a : A} {b c : B}
    (first : Same w a b) (second : Same w a c) : b = c :=
  fit.newDistinct b c (Eq.trans (Eq.symm first) second)

-- If this later person is known to be a returnee, one admissible origin
-- determines the individual. The returnee condition is a real assumption.
theorem unique_origin (fit : Fits e w) {a : A} {b : B}
    (past : HasPast w b) (only : ∀ x, e.possible x b → x = a) : Same w a b := by
  obtain ⟨x, eq⟩ := past
  have forced := only x (fit.allowed x b eq)
  subst x
  exact eq

-- Two origins remain possible, but one is already tracked to a different body.
theorem by_exclusion (fit : Fits e w) {a x : A} {b c : B}
    (past : HasPast w b) (either : ∀ y, e.possible y b → y = a ∨ y = x)
    (taken : Same w x c) (distinct : b ≠ c) : Same w a b := by
  obtain ⟨y, eq⟩ := past
  rcases either y (fit.allowed y b eq) with first | second
  · subst y
    exact eq
  · subst y
    exact False.elim (distinct (nonbranching fit eq taken))

-- In each example two earlier histories are retained. Both later sites
-- either retrieve exactly the first history, or retrieve nothing.
abbrev View := Evidence Bool Bool (Option Bool) Unit

def view (possible : Bool → Bool → Prop) (remember : Prop) : View where
  earlierGlobal := fun _ => ()
  laterGlobal := fun _ => ()
  history := fun a r => r = some a
  archived := fun _ r => ∃ a, r = some a
  hasSite := fun _ => True
  recalls := fun _ r => r = some false ∧ remember
  possible := possible

theorem evidence_present (p : Bool → Bool → Prop) (remember : Prop) :
    Retained (view p remember) ∧ Sited (view p remember) ∧
    (∀ a, (view p remember).history a (some a)) ∧
    ∀ a b, (view p remember).earlierGlobal a = (view p remember).laterGlobal b :=
  ⟨fun a _ h => ⟨a, h⟩, fun _ _ _ => True.intro, fun _ => rfl, fun _ _ => rfl⟩

inductive Person where
  | original (i : Bool)
  | fresh (i : Bool)
open Person

def assign (new : Bool → Person) : Assignment Bool Bool Person Unit :=
  ⟨original, new, fun _ => ()⟩

def straight := assign original
def swapped := assign (fun b => original (!b))
def newPeople := assign fresh

theorem straight_fits (p : Bool → Bool → Prop) (sameIndex : ∀ a, p a a) (r : Prop) :
    Fits (view p r) straight := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ _ h => original.inj h,
    fun _ _ h => original.inj h, ?_⟩
  intro a b h
  have equal : a = b := original.inj h
  subst b
  exact sameIndex a

-- A newly originated person may access a record without having lived it.
theorem fresh_fits (p : Bool → Bool → Prop) (r : Prop) :
    Fits (view p r) newPeople ∧ ∀ a, ¬ Survives newPeople a := by
  refine ⟨⟨fun _ => rfl, fun _ => rfl, fun _ _ h => original.inj h,
    fun _ _ h => fresh.inj h, ?_⟩, ?_⟩
  · intro a b h
    cases h
  · rintro a ⟨_, h⟩
    cases h

def copied := view (fun _ _ => True) True

-- Identical records and projections permit either one-to-one matching.
-- The third assignment fits the same facts with no returning individuals.
theorem copied_history :
    Retained copied ∧ Sited copied ∧ (∀ b, Match copied false b) ∧
    Fits copied straight ∧ Fits copied swapped ∧ Fits copied newPeople ∧
    (∀ b, HasPast straight b ∧ HasPast swapped b) ∧
    Same straight false false ∧ Same swapped false true ∧
    ¬ Same swapped false false ∧ (∀ a, ¬ Survives newPeople a) := by
  have freshCase := fresh_fits (fun _ _ => True) True
  have facts := evidence_present (fun _ _ => True) True
  refine ⟨facts.1, facts.2.1, ?_, straight_fits _ (fun _ => True.intro) _,
    ?_, freshCase.1, fun b => ⟨⟨b, rfl⟩, ⟨!b, rfl⟩⟩, rfl, rfl, ?_, freshCase.2⟩
  · exact fun _ _ => ⟨fun h => ⟨h, True.intro⟩, fun h => h.1⟩
  · exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ h => original.inj h,
      fun _ _ h => Bool.not_inj (original.inj h), fun _ _ _ => True.intro⟩
  · intro h
    exact Bool.false_ne_true (original.inj h)

-- An independent provenance constraint rules out one of four pairings.
-- Site true could only continue person true. Site false admits either origin.
def provenance (a b : Bool) := b = false ∨ a = true
def silent := view provenance False

theorem silent_tracking {I : Type} {w : Assignment Bool Bool I Unit}
    (fit : Fits silent w) (past : ∀ b, HasPast w b) : ∀ a, Same w a a := by
  have fixed : Same w true true := by
    apply unique_origin fit (past true)
    intro x possible
    rcases possible with bad | good
    · cases bad
    · exact good
  intro a
  cases a with
  | true => exact fixed
  | false =>
    apply by_exclusion fit (past false) _ fixed Bool.false_ne_true
    intro x _
    cases x with
    | false => exact .inl rfl
    | true => exact .inr rfl

theorem no_retrieval :
    Retained silent ∧ (∀ b r, ¬ silent.recalls b r) ∧
    Fits silent straight ∧ (∀ b, HasPast straight b) ∧ (∀ a, Survives straight a) ∧
    Fits silent newPeople ∧ (∀ a, ¬ Survives newPeople a) := by
  have diagonal : ∀ a, provenance a a := by
    intro a
    cases a with
    | false => exact .inl rfl
    | true => exact .inr rfl
  have freshCase := fresh_fits provenance False
  exact ⟨(evidence_present provenance False).1, fun _ _ h => h.2,
    straight_fits _ diagonal _, fun b => ⟨b, rfl⟩, fun a => ⟨a, rfl⟩,
    freshCase.1, freshCase.2⟩

#print axioms no_site_no_recall
#print axioms shared_projection
#print axioms nonbranching
#print axioms unique_origin
#print axioms by_exclusion
#print axioms evidence_present
#print axioms straight_fits
#print axioms fresh_fits
#print axioms copied_history
#print axioms silent_tracking
#print axioms no_retrieval

end CTMU.Survival
