/-
  Pilot C1. Read Langan's 2002 paper, pp. 20–21, on the
  Metaphysical Autology Principle, alongside the interview at
  25:39 and 1:03:35. The scope is a reconstruction of two requirements.

  A ground is a possible basis of an explanation. One ground may represent
  an entire network. "answers g q" means g supplies an adequate explanation
  of q, not that g utters a sentence. Adequacy is modeled as a primitive.
  We identify the grounds with relevant referents for this test. No bridge
  from explanation to causal influence is assumed.
-/

namespace CTMU.Pilot

structure Account (G Q : Type) where
  inside : G → Prop
  affects : G → Prop
  essential : Q → Prop
  meaningful : Q → Prop
  answers : G → Q → Prop
  whole : G
  wholeInside : inside whole

namespace Account
variable {G Q : Type} (m : Account G Q)

def CausalClosure : Prop :=
  ∀ g, m.affects g → m.inside g

def ReferenceClosure : Prop :=
  ∀ g q, m.answers g q → m.inside g

def InScope (q : Q) : Prop := m.essential q ∧ m.meaningful q

def NoGaps : Prop :=
  ∀ q, m.InScope q → ∃ g, m.answers g q

def Internal (q : Q) : Prop :=
  ∃ g, m.inside g ∧ m.answers g q

-- The extra premise about causal closure is unnecessary in this proof.
theorem internal_of_no_gaps (ref : m.ReferenceClosure) (complete : m.NoGaps)
    (q : Q) (scope : m.InScope q) : m.Internal q := by
  obtain ⟨g, answer⟩ := complete q scope
  exact ⟨g, ref g q answer, answer⟩

-- With reference closure fixed, requiring an internal ground for each
-- in-scope question has precisely the force of requiring an answer.
theorem equivalence (ref : m.ReferenceClosure) :
    m.NoGaps ↔ ∀ q, m.InScope q → m.Internal q := by
  constructor
  · exact m.internal_of_no_gaps ref
  · intro localized q scope
    obtain ⟨g, _, answer⟩ := localized q scope
    exact ⟨g, answer⟩

end Account

-- Countermodels for one essential, meaningful question, "Why does reality
-- exist?" The outsider is a candidate, not an assertion that something
-- beyond all reality exists. There is a real influence in every example.
inductive Ground where
  | whole
  | part
  | outsider
open Ground

def testCase (provides : Ground → Prop) : Account Ground Unit where
  inside := fun g => g ≠ outsider
  affects := fun g => g = part
  essential := fun _ => True
  meaningful := fun _ => True
  answers := fun g _ => provides g
  whole := whole
  wholeInside := by intro h; cases h

theorem causal (p : Ground → Prop) : (testCase p).CausalClosure := by
  intro g h
  change g = part at h
  subst g
  intro bad
  cases bad

def silentCase := testCase (fun _ => False)
def externalCase := testCase (fun g => g = outsider)
def partCase := testCase (fun g => g = part)
def wholeCase := testCase (fun g => g = whole)

-- A meaningful, essential question can still lack an answer when the
-- only rules concern location, even with nonempty internal influences.
theorem closure_without_answer :
    silentCase.CausalClosure ∧ silentCase.ReferenceClosure ∧
    silentCase.InScope () ∧ ¬ silentCase.Internal () := by
  refine ⟨causal _, fun _ _ h => False.elim h, ⟨True.intro, True.intro⟩, ?_⟩
  rintro ⟨_, _, h⟩
  exact h

-- A countermodel for the weaker causal reading. The stronger account
-- explicitly rules out this candidate by requiring reference closure.
theorem answers_without_localization :
    externalCase.CausalClosure ∧ externalCase.NoGaps ∧
    externalCase.InScope () ∧ ¬ externalCase.Internal () := by
  refine ⟨causal _, fun _ _ => ⟨outsider, rfl⟩, ⟨True.intro, True.intro⟩, ?_⟩
  rintro ⟨_, inside, answer⟩
  exact inside answer

-- Distinguish two readings of self-explanation. A network within reality
-- can supply a ground. Requiring the whole itself to be that ground is
-- a separate interpretation, not attributed to Langan as a requirement.
theorem part_suffices :
    partCase.CausalClosure ∧ partCase.ReferenceClosure ∧ partCase.NoGaps ∧
    partCase.Internal () ∧ ¬ partCase.answers partCase.whole () := by
  refine ⟨causal _, fun g _ h => causal (fun x => x = part) g h,
          fun _ _ => ⟨part, rfl⟩, ⟨part, ?_, rfl⟩, ?_⟩
  · intro h; cases h
  · intro h; cases h

theorem whole_also_possible :
    wholeCase.CausalClosure ∧ wholeCase.ReferenceClosure ∧ wholeCase.NoGaps ∧
    wholeCase.Internal () ∧ wholeCase.answers wholeCase.whole () := by
  refine ⟨causal _, ?_, fun _ _ => ⟨whole, rfl⟩,
          ⟨whole, wholeCase.wholeInside, rfl⟩, rfl⟩
  intro g _ h
  change g = whole at h
  subst g
  exact wholeCase.wholeInside

#print axioms Account.internal_of_no_gaps
#print axioms Account.equivalence
#print axioms closure_without_answer
#print axioms answers_without_localization
#print axioms part_suffices
#print axioms whole_also_possible
end CTMU.Pilot
