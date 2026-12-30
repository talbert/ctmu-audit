/-
  C2. Langan (2002), pp. 20–21 and note 33, p. 55.
  A reconstruction in Lean 4.15.0. Standalone, using the C1 meanings
  of inside, affects, answers, InScope, ReferenceClosure and NoGaps.
  An exterior candidate need not be a real external object.
-/
namespace CTMU.C2

structure Network (G Q : Type) where
  inside : G → Prop
  affects : G → Prop
  whole : G
  wholeInside : inside whole
  code : Nat → G → Bool
  defines : G → G → Prop
  essential : Q → Prop
  meaningful : Q → Prop
  subject : Q → G
  answers : G → Q → Prop
  link : Q → Q → Prop

-- Finite directed paths. The zero-step case counts an answer already present.
inductive Path {Q : Type} (link : Q → Q → Prop) (p : Q) : Q → Prop where
  | here : Path link p p
  | extend {q r : Q} : Path link p q → link q r → Path link p r

namespace Network
variable {G Q : Type} (m : Network G Q)

def InScope (q : Q) := m.essential q ∧ m.meaningful q
def CausalClosure := ∀ g, m.affects g → m.inside g
def ReferenceClosure := ∀ g q, m.answers g q → m.inside g
def NoGaps := ∀ q, m.InScope q → ∃ g, m.answers g q

-- Both labels occur. At every stage they classify the same candidates correctly.
def Stable :=
  (∃ g, ¬ m.inside g) ∧
  ∀ t g, (m.code t g = true ↔ m.inside g) ∧ m.code (t+1) g = m.code t g

def Represented := ∀ q, m.InScope q → m.inside (m.subject q)

def Mutual :=
  (∀ g h, m.defines g h → m.inside g ∧ m.inside h) ∧
  ∀ h, m.inside h → ∃ g, g ≠ h ∧ m.defines g h ∧ m.defines h g

-- All internal pairs, even identical ones, participate in definition.
def AllPairs := ∀ g h, m.inside g → m.inside h → m.defines g h

theorem definitional_partner (reprQ : m.Represented) (defs : m.Mutual)
    (q : Q) (hq : m.InScope q) :
    ∃ g, g ≠ m.subject q ∧ m.defines g (m.subject q) ∧ m.defines (m.subject q) g :=
  defs.2 _ (reprQ q hq)

-- Reading 1. Each question must be paired with a defining term that explains it.
def AdequatePairing :=
  ∀ q, m.InScope q → ∃ g, m.defines g (m.subject q) ∧ m.answers g q

theorem pairing_iff (ref : m.ReferenceClosure) (reprQ : m.Represented)
    (allPairs : m.AllPairs) : m.AdequatePairing ↔ m.NoGaps := by
  constructor
  · intro h q hq
    obtain ⟨g, _, ans⟩ := h q hq
    exact ⟨g, ans⟩
  · intro h q hq
    obtain ⟨g, ans⟩ := h q hq
    exact ⟨g, allPairs _ _ (ref g q ans) (reprQ q hq), ans⟩

-- Reading 2. A link p → q licenses reusing an adequate ground of p for q.
-- The link is a proposed inference. Composes says these inferences are sound.
def Composes := ∀ g p q, m.answers g p → m.link p q → m.answers g q

def Covered :=
  ∀ q, m.InScope q → ∃ g p, m.answers g p ∧ Path m.link p q

theorem propagate (comp : m.Composes) {g : G} {p q : Q}
    (ans : m.answers g p) (path : Path m.link p q) : m.answers g q := by
  induction path with
  | here => exact ans
  | extend _ edge previous => exact comp _ _ _ previous edge

theorem coverage_iff (comp : m.Composes) : m.Covered ↔ m.NoGaps := by
  constructor
  · intro h q hq
    obtain ⟨g, _, ans, path⟩ := h q hq
    exact ⟨g, m.propagate comp ans path⟩
  · intro h q hq
    obtain ⟨g, ans⟩ := h q hq
    exact ⟨g, q, ans, .here⟩

-- A way to justify coverage independently. Specify starting questions first.
def FromBase (base : Q → Prop) :=
  ∀ q, m.InScope q → ∃ p, base p ∧ Path m.link p q

theorem covered_from_base (base : Q → Prop)
    (seeds : ∀ p, base p → ∃ g, m.answers g p)
    (paths : m.FromBase base) : m.Covered := by
  intro q hq
  obtain ⟨p, hp, path⟩ := paths q hq
  obtain ⟨g, ans⟩ := seeds p hp
  exact ⟨g, p, ans, path⟩

end Network

inductive Ground where
  | whole | part | outside
inductive Question where
  | seed | detail | origin
open Ground Question

def label : Ground → Bool
  | outside => false
  | _ => true

-- The actual link seed → detail and both its answers are always present.
-- addLink enables detail → origin, supply provides an answer to origin.
def sample (addLink supply : Prop) : Network Ground Question where
  inside := fun g => label g = true
  affects := fun g => g = part
  whole := whole
  wholeInside := rfl
  code := fun _ => label
  defines := fun g h => label g = true ∧ label h = true
  essential := fun _ => True
  meaningful := fun _ => True
  subject := fun q => match q with
    | detail => part
    | _ => whole
  answers := fun g q => g = part ∧ (q ≠ origin ∨ supply)
  link := fun p q => (p = seed ∧ q = detail) ∨ (p = detail ∧ q = origin ∧ addLink)

-- This bundle makes the common background of all examples explicit.
structure Background (m : Network Ground Question) : Prop where
  stable : m.Stable
  causal : m.CausalClosure
  reference : m.ReferenceClosure
  hasMutual : m.Mutual
  allPairs : m.AllPairs
  represented : m.Represented
  scope : ∀ q, m.InScope q
  activity : m.affects part
  activeLink : m.answers part seed ∧ m.link seed detail ∧ m.answers part detail

theorem background (l a : Prop) : Background (sample l a) := by
  constructor
  · exact ⟨⟨outside, by intro h; cases h⟩, fun _ _ => ⟨Iff.rfl, rfl⟩⟩
  · intro g h
    change g = part at h
    subst g
    rfl
  · intro g _ h
    have hg : g = part := h.1
    subst g
    rfl
  · refine ⟨fun _ _ h => h, ?_⟩
    intro g hg
    cases g with
    | whole => exact ⟨part, (by intro h; cases h), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    | part => exact ⟨whole, (by intro h; cases h), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    | outside => cases hg
  · exact fun _ _ hg hh => ⟨hg, hh⟩
  · intro q _
    cases q <;> rfl
  · exact fun _ => ⟨True.intro, True.intro⟩
  · rfl
  · exact ⟨⟨rfl, .inl (by intro h; cases h)⟩, .inl ⟨rfl, rfl⟩,
           ⟨rfl, .inl (by intro h; cases h)⟩⟩

def base (q : Question) := q = seed

theorem linked (a : Prop) : (sample True a).FromBase base := by
  have step : Path (sample True a).link seed detail := .extend .here (.inl ⟨rfl, rfl⟩)
  intro q _
  refine ⟨seed, rfl, ?_⟩
  cases q with
  | seed => exact .here
  | detail => exact step
  | origin => exact .extend step (.inr ⟨rfl, rfl, True.intro⟩)

theorem gap (l : Prop) : ¬ (sample l False).NoGaps := by
  intro h
  obtain ⟨_, _, impossible⟩ := h origin ((background l False).scope origin)
  exact impossible.elim (fun no => no rfl) id

-- Even the fully connected definition graph does not ensure sound transfers.
theorem stability_without_composition :
    Background (sample True False) ∧ (sample True False).Covered ∧
    ¬ (sample True False).Composes ∧ ¬ (sample True False).NoGaps := by
  have bg := background True False
  have cov := (sample True False).covered_from_base base
    (by intro p hp; change p = seed at hp; subst p; exact ⟨part, bg.activeLink.1⟩) (linked False)
  exact ⟨bg, cov, fun comp => gap True (((sample True False).coverage_iff comp).mp cov),
    gap True⟩

-- A genuine, sound transfer occurs. The question about origin is disconnected.
theorem composition_without_coverage :
    Background (sample False False) ∧ (sample False False).Composes ∧
    ¬ (sample False False).Covered ∧ ¬ (sample False False).NoGaps := by
  have comp : (sample False False).Composes := by
    intro g p q ans edge
    rcases edge with ⟨_, hq⟩ | ⟨_, _, bad⟩
    · subst q
      exact ⟨ans.1, .inl (by intro h; cases h)⟩
    · exact False.elim bad
  exact ⟨background _ _, comp, fun c => gap False
    (((sample False False).coverage_iff comp).mp c), gap False⟩

theorem complete_example :
    Background (sample True True) ∧ (sample True True).Composes ∧
    (sample True True).FromBase base ∧ (sample True True).NoGaps :=
  ⟨background _ _, fun _ _ _ ans _ => ⟨ans.1, .inr True.intro⟩,
    linked True, fun _ _ => ⟨part, rfl, .inr True.intro⟩⟩

-- Specifying a starting set before asking about reachability is stronger.
theorem complete_without_base_paths :
    Background (sample False True) ∧ (sample False True).Composes ∧
    (sample False True).NoGaps ∧ ¬ (sample False True).FromBase base := by
  refine ⟨background _ _, fun _ _ _ ans _ => ⟨ans.1, .inr True.intro⟩,
    fun _ _ => ⟨part, rfl, .inr True.intro⟩, ?_⟩
  intro h
  obtain ⟨p, hp, path⟩ := h origin ((background False True).scope origin)
  have keep : ∀ q, Path (sample False True).link p q → q ≠ origin := by
    intro q trace
    cases trace with
    | here => change p = seed at hp; subst p; intro bad; cases bad
    | extend _ edge =>
      rcases edge with ⟨_, hq⟩ | ⟨_, _, bad⟩
      · subst q; intro bad; cases bad
      · exact False.elim bad
  exact keep origin path rfl

#print axioms Network.definitional_partner
#print axioms Network.pairing_iff
#print axioms Network.propagate
#print axioms Network.coverage_iff
#print axioms Network.covered_from_base
#print axioms background
#print axioms linked
#print axioms gap
#print axioms stability_without_composition
#print axioms composition_without_coverage
#print axioms complete_example
#print axioms complete_without_base_paths

-- Cross-check against C5. Even if the rule assigning explanatory
-- grounds is total, adequate and idempotent, its fixed point can be a
-- proper part. This is one projection of E.2 onto the C2 question model.
def selectGround (_ : Ground) : Ground := part
theorem complete_not_fixed :
    Background (sample True True) ∧ (sample True True).Composes ∧
    (sample True True).FromBase base ∧ (sample True True).NoGaps ∧
    (∀ q, (sample True True).answers (selectGround ((sample True True).subject q)) q) ∧
    (∀ x, selectGround (selectGround x) = selectGround x) ∧
    (sample True True).subject origin = whole ∧ selectGround whole ≠ whole ∧
    ¬(sample True True).answers whole origin := by
  obtain ⟨bg, comp, paths, gaps⟩ := complete_example
  exact ⟨bg, comp, paths, gaps, fun _ => ⟨rfl, .inr trivial⟩, fun _ => rfl, rfl,
    (by intro h; cases h), fun h => by cases h.1⟩

#print axioms complete_not_fixed
end CTMU.C2
