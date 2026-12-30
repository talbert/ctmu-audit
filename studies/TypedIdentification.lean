/-
  Phase 12. Three readings of identification.

  Langan (2017), pp. 324–326, E.4 relates whole L and U by definition
  functions. First take D and S to be spaces of possible whole arguments.
  A pair is one simultaneous solution of the equations. The functions
  remain parameters. No temporal order or preferred solution is assumed.

  A different reading treats D and S as types of individual tokens and
  takes images of sets of tokens. E.5–E.6 motivate testing round trips.
  Applying idempotence to their composites is an extra reconstruction.
  The paper assigns logical idempotence to M.

  Finally, applying a law to a state is a third operation. A chosen
  law–state pair is provided to this test. No ranking is built in.
-/
namespace CTMU.TypedIdentification

variable {D S : Type}

def Idem (p : D → D) := ∀ d, p (p d) = p d
def Retracts (f : D → S) (g : S → D) := ∀ s, f (g s) = s
def Pair (f : D → S) (g : S → D) (d : D) (s : S) := f d = s ∧ g s = d

def UniquePair (f : D → S) (g : S → D) :=
  ∃ d s, Pair f g d s ∧ ∀ e t, Pair f g e t → e = d ∧ t = s

section Equations
variable (f : D → S) (g : S → D)

theorem pair_iff (d : D) (s : S) :
    Pair f g d s ↔ g (f d) = d ∧ s = f d := by
  constructor
  · rintro ⟨rfl, back⟩
    exact ⟨back, rfl⟩
  · rintro ⟨back, rfl⟩
    exact ⟨rfl, back⟩

theorem unique_iff_one_fixed :
    UniquePair f g ↔ ∃ d, g (f d) = d ∧ ∀ e, g (f e) = e → e = d := by
  constructor
  · rintro ⟨d, s, pair, only⟩
    exact ⟨d, ((pair_iff f g d s).mp pair).1, fun e fixed => (only e _ ⟨rfl, fixed⟩).1⟩
  · rintro ⟨d, fixed, only⟩
    refine ⟨d, f d, ⟨rfl, fixed⟩, ?_⟩
    intro e t pair
    obtain ⟨back, rfl⟩ := (pair_iff f g e t).mp pair
    exact ⟨only e back, congrArg f (only e back)⟩

-- A single idempotent composite gives a solution from each starting
-- candidate. If there are no candidates there need be no solution.
theorem pair_after (stable : Idem (g ∘ f)) (d : D) :
    Pair f g (g (f d)) (f (g (f d))) := ⟨rfl, stable d⟩

theorem unique_iff_constant (stable : Idem (g ∘ f)) :
    UniquePair f g ↔ ∃ d, ∀ e, g (f e) = d := by
  rw [unique_iff_one_fixed]
  constructor
  · rintro ⟨d, _, only⟩
    exact ⟨d, fun e => only _ (stable e)⟩
  · rintro ⟨d, all⟩
    exact ⟨d, all d, fun e fixed => fixed.symm.trans (all e)⟩

-- A retraction represents every state by a description, and hence
-- supplies one pair per state. Descriptions can still have aliases.
theorem retract_iff_all_states :
    Retracts f g ↔ ∀ s, ∃ d, Pair f g d s := by
  constructor
  · exact fun back s => ⟨g s, back s, rfl⟩
  · intro all s
    obtain ⟨d, forward, back⟩ := all s
    exact (congrArg f back).trans forward

theorem retract_projects (back : Retracts f g) : Idem (g ∘ f) :=
  fun d => congrArg g (back (f d))

theorem retract_unique_iff (back : Retracts f g) :
    UniquePair f g ↔ ∃ s : S, ∀ t, t = s := by
  constructor
  · rintro ⟨d, s, _, only⟩
    exact ⟨s, fun t => (only _ t ⟨back t, rfl⟩).2⟩
  · rintro ⟨s, all⟩
    exact ⟨g s, s, ⟨back s, rfl⟩,
      fun _ t pair => ⟨pair.2.symm.trans (congrArg g (all t)), all t⟩⟩

end Equations

-- On the token reading the sets are predicates. Each chosen domain
-- equals the entire image of the other under the corresponding map.
def Image (f : D → S) (A : D → Prop) (s : S) := ∃ d, A d ∧ f d = s

def Exact (f : D → S) (g : S → D) (A : D → Prop) (B : S → Prop) :=
  (∀ d, A d ↔ Image g B d) ∧ (∀ s, B s ↔ Image f A s)

section Domains
variable (f : D → S) (g : S → D) (A : D → Prop) (B : S → Prop)

theorem singleton_iff (d : D) (s : S) :
    Exact f g (fun x => x = d) (fun y => y = s) ↔ Pair f g d s := by
  constructor
  · intro exactDomains
    obtain ⟨y, hy, back⟩ := (exactDomains.1 d).mp rfl
    subst y
    obtain ⟨x, hx, forward⟩ := (exactDomains.2 s).mp rfl
    subst x
    exact ⟨forward, back⟩
  · rintro ⟨forward, back⟩
    constructor
    · intro x
      constructor
      · rintro rfl
        exact ⟨s, rfl, back⟩
      · rintro ⟨_, rfl, hx⟩
        exact hx.symm.trans back
    · intro y
      constructor
      · rintro rfl
        exact ⟨d, rfl, forward⟩
      · rintro ⟨_, rfl, hy⟩
        exact hy.symm.trans forward

theorem image_round_trip (domains : Exact f g A B) (d : D) :
    A d ↔ Image (g ∘ f) A d := by
  constructor
  · intro ad
    obtain ⟨s, bs, back⟩ := (domains.1 d).mp ad
    obtain ⟨e, ae, forward⟩ := (domains.2 s).mp bs
    exact ⟨e, ae, (congrArg g forward).trans back⟩
  · rintro ⟨e, ae, back⟩
    exact (domains.1 d).mpr ⟨_, (domains.2 _).mpr ⟨e, ae, rfl⟩, back⟩

-- On exact domains an idempotent round trip is the identity there.
-- This already constrains the other domain as shown below.
theorem identity_on_domain (domains : Exact f g A B) (stable : Idem (g ∘ f))
    (d : D) (ad : A d) : g (f d) = d := by
  obtain ⟨e, _, rfl⟩ := (image_round_trip f g A B domains d).mp ad
  exact stable e

-- Even one idempotent composite suffices to make every member of either
-- domain part of a mutual pair. The second domain is already an image.
theorem both_on_domains (domains : Exact f g A B) (stable : Idem (g ∘ f)) :
    (∀ d, A d → Pair f g d (f d)) ∧ (∀ s, B s → Pair f g (g s) s) := by
  have fixes := identity_on_domain f g A B domains stable
  refine ⟨fun d ad => ⟨rfl, fixes d ad⟩, ?_⟩
  intro s bs
  obtain ⟨d, ad, rfl⟩ := (domains.2 s).mp bs
  exact ⟨congrArg f (fixes d ad), rfl⟩

-- Conversely any subset of fixed descriptions supports an exact domain.
theorem exact_from_fixed (fixes : ∀ d, A d → g (f d) = d) :
    Exact f g A (Image f A) := by
  refine ⟨?_, fun _ => Iff.rfl⟩
  intro d
  constructor
  · intro ad
    exact ⟨f d, ⟨d, ad, rfl⟩, fixes d ad⟩
  · rintro ⟨_, ⟨e, ae, rfl⟩, back⟩
    exact ((fixes e ae).symm.trans back) ▸ ae

-- Characterization up to pointwise membership, including the empty pair.
theorem exact_iff (stable : Idem (g ∘ f)) :
    Exact f g A B ↔ (∀ d, A d → g (f d) = d) ∧ (∀ s, B s ↔ Image f A s) := by
  constructor
  · intro dom
    exact ⟨identity_on_domain f g A B dom stable, dom.2⟩
  · rintro ⟨fixed, img⟩
    have changeB : B = Image f A := funext (fun s => propext (img s))
    rw [changeB]
    exact exact_from_fixed f g A fixed

end Domains

def UniqueDomains (f : D → S) (g : S → D) :=
  ∃ A B, Exact f g A B ∧ (∃ d, A d) ∧
    ∀ X Y, Exact f g X Y → (∃ d, X d) → X = A ∧ Y = B

theorem unique_domains_iff (f : D → S) (g : S → D) (stable : Idem (g ∘ f)) :
    UniqueDomains f g ↔ UniquePair f g := by
  constructor
  · rintro ⟨A, B, dom, ⟨d, ad⟩, only⟩
    have pair := (both_on_domains f g A B dom stable).1 d ad
    refine ⟨d, f d, pair, ?_⟩
    intro e t other
    have first := only _ _ ((singleton_iff f g _ _).mpr pair) ⟨d, rfl⟩
    have second := only _ _ ((singleton_iff f g _ _).mpr other) ⟨e, rfl⟩
    have same : e = d :=
      Eq.mp (congrFun (second.1.trans first.1.symm) e) (Eq.refl e)
    exact ⟨same, other.1.symm.trans (congrArg f same)⟩
  · rintro ⟨d, s, pair, only⟩
    refine ⟨_, _, (singleton_iff f g _ _).mpr pair, ⟨d, rfl⟩, ?_⟩
    rintro A B dom ⟨e, ae⟩
    obtain ⟨left, right⟩ := both_on_domains f g A B dom stable
    obtain ⟨ed, es⟩ := only _ _ (left e ae)
    have bs : B s := (dom.2 s).mpr ⟨e, ae, es⟩
    have ad : A d := ed ▸ ae
    exact ⟨funext fun x => propext ⟨fun ax => (only _ _ (left x ax)).1,
                                     fun xd => xd.symm ▸ ad⟩,
           funext fun y => propext ⟨fun by' => (only _ _ (right y by')).2,
                                     fun ys => ys.symm ▸ bs⟩⟩

namespace DomainExamples

-- A single nonempty exact pair of sets can coexist with no mutual
-- token pair at all. Each function is even bijective in this example.
theorem swap :
    UniqueDomains (id : Bool → Bool) Bool.not ∧
    ¬ ∃ d s, Pair (id : Bool → Bool) Bool.not d s := by
  constructor
  · refine ⟨fun _ => True, fun _ => True, ?_, ⟨false, trivial⟩, ?_⟩
    · constructor
      · intro d
        exact ⟨fun _ => ⟨!d, trivial, by cases d <;> rfl⟩, fun _ => trivial⟩
      · exact fun s => ⟨fun _ => ⟨s, trivial, rfl⟩, fun _ => trivial⟩
    · rintro A B dom ⟨d, ad⟩
      have other : A (!d) :=
        (image_round_trip id Bool.not A B dom _).mpr ⟨d, ad, rfl⟩
      have all : ∀ e, A e := by
        intro e
        cases d <;> cases e <;> first | exact ad | exact other
      exact ⟨funext fun e => propext ⟨fun _ => trivial, fun _ => all e⟩,
        funext fun s => propext ⟨fun _ => trivial, fun _ =>
          (dom.2 s).mpr ⟨s, all s, rfl⟩⟩⟩
  · rintro ⟨d, s, p⟩
    have fixed := ((pair_iff _ _ _ _).mp p).1
    cases d <;> contradiction

-- Idempotence on one side alone need not imply it on the other
-- outside exact domains.
def tag (d : Bool) := (d, false)
def last (x : Bool × Bool) := x.2

theorem asymmetric :
    Idem (last ∘ tag) ∧ ¬ Idem (tag ∘ last) :=
  ⟨fun _ => rfl, fun stable => (by decide : (false, false) ≠ (true, false))
    (stable (false, true))⟩

-- Both composites may be idempotent even when neither is an identity.
def erase (_ : Bool) := false

theorem projections :
    Idem (erase ∘ id) ∧ Idem (id ∘ erase) ∧
    ¬ Retracts id erase ∧ ¬ Retracts erase id ∧ UniquePair id erase := by
  have stable : Idem (erase ∘ id) := fun _ => rfl
  exact ⟨stable, fun _ => rfl, fun h => (by decide : false ≠ true) (h true),
    fun h => (by decide : false ≠ true) (h true),
    (unique_iff_constant _ _ stable).mpr ⟨false, fun _ => rfl⟩⟩

theorem one_retraction :
    Retracts Prod.fst tag ∧ ¬ Retracts tag Prod.fst :=
  ⟨fun _ => rfl, fun h => (by decide : (true, false) ≠ (true, true)) (h (true, true))⟩

theorem inverse_many :
    Retracts Bool.not Bool.not ∧ ¬ UniquePair Bool.not Bool.not := by
  have back : Retracts Bool.not Bool.not := by intro b; cases b <;> rfl
  refine ⟨back, ?_⟩
  intro unique
  obtain ⟨_, all⟩ := (retract_unique_iff _ _ back).mp unique
  exact (by decide : false ≠ true) ((all false).trans (all true).symm)

end DomainExamples

-- D is now a law type, S an input/output state type. With only
-- act : D → S → S, the second argument of act d must be a state.
-- For a state representation of the law supply code : D → S.
def self (act : D → S → S) (code : D → S) (d : D) := act d (code d)

-- Conservation of the decoded law is a substantive condition on a row.
def Keeps (read : S → D) (row : S → S) := ∀ x, read (row x) = read x

def SeparatesFixed (read : S → D) (row : S → S) :=
  ∀ x y, row x = x → row y = y → read x = read y → x = y

section Application
variable (read : S → D) (row : S → S)

-- Exact freedom for one row, with the selected state s held stationary.
-- In the reverse direction it suffices to change a single table entry.
theorem possible_iff (s x y : S) :
    (∃ a, Idem a ∧ Keeps read a ∧ a s = s ∧ a x = y) ↔
      read y = read x ∧ (x = s → y = s) := by
  constructor
  · rintro ⟨a, _, keep, station, rfl⟩
    exact ⟨keep x, fun eq => (congrArg a eq).trans station⟩
  · classical
    rintro ⟨same, forced⟩
    let a := fun z => if z = x then y else z
    refine ⟨a, ?_, ?_, ?_, if_pos rfl⟩
    · intro z
      have fy : a y = y := by simp [a]
      by_cases eq : z = x
      · rw [eq, show a x = y from if_pos rfl]
        exact fy
      · have fz : a z = z := if_neg eq
        rw [fz, fz]
    · intro z
      by_cases eq : z = x
      · simpa [a, eq] using same
      · simp [a, eq]
    · by_cases eq : s = x
      · exact (if_pos eq).trans (forced eq.symm)
      · exact if_neg eq

-- Under idempotence and conservation, demanding uniqueness
-- just within the selected class has the same strength as recovery from
-- every representation in that class.
theorem local_uniqueness_iff (s : S) (stable : Idem row)
    (keep : Keeps read row) :
    (∀ y, row y = y → read y = read s → y = s) ↔
    (∀ x, read x = read s → row x = s) := by
  constructor
  · exact fun only x same => only _ (stable x) ((keep x).trans same)
  · exact fun all y fixed same => fixed.symm.trans (all y same)

-- A uniform condition on every fixed output gives an exact test for a
-- specific code. This does not presume that encoding and pairing agree.
theorem encoded_recovery (act : D → S → S) (code : D → S) (d : D) (s : S)
    (paired : read s = d) (station : act d s = s) (stable : Idem (act d))
    (keep : Keeps read (act d)) (sep : SeparatesFixed read (act d)) :
    self act code d = s ↔ read (code d) = d := by
  constructor
  · intro reached
    exact (keep _).symm.trans ((congrArg read reached).trans paired)
  · intro represented
    exact sep _ _ (stable _) station ((keep _).trans (represented.trans paired.symm))

-- Inverse round trips plus a faithful code collapse the distinction
-- between the code and its paired state. Stationarity then suffices.
theorem inverse_recovery (f : D → S) (act : D → S → S) (code : D → S)
    (back : Retracts f read) (d : D) (s : S) (pair : Pair f read d s)
    (faithful : read (code d) = d) (station : act d s = s) :
    code d = s ∧ self act code d = s := by
  have same := (back (code d)).symm.trans ((congrArg f faithful).trans pair.1)
  exact ⟨same, (congrArg (act d) same).trans station⟩

-- A local version needs the code itself to belong to an exact domain.
-- Merely permitting that code as an input does not ensure membership.
theorem supported_recovery (f : D → S) (act : D → S → S) (code : D → S)
    (A : D → Prop) (B : S → Prop) (domains : Exact f read A B)
    (stable : Idem (read ∘ f)) (d : D) (s : S) (pair : Pair f read d s)
    (inside : B (code d)) (faithful : read (code d) = d) (station : act d s = s) :
    code d = s ∧ self act code d = s := by
  have back := ((both_on_domains f read A B domains stable).2 _ inside).1
  have same := back.symm.trans ((congrArg f faithful).trans pair.1)
  exact ⟨same, (congrArg (act d) same).trans station⟩

end Application

-- These hypotheses are consistent whenever a representative of each
-- law is available. A row can decode an input and take its representative.
theorem projection_model (f : D → S) (g : S → D) (back : Retracts g f) :
    Idem (f ∘ g) ∧ Keeps g (f ∘ g) ∧ SeparatesFixed g (f ∘ g) ∧
    ∀ d, (f ∘ g) (f d) = f d :=
  ⟨retract_projects g f back, fun x => back (g x),
   fun _ _ fx fy same => fx.symm.trans ((congrArg f same).trans fy),
   fun d => congrArg f (back d)⟩

namespace TokenExamples

-- States carry a Boolean law label and a tag. Pairing and coding give
-- two different representatives of each label.
inductive Tag where
  | goal | input | other
  deriving DecidableEq

open Tag
abbrev Token := Bool × Tag
def read (x : Token) := x.1
def partner (d : Bool) : Token := (d, goal)
def code (d : Bool) : Token := (d, input)

-- Read after pairing and read after coding both recover every law.
-- The other round trip is a projection, allowing distinct codes.
theorem two_sections :
    Retracts read partner ∧ Retracts read code ∧ Idem (partner ∘ read) ∧
    (∀ d, Pair partner read d (partner d) ∧ code d ≠ partner d) :=
  ⟨fun _ => rfl, fun _ => rfl, retract_projects read partner (fun _ => rfl),
   fun _ => ⟨⟨rfl, rfl⟩, by simp [code, partner]⟩⟩

-- The encoded inputs of this example are not in the exact images.
-- They are legitimate probes only under a broader input convention.
theorem codes_outside (A : Bool → Prop) (B : Token → Prop)
    (domains : Exact partner read A B) (d : Bool) : ¬ B (code d) := by
  intro inside
  obtain ⟨e, _, eq⟩ := (domains.2 _).mp inside
  simp [partner, code] at eq

-- Output tags are changed only at the code of the row's own law.
def edit (t : Tag) (d : Bool) (x : Token) : Token :=
  if x = code d then (d, t) else x

theorem edited_row (t : Tag) (d : Bool) :
    Idem (edit t d) ∧ Keeps read (edit t d) ∧ edit t d (partner d) = partner d := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    by_cases eq : x = code d
    · subst x
      cases t <;> simp [edit, code]
    · simp [edit, eq]
  · intro x
    by_cases eq : x = code d
    · simp [edit, eq, read, code]
    · simp [edit, eq]
  · simp [edit, partner, code]

-- Both laws change the input on self-application. All preservation
-- tests agree, yet only one version produces the paired state.
theorem edited_rivals (d : Bool) :
    (∀ x, edit goal d x = x ↔ edit other d x = x) ∧
    (∀ x, x ≠ code d → edit goal d x = edit other d x) ∧
    self (edit goal) code d = partner d ∧ self (edit other) code d ≠ partner d ∧
    ¬ SeparatesFixed read (edit other d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases eq : x = code d
    · simp [edit, eq, code]
    · simp [edit, eq]
  · intro x ne
    simp [edit, ne]
  · simp [self, edit, partner]
  · simp [self, edit, partner]
  · intro sep
    have same := sep (partner d) (d, other) (edited_row other d).2.2
      (by simp [edit, code]) rfl
    simp [partner] at same

-- Hold evaluation fixed and vary only the faithful encoding.
theorem encoding_changes_result (d : Bool) :
    self (edit other) partner d = partner d ∧ self (edit other) code d ≠ partner d :=
  ⟨(edited_row other d).2.2, (edited_rivals d).2.2.2.1⟩

-- Independence checks for the other conditions of encoded_recovery.
def cycle (x : Token) : Token :=
  (x.1, match x.2 with
    | goal => goal
    | input => other
    | other => input)

theorem without_idempotence :
    Keeps read cycle ∧ SeparatesFixed read cycle ∧ cycle (partner false) = partner false ∧
    ¬ Idem cycle ∧ cycle (code false) ≠ partner false := by
  refine ⟨fun _ => rfl, ?_, rfl, fun st => ?_, by decide⟩
  · rintro ⟨a, p⟩ ⟨b, q⟩
    cases p <;> cases q <;> simp [cycle, read]
  · exact (by decide : cycle (cycle (code false)) ≠ cycle (code false)) (st _)

def relabel (x : Token) : Token :=
  if x = partner false then partner false else partner true

theorem without_conservation :
    Idem relabel ∧ SeparatesFixed read relabel ∧ relabel (partner false) = partner false ∧
    ¬ Keeps read relabel ∧ relabel (code false) ≠ partner false := by
  refine ⟨?_, ?_, rfl, fun keep => ?_, by decide⟩
  · intro x
    by_cases eq : x = partner false
    · subst x
      rfl
    · rw [show relabel x = partner true from if_neg eq]
      rfl
  · intro x y fx fy same
    have labels := (congrArg read fx).trans (same.trans (congrArg read fy.symm))
    have canonical : ∀ z, partner (read (relabel z)) = relabel z := by
      intro z
      unfold relabel
      split <;> rfl
    have eq := (canonical x).symm.trans ((congrArg partner labels).trans (canonical y))
    exact fx.symm.trans (eq.trans fy)
  · exact (by decide : read (relabel (code false)) ≠ read (code false)) (keep _)

def alt (d : Bool) : Token := (d, other)

theorem without_stationarity :
    Idem (alt ∘ read) ∧ Keeps read (alt ∘ read) ∧ SeparatesFixed read (alt ∘ read) ∧
    (alt ∘ read) (partner false) ≠ partner false ∧
    (alt ∘ read) (code false) ≠ partner false := by
  obtain ⟨stable, keep, sep, _⟩ := projection_model alt read (fun _ => rfl)
  exact ⟨stable, keep, sep, by decide, by decide⟩

end TokenExamples

#print axioms pair_iff
#print axioms unique_iff_one_fixed
#print axioms pair_after
#print axioms unique_iff_constant
#print axioms retract_iff_all_states
#print axioms retract_projects
#print axioms retract_unique_iff
#print axioms singleton_iff
#print axioms image_round_trip
#print axioms identity_on_domain
#print axioms both_on_domains
#print axioms exact_from_fixed
#print axioms exact_iff
#print axioms unique_domains_iff
#print axioms DomainExamples.swap
#print axioms DomainExamples.asymmetric
#print axioms DomainExamples.projections
#print axioms DomainExamples.one_retraction
#print axioms DomainExamples.inverse_many
#print axioms possible_iff
#print axioms local_uniqueness_iff
#print axioms encoded_recovery
#print axioms inverse_recovery
#print axioms supported_recovery
#print axioms projection_model
#print axioms TokenExamples.two_sections
#print axioms TokenExamples.codes_outside
#print axioms TokenExamples.edited_row
#print axioms TokenExamples.edited_rivals
#print axioms TokenExamples.encoding_changes_result
#print axioms TokenExamples.without_idempotence
#print axioms TokenExamples.without_conservation
#print axioms TokenExamples.without_stationarity

end CTMU.TypedIdentification
