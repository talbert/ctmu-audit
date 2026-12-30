/-
  Phase 13. A resident observer of the phase 12 six-state example.
  The same pairing, coding, readout and two evaluators are retained.
  The observer chooses laws from a fixed set and sees a display. As
  an additional capability, allow exact token comparisons against
  the last input or even against the entire past of this run.
  A fresh initial state or a saved external reference is a separate
  preparation assumption.
-/
namespace CTMU.ObserverTyped

-- As in TypedIdentification.lean, TokenExamples.  Definitions are
-- repeated so that Lean can check this file by itself.
inductive Tag where
  | goal | input | other
  deriving DecidableEq

open Tag
abbrev Token := Bool × Tag
def read (x : Token) := x.1
def partner (d : Bool) : Token := (d, goal)
def code (d : Bool) : Token := (d, input)
def alt (d : Bool) : Token := (d, other)

def edit (t : Tag) (d : Bool) (x : Token) : Token :=
  if x = code d then (d, t) else x

theorem on_code (t : Tag) (d : Bool) : edit t d (code d) = (d, t) := by
  simp [edit]

theorem on_partner (t : Tag) (d a : Bool) : edit t a (partner d) = partner d := by
  simp [edit, partner, code]

theorem keeps_label (t : Tag) (a : Bool) (x : Token) :
    read (edit t a x) = read x := by
  unfold edit
  split
  · subst x
    rfl
  · rfl

-- Any exact state domain B is the image of some law domain A under
-- partner. Even just this direction of that assumption suffices.
theorem exact_starts (A : Bool → Prop) (B : Token → Prop)
    (image : ∀ x, B x → ∃ d, A d ∧ partner d = x) (x : Token) (bx : B x) :
    (∀ a t, edit t a x = x) ∧ (∀ d, x ≠ code d) := by
  obtain ⟨d, _, rfl⟩ := image _ bx
  exact ⟨fun a t => on_partner t d a, fun e => by simp [partner, code]⟩

-- Every possible trajectory is either constant or makes its only
-- change when the law matching an initial input tag is selected.
inductive Reaches (A : Bool → Prop) (t : Tag) (x : Token) : Token → Prop where
  | start : Reaches A t x x
  | step {y a} : Reaches A t x y → A a → Reaches A t x (edit t a y)

theorem reaches_iff (A : Bool → Prop) (t : Tag) (x y : Token) :
    Reaches A t x y ↔ y = x ∨ ∃ d, x = code d ∧ A d ∧ y = (d, t) := by
  constructor
  · intro path
    induction path with
    | start => exact Or.inl rfl
    | @step y a _ ha ih =>
      rcases ih with base | ⟨d, h, hd, rfl⟩
      · subst y
        by_cases hit : x = code a
        · exact Or.inr ⟨a, hit, ha, hit.symm ▸ on_code t a⟩
        · exact Or.inl (if_neg hit)
      · refine Or.inr ⟨d, h, hd, ?_⟩
        cases t <;> cases a <;> cases d <;> decide
  · rintro (rfl | ⟨d, rfl, hd, rfl⟩)
    · exact .start
    · rw [← on_code t d]
      exact .step .start hd

-- Distinct transition tables, but isomorphic when grouping by law
-- label and retaining the input codes without designating partners.
def swap (x : Token) : Token :=
  (x.1, match x.2 with
    | goal => other
    | input => input
    | other => goal)

theorem swap_twice (x : Token) : swap (swap x) = x := by
  rcases x with ⟨d,t⟩
  cases t <;> rfl

theorem swap_iff (x y : Token) : swap x = swap y ↔ x = y :=
  ⟨fun e => (swap_twice x).symm.trans ((congrArg swap e).trans (swap_twice y)),
   congrArg swap⟩

theorem swap_roles (x : Token) (d : Bool) :
    read (swap x) = read x ∧ swap (code d) = code d ∧ swap (partner d) = alt d :=
  ⟨rfl, rfl, rfl⟩

theorem conjugate (a : Bool) (x : Token) :
    swap (edit goal a x) = edit other a (swap x) := by
  rcases x with ⟨d,t⟩
  cases t <;> cases a <;> cases d <;> decide

theorem different (d : Bool) : edit goal d (code d) ≠ edit other d (code d) := by
  simp [on_code]

-- No injective state map can also preserve the pairing. We even
-- allow arbitrary relabeling of laws and forget code preservation.
theorem no_paired_renaming (states : Token → Token) (laws : Bool → Bool)
    (inj : ∀ x y, states x = states y → x = y)
    (paired : ∀ d, states (partner d) = partner (laws d)) :
    ¬ ∀ a x, states (edit goal a x) = edit other (laws a) (states x) := by
  intro respects
  have h := respects false (code false)
  rw [on_code] at h
  change states (partner false) = _ at h
  rw [paired] at h
  unfold edit at h
  split at h
  · simp [partner] at h
  · rw [← paired] at h
    have bad := inj _ _ h
    simp [partner, code] at bad

-- Each observation consists of the display and a list of equality
-- bits. Initially there are no comparisons. With memory off, each
-- later observation says whether the previous state was preserved.
-- With memory on, it also compares every earlier state in this run.
abbrev Record (Y : Type) := Y × List Bool
abbrev Policy (Y : Type) (A : Bool → Prop) :=
  List (Record Y) → {a : Bool // A a}

variable {Y : Type} {A : Bool → Prop}

def references (memory : Bool) (past : List Token) :=
  if memory then past else past.take 1

def see (h : Token → Y) (memory : Bool) (x : Token) (past : List Token) : Record Y :=
  (h x, (references memory past).map fun y => decide (x = y))

-- The controller can use the entire visible history, newest first.
-- It never receives the hidden history used by the comparator.
def run (t : Tag) (h : Token → Y) (memory : Bool) (p : Policy Y A) :
    Nat → Token → List Token → List (Record Y) → List (Record Y)
  | 0, x, past, hist => see h memory x past :: hist
  | n+1, x, past, hist =>
    let next := see h memory x past :: hist
    run t h memory p n (edit t (p next).val x) (x :: past) next

def Separates (P : Token → Prop) (A : Bool → Prop) (h : Token → Y) (memory : Bool) :=
  ∃ x, P x ∧ ∃ (p : Policy Y A) (n : Nat),
    run goal h memory p n x [] [] ≠ run other h memory p n x [] []

theorem run_fixed (h : Token → Y) (memory : Bool) (p : Policy Y A)
    (x : Token) (miss : ∀ d, A d → x ≠ code d)
    (n : Nat) (past : List Token) (hist : List (Record Y)) :
    run goal h memory p n x past hist = run other h memory p n x past hist := by
  induction n generalizing past hist with
  | zero => rfl
  | succ n ih =>
    have fixed : ∀ t (z : List (Record Y)), edit t (p z).val x = x :=
      fun _ z => if_neg (miss _ (p z).property)
    simp only [run, fixed]
    exact ih _ _

theorem see_swap (h : Token → Y) (memory : Bool) (x : Token)
    (same : h x = h (swap x)) (past : List Token) :
    see h memory x past = see h memory (swap x) (past.map swap) := by
  have refs : references memory (past.map swap) = (references memory past).map swap := by
    cases memory <;> cases past <;> rfl
  unfold see
  rw [refs, List.map_map]
  simp only [Function.comp_def, swap_iff, same]

-- A matching law may fire on a code. The law label stays constant,
-- so only that label's two possible terminal tags have to agree.
theorem run_swap (h : Token → Y) (memory : Bool) (p : Policy Y A)
    (d : Bool) (merge : h (partner d) = h (alt d))
    (n : Nat) (x : Token) (label : read x = d)
    (past : List Token) (hist : List (Record Y)) :
    run goal h memory p n x past hist =
    run other h memory p n (swap x) (past.map swap) hist := by
  have same : ∀ y, read y = d → h y = h (swap y) := by
    rintro ⟨b,t⟩ eq
    change b = d at eq
    subst b
    cases t
    · exact merge
    · rfl
    · exact merge.symm
  induction n generalizing x past hist with
  | zero => simp only [run, ← see_swap h memory x (same x label) past]
  | succ n ih =>
    simp only [run, ← see_swap h memory x (same x label) past, ← conjugate]
    exact ih _ ((keeps_label _ _ _).trans label) _ _

theorem one_step (h : Token → Y) (memory : Bool) (d : Bool) (enabled : A d)
    (diff : h (partner d) ≠ h (alt d)) :
    let p : Policy Y A := fun _ => ⟨d, enabled⟩
    run goal h memory p 1 (code d) [] [] ≠ run other h memory p 1 (code d) [] [] := by
  intro p eq
  apply diff
  simp only [run, p, on_code, List.cons.injEq] at eq
  exact congrArg Prod.fst eq.1

-- Exact criterion. Longer experiments cannot compensate for missing
-- access to the initial code, the corresponding law or the display.
theorem separates_iff (P : Token → Prop) (A : Bool → Prop)
    (h : Token → Y) (memory : Bool) :
    Separates P A h memory ↔
      ∃ d, P (code d) ∧ A d ∧ h (partner d) ≠ h (alt d) := by
  constructor
  · rintro ⟨x, prep, p, n, diff⟩
    by_cases hit : ∃ d, A d ∧ x = code d
    · obtain ⟨d, enabled, rfl⟩ := hit
      refine ⟨d, prep, enabled, fun merge => diff ?_⟩
      exact run_swap h memory p d merge n (code d) rfl [] []
    · exact False.elim (diff (run_fixed h memory p x
        (fun d ad eq => hit ⟨d, ad, eq⟩) n [] []))
  · rintro ⟨d, prep, enabled, diff⟩
    exact ⟨code d, prep, fun _ => ⟨d, enabled⟩, 1, one_step h memory d enabled diff⟩

theorem only_paired (P : Token → Prop) (A : Bool → Prop)
    (paired : ∀ x, P x → ∃ d, partner d = x) (h : Token → Y) (memory : Bool) :
    ¬ Separates P A h memory := by
  rw [separates_iff]
  rintro ⟨d, prep, _, _⟩
  obtain ⟨e, eq⟩ := paired _ prep
  simp [partner, code] at eq

-- The bare label, or even the label plus a code flag, loses the
-- difference. Any further processing of these two fields does too.
def coarse (x : Token) : Bool × Bool := (read x, decide (x.2 = input))

theorem coarse_blind (P : Token → Prop) (A : Bool → Prop)
    (post : Bool × Bool → Y) (memory : Bool) :
    ¬ Separates P A (post ∘ coarse) memory := by
  rw [separates_iff]
  rintro ⟨d, _, _, neq⟩
  exact neq rfl

theorem full_view (P : Token → Prop) (A : Bool → Prop) (memory : Bool) :
    Separates P A id memory ↔ ∃ d, P (code d) ∧ A d := by
  rw [separates_iff]
  simp [partner, alt]

-- An independently saved partner can serve as a reference for
-- raw equality. It need not be identified by a public tag name.
def reference (d : Bool) (x : Token) := decide (x = partner d)

theorem saved_reference (P : Token → Prop) (A : Bool → Prop) (memory : Bool) (d : Bool) :
    Separates P A (reference d) memory ↔ P (code d) ∧ A d := by
  rw [separates_iff]
  constructor
  · rintro ⟨e, prep, enabled, diff⟩
    by_cases eq : e = d
    · subst e
      exact ⟨prep, enabled⟩
    · simp [reference, partner, alt, eq] at diff
  · exact fun both => ⟨d, both.1, both.2, by simp [reference, partner, alt]⟩

-- A different intervention reprises the phase 12 two-step test.
-- Keep a copy of the code, convert the result to a law and ask
-- whether that law preserves the saved copy. The conversion is
-- explicit because states and laws have different types.
def probe (promote : Token → Bool) (t : Tag) (d : Bool) :=
  decide (edit t (promote (edit t d (code d))) (code d) = code d)

theorem probe_iff (promote : Token → Bool) (d : Bool) :
    probe promote goal d ≠ probe promote other d ↔
      promote (partner d) ≠ promote (alt d) := by
  unfold probe
  rw [on_code, on_code other]
  change decide (edit goal (promote (partner d)) (code d) = code d) ≠
      decide (edit other (promote (alt d)) (code d) = code d) ↔ _
  generalize promote (partner d) = a
  generalize promote (alt d) = b
  cases d <;> cases a <;> cases b <;> decide

theorem decoded_probe (d : Bool) :
    probe read goal d = false ∧ probe read other d = false := by
  cases d <;> decide

-- A conversion can agree on the paired states and codes, yet
-- reveal the third tag by assigning it the opposite law.
def reroute (x : Token) : Bool := if x.2 = other then !read x else read x

theorem changed_probe (d : Bool) :
    reroute (code d) = d ∧ reroute (partner d) = d ∧
    probe reroute goal d = false ∧ probe reroute other d = true := by
  cases d <;> decide

#print axioms on_code
#print axioms on_partner
#print axioms keeps_label
#print axioms exact_starts
#print axioms reaches_iff
#print axioms swap_twice
#print axioms swap_iff
#print axioms swap_roles
#print axioms conjugate
#print axioms different
#print axioms no_paired_renaming
#print axioms run_fixed
#print axioms see_swap
#print axioms run_swap
#print axioms one_step
#print axioms separates_iff
#print axioms only_paired
#print axioms coarse_blind
#print axioms full_view
#print axioms saved_reference
#print axioms probe_iff
#print axioms decoded_probe
#print axioms changed_probe

end CTMU.ObserverTyped
