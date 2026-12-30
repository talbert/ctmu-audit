/-
  C3. Langan (2002), pp. 32–33. Compare pp. 17, 47 and 51.
  Standalone Lean 4.15.0. Theories may themselves be networks.
  supports y x means y supplies a proposed explanatory reduction of x.
  Self-explanation is a predicate. A graph loop alone does not establish it.
-/
namespace CTMU.C3

structure Scheme (T : Type) where
  supports : T → T → Prop
  self : T → Prop

-- From x to z in n reductions, following r in the direction of descent.
inductive Route {T : Type} (r : T → T → Prop) : T → T → Nat → Prop where
  | stay (x : T) : Route r x x 0
  | next {x y z : T} {n : Nat} : r y x → Route r y z n → Route r x z (n+1)

namespace Scheme
variable {T : Type} (m : Scheme T)

-- Once intrinsic adequacy is reached, no further reduction is required.
def Step (y x : T) := m.supports y x ∧ ¬ m.self x
def End (x : T) := ∀ y, ¬ m.Step y x
def NeedsSupport := ∀ x, ¬ m.self x → ∃ y, m.supports y x
def Progress := ∀ x, m.self x ∨ ∃ y, m.Step y x
def Strict := (∀ x, ¬ m.supports x x) ∧
  ∀ z y x, m.supports z y → m.supports y x → m.supports z x

def Anchored := ∀ x, ∃ z n, Route m.Step x z n ∧ m.End z ∧ m.self z
def Infinite := ∃ f : Nat → T, ∀ n, m.Step (f (n+1)) (f n)

theorem progress_iff (split : ∀ x, m.self x ∨ ¬ m.self x) :
    m.Progress ↔ m.NeedsSupport := by
  constructor
  · intro h x no
    rcases h x with yes | ⟨y, edge, _⟩
    · exact False.elim (no yes)
    · exact ⟨y, edge⟩
  · intro h x
    rcases split x with yes | no
    · exact .inl yes
    · obtain ⟨y, edge⟩ := h x no
      exact .inr ⟨y, edge, no⟩

-- The local claim does not require well-foundedness.
theorem ends_are_self (h : m.Progress) (x : T) (stop : m.End x) : m.self x := by
  rcases h x with yes | ⟨y, edge⟩
  · exact yes
  · exact False.elim (stop y edge)

theorem progress_of_anchored (h : m.Anchored) : m.Progress := by
  intro x
  obtain ⟨z, n, route, _, intrinsic⟩ := h x
  cases route with
  | stay => exact .inl intrinsic
  | next edge _ => exact .inr ⟨_, edge⟩

-- Well-founded induction gives a finite route to an adequate endpoint.
theorem anchored_iff (wf : WellFounded m.Step) : m.Anchored ↔ m.Progress := by
  refine ⟨m.progress_of_anchored, ?_⟩
  intro progress x
  apply wf.induction x
  intro u ih
  rcases progress u with yes | ⟨v, edge⟩
  · exact ⟨u, 0, .stay u, fun _ e => e.2 yes, yes⟩
  · obtain ⟨z, n, rest, stop, intrinsic⟩ := ih v edge
    exact ⟨z, n+1, .next edge rest, stop, intrinsic⟩

-- This stronger guarantee concerns every path, even with branching.
theorem no_infinite (wf : WellFounded m.Step) : ¬ m.Infinite := by
  rintro ⟨f, edge⟩
  have impossible : ∀ x, ∀ n, f n = x → False := by
    intro x
    apply wf.induction x
    intro u ih n eq
    subst u
    exact ih (f (n+1)) (edge n) (n+1) rfl
  exact impossible (f 0) 0 rfl

theorem wf_of_rank (rank : T → Nat) (decreases : ∀ y x, m.Step y x → rank y < rank x) :
    WellFounded m.Step :=
  Subrelation.wf (fun {y x} h => decreases y x h) (InvImage.wf rank Nat.lt_wfRel.wf)

-- A finite enumeration and a strict transitive relation suffice too.
-- At each induction stage, unlisted predecessors must already be accessible.
theorem wf_of_finite (xs : List T) (all : ∀ x, x ∈ xs) (strict : m.Strict) :
    WellFounded m.Step := by
  have aux : ∀ tail : List T, ∀ x,
      (∀ y, m.supports y x → y ∈ tail ∨ Acc m.Step y) → Acc m.Step x := by
    intro tail
    induction tail with
    | nil =>
      intro x covered
      apply Acc.intro x
      intro y step
      rcases covered y step.1 with mem | acc
      · cases mem
      · exact acc
    | cons a rest ih =>
      intro x covered
      apply ih x
      intro y hy
      rcases covered y hy with mem | acc
      · cases mem with
        | tail _ mem => exact .inl mem
        | head =>
          right
          apply ih a
          intro z hz
          rcases covered z (strict.2 _ _ _ hz hy) with prior | acc
          · cases prior with
            | head => exact False.elim (strict.1 a hz)
            | tail _ mem => exact .inl mem
          · exact .inr acc
      · exact .inr acc
  exact .intro (fun x => aux xs x (fun y _ => .inl (all y)))

end Scheme

-- Each n has a finite descent to 0. Path lengths over all starts are unbounded.
def ranked : Scheme Nat := ⟨fun y x => y < x, fun x => x = 0⟩

theorem ranked_example :
    ranked.Progress ∧ WellFounded ranked.Step ∧ ranked.Anchored ∧
    ¬ ranked.Infinite ∧ ∀ n, Route ranked.Step n 0 n := by
  have down : ∀ n, ranked.Step n (n+1) :=
    fun n => ⟨Nat.lt_succ_self n, (Nat.ne_of_lt (Nat.zero_lt_succ n)).symm⟩
  have prog : ranked.Progress := by
    intro x
    cases x with
    | zero => exact .inl rfl
    | succ n => exact .inr ⟨n, down n⟩
  have wf := ranked.wf_of_rank id (fun _ _ edge => edge.1)
  refine ⟨prog, wf, (ranked.anchored_iff wf).mpr prog, ranked.no_infinite wf, ?_⟩
  intro n
  induction n with
  | zero => exact .stay 0
  | succ n ih => exact .next (down n) ih

-- Dropping progress allows a genuine reduction ending at an unexplained fact.
def brute : Scheme Nat := ⟨fun y x => y < x, fun _ => False⟩

theorem wf_without_progress :
    WellFounded brute.Step ∧ brute.Step 0 1 ∧ brute.End 0 ∧ ¬ brute.self 0 ∧
    ¬ brute.Progress ∧ ¬ brute.Anchored := by
  have stop : brute.End 0 := fun y edge => Nat.not_lt_zero y edge.1
  have no : ¬ brute.Progress := fun h => brute.ends_are_self h 0 stop
  exact ⟨brute.wf_of_rank id (fun _ _ edge => edge.1), ⟨Nat.zero_lt_succ 0, id⟩,
    stop, id, no, fun h => no (brute.progress_of_anchored h)⟩

-- In the reverse order on the naturals, n+1 is more fundamental than n.
-- Every theory has support, with no cycles, self-explanations or endpoints.
def tower : Scheme Nat := ⟨fun y x => x < y, fun _ => False⟩

theorem open_tower :
    tower.Strict ∧ tower.Progress ∧ tower.Infinite ∧ ¬ WellFounded tower.Step ∧
    (∀ x, ¬ tower.End x) ∧ ¬ tower.Anchored := by
  have next : ∀ n, tower.Step (n+1) n := fun n => ⟨Nat.lt_succ_self n, id⟩
  have inf : tower.Infinite := ⟨id, next⟩
  refine ⟨⟨Nat.lt_irrefl, fun _ _ _ a b => Nat.lt_trans b a⟩,
    fun n => .inr ⟨n+1, next n⟩, inf, fun wf => tower.no_infinite wf inf,
    fun n stop => stop _ (next n), ?_⟩
  intro h
  obtain ⟨_, _, _, _, bad⟩ := h 0
  exact bad

-- Every positive n can go to 0 or to n+1. A route to a foundation is
-- always available, while the run 1,2,3,... consistently declines the exit.
def exits : Scheme Nat :=
  ⟨fun y x => 0 < x ∧ (y = 0 ∨ x < y), fun x => x = 0⟩

theorem anchored_with_infinite_branch :
    exits.Strict ∧ exits.Progress ∧ exits.Anchored ∧ exits.Infinite ∧
    ¬ WellFounded exits.Step := by
  have strict : exits.Strict := by
    constructor
    · intro x h
      exact h.2.elim (fun eq => Nat.ne_of_lt h.1 eq.symm) (Nat.lt_irrefl x)
    · intro z y x zy yx
      refine ⟨yx.1, ?_⟩
      rcases zy.2 with zero | lt
      · exact .inl zero
      · rcases yx.2 with bad | xy
        · exact False.elim (Nat.ne_of_lt zy.1 bad.symm)
        · exact .inr (Nat.lt_trans xy lt)
  have anchored : exits.Anchored := by
    have stop : exits.End 0 := fun _ edge => edge.2 rfl
    intro x
    cases x with
    | zero => exact ⟨0, 0, .stay 0, stop, rfl⟩
    | succ n =>
      have edge : exits.Step 0 (n+1) :=
        ⟨⟨Nat.zero_lt_succ n, .inl rfl⟩, (Nat.ne_of_lt (Nat.zero_lt_succ n)).symm⟩
      exact ⟨0, 1, .next edge (.stay 0), stop, rfl⟩
  have inf : exits.Infinite :=
    ⟨fun n => n+1, fun n =>
      ⟨⟨Nat.zero_lt_succ n, .inr (Nat.lt_succ_self (n+1))⟩, (Nat.ne_of_lt (Nat.zero_lt_succ n)).symm⟩⟩
  exact ⟨strict, exits.progress_of_anchored anchored, anchored, inf,
    fun wf => exits.no_infinite wf inf⟩

-- Two nodes can support each other. Such a relation fails strict transitivity.
def cycle : Scheme Bool := ⟨fun y x => y ≠ x, fun _ => False⟩

def toggle : Nat → Bool
  | 0 => false
  | n+1 => !(toggle n)

theorem finite_cycle :
    cycle.Progress ∧ ¬ cycle.Strict ∧ cycle.Infinite ∧ ¬ cycle.Anchored := by
  have flip : ∀ x, cycle.Step (!x) x := by
    intro x
    refine ⟨?_, id⟩
    cases x <;> intro eq <;> cases eq
  refine ⟨fun x => .inr ⟨!x, flip x⟩, ?_, ⟨toggle, fun n => flip (toggle n)⟩, ?_⟩
  · intro strict
    exact strict.1 false (strict.2 _ true _ (flip true).1 (flip false).1)
  · intro h
    obtain ⟨_, _, _, _, bad⟩ := h true
    exact bad

#print axioms Scheme.progress_iff
#print axioms Scheme.ends_are_self
#print axioms Scheme.progress_of_anchored
#print axioms Scheme.anchored_iff
#print axioms Scheme.no_infinite
#print axioms Scheme.wf_of_rank
#print axioms Scheme.wf_of_finite
#print axioms ranked_example
#print axioms wf_without_progress
#print axioms open_tower
#print axioms anchored_with_infinite_branch
#print axioms finite_cycle

end CTMU.C3
