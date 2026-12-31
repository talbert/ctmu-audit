/- Phase 27. Predicates, internal recognition, and revision.
   R p x means that operator p accepts x under ONE fixed interpretation.
   No assumption about algorithms, arithmetic, or the ontology of operators. -/
namespace Reflection

variable {U L : Type}

def Represents (R : U → U → Prop) (P : U → Prop) :=
  ∃ p, ∀ x, R p x ↔ P x

def Opposite (R : U → U → Prop) (x : U) := ¬ R x x

theorem omitted (R : U → U → Prop) : ¬ Represents R (Opposite R) := by
  rintro ⟨p,h⟩
  have deny : ¬ R p p := fun a => (h p).mp a a
  exact deny ((h p).mpr deny)

-- Even a many-to-many choice of codes fails for this one extension.
theorem gap (A : L → U → Prop) (R : U → U → Prop)
    (express : ∀ P : U → Prop, ∃ a, ∀ x, A a x ↔ P x) :
    ∃ a, ¬ Represents R (A a) := by
  obtain ⟨a,h⟩ := express (Opposite R)
  refine ⟨a, ?_⟩
  rintro ⟨p,g⟩
  exact omitted R ⟨p,fun x => (g x).trans (h x)⟩

-- A participant can instead be given an attribute as an extra argument.
theorem supplied (u : U) :
    ∃ apply : U → (U → Prop) → U → Prop,
      (∀ a : U → Prop, ∃ p, ∀ x, apply p a x ↔ a x) ∧
      (∀ p a, apply p a p ↔ a p) ∧
      (∀ assign : U → U → Prop,
        ∃ a, ¬ Represents (fun p => apply p (assign p)) a) := by
  refine ⟨fun _ a x => a x, fun _ => ⟨u,fun _ => Iff.rfl⟩,
    fun _ _ => Iff.rfl, fun assign => ⟨Opposite assign, omitted assign⟩⟩

-- Phase 26's conjunction of restrictions. A selection may be empty or infinite.
def Stacked (R : U → U → Prop) (P : U → Prop) :=
  ∃ useRow : U → Prop, ∀ x, (∀ p, useRow p → R p x) ↔ P x

theorem stacked_iff (R : U → U → Prop) :
    (∀ P, Stacked R P) ↔ ∀ y, Represents R (fun x => x ≠ y) := by
  classical
  constructor
  · intro all y
    obtain ⟨used,h⟩ := all (fun x => x ≠ y)
    have miss : ∃ p, used p ∧ ¬ R p y := by
      apply Classical.byContradiction
      intro hn
      exact (h y).mp (fun p hp => Classical.byContradiction
        (fun no => hn ⟨p,hp,no⟩)) rfl
    obtain ⟨p,hp,no⟩ := miss
    exact ⟨p,fun x => ⟨fun yes eq => no (eq ▸ yes),
      fun ne => (h x).mpr ne p hp⟩⟩
  · intro each P
    refine ⟨fun p => ∀ z, P z → R p z, fun x => ⟨?_,fun hx p safe => safe x hx⟩⟩
    intro passes
    apply Classical.byContradiction
    intro hx
    obtain ⟨p,h⟩ := each x
    have safe : ∀ z, P z → R p z :=
      fun z hz => (h z).mpr (fun eq => hx (eq ▸ hz))
    exact (h x).mp (passes p safe) rfl

theorem collective (U : Type) :
    ∃ R : U → U → Prop, (∀ P, Stacked R P) ∧ ¬ Represents R (Opposite R) := by
  let R : U → U → Prop := fun y x => x ≠ y
  exact ⟨R,(stacked_iff R).mpr (fun y => ⟨y,fun _ => Iff.rfl⟩),omitted R⟩

-- The qualifying question can be omitted. Only its own instance is used below.
def ExactOn (R : U → U → Prop) (scope : U → Prop) (p : U) :=
  ∀ e, scope e → (R p e ↔ Opposite R e)

theorem restricted {R : U → U → Prop} {scope : U → Prop} {p : U}
    (h : ExactOn R scope p) : ¬ scope p := by
  intro hp
  have no : ¬ R p p := fun a => (h p hp).mp a a
  exact no ((h p hp).mpr no)

-- Each higher level can answer every earlier diagonal question.
-- B provides arbitrary base processes. No level must answer its own.
def Levels (B : U → U → Prop) (p e : Nat × U) : Prop :=
  if e.1 < p.1 then ¬ B e.2 e.2 else B p.2 e.2

theorem earlier (B : U → U → Prop) (p : Nat × U) :
    ExactOn (Levels B) (fun e => e.1 < p.1) p := by
  intro e h
  simp [Levels,Opposite,h]

theorem later (B : U → U → Prop) (e : Nat × U) :
    ∃ n, ∀ k ≥ n, Levels B (k,e.2) e ↔ Opposite (Levels B) e := by
  exact ⟨e.1+1,fun k h => earlier B (k,e.2) e h⟩

-- R can summarize an entire growing output history, or its limiting behavior.
-- cert is an affirmative verdict of the system under examination.
theorem unanswered {R : U → U → Prop} {cert : U → Prop} {p : U}
    (rep : ∀ e, R p e ↔ cert e)
    (sound : ∀ e, cert e → Opposite R e) :
    Opposite R p ∧ ¬ cert p := by
  have no : ¬ R p p := fun a => sound p ((rep p).mp a) a
  exact ⟨no,fun c => no ((rep p).mpr c)⟩

abbrev Trace := Nat → Prop

def Ever (s : Trace) := ∃ n, s n
def Settles (s : Trace) := ∃ N, ∀ n ≥ N, s n
def Quiet (s : Trace) (n : Nat) := ∀ k ≤ n, ¬ s k

theorem growing {run : U → U → Trace} {issue : U → Trace} {p : U}
    (rep : ∀ e, Ever (run p e) ↔ Ever (issue e))
    (sound : ∀ e, Ever (issue e) → ¬ Ever (run e e)) :
    ¬ Ever (run p p) ∧ ¬ Ever (issue p) :=
  unanswered (R := fun i x => Ever (run i x)) (cert := fun x => Ever (issue x))
    (p := p) rep sound

theorem higher {run : U → U → Trace} {issue : U → Trace} {p : U}
    (rep : ∀ e, Settles (run p e) ↔ Settles (issue e))
    (sound : ∀ e, Settles (issue e) → ¬ Settles (run e e)) :
    ¬ Settles (run p p) ∧ ¬ Settles (issue p) :=
  unanswered (R := fun i x => Settles (run i x)) (cert := fun x => Settles (issue x))
    (p := p) rep sound

-- A changing guess can nevertheless converge on every silence question.
theorem settles_yes (s : Trace) : Settles (Quiet s) ↔ ¬ Ever s := by
  constructor
  · rintro ⟨N,h⟩ ⟨k,hk⟩
    exact h (max N k) (Nat.le_max_left ..) k (Nat.le_max_right ..) hk
  · exact fun no => ⟨0,fun _ _ k _ hk => no ⟨k,hk⟩⟩

theorem settles_no (s : Trace) : Settles (fun n => ¬ Quiet s n) ↔ Ever s := by
  classical
  constructor
  · rintro ⟨N,h⟩
    apply Classical.byContradiction
    intro no
    exact h N (Nat.le_refl N) (fun k _ hk => no ⟨k,hk⟩)
  · rintro ⟨k,hk⟩
    exact ⟨k,fun n hn q => q k hn hk⟩

-- When can a permanent affirmative verdict be given from observations alone?
def PrefixOnly (D : Trace → Prop) (C : Trace → Trace) :=
  ∀ s t, D s → D t → ∀ n, (∀ k ≤ n, s k ↔ t k) → (C s n ↔ C t n)

def Certificate (D : Trace → Prop) :=
  ∃ C, PrefixOnly D C ∧ ∀ s, D s → (Ever (C s) ↔ ¬ Ever s)

def Deadline (D : Trace → Prop) :=
  ∃ N, ∀ s, D s → Quiet s N → ¬ Ever s

theorem certificate_iff (D : Trace → Prop) (zero : D (fun _ => False)) :
    Certificate D ↔ Deadline D := by
  constructor
  · rintro ⟨C,view,correct⟩
    obtain ⟨N,h⟩ := (correct _ zero).mpr (by rintro ⟨_,h⟩; exact h)
    refine ⟨N,fun s hs q => (correct s hs).mp ⟨N,?_⟩⟩
    exact (view _ s zero hs N
      (fun k hk => ⟨False.elim,fun a => q k hk a⟩)).mp h
  · rintro ⟨N,limit⟩
    refine ⟨fun s n => N = n ∧ Quiet s n, ?_, ?_⟩
    · intro s t _ _ n same
      exact ⟨fun h => ⟨h.1,fun k hk ht => h.2 k hk ((same k hk).mpr ht)⟩,
             fun h => ⟨h.1,fun k hk hs => h.2 k hk ((same k hk).mp hs)⟩⟩
    · intro s hs
      constructor
      · rintro ⟨n,eq,h⟩
        subst n
        exact limit s hs h
      · exact fun no => ⟨N,rfl,fun k _ h => no ⟨k,h⟩⟩

theorem no_cutoff : ¬ Certificate (fun _ => True) := by
  intro h
  obtain ⟨N,d⟩ := (certificate_iff _ trivial).mp h
  exact d (fun k => N < k) trivial (fun _ le => Nat.not_lt.mpr le)
    ⟨N+1,Nat.lt_succ_self N⟩

-- Sound information at every finite cutoff. All these facts together imply
-- silence, but the conclusion need not belong to any one finite stage.
theorem all_cutoffs (s : Trace) : (∀ n, Quiet s n) ↔ ¬ Ever s :=
  ⟨fun h ⟨k,hk⟩ => h k k (Nat.le_refl _) hk,fun no _ k _ hk => no ⟨k,hk⟩⟩

-- A one-step delay permits the monitor to be among its own subjects.
def Delay (s : Trace) : Trace
  | 0 => True
  | n+1 => Quiet s n

theorem shift (s : Trace) : Settles s ↔ Settles (fun n => s (n+1)) := by
  constructor
  · rintro ⟨N,h⟩
    exact ⟨N,fun n hn => h _ (Nat.le_trans hn (Nat.le_succ n))⟩
  · rintro ⟨N,h⟩
    refine ⟨N+1,?_⟩
    intro n hn
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hn)
    | succ k => exact h k (Nat.le_of_succ_le_succ hn)

theorem self_delay (s : Trace) :
    (∀ n, s n ↔ Delay s n) ↔ ∀ n, s n ↔ n = 0 := by
  constructor
  · intro h n
    cases n with
    | zero => exact iff_of_true ((h 0).mpr trivial) rfl
    | succ k =>
      exact ⟨fun a => False.elim
        ((h (k+1)).mp a 0 (Nat.zero_le _) ((h 0).mpr trivial)),
        fun eq => False.elim (Nat.succ_ne_zero _ eq)⟩
  · intro h n
    cases n with
    | zero => exact iff_of_true ((h 0).mpr rfl) trivial
    | succ k =>
      exact ⟨fun a => False.elim (Nat.succ_ne_zero _ ((h _).mp a)),
        fun q => False.elim (q 0 (Nat.zero_le _) ((h 0).mpr rfl))⟩

-- Old subjects on the added input never affirm. This choice is immaterial.
def extend (run : U → U → Trace) : Option U → Option U → Trace
  | some i, some e => run i e
  | some _, none => fun _ => False
  | none, some e => Delay (run e e)
  | none, none => fun n => n = 0

theorem preserves (run : U → U → Trace) (i e : U) :
    extend run (some i) (some e) = run i e := rfl

theorem monitor (run : U → U → Trace) (e : Option U) (n : Nat) :
    extend run none e n ↔ Delay (extend run e e) n := by
  cases e with
  | none => exact (self_delay _).mpr (fun _ => Iff.rfl) n
  | some _ => exact Iff.rfl

theorem converges (run : U → U → Trace) (e : Option U) :
    (Settles (extend run none e) ↔ ¬ Ever (extend run e e)) ∧
    (Settles (fun n => ¬ extend run none e n) ↔ Ever (extend run e e)) := by
  have eq : (fun n => extend run none e (n+1)) = Quiet (extend run e e) :=
    funext (fun n => propext (monitor run e (n+1)))
  constructor
  · rw [shift (extend run none e),eq]
    exact settles_yes _
  · rw [shift (fun n => ¬ extend run none e n)]
    have neg := congrArg (fun t : Trace => fun n => ¬ t n) eq
    exact (iff_of_eq (congrArg Settles neg)).trans (settles_no _)

#print axioms omitted
#print axioms gap
#print axioms supplied
#print axioms stacked_iff
#print axioms collective
#print axioms restricted
#print axioms earlier
#print axioms later
#print axioms unanswered
#print axioms growing
#print axioms higher
#print axioms settles_yes
#print axioms settles_no
#print axioms certificate_iff
#print axioms no_cutoff
#print axioms all_cutoffs
#print axioms shift
#print axioms self_delay
#print axioms preserves
#print axioms monitor
#print axioms converges
end Reflection
