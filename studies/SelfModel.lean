/-
C4 and C5. A structural test, not a model of the entire CTMU.
Langan 2002 pp. 22, 38, 48. Langan 2020, Reality Self-Simulation
pp. 473, 484–485. We grant exact encoding and the use of this code
in updating the state. The code type denotes internal representations.
The model does not settle which physical systems implement them.
-/
namespace CTMU.SelfModel
structure Machine (S C A : Type) where
  encode : S → C
  decode : C → S
  step : A → S → S
  processor : A → C → C
  faithful : ∀ s, decode (encode s) = s
  simulates : ∀ a s, processor a (encode s) = encode (step a s)

namespace Machine
variable {S C A : Type} (m : Machine S C A)

theorem does_update (a : A) (s : S) :
    m.decode (m.processor a (m.encode s)) = m.step a s := by
  rw [m.simulates, m.faithful]

-- The model stays accurate under arbitrary finite programs.
def run {X : Type} (step : A → X → X) : List A → X → X
  | [], s => s
  | a :: tail, s => run step tail (step a s)

theorem exact_run (actions : List A) (s : S) :
    run m.processor actions (m.encode s) = m.encode (run m.step actions s) := by
  induction actions generalizing s with
  | nil => rfl
  | cons a tail ih =>
    simp only [run, m.simulates, ih]

-- This is an information condition. There is no assumption that a
-- particular operator implements all these predicates or can compute them.
def SupportsEveryQuestion (enc : S → C) :=
  ∀ q : S → Prop, ∃ read : C → Prop, ∀ s, read (enc s) ↔ q s

def Separates (enc : S → C) := ∀ s t, enc s = enc t → s = t

theorem information_iff (enc : S → C) : SupportsEveryQuestion enc ↔ Separates enc := by
  constructor
  · intro allQ s t h
    obtain ⟨read, good⟩ := allQ (fun x => x = s)
    have ok : read (enc s) := (good s).mpr rfl
    rw [h] at ok
    exact ((good t).mp ok).symm
  · intro sep q
    refine ⟨fun c => ∃ x, enc x = c ∧ q x, ?_⟩
    intro s
    constructor
    · rintro ⟨x, hx, hq⟩
      exact (sep x s hx) ▸ hq
    · exact fun hs => ⟨s, rfl, hs⟩

theorem readable : SupportsEveryQuestion m.encode := by
  intro q
  exact ⟨fun c => q (m.decode c), fun s => by simp only [m.faithful]⟩

-- Availability through a specific set of implemented tests is stronger.
def ActiveReadout (implemented : (C → Prop) → Prop) :=
  ∀ q : S → Prop, ∃ read : C → Prop, implemented read ∧ ∀ s, read (m.encode s) ↔ q s

def FullControl := ∀ s t, ∃ plan : List A, run m.step plan s = t

-- Exact abstract representation alone is cheap. Any given deterministic
-- transition admits such a model. Internal realization is a further issue.
def identityModel (step : A → S → S) : Machine S S A :=
  ⟨id, id, step, step, fun _ => rfl, fun _ _ => rfl⟩
end Machine

open Machine
abbrev Pair := Bool × Bool
def swap (s : Pair) : Pair := (s.2, s.1)
def change (a : Bool) (s : Pair) : Pair := if a then (!s.2, !s.1) else swap s
def coupled : Machine Pair Pair Bool where
  encode := swap
  decode := swap
  step := change
  processor := change
  faithful := fun _ => rfl
  simulates := by intro a s; cases a <;> rfl

-- Both coordinates can be set individually to either value from any state.
theorem component_control (s : Pair) (b : Bool) :
    (∃ a, (coupled.step a s).1 = b) ∧ (∃ a, (coupled.step a s).2 = b) := by
  obtain ⟨x,y⟩ := s
  cases x <;> cases y <;> cases b <;> decide

-- Agreement is an invariant, even for plans of arbitrary length.
theorem agreement (plan : List Bool) (s : Pair) (h : s.1 = s.2) :
    (run coupled.step plan s).1 = (run coupled.step plan s).2 := by
  induction plan generalizing s with
  | nil => exact h
  | cons a tail ih =>
    apply ih
    change (change a s).1 = (change a s).2
    cases a
    · exact h.symm
    · exact congrArg Bool.not h.symm

theorem limited_power : ¬ coupled.FullControl := by
  intro h
  obtain ⟨plan, endState⟩ := h (false,false) (true,false)
  have eq := agreement plan (false,false) rfl
  rw [endState] at eq
  cases eq

-- The comparison machine uses the same coding but independent settings.
def independent : Machine Pair Pair Pair where
  encode := swap
  decode := swap
  step := fun a _ => a
  processor := fun a _ => swap a
  faithful := fun _ => rfl
  simulates := fun _ _ => rfl
theorem full_power : independent.FullControl := fun _ t => ⟨[t], rfl⟩

-- A restricted collection of instantaneous tests, sensitive only to the first code bit.
def firstOnly (read : Pair → Prop) :=
  ∀ c d : Pair, c.1 = d.1 → (read c ↔ read d)
theorem access_difference :
    SupportsEveryQuestion coupled.encode ∧ ¬ coupled.ActiveReadout firstOnly ∧
    coupled.ActiveReadout (fun _ => True) := by
  refine ⟨coupled.readable, ?_, ?_⟩
  · intro h
    obtain ⟨r, only, good⟩ := h (fun s => s.1 = true)
    have v : r (coupled.encode (true,false)) := (good _).mpr rfl
    have w := (only (coupled.encode (true,false)) (coupled.encode (false,false)) rfl).mp v
    have bad := (good _).mp w
    cases bad
  · intro q
    obtain ⟨read, good⟩ := coupled.readable q
    exact ⟨read, True.intro, good⟩

-- Do not confuse unavailable now with unobservable over time.
-- In the coupled machine, store the first visible bit, swap, and
-- read again. The two observations recover the initial state.
theorem two_reads (s : Pair) :
    ((coupled.encode (coupled.step false s)).1, (coupled.encode s).1) = s := rfl

-- In a different system each action flips at most the first data bit.
-- Equal second data bits stay equal under every common finite action plan.
def maskedStep (a : Bool) (s : Pair) : Pair := (if a then !s.1 else s.1, s.2)
def masked : Machine Pair Pair Bool where
  encode := swap
  decode := swap
  step := maskedStep
  processor := fun a c => swap (maskedStep a (swap c))
  faithful := fun _ => rfl
  simulates := fun _ _ => rfl

theorem visible_constant (plan : List Bool) (s : Pair) :
    (masked.encode (run masked.step plan s)).1 = s.2 := by
  induction plan generalizing s with
  | nil => rfl
  | cons a tail ih => exact ih (masked.step a s)

theorem persistent_blindspot :
    SupportsEveryQuestion masked.encode ∧
    ∃ s t : Pair, s ≠ t ∧ ∀ plan : List Bool,
      (masked.encode (run masked.step plan s)).1 =
      (masked.encode (run masked.step plan t)).1 := by
  refine ⟨masked.readable, (false,true), (true,true), by decide, ?_⟩
  intro plan
  rw [visible_constant, visible_constant]

-- Stronger reading of RSS E.9 (p. 473) and the criterion on p. 474.
-- A fixed internal policy reads the current code and selects an action.
-- The next displayed state is obtained by decoding the processor's output.
-- No external input is needed once a starting display is chosen.
def anticipate (s : Pair) :=
  let code := coupled.encode s
  coupled.processor code.1 code
def displayNext (s : Pair) := coupled.decode (anticipate s)

theorem forecast_used (s : Pair) :
    coupled.encode (displayNext s) = anticipate s ∧
    displayNext s = coupled.step (coupled.encode s).1 s :=
  ⟨rfl, coupled.does_update _ _⟩

-- A different action on the same state changes the result.
theorem fixed_input (s : Pair) : coupled.step true s ≠ coupled.step false s := by
  obtain ⟨x,y⟩ := s
  cases x <;> cases y <;> decide

-- Vary the second bit to exercise both policy branches.
theorem policy_matters :
    (coupled.encode (false,false)).1 ≠ (coupled.encode (false,true)).1 ∧
    displayNext (false,false) ≠ displayNext (false,true) := by decide

-- Keep a single global unit, two local subjects, and the exact same
-- structural capacities. "Experience" is intentionally a separate predicate.
inductive Bearer where | left | right | whole
open Bearer
theorem one_step_settles (s : Pair) : displayNext (displayNext s) = displayNext s := by
  obtain ⟨x,y⟩ := s
  cases x <;> cases y <;> decide

-- The two local units are the two projections of the same display.
def observes : Bearer → Pair → Pair → Prop
  | left => fun s t => s.1 = t.1
  | right => fun s t => s.2 = t.2
  | whole => fun s t => s = t
theorem joint_information (s t : Pair) :
    (observes left s t ∧ observes right s t) ↔ observes whole s t :=
  ⟨fun h => Prod.ext h.1 h.2, fun h => by cases h; exact ⟨rfl,rfl⟩⟩
def localOnly (b : Bearer) := b ≠ whole
def allLevels (_ : Bearer) := True
def Background (experiences : Bearer → Prop) :=
  experiences left ∧ experiences right ∧ SupportsEveryQuestion coupled.encode ∧
  (∀ s t, (observes left s t ∧ observes right s t) ↔ observes whole s t) ∧
  (∀ s, coupled.encode (displayNext s) = anticipate s ∧
    displayNext s = coupled.step (coupled.encode s).1 s)

theorem fixed_structure :
    Background localOnly ∧ ¬localOnly whole ∧ Background allLevels ∧ allLevels whole :=
  ⟨⟨(by intro h; cases h), (by intro h; cases h), coupled.readable, joint_information, forecast_used⟩,
   (fun h => h rfl), ⟨trivial, trivial, coupled.readable, joint_information, forecast_used⟩, trivial⟩

-- Restricting an alleged sufficiency principle to THIS machine simply
-- restates the target here. A universal principle would require its own case.
theorem local_bridge (experiences : Bearer → Prop) :
    (SupportsEveryQuestion coupled.encode → experiences whole) ↔ experiences whole :=
  ⟨fun h => h coupled.readable, fun h _ => h⟩

#print axioms Machine.does_update
#print axioms Machine.exact_run
#print axioms Machine.information_iff
#print axioms Machine.readable
#print axioms component_control
#print axioms agreement
#print axioms limited_power
#print axioms full_power
#print axioms access_difference
#print axioms two_reads
#print axioms visible_constant
#print axioms persistent_blindspot
#print axioms forecast_used
#print axioms fixed_input
#print axioms policy_matters
#print axioms one_step_settles
#print axioms joint_information
#print axioms fixed_structure
#print axioms local_bridge
end CTMU.SelfModel
