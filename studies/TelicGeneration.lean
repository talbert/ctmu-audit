/-
  Phase 11. A common domain of operators and inputs.
  A production may fire only if both the operator and its input are available.
  We keep the application relation visible, even for self-application.
-/
namespace CTMU.TelicGeneration

variable {X : Type}
abbrev Apply (X : Type) := X → X → X → Prop

def Produces (seed : X → Prop) (app : Apply X) (D : X → Prop) (z : X) :=
  seed z ∨ ∃ a b, D a ∧ D b ∧ app a b z

def Exact (seed : X → Prop) (app : Apply X) (D : X → Prop) :=
  ∀ z, D z ↔ Produces seed app D z

inductive Built (seed : X → Prop) (app : Apply X) : X → Prop
  | start {z} : seed z → Built seed app z
  | fire {a b z} : Built seed app a → Built seed app b → app a b z → Built seed app z

variable {seed : X → Prop} {app : Apply X} {D : X → Prop}

theorem built_exact (s : X → Prop) (f : Apply X) : Exact s f (Built s f) := by
  intro z
  constructor
  · intro h
    cases h with
    | start hz => exact Or.inl hz
    | fire ha hb hz => exact Or.inr ⟨_, _, ha, hb, hz⟩
  · rintro (hz | ⟨_, _, ha, hb, hz⟩)
    · exact .start hz
    · exact .fire ha hb hz

theorem least (e : Exact seed app D) {z : X} (h : Built seed app z) : D z := by
  induction h with
  | start hz => exact (e _).mpr (.inl hz)
  | fire _ _ hz ia ib => exact (e _).mpr (.inr ⟨_, _, ia, ib, hz⟩)

theorem no_seed_no_build (f : Apply X) (z : X) :
    ¬ Built (fun _ => False) f z := by
  intro h
  induction h with
  | start hz => exact hz
  | fire _ _ _ ia _ => exact ia

-- Only one decreasing justification is required per non-seed item.
def Ranked (s : X → Prop) (f : Apply X) (A : X → Prop) (r : X → Nat) :=
  ∀ z, A z → s z ∨ ∃ a b, A a ∧ A b ∧ f a b z ∧ r a < r z ∧ r b < r z

theorem ranked_exact {r : X → Nat} (e : Exact seed app D)
    (rank : Ranked seed app D r) (z : X) : D z ↔ Built seed app z := by
  refine ⟨?_, least e⟩
  suffices h : ∀ n x, r x < n → D x → Built seed app x from h (r z + 1) z (by omega)
  intro n
  induction n with
  | zero => intro x lt; omega
  | succ n ih =>
    intro x lt hx
    rcases rank x hx with hs | ⟨a, b, ha, hb, rule, ra, rb⟩
    · exact .start hs
    · exact .fire (ih a (by omega) ha) (ih b (by omega) hb) rule

-- A positive characterization for a finite nonempty carrier and a total law.
-- 'allItems' can contain repeats. It is only a finiteness certificate.
namespace Total

variable (f : X → X → X)
def relation : Apply X := fun a b z => f a b = z
def supported (A : X → Prop) :=
  (∃ x, A x) ∧ Exact (fun _ => False) (relation f) A
def stable (A : X → Prop) := ∀ a b, A a → A b → A (f a b)

theorem core (pool : List X) (A : X → Prop) (cover : ∀ x, A x → x ∈ pool)
    (has : ∃ x, A x) (cl : stable f A) :
    ∃ B, supported f B ∧ ∀ x, B x → A x := by
  classical
  let I := Produces (fun _ => False) (relation f) A
  have sub : ∀ z, I z → A z := by
    rintro z (abs | ⟨a,b,ha,hb,eq⟩)
    · exact False.elim abs
    · change f a b = z at eq
      exact eq ▸ cl a b ha hb
  by_cases back : ∀ z, A z → I z
  · exact ⟨A, ⟨has, fun z => ⟨back z, sub z⟩⟩, fun _ h => h⟩
  · obtain ⟨z, bad⟩ := Classical.not_forall.mp back
    have az : A z := by
      apply Classical.byContradiction
      intro h
      exact bad (fun hz => False.elim (h hz))
    have miss : ¬ I z := fun hz => bad (fun _ => hz)
    have shrinks : ∀ x, I x → x ∈ pool.erase z := by
      intro x hx
      have ne : x ≠ z := by
        rintro rfl
        exact miss hx
      exact (List.mem_erase_of_ne ne).mpr (cover _ (sub _ hx))
    have prodI : stable f I :=
      fun a b ha hb => .inr ⟨a,b,sub _ ha,sub _ hb,rfl⟩
    have live : ∃ x, I x := ⟨f z z, .inr ⟨z,z,az,az,rfl⟩⟩
    obtain ⟨B, ok, inside⟩ := core (pool.erase z) I shrinks live prodI
    exact ⟨B, ok, fun x hx => sub _ (inside x hx)⟩
termination_by pool.length
decreasing_by
  classical
  have hz := cover _ az
  rw [List.length_erase_of_mem hz]
  have hpos : 0 < pool.length := List.length_pos_of_mem hz
  omega

def generates (x y : X) := Built (fun a => a = x) (relation f) y

theorem only_full_iff [Nonempty X] (allItems : List X) (finite : ∀ x, x ∈ allItems) :
    (supported f (fun _ => True) ∧ ∀ A, supported f A → ∀ x, A x) ↔
    ∀ x y, generates f x y := by
  have inside : ∀ A, supported f A → ∀ x, A x → ∀ y, generates f x y → A y := by
    intro A h x hx y gen
    induction gen with
    | start eq => exact eq.symm ▸ hx
    | fire _ _ eq ia ib => exact (h.2 _).mpr (.inr ⟨_,_,ia,ib,eq⟩)
  have someDomain : ∃ B, supported f B := by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨B, h, _⟩ := core f allItems (fun _ => True)
      (fun x _ => finite x) ⟨x, trivial⟩ (fun _ _ _ _ => trivial)
    exact ⟨B,h⟩
  constructor
  · intro h x y
    have cl : stable f (generates f x) := fun _ _ ha hb => .fire ha hb rfl
    obtain ⟨B, ok, sub⟩ := core f allItems (generates f x) (fun a _ => finite a)
      ⟨x, .start rfl⟩ cl
    exact sub y (h.2 B ok y)
  · intro gen
    have all : ∀ A, supported f A → ∀ x, A x := by
      intro A h y
      obtain ⟨x,hx⟩ := h.1
      exact inside A h x hx y (gen x y)
    obtain ⟨B, ok⟩ := someDomain
    have eq : B = (fun _ => True) := funext fun x => propext ⟨fun _ => trivial, fun _ => all B ok x⟩
    exact ⟨eq ▸ ok, all⟩

#print axioms core
#print axioms only_full_iff

-- In an infinite structure, the full domain can be forced despite the
-- existence of proper nonempty closed sets. On integers the image of D
-- under this law is exactly D shifted up by one.
def rise (a b : Int) := min a b + 1

theorem infinite_limit :
    (supported rise (fun _ => True) ∧ ∀ A, supported rise A → ∀ x, A x) ∧
      ¬ generates rise 0 (-1) := by
  have next (a : Int) : relation rise a a (a + 1) := by
    simp [relation, rise, Int.min_def]
  refine ⟨⟨⟨⟨0, trivial⟩, ?_⟩, ?_⟩, ?_⟩
  · intro z
    refine ⟨fun _ => .inr ⟨z-1,z-1,trivial,trivial,?_⟩, fun _ => trivial⟩
    simpa using next (z-1)
  · intro A h y
    obtain ⟨x, hx⟩ := h.1
    have step (z : Int) (hz : A z) : A (z+1) ∧ A (z-1) := by
      refine ⟨(h.2 _).mpr (.inr ⟨z,z,hz,hz,next z⟩), ?_⟩
      rcases (h.2 z).mp hz with bad | ⟨a,b,ha,hb,eq⟩
      · exact False.elim bad
      change min a b + 1 = z at eq
      rw [Int.min_def] at eq
      split at eq
      · rwa [show z - 1 = a by omega]
      · rwa [show z - 1 = b by omega]
    have span (n : Nat) : ∀ z : Int, x - n ≤ z → z ≤ x + n → A z := by
      induction n with
      | zero =>
        intro z a b
        rwa [show z = x by omega]
      | succ n ih =>
        intro z a b
        by_cases lo : z < x - n
        · have h' := (step (z+1) (ih (z+1) (by omega) (by omega))).2
          simpa using h'
        by_cases hi : x + n < z
        · have h' := (step (z-1) (ih (z-1) (by omega) (by omega))).1
          simpa using h'
        exact ih z (by omega) (by omega)
    exact span (y-x).natAbs y (by omega) (by omega)
  · have pos (z : Int) (g : generates rise 0 z) : 0 ≤ z := by
      induction g with
      | start hz => rw [hz]; exact Int.le_refl _
      | fire _ _ eq ia ib =>
        change min _ _ + 1 = _ at eq
        rw [Int.min_def] at eq
        split at eq <;> omega
    intro hg
    have := pos _ hg
    omega

#print axioms infinite_limit

end Total

-- Each item can serve as an operator. No exogenous seed is required
-- for the simultaneous reading. The application law itself is an input.
inductive Code where
  | s | u | v
  deriving DecidableEq
open Code

def run (expand : Bool) : Code → Code → Code
  | s, s => if expand then u else s
  | u, s => v
  | v, s => u
  | _, _ => s

def graph (expand : Bool) (a b z : Code) := run expand a b = z
def small (x : Code) := x = s
def full (_ : Code) := True
def noneGiven (_ : Code) := False
def viable (f : Apply Code) (A : Code → Prop) := Exact noneGiven f A ∧ ∃ x, A x

theorem small_viable : viable (graph false) small := by
  refine ⟨fun z => ⟨?_, ?_⟩, s, rfl⟩
  · rintro (rfl : z = s)
    exact .inr ⟨s, s, rfl, rfl, rfl⟩
  · rintro (h | ⟨a, b, ha, hb, hz⟩)
    · exact False.elim h
    · change a = s at ha
      change b = s at hb
      subst a b
      exact Eq.symm hz

theorem full_viable (e : Bool) : viable (graph e) full := by
  refine ⟨fun z => ⟨fun _ => .inr ?_, fun _ => trivial⟩, s, trivial⟩
  cases z with
  | s => exact ⟨u, u, trivial, trivial, rfl⟩
  | u => exact ⟨v, s, trivial, trivial, rfl⟩
  | v => exact ⟨u, s, trivial, trivial, rfl⟩

theorem closed {f : Apply Code} {A : Code → Prop} (h : viable f A)
    {a b z : Code} (ha : A a) (hb : A b) (hz : f a b z) : A z :=
  (h.1 z).mpr (.inr ⟨a, b, ha, hb, hz⟩)

theorem has_s {e : Bool} {A : Code → Prop} (h : viable (graph e) A) : A s := by
  obtain ⟨x, hx⟩ := h.2
  cases x with
  | s => exact hx
  | u => exact closed h hx hx rfl
  | v => exact closed h hx hx rfl

theorem classify {e : Bool} {A : Code → Prop} (h : viable (graph e) A) :
    (∀ x, A x) ∨ (e = false ∧ ∀ x, A x ↔ small x) := by
  have hs := has_s h
  by_cases hu : A u
  · have hv : A v := closed h hu hs rfl
    left
    intro x
    cases x <;> assumption
  · have hv : ¬ A v := fun hv => hu (closed h hv hs rfl)
    right
    constructor
    · cases e with
      | false => rfl
      | true => exact False.elim (hu (closed h hs hs rfl))
    · intro x
      cases x <;> simp [small, hs, hu, hv]

-- Permit one additional production instead of replacing the evaluator.
def eitherLaw (a b z : Code) := graph false a b z ∨ graph true a b z

theorem extended_exists : viable eitherLaw full := by
  refine ⟨fun z => ⟨fun _ => ?_, fun _ => trivial⟩, s, trivial⟩
  rcases ((full_viable false).1 z).mp trivial with h | ⟨a, b, ha, hb, hz⟩
  · exact False.elim h
  · exact .inr ⟨a, b, ha, hb, .inl hz⟩

theorem extension_forces_full {A : Code → Prop} (h : viable eitherLaw A) (z : Code) :
    A z := by
  obtain ⟨x, hx⟩ := h.2
  have hs : A s := by
    cases x with
    | s => exact hx
    | u => exact closed h hx hx (.inl rfl)
    | v => exact closed h hx hx (.inl rfl)
  have hu : A u := closed h hs hs (.inr rfl)
  have hv : A v := closed h hu hs (.inl rfl)
  cases z <;> assumption

def value : Code → Nat | s => 0 | u => 1 | v => 2
def Wins (A : Code → Prop) (x : Code) :=
  A x ∧ ∀ y, A y → value y ≤ value x

theorem different_choices :
    (∀ x, Wins small x ↔ x = s) ∧ (∀ x, Wins full x ↔ x = v) := by
  constructor
  · intro x
    refine ⟨fun h => h.1, ?_⟩
    rintro rfl
    refine ⟨rfl, ?_⟩
    rintro y (rfl : y = s)
    exact Nat.le_refl _
  · intro x
    constructor
    · intro top
      have h := top.2 v trivial
      cases x <;> simp_all [value]
    · rintro rfl
      refine ⟨trivial, fun y _ => ?_⟩
      cases y <;> decide

#print axioms built_exact
#print axioms least
#print axioms no_seed_no_build
#print axioms ranked_exact
#print axioms small_viable
#print axioms full_viable
#print axioms closed
#print axioms has_s
#print axioms classify
#print axioms extended_exists
#print axioms extension_forces_full
#print axioms different_choices

-- A joint reconstruction. Both the alternatives and the numerical
-- comparisons below are computed from the application table.
namespace Rivals
abbrev Label := Fin 3

def applyCode (second : Bool) (a b : Label) : Label :=
  if a = 0 then
    if b = 0 then (if second then 2 else 1) else b
  else if a = 1 then (if b = 1 then 2 else 0)
  else if b = 0 then 1 else 0

-- Each singleton reaches every code in at most two rounds.
theorem reaches : ∀ (e : Bool) (a b : Label),
    let f := applyCode e
    let x := f a a
    b = a ∨ b = x ∨ b = f x x ∨ b = f x a ∨ b = f a x := by decide

theorem forced (e : Bool) :
    Total.supported (applyCode e) (fun _ => True) ∧
    ∀ A, Total.supported (applyCode e) A → ∀ x, A x := by
  apply (Total.only_full_iff (applyCode e) [0,1,2] (by decide)).mpr
  intro a b
  have start : Total.generates (applyCode e) a a := .start rfl
  have step : Total.generates (applyCode e) a (applyCode e a a) :=
    .fire start start rfl
  rcases reaches e a b with h | h | h | h | h
  · exact h.symm ▸ start
  · rw [h]; exact step
  · rw [h]; exact .fire step step rfl
  · rw [h]; exact .fire step start rfl
  · rw [h]; exact .fire start step rfl

def keep (e : Bool) (a b : Label) : Nat := if applyCode e a b = b then 1 else 0
def coverage (e : Bool) (a : Label) := keep e a 0 + keep e a 1 + keep e a 2
def profile (e : Bool) (a b : Label) :=
  (keep e a b, keep e b a, coverage e a)

theorem identical : ∀ a b : Label, profile false a b = profile true a b := by decide

-- Any strictly positive weights on the three tests give the same winner.
def score (e : Bool) (p q r : Nat) (a b : Label) :=
  p * keep e a b + q * keep e b a + r * coverage e a

theorem dominates : ∀ (e : Bool) (a b : Label),
    profile e 0 1 = (1,1,2) ∧ keep e a b ≤ 1 ∧ keep e b a ≤ 1 ∧ coverage e a ≤ 2 ∧
    (keep e b a = 1 → coverage e a = 2 → a = 0 ∧ b = 1) := by decide

theorem wins (e : Bool) {p q r : Nat} (hq : q > 0) (hr : r > 0)
    (a b : Label) (other : ¬ (a = 0 ∧ b = 1)) :
    score e p q r a b < score e p q r 0 1 := by
  obtain ⟨opt, ha, hb, hc, only⟩ := dominates e a b
  simp only [profile, Prod.mk.injEq] at opt
  unfold score
  rw [opt.1, opt.2.1, opt.2.2]
  have pa := Nat.mul_le_mul_left p ha
  have qb := Nat.mul_le_mul_left q hb
  have rc := Nat.mul_le_mul_left r hc
  by_cases y : keep e b a = 1
  · have lt : coverage e a < 2 := Nat.lt_of_le_of_ne hc (fun z => other (only y z))
    have := Nat.mul_lt_mul_of_pos_left lt hr
    omega
  · have := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_ne hb y) hq
    omega

-- Local preservation alone is redundant in these two tables.
theorem weight_test (e : Bool) (p q r : Nat) :
    (∀ a b : Label, ¬ (a = 0 ∧ b = 1) → score e p q r a b < score e p q r 0 1) ↔
    q > 0 ∧ r > 0 := by
  constructor
  · intro h
    have hq := h 0 2 (by decide)
    have hr := h 1 0 (by decide)
    cases e <;> simp [score, keep, coverage, applyCode] at hq hr <;> omega
  · exact fun h => wins e h.1 h.2

theorem different_self_application :
    applyCode false 0 0 = 1 ∧ applyCode true 0 0 = 2 := by decide

-- A's diagonal takes all three values. B's diagonal misses 1.
-- Even a surjective operation-preserving map A → B is impossible.
theorem no_renaming (p : Label → Label) (onto : ∀ y, ∃ x, p x = y)
    (preserves : ∀ x y, p (applyCode false x y) = applyCode true (p x) (p y)) : False := by
  have all : ∀ y : Label, ∃ x, applyCode false x x = y := by
    intro y
    exact ⟨y + 2, (by decide : ∀ z : Label, applyCode false (z + 2) (z + 2) = z) y⟩
  have miss : ∀ x : Label, applyCode true x x ≠ 1 := by decide
  obtain ⟨y, hy⟩ := onto 1
  obtain ⟨x, hx⟩ := all y
  apply miss (p x)
  rw [← preserves, hx, hy]

#print axioms reaches
#print axioms forced
#print axioms identical
#print axioms dominates
#print axioms wins
#print axioms weight_test
#print axioms different_self_application
#print axioms no_renaming

end Rivals

end CTMU.TelicGeneration
