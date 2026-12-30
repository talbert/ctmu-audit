/-
  Phase 12. Identification depends on which tests are available.

  A product of sets is one interpretation of a generic operation on
  the whole. Local identity tests and restrictions on experimental
  access below are separate proposals. All tables are reconstructions.
-/
namespace CTMU.IdentityObservation

section General
variable {X : Type} (app : X → X → X)

-- A higher-level operation need not pick a particular token.
def lift (D E : X → Prop) (z : X) := ∃ a b, D a ∧ E b ∧ app a b = z

theorem singleton_lift (a b z : X) :
    lift app (fun x => x = a) (fun y => y = b) z ↔ app a b = z := by
  constructor
  · rintro ⟨x,y,rfl,rfl,h⟩
    exact h
  · exact fun h => ⟨a,b,rfl,rfl,h⟩

theorem system_lift_iff :
    (∀ z, lift app (fun _ => True) (fun _ => True) z ↔ True) ↔
    ∀ z, ∃ a b, app a b = z := by
  constructor
  · intro all z
    obtain ⟨a,b,_,_,eq⟩ := (all z).mpr trivial
    exact ⟨a,b,eq⟩
  · intro all z
    obtain ⟨a,b,eq⟩ := all z
    exact ⟨fun _ => trivial, fun _ => ⟨a,b,trivial,trivial,eq⟩⟩

-- If a local code is idempotent, its singleton reproduces itself.
theorem fixed_singleton (g : X) :
    app g g = g ↔
      ∀ z, lift app (fun x => x = g) (fun x => x = g) z ↔ z = g := by
  simp only [singleton_lift]
  exact ⟨fun h z => by rw [h, eq_comm], fun h => (h g).mpr rfl⟩

-- Readout can be any type. The operator is known to the decoder.
theorem decoder_iff {Y : Type} (readout : X → Y) (a : X) :
    (∃ test : Y → Prop, ∀ x, test (readout x) ↔ x = a) ↔
    ∀ x, readout x = readout a → x = a := by
  constructor
  · rintro ⟨test, correct⟩ x same
    apply (correct x).mp
    rw [same]
    exact (correct a).mpr rfl
  · intro sep
    exact ⟨fun y => y = readout a, fun x => ⟨sep x, fun h => congrArg readout h⟩⟩

-- Sending a confused output through a second function cannot restore
-- which input produced it. A new channel to that input changes the test.
theorem collision {Y Z : Type} {a b : X} (view : X → Y)
    (bad : b ≠ a) (same : view b = view a) (post : Y → Z) :
    ¬ ∃ test : Z → Prop, ∀ x, test (post (view x)) ↔ x = a :=
  fun decoder => bad ((decoder_iff (fun x => post (view x)) a).mp decoder b
    (congrArg post same))

-- At an operator fixing every other input but changing its own code,
-- one added feature works exactly when it separates the two colliding
-- inputs. This exposes how the choice of feature can force an answer.
theorem feature_iff {Y : Type} (a : X) (feature : X → Y)
    (change : app a a ≠ a) (fixes : ∀ x, x ≠ a → app a x = x) :
    (∃ test : X × Y → Prop, ∀ x, test (app a x, feature x) ↔ x = a) ↔
    feature (app a a) ≠ feature a := by
  rw [decoder_iff (fun x => (app a x, feature x)) a]
  constructor
  · intro dec eq
    exact change (dec _ (Prod.ext (fixes _ change) eq))
  · intro diff x hx
    by_cases h : x = a
    · exact h
    · have eq : x = app a a := (fixes x h).symm.trans (congrArg Prod.fst hx)
      exact False.elim (diff ((congrArg feature eq.symm).trans (congrArg Prod.snd hx)))

-- F records which inputs are preserved. Comparing the entire row of
-- a returned code suffices precisely when these rows distinguish codes.
def F (a x : X) := app a x = x

def Separates := ∀ a b, (∀ x, F app a x ↔ F app b x) → a = b

theorem rows_iff [Nonempty X] :
    Separates app ↔
    ∃ decode : (X → Prop) → X, ∀ a, decode (F app a) = a := by
  classical
  constructor
  · intro sep
    have inj : ∀ {a b}, F app a = F app b → a = b :=
      fun {a b} h => sep a b (fun x => by rw [h])
    -- A total decoder requires an output for unused profiles.
    obtain ⟨fallback⟩ := ‹Nonempty X›
    let decode := fun row => if h : ∃ x, F app x = row then Classical.choose h else fallback
    refine ⟨decode, fun a => ?_⟩
    have ha : ∃ x, F app x = F app a := ⟨a,rfl⟩
    simp only [decode, dif_pos ha]
    exact inj (Classical.choose_spec ha)
  · rintro ⟨decode,h⟩ a b same
    exact (h a).symm.trans ((congrArg decode (funext fun x => propext (same x))).trans (h b))

theorem recover_operation (other : X → X → X) (sep : Separates app)
    (base : ∀ a x, F app a x ↔ F other a x)
    (composed : ∀ a b x, F app (app a b) x ↔ F other (other a b) x) :
    app = other := by
  funext a b
  exact sep _ _ (fun x => (composed a b x).trans (base (other a b) x).symm)

-- An observer who retains the original input can test a returned code
-- against that same input. No fresh reference is needed on this matrix.
def second (app : X → X → X) (a x : X) := F app (app a x) x
def distinguishes (K : X → X → Prop) :=
  ∀ x y z, (y = x ↔ z = x) → (K y x ↔ K z x) → y = z

theorem two_bits {K : X → X → Prop} (other : X → X → X) (sep : distinguishes K)
    (first : ∀ a x, F app a x ↔ K a x) (first' : ∀ a x, F other a x ↔ K a x)
    (more : ∀ a x, second app a x ↔ second other a x) : app = other := by
  funext a x
  exact sep x _ _ ((first a x).trans (first' a x).symm)
    ((first (app a x) x).symm.trans ((more a x).trans (first' (other a x) x)))

-- The very same second bit is equivalent to the desired answer
-- on any input x with a unique preserving operator w.
theorem second_iff (x w : X) (unique : ∀ y, F app y x ↔ y = w) (a : X) :
    second app a x ↔ app a x = w := unique _

end General

-- Two phase 11 survivors. Both differ from that phase's named
-- example at (1,2). Only (0,0) varies between the new witnesses.
abbrev C := Fin 3
def op (e : Bool) (a x : C) : C :=
  if a = 0 then (if x = 0 then (if e then 2 else 1) else x)
  else if a = 1 then (if x = 0 then 0 else if x = 1 then 2 else 1)
  else if x = 0 then 1 else 0

def keep (e : Bool) (a x : C) : Bool := decide (op e a x = x)

theorem matrix : ∀ e a x, keep e a x =
    if a = 0 then decide (x ≠ 0) else if a = 1 then decide (x = 0) else false := by
  decide

theorem equal_F (a x : C) : F (op false) a x ↔ F (op true) a x := by
  have h : keep false a x = keep true a x := by rw [matrix, matrix]
  simpa [keep, F] using h

theorem separates (e : Bool) : Separates (op e) := by
  intro a b h
  have enough : ∀ t x y, keep t x 0 = keep t y 0 → keep t x 1 = keep t y 1 → x = y := by
    decide
  exact enough e a b (by simp only [keep, ← show op e a 0 = 0 ↔ op e b 0 = 0 from h 0])
    (by simp only [keep, ← show op e a 1 = 1 ↔ op e b 1 = 1 from h 1])

theorem full_exact (e : Bool) :
    ∀ z, lift (op e) (fun _ => True) (fun _ => True) z ↔ True := by
  apply (system_lift_iff _).mpr
  intro z
  exact ⟨(if z = 0 then 1 else 0), z,
    (by decide : ∀ t x, op t ((if x = 0 then 1 else 0)) x = x) e z⟩

theorem forces_full (e : Bool) (D : C → Prop) (live : ∃ x, D x)
    (closed : ∀ a x, D a → D x → D (op e a x)) : ∀ z, D z := by
  obtain ⟨x, hx⟩ := live
  have reach : ∀ t a b, let y := op t a a
    b = a ∨ b = y ∨ b = op t y y ∨ b = op t y a ∨ b = op t a y := by decide
  have hy := closed x x hx hx
  intro z
  rcases reach e x z with eq | eq | eq | eq | eq
  · rwa [eq]
  · rwa [eq]
  · rw [eq]; exact closed _ _ hy hy
  · rw [eq]; exact closed _ _ hy hx
  · rw [eq]; exact closed _ _ hx hy

theorem no_local_fixed : ∀ e a, op e a a ≠ a := by decide

-- A single raw output loses the self/nonself distinction at operator 0.
theorem no_raw_test (e : Bool) :
    ¬ ∃ test : C → Prop, ∀ x, test (op e 0 x) ↔ x = 0 := by
  have notZero := no_local_fixed e 0
  have same : op e 0 (op e 0 0) = op e 0 0 := (by decide : ∀ t, op t 0 (op t 0 0) = op t 0 0) e
  exact collision (op e 0) notZero same id

-- One uniform rule uses the two directions of application.
theorem reciprocal : ∀ e a x, op e a x = op e x a ↔ x = a := by decide

-- The observer selects operators adaptively and sees only preservation
-- bits. Subsequent states are passed as inputs, never as new operators.
def observe (e : Bool) (policy : List Bool → C) : Nat → C → List Bool → List Bool
  | 0, _, hist => hist
  | n+1, x, hist =>
    let a := policy hist
    observe e policy n (op e a x) (keep e a x :: hist)

def zero (x : C) : Bool := decide (x = 0)
theorem quotient_step : ∀ e d a x y, zero x = zero y →
    keep e a x = keep d a y ∧ zero (op e a x) = zero (op d a y) := by decide

theorem same_experiment (e d : Bool) (policy : List Bool → C) (n : Nat)
    (x y : C) (hist : List Bool) (same : zero x = zero y) :
    observe e policy n x hist = observe d policy n y hist := by
  induction n generalizing x y hist with
  | zero => rfl
  | succ n ih =>
    have h := quotient_step e d (policy hist) x y same
    simp only [observe, h.1]
    exact ih _ _ _ h.2

-- If the returned code can instead act on a reference input, one bit
-- tells the two results apart. No change to either operation is needed.
theorem opposite : op false 0 0 = 1 ∧ op true 0 0 = 2 := by decide
theorem probe : keep false (op false 0 0) 0 = true ∧
    keep true (op true 0 0) 0 = false := by decide

theorem no_isomorphism (p : C → C) (onto : ∀ y, ∃ x, p x = y)
    (law : ∀ a b, p (op false a b) = op true (p a) (p b)) : False := by
  obtain ⟨y, hy⟩ := onto 1
  have cover : ∀ z : C, op false (z + 2) (z + 2) = z := by decide
  have miss : ∀ z : C, op true z z ≠ 1 := by decide
  apply miss (p (y + 2))
  rw [← law, cover, hy]

-- These are properties of the shared phase 11 measurements alone.
def known (a x : C) := if x = 0 then a = 1 else a = 0

theorem realizes_known (e : Bool) (a x : C) : F (op e) a x ↔ known a x := by
  have h := matrix e a x
  by_cases ha : a = 0 <;> by_cases hb : a = 1 <;> by_cases hx : x = 0 <;>
    simp [keep, ha, hb, hx] at h <;> simp_all [F, known, op] <;> omega

theorem known_separates : distinguishes known := by
  have t : ∀ x y z : C, (y = x ↔ z = x) →
      ((if x = 0 then y = 1 else y = 0) ↔ (if x = 0 then z = 1 else z = 0)) → y = z := by
    decide
  exact t

theorem target_iff (app : C → C → C) (m : ∀ a x, F app a x ↔ known a x) :
    second app 0 0 ↔ app 0 0 = 1 :=
  second_iff app 0 1 (fun y => m y 0) 0

#print axioms singleton_lift
#print axioms system_lift_iff
#print axioms fixed_singleton
#print axioms decoder_iff
#print axioms collision
#print axioms feature_iff
#print axioms rows_iff
#print axioms recover_operation
#print axioms two_bits
#print axioms second_iff
#print axioms matrix
#print axioms equal_F
#print axioms separates
#print axioms full_exact
#print axioms forces_full
#print axioms no_local_fixed
#print axioms no_raw_test
#print axioms reciprocal
#print axioms quotient_step
#print axioms same_experiment
#print axioms opposite
#print axioms probe
#print axioms no_isomorphism
#print axioms realizes_known
#print axioms known_separates
#print axioms target_iff

end CTMU.IdentityObservation
