/-
  Phase 13. What can observations determine?

  A deterministic experiment begins with a displayed value. Each allowed
  action advances the hidden state and yields a signal and the new display.
  Use Unit for either channel to suppress it. A reset, a comparison with a
  stored code or a change of role must be supplied as an explicit capability.
  The theorems concern this reconstruction. They assume no bound on the
  number of states and make no claim that a physical test is available.
-/
namespace CTMU.Observer

structure System (A D B S : Type) where
  next : A → S → S
  display : S → D
  signal : A → S → B

variable {A D B S T U P : Type}
variable (X : System A D B S) (Y : System A D B T) (Z : System A D B U)

def output (a : A) (x : S) := (X.signal a x, X.display (X.next a x))

def run (x : S) : List A → S
  | [] => x
  | a :: w => run (X.next a x) w

def trace (x : S) : List A → List (B × D)
  | [] => []
  | a :: w => output X a x :: trace (X.next a x) w

def fixed (x : S) (w : List A) := (X.display x, trace X x w)

def Same (x : S) (y : T) := ∀ w, fixed X x w = fixed Y y w

-- A relation links states with matching displays, matching signals on
-- every action and related successors. It need not be one-to-one.
def Invariant (R : S → T → Prop) :=
  ∀ x y, R x y → X.display x = Y.display y ∧
    ∀ a, X.signal a x = Y.signal a y ∧ R (X.next a x) (Y.next a y)

theorem same_invariant : Invariant X Y (Same X Y) := by
  intro x y h
  refine ⟨congrArg Prod.fst (h []), ?_⟩
  intro a
  have cons (w : List A) := List.cons.inj
    (show output X a x :: trace X (X.next a x) w =
          output Y a y :: trace Y (Y.next a y) w from congrArg Prod.snd (h (a :: w)))
  exact ⟨congrArg Prod.fst (cons []).1, fun w =>
    Prod.ext (congrArg Prod.snd (cons []).1) (cons w).2⟩

-- A plan can retain the entire history via the choice of continuation.
-- The same plan and action labels must be used in the two experiments.
inductive Plan (A D B : Type) : Nat → Type where
  | stop : Plan A D B 0
  | act {n} (a : A) (rest : B × D → Plan A D B n) : Plan A D B (n+1)

def execute (x : S) : {n : Nat} → Plan A D B n → List (B × D)
  | _, .stop => []
  | _, .act a rest =>
    let o := output X a x
    o :: execute (X.next a x) (rest o)

def adaptive {n} (x : S) (choose : D → Plan A D B n) :=
  (X.display x, execute X x (choose (X.display x)))

def preset : (w : List A) → Plan A D B w.length
  | [] => .stop
  | a :: w => .act a (fun _ => preset w)

theorem preset_trace (x : S) (w : List A) :
    execute X x (preset w) = trace X x w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => simp only [preset, execute, trace, ih]

theorem invariant_plan {R : S → T → Prop} (inv : Invariant X Y R)
    {x : S} {y : T} (h : R x y) {n} (p : Plan A D B n) :
    execute X x p = execute Y y p := by
  induction p generalizing x y with
  | stop => rfl
  | act a rest ih =>
    obtain ⟨bit, step⟩ := (inv x y h).2 a
    have matchOut : output X a x = output Y a y :=
      Prod.ext bit (inv _ _ step).1
    simp only [execute, matchOut]
    exact congrArg (List.cons _) (ih _ step)

theorem invariant_adaptive {R : S → T → Prop} (inv : Invariant X Y R)
    {x : S} {y : T} (h : R x y) {n} (choose : D → Plan A D B n) :
    adaptive X x choose = adaptive Y y choose := by
  simp only [adaptive, (inv x y h).1, invariant_plan X Y inv h]

-- Replay the actions chosen along one possible run. For two given systems,
-- a successful adaptive distinction always has a fixed witness of that
-- same length. The witness may vary from pair to pair.
def path (x : S) : {n : Nat} → Plan A D B n → List A
  | _, .stop => []
  | _, .act a rest => a :: path (X.next a x) (rest (output X a x))

theorem path_length {n} (p : Plan A D B n) (x : S) : (path X x p).length = n := by
  induction p generalizing x with
  | stop => rfl
  | act _ _ ih => simp only [path, List.length_cons, ih]

theorem replay {n} (p : Plan A D B n) (x : S) (y : T)
    (h : trace X x (path X x p) = trace Y y (path X x p)) :
    execute X x p = execute Y y p := by
  induction p generalizing x y with
  | stop => rfl
  | act a rest ih =>
    simp only [path, trace] at h
    obtain ⟨o, tail⟩ := List.cons.inj h
    simp only [execute, ← o]
    exact congrArg (List.cons _) (ih _ _ _ tail)

theorem fixed_witness {n} (choose : D → Plan A D B n) (x : S) (y : T)
    (diff : adaptive X x choose ≠ adaptive Y y choose) :
    ∃ w, w.length = n ∧ fixed X x w ≠ fixed Y y w := by
  refine ⟨path X x (choose (X.display x)), path_length X _ _, ?_⟩
  intro eq
  have d : X.display x = Y.display y := congrArg Prod.fst eq
  apply diff
  simp only [adaptive, ← d]
  exact Prod.ext rfl (replay X Y _ _ _ (congrArg Prod.snd eq))

-- Comparing every fixed word suffices for equality under every finite
-- adaptive plan. This is a pairwise result, with quantification over words.
theorem same_iff_adaptive (x : S) (y : T) :
    Same X Y x y ↔ ∀ n (p : D → Plan A D B n), adaptive X x p = adaptive Y y p := by
  constructor
  · exact fun h _ p => invariant_adaptive X Y (same_invariant X Y) h p
  · intro h w
    simpa only [adaptive, fixed, preset_trace] using h _ (fun _ => preset w)

theorem same_iff_invariant (x : S) (y : T) :
    Same X Y x y ↔ ∃ R, Invariant X Y R ∧ R x y := by
  constructor
  · exact fun h => ⟨Same X Y, same_invariant X Y, h⟩
  · rintro ⟨R, inv, h⟩
    exact (same_iff_adaptive X Y x y).mpr (fun _ p => invariant_adaptive X Y inv h p)

theorem same_after {x : S} {y : T} (h : Same X Y x y) (w : List A) :
    Same X Y (run X x w) (run Y y w) := by
  induction w generalizing x y with
  | nil => exact h
  | cons a _ ih => exact ih (((same_invariant X Y x y h).2 a).2)

theorem symm {x : S} {y : T} (h : Same X Y x y) : Same Y X y x :=
  fun w => (h w).symm

theorem trans {x : S} {y : T} {z : U} (h : Same X Y x y) (k : Same Y Z y z) :
    Same X Z x z := fun w => (h w).trans (k w)

-- A preparation is a common request p. The models may implement p
-- using differently named states. Separate trials can start from p.
def Agree (s : P → S) (t : P → T) := ∀ p, Same X Y (s p) (t p)

def Reachable (s : P → S) := ∀ x, ∃ p w, run X (s p) w = x
def Separated := ∀ x y, Same X X x y → x = y

structure Renaming (s : P → S) (t : P → T) (f : S → T) : Prop where
  injective : ∀ x x', f x = f x' → x = x'
  onto : ∀ y, ∃ x, f x = y
  start : ∀ p, f (s p) = t p
  display : ∀ x, X.display x = Y.display (f x)
  signal : ∀ x a, X.signal a x = Y.signal a (f x)
  step : ∀ x a, f (X.next a x) = Y.next a (f x)

variable {s : P → S} {t : P → T}

theorem renaming_same {f : S → T} (h : Renaming X Y s t f) (x : S) :
    Same X Y x (f x) := by
  apply (same_iff_invariant X Y x (f x)).mpr
  refine ⟨fun u v => f u = v, ?_, rfl⟩
  rintro u _ rfl
  exact ⟨h.display u, fun a => ⟨h.signal u a, h.step u a⟩⟩

theorem renaming_agree {f : S → T} (h : Renaming X Y s t f) : Agree X Y s t := by
  intro p
  rw [← h.start p]
  exact renaming_same X Y h _

-- Pair every reachable state with its counterpart after the same word.
-- Separation makes the counterpart independent of the chosen word.
theorem unique_renaming (xs : Reachable X s) (yt : Reachable Y t)
    (sx : Separated X) (sy : Separated Y) (h : Agree X Y s t) :
    ∃ f, Renaming X Y s t f ∧ ∀ g, Renaming X Y s t g → g = f := by
  have covered : ∀ x, ∃ y, Same X Y x y := by
    intro x
    obtain ⟨p, w, rfl⟩ := xs x
    exact ⟨_, same_after X Y (h p) w⟩
  let f := fun x => Classical.choose (covered x)
  have linked (x) : Same X Y x (f x) := Classical.choose_spec (covered x)
  have unique (x y) (k : Same X Y x y) : f x = y :=
    sy _ _ (trans Y X Y (symm X Y (linked x)) k)
  refine ⟨f, ⟨?_, ?_, fun p => unique _ _ (h p), ?_, ?_, ?_⟩, ?_⟩
  · intro x x' eq
    have k := linked x
    rw [eq] at k
    exact sx _ _ (trans X Y X k (symm X Y (linked x')))
  · intro y
    obtain ⟨p, w, rfl⟩ := yt y
    exact ⟨_, unique _ _ (same_after X Y (h p) w)⟩
  · exact fun x => (same_invariant X Y _ _ (linked x)).1
  · exact fun x a => ((same_invariant X Y _ _ (linked x)).2 a).1
  · exact fun x a => unique _ _ (((same_invariant X Y _ _ (linked x)).2 a).2)
  · exact fun g hg => funext (fun x => (unique x _ (renaming_same X Y hg x)).symm)

-- With the same named preparations, two ways to pin down the labels
-- are (i) name every state directly or (ii) display each state distinctly.
theorem recover_named (W : System A D B S) (h : Agree X W s s)
    (names : ∀ x, ∃ p, s p = x) (sep : Separated W) : X.next = W.next := by
  have initial (x : S) : Same X W x x := by
    obtain ⟨p, rfl⟩ := names x
    exact h p
  funext a x
  have k := ((same_invariant X W x x (initial x)).2 a).2
  exact sep _ _ (trans W X W (symm X W (initial _)) k)

theorem recover_display (W : System A D B S) (h : Agree X W s s)
    (reach : Reachable X s) (calibrated : X.display = W.display)
    (distinct : ∀ x y, W.display x = W.display y → x = y) :
    X.next = W.next := by
  have equal (x y : S) (k : Same X W x y) : x = y := by
    apply distinct
    rw [← calibrated]
    have vis := (same_invariant X W x y k).1
    rwa [← calibrated] at vis
  funext a x
  obtain ⟨p, w, rfl⟩ := reach x
  have k := same_after X W (h p) w
  have eq := equal _ _ k
  rw [← eq] at k
  exact equal _ _ (((same_invariant X W _ _ k).2 a).2)

#print axioms same_invariant
#print axioms preset_trace
#print axioms invariant_plan
#print axioms invariant_adaptive
#print axioms path_length
#print axioms replay
#print axioms fixed_witness
#print axioms same_iff_adaptive
#print axioms same_iff_invariant
#print axioms same_after
#print axioms symm
#print axioms trans
#print axioms renaming_same
#print axioms renaming_agree
#print axioms unique_renaming
#print axioms recover_named
#print axioms recover_display

end CTMU.Observer
