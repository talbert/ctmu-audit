/-
  Phase 13. A five-action experiment, and a calibration obstruction.
  The decision tree is given only bits, never raw results. At step k
  the device compares x_k to x_(k-2). It has no reading at step 1.
-/
namespace CTMU.ObserverMemory
abbrev X := Fin 3
abbrev Op := X → X → X
abbrev F (t : Op) :=
  ∀ a x, t a x = x ↔ (x = 0 ∧ a = 1) ∨ (x ≠ 0 ∧ a = 0)

def Exact (t : Op) (S : X → Prop) :=
  (∃ x, S x) ∧ ∀ z, S z ↔ ∃ a x, S a ∧ S x ∧ t a x = z

def OnlyFull (t : Op) := ∀ S, Exact t S → ∀ z, S z

-- Three-code specialization. With F, a closed pair {0,1} or {1,2}
-- in these cases would itself be the set of its products.
abbrev No01 (t : Op) := ¬ (t 0 0 = 1 ∧ t 1 1 = 0)
abbrev No12 (t : Op) :=
  ¬ (t 1 1 = 2 ∧ t 1 2 = 1 ∧ t 2 1 = 2 ∧ t 2 2 = 1)

theorem excludes01 {t : Op} (h : F t) (u : OnlyFull t) : No01 t := by
  rintro ⟨e,f⟩
  apply (by decide : ¬ ((2 : X) = 0 ∨ (2 : X) = 1))
  apply u (fun x => x = 0 ∨ x = 1) _ 2
  refine ⟨⟨0,Or.inl rfl⟩, fun z => ⟨?_,?_⟩⟩
  · rintro (rfl | rfl)
    · exact ⟨1,1,Or.inr rfl,Or.inr rfl,f⟩
    · exact ⟨0,0,Or.inl rfl,Or.inl rfl,e⟩
  · rintro ⟨a,x,ha,hx,rfl⟩
    rcases ha with rfl | rfl <;> rcases hx with rfl | rfl
    · exact Or.inr e
    · exact Or.inr ((h 0 1).mpr (by decide))
    · exact Or.inl ((h 1 0).mpr (by decide))
    · exact Or.inl f

theorem excludes12 {t : Op} (u : OnlyFull t) : No12 t := by
  rintro ⟨e,f,g,k⟩
  apply (by decide : ¬ ((0 : X) = 1 ∨ (0 : X) = 2))
  apply u (fun x => x = 1 ∨ x = 2) _ 0
  refine ⟨⟨1,Or.inl rfl⟩, fun z => ⟨?_,?_⟩⟩
  · rintro (rfl | rfl)
    · exact ⟨2,2,Or.inr rfl,Or.inr rfl,k⟩
    · exact ⟨1,1,Or.inl rfl,Or.inl rfl,e⟩
  · rintro ⟨a,x,ha,hx,rfl⟩
    rcases ha with rfl | rfl <;> rcases hx with rfl | rfl
    · exact Or.inr e
    · exact Or.inl f
    · exact Or.inr g
    · exact Or.inl k

-- Branches are ordered yes, no. The action is fixed before the answer.
inductive Tree where
  | answer (value : X)
  | ask (a : X) (yes no : Tree)

open Tree

def depth : Tree → Nat
  | answer _ => 0
  | ask _ y n => 1 + max (depth y) (depth n)

def run (t : Op) (old now : X) : Tree → X
  | answer v => v
  | ask a yes no =>
    let next := t a now
    if next = old then run t now next yes else run t now next no

def tree (s : X) : Tree :=
  let other : X := if s = 1 then 2 else 1
  let last := ask 0 (answer other) (answer s)
  let hit := ask 2 (ask 2 last last) (ask 0 (answer s) (answer other))
  let read := ask 1 (answer 2) (answer 1)
  let test := ask 0 read read
  let miss := if s = 1 then ask 1 (answer 2) test else ask 1 test (answer 2)
  ask 1 hit miss

-- The first action is 1. No conclusion depends on a first-step reading.
def predict (t : Op) (s : X) := run t s (t 1 s) (tree s)

theorem five_actions : ∀ s, s ≠ 0 → 1 + depth (tree s) = 5 := by decide

-- Parameterize all 64 tables compatible with F, as in IdentificationFork.
def op (i j k l m n : Bool) (a x : X) : X :=
  if a = 0 then (if x = 0 then (if i then 2 else 1) else x)
  else if a = 1 then (if x = 0 then 0 else if x = 1 then (if j then 2 else 0)
                      else (if k then 1 else 0))
  else if x = 0 then (if l then 2 else 1)
  else if x = 1 then (if m then 2 else 0) else (if n then 1 else 0)

theorem param {t : Op} (h : F t) : ∃ i j k l m n, t = op i j k l m n := by
  refine ⟨decide (t 0 0 = 2), decide (t 1 1 = 2), decide (t 1 2 = 1),
    decide (t 2 0 = 2), decide (t 2 1 = 2), decide (t 2 2 = 1), ?_⟩
  have every : ∀ i : X, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have c0 : ∀ z : X, z ≠ 0 → z = (if decide (z = 2) then 2 else 1) := by decide
  have c1 : ∀ z : X, z ≠ 1 → z = (if decide (z = 2) then 2 else 0) := by decide
  have c2 : ∀ z : X, z ≠ 2 → z = (if decide (z = 1) then 1 else 0) := by decide
  funext a x
  rcases every a with rfl | rfl | rfl <;> rcases every x with rfl | rfl | rfl
  · exact c0 _ (by rw [Ne, h]; decide)
  · exact (h 0 1).mpr (by decide)
  · exact (h 0 2).mpr (by decide)
  · exact (h 1 0).mpr (by decide)
  · exact c1 _ (by rw [Ne, h]; decide)
  · exact c2 _ (by rw [Ne, h]; decide)
  · exact c0 _ (by rw [Ne, h]; decide)
  · exact c1 _ (by rw [Ne, h]; decide)
  · exact c2 _ (by rw [Ne, h]; decide)

-- Exact success criterion for this tree, requiring it to work from both
-- named nonzero preparations. Other trees may work under other conditions.
set_option maxHeartbeats 2400000 in
theorem tree_iff {t : Op} (h : F t) :
    (∀ s, s ≠ 0 → predict t s = t 0 0) ↔ No01 t ∧ No12 t := by
  obtain ⟨i,j,k,l,m,n,rfl⟩ := param h
  have all : ∀ a b c d e f, let v := op a b c d e f
    (∀ s, s ≠ 0 → predict v s = v 0 0) ↔ No01 v ∧ No12 v := by decide
  exact all i j k l m n

theorem recover {t : Op} (h : F t) (u : OnlyFull t) (s : X) (hs : s ≠ 0) :
    predict t s = t 0 0 := (tree_iff h).mpr ⟨excludes01 h u, excludes12 u⟩ s hs

-- The two rivals below are 112/021/200 and 212/021/100. The second is
-- phase 12's R. The first differs from phase 12's L in cell (2,0).
def P := op false true true true false false
def R := op true true true false false false
def swap (x : X) : X := if x = 0 then 0 else if x = 1 then 2 else 1

theorem admitted : F P ∧ F R ∧ P 0 0 = 1 ∧ R 0 0 = 2 := by decide

abbrev Grows (t : Op) := ∀ x z, let y := t x x
  z = x ∨ z = y ∨ z = t x y ∨ z = t y x ∨ z = t y y

theorem grows_full {t : Op} (h : Grows t) : OnlyFull t := by
  rintro S ⟨⟨x,hx⟩,all⟩ z
  have closed : ∀ a b, S a → S b → S (t a b) :=
    fun a b ha hb => (all _).mpr ⟨a,b,ha,hb,rfl⟩
  have hy := closed x x hx hx
  rcases h x z with eq | eq | eq | eq | eq <;> rw [eq]
  · exact hx
  · exact hy
  · exact closed _ _ hx hy
  · exact closed _ _ hy hx
  · exact closed _ _ hy hy

theorem both_full : OnlyFull P ∧ OnlyFull R :=
  ⟨grows_full (by decide), grows_full (by decide)⟩

theorem states_only : (∀ a x, swap (P a x) = R a (swap x)) ∧
    (∀ x y, swap x = swap y ↔ x = y) := by decide

-- A single relabeling for both roles would carry the full diagonal
-- image of P onto that of R. The latter misses 1.
theorem no_joint_map (p : X → X) (onto : ∀ y, ∃ x, p x = y)
    (pres : ∀ a x, p (P a x) = R (p a) (p x)) : False := by
  obtain ⟨x,hx⟩ := onto 1
  have diag : ∀ z : X, P (z + 2) (z + 2) = z := by decide
  have hy := diag x
  exact (by decide : ∀ u, R u u ≠ 1) (p (x + 2)) (by rw [← pres,hy,hx])

-- Compare the new state to EVERY earlier state in this same trajectory.
abbrev Log := List (List Bool)
def comparePast (x : X) (past : List X) := past.map (fun y => decide (x = y))
def experiment (t : Op) (choose : Log → X) : Nat → X → List X → Log → Log
  | 0, _, _, hist => hist
  | n+1, x, past, hist =>
    let y := t (choose hist) x
    experiment t choose n y (x::past) (comparePast y (x::past) :: hist)

theorem same_bits (x : X) (xs : List X) :
    comparePast (swap x) (xs.map swap) = comparePast x xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih => simp [comparePast] at ih ⊢; simp [states_only.2, ih]

theorem swapped_runs (choose : Log → X) (n : Nat) (x : X) (xs : List X) (hist : Log) :
    experiment P choose n x xs hist =
    experiment R choose n (swap x) (xs.map swap) hist := by
  induction n generalizing x xs hist with
  | zero => rfl
  | succ n ih =>
    simp only [experiment, ← states_only.1, ← List.map_cons, same_bits]
    exact ih _ _ _

theorem blind_zero (choose : Log → X) (n : Nat) :
    experiment P choose n 0 [] [] = experiment R choose n 0 [] [] :=
  swapped_runs choose n 0 [] []

#print axioms excludes01
#print axioms excludes12
#print axioms five_actions
#print axioms param
#print axioms tree_iff
#print axioms recover
#print axioms admitted
#print axioms grows_full
#print axioms both_full
#print axioms states_only
#print axioms no_joint_map
#print axioms same_bits
#print axioms swapped_runs
#print axioms blind_zero
end CTMU.ObserverMemory
