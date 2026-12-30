/-
  Phase 12. Two different additions to the same three-code constraints.
  These are proposed tests, including an exploratory comparison of their
  effects. No claim of independent necessity follows from the counts.
-/
namespace CTMU.IdentificationFork

abbrev X := Fin 3
abbrev Op := X → X → X

-- The nine preservation measurements. The retained input 0 picks out
-- operator 1. Each of the other inputs picks out operator 0.
abbrev F (t : Op) :=
  ∀ a x, t a x = x ↔ (x = 0 ∧ a = 1) ∨ (x ≠ 0 ∧ a = 0)

abbrev C (t : Op) := ∀ x a b, t a x = t b x → a = b
abbrev D (t : Op) := ∀ a b, t a a = t b b → a = b
abbrev N (t : Op) := ∀ a, ¬ ∀ x, t a x = t a 0
abbrev E (t : Op) := ∀ a x, t a x = t x a ↔ x = a

-- The three positive measurements fix three cells. The other six
-- parameters are the outputs in row-major order at the negative cells.
def table (u v w p q r : X) (a x : X) : X :=
  if a = 0 then (if x = 0 then u else x)
  else if a = 1 then (if x = 0 then 0 else if x = 1 then v else w)
  else if x = 0 then p else if x = 1 then q else r

def first  := table 1 2 1 2 0 0  -- 112 / 021 / 200
def second := table 2 0 0 1 2 1  -- 212 / 000 / 121
def third  := table 2 0 1 1 2 0  -- 212 / 001 / 120
def fourth := table 2 2 1 1 0 0  -- 212 / 021 / 100

variable {t : Op}

theorem specify (h : F t) {u v w p q r : X}
    (hu : t 0 0 = u) (hv : t 1 1 = v) (hw : t 1 2 = w)
    (hp : t 2 0 = p) (hq : t 2 1 = q) (hr : t 2 2 = r) :
    t = table u v w p q r := by
  have every : ∀ i : X, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  funext a x
  rcases every a with rfl | rfl | rfl <;> rcases every x with rfl | rfl | rfl
  · exact hu
  · exact (h 0 1).mpr (by decide)
  · exact (h 0 2).mpr (by decide)
  · exact (h 1 0).mpr (by decide)
  · exact hv
  · exact hw
  · exact hp
  · exact hq
  · exact hr

-- In a column the two negative entries must take the remaining codes
-- in one of two orders. The three independent orders give eight tables.
def family (i j k : Bool) :=
  table (if i then 2 else 1) (if j then 2 else 0) (if k then 1 else 0)
        (if i then 1 else 2) (if j then 0 else 2) (if k then 0 else 1)

theorem columns (h : F t) (c : C t) : ∃ i j k, t = family i j k := by
  have col0 : ∀ u p : X, u ≠ 0 → p ≠ 0 → u ≠ p →
      ∃ i : Bool, u = (if i then 2 else 1) ∧ p = (if i then 1 else 2) := by decide
  have col1 : ∀ v q : X, v ≠ 1 → q ≠ 1 → v ≠ q →
      ∃ j : Bool, v = (if j then 2 else 0) ∧ q = (if j then 0 else 2) := by decide
  have col2 : ∀ w r : X, w ≠ 2 → r ≠ 2 → w ≠ r →
      ∃ k : Bool, w = (if k then 1 else 0) ∧ r = (if k then 0 else 1) := by decide
  obtain ⟨i,hu,hp⟩ := col0 (t 0 0) (t 2 0) (by rw [Ne, h]; decide)
    (by rw [Ne, h]; decide) (fun eq => (by decide : (0 : X) ≠ 2) (c 0 0 2 eq))
  obtain ⟨j,hv,hq⟩ := col1 (t 1 1) (t 2 1) (by rw [Ne, h]; decide)
    (by rw [Ne, h]; decide) (fun eq => (by decide : (1 : X) ≠ 2) (c 1 1 2 eq))
  obtain ⟨k,hw,hr⟩ := col2 (t 1 2) (t 2 2) (by rw [Ne, h]; decide)
    (by rw [Ne, h]; decide) (fun eq => (by decide : (1 : X) ≠ 2) (c 2 1 2 eq))
  exact ⟨i,j,k,specify h hu hv hw hp hq hr⟩

abbrev Same (f g : Op) := ∀ a x, f a x = g a x

theorem ext {s : Op} (eq : Same t s) : t = s := funext fun i => funext (eq i)

theorem classify_CD : F t ∧ C t ∧ D t ↔ t = first ∨ t = second := by
  constructor
  · rintro ⟨h,c,d⟩
    obtain ⟨i,j,k,rfl⟩ := columns h c
    have options : ∀ a b z, D (family a b z) →
        Same (family a b z) first ∨ Same (family a b z) second := by decide
    exact (options i j k d).imp ext ext
  · rintro (rfl | rfl) <;> decide

theorem classify_CE : F t ∧ C t ∧ E t ↔ t = second ∨ t = third ∨ t = fourth := by
  constructor
  · rintro ⟨h,c,e⟩
    obtain ⟨i,j,k,rfl⟩ := columns h c
    have options : ∀ a b z, E (family a b z) →
        Same (family a b z) second ∨ Same (family a b z) third ∨
        Same (family a b z) fourth := by decide
    exact (options i j k e).imp ext (Or.imp ext ext)
  · rintro (rfl | rfl | rfl) <;> decide

theorem with_N : F t ∧ C t ∧ D t ∧ N t ↔ t = first := by
  constructor
  · rintro ⟨h,c,d,n⟩
    rcases classify_CD.mp ⟨h,c,d⟩ with rfl | rfl
    · rfl
    · exact False.elim ((by decide : ¬ N second) n)
  · rintro rfl
    decide

theorem with_E : F t ∧ C t ∧ D t ∧ E t ↔ t = second := by
  constructor
  · rintro ⟨h,c,d,e⟩
    rcases classify_CD.mp ⟨h,c,d⟩ with rfl | rfl
    · exact False.elim ((by decide : ¬ E first) e)
    · rfl
  · rintro rfl
    decide

theorem opposite : first 0 0 = 1 ∧ second 0 0 = 2 := by decide

theorem incompatible (h : F t) (c : C t) (d : D t) (n : N t) (e : E t) : False := by
  have eq := (with_N.mp ⟨h,c,d,n⟩).symm.trans (with_E.mp ⟨h,c,d,e⟩)
  exact (by decide : first 0 0 ≠ second 0 0) (congrArg (fun f : Op => f 0 0) eq)

def Viable (f : Op) (S : X → Prop) :=
  (∃ x, S x) ∧ ∀ z, S z ↔ ∃ a x, S a ∧ S x ∧ f a x = z

def ForcesFull (f : Op) := ∀ S, Viable f S ↔ ∀ z, S z

-- Starting from x, add x*x and then use any two of the available codes.
abbrev Reaches (f : Op) := ∀ x z, let y := f x x
  z = x ∨ z = y ∨ z = f y y ∨ z = f x y ∨ z = f y x

theorem domain (h : F t) (reach : Reaches t) : ForcesFull t := by
  intro S
  constructor
  · rintro ⟨⟨x,hx⟩,exactS⟩ z
    have closed : ∀ a b, S a → S b → S (t a b) :=
      fun a b ha hb => (exactS _).mpr ⟨a,b,ha,hb,rfl⟩
    have hy := closed x x hx hx
    rcases reach x z with eq | eq | eq | eq | eq
    · exact eq.symm ▸ hx
    · exact eq.symm ▸ hy
    · rw [eq]; exact closed _ _ hy hy
    · rw [eq]; exact closed _ _ hx hy
    · rw [eq]; exact closed _ _ hy hx
  · intro all
    refine ⟨⟨0,all 0⟩, fun z => ⟨fun _ => ?_, fun _ => all z⟩⟩
    by_cases hz : z = 0
    · exact ⟨1,z,all 1,all z,(h 1 z).mpr (.inl ⟨hz,rfl⟩)⟩
    · exact ⟨0,z,all 0,all z,(h 0 z).mpr (.inr ⟨hz,rfl⟩)⟩

theorem full_CD (h : F t) (c : C t) (d : D t) : ForcesFull t := by
  apply domain h
  rcases classify_CD.mp ⟨h,c,d⟩ with rfl | rfl <;> decide

-- D is needed for the whole table under C and E, but the value of
-- self-application at 0 is already forced without D.
theorem without_D (h : F t) (c : C t) (e : E t) : t 0 0 = 2 ∧ ForcesFull t := by
  rcases classify_CE.mp ⟨h,c,e⟩ with rfl | rfl | rfl <;>
    exact ⟨rfl, domain h (by decide)⟩

theorem alternatives_CE :
    (F third ∧ C third ∧ E third ∧ N third ∧ ¬ D third) ∧
    (F fourth ∧ C fourth ∧ E fourth ∧ N fourth ∧ ¬ D fourth) ∧
    third 1 1 ≠ fourth 1 1 := by decide

-- Removing C leaves opposite predictions even if N and E both hold.
def deOne := table 1 2 1 1 2 0    -- 112 / 021 / 120
def deTwo := table 2 0 1 1 2 1    -- 212 / 001 / 121

theorem without_C :
    (F deOne ∧ D deOne ∧ E deOne ∧ N deOne ∧ ¬ C deOne ∧ deOne 0 0 = 1) ∧
    (F deTwo ∧ D deTwo ∧ E deTwo ∧ N deTwo ∧ ¬ C deTwo ∧ deTwo 0 0 = 2) ∧
    ForcesFull deOne ∧ ForcesFull deTwo :=
  ⟨by decide, by decide, domain (by decide) (by decide), domain (by decide) (by decide)⟩

-- The other branch, C and N, permits both outcomes without D.
def cnOne := table 1 2 0 2 0 1    -- 112 / 020 / 201

theorem alternatives_CN :
    (F cnOne ∧ C cnOne ∧ N cnOne ∧ ¬ D cnOne ∧ cnOne 0 0 = 1) ∧
    (F third ∧ C third ∧ N third ∧ ¬ D third ∧ third 0 0 = 2) ∧
    ForcesFull cnOne ∧ ForcesFull third :=
  ⟨by decide, by decide, domain (by decide) (by decide), domain (by decide) (by decide)⟩

#print axioms specify
#print axioms columns
#print axioms ext
#print axioms classify_CD
#print axioms classify_CE
#print axioms with_N
#print axioms with_E
#print axioms opposite
#print axioms incompatible
#print axioms domain
#print axioms full_CD
#print axioms without_D
#print axioms alternatives_CE
#print axioms without_C
#print axioms alternatives_CN

end CTMU.IdentificationFork
