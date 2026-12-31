/-
Phase 20. A mark means an adequate reason is available. It does not mean
the event occurs. F X lists the questions supported if X is granted.
An exact interpretation has no extra answers and misses no licensed ones.
These are audit definitions. There is no restriction to finite dependencies.
-/
namespace CTMU.Existence

variable {Q : Type}
def Sub (X Y : Q → Prop) := ∀ i, X i → Y i
def Mono (F : (Q → Prop) → Q → Prop) := ∀ X Y, Sub X Y → Sub (F X) (F Y)
def Exact (F : (Q → Prop) → Q → Prop) (X : Q → Prop) := ∀ i, X i ↔ F X i

variable (F : (Q → Prop) → Q → Prop)
def Low (i : Q) := ∀ X, Sub (F X) X → X i
def High (i : Q) := ∃ X, Sub X (F X) ∧ X i

theorem least (m : Mono F) : Exact F (Low F) := by
  have step : Sub (F (Low F)) (Low F) :=
    fun i h X closed => closed i (m _ X (fun _ p => p X closed) i h)
  exact fun i => ⟨fun h => h _ (m _ _ step), step i⟩

theorem greatest (m : Mono F) : Exact F (High F) := by
  have step : Sub (High F) (F (High F)) := by
    rintro i ⟨X,ok,h⟩
    exact m X _ (fun j hj => ⟨X,ok,hj⟩) i (ok i h)
  exact fun i => ⟨step i, fun h => ⟨_,m _ _ step,h⟩⟩

def Forced (q : Q) := ∀ X, Exact F X → X q
def Possible (q : Q) := ∃ X, Exact F X ∧ X q
def Off (q : Q) (X : Q → Prop) (i : Q) := i ≠ q ∧ F X i
def On (q : Q) (X : Q → Prop) (i : Q) := i = q ∨ F X i

-- Disable all conclusions at q, close the remaining rules from below,
-- then ask whether the original test for q works anyway.
theorem forced_iff (m : Mono F) (q : Q) :
    Forced F q ↔ F (Low (Off F q)) q := by
  have mo : Mono (Off F q) := fun X Y h i p => ⟨p.1, m X Y h i p.2⟩
  constructor
  · intro all
    apply Classical.byContradiction
    intro no
    have fixed : Exact F (Low (Off F q)) := by
      intro i
      rw [least _ mo i]
      exact ⟨And.right, fun h => ⟨fun eq => no (eq ▸ h), h⟩⟩
    exact no ((fixed q).mp (all _ fixed))
  · intro h X fixed
    apply (fixed q).mpr
    exact m _ X (fun _ p => p X (fun j a => (fixed j).mpr a.2)) q h

-- Allow q as a grant while finding the largest supported network.
-- The grant must still pass its own original test.
theorem possible_iff (m : Mono F) (q : Q) :
    Possible F q ↔ F (High (On F q)) q := by
  have mo : Mono (On F q) := by
    intro X Y h i p
    exact p.imp_right (m X Y h i)
  constructor
  · rintro ⟨X,ok,h⟩
    have sub : Sub X (High (On F q)) :=
      fun j p => ⟨X, fun k a => Or.inr ((ok k).mp a), p⟩
    exact m X _ sub q ((ok q).mp h)
  · intro h
    refine ⟨High (On F q), ?_, (greatest _ mo q).mpr (Or.inl rfl)⟩
    intro i
    rw [greatest _ mo i]
    exact ⟨fun a => a.elim (fun eq => eq.symm ▸ h) id, Or.inr⟩

-- Every set of questions including q has an entry supported without
-- granting any member of that set. No fixed order of answering is assumed.
def Entry (q : Q) :=
  ∀ B : Q → Prop, B q → ∃ i, B i ∧ F (fun j => ¬ B j) i

theorem entry_iff (m : Mono F) (q : Q) : Entry F q ↔ Forced F q := by
  classical
  constructor
  · intro enter X ok
    apply Classical.byContradiction
    intro no
    obtain ⟨i,ni,hi⟩ := enter (fun j => ¬ X j) no
    exact ni ((ok i).mpr (m _ X (fun _ h => Classical.byContradiction h) i hi))
  · intro all B bq
    apply Classical.byContradiction
    intro no
    have closed : Sub (F (fun j => ¬ B j)) (fun j => ¬ B j) :=
      fun i hi bi => no ⟨i,bi,hi⟩
    exact all _ (least _ m) _ closed bq

-- Having an available route at every question when all prerequisites
-- are met is exactly what licenses the all-answered interpretation.
theorem coverage_iff : (∀ i, F (fun _ => True) i) ↔ Exact F (fun _ => True) :=
  ⟨fun h i => ⟨fun _ => h i, fun _ => trivial⟩, fun h i => (h i).mp trivial⟩

-- Sufficient rules alone give the same test for mandatory answers.
theorem sufficient_iff (m : Mono F) (q : Q) :
    Forced F q ↔ ∀ X, Sub (F X) X → X q :=
  ⟨fun h => h _ (least _ m), fun h X ok => h X (fun j => (ok j).mpr)⟩

-- If each answer is supported in some exact interpretation of the SAME
-- monotone dependencies, all answers can be supported together.
theorem together_iff (m : Mono F) :
    (∀ i, Possible F i) ↔ Exact F (fun _ => True) := by
  constructor
  · intro all
    apply (coverage_iff _).mp
    intro i
    obtain ⟨X,ok,h⟩ := all i
    exact m X _ (fun _ _ => trivial) i ((ok i).mp h)
  · exact fun ok i => ⟨_,ok,trivial⟩

-- Partition the questions into those concerning existence and those
-- concerning the operating basis. All other answers are free. Each of the
-- two classes requires all of the other. Classes can have arbitrary size.
def Joint (A B X : Q → Prop) (i : Q) :=
  (A i → Sub B X) ∧ (B i → Sub A X)

theorem joint_mono (A B : Q → Prop) : Mono (Joint A B) :=
  fun _ _ sub _ h => ⟨fun a j b => sub j (h.1 a j b), fun b j a => sub j (h.2 b j a)⟩

theorem joint_full (A B : Q → Prop) : Exact (Joint A B) (fun _ => True) :=
  (coverage_iff _).mp (fun _ => ⟨fun _ _ _ => trivial,fun _ _ _ => trivial⟩)

theorem joint_partial (A B : Q → Prop) {a b : Q} (ha : A a) (hb : B b) :
    Exact (Joint A B) (fun i => ¬ A i ∧ ¬ B i) :=
  fun _ => ⟨fun h => ⟨fun p => (h.1 p).elim,fun p => (h.2 p).elim⟩,
    fun h => ⟨fun p => (h.1 p b hb).2 hb,fun p => (h.2 p a ha).1 ha⟩⟩

-- Adding one route with independently available premises to one side
-- can suffice. Here all questions in A share that route.
def Revised (A B : Q → Prop) (ready : (Q → Prop) → Prop) (X : Q → Prop) (i : Q) :=
  (A i → Sub B X ∨ ready X) ∧ (B i → Sub A X)

theorem unlock (A B : Q → Prop) (ready : (Q → Prop) → Prop)
    (separate : ∀ i, A i → ¬ B i)
    (independent : ∀ X, (∀ j, ¬ A j → ¬ B j → X j) → ready X) :
    ∀ X, Exact (Revised A B ready) X → ∀ i, X i := by
  intro X ok
  have r := independent X (fun j na nb => (ok j).mpr
    ⟨fun a => (na a).elim, fun b => (nb b).elim⟩)
  have left : Sub A X := fun i ai => (ok i).mpr
    ⟨fun _ => Or.inr r,fun b => (separate i ai b).elim⟩
  exact fun i => (ok i).mpr ⟨fun _ => Or.inr r, fun _ => left⟩

#print axioms least
#print axioms greatest
#print axioms forced_iff
#print axioms possible_iff
#print axioms entry_iff
#print axioms coverage_iff
#print axioms sufficient_iff
#print axioms together_iff
#print axioms joint_mono
#print axioms joint_full
#print axioms joint_partial
#print axioms unlock
end CTMU.Existence
