/-
An alternative to uniqueness of the adequate ground. This is a proposed
strengthening, inspired by the appeal to symmetry in the 2002 note 33.
A family of actual structural symmetries is needed. Merely renaming the
notation, or sharing a syntax, need not make resources interchangeable.
-/
namespace CTMU.Symmetry

abbrev Bundle (I : Type) := I → Prop
variable {I : Type}
def whole : Bundle I := fun _ => True

structure Perm (I : Type) where
  act : I → I
  undo : I → I
  left : ∀ i, undo (act i) = i
  right : ∀ i, act (undo i) = i

-- Relabel a bundle by precomposition. No group axioms are required
-- beyond the displayed family of allowed bijections.
def relabel (p : Perm I) (x : Bundle I) : Bundle I := fun i => x (p.act i)
def Transitive (allowed : Perm I → Prop) :=
  ∀ i j, ∃ p, allowed p ∧ p.act i = j

abbrev Machine (I : Type) := Bundle I → Bundle I → Bundle I
def Equivariant (allowed : Perm I → Prop) (run : Machine I) :=
  ∀ p, allowed p → ∀ code x,
    run (relabel p code) (relabel p x) = relabel p (run code x)
def Used (run : Machine I) := ∃ i, run whole whole i

-- Both program and input are the whole. Any selected resource can be
-- moved to any other without changing either. The result must be full.
theorem fixed {allowed : Perm I → Prop} {run : Machine I}
    (trans : Transitive allowed) (symm : Equivariant allowed run)
    (used : Used run) : run whole whole = whole := by
  obtain ⟨i, hi⟩ := used
  funext j
  obtain ⟨p, hp, move⟩ := trans i j
  have eq : run whole whole = relabel p (run whole whole) :=
    symm p hp whole whole
  have hj : run whole whole (p.act i) := Eq.mp (congrFun eq i) hi
  exact propext ⟨fun _ => trivial, fun _ => move ▸ hj⟩

-- A selector that actually returns an adequate account needs a
-- separate soundness argument. No adequate ground may be empty here.
theorem adequate_whole {allowed : Perm I → Prop} {run : Machine I}
    (trans : Transitive allowed) (symm : Equivariant allowed run)
    (good : Bundle I → Prop) (nonempty : ∀ x, good x → ∃ i, x i)
    (ok : good (run whole whole)) : good whole :=
  (fixed trans symm (nonempty _ ok)) ▸ ok

-- If any proper adequate bundle exists, requiring a minimal choice
-- conflicts with these conditions. A lack of selectors is not a proof
-- that the whole is minimal.
theorem no_minimal {allowed : Perm I → Prop} {run : Machine I}
    (trans : Transitive allowed) (symm : Equivariant allowed run)
    (used : Used run) (good : Bundle I → Prop)
    (proper : ∃ b, good b ∧ b ≠ whole) :
    ¬ (∀ b, good b → (∀ i, b i → run whole whole i) → b = run whole whole) := by
  rw [fixed trans symm used]
  obtain ⟨b, hb, diff⟩ := proper
  exact fun minB => diff (minB b hb (fun _ _ => trivial))

-- If only the disputed input is covered, the new condition is equivalent
-- to the target on the stated background. The law above covers every pair.
theorem local_invariance_iff {allowed : Perm I → Prop} {run : Machine I}
    (trans : Transitive allowed) (used : Used run) :
    (∀ p, allowed p → run whole whole = relabel p (run whole whole)) ↔
    run whole whole = whole := by
  constructor
  · intro inv
    obtain ⟨i, hi⟩ := used
    funext j
    obtain ⟨p, hp, move⟩ := trans i j
    have hj : run whole whole (p.act i) := Eq.mp (congrFun (inv p hp) i) hi
    exact propext ⟨fun _ => trivial, fun _ => move ▸ hj⟩
  · intro eq p _
    rw [eq]
    rfl

-- A different interpretation returns the resources involved across
-- eligible accounts (for example, all irredundant accounts). This can
-- include every source even when no source is indispensable.
def involved (eligible : Bundle I → Prop) : Bundle I :=
  fun i => ∃ b, eligible b ∧ b i
def mandatory (eligible : Bundle I → Prop) : Bundle I :=
  fun i => ∀ b, eligible b → b i
def respects (allowed : Perm I → Prop) (eligible : Bundle I → Prop) :=
  ∀ p, allowed p → ∀ b, eligible b → eligible (relabel p b)

theorem involved_all {allowed : Perm I → Prop} {eligible : Bundle I → Prop}
    (trans : Transitive allowed) (symm : respects allowed eligible)
    (someUse : ∃ i, involved eligible i) : involved eligible = whole := by
  obtain ⟨i,b,hb,hi⟩ := someUse
  funext j
  obtain ⟨p, hp, move⟩ := trans j i
  refine propext ⟨fun _ => trivial, fun _ => ⟨_, symm p hp b hb, ?_⟩⟩
  unfold relabel
  rw [move]
  exact hi

theorem none_mandatory {allowed : Perm I → Prop} {eligible : Bundle I → Prop}
    (trans : Transitive allowed) (symm : respects allowed eligible)
    (omission : ∃ b i, eligible b ∧ ¬ b i) : ∀ j, ¬ mandatory eligible j := by
  obtain ⟨b,i,hb,absent⟩ := omission
  intro j forced
  obtain ⟨p, hp, move⟩ := trans j i
  have hj : b (p.act j) := forced _ (symm p hp b hb)
  exact absent (move ▸ hj)

-- Two sources containing the same complete record. Any nonempty
-- collection covers the question. There are two minimal singletons.
def swap : Perm Bool :=
  ⟨Bool.not, Bool.not, by intro i; cases i <;> rfl, by intro i; cases i <;> rfl⟩
def neutral : Perm Bool := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
def allowed2 (p : Perm Bool) := p = neutral ∨ p = swap
theorem exchange : Transitive allowed2 := by
  intro i j
  cases i <;> cases j
  all_goals first | exact ⟨neutral, .inl rfl, rfl⟩ | exact ⟨swap, .inr rfl, rfl⟩

def one : Bundle Bool := fun i => i = true
def good2 (b : Bundle Bool) := ∃ i, b i
def pool : Machine Bool := fun p x i => p i ∨ x i
def prefer : Machine Bool := fun _ _ => one
def empty : Machine Bool := fun _ _ _ => False

theorem proper_one : good2 one ∧ one ≠ whole := by
  refine ⟨⟨true,rfl⟩, fun eq => ?_⟩
  have h : one false := by rw [eq]; trivial
  cases h

-- Both the union and intersection claims are realized on one family.
def singleton (b : Bundle Bool) := ∃ i, ∀ j, b j ↔ j = i

theorem duplicate_records :
    involved singleton = whole ∧ (∀ i, ¬ mandatory singleton i) ∧
    ¬ singleton (involved singleton) := by
  have sym : respects allowed2 singleton := by
    rintro p _ b ⟨i, hi⟩
    refine ⟨p.undo i, fun j => ?_⟩
    change b (p.act j) ↔ _
    rw [hi]
    constructor
    · intro h
      exact (p.left j).symm.trans (congrArg p.undo h)
    · intro h
      rw [h, p.right]
  have h : singleton one := ⟨true, fun _ => Iff.rfl⟩
  have union := involved_all exchange sym ⟨true,one,h,rfl⟩
  refine ⟨union, none_mandatory exchange sym ⟨one,false,h,by unfold one; decide⟩, ?_⟩
  rw [union]
  rintro ⟨i, hi⟩
  exact (by decide : false ≠ true) (((hi false).mp trivial).trans ((hi true).mp trivial).symm)

-- Consistency witness. Union is symmetric, depends on both arguments
-- and returns the whole on self-application even with a proper answer.
theorem pool_example :
    Equivariant allowed2 pool ∧ Used pool ∧ good2 (pool whole whole) ∧
    pool whole whole = whole ∧ good2 one ∧ one ≠ whole ∧
    pool whole one ≠ one := by
  have eqv : Equivariant allowed2 pool := fun _ _ _ _ => rfl
  have use : Used pool := ⟨true, .inl trivial⟩
  refine ⟨eqv, use, use, fixed exchange eqv use, proper_one.1, proper_one.2, ?_⟩
  intro h
  have bad : one false := by rw [← h]; exact .inl trivial
  cases bad

theorem drop_symmetry : Used prefer ∧ good2 (prefer whole whole) ∧
    ¬ Equivariant allowed2 prefer ∧ prefer whole whole ≠ whole :=
  ⟨proper_one.1, proper_one.1, fun e => proper_one.2 (fixed exchange e proper_one.1),
   proper_one.2⟩

theorem drop_transitivity :
    Equivariant (fun p => p = neutral) prefer ∧ Used prefer ∧
    ¬ Transitive (fun p => p = neutral) ∧ prefer whole whole ≠ whole := by
  have eqv : Equivariant (fun p => p = neutral) prefer := by
    rintro _ rfl _ _
    rfl
  exact ⟨eqv, proper_one.1, fun h => proper_one.2 (fixed h eqv proper_one.1), proper_one.2⟩

theorem drop_use : Equivariant allowed2 empty ∧ ¬ Used empty ∧
    empty whole whole ≠ whole := by
  refine ⟨fun _ _ _ _ => rfl, fun ⟨_, h⟩ => h, fun eq => ?_⟩
  exact Eq.mpr (congrFun eq true) trivial

-- Self-application can return the whole without respecting symmetries.
def biased : Machine Bool := fun _ x i => x i ∨ one i
theorem converse_fails :
    biased whole whole = whole ∧ ¬ Equivariant allowed2 biased := by
  refine ⟨funext fun _ => propext ⟨fun _ => trivial, fun _ => .inl trivial⟩, ?_⟩
  intro sym
  have eq := sym swap (.inr rfl) whole (fun _ => False)
  have bad : False ∨ false = true := Eq.mp (congrFun eq true) (Or.inr rfl)
  exact bad.elim id (by intro h; cases h)

#print axioms fixed
#print axioms adequate_whole
#print axioms no_minimal
#print axioms local_invariance_iff
#print axioms involved_all
#print axioms none_mandatory
#print axioms duplicate_records
#print axioms exchange
#print axioms proper_one
#print axioms pool_example
#print axioms drop_symmetry
#print axioms drop_transitivity
#print axioms drop_use
#print axioms converse_fails
end CTMU.Symmetry
