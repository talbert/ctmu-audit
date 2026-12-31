/-
Phase 19. The input can be a pair of primary and elementary data.
Y represents already distinguished results, with mere changes of names
removed. R lists inputs and results that extend to complete histories.
All maps and all preservation laws here are audit assumptions.
-/
namespace CTMU.Invariance

-- A family of simultaneous changes of inputs and results closed under
-- identity, composition and reversal. No faithfulness is needed.
structure Moves (G I Y : Type) where
  x : G → I → I
  y : G → Y → Y
  unit : G
  comp : G → G → G
  rev : G → G
  xid : ∀ i, x unit i = i
  yid : ∀ z, y unit z = z
  xcomp : ∀ g h i, x (comp g h) i = x g (x h i)
  ycomp : ∀ g h z, y (comp g h) z = y g (y h z)
  xl : ∀ g i, x (rev g) (x g i) = i
  yr : ∀ g z, y g (y (rev g) z) = z

variable {G I Y : Type} (m : Moves G I Y) (R : I → Y → Prop)

def Total := ∀ i, ∃ z, R i z
def Preserved := ∀ g i z, R i z → R (m.x g i) (m.y g z)
def Fixed (i : I) (z : Y) := ∀ g, m.x g i = i → m.y g z = z
def Branches (i : I) := ∃ z w, R i z ∧ R i w ∧ w ≠ z

-- W includes all remaining data of a history, such as a jointly
-- generated law. Carrying complete solutions suffices for preservation.
def support {W : Type} (fits : I → Y → W → Prop) (i : I) (z : Y) :=
  ∃ w, fits i z w

theorem lift_history {W : Type} (fits : I → Y → W → Prop)
    (carry : G → W → W)
    (ok : ∀ g i z w, fits i z w → fits (m.x g i) (m.y g z) (carry g w)) :
    Preserved m (support fits) := by
  rintro g i z ⟨w,h⟩
  exact ⟨carry g w,ok g i z w h⟩

-- A transformation need only preserve the input under examination.
theorem moved (ok : Preserved m R) {i : I} {z : Y} (hz : R i z)
    {g : G} (same : m.x g i = i) (change : m.y g z ≠ z) :
    Branches R i := by
  have next := ok g i z hz
  rw [same] at next
  exact ⟨z,_,hz,next,change⟩

-- An eligible result fixed by the stabilizer of i can be transported
-- unambiguously to any input reachable from i.
theorem transport {i : I} {z : Y} (f : Fixed m i z)
    {a b : G} (same : m.x a i = m.x b i) :
    m.y a z = m.y b z := by
  have h := f (m.comp (m.rev b) a) (by rw [m.xcomp,same,m.xl])
  rw [m.ycomp] at h
  have eq := congrArg (m.y b) h
  rw [m.yr] at eq
  exact eq

-- Refine R only on the orbit of i, without dropping any inputs or
-- breaking symmetry anywhere else. Keep the transported z on that orbit.
def narrow (i : I) (z : Y) (j : I) (w : Y) :=
  R j w ∧ ∀ a, m.x a i = j → m.y a z = w

theorem narrow_total (all : Total R) (ok : Preserved m R)
    {i : I} {z : Y} (hz : R i z) (f : Fixed m i z) :
    Total (narrow m R i z) := by
  intro j
  by_cases h : ∃ a, m.x a i = j
  · obtain ⟨a,rfl⟩ := h
    exact ⟨_,ok a i z hz,fun _ eq => transport m f eq⟩
  · obtain ⟨w,hw⟩ := all j
    exact ⟨w,hw,fun a eq => (h ⟨a,eq⟩).elim⟩

theorem narrow_preserved (ok : Preserved m R) (i : I) (z : Y) :
    Preserved m (narrow m R i z) := by
  rintro g j w ⟨hw,unique⟩
  refine ⟨ok g j w hw,?_⟩
  intro a ha
  have back := unique (m.comp (m.rev g) a) (by rw [m.xcomp,ha,m.xl])
  rw [m.ycomp] at back
  have eq := congrArg (m.y g) back
  rw [m.yr] at eq
  exact eq

def Robust (i : I) :=
  ∀ S : I → Y → Prop, Total S → Preserved m S → (∀ j z, S j z → R j z) →
    Branches S i

-- A test for what symmetry alone forces, even if later constraints
-- narrow the alternatives. Branching in R itself is a weaker claim.
theorem robust_iff (all : Total R) (ok : Preserved m R) (i : I) :
    Robust m R i ↔ ¬ ∃ z, R i z ∧ Fixed m i z := by
  constructor
  · rintro must ⟨z,hz,f⟩
    obtain ⟨u,v,hu,hv,ne⟩ := must _ (narrow_total m R all ok hz f)
      (narrow_preserved m R ok i z) (fun _ _ h => h.1)
    exact ne ((hv.2 m.unit (m.xid i)).symm.trans (hu.2 m.unit (m.xid i)))
  · intro none S nonempty symm sub
    obtain ⟨z,hz⟩ := nonempty i
    apply Classical.byContradiction
    intro no
    exact none ⟨z,sub i z hz,fun g same =>
      Classical.byContradiction (fun ne => no (moved m S symm hz same ne))⟩

-- A consistent choice across all inputs is a stronger requirement than
-- a unique result at one particular input.
def Selector (choose : I → Y) :=
  (∀ i, R i (choose i)) ∧ ∀ g i, choose (m.x g i) = m.y g (choose i)

def Leads (i j : I) := ∃ g, m.x g j = i
theorem reachable (i : I) : ∃ j, Leads m i j := ⟨i,m.unit,m.xid i⟩
noncomputable def anchor (i : I) := Classical.choose (reachable m i)

theorem anchor_same (g : G) (i : I) : anchor m (m.x g i) = anchor m i := by
  have eq : Leads m (m.x g i) = Leads m i := by
    funext j
    apply propext
    constructor
    · rintro ⟨a,h⟩
      exact ⟨m.comp (m.rev g) a,by rw [m.xcomp,h,m.xl]⟩
    · rintro ⟨a,h⟩
      exact ⟨m.comp g a,by rw [m.xcomp,h]⟩
  unfold anchor
  congr 1

theorem selector_iff (ok : Preserved m R) :
    (∃ choose, Selector m R choose) ↔ ∀ i, ∃ z, R i z ∧ Fixed m i z := by
  constructor
  · rintro ⟨choose,valid,symm⟩ i
    exact ⟨_,valid i,fun g h => (symm g i).symm.trans (congrArg choose h)⟩
  · intro fixed
    have path : ∀ i, ∃ a, m.x a (anchor m i) = i :=
      fun i => Classical.choose_spec (reachable m i)
    let via := fun i => Classical.choose (path i)
    have route (i : I) : m.x (via i) (anchor m i) = i :=
      Classical.choose_spec (path i)
    let pick := fun i => Classical.choose (fixed i)
    have valid (i : I) : R i (pick i) ∧ Fixed m i (pick i) :=
      Classical.choose_spec (fixed i)
    refine ⟨fun i => m.y (via i) (pick (anchor m i)),?_,?_⟩
    · intro i
      have hv := ok (via i) _ _ (valid (anchor m i)).1
      rw [route] at hv
      exact hv
    · intro g i
      have next := route (m.x g i)
      rw [anchor_same] at next
      dsimp only
      rw [anchor_same,← m.ycomp]
      exact transport m (valid (anchor m i)).2 (by rw [next,m.xcomp,route])

#print axioms lift_history
#print axioms moved
#print axioms transport
#print axioms narrow_total
#print axioms narrow_preserved
#print axioms robust_iff
#print axioms reachable
#print axioms anchor_same
#print axioms selector_iff

end CTMU.Invariance
