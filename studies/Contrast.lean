/- Phase 28. Strict comparisons within a choice, and across the whole choice.
   The background is fixed. An admitted proposal remains admitted when
   replaced by any feasible proposal at least as highly ranked. -/
namespace Contrast

structure Menu (X : Type) where
  feasible : X → Prop
  rank : X → Nat
  keep : X → Prop
  valid : ∀ x, keep x → feasible x
  upper : ∀ x y, keep x → feasible y → rank x ≤ rank y → keep y

variable {X A I V : Type}

def best (ok : X → Prop) (u : X → Nat) : Menu X where
  feasible := ok
  rank := u
  keep x := ok x ∧ ∀ y, ok y → u y ≤ u x
  valid _ h := h.1
  upper _ _ h yes ge := ⟨yes,fun z hz => Nat.le_trans (h.2 z hz) ge⟩

def threshold (ok : X → Prop) (u : X → Nat) (k : Nat) : Menu X where
  feasible := ok
  rank := u
  keep x := ok x ∧ k ≤ u x
  valid _ h := h.1
  upper _ _ h yes ge := ⟨yes,Nat.le_trans h.2 ge⟩

def Strict (m : Menu X) (same : X → X → Prop) (out : X → A) :=
  ∀ x y, m.keep x → m.feasible y → same x y → out x ≠ out y → m.rank y < m.rank x

def Settled (m : Menu X) (same : X → X → Prop) (out : X → A) :=
  ∀ x y, m.keep x → m.keep y → same x y → out x = out y

theorem strict_iff (m : Menu X) {same : X → X → Prop}
    (sym : ∀ x y, same x y → same y x) (out : X → A) :
    Strict m same out ↔ Settled m same out := by
  constructor
  · intro h x y hx hy eq
    apply Classical.byContradiction
    intro ne
    exact Nat.lt_asymm (h x y hx (m.valid y hy) eq ne)
      (h y x hy (m.valid x hx) (sym x y eq) (Ne.symm ne))
  · intro h x y hx fy eq ne
    exact Nat.lt_of_not_ge (fun le => ne (h x y hx (m.upper x y hx fy le) eq))

theorem unconditional (m : Menu X) (out : X → A) :
    Strict m (fun _ _ => True) out ↔ ∀ x y, m.keep x → m.keep y → out x = out y := by
  rw [strict_iff m (fun _ _ h => h)]
  exact ⟨fun h x y hx hy => h x y hx hy trivial, fun h x y hx hy _ => h x y hx hy⟩

def Agree (S : I → Prop) (x y : I → V) := ∀ i, S i → x i = y i

theorem flipAgree (S : I → Prop) (x y : I → V) :
    Agree S x y → Agree S y x := fun h i hi => (h i hi).symm

def Block (m : Menu (I → V)) (B : I → Prop) :=
  Strict m (Agree (fun i => ¬ B i)) id

theorem block_iff (m : Menu (I → V)) (B : I → Prop) :
    Block m B ↔ ∀ x y, m.keep x → m.keep y → Agree (fun i => ¬ B i) x y → x = y :=
  strict_iff m (flipAgree _) id

-- Even every proper part can be settled conditionally while the whole varies.
theorem proper_iff (m : Menu (I → V)) :
    (∀ B, (∃ i, ¬ B i) → Block m B) ↔
    ∀ i x y, m.keep x → m.keep y → x i = y i → x = y := by
  constructor
  · intro h i x y hx hy eq
    apply (block_iff m (fun j => j ≠ i)).mp (h _ ⟨i,fun ne => ne rfl⟩) x y hx hy
    intro j hj
    have e : j = i := Classical.byContradiction hj
    exact e.symm ▸ eq
  · rintro h B ⟨i,hi⟩
    exact (block_iff m B).mpr (fun x y hx hy a => h i x y hx hy (a i hi))

def Only (i : I) (x y : I → V) := ∀ j, j ≠ i → x j = y j

def Local (m : Menu (I → V)) (i : I) := Strict m (Only i) (fun x => x i)

-- xy takes y's value at i in x's context, and yx takes x's value in y's.
theorem reversal {m : Menu (I → V)} {i : I} (h : Local m i)
    {x y xy yx : I → V} (hx : m.keep x) (hy : m.keep y) (ne : x i ≠ y i)
    (f : m.feasible xy) (g : m.feasible yx)
    (a : Only i x xy) (b : Only i y yx) (c : xy i = y i) (d : yx i = x i) :
    m.rank xy < m.rank x ∧ m.rank yx < m.rank y :=
  ⟨h x xy hx f a (fun e => ne (e.trans c)),h y yx hy g b (fun e => ne (e.trans d).symm)⟩

-- Substitution among completed results is stronger than feasibility.
def Replaceable (m : Menu (I → V)) (i : I) :=
  ∀ x y, m.keep x → m.keep y → ∃ z, m.keep z ∧ Only i x z ∧ z i = y i

theorem independent_iff (m : Menu (I → V)) (i : I) (rep : Replaceable m i) :
    Local m i ↔ ∀ x y, m.keep x → m.keep y → x i = y i := by
  have crit := strict_iff m (same := Only i)
    (fun _ _ e j hj => (e j hj).symm) (fun x => x i)
  constructor
  · intro h x y hx hy
    obtain ⟨z,hz,e,eq⟩ := rep x y hx hy
    exact (crit.mp h x z hx hz e).trans eq
  · exact fun h => crit.mpr (fun x y hx hy _ => h x y hx hy)

-- Every proposal is feasible. A fixed standard, independent of the winner,
-- rewards meeting one condition. Both ranks may be realized.
noncomputable def reward (ok : X → Prop) : Menu X := by
  classical
  exact threshold (fun _ => True) (fun x => if ok x then 1 else 0) 1

theorem rewarded (ok : X → Prop) (x : X) : (reward ok).keep x ↔ ok x := by
  simp [reward, threshold]
  by_cases h : ok x <;> simp [h]

theorem top_reward (ok : X → Prop) (w : X) (hw : ok w) (x : X) :
    (reward ok).keep x ↔ ∀ y, (reward ok).rank y ≤ (reward ok).rank x := by
  rw [rewarded]
  constructor
  · intro h y
    simp [reward,threshold,h]
    split <;> decide
  · intro h
    exact (rewarded ok x).mp ((reward ok).upper w x
      ((rewarded ok w).mpr hw) trivial (h w))

-- A law and a state that fit each other. The same comparison on all pairs.
noncomputable def fit (V : Type) : Menu (Bool → V) :=
  reward (fun x => x false = x true)

theorem fit_proper (V : Type) : ∀ B, (∃ i, ¬ B i) → Block (fit V) B := by
  apply (proper_iff _).mpr
  intro i x y hx hy e
  have a : x false = x true := (rewarded _ _).mp hx
  have b : y false = y true := (rewarded _ _).mp hy
  funext j
  cases i <;> cases j <;> simp_all

theorem fit_open (a b : V) (ne : a ≠ b) :
    ∃ x y, (fit V).keep x ∧ (fit V).keep y ∧ x false ≠ y false ∧
      (fit V).feasible (fun i => if i then a else b) ∧
      ¬ (fit V).keep (fun i => if i then a else b) :=
  ⟨fun _ => a,fun _ => b,(rewarded _ _).mpr rfl,(rewarded _ _).mpr rfl,
    ne,trivial,fun h => ne ((rewarded _ _).mp h).symm⟩

-- Which facts can be used as reasons? R i j permits using j for i.
def Reasons (m : Menu (I → V)) (R : I → I → Prop) :=
  ∀ i, Strict m (Agree (R i)) (fun x => x i)

def Supported (R : I → I → Prop) (D : I → Prop) :=
  ∀ i, D i → ∃ j, R i j ∧ D j

theorem changes {m : Menu (I → V)} {R : I → I → Prop}
    (h : Reasons m R) {x y} (hx : m.keep x) (hy : m.keep y) :
    Supported R (fun i => x i ≠ y i) := by
  intro i ne
  apply Classical.byContradiction
  intro no
  apply ne
  apply (strict_iff m (flipAgree (R i)) (fun z => z i)).mp (h i) x y hx hy
  exact fun j e => Classical.byContradiction (fun diff => no ⟨j,e,diff⟩)

-- Child i can be on when a permitted input in D is on. A single
-- comparison rewards simultaneous satisfaction of all biconditionals.
def Consistent (R : I → I → Prop) (D : I → Prop) (x : I → Prop) :=
  ∀ i, x i ↔ D i ∧ ∃ j, R i j ∧ D j ∧ x j

theorem supported_model {R : I → I → Prop} {D : I → Prop} (h : Supported R D) :
    let m := reward (Consistent R D)
    Reasons m R ∧ m.keep (fun _ => False) ∧ m.keep D := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro i
    apply (strict_iff _ (flipAgree (R i)) (fun z => z i)).mpr
    intro x y hx hy eq
    have a := (rewarded (Consistent R D) x).mp hx i
    have b := (rewarded (Consistent R D) y).mp hy i
    apply propext
    constructor
    · intro p
      obtain ⟨di,j,e,dj,v⟩ := a.mp p
      exact b.mpr ⟨di,j,e,dj,(eq j e).mp v⟩
    · intro p
      obtain ⟨di,j,e,dj,v⟩ := b.mp p
      exact a.mpr ⟨di,j,e,dj,(eq j e).mpr v⟩
  · apply (rewarded _ _).mpr
    exact fun _ => ⟨False.elim,fun ⟨_,_,_,_,v⟩ => v⟩
  · apply (rewarded _ _).mpr
    intro i
    refine ⟨fun di => ?_,fun c => c.1⟩
    obtain ⟨j,e,dj⟩ := h i di
    exact ⟨di,j,e,dj,dj⟩

-- Can the choice t be predicted from the retained coordinates C under
-- *every* common ranking satisfying the stated restrictions on reasons?
theorem fixes_iff (R : I → I → Prop) (C : I → Prop) (t : I) :
    (∀ m : Menu (I → Prop), Reasons m R → Settled m (Agree C) (fun x => x t)) ↔
    ∀ D, Supported R D → D t → ∃ i, C i ∧ D i := by
  constructor
  · intro all D h dt
    apply Classical.byContradiction
    intro no
    obtain ⟨law,off,onD⟩ := supported_model h
    have a : Agree C (fun _ => False) D :=
      fun i ci => propext ⟨False.elim,fun di => no ⟨i,ci,di⟩⟩
    exact (all _ law _ _ off onD a).mpr dt
  · intro hit m law x y hx hy a
    apply Classical.byContradiction
    intro ne
    obtain ⟨i,c,d⟩ := hit _ (changes law hx hy) ne
    exact d (a i c)

-- No choice of ranks can produce a contrast from well-founded dependence.
theorem well_founded {R : I → I → Prop} (wf : WellFounded (fun j i => R i j))
    {m : Menu (I → V)} (law : Reasons m R) {x y} (hx : m.keep x) (hy : m.keep y) :
    x = y := by
  funext i
  apply wf.induction (C := fun k => x k = y k) i
  intro k ih
  exact (strict_iff m (flipAgree (R k)) (fun z => z k)).mp (law k) x y hx hy
    (fun j r => ih j r)

-- Maximizing the same local objective across two contexts leaves a tie
-- on the two values if each alternative is locally available to the other.
theorem fixed_local {u : V → Nat} {a b : V} {p q : V → Prop}
    (ha : (best p u).keep a) (hb : (best q u).keep b) (pb : p b) (qa : q a) :
    u a = u b := Nat.le_antisymm (hb.2 a qa) (ha.2 b pb)

#print axioms strict_iff
#print axioms unconditional
#print axioms flipAgree
#print axioms block_iff
#print axioms proper_iff
#print axioms reversal
#print axioms independent_iff
#print axioms rewarded
#print axioms top_reward
#print axioms fit_proper
#print axioms fit_open
#print axioms changes
#print axioms supported_model
#print axioms fixes_iff
#print axioms well_founded
#print axioms fixed_local
end Contrast
