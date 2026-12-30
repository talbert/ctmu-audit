/-
  Phase 11. A reconstruction of selection with feedback.
  A context can encode a law, a domain of feasible histories, and a utility
  rule. Best compares scores only within one context. A history
  returns one entire context. The ambient types and this return operation
  are fixed inputs to the reconstruction. Iteration is a mathematical
  test. It need not represent an unfolding physical or metaphysical time.
-/
namespace CTMU.Telic

structure Problem (C H : Type) where
  feasible : C → H → Prop
  score : C → H → Nat
  regenerate : H → C

variable {C H : Type} {n m : Nat}

namespace Problem
variable (p : Problem C H)

def Best (c : C) (h : H) :=
  p.feasible c h ∧ ∀ k, p.feasible c k → p.score c k ≤ p.score c h

def Equilibrium (c : C) (h : H) := p.Best c h ∧ p.regenerate h = c

def Responds (pick : C → H) := ∀ c, p.Best c (pick c)
def step (pick : C → H) (c : C) := p.regenerate (pick c)

def UniqueBest := ∀ c h k, p.Best c h → p.Best c k → h = k

-- Histories may tie if they return the same context.
def SameReturn := ∀ c h k, p.Best c h → p.Best c k → p.regenerate h = p.regenerate k

def UniqueContext :=
  ∃ c h, p.Equilibrium c h ∧ ∀ d k, p.Equilibrium d k → d = c

def UniquePair :=
  ∃ c h, p.Equilibrium c h ∧ ∀ d k, p.Equilibrium d k → d = c ∧ k = h

theorem uniqueBest_sameReturn (uniq : p.UniqueBest) : p.SameReturn :=
  fun c h k hh hk => congrArg p.regenerate (uniq c h k hh hk)

theorem uniquePair_iff (uniq : p.UniqueBest) : p.UniquePair ↔ p.UniqueContext := by
  constructor
  · rintro ⟨c, h, eq, only⟩
    exact ⟨c, h, eq, fun d k e => (only d k e).1⟩
  · rintro ⟨c, h, eq, only⟩
    refine ⟨c, h, eq, ?_⟩
    intro d k e
    have same := only d k e
    subst d
    exact ⟨rfl, uniq c k h e.1 eq.1⟩

-- A separate test used in the finite search. A law updates a history
-- inside its current context. The maximizing comparison still ranges
-- over the whole feasible menu, including histories the law moves.
def LawEquilibrium (law : C → H → H) (c : C) (h : H) :=
  p.Equilibrium c h ∧ law c h = h

def NonWorsening (law : C → H → H) :=
  ∀ c h, p.feasible c h →
    p.feasible c (law c h) ∧ p.score c h ≤ p.score c (law c h)

theorem law_equilibrium_iff {law : C → H → H} (improve : p.NonWorsening law)
    (uniq : p.UniqueBest) (c : C) (h : H) :
    p.LawEquilibrium law c h ↔ p.Equilibrium c h := by
  refine ⟨And.left, ?_⟩
  intro eq
  obtain ⟨feas, gain⟩ := improve c h eq.1.1
  have next : p.Best c (law c h) :=
    ⟨feas, fun k fk => Nat.le_trans (eq.1.2 k fk) gain⟩
  exact ⟨eq, uniq c _ _ next eq.1⟩

variable {pick : C → H}

theorem selected_eq (response : p.Responds pick) (c : C) :
    p.Equilibrium c (pick c) ↔ p.step pick c = c :=
  ⟨And.right, fun fixed => ⟨response c, fixed⟩⟩

theorem equilibrium_context_iff (response : p.Responds pick) (ties : p.SameReturn) (c : C) :
    (∃ h, p.Equilibrium c h) ↔ p.step pick c = c := by
  constructor
  · rintro ⟨h, best, eq⟩
    exact (ties c _ h (response c) best).trans eq
  · exact fun eq => ⟨_, (p.selected_eq response c).mpr eq⟩

-- Conditional optimization is available without a preselected history
-- whenever feasible sets are inhabited and their natural scores bounded.
theorem local_best (c : C) (inhabited : ∃ h, p.feasible c h)
    (bound : Nat) (bounded : ∀ h, p.feasible c h → p.score c h ≤ bound) :
    ∃ h, p.Best c h := by
  induction bound with
  | zero =>
    obtain ⟨h, ok⟩ := inhabited
    exact ⟨h, ok, fun k fk => Nat.le_trans (bounded k fk) (Nat.zero_le _)⟩
  | succ b ih =>
    by_cases reached : ∃ h, p.feasible c h ∧ p.score c h = b + 1
    · obtain ⟨h, ok, high⟩ := reached
      exact ⟨h, ok, fun k fk => Nat.le_trans (bounded k fk) (by omega)⟩
    · apply ih
      intro k fk
      have ne : p.score c k ≠ b + 1 := fun e => reached ⟨k, fk, e⟩
      have := bounded k fk
      omega

end Problem

def Ordered (f : Fin (n+1) → Fin (m+1)) := ∀ i j, i ≤ j → f i ≤ f j
def low (n : Nat) : Fin (n+1) := ⟨0, by omega⟩
def high (n : Nat) : Fin (n+1) := ⟨n, by omega⟩

def run (f : C → C) (x : C) : Nat → C
  | 0 => x
  | t + 1 => f (run f x t)

theorem run_fixed {f : C → C} {x : C} (fixed : f x = x) (t : Nat) : run f x t = x := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, ih, fixed]

theorem run_ordered {f : Fin (n+1) → Fin (n+1)} (ord : Ordered f) (t : Nat) :
    Ordered (fun x => run f x t) := by
  intro x y xy
  induction t with
  | zero => exact xy
  | succ t ih => exact ord _ _ ih

-- A nonstationary trajectory moves in one direction. After t steps it
-- has either gained at least t ranks or lost at least t ranks.
theorem run_stops {f : Fin (n+1) → Fin (n+1)} (ord : Ordered f) (x : Fin (n+1)) :
    f (run f x n) = run f x n := by
  have progress : ∀ t, f (run f x t) = run f x t ∨
      (t ≤ (run f x t).val ∧ run f x t ≤ f (run f x t)) ∨
      ((run f x t).val + t ≤ n ∧ f (run f x t) ≤ run f x t) := by
    intro t
    induction t with
    | zero => rw [run]; omega
    | succ t ih =>
      rw [run]
      by_cases same : f (run f x t) = run f x t
      · rw [same]
        exact Or.inl same
      · rcases ih with e | ⟨_, up⟩ | ⟨_, down⟩
        · contradiction
        · have := ord _ _ up
          omega
        · have := ord _ _ down
          omega
  have := progress n
  omega

namespace Problem
variable (p : Problem (Fin (n+1)) H) {pick : Fin (n+1) → H}

theorem equilibrium_after (response : p.Responds pick) (ord : Ordered (p.step pick))
    (x : Fin (n+1)) : p.Equilibrium (run (p.step pick) x n) (pick (run (p.step pick) x n)) :=
  (p.selected_eq response _).mpr (run_stops ord x)

-- Meeting of the extremal runs is a finite test, under the stated
-- conditions, for uniqueness across all maximizing histories.
theorem uniqueContext_iff_meet (response : p.Responds pick) (ties : p.SameReturn)
    (ord : Ordered (p.step pick)) :
    p.UniqueContext ↔ run (p.step pick) (low n) n = run (p.step pick) (high n) n := by
  constructor
  · rintro ⟨c, h, _, only⟩
    exact (only _ _ (p.equilibrium_after response ord (low n))).trans
      (only _ _ (p.equilibrium_after response ord (high n))).symm
  · intro meet
    refine ⟨_, _, p.equilibrium_after response ord (low n), ?_⟩
    intro c h eq
    have fixed := (p.equilibrium_context_iff response ties c).mp ⟨h, eq⟩
    have lo := run_ordered ord n (low n) c (by change 0 ≤ c.val; omega)
    have hi := run_ordered ord n c (high n) (by change c.val ≤ n; omega)
    dsimp only at lo hi
    rw [run_fixed fixed n] at lo hi
    omega

variable (q : Problem (Fin (n+1)) (Fin (m+1)))

-- If a high history is feasible at a low context and a low history at
-- a high context, both must be available at both contexts.
def CrossingFeasible :=
  ∀ c d h k, c ≤ d → k ≤ h → q.feasible c h → q.feasible d k →
    q.feasible c k ∧ q.feasible d h

-- The advantage of the higher history does not shrink as context rises.
-- This extra sufficient condition compares score gaps across contexts.
-- Independent rescaling of the rows may change whether it holds.
def IncreasingDifferences :=
  ∀ c d h k, c ≤ d → k ≤ h → q.feasible c h → q.feasible d k →
    q.score c h + q.score d k ≤ q.score c k + q.score d h

-- Under these comparisons a descending pair of optima can be swapped
-- without changing either optimum score.
theorem swap_best (cross : q.CrossingFeasible) (inc : q.IncreasingDifferences)
    {c d : Fin (n+1)} {h k : Fin (m+1)} (cd : c ≤ d) (kh : k ≤ h)
    (hc : q.Best c h) (hd : q.Best d k) : q.Best c k ∧ q.Best d h := by
  obtain ⟨fc, fd⟩ := cross c d _ _ cd kh hc.1 hd.1
  have gain := inc c d _ _ cd kh hc.1 hd.1
  have cBest := hc.2 k fc
  have dBest := hd.2 h fd
  exact ⟨⟨fc, fun i fi => Nat.le_trans (hc.2 i fi) (by omega)⟩,
         ⟨fd, fun i fi => Nat.le_trans (hd.2 i fi) (by omega)⟩⟩

theorem ordered_step {choose : Fin (n+1) → Fin (m+1)} (response : q.Responds choose)
    (uniq : q.UniqueBest) (cross : q.CrossingFeasible) (inc : q.IncreasingDifferences)
    (regen : Ordered q.regenerate) : Ordered (q.step choose) := by
  intro c d cd
  apply regen
  by_cases ascending : choose c ≤ choose d
  · exact ascending
  have desc : choose d ≤ choose c := by omega
  have tie := (q.swap_best cross inc cd desc (response c) (response d)).1
  have := uniq c _ _ (response c) tie
  omega

-- A finite list of scores always has an upper bound.
theorem finite_bound (f : Fin (m+1) → Nat) : ∃ b, ∀ h, f h ≤ b := by
  induction m with
  | zero =>
    refine ⟨f 0, ?_⟩
    intro h
    have eq : h = 0 := by omega
    rw [eq]
    exact Nat.le_refl _
  | succ m ih =>
    obtain ⟨b, ub⟩ := ih (fun i => f i.succ)
    refine ⟨b + f 0, ?_⟩
    intro h
    cases h using Fin.cases with
    | zero => omega
    | succ i =>
      have fi : f i.succ ≤ b := ub i
      omega

-- To handle ties without assuming SameReturn, use two selectors. When
-- upper is true choose the greatest maximizer, otherwise the least.
def Extreme (upper : Bool) (select : Fin (n+1) → Fin (m+1)) :=
  q.Responds select ∧ ∀ c h, q.Best c h →
    if upper then h ≤ select c else select c ≤ h

theorem extreme_exists (inhabited : ∀ c, ∃ h, q.feasible c h) (upper : Bool) :
    ∃ select, q.Extreme upper select := by
  let aux : Problem (Fin (n+1)) (Fin (m+1)) :=
    ⟨q.Best, fun _ h => if upper then h.val else m - h.val, q.regenerate⟩
  have opt : ∀ c, ∃ h, aux.Best c h := by
    intro c
    obtain ⟨b, ub⟩ := finite_bound (q.score c)
    have best := q.local_best c (inhabited c) b (fun h _ => ub h)
    apply aux.local_best c best m
    intro h _
    simp only [aux]
    split <;> omega
  let select := fun c => Classical.choose (opt c)
  have ok : ∀ c, aux.Best c (select c) := fun c => Classical.choose_spec (opt c)
  refine ⟨select, fun c => (ok c).1, ?_⟩
  intro c h bh
  have rank := (ok c).2 h bh
  cases upper <;> simp [aux] at rank ⊢ <;> omega

variable {lower upper : Fin (n+1) → Fin (m+1)}

theorem lower_bound (cross : q.CrossingFeasible) (inc : q.IncreasingDifferences)
    (lo : q.Extreme false lower) {c d : Fin (n+1)} {h : Fin (m+1)}
    (cd : c ≤ d) (best : q.Best d h) : lower c ≤ h := by
  by_cases ascending : lower c ≤ h
  · exact ascending
  exact lo.2 c h (q.swap_best cross inc cd (by omega) (lo.1 c) best).1

theorem upper_bound (cross : q.CrossingFeasible) (inc : q.IncreasingDifferences)
    (hi : q.Extreme true upper) {c d : Fin (n+1)} {h : Fin (m+1)}
    (cd : c ≤ d) (best : q.Best c h) : h ≤ upper d := by
  by_cases ascending : h ≤ upper d
  · exact ascending
  exact hi.2 d h (q.swap_best cross inc cd (by omega) best (hi.1 d)).2

-- Positive result from comparisons on the input tables. These premises
-- require neither a particular selector nor uniqueness of any optimum.
theorem equilibrium_exists (inhabited : ∀ c, ∃ h, q.feasible c h)
    (cross : q.CrossingFeasible) (inc : q.IncreasingDifferences)
    (regen : Ordered q.regenerate) : ∃ c h, q.Equilibrium c h := by
  obtain ⟨lower, lo⟩ := q.extreme_exists inhabited false
  have ord : Ordered (q.step lower) :=
    fun _ d cd => regen _ _ (q.lower_bound cross inc lo cd (lo.1 d))
  exact ⟨_, _, q.equilibrium_after lo.1 ord (low n)⟩

-- The two extreme trajectories bound ALL equilibria, even when tied
-- histories return different contexts. Agreement tests unique context.
theorem uniqueContext_iff_extremes (cross : q.CrossingFeasible) (inc : q.IncreasingDifferences)
    (regen : Ordered q.regenerate) (lo : q.Extreme false lower) (hi : q.Extreme true upper) :
    q.UniqueContext ↔ run (q.step lower) (low n) n = run (q.step upper) (high n) n := by
  have ordL : Ordered (q.step lower) :=
    fun _ d cd => regen _ _ (q.lower_bound cross inc lo cd (lo.1 d))
  have ordH : Ordered (q.step upper) :=
    fun c _ cd => regen _ _ (q.upper_bound cross inc hi cd (hi.1 c))
  have left := q.equilibrium_after lo.1 ordL (low n)
  have right := q.equilibrium_after hi.1 ordH (high n)
  constructor
  · rintro ⟨_, _, _, only⟩
    exact (only _ _ left).trans (only _ _ right).symm
  · intro meet
    refine ⟨_, _, left, ?_⟩
    intro c h eq
    have bounds : ∀ t, run (q.step lower) (low n) t ≤ c ∧
        c ≤ run (q.step upper) (high n) t := by
      intro t
      induction t with
      | zero =>
        change 0 ≤ c.val ∧ c.val ≤ n
        omega
      | succ t ih =>
        have le := regen _ _ (q.lower_bound cross inc lo ih.1 eq.1)
        have ge := regen _ _ (q.upper_bound cross inc hi ih.2 eq.1)
        rw [eq.2] at le ge
        exact ⟨le, ge⟩
    have := bounds n
    omega

end Problem

namespace Examples

-- Even with all histories feasible and identity regeneration, conditional
-- optimization can implement every endomap. Thus determinism alone puts
-- no restriction on the fixed points of the induced map.
def target [DecidableEq C] (f : C → C) : Problem C C :=
  ⟨fun _ _ => True, fun c h => if h = f c then 1 else 0, id⟩

variable [DecidableEq C] (f : C → C)

theorem target_best (c h : C) : (target f).Best c h ↔ h = f c := by
  constructor
  · intro best
    have test := best.2 (f c) trivial
    by_cases eq : h = f c
    · exact eq
    · simp [target, eq] at test
  · rintro rfl
    refine ⟨trivial, ?_⟩
    intro k _
    by_cases eq : k = f c <;> simp [target, eq]

theorem realizes_any_map :
    (target f).Responds f ∧ (target f).UniqueBest ∧ (target f).step f = f := by
  refine ⟨fun c => (target_best f c _).mpr rfl, ?_, rfl⟩
  intro c h k hh hk
  exact ((target_best f c h).mp hh).trans ((target_best f c k).mp hk).symm

theorem target_eq (c h : C) : (target f).Equilibrium c h ↔ h = f c ∧ f c = c := by
  unfold Problem.Equilibrium
  rw [target_best]
  change h = f c ∧ h = c ↔ _
  exact ⟨fun ⟨e, a⟩ => ⟨e, e.symm.trans a⟩, fun ⟨e, a⟩ => ⟨e, e.trans a⟩⟩

theorem no_equilibrium :
    (target Bool.not).UniqueBest ∧ ¬ ∃ c h, (target Bool.not).Equilibrium c h := by
  refine ⟨(realizes_any_map _).2.1, ?_⟩
  rintro ⟨c, h, eq⟩
  have same := ((target_eq _ c h).mp eq).2
  cases c <;> contradiction

-- The identity preserves order on two contexts, but each context is fixed.
theorem two_equilibria :
    (target (id : Fin 2 → Fin 2)).UniqueBest ∧ Ordered (target (id : Fin 2 → Fin 2) |>.step id) ∧
    (target (id : Fin 2 → Fin 2)).Equilibrium 0 0 ∧
    (target (id : Fin 2 → Fin 2)).Equilibrium 1 1 ∧
    ¬ (target (id : Fin 2 → Fin 2)).UniqueContext := by
  have a := (target_eq (id : Fin 2 → Fin 2) 0 0).mpr ⟨rfl, rfl⟩
  have b := (target_eq (id : Fin 2 → Fin 2) 1 1).mpr ⟨rfl, rfl⟩
  refine ⟨(realizes_any_map _).2.1, fun _ _ h => h, a, b, ?_⟩
  rintro ⟨c, h, _, only⟩
  have absurd := (only _ _ a).trans (only _ _ b).symm
  contradiction

def flipTwo (c : Fin 3) : Fin 3 := if c = 0 then 0 else if c = 1 then 2 else 1

-- Uniqueness alone does not ensure convergence from every starting point.
theorem unique_with_cycle :
    (target flipTwo).UniqueBest ∧ (target flipTwo).UniquePair ∧
    (target flipTwo).step flipTwo 1 = 2 ∧ (target flipTwo).step flipTwo 2 = 1 := by
  refine ⟨(realizes_any_map _).2.1, ?_, rfl, rfl⟩
  refine ⟨0, 0, (target_eq flipTwo 0 0).mpr ⟨rfl, rfl⟩, ?_⟩
  intro d k eq
  obtain ⟨best, fixed⟩ := (target_eq _ _ _).mp eq
  have zero : d = 0 := by
    unfold flipTwo at fixed
    split at fixed
    · assumption
    · split at fixed <;> omega
  exact ⟨zero, best.trans (fixed.trans zero)⟩

def tied : Problem Bool Bool := ⟨fun _ _ => True, fun _ _ => 0, id⟩

-- A tie-breaker can miss equilibria or display only one of two contexts.
theorem ties_hide_equilibria :
    tied.Equilibrium false false ∧ tied.Equilibrium true true ∧
    tied.Responds Bool.not ∧ (∀ c, tied.step Bool.not c ≠ c) ∧
    tied.Responds (fun _ => false) ∧ (∀ c, tied.step (fun _ => false) c = c ↔ c = false) := by
  have best : ∀ c h, tied.Best c h := fun _ _ => ⟨trivial, fun _ _ => Nat.le_refl _⟩
  refine ⟨⟨best _ _, rfl⟩, ⟨best _ _, rfl⟩, fun _ => best _ _, ?_, fun _ => best _ _, ?_⟩
  · intro c
    cases c <;> decide
  · exact fun _ => eq_comm

-- Conversely, histories may be tied without obscuring context uniqueness.
def shared : Problem Bool Bool := ⟨fun _ _ => True, fun _ _ => 0, fun _ => false⟩

theorem unique_context_many_histories :
    shared.SameReturn ∧ shared.UniqueContext ∧ ¬ shared.UniquePair := by
  have eq : ∀ h, shared.Equilibrium false h :=
    fun _ => ⟨⟨trivial, fun _ _ => Nat.le_refl _⟩, rfl⟩
  refine ⟨fun _ _ _ _ _ => rfl, ⟨false, false, eq _, fun _ _ e => e.2.symm⟩, ?_⟩
  rintro ⟨c, h, _, only⟩
  have absurd := (only _ _ (eq false)).2.trans (only _ _ (eq true)).2.symm
  contradiction

end Examples

#print axioms Problem.uniqueBest_sameReturn
#print axioms Problem.uniquePair_iff
#print axioms Problem.law_equilibrium_iff
#print axioms Problem.selected_eq
#print axioms Problem.equilibrium_context_iff
#print axioms Problem.local_best
#print axioms run_fixed
#print axioms run_ordered
#print axioms run_stops
#print axioms Problem.equilibrium_after
#print axioms Problem.uniqueContext_iff_meet
#print axioms Problem.swap_best
#print axioms Problem.ordered_step
#print axioms Problem.finite_bound
#print axioms Problem.extreme_exists
#print axioms Problem.lower_bound
#print axioms Problem.upper_bound
#print axioms Problem.equilibrium_exists
#print axioms Problem.uniqueContext_iff_extremes
#print axioms Examples.target_best
#print axioms Examples.realizes_any_map
#print axioms Examples.target_eq
#print axioms Examples.no_equilibrium
#print axioms Examples.two_equilibria
#print axioms Examples.unique_with_cycle
#print axioms Examples.ties_hide_equilibria
#print axioms Examples.unique_context_many_histories

end CTMU.Telic
