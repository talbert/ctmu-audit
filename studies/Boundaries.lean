/-
Phase 25. E a b means a directly contributes to b. A role can have
many occurrences. Follow actual edges to test for a causal return.
-/
namespace Boundaries
variable {X Y : Type}

inductive Path (E : X → X → Prop) (a : X) : X → Prop where
  | edge {b} : E a b → Path E a b
  | more {b c} : Path E a b → E b c → Path E a c

theorem join {E : X → X → Prop} {a b c : X}
    (p : Path E a b) (q : Path E b c) : Path E a c := by
  induction q with
  | edge e => exact .more p e
  | more _ e ih => exact .more ih e

-- A single operative rule reaches everything, including its suppliers.
-- A zero-length path is allowed only on the outward leg.
theorem active_return {D : Y → Y → Prop} {r : Y}
    (reach : ∀ z, z = r ∨ Path D r z) :
    Path D r r ↔ ∃ z, D z r := by
  constructor
  · intro p
    cases p with
    | edge e => exact ⟨_,e⟩
    | more _ e => exact ⟨_,e⟩
  · rintro ⟨z,e⟩
    rcases reach z with h | p
    · exact .edge (h ▸ e)
    · exact .more p e

-- Every incoming role dependency can be followed at each occurrence.
def Supplies (E : X → X → Prop) (D : Y → Y → Prop) (role : Y → X) :=
  ∀ a y, E a (role y) → ∃ z, role z = a ∧ D z y

-- Layers order dependence and need not be physical times.
def Layer (E : X → X → Prop) (a b : X × Int) :=
  E a.1 b.1 ∧ a.2 = b.2 + 1

theorem supplies_layer (E : X → X → Prop) :
    Supplies E (Layer E) Prod.fst :=
  fun a y e => ⟨(a,y.2+1),rfl,e,rfl⟩

theorem no_start {E : X → X → Prop} (each : ∀ b, ∃ a, E a b) (y : X × Int) :
    ∃ z, Layer E z y := by
  obtain ⟨a,e⟩ := each y.1
  exact ⟨(a,y.2+1), e,rfl⟩

theorem depth {E : X → X → Prop} {a b : X × Int} (p : Path (Layer E) a b) :
    b.2 < a.2 := by
  induction p with
  | edge e => have h := e.2; omega
  | more _ e ih => have h := e.2; omega

theorem no_return (E : X → X → Prop) (a : X × Int) : ¬ Path (Layer E) a a :=
  fun p => Int.lt_irrefl _ (depth p)

-- Questions see arbitrary role properties, not occurrence identifiers.
-- 'somewhere' allows the same question to be asked across the entire domain.
inductive Test (X : Type) where
  | atom : (X → Prop) → Test X
  | neg : Test X → Test X
  | both : Test X → Test X → Test X
  | cause : Test X → Test X
  | effect : Test X → Test X
  | somewhere : Test X → Test X

def holds (D : Y → Y → Prop) (role : Y → X) : Test X → Y → Prop
  | .atom p, y => p (role y)
  | .neg f, y => ¬ holds D role f y
  | .both f g, y => holds D role f y ∧ holds D role g y
  | .cause f, y => ∃ z, D z y ∧ holds D role f z
  | .effect f, y => ∃ z, D y z ∧ holds D role f z
  | .somewhere f, _ => ∃ z, holds D role f z

theorem same_tests (E : X → X → Prop) (t : Test X) (y : X × Int) :
    holds (Layer E) Prod.fst t y ↔ holds E id t y.1 := by
  induction t generalizing y with
  | atom p => exact Iff.rfl
  | neg f ih => exact not_congr (ih y)
  | both f g hf hg => exact and_congr (hf y) (hg y)
  | cause f ih =>
    constructor
    · rintro ⟨z,e,h⟩
      exact ⟨z.1,e.1,(ih z).mp h⟩
    · rintro ⟨z,e,h⟩
      exact ⟨(z,y.2+1),⟨e,rfl⟩,(ih _).mpr h⟩
  | effect f ih =>
    constructor
    · rintro ⟨z,e,h⟩
      exact ⟨z.1,e.1,(ih z).mp h⟩
    · rintro ⟨z,e,h⟩
      exact ⟨(z,y.2-1),⟨e,(Int.sub_add_cancel _ _).symm⟩,(ih _).mpr h⟩
  | somewhere f ih =>
    constructor
    · rintro ⟨z,h⟩
      exact ⟨z.1,(ih z).mp h⟩
    · rintro ⟨z,h⟩
      exact ⟨(z,0),(ih _).mpr h⟩

-- Follow the role path backwards from a specified occurrence of its end.
theorem lift_path {E : X → X → Prop} {D : Y → Y → Prop} {role : Y → X}
    (sup : Supplies E D role) {a b : X} (p : Path E a b)
    (y : Y) (hy : role y = b) : ∃ z, role z = a ∧ Path D z y := by
  induction p generalizing y with
  | edge e =>
    obtain ⟨z,h,d⟩ := sup a y (hy.symm ▸ e)
    exact ⟨z,h,.edge d⟩
  | @more b c _ e ih =>
    obtain ⟨w,h,d⟩ := sup b y (hy.symm ▸ e)
    obtain ⟨z,hz,path⟩ := ih w h
    exact ⟨z,hz,.more path d⟩

-- Remove a carrier. Bypass it by following its predecessor.
theorem finite_return (D : Y → Y → Prop) (s : List Y)
    (used : ∃ y, y ∈ s) (prev : ∀ y, y ∈ s → ∃ z, z ∈ s ∧ Path D z y) :
    ∃ y, y ∈ s ∧ Path D y y := by
  induction s with
  | nil =>
    obtain ⟨y,h⟩ := used
    exact (List.not_mem_nil _ h).elim
  | cons a tail ih =>
    obtain ⟨z,hz,p⟩ := prev a (List.mem_cons_self ..)
    rcases List.mem_cons.mp hz with eq | hz
    · exact ⟨a,List.mem_cons_self ..,eq ▸ p⟩
    have smaller : ∀ y, y ∈ tail → ∃ w, w ∈ tail ∧ Path D w y := by
      intro y hy
      obtain ⟨w,hw,q⟩ := prev y (List.mem_cons_of_mem a hy)
      rcases List.mem_cons.mp hw with eq | hw
      · exact ⟨z,hz,join p (eq ▸ q)⟩
      · exact ⟨w,hw,q⟩
    obtain ⟨y,hy,q⟩ := ih ⟨z,hz⟩ smaller
    exact ⟨y,List.mem_cons_of_mem a hy,q⟩

-- Only one recurrent role needs a nonempty finite set of bearers.
theorem cycle_of_finite_role {E : X → X → Prop} {D : Y → Y → Prop} {role : Y → X}
    (sup : Supplies E D role) {a : X} (loop : Path E a a)
    (s : List Y) (exactly : ∀ y, y ∈ s ↔ role y = a) (used : ∃ y, role y = a) :
    ∃ y, role y = a ∧ Path D y y := by
  obtain ⟨y,h⟩ := used
  have prev : ∀ w, w ∈ s → ∃ z, z ∈ s ∧ Path D z w := by
    intro w hw
    obtain ⟨z,hz,p⟩ := lift_path sup loop w ((exactly w).mp hw)
    exact ⟨z,(exactly z).mpr hz,p⟩
  obtain ⟨z,hz,p⟩ := finite_return D s ⟨y,(exactly y).mpr h⟩ prev
  exact ⟨z,(exactly z).mp hz,p⟩

-- Active local updates. 'step' takes the next deeper layer as input.
def Fits (step : X → X) (h : Nat → X) := ∀ n, h n = step (h (n+1))

theorem unique_of_reset (step : X → X) (v : X)
    (reset : ∀ x, step (step (step x)) = v) {h : Nat → X} (fits : Fits step h) :
    ∀ n, h n = v := by
  intro n
  rw [fits n, fits (n+1), fits (n+1+1),reset]

-- The law bit selects copying or inverting the source state.
-- The next law is off exactly when law and state are both on.
def update (p : Bool × Bool) : Bool × Bool := (!(p.1 && p.2), p.1 == p.2)

theorem stable_iff (h : Nat → Bool × Bool) :
    Fits update h ↔ ∀ n, h n = (true,false) := by
  constructor
  · exact unique_of_reset update (true,false) (by rintro ⟨l,s⟩; cases l <;> cases s <;> rfl)
  · intro e n
    rw [e n,e (n+1)]
    rfl

-- Keep only the causes of a present layer. True is the law role, false
-- the state role. Links mean one-bit sensitivity at the stable input.
abbrev Site := Bool × Nat

def link (a b : Site) := a.2 = b.2 + 1 ∧ (a.1 = false ∨ b.1 = false)

def outbit (b : Bool) (v : Bool × Bool) := if b then (update v).1 else (update v).2

-- At (true,false), flipping law alone gives (false,false), state alone
-- gives (true,true). Perturbations need not fit a whole history.
theorem sensitivity (a b : Site) :
    link a b ↔ a.2 = b.2 + 1 ∧
      outbit b.1 (!a.1, !a.1) ≠ outbit b.1 (true,false) := by
  rcases a with ⟨a,i⟩
  rcases b with ⟨b,j⟩
  cases a <;> cases b <;> simp [link, outbit, update]

theorem site_open :
    (∀ b, ∃ a, link a b) ∧ (∀ a, ¬ Path link a a) := by
  have drops : ∀ a b, Path link a b → b.2 < a.2 := by
    intro a b path
    induction path with
    | edge e => have h := e.1; omega
    | more _ e ih => have h := e.1; omega
  exact ⟨fun b => ⟨(false,b.2+1),rfl,.inl rfl⟩,
         fun a p => Nat.lt_irrefl _ (drops a a p)⟩

-- A test with no access to layer numbers. Look for a path of n effects
-- ending at a site that has no further effect inside the network.
def distance : Nat → Test Bool
  | 0 => .neg (.effect (.atom (fun _ => True)))
  | n+1 => .effect (distance n)

theorem distance_exact (n : Nat) (x : Site) :
    holds link Prod.fst (distance n) x ↔ x.2 = n := by
  induction n generalizing x with
  | zero =>
    change (¬ ∃ y, link x y ∧ True) ↔ _
    constructor
    · intro none
      cases h : x.2 with
      | zero => rfl
      | succ k => exact (none ⟨(false,k),⟨h,.inr rfl⟩,trivial⟩).elim
    · rintro eq ⟨y,⟨h,_⟩,_⟩
      omega
  | succ n ih =>
    constructor
    · rintro ⟨y,⟨h,_⟩,hy⟩
      exact h.trans (congrArg Nat.succ ((ih y).mp hy))
    · intro h
      exact ⟨(false,n),⟨h,.inr rfl⟩,(ih _).mpr rfl⟩

theorem identifiable (x : Site) :
    ∃ t : Test Bool, ∀ y : Site, holds link Prod.fst t y ↔ y = x := by
  refine ⟨.both (.atom (fun r => r = x.1)) (distance x.2), ?_⟩
  intro y
  change (y.1 = x.1 ∧ holds link Prod.fst (distance x.2) y) ↔ _
  rw [distance_exact]
  exact ⟨fun h => Prod.ext h.1 h.2, fun h => h ▸ ⟨rfl,rfl⟩⟩

#print axioms join
#print axioms active_return
#print axioms supplies_layer
#print axioms no_start
#print axioms depth
#print axioms no_return
#print axioms same_tests
#print axioms lift_path
#print axioms finite_return
#print axioms cycle_of_finite_role
#print axioms unique_of_reset
#print axioms stable_iff
#print axioms sensitivity
#print axioms site_open
#print axioms distance_exact
#print axioms identifiable
end Boundaries
