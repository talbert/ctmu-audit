/-
Phase 26. A candidate can include a law and its content.
All filters are predicates. Existence of a filter does not implement it.
-/
namespace Enforcement

variable {X I V W : Type} (v : I → X → V) (G : X → Prop)

def Direct : Prop := ∃ a : I → V → Prop, ∀ x, G x ↔ ∀ i, a i (v i x)

def Compatible (x : X) := ∀ i, ∃ y, G y ∧ v i y = v i x

-- Accept at a site exactly the readings found in permitted proposals.
theorem exact_iff : Direct v G ↔ ∀ x, Compatible v G x → G x := by
  constructor
  · rintro ⟨a,h⟩ x seen
    apply (h x).mpr
    intro i
    obtain ⟨y,hy,e⟩ := seen i
    rw [← e]
    exact (h y).mp hy i
  · intro complete
    exact ⟨fun i u => ∃ y, G y ∧ v i y = u, fun x =>
      ⟨fun hx i => ⟨x,hx,rfl⟩, complete x⟩⟩

def Isolates (x : X) (i : I) := ∀ y, v i y = v i x → y = x

-- Universal filtering can use a different distinguishing site at each x.
theorem all_direct : (∀ g, Direct v g) ↔ ∀ x, ∃ i, Isolates v x i := by
  classical
  constructor
  · intro all x
    obtain ⟨a,h⟩ := all (fun y => y ≠ x)
    have missing : ∃ i, ¬ a i (v i x) := by
      apply Classical.byContradiction
      intro none
      exact (h x).mpr (fun i => Classical.byContradiction (fun hn => none ⟨i,hn⟩)) rfl
    obtain ⟨i,hi⟩ := missing
    refine ⟨i, fun y eq => Classical.byContradiction (fun ne => hi ?_)⟩
    rw [← eq]
    exact (h y).mp ne i
  · intro each g
    apply (exact_iff v g).mpr
    intro x seen
    obtain ⟨i,iso⟩ := each x
    obtain ⟨y,hy,eq⟩ := seen i
    exact (iso y eq) ▸ hy

-- A full product of binary alternatives with fixed visible coordinates.
def readBits {J : Type} (sees : I → J → Prop) (i : I) (x : J → Bool) :=
  fun j => sees i j ∧ x j = true

theorem coordinates {J : Type} (sees : I → J → Prop) :
    (∀ g, Direct (readBits sees) g) ↔ ∃ i, ∀ j, sees i j := by
  classical
  rw [all_direct]
  constructor
  · intro each
    obtain ⟨i,iso⟩ := each (fun _ => false)
    refine ⟨i, fun j => Classical.byContradiction (fun blind => ?_)⟩
    let y := fun k => decide (k = j)
    have same : readBits sees i y = readBits sees i (fun _ => false) := by
      funext k
      by_cases e : k = j
      · subst k
        simp [readBits,blind]
      · simp [readBits,y,e]
    have bad := congrFun (iso y same) j
    simp [y] at bad
  · rintro ⟨i,h⟩ x
    refine ⟨i, ?_⟩
    intro y eq
    funext j
    have atj := congrFun eq j
    cases ex : x j <;> cases ey : y j <;> simp_all [readBits]

-- A common certificate is quantified ONCE for a complete candidate.
def Shared (W : Type) : Prop :=
  ∃ a : I → W → V → Prop, ∀ x, G x ↔ ∃ w, ∀ i, a i w (v i x)

-- Each possible common record indexes one directly filterable part.
theorem cover_iff :
    Shared v G W ↔ ∃ f : W → X → Prop, (∀ w, Direct v (f w)) ∧
      ∀ x, G x ↔ ∃ w, f w x := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨fun w x => ∀ i, a i w (v i x),
      fun w => ⟨fun i => a i w, fun _ => Iff.rfl⟩,h⟩
  · rintro ⟨f,parts,h⟩
    let b := fun w => Classical.choose (parts w)
    have spec : ∀ w x, f w x ↔ ∀ i, b w i (v i x) :=
      fun w => Classical.choose_spec (parts w)
    refine ⟨fun i w => b w i, fun x => (h x).trans ?_⟩
    exact exists_congr (fun w => spec w x)

def Joint (x y : X) := ∀ i, v i x = v i y

-- With a certificate as rich as a complete candidate, precisely the
-- predicates determined by all the views together can be tested.
theorem shared_iff (site : I) :
    Shared v G X ↔ ∀ x y, Joint v x y → G x → G y := by
  constructor
  · rintro ⟨a,h⟩ x y same ok
    obtain ⟨w,pass⟩ := (h x).mp ok
    apply (h y).mpr
    exact ⟨w, fun i => (same i) ▸ pass i⟩
  · intro inv
    refine ⟨fun i w u => G w ∧ v i w = u, fun x => ⟨?_,?_⟩⟩
    · exact fun ok => ⟨x,fun i => ⟨ok,rfl⟩⟩
    · rintro ⟨w,h⟩
      exact inv w x (fun i => (h i).2) (h site).1

theorem all_shared (site : I) :
    (∀ g, Shared v g X) ↔ ∀ x y, Joint v x y → x = y := by
  constructor
  · exact fun all x y same =>
      (shared_iff v (fun z => x = z) site).mp (all _) x y same rfl
  · intro sep g
    exact (shared_iff v g site).mpr (fun x y same ok => sep x y same ▸ ok)

-- Local guesses (one per site) can be absorbed into the local filters.
theorem separate (a : I → W → V → Prop)
    (h : ∀ x, G x ↔ ∀ i, ∃ w, a i w (v i x)) : Direct v G :=
  ⟨fun i u => ∃ w, a i w u,h⟩

-- If independent producers agree even on forbidden inputs, a shared
-- certificate with those producers adds no expressive power.
theorem collapse (a : I → W → V → Prop) (make : I → V → W)
    (agree : ∀ x, ∃ w, ∀ i, make i (v i x) = w)
    (complete : ∀ x, G x → ∀ i, a i (make i (v i x)) (v i x))
    (sound : ∀ x w, (∀ i, a i w (v i x)) → G x) :
    Direct v G := by
  refine ⟨fun i u => a i (make i u) u, fun x => ⟨complete x,?_⟩⟩
  intro h
  obtain ⟨w,hw⟩ := agree x
  exact sound x w (fun i => (hw i) ▸ h i)

-- One designated site may instead broadcast a deterministic message.
def Broadcast (p : I) : Prop :=
  ∃ (send : V → V) (a : I → V → V → Prop),
    ∀ x, G x ↔ ∀ i, a i (send (v p x)) (v i x)

theorem broadcast_iff (p : I) :
    Broadcast v G p ↔ Direct (fun i x => (v p x,v i x)) G := by
  constructor
  · rintro ⟨send,a,h⟩
    exact ⟨fun i u => a i (send u.1) u.2,h⟩
  · rintro ⟨a,h⟩
    exact ⟨id,fun i u z => a i (u,z),h⟩

-- Two commitments to one fact. The two sites have separate inputs.
def report (i : Bool) (p : X × X) := if i then p.1 else p.2
def agreeOn (p : X × X) := p.1 = p.2

theorem no_direct_agreement {a b : X} (different : a ≠ b) :
    ¬ Direct report (@agreeOn X) := by
  intro d
  apply different
  apply (exact_iff report agreeOn).mp d (a,b)
  intro i
  cases i
  · exact ⟨(b,b),rfl,rfl⟩
  · exact ⟨(a,a),rfl,rfl⟩

-- A single common record for two separate tests needs room for
-- a different value for every admissible diagonal pair.
theorem record_size :
    Shared report (@agreeOn X) W ↔
      ∃ encode : X → W, ∀ a b, encode a = encode b → a = b := by
  constructor
  · rintro ⟨check,h⟩
    have yes : ∀ a : X, ∃ w, ∀ i, check i w (report i (a,a)) :=
      fun a => (h (a,a)).mp rfl
    let code := fun a => Classical.choose (yes a)
    have spec : ∀ a i, check i (code a) (report i (a,a)) :=
      fun a => Classical.choose_spec (yes a)
    refine ⟨code, fun a b same => ?_⟩
    apply (h (a,b)).mpr
    refine ⟨code a, ?_⟩
    intro i
    cases i
    · rw [same]
      exact spec b false
    · exact spec a true
  · rintro ⟨enc,inj⟩
    refine ⟨fun _ w u => enc u = w, ?_⟩
    rintro ⟨a,b⟩
    constructor
    · intro eq
      change a = b at eq
      subst b
      exact ⟨enc a, fun i => by cases i <;> rfl⟩
    · rintro ⟨w,hw⟩
      exact inj a b ((hw true).trans (hw false).symm)

-- A single sender need only see its own report, and either site can send.
theorem either_sends (p : Bool) : Broadcast report (@agreeOn X) p := by
  refine ⟨id, fun _ msg u => u = msg, ?_⟩
  rintro ⟨a,b⟩
  constructor
  · intro eq
    change a = b at eq
    subst b
    intro i
    cases i <;> cases p <;> rfl
  · intro ok
    exact (ok true).trans (ok false).symm

-- The general converse fails for arbitrary views. Each query asks
-- whether x equals its own index. None sees all three or more alternatives.
def point (i x : X) : Prop := x = i

theorem distributed (a b c : X) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) :
    (∀ g, Direct (@point X) g) ∧
      (∀ i : X, ∃ x y, x ≠ y ∧ point i x = point i y) := by
  classical
  constructor
  · apply (all_direct point).mpr
    exact fun x => ⟨x, fun y e => Eq.mpr e rfl⟩
  · intro i
    by_cases ia : i = a
    · subst i
      exact ⟨b,c,bc,by simp [point,Ne.symm ab,Ne.symm ac]⟩
    by_cases ib : i = b
    · subst i
      exact ⟨a,c,ac,by simp [point,ab,Ne.symm bc]⟩
    exact ⟨a,b,ab,by simp [point,Ne.symm ia,Ne.symm ib]⟩

-- Stronger reading of one common syntax. The filter sees no site tag.
def Uniform := ∃ p : V → Prop, ∀ x, G x ↔ ∀ i, p (v i x)

theorem uniform_iff :
    Uniform v G ↔ ∀ x, (∀ i, ∃ y j, G y ∧ v j y = v i x) → G x := by
  constructor
  · rintro ⟨a,h⟩ x seen
    apply (h x).mpr
    intro i
    obtain ⟨y,j,hy,e⟩ := seen i
    rw [← e]
    exact (h y).mp hy j
  · intro complete
    exact ⟨fun u => ∃ y j, G y ∧ v j y = u, fun x =>
      ⟨fun hx i => ⟨x,i,hx,rfl⟩,complete x⟩⟩

theorem tagged : Uniform (fun i x => (i, v i x)) G ↔ Direct v G := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨fun i u => p (i,u),h⟩
  · rintro ⟨a,h⟩
    exact ⟨fun t => a t.1 t.2,h⟩

theorem uniform_point {x y : X} (u : Uniform (@point X) G) (hx : G x) : G y := by
  classical
  apply (uniform_iff point G).mp u
  intro i
  by_cases e : y = i
  · exact ⟨x,x,hx,by simp [point,e]⟩
  by_cases eq : x = y
  · exact ⟨x,i,hx,by rw [eq]⟩
  exact ⟨x,y,hx,by simp [point,eq,e]⟩

#print axioms uniform_iff
#print axioms tagged
#print axioms uniform_point
#print axioms exact_iff
#print axioms all_direct
#print axioms coordinates
#print axioms cover_iff
#print axioms shared_iff
#print axioms all_shared
#print axioms separate
#print axioms collapse
#print axioms broadcast_iff
#print axioms no_direct_agreement
#print axioms record_size
#print axioms either_sends
#print axioms distributed
end Enforcement
