/-
  Phase 16. Audit test for the scope of generation inside a supplied
  graph. A source reaches every item, including itself, by positive
  paths. These tests do not account for the existence of the graph.
-/
namespace CTMU.Generation

variable {T : Type} (r : T → T → Prop)

def Source (a : T) := ∀ b, r a b
def Common := ∀ x y, ∃ a, r a x ∧ r a y

-- Combine two ancestor witnesses at a time. A supplied item allows
-- the empty list as a base case without assuming reflexivity.
theorem finite_coverage (item : T)
    (trans : ∀ {a b c}, r a b → r b c → r a c)
    (pair : Common r) (xs : List T) : ∃ a, ∀ b ∈ xs, r a b := by
  induction xs with
  | nil => exact ⟨item, by simp⟩
  | cons x xs ih =>
    obtain ⟨a, rest⟩ := ih
    obtain ⟨p, first, step⟩ := pair x a
    refine ⟨p, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with eq | h
    · exact eq.symm ▸ first
    · exact trans step (rest b h)

theorem common_iff (item : T) (xs : List T) (covers : ∀ x, x ∈ xs)
    (trans : ∀ {a b c}, r a b → r b c → r a c) :
    Common r ↔ ∃ a, Source r a := by
  constructor
  · intro pair
    obtain ⟨a,h⟩ := finite_coverage r item trans pair xs
    exact ⟨a, fun b => h b (covers b)⟩
  · rintro ⟨a,h⟩ x y
    exact ⟨a, h x, h y⟩

-- A transitive infinite example. Every finite collection of numbers
-- has an upper bound, but no natural number bounds them all.
theorem infinite_limit :
    (∀ {a b c : Nat}, a ≥ b → b ≥ c → a ≥ c) ∧
    Common (fun a b : Nat => a ≥ b) ∧
    ¬ (∃ a, Source (fun x y : Nat => x ≥ y) a) := by
  refine ⟨fun h k => Nat.le_trans k h, fun x y => ⟨x + y, by omega, by omega⟩, ?_⟩
  rintro ⟨a,h⟩
  exact Nat.not_succ_le_self a (h (a + 1))

theorem seed_iff (seed : T) (trans : ∀ {a b c}, r a b → r b c → r a c) :
    Source r seed ↔ (∃ a, Source r a) ∧ (∀ a, r a seed → r seed a) := by
  constructor
  · exact fun h => ⟨⟨seed,h⟩, fun a _ => h a⟩
  · rintro ⟨⟨a,h⟩,back⟩ b
    exact trans (back a (h seed)) (h b)

variable (edge : T → T → Prop)

inductive Path (start : T) : T → Prop where
  | direct {x} : edge start x → Path start x
  | step {x y} : Path start x → edge x y → Path start y

theorem path_trans {a b c : T} (ab : Path edge a b) (bc : Path edge b c) :
    Path edge a c := by
  induction bc with
  | direct h => exact .step ab h
  | step _ h ih => exact .step ih h

def Enters (S : T → Prop) := ∃ x y, ¬ S x ∧ S y ∧ edge x y

theorem cut_iff (seed : T) (loop : edge seed seed) :
    Source (Path edge) seed ↔
    ∀ S : T → Prop, ¬ S seed → (∃ y, S y) → Enters edge S := by
  constructor
  · rintro all S out ⟨y, inside⟩
    have path := all y
    induction path with
    | direct h => exact ⟨_, _, out, inside, h⟩
    | @step x y _ h ih =>
      by_cases hx : S x
      · exact ih hx
      · exact ⟨x,y,hx,inside,h⟩
  · intro cuts y
    apply Classical.byContradiction
    intro miss
    obtain ⟨x,z,hx,hz,xz⟩ :=
      cuts (fun t => ¬ Path edge seed t) (fun h => h (.direct loop)) ⟨y,miss⟩
    exact hx (fun reach => hz (.step reach xz))

-- All three generate themselves. Items 0 and 1 also generate 2.
-- The singleton cuts {0} and {1} have no incoming edges.
def fork (x y : Fin 3) := x = y ∨ y = 2

theorem no_source :
    (∀ x, fork x x) ∧ (∀ x, fork x 2) ∧ ¬ ∃ a, Source (Path fork) a := by
  have loop : ∀ x, fork x x := fun _ => .inl rfl
  refine ⟨loop, fun _ => .inr rfl, ?_⟩
  rintro ⟨a,h⟩
  have eq : ∀ b, b ≠ 2 → a = b := by
    intro b hb
    apply Classical.byContradiction
    intro diff
    obtain ⟨x,y,out,inside,xy⟩ :=
      (cut_iff fork a (loop a)).mp h (fun t => t = b) diff ⟨b,rfl⟩
    exact xy.elim (fun e => out (e.trans inside)) (fun e => hb (inside.symm.trans e))
  exact (by decide : (0 : Fin 3) ≠ 1) ((eq 0 (by decide)).symm.trans (eq 1 (by decide)))

#print axioms finite_coverage
#print axioms common_iff
#print axioms infinite_limit
#print axioms seed_iff
#print axioms path_trans
#print axioms cut_iff
#print axioms no_source

end CTMU.Generation
