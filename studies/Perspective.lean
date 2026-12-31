-- Phase 21. What does embedding a local language preserve?
-- H ranges over admissible alternatives. No time order or experience predicate.
namespace Perspective

variable {I H V G X Y L D : Type}

def Reads (x : H → X) (p : H → Prop) : Prop :=
  ∀ a b, x a = x b → (p a ↔ p b)

def Covers (x : H → X) (y : H → Y) : Prop :=
  ∀ a b, x a = x b → y a = y b

theorem covers_iff (x : H → X) (y : H → Y) :
    Covers x y ↔ ∀ p, Reads y p → Reads x p := by
  constructor
  · exact fun h p hp a b e => hp a b (h a b e)
  · intro h a b e
    have test : Reads y (fun t => y a = y t) := by
      intro u v eq
      change y a = y u ↔ y a = y v
      rw [eq]
    exact (h _ test a b e).mp rfl

def Pool (v : I → H → V) (h : H) : I → V := fun i => v i h

def Transparent (g : H → G) (v : I → H → V) : Prop :=
  ∀ i, Covers g (v i)

theorem transparent_iff (g : H → G) (v : I → H → V) :
    Transparent g v ↔ Covers g (Pool v) := by
  constructor
  · exact fun h a b e => funext (fun i => h i a b e)
  · exact fun h i a b e => congrFun (h a b e) i

-- The translation must carry truth on each history, including whose report it is.
theorem translated_answer (x : H → X) (g : H → G)
    (p : X → Prop) (q : G → Prop) (faithful : ∀ h, p (x h) ↔ q (g h)) :
    Reads g (fun h => p (x h)) := by
  intro a b e
  exact (faithful a).trans ((congrArg q e).to_iff.trans (faithful b).symm)

theorem semantic_access (g : H → G) (v : I → H → V)
    (embed : I → L → D) (meaning : I → L → V → Prop) (interpret : D → G → Prop)
    (faithful : ∀ i l h, meaning i l (v i h) ↔ interpret (embed i l) (g h))
    (separates : ∀ i x y, (∀ l, meaning i l (v i x) ↔ meaning i l (v i y)) →
      v i x = v i y) : Transparent g v := by
  intro i a b e
  apply separates i
  intro l
  exact translated_answer (v i) g _ _ (faithful i l) a b e

-- An extra expression need not distinguish anything new.
theorem redundant_extension (x : H → X) (p : L → X → Prop) :
    ∃ q : Option L → X → Prop, (∀ l h, p l (x h) ↔ q (some l) (x h)) ∧
      ∀ d, Reads x (fun h => q d (x h)) := by
  let q : Option L → X → Prop
    | none => fun _ => True
    | some l => p l
  refine ⟨q, fun _ _ => Iff.rfl, ?_⟩
  intro d a b e
  change q d (x a) ↔ q d (x b)
  rw [e]

def Common (v : I → H → V) (p : H → Prop) : Prop := ∀ i, Reads (v i) p

-- At each step some individual cannot distinguish two alternatives.
inductive Chain (v : I → H → V) : H → H → Prop where
  | refl (a : H) : Chain v a a
  | step {a b c : H} (i : I) : Chain v a b → v i b = v i c → Chain v a c

theorem common_iff (v : I → H → V) (p : H → Prop) :
    Common v p ↔ ∀ a b, Chain v a b → (p a ↔ p b) := by
  constructor
  · intro h a b path
    induction path with
    | refl => exact Iff.rfl
    | step i _ e ih => exact ih.trans (h i _ _ e)
  · exact fun h i a b e => h a b (.step i (.refl a) e)

theorem separates_iff (v : I → H → V) (a b : H) :
    (∃ p, Common v p ∧ p a ∧ ¬p b) ↔ ¬Chain v a b := by
  constructor
  · rintro ⟨p, hp, ha, hb⟩ path
    exact hb (((common_iff v p).mp hp a b path).mp ha)
  · intro h
    refine ⟨Chain v a, ?_, .refl a, h⟩
    intro i x y e
    exact ⟨fun k => .step i k e, fun k => .step i k e.symm⟩

theorem joint_common_iff (v : I → H → V) :
    (∀ p, Reads (Pool v) p → Common v p) ↔ ∀ i j, Covers (v i) (v j) := by
  constructor
  · intro h i j
    apply (covers_iff _ _).mpr
    intro p hp
    exact h p (fun a b e => hp a b (congrFun e j)) i
  · intro h p hp i a b e
    exact hp a b (funext (fun j => h i j a b e))

theorem global_common_iff (g : H → G) (v : I → H → V) :
    (∀ p, Reads g p → Common v p) ↔ ∀ i, Covers (v i) g := by
  constructor
  · exact fun h i => (covers_iff _ _).mpr (fun p hp => h p hp i)
  · exact fun h p hp i => (covers_iff _ _).mp (h i) p hp

#print axioms covers_iff
#print axioms transparent_iff
#print axioms translated_answer
#print axioms semantic_access
#print axioms redundant_extension
#print axioms common_iff
#print axioms separates_iff
#print axioms joint_common_iff
#print axioms global_common_iff
end Perspective
