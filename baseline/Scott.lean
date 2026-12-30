/-
Scott's ontological argument in Lean 4. Run with lean Scott.lean.

This is an independent reconstruction in classical modal logic KB.
All worlds share one fixed domain I. The paper's actualist quantifiers
can restrict individuals to those existing at a given world. Here each
individual is available at every world. A property can vary by world.

The five postulates are hypotheses at every world. The proofs show what
follows from them. A model shows joint satisfiability in these semantics.
Neither result establishes that the postulates describe reality.

Sources
  Benzmüller and Scott (2025), §5, especially Fig. 12
  https://link.springer.com/article/10.1007/s00605-025-02078-x
  Benzmüller (2026), discussion of modal collapse
  https://link.springer.com/article/10.1007/s11787-026-00432-7
-/
namespace Scott

abbrev Property (W I : Type) := W → I → Prop
abbrev Positivity (W I : Type) := W → Property W I → Prop

variable {W I : Type}

def Symmetric (R : W → W → Prop) : Prop :=
  ∀ w v, R w v → R v w

def Box (R : W → W → Prop) (w : W) (p : W → Prop) : Prop :=
  ∀ v, R w v → p v

def Diamond (R : W → W → Prop) (w : W) (p : W → Prop) : Prop :=
  ∃ v, R w v ∧ p v

def Instantiated (F : Property W I) (w : W) : Prop :=
  ∃ x, F w x

def Complement (F : Property W I) : Property W I :=
  fun w x => ¬ F w x

def Entails (R : W → W → Prop) (w : W) (F Q : Property W I) : Prop :=
  Box R w (fun v => ∀ y, F v y → Q v y)

def Godlike (P : Positivity W I) : Property W I :=
  fun w x => ∀ F, P w F → F w x

def Essence (R : W → W → Prop) (w : W) (F : Property W I) (x : I) : Prop :=
  F w x ∧ ∀ Q : Property W I, Q w x → Entails R w F Q

def NE (R : W → W → Prop) : Property W I :=
  fun w x => ∀ F, Essence R w F x → Box R w (Instantiated F)

structure Postulates (R : W → W → Prop) (P : Positivity W I) : Prop where
  A1 : ∀ w F, (¬ P w F) ↔ P w (Complement F)
  A2 : ∀ w F Q, P w F ∧ Entails R w F Q → P w Q
  A3 : ∀ w, P w (Godlike P)
  A4 : ∀ w F, P w F → Box R w (fun v => P v F)
  A5 : ∀ w, P w (NE R)

variable {R : W → W → Prop} {P : Positivity W I}

-- T1. If F were impossible, it would entail its complement.
theorem positive_possible (h : Postulates R P) (w : W) (F : Property W I)
    (pos : P w F) : Diamond R w (Instantiated F) := by
  apply Classical.byContradiction
  intro impossible
  have entails : Entails R w F (Complement F) := by
    intro v edge y hy
    exact fun _ => impossible ⟨v, edge, y, hy⟩
  exact (h.A1 w F).mpr (h.A2 w F (Complement F) ⟨pos, entails⟩) pos

theorem godlike_possible (h : Postulates R P) (w : W) :
    Diamond R w (Instantiated (Godlike P)) :=
  positive_possible h w (Godlike P) (h.A3 w)

-- T2. Any property of a Godlike individual must be positive here.
-- A4 then passes that positivity to each accessible world.
theorem godlike_essence (h : Postulates R P) (w : W) (x : I)
    (gx : Godlike P w x) : Essence R w (Godlike P) x := by
  refine ⟨gx, ?_⟩
  intro Q qx v edge y gy
  have pos : P w Q := by
    apply Classical.byContradiction
    intro neg
    exact gx (Complement Q) ((h.A1 w Q).mp neg) qx
  exact gy Q (h.A4 w Q pos v edge)

-- The witness at w need not be the witness at any particular successor.
theorem instance_implies_necessary (h : Postulates R P) (w : W)
    (here : Instantiated (Godlike P) w) :
    Box R w (Instantiated (Godlike P)) := by
  obtain ⟨x, gx⟩ := here
  have ne : NE R w x := gx (NE R) (h.A5 w)
  exact ne (Godlike P) (godlike_essence h w x gx)

-- Symmetry lets us return from the possible witness's world to w.
-- There is no assumption of reflexivity, transitivity or S5.
theorem godlike_here (h : Postulates R P) (sym : Symmetric R) (w : W) :
    Instantiated (Godlike P) w := by
  obtain ⟨v, edge, witness⟩ := godlike_possible h w
  exact instance_implies_necessary h v witness w (sym w v edge)

-- T3. Necessarily, some Godlike individual exists.
theorem necessary_existence (h : Postulates R P) (sym : Symmetric R) (w : W) :
    Box R w (Instantiated (Godlike P)) :=
  instance_implies_necessary h w (godlike_here h sym w)

-- A proposition p yields a property that ignores its individual argument.
-- The unrestricted property domain admits every such predicate.
theorem modal_collapse (h : Postulates R P) (sym : Symmetric R) (w : W)
    (p : W → Prop) (hp : p w) : Box R w p := by
  intro v edge
  obtain ⟨x, gx⟩ := godlike_here h sym w
  obtain ⟨y, gy⟩ := necessary_existence h sym w v edge
  exact (godlike_essence h w x gx).2 (fun u _ => p u) hp v edge y gy

-- One world, one individual, one self-loop. Positivity here amounts
-- to holding of the sole individual. This is a mathematical interpretation.
def oneEdge : Unit → Unit → Prop := fun _ _ => True
def onePositive : Positivity Unit Unit := fun _ F => F () ()

theorem one_world_model : Symmetric oneEdge ∧ Postulates oneEdge onePositive := by
  refine ⟨fun _ _ _ => True.intro, ?_⟩
  constructor
  · intro _ _
    exact Iff.rfl
  · intro _ _ _ hyp
    exact hyp.2 () True.intro () hyp.1
  · intro _ F pos
    exact pos
  · intro _ _ pos _ _
    exact pos
  · intro _ F ess _ _
    exact ⟨(), ess.1⟩

-- Classical.byContradiction uses Lean's standard classical foundations.
-- No extra Lean axioms are declared. The model proof is constructive.
#print axioms necessary_existence
#print axioms modal_collapse
#print axioms one_world_model

end Scott
