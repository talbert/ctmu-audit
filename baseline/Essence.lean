/-
Checks on Gödel's ontological argument. Run with lean Essence.lean.
Sources for the definitions and arguments
  Benzmüller and Scott (2025), §§4.2–4.3 and 5, doi:10.1007/s00605-025-02078-x
  Benzmüller (2026), doi:10.1007/s11787-026-00432-7

Worlds W share a constant domain I of individuals. R is any accessibility
relation. Properties range over all predicates on a world and an individual.
This permits properties that ignore the individual, a key step below.
The empty property lemmas and conditional collapse argument do not use
positivity. The final theorem shows that a subset of the 1970 postulates,
as encoded below, entails a contradiction. The independent Scott.lean
tests a different system. This is a reconstruction in fixed domains.
-/
namespace Essence

variable {W I : Type} (R : W → W → Prop) (w : W)

def Necessary (p : W → Prop) : Prop :=
  ∀ v, R w v → p v

-- Every property of x here follows from F throughout accessible worlds.
def ManuscriptEssence (F : W → I → Prop) (x : I) : Prop :=
  ∀ Q : W → I → Prop, Q w x → Necessary R w (fun v => ∀ y, F v y → Q v y)

-- Scott also requires the individual to have the proposed essence here.
def ScottEssence (F : W → I → Prop) (x : I) : Prop :=
  F w x ∧ ManuscriptEssence R w F x

theorem empty_essence (x : I) :
    ManuscriptEssence R w (fun _ _ => False) x := by
  intro _ _ _ _ _ impossible
  exact False.elim impossible

theorem scott_blocks_empty (x : I) :
    ¬ ScottEssence R w (fun _ _ => False) x := by
  intro h
  exact h.1

-- G represents Godlikeness. A witness here is supplied separately since
-- w need not access itself. Witnesses elsewhere may differ from this one.
theorem conditional_modal_collapse (G : W → I → Prop)
    (here : ∃ x, G w x)
    (throughout : Necessary R w (fun v => ∃ y, G v y))
    (essential : ∀ x, G w x → ScottEssence R w G x) :
    ∀ p : W → Prop, p w → Necessary R w p := by
  intro p hp v accessible
  obtain ⟨x, hx⟩ := here
  obtain ⟨y, hy⟩ := throughout v accessible
  -- Turn the proposition p into the property of living in a world where p holds.
  exact (essential x hx).2 (fun u _ => p u) hp v accessible y hy

#print axioms empty_essence
#print axioms scott_blocks_empty
#print axioms conditional_modal_collapse

-- For the 1970 reading, existence is necessary for x when each essence
-- of x has an instance in every world accessible from the current one.
def ManuscriptNE (R : W → W → Prop) (v : W) (x : I) : Prop :=
  ∀ F : W → I → Prop, ManuscriptEssence R v F x →
    Necessary R v (fun u => ∃ y, F u y)

-- Read P v F as "F is positive at v". We need only the exclusion half
-- of the exclusive-or in Ax2a. No accessibility condition is imposed.
-- A world is explicitly supplied, so the set of worlds is nonempty.
theorem manuscript_contradiction
    (P : W → (W → I → Prop) → Prop)
    (ax2a : ∀ v F, P v F → ¬ P v (fun u x => ¬ F u x))
    (ax3 : ∀ v, P v (ManuscriptNE R))
    (ax4 : ∀ v F H, P v F →
      (∀ u, R v u → ∀ x, F u x → H u x) → P v H)
    (actual : W) : False := by
  -- Each world has an accessible world. Otherwise implication from
  -- necessary existence to its own negation holds vacuously.
  have impossibleNE : ∀ v (x : I), ¬ ManuscriptNE R v x := by
    intro v x hx
    apply ax2a v _ (ax3 v)
    apply ax4 v _ _ (ax3 v)
    intro u vu
    obtain ⟨_, absurdity⟩ := hx _ (empty_essence R v x) u vu
    exact False.elim absurdity
  -- Since necessary existence is nowhere instantiated, it implies its
  -- own negation everywhere. Ax4 would then make both positive.
  apply ax2a actual _ (ax3 actual)
  apply ax4 actual _ _ (ax3 actual)
  intro v _ x _
  exact impossibleNE v x

#print axioms manuscript_contradiction
end Essence
