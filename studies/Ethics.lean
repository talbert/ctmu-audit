/-
Stress test of a proposed bridge, not an allegation that the author
accepts it. See Ethics.md. Harm here is a negative contribution to a
chosen objective, distinct from the more demanding category of evil.
-/
namespace CTMU.Ethics
variable {E : Type} (actual contributes endorsed good evil : E → Prop)

-- If every occurrence contributes to the process AND every contribution
-- is positively endorsed, actual evil contradicts disjointness.
theorem invalid_bundle
    (participates : ∀ e, actual e → contributes e)
    (bridge : ∀ e, contributes e → endorsed e)
    (criterion : ∀ e, endorsed e ↔ good e)
    (disjoint : ∀ e, evil e → ¬ good e)
    (instanceE : ∃ e, actual e ∧ evil e) : False := by
  obtain ⟨e, ha, he⟩ := instanceE
  exact disjoint e he ((criterion e).mp (bridge e (participates e ha)))

-- Maximizing a whole history does not endorse each constituent event.
-- The two feasible histories are an intervention with a cost, and waiting.
-- All values are deliberately illustrative integers, not from the CTMU.
inductive Event where | cost | benefit | wait
open Event
def value : Event → Int
  | cost => -1
  | benefit => 3
  | wait => 0
def score : List Event → Int
  | [] => 0
  | e :: es => value e + score es
def act := [cost, benefit]
def feasible (h : List Event) := h = act ∨ h = [wait]
def best (h : List Event) := feasible h ∧ ∀ k, feasible k → score k ≤ score h
theorem optimum_contains_loss :
    best act ∧ (∃ e, e ∈ act ∧ value e < 0) ∧ value wait = 0 := by
  refine ⟨⟨Or.inl rfl, ?_⟩, ⟨cost, by simp [act], by decide⟩, rfl⟩
  intro k hk
  rcases hk with rfl | rfl <;> decide
#print axioms invalid_bundle
#print axioms optimum_contains_loss
end CTMU.Ethics
