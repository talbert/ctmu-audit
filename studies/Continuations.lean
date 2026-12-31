/-
  Phase 19. H contains only admissible histories, including any conditions
  involving feedback. The baseline b may pair primary and elementary inputs.
  Equality in Y means the same result, irrespective of its description.
-/
namespace CTMU.Continuations

variable {H I Y L : Type} (b : H → I) (y : H → Y)

def Gap (h : H) := ∃ k, b k = b h ∧ y k ≠ y h

def Extends (i : I) (a : Y) := ∃ h, b h = i ∧ y h = a

-- Either one of the two results differs from the result at h.
theorem alternatives_iff (h : H) :
    Gap b y h ↔
    ∃ a c, a ≠ c ∧ Extends b y (b h) a ∧ Extends b y (b h) c := by
  constructor
  · rintro ⟨k,hk,ne⟩
    exact ⟨y k,y h,ne,⟨k,hk,rfl⟩,⟨h,rfl,rfl⟩⟩
  · rintro ⟨a,c,ne,⟨k,hk,ak⟩,⟨j,hj,cj⟩⟩
    by_cases eq : y k = y h
    · exact ⟨j,hj,fun same => ne (ak.symm.trans (eq.trans (same.symm.trans cj)))⟩
    · exact ⟨k,hk,eq⟩

-- Adding the effective law to the baseline can remove a gap.
theorem forget_law (law : H → L) (h : H) :
    Gap (fun k => (b k,law k)) y h → Gap b y h := by
  rintro ⟨k,hk,ne⟩
  exact ⟨k,congrArg Prod.fst hk,ne⟩

-- If each distinct result extends somewhere, then in the absence of
-- any gap we can assign a different full input to every result. The
-- cardinality comparison below is an additional audit hypothesis.
theorem range_forces_some_gap (realizable : ∀ a : Y, ∃ h, y h = a)
    (noInjection : ¬ ∃ f : Y → I, ∀ a c, f a = f c → a = c) :
    ∃ h, Gap b y h := by
  apply Classical.byContradiction
  intro noGap
  let pick := fun a => Classical.choose (realizable a)
  have rep : ∀ a, y (pick a) = a := fun a => Classical.choose_spec (realizable a)
  apply noInjection
  refine ⟨fun a => b (pick a), ?_⟩
  intro a c same
  have eq : y (pick a) = y (pick c) :=
    Classical.byContradiction (fun ne => noGap ⟨pick c,pick a,same,ne⟩)
  exact (rep a).symm.trans (eq.trans (rep c))

-- Parametric check. Permit any reversible update that is its own inverse.
-- Every result is available at every present state when the rule varies.
-- Holding the rule fixed determines the result. The pair of state and
-- rule can be specified together, with no temporal order imposed.
structure Update (Y : Type) where
  present : Y
  rule : Y → Y
  inverse : ∀ x, rule (rule x) = x

def nextState (h : Update Y) := h.rule h.present

theorem every_result (i a : Y) : Extends Update.present nextState i a := by
  classical
  let swap := fun x => if x = i then a else if x = a then i else x
  have inv : ∀ x, swap (swap x) = x := by
    intro x
    by_cases same : a = i
    · subst a
      by_cases xi : x = i <;> simp [swap,xi]
    by_cases xi : x = i
    · simp [swap,xi,same]
    by_cases xa : x = a <;> simp [swap,xi,xa,same]
  exact ⟨⟨i,swap,inv⟩,rfl,by simp [nextState,swap]⟩

theorem varying_law {a c : Y} (ne : a ≠ c) :
    (∀ h : Update Y, Gap Update.present nextState h) ∧
    (∀ h : Update Y, ¬ Gap (fun k => (k.present,k.rule)) nextState h) := by
  constructor
  · intro h
    exact (alternatives_iff _ _ h).mpr ⟨a,c,ne,every_result _ a,every_result _ c⟩
  · rintro h ⟨k,hk,diff⟩
    exact diff (congrArg (fun z : Y × (Y → Y) => z.2 z.1) hk)

#print axioms alternatives_iff
#print axioms forget_law
#print axioms range_forces_some_gap
#print axioms every_result
#print axioms varying_law

end CTMU.Continuations
