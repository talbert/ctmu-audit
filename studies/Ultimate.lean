/-
The 2017 E.2 formula reads E(L) = L. FAQ 95 associates God with
ultimate reality, characterized roughly by invariance under containment
and explanation. We label that two-function reading explicitly. This
is a test of the equations, not a definition of ordinary theism.

A total E assumes a selected output exists for every input. This is a
deliberate strengthening of the existence conditions in C1 and C2.
-/
namespace CTMU.Ultimate
variable {X : Type} (C E : X → X)
def Ultimate (x : X) := C x = x ∧ E x = x
def Idem (f : X → X) := ∀ x, f (f x) = f x
def Commute := ∀ x, E (C x) = C (E x)

-- A sufficient condition proposed for investigation, not attributed to Langan.
theorem common_point (ci : Idem C) (ei : Idem E) (h : Commute C E) (x : X) :
    Ultimate C E (C (E x)) := by
  exact ⟨ci _, (h (E x)).trans (congrArg C (ei x))⟩

-- With a unique fixed point for containment, the existence claim
-- carries exactly the force of E.2 for that designated point.
theorem existence_iff (L : X) (self : C L = L)
    (unique : ∀ y, C y = y → y = L) :
    (∃ y, Ultimate C E y) ↔ E L = L := by
  constructor
  · rintro ⟨y, cy, ey⟩
    have eq := unique y cy
    exact eq ▸ ey
  · exact fun h => ⟨L, self, h⟩

-- If every candidate is sent to the same whole, the proposed extra
-- law of commutation is itself equivalent to the disputed equation.
theorem commute_iff (L : X) :
    Commute (fun _ => L) E ↔ E L = L :=
  ⟨fun h => h L, fun h _ => h⟩

-- Uniqueness plus idempotence already makes C constant.
theorem forced_constant (L : X) (ci : Idem C) (unique : ∀ y, C y = y → y = L) :
    ∀ x, C x = L := fun x => unique _ (ci x)

theorem unique_commute_iff (L : X) (ci : Idem C) (unique : ∀ y, C y = y → y = L) :
    Commute C E ↔ E L = L := by
  have c := forced_constant C L ci unique
  constructor
  · intro h
    have atL := h L
    rw [c L, c (E L)] at atL
    exact atL
  · intro h x
    rw [c x, c (E x), h]

-- Two internal candidates. Containment always returns the whole.
-- Explanation either returns just the part, or the whole.
inductive Item where | part | whole
open Item
def total : Item → Item := fun _ => whole
def partialGround : Item → Item := fun _ => part

theorem same_closure :
    Idem total ∧ Idem partialGround ∧ (∀ x, total x = x → x = whole) ∧
    (¬ ∃ x, Ultimate total partialGround x) ∧ (∃ x, Ultimate total total x) := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ h => h.symm, ?_, whole, rfl, rfl⟩
  rintro ⟨x, hx, ex⟩
  have hw : whole = x := hx
  have hp : part = x := ex
  cases (hp.trans hw.symm)

-- Even with an ultimate object, an additional predicate applied to it
-- needs a sufficiency premise. Necessary conditions alone do not suffice.
def theological (D : X → Prop) := ∀ x, D x → Ultimate C E x
theorem necessity_only :
    (∃ x, Ultimate total total x) ∧
    theological total total (fun _ => False) ∧
    theological total total (fun x => x = whole) :=
  ⟨⟨whole, rfl, rfl⟩, fun _ h => h.elim, fun _ h => ⟨h.symm, h.symm⟩⟩

#print axioms common_point
#print axioms existence_iff
#print axioms commute_iff
#print axioms forced_constant
#print axioms unique_commute_iff
#print axioms same_closure
#print axioms necessity_only
end CTMU.Ultimate
