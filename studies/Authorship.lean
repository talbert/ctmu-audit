-- Phase 23. Two candidate orders of selection for the same possible pairs.
-- H is one higher instruction (not the entire universe), G a person's goal.
namespace Authorship
variable {H G V : Type}

def Offered (R : H → G → Prop) (h : H) := ∃ g, R h g
def Possible (R : H → G → Prop) (g : G) := ∃ h, R h g
def HigherFirst (R : H → G → Prop) (h : H) (g : G) := Offered R h ∧ R h g
def GoalFirst (R : H → G → Prop) (h : H) (g : G) := Possible R g ∧ R h g

-- D can include entire downstream histories, including vetoes,
-- alternative proposals, and feedback constraints common to both orders.
def Records (P : H → G → Prop) (D : H → G → V → Prop) (v : V) :=
  ∃ h g, P h g ∧ D h g v

theorem same_records (R : H → G → Prop) (D : H → G → V → Prop) (v : V) :
    Records (HigherFirst R) D v ↔ Records (GoalFirst R) D v := by
  constructor
  · rintro ⟨h,g,⟨_,r⟩,d⟩
    exact ⟨h,g,⟨⟨h,r⟩,r⟩,d⟩
  · rintro ⟨h,g,⟨_,r⟩,d⟩
    exact ⟨h,g,⟨⟨g,r⟩,r⟩,d⟩

-- Replace only the selection of h. In the first order the rule selecting
-- g given h remains. In the other, the unconditional goal menu remains.
def AfterHigher (R : H → G → Prop) (h : H) (g : G) := R h g
def AfterGoal (R : H → G → Prop) (_ : H) (g : G) := Possible R g

theorem clamp_agreement_iff (R : H → G → Prop) :
    (∀ h, Offered R h → ∀ g, AfterHigher R h g ↔ AfterGoal R h g) ↔
    (∀ h g, Offered R h → Possible R g → R h g) := by
  constructor
  · exact fun e h g oh pg => (e h oh g).mpr pg
  · exact fun full h oh g => ⟨fun r => ⟨h,r⟩, fun pg => full h g oh pg⟩

-- If an unchanged background law reimposes R even after the replacement,
-- both orders again permit exactly the same goals.
theorem retained_constraint (R : H → G → Prop) (h : H) (g : G) :
    (AfterHigher R h g ∧ R h g) ↔ (AfterGoal R h g ∧ R h g) :=
  ⟨fun a => ⟨⟨h,a.2⟩,a.2⟩, fun a => ⟨a.2,a.2⟩⟩

def Reports (P : G → Prop) (read : G → V) (v : V) := ∃ g, P g ∧ read g = v

-- The record may depend on h by choosing a separate readout at each h.
theorem distinguishing_report_iff (R : H → G → Prop) (h : H) (read : G → V) :
    (∃ v, Reports (AfterGoal R h) read v ∧ ¬ Reports (AfterHigher R h) read v) ↔
    (∃ g, Possible R g ∧ ∀ other, R h other → read other ≠ read g) := by
  constructor
  · rintro ⟨v,⟨g,pg,rfl⟩,no⟩
    exact ⟨g,pg,fun k hk e => no ⟨k,hk,e⟩⟩
  · rintro ⟨g,pg,miss⟩
    exact ⟨read g,⟨g,pg,rfl⟩,fun ⟨k,hk,e⟩ => miss k hk e⟩

-- A higher instruction prescribing a unique goal gives a sharper test.
theorem prescribed_goal (R : H → G → Prop) (h : H) (read : G → V)
    (unique : ∀ a b, R h a → R h b → a = b)
    {a b : G} (ha : R h a) (pb : Possible R b) (diff : read a ≠ read b) :
    Reports (AfterGoal R h) read (read b) ∧ ¬ Reports (AfterHigher R h) read (read b) := by
  refine ⟨⟨b,pb,rfl⟩, ?_⟩
  rintro ⟨k,hk,e⟩
  exact diff ((congrArg read (unique a k ha hk)).trans e)

-- Both causal orders can have a decisive local gate for a given proposal.
-- A difference here needs no assumption about the source of the goal.
theorem effective_gate (approve : G → Bool) (execute : Bool → V)
    (effective : execute false ≠ execute true) {a b : G}
    (stop : approve a = false) (go : approve b = true) :
    execute (approve a) ≠ execute (approve b) := by
  rw [stop, go]
  exact effective

#print axioms same_records
#print axioms clamp_agreement_iff
#print axioms retained_constraint
#print axioms distinguishing_report_iff
#print axioms prescribed_goal
#print axioms effective_gate
end Authorship
