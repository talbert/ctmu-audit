/-
  Phase 18. A history indexes a proposed resolution, with no assumption
  about when the information in it becomes available. P and T are the
  specified global and elementary inputs. They exclude the outcome itself.
  A source's signal is defined on all alternatives, even when unused.

  "Resolves" is informational sufficiency. It does not imply causation.
-/
namespace CTMU.CausalDeficit

structure Process (H P T Y : Type) where
  primary : H → P
  tertiary : H → T
  result : H → Y

variable {H P T Y A D : Type} (p : Process H P T Y)

def Conflict (h k : H) :=
  p.primary h = p.primary k ∧ p.tertiary h = p.tertiary k ∧ p.result h ≠ p.result k

def Gap (h : H) := ∃ k, Conflict p h k

-- A weak account says only that some member of each conflicting pair
-- needs a supplement. It cannot locate the contributor on a specified side.
def Weak (active : H → Prop) :=
  ∀ h k, Conflict p h k → active h ∨ active k

theorem weak_somewhere_iff :
    (∀ active, Weak p active → ∃ h, active h) ↔ ∃ h, Gap p h := by
  constructor
  · intro must
    exact must (Gap p) (fun _ k c => Or.inl ⟨k,c⟩)
  · rintro ⟨h,k,c⟩ active w
    exact (w h k c).elim (fun a => ⟨h,a⟩) (fun b => ⟨k,b⟩)

theorem weak_can_omit (h : H) : ∃ active, Weak p active ∧ ¬ active h := by
  refine ⟨fun k => k ≠ h, ?_, fun bad => bad rfl⟩
  intro i j c
  by_cases hi : i = h
  · exact Or.inr (fun hj => c.2.2 (congrArg p.result (hi.trans hj.symm)))
  · exact Or.inl hi

-- Stronger. The signals used at h must distinguish its result from
-- every rival with the same baseline inputs. The test uses h's sources
-- even when k would have used a different set.
variable (signal : A → H → D)

def Resolves (useAt : H → A → Prop) :=
  ∀ h k, p.primary h = p.primary k → p.tertiary h = p.tertiary k →
    (∀ a, useAt h a → signal a h = signal a k) → p.result h = p.result k

theorem resolves_iff (useAt : H → A → Prop) :
    Resolves p signal useAt ↔
    ∀ h k, Conflict p h k → ∃ a, useAt h a ∧ signal a h ≠ signal a k := by
  constructor
  · intro ok h k c
    apply Classical.byContradiction
    intro no
    apply c.2.2
    exact ok h k c.1 c.2.1 (fun a u => Classical.byContradiction
      (fun ne => no ⟨a,u,ne⟩))
  · intro hits h k hp ht agree
    apply Classical.byContradiction
    intro ne
    obtain ⟨a,u,diff⟩ := hits h k ⟨hp,ht,ne⟩
    exact diff (agree a u)

-- All combinations of available signals may be used. Feasibility keeps
-- universal claims about adequate selections from being vacuously true.
def Forced (target : A → Prop) (h : H) :=
  ∀ useAt, Resolves p signal useAt → ∃ a, useAt h a ∧ target a

theorem forced_iff (possible : ∃ useAt, Resolves p signal useAt)
    (target : A → Prop) (h : H) :
    Forced p signal target h ↔
    ∃ k, Conflict p h k ∧ ∀ a, ¬ target a → signal a h = signal a k := by
  classical
  constructor
  · intro must
    obtain ⟨baseline,ok⟩ := possible
    apply Classical.byContradiction
    intro no
    let avoid := fun i a => i ≠ h ∨ ¬ target a
    have sufficient : Resolves p signal avoid := by
      intro i k hp ht agree
      by_cases hi : i = h
      · subst i
        exact Classical.byContradiction (fun ne =>
          no ⟨k,⟨hp,ht,ne⟩,fun a na => agree a (Or.inr na)⟩)
      · exact ok i k hp ht (fun a _ => agree a (Or.inl hi))
    obtain ⟨a,u,t⟩ := must avoid sufficient
    exact u.elim (fun bad => bad rfl) (fun bad => bad t)
  · rintro ⟨k,c,same⟩ useAt ok
    obtain ⟨a,u,diff⟩ := (resolves_iff p signal useAt).mp ok h k c
    exact ⟨a,u,Classical.byContradiction (fun na => diff (same a na))⟩

-- Apply the general criterion only after making the taxonomy explicit.
-- Each excluded source is fixed by one of the baseline inputs.
inductive Level where
  | primary | secondary | tertiary

theorem secondary_iff (possible : ∃ useAt, Resolves p signal useAt)
    (tier : A → Level)
    (global : ∀ a, tier a = .primary → ∀ i j, p.primary i = p.primary j →
      signal a i = signal a j)
    (elementary : ∀ a, tier a = .tertiary → ∀ i j, p.tertiary i = p.tertiary j →
      signal a i = signal a j) (h : H) :
    Forced p signal (fun a => tier a = .secondary) h ↔ Gap p h := by
  rw [forced_iff p signal possible]
  constructor
  · exact fun ⟨k,c,_⟩ => ⟨k,c⟩
  · rintro ⟨k,c⟩
    refine ⟨k,c,?_⟩
    intro a outside
    cases eq : tier a with
    | primary => exact global a eq h k c.1
    | tertiary => exact elementary a eq h k c.2.1
    | secondary => exact (outside eq).elim

-- If there is only one supplementary channel, its activity is necessary
-- at every gap and nowhere else, assuming that it suffices when available.
theorem single_channel (f : H → D)
    (adequate : Resolves p (fun _ : Unit => f) (fun _ _ => True))
    (active : H → Prop) :
    Resolves p (fun _ : Unit => f) (fun h _ => active h) ↔
    ∀ h, Gap p h → active h := by
  rw [resolves_iff]
  constructor
  · rintro hits h ⟨k,c⟩
    obtain ⟨_,u,_⟩ := hits h k c
    exact u
  · intro onGap h k c
    exact ⟨(),onGap h ⟨k,c⟩,fun eq =>
      c.2.2 (adequate h k c.1 c.2.1 (fun _ _ => eq))⟩

-- Neither input by itself determines equality of two bits. Together
-- they determine it without any supplementary information.
def equalityTest : Process (Bool × Bool) Bool Bool Bool :=
  ⟨Prod.fst,Prod.snd,fun z => z.1 == z.2⟩

theorem separate_gaps :
    (∀ h, ∃ k, equalityTest.primary h = equalityTest.primary k ∧
      equalityTest.result h ≠ equalityTest.result k) ∧
    (∀ h, ∃ k, equalityTest.tertiary h = equalityTest.tertiary k ∧
      equalityTest.result h ≠ equalityTest.result k) ∧
    (∀ h, ¬ Gap equalityTest h) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨x,y⟩
    exact ⟨(x,!y),rfl,by cases x <;> cases y <;> decide⟩
  · rintro ⟨x,y⟩
    exact ⟨(!x,y),rfl,by cases x <;> cases y <;> decide⟩
  · rintro h ⟨k,hp,ht,ne⟩
    exact ne (congrArg equalityTest.result (Prod.ext hp ht))

-- An independently motivated exclusion test. If each signal in a class
-- can be recovered from the baseline plus signals outside it, an adequate
-- selection avoiding the class exists. This assumes simultaneous access
-- to the outside signals. It makes no claim about physical realizability.
theorem replaceable (possible : ∃ useAt, Resolves p signal useAt)
    (target : A → Prop)
    (recover : ∀ i j, p.primary i = p.primary j → p.tertiary i = p.tertiary j →
      (∀ a, ¬ target a → signal a i = signal a j) →
      ∀ a, target a → signal a i = signal a j) :
    Resolves p signal (fun _ a => ¬ target a) := by
  obtain ⟨_,ok⟩ := possible
  intro i j hp ht same
  apply ok i j hp ht
  intro a _
  by_cases member : target a
  · exact recover i j hp ht same a member
  · exact same a member

-- Two rival histories, one baseline and two reporters with opposite
-- codes for the same distinction. A reporter is needed at each history,
-- but either can be omitted, even if it would have been useful.
def pair : Process Bool Unit Unit Bool := ⟨fun _ => (),fun _ => (),id⟩
def report (a h : Bool) : Bool := if a then !h else h

theorem interchangeable (h : Bool) :
    Forced pair report (fun _ => True) h ∧
    ∀ a, Resolves pair report (fun _ b => b ≠ a) := by
  constructor
  · intro useAt ok
    have c : Conflict pair h (!h) :=
      ⟨rfl,rfl,by cases h <;> decide⟩
    obtain ⟨a,u,_⟩ := (resolves_iff pair report useAt).mp ok h (!h) c
    exact ⟨a,u,trivial⟩
  · intro a i j _ _ eq
    have same := eq (!a) (by cases a <;> decide)
    change i = j
    cases a <;> cases i <;> cases j <;> simp_all [report]

#print axioms replaceable
#print axioms interchangeable
#print axioms weak_somewhere_iff
#print axioms weak_can_omit
#print axioms resolves_iff
#print axioms forced_iff
#print axioms secondary_iff
#print axioms single_channel
#print axioms separate_gaps

end CTMU.CausalDeficit
