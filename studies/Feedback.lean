/-
  Phase 18. An exact response to a prescribed task is an information test.
  The task, the available signals and the response options are audit choices.
  No criterion for biological life or subjective experience is imposed.
-/
namespace CTMU.Feedback

variable {S O A : Type}

def CanRespond (see : S → O) (required : S → A) :=
  ∃ rule : O → A, ∀ s, rule (see s) = required s

-- On signals that never occur we may choose an arbitrary default.
theorem response_iff [Nonempty A] (see : S → O) (required : S → A) :
    CanRespond see required ↔ ∀ s t, see s = see t → required s = required t := by
  classical
  constructor
  · rintro ⟨rule,ok⟩ s t same
    exact (ok s).symm.trans ((congrArg rule same).trans (ok t))
  · intro h
    refine ⟨fun o => if p : ∃ s, see s = o then required p.choose
                      else Classical.choice (inferInstance : Nonempty A), ?_⟩
    intro s
    have p : ∃ t, see t = see s := ⟨s,rfl⟩
    simp only [dif_pos p]
    exact h _ _ p.choose_spec

-- Two internal registers. A local switch reads its own setting.
-- A supervisor reads the target and can send it as an instruction.
abbrev State := Bool × Bool
def setting (s : State) := s.1
def target (s : State) := s.2
def act (s : State) (toggle : Bool) : State :=
  (if toggle then !(setting s) else setting s, target s)
abbrev matchGoal (s : State) := setting s = target s
def needed (s : State) := setting s != target s

theorem unique_action (s : State) (a : Bool) :
    matchGoal (act s a) ↔ a = needed s := by
  rcases s with ⟨b,g⟩
  cases b <;> cases g <;> cases a <;> decide

theorem single_views_fail :
    ¬ CanRespond setting needed ∧ ¬ CanRespond target needed := by
  constructor
  · intro h
    have bad := (response_iff _ _).mp h (false,false) (false,true) rfl
    exact Bool.false_ne_true bad
  · intro h
    have bad := (response_iff _ _).mp h (false,false) (true,false) rfl
    exact Bool.false_ne_true bad

-- A local controller can solve this task exactly when the instruction
-- distinguishes the two goals. The supervisor need not see the setting.
def instructed (send : Bool → O) (s : State) := (setting s, send (target s))

theorem instruction_iff (send : Bool → O) :
    CanRespond (instructed send) needed ↔ send false ≠ send true := by
  rw [response_iff]
  constructor
  · intro h eq
    exact Bool.false_ne_true (h (false,false) (false,true)
      (congrArg (fun m => (false,m)) eq))
  · intro ne s t same
    have b := congrArg Prod.fst same
    change setting s = setting t at b
    have msg : send (target s) = send (target t) := congrArg Prod.snd same
    have inj : ∀ a b, send a = send b → a = b := by
      intro a b h
      cases a <;> cases b
      · rfl
      · exact (ne h).elim
      · exact (ne h.symm).elim
      · rfl
    have g := inj _ _ msg
    unfold needed
    rw [b,g]

-- The target bit is transmitted. Read the setting again after acting.
def control (b goal : Bool) := b != goal
def cycle (s : State) := act s (control (setting s) (target s))

theorem reaches_and_holds (s : State) :
    matchGoal (cycle s) ∧ target (cycle s) = target s ∧
    cycle (cycle s) = cycle s ∧ (cycle s = s ↔ matchGoal s) := by
  rcases s with ⟨b,g⟩
  cases b <;> cases g <;> decide

#print axioms response_iff
#print axioms unique_action
#print axioms single_views_fail
#print axioms instruction_iff
#print axioms reaches_and_holds

end CTMU.Feedback
