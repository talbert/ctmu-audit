/-
  Phase 16. Apply the first tests to a fixed target, e.g. the existence
  of reality. S a means a selects that target. C x y below means x is
  a cause of y. These two relations have no assumed equivalence.
-/
namespace CTMU.Selection
variable {T : Type} (inside S : T → Prop)

def Internal := ∃ a, S a ∧ inside a
def External := ∃ a, S a ∧ ¬ inside a

-- "No internal selector" and "selected but not internally" differ.
theorem recipient (selected : ∃ a, S a) (passive : ¬ Internal inside S) :
    External inside S := by
  obtain ⟨a,act⟩ := selected
  exact ⟨a,act,fun localAct => passive ⟨a,act,localAct⟩⟩

theorem passivity_cost :
    (¬ Internal inside S → External inside S) ↔ ∃ a, S a := by
  constructor
  · intro h
    by_cases occurs : Internal inside S
    · obtain ⟨a,act,_⟩ := occurs
      exact ⟨a,act⟩
    · obtain ⟨a,act,_⟩ := h occurs
      exact ⟨a,act⟩
  · exact recipient inside S

theorem closed_cost (closed : ∀ a, S a → inside a) :
    (¬ Internal inside S → External inside S) ↔ Internal inside S := by
  rw [passivity_cost]
  exact ⟨fun ⟨a,h⟩ => ⟨a,h,closed a h⟩, fun ⟨a,h,_⟩ => ⟨a,h⟩⟩

-- The outside principle could merely support existence. Once that
-- possibility is excluded the result no longer depends on its role.
theorem excluded_support (I X : Prop) (excluded : ¬ X) :
    (¬ I → X) ↔ I :=
  ⟨fun h => Classical.byContradiction (fun missing => excluded (h missing)),
   fun i missing => (missing i).elim⟩

-- "No external causes" vs "at least one internal cause if caused".
variable (C : T → T → Prop)

def Closed := ∀ x y, inside y → C x y → inside x
def IfCaused := ∀ y, inside y → (∃ x, C x y) → ∃ x, C x y ∧ inside x

theorem conditional (ok : Closed inside C) : IfCaused inside C :=
  fun y hy ⟨x,h⟩ => ⟨x,h,ok x y hy h⟩

theorem mixed :
    IfCaused (fun b : Bool => b = true) (fun _ y => y = true) ∧
    ¬ Closed (fun b : Bool => b = true) (fun _ y => y = true) := by
  exact ⟨fun _ h _ => ⟨true,h,rfl⟩,
    fun h => Bool.false_ne_true (h false true rfl rfl)⟩

-- Regress from a chosen target. No temporal ordering or first moment.
inductive Back (root : T) : T → Prop where
  | start : Back root root
  | step {x y} : Back root y → C x y → Back root x

variable (root : T)

theorem stays_inside (ok : Closed inside C) (real : inside root)
    (x : T) (path : Back C root x) : inside x := by
  induction path with
  | start => exact real
  | step _ edge ih => exact ok _ _ ih edge

def Gap := ∃ x, Back C root x ∧ ¬ ∃ y, C y x
def ReflexiveCause := ∃ x, Back C root x ∧ C x x
def Endless := ∃ f : Nat → T, f 0 = root ∧
  ∀ n, C (f (n+1)) (f n) ∧ f (n+1) ≠ f n

-- Inclusive alternatives. An endless path can revisit nodes, including
-- a two-cycle. Only adjacent equality is forbidden.
theorem regress :
    Gap C root ∨ ReflexiveCause C root ∨ Endless C root := by
  by_cases missing : Gap C root
  · exact .inl missing
  by_cases fixed : ReflexiveCause C root
  · exact .inr (.inl fixed)
  right; right
  let A := {x // Back C root x}
  have next : ∀ x : A, ∃ y : A, C y.val x.val ∧ y.val ≠ x.val := by
    intro x
    have existsCause : ∃ y, C y x.val :=
      Classical.byContradiction (fun h => missing ⟨x.val,x.property,h⟩)
    obtain ⟨y,hy⟩ := existsCause
    exact ⟨⟨y,.step x.property hy⟩,hy,
      fun e => fixed ⟨x.val,x.property, (show y = x.val from e) ▸ hy⟩⟩
  let f : Nat → A := Nat.rec ⟨root,.start⟩ (fun _ x => Classical.choose (next x))
  exact ⟨fun n => (f n).val,rfl,fun n => Classical.choose_spec (next (f n))⟩

theorem internal_origin (ok : Closed inside C) (real : inside root)
    (noGap : ¬ Gap C root) (stops : ¬ Endless C root) :
    ∃ x, inside x ∧ Back C root x ∧ C x x := by
  rcases regress C root with gap | ⟨x,path,refl⟩ | endless
  · exact (noGap gap).elim
  · exact ⟨x,stays_inside inside C root ok real x path,path,refl⟩
  · exact (stops endless).elim

-- Even the weaker closure suffices. Restrict the regress to internal
-- causes. Assume no gaps and no endless paths only on internal branches.
def Restricted (x y : T) := C x y ∧ inside x

theorem weak_origin (ok : IfCaused inside C) (real : inside root)
    (supported : ∀ y, Back (Restricted inside C) root y → ∃ x, C x y)
    (stops : ¬ Endless (Restricted inside C) root) :
    ∃ x, inside x ∧ Back (Restricted inside C) root x ∧ C x x := by
  have stays : Closed inside (Restricted inside C) := fun _ _ _ h => h.2
  have noGap : ¬ Gap (Restricted inside C) root := by
    rintro ⟨y,path,none⟩
    exact none (ok y (stays_inside _ _ _ stays real y path) (supported y path))
  obtain ⟨x,member,path,edge⟩ := internal_origin _ _ _ stays real noGap stops
  exact ⟨x,member,path,edge.1⟩

-- One can also allow endless paths elsewhere. It is enough that the
-- chosen target have some reachable end with no distinct predecessor.
theorem terminal (ok : Closed inside C) (real : inside root)
    (noGap : ¬ Gap C root) (x : T) (path : Back C root x)
    (last : ∀ y, C y x → y = x) : inside x ∧ C x x := by
  have someCause : ∃ y, C y x :=
    Classical.byContradiction (fun h => noGap ⟨x,path,h⟩)
  obtain ⟨y,edge⟩ := someCause
  exact ⟨stays_inside inside C root ok real x path,last y edge ▸ edge⟩

-- A less restrictive test permits feedback involving several items.
-- A cycle at x takes one backward edge to y, then zero or more back to x.
def Cycle := ∃ x y, Back C root x ∧ C y x ∧ Back C y x
def Fresh := ∃ f : Nat → T, f 0 = root ∧
  (∀ n, C (f (n+1)) (f n)) ∧ ∀ i j, i < j → f i ≠ f j

theorem segment (f : Nat → T) (edges : ∀ n, C (f (n+1)) (f n))
    (i j : Nat) (order : i ≤ j) : Back C (f i) (f j) := by
  induction order with
  | refl => exact .start
  | @step j _ ih => exact .step ih (edges j)

theorem feedback (noGap : ¬ Gap C root) (noFresh : ¬ Fresh C root) :
    Cycle C root := by
  rcases regress C root with gap | ⟨x,path,self⟩ | ⟨f,start,steps⟩
  · exact (noGap gap).elim
  · exact ⟨x,x,path,self,.start⟩
  · have edges := fun n => (steps n).1
    apply Classical.byContradiction
    intro noCycle
    apply noFresh
    refine ⟨f,start,edges,?_⟩
    intro i j lt eq
    apply noCycle
    have initial := segment C f edges 0 i (Nat.zero_le _)
    rw [start] at initial
    have ret := segment C f edges (i+1) j lt
    rw [← eq] at ret
    exact ⟨f i,f (i+1),initial,edges i,ret⟩

-- Two items determine each other. Every path of three terms repeats.
theorem alternating :
    ¬ Gap (fun a b : Bool => a ≠ b) false ∧
    ¬ Fresh (fun a b : Bool => a ≠ b) false ∧
    Cycle (fun a b : Bool => a ≠ b) false ∧
    ¬ ReflexiveCause (fun a b : Bool => a ≠ b) false := by
  have ng : ¬ Gap (fun a b : Bool => a ≠ b) false := by
    rintro ⟨x,_,none⟩
    exact none ⟨!x,by cases x <;> decide⟩
  have nf : ¬ Fresh (fun a b : Bool => a ≠ b) false := by
    rintro ⟨f,_,_,fresh⟩
    have h : ∀ a b c : Bool, a ≠ b → b ≠ c → a = c := by decide
    exact fresh 0 2 (by decide) (h _ _ _ (fresh 0 1 (by decide)) (fresh 1 2 (by decide)))
  exact ⟨ng,nf,feedback _ _ ng nf,fun ⟨_,_,h⟩ => h rfl⟩

-- Same actual target 0, internal activity even when 0 has no cause.
-- Take every natural number as internal. No outside input is supplied.
def localOnly (x y : Nat) := x = y ∧ y ≠ 0
def chain (x y : Nat) := x = y + 1
def part (x _ : Nat) := x = 1
def allIn (_ : Nat) := True

theorem uncaused :
    Closed allIn localOnly ∧ (∀ n, localOnly (n+1) (n+1)) ∧
    Gap localOnly 0 ∧ ¬ Endless localOnly 0 ∧ ¬ ReflexiveCause localOnly 0 := by
  have noneAtZero : ¬ ∃ x, localOnly x 0 := fun ⟨_,_,h⟩ => h rfl
  refine ⟨fun _ _ _ _ => trivial, fun _ => ⟨rfl,Nat.succ_ne_zero _⟩,
          ⟨0,.start,noneAtZero⟩, ?_, ?_⟩
  · rintro ⟨f,h,p⟩
    exact noneAtZero ⟨f 1,h ▸ (p 0).1⟩
  · rintro ⟨x,path,refl⟩
    have eq : x = 0 := by
      clear refl
      induction path with
      | start => rfl
      | step _ edge ih => exact edge.1.trans ih
    exact refl.2 eq

theorem infinite :
    Closed allIn chain ∧ (∀ x, ∃ y, chain y x) ∧
    ¬ Gap chain 0 ∧ Endless chain 0 ∧ ¬ ReflexiveCause chain 0 := by
  exact ⟨fun _ _ _ _ => trivial, fun x => ⟨x+1,rfl⟩,
    fun ⟨x,_,h⟩ => h ⟨x+1,rfl⟩,
    ⟨id,rfl,fun n => ⟨rfl,Nat.succ_ne_self n⟩⟩,
    fun ⟨x,_,h⟩ => Nat.succ_ne_self x (Eq.symm h)⟩

theorem proper_source :
    Closed allIn part ∧ ¬ Gap part 0 ∧ ¬ Endless part 0 ∧
    ReflexiveCause part 0 ∧ ¬ part 0 0 := by
  refine ⟨fun _ _ _ _ => trivial, fun ⟨_,_,h⟩ => h ⟨1,rfl⟩,
          ?_,⟨1,.step .start rfl,rfl⟩,by unfold part; decide⟩
  rintro ⟨f,_,p⟩
  exact (p 1).2 (Eq.trans (show f 2 = 1 from (p 1).1) (Eq.symm (p 0).1))

-- Keep the causal assignment of proper_source, but exclude its only
-- cause from the domain. Both formulations of closure now fail.
theorem outsider :
    ¬ Gap part 0 ∧ ¬ Endless part 0 ∧
    ¬ IfCaused (fun x => x = 0) part ∧
    ¬ ∃ x, x = 0 ∧ Back part 0 x ∧ part x x := by
  have no : ¬ ∃ x, part x 0 ∧ x = 0 := by
    rintro ⟨_,h,rfl⟩
    exact (by decide : (0 : Nat) ≠ 1) h
  exact ⟨proper_source.2.1, proper_source.2.2.1,
    fun weak => no (weak 0 rfl ⟨1,rfl⟩), fun ⟨x,h,_,a⟩ => no ⟨x,a,h⟩⟩

#print axioms recipient
#print axioms passivity_cost
#print axioms closed_cost
#print axioms excluded_support
#print axioms conditional
#print axioms mixed
#print axioms stays_inside
#print axioms regress
#print axioms internal_origin
#print axioms weak_origin
#print axioms terminal
#print axioms segment
#print axioms feedback
#print axioms alternating
#print axioms uncaused
#print axioms infinite
#print axioms proper_source
#print axioms outsider

end CTMU.Selection
