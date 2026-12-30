/-
Audit of a scaling inference, not an evolution law for our universe.
CTMU (2002) p. 30, Physics and Metaphysics, Appendix B.
Three consecutive apparent sizes grow by the same rational multiplier
(h+k)/h. Choose a size unit so the first is d*h*h. h,d,k are positive.
Elapsed observer-clock intervals a,b are in a common positive time unit.
All comparisons use cross products of positive denominators.
-/
namespace CTMU.Scale
def start (d h : Nat) := d*h*h
def middle (d h k : Nat) := d*h*(h+k)
def finish (d h k : Nat) := d*(h+k)*(h+k)
def faster (d h k a b : Nat) :=
  (middle d h k - start d h) * b < (finish d h k - middle d h k) * a

theorem increases (d h k : Nat) :
    middle d h k - start d h = d*h*k ∧
    finish d h k - middle d h k = d*(h+k)*k := by
  constructor
  · unfold middle start
    rw [Nat.mul_add, Nat.add_sub_cancel_left]
  · unfold finish middle
    rw [Nat.mul_add (d*(h+k)) h k, Nat.mul_right_comm d (h+k) h,
        Nat.add_sub_cancel_left]

theorem slope_test (d h k a b : Nat) (hd : 0 < d) (hk : 0 < k) :
    faster d h k a b ↔ h*b < (h+k)*a := by
  unfold faster
  rw [(increases d h k).1, (increases d h k).2]
  have left : d*h*k*b = d*k*(h*b) := by ac_rfl
  have right : d*(h+k)*k*a = d*k*((h+k)*a) := by ac_rfl
  rw [left, right, Nat.mul_lt_mul_left (Nat.mul_pos hd hk)]

theorem equal_intervals (d h k a : Nat) (hd : 0 < d) (hk : 0 < k) (ha : 0 < a) :
    faster d h k a a := by
  apply (slope_test d h k a a hd hk).mpr
  rw [Nat.add_mul]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos hk ha)

-- Same ratios 1,2,4, three possible assignments of elapsed times.
-- The second assignment has equal slopes, the third has falling slopes.
theorem schedules :
    faster 1 1 1 1 1 ∧
    (middle 1 1 1 - start 1 1) * 2 = (finish 1 1 1 - middle 1 1 1) * 1 ∧
    (middle 1 1 1 - start 1 1) * 3 > (finish 1 1 1 - middle 1 1 1) * 1 := by
  unfold faster
  decide
#print axioms increases
#print axioms slope_test
#print axioms equal_intervals
#print axioms schedules
end CTMU.Scale
