import Mathlib.Tactic

/- AGOH-LOCK: statements elaborated before any author declaration. -/
namespace AgohLock
set_option autoImplicit false
def GapSum : Prop :=
  ∀ (I : Type) [AddCommGroup I] [Fintype I] (f : I → ℤ),
    (∑ j : I, ∑ a : I, ((f a) ^ 2 - f a * f (a + j))) =
      (Fintype.card I : ℤ) * (∑ a : I, (f a) ^ 2) - (∑ a : I, f a) ^ 2

-- Signed values 2, -1, 0 give total 1 and sum of squares 5.
def gapSample (a : ZMod 3) : ℤ :=
  if a = 0 then 2 else if a = 1 then -1 else 0

def gapAt (j : ZMod 3) : ℤ :=
  ∑ a : ZMod 3, ((gapSample a) ^ 2 - gapSample a * gapSample (a + j))

def gapRight : ℤ :=
  (Fintype.card (ZMod 3) : ℤ) * (∑ a : ZMod 3, (gapSample a) ^ 2) -
    (∑ a : ZMod 3, gapSample a) ^ 2

-- The complete translation list has gaps 0, 7, 7.
example : (∑ j : ZMod 3, gapAt j) = gapRight ∧ gapRight = 14 := by decide

-- Omitting the shift 2 leaves only half the required total.
example : gapAt 0 + gapAt 1 = 7 ∧ gapAt 0 + gapAt 1 ≠ gapRight := by decide
end AgohLock

/- AGOH-SOURCE -/
theorem gapSum (I : Type) [AddCommGroup I] [Fintype I] (f : I → ℤ) :
    (∑ j : I, ∑ a : I, ((f a)^2 - f a * f (a+j))) =
      (Fintype.card I : ℤ) * (∑ a : I, (f a)^2) - (∑ a : I, f a)^2 := by
  have hs (a : I) : (∑ j : I, f (a+j)) = ∑ j : I, f j :=
    Equiv.sum_comp (Equiv.addLeft a) f
  have hc : (∑ j : I, ∑ a : I, f a * f (a+j)) = (∑ a : I, f a)^2 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hs]
    rw [← Finset.sum_mul, pow_two]
  simp only [Finset.sum_sub_distrib, hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/- AGOH-CHECK -/
theorem _root_.AgohLock.locked_GapSum : _root_.AgohLock.GapSum :=
  @_root_.gapSum
#print axioms _root_.AgohLock.locked_GapSum
