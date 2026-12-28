import Mathlib.Tactic

/- AGOH-LOCK: statements elaborated before any author declaration. -/
namespace AgohLock
set_option autoImplicit false
-- Signed integers throughout, including the difference and absolute value.
def OddWindingGap : Prop :=
  ∀ p h b u v : ℤ, p ≥ 3 → Odd p → h ≥ 2 → h = 1 + p * u →
    1 + b = h * (1 + 2 * v) → p ^ 2 ∣ b →
    (b = h - 1 ∧ p ^ 2 ∣ h - 1) ∨ |b| ≥ (2 * p - 1) * h - 1

-- The first alternative occurs for (p,h,b,u,v) = (3,10,9,3,0).
example : (3 : ℤ) ≥ 3 ∧ Odd (3 : ℤ) ∧ (10 : ℤ) ≥ 2 ∧ (10 : ℤ) = 1 + 3 * 3 ∧
    1 + (9 : ℤ) = 10 * (1 + 2 * 0) ∧ (3 : ℤ) ^ 2 ∣ 9 ∧
    ((9 : ℤ) = 10 - 1 ∧ (3 : ℤ) ^ 2 ∣ 10 - 1) ∧
    |(9 : ℤ)| < (2 * 3 - 1) * 10 - 1 := by
  refine ⟨by decide, ⟨1, by decide⟩, ?_⟩
  decide

-- Without the divisibility premise, (3,4,3,1,0) fails both alternatives.
example : (3 : ℤ) ≥ 3 ∧ Odd (3 : ℤ) ∧ (4 : ℤ) ≥ 2 ∧ (4 : ℤ) = 1 + 3 * 1 ∧
    1 + (3 : ℤ) = 4 * (1 + 2 * 0) ∧ ¬ ((3 : ℤ) ^ 2 ∣ 3) ∧
    ¬ (((3 : ℤ) = 4 - 1 ∧ (3 : ℤ) ^ 2 ∣ 4 - 1) ∨
       |(3 : ℤ)| ≥ (2 * 3 - 1) * 4 - 1) := by
  refine ⟨by decide, ⟨1, by decide⟩, ?_⟩
  decide

-- A negative winding reaches the second branch for (3,7,-36,2,-3).
example : (3 : ℤ) ≥ 3 ∧ Odd (3 : ℤ) ∧ (7 : ℤ) ≥ 2 ∧ (7 : ℤ) = 1 + 3 * 2 ∧
    1 + (-36 : ℤ) = 7 * (1 + 2 * (-3)) ∧ (3 : ℤ) ^ 2 ∣ -36 ∧
    (-36 : ℤ) ≠ 7 - 1 ∧ |(-36 : ℤ)| ≥ (2 * 3 - 1) * 7 - 1 := by
  refine ⟨by decide, ⟨1, by decide⟩, ?_⟩
  decide

-- Without oddness the original implication fails, even with 4^2 ∣ b.
-- Here (p,h,b,u,v) = (4,5,-16,1,-2).
example : (4 : ℤ) ≥ 3 ∧ ¬ Odd (4 : ℤ) ∧ (5 : ℤ) ≥ 2 ∧
    (5 : ℤ) = 1 + 4 * 1 ∧ 1 + (-16 : ℤ) = 5 * (1 + 2 * (-2)) ∧
    (4 : ℤ) ^ 2 ∣ -16 ∧
    ¬ (((-16 : ℤ) = 5 - 1 ∧ (4 : ℤ) ^ 2 ∣ 5 - 1) ∨
       |(-16 : ℤ)| ≥ (2 * 4 - 1) * 5 - 1) := by
  refine ⟨by decide, ?_, by decide⟩
  rintro ⟨k, hk⟩
  omega
end AgohLock

/- AGOH-SOURCE -/
theorem winding (p h b u v : ℤ) (hp : p ≥ 3) (ho : Odd p) (hh : h ≥ 2)
    (hu : h = 1 + p * u) (hv : 1 + b = h * (1 + 2 * v)) (hb : p ^ 2 ∣ b) :
    (b = h - 1 ∧ p ^ 2 ∣ h - 1) ∨ |b| ≥ (2 * p - 1) * h - 1 := by
  by_cases hz : v = 0
  · subst v
    have he : b = h - 1 := by linarith
    exact Or.inl ⟨he, he ▸ hb⟩
  right
  obtain ⟨k,hk⟩ := hb
  obtain ⟨a,ha⟩ := ho
  let d := p*k - u*(1+2*v)
  have hdiv : 2*v = p*d := by
    dsimp [d]
    linear_combination -hv - (1+2*v)*hu + hk
  have heven : d = 2*(v-a*d) := by
    linear_combination -hdiv - d*ha
  have hmul : v = p*(v-a*d) := by
    have : 2*v = 2*(p*(v-a*d)) := by linear_combination hdiv + p*heven
    omega
  have hne : v-a*d ≠ 0 := by
    intro he
    rw [he, mul_zero] at hmul
    exact hz hmul
  rcases lt_or_gt_of_ne hne with hn|hn
  · have hm : v ≤ -p := by nlinarith
    have hbound : (2*p-1)*h-1 ≤ -b := by nlinarith
    exact hbound.trans (neg_le_abs b)
  · have hm : v ≥ p := by nlinarith
    have hbound : (2*p-1)*h-1 ≤ b := by nlinarith
    exact hbound.trans (le_abs_self b)

/- AGOH-CHECK -/
theorem _root_.AgohLock.locked_OddWindingGap : _root_.AgohLock.OddWindingGap :=
  @_root_.winding
#print axioms _root_.AgohLock.locked_OddWindingGap
