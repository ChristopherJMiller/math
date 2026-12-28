import Mathlib.Tactic

/- AGOH-LOCK: statements elaborated before any author declaration. -/
namespace AgohLock
set_option autoImplicit false
-- All differences are signed. The final quantifier covers every integer divisor.
def ChargeTransfer : Prop :=
  ∀ N T D a c b s : ℤ, T > D → 1 ≤ D → 0 < c → 0 < b →
    T ^ 2 * a = N * D - T → a = c * b * s ^ 2 → (c ∣ N * (N - 1)) →
    (c ∣ T * (T - D)) ∧
    0 < c * b * (T - D) ∧
    c * b * (T - D) ≤ b * T * (T - D) ^ 2 ∧
    (∀ r : ℤ, (r ∣ N - 1) → (r ∣ (c * b * T * s) ^ 2 - c * b * (D - T)))

-- The hypotheses hold for (N,T,D,a,c,b,s) = (98,2,1,24,2,3,-2).
example : (2 : ℤ) > 1 ∧ (1 : ℤ) ≤ 1 ∧ (0 : ℤ) < 2 ∧ (0 : ℤ) < 3 ∧
    (2 : ℤ) ^ 2 * 24 = 98 * 1 - 2 ∧ (24 : ℤ) = 2 * 3 * (-2) ^ 2 ∧
    ((2 : ℤ) ∣ 98 * (98 - 1)) := by decide

-- For (146,2,1,36,3,3,-2) only the hypothesis c ∣ N(N-1) fails.
-- Both the transferred divisibility and the upper bound fail.
example : (2 : ℤ) > 1 ∧ (1 : ℤ) ≤ 1 ∧ (0 : ℤ) < 3 ∧ (0 : ℤ) < 3 ∧
    (2 : ℤ) ^ 2 * 36 = 146 * 1 - 2 ∧ (36 : ℤ) = 3 * 3 * (-2) ^ 2 ∧
    ¬ ((3 : ℤ) ∣ 146 * (146 - 1)) ∧ ¬ ((3 : ℤ) ∣ 2 * (2 - 1)) ∧
    (3 : ℤ) * 3 * (2 - 1) > 3 * 2 * (2 - 1) ^ 2 := by decide
end AgohLock

/- AGOH-SOURCE -/
theorem chargeTransfer (N T D a c b s : ℤ) (hT : T > D) (hD : 1 ≤ D)
    (hc : 0 < c) (hb : 0 < b) (he : T ^ 2 * a = N * D - T)
    (ha : a = c * b * s ^ 2) (hn : c ∣ N * (N - 1)) :
    c ∣ T * (T - D) ∧ 0 < c * b * (T - D) ∧
    c * b * (T - D) ≤ b * T * (T - D) ^ 2 ∧
    ∀ r : ℤ, r ∣ N - 1 → r ∣ (c * b * T * s) ^ 2 - c * b * (D - T) := by
  rw [ha] at he
  have hd : c ∣ T * (T - D) := by
    obtain ⟨k,hk⟩ := hn
    refine ⟨k * D^2 - T^2 * b * s^2 * (T + N*D - D), ?_⟩
    linear_combination D^2 * hk + (T + N*D - D) * he
  have hpos : 0 < T - D := by omega
  have ht : 0 < T := by omega
  have hle := Int.le_of_dvd (mul_pos ht hpos) hd
  refine ⟨hd, by positivity, ?_, ?_⟩
  · calc
      _ ≤ T * (T - D) * b * (T - D) := by gcongr
      _ = _ := by ring
  · rintro r ⟨k,hk⟩
    refine ⟨c * b * k * D, ?_⟩
    linear_combination c*b * he + c*b*D * hk

/- AGOH-CHECK -/
theorem _root_.AgohLock.locked_ChargeTransfer : _root_.AgohLock.ChargeTransfer :=
  @_root_.chargeTransfer
#print axioms _root_.AgohLock.locked_ChargeTransfer
