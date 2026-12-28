import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum.Prime
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Ring

/- AGOH-LOCK: statements elaborated before any author declaration. -/
namespace AgohLock
set_option autoImplicit false
/- For a prime P and a cofactor M the two conditions on A fix its
   discriminant square classes.  Using 3 times the shifted modulus allows
   a nonvacuous positive control. The genuine rows imply this premise. -/
def LocalSquares : Prop :=
  ∀ P M A u v c ρ : ℕ, Nat.Prime P → Squarefree (P * M) → Odd (P * M) →
    (∀ q : ℕ, Nat.Prime q → q ∣ M → q - 1 ∣ 3 * (P * M - 1)) →
    M = A * P * (P - 1) + 1 → A = 71 * u ^ 2 → A - 4 = 67 * v ^ 2 →
    0 < ρ → c * Nat.totient (P * M) = ρ * (P * M - 1) →
    (∀ r : ℕ, Nat.Prime r → r ∣ ρ → r ∣ P - 1 →
      ∃ a : ℕ, ¬ 71 ∣ a ∧ a ^ 2 ≡ r [MOD 71]) →
    ∀ q : ℕ, Nat.Prime q → q ∣ M →
      (∃ a : ℕ, ¬ q ∣ a ∧ a ^ 2 ≡ 4757 [MOD q]) ∧
      (∀ r : ℕ, Nat.Prime r → r ∣ q - 1 →
        ∃ b : ℕ, ¬ 71 ∣ b ∧ b ^ 2 ≡ r [MOD 71])

/- A simultaneous positive example for every hypothesis. P=3, M=7*61,
   A=71, u=v=1, c=16 and ρ=9. The shifted condition without the 3 fails. -/
example : Nat.Prime 3 ∧ Squarefree (3 * 427 : ℕ) ∧ Odd (3 * 427 : ℕ) ∧
    (∀ q : ℕ, Nat.Prime q → q ∣ 427 → q - 1 ∣ 3 * (3 * 427 - 1)) ∧
    (427:ℕ) = 71*3*(3-1)+1 ∧ (71:ℕ) = 71*1^2 ∧ (71:ℕ)-4 = 67*1^2 ∧
    (0:ℕ)<9 ∧ 16 * Nat.totient (3*427) = 9 * (3*427-1) ∧
    (∀ r : ℕ, Nat.Prime r → r ∣ 9 → r ∣ 3-1 →
      ∃ a : ℕ, ¬ 71 ∣ a ∧ a ^ 2 ≡ r [MOD 71]) := by
  refine ⟨by decide, ?_, ⟨640, by decide⟩, ?_, by decide, by decide, by decide,
    by decide, ?_, ?_⟩
  · rw [show (427:ℕ)=7*61 by decide, Nat.squarefree_mul (by decide), Nat.squarefree_mul (by decide)]
    exact ⟨(Nat.prime_iff.mp (by decide : Nat.Prime 3)).squarefree,
      (Nat.prime_iff.mp (by decide : Nat.Prime 7)).squarefree,
      (Nat.prime_iff.mp (by decide : Nat.Prime 61)).squarefree⟩
  · intro q hq h
    rw [show (427:ℕ)=7*61 by decide] at h
    rcases hq.dvd_mul.mp h with a|a
    · rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp a with rfl|rfl
      · exact (hq.ne_one rfl).elim
      · decide
    · rcases (Nat.dvd_prime (by decide : Nat.Prime 61)).mp a with rfl|rfl
      · exact (hq.ne_one rfl).elim
      · decide
  · rw [show (427:ℕ)=7*61 by decide, Nat.totient_mul (by decide), Nat.totient_mul (by decide),
        Nat.totient_prime (by decide : Nat.Prime 3), Nat.totient_prime (by decide : Nat.Prime 7),
        Nat.totient_prime (by decide : Nat.Prime 61)]
  · intro r hr h h'
    have h1 : r ∣ 1 := Nat.dvd_gcd h h'
    exact (hr.ne_one (Nat.eq_one_of_dvd_one h1)).elim

/- Without shifted closure P=7, M=19*157 has the prescribed coefficient and
   ratio 145/117. Here 13 divides 157−1 and is a nonsquare modulo 71. -/
example : Nat.Prime 7 ∧ Squarefree (7 * 2983 : ℕ) ∧ Odd (7 * 2983 : ℕ) ∧
    (2983:ℕ) = 71*7*(7-1)+1 ∧ 145 * Nat.totient (7*2983) = 117 * (7*2983-1) ∧
    (∀ r : ℕ, Nat.Prime r → r ∣ 117 → r ∣ 7-1 →
      ∃ a : ℕ, ¬ 71 ∣ a ∧ a ^ 2 ≡ r [MOD 71]) ∧
    Nat.Prime 157 ∧ (157:ℕ) ∣ 2983 ∧ ¬ (157:ℕ)-1 ∣ 3*(7*2983-1) ∧
    Nat.Prime 13 ∧ (13:ℕ) ∣ 157-1 ∧
    ¬ (∃ b : ℕ, ¬ 71 ∣ b ∧ b ^ 2 ≡ 13 [MOD 71]) := by
  refine ⟨by decide, ?_, ⟨10440, by decide⟩, by decide, ?_, ?_, by decide, by decide,
    by decide, by decide, by decide, ?_⟩
  · rw [show (2983:ℕ)=19*157 by decide, Nat.squarefree_mul (by decide), Nat.squarefree_mul (by decide)]
    exact ⟨(Nat.prime_iff.mp (by decide : Nat.Prime 7)).squarefree,
      (Nat.prime_iff.mp (by decide : Nat.Prime 19)).squarefree,
      (Nat.prime_iff.mp (by norm_num : Nat.Prime 157)).squarefree⟩
  · rw [show (2983:ℕ)=19*157 by decide, Nat.totient_mul (by decide), Nat.totient_mul (by decide),
        Nat.totient_prime (by decide : Nat.Prime 7), Nat.totient_prime (by decide : Nat.Prime 19),
        Nat.totient_prime (by norm_num : Nat.Prime 157)]
  · intro r hr h h'
    have h3 : r ∣ 3 := Nat.dvd_gcd h h'
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp h3 with rfl|rfl
    · exact (hr.ne_one rfl).elim
    · exact ⟨28, by decide, by decide⟩
  · rintro ⟨b, _, hb⟩
    have hh : ∀ x : Fin 71, ¬ (x.val ^ 2 ≡ 13 [MOD 71]) := by decide +kernel
    apply hh ⟨b % 71, Nat.mod_lt b (by decide)⟩
    change (b%71)^2 ≡ 13 [MOD 71]
    exact ((Nat.mod_modEq b 71).pow 2).trans hb
end AgohLock

/- AGOH-SOURCE -/
/-! # Local square conditions for the Pell family

For a squarefree product `P * M` with `P` prime and `M = A * P * (P - 1) + 1`,
extract both square conditions in the reciprocal-sum sieve from the coefficient
identities, a totient ratio and divisibilities at the primes of `M`.

The proof even allows an extra factor of three in the shifted divisibilities.
All subtractions are in the natural numbers. A prime divisor of `M` forces
`A ≥ 71` before we use the equation for `A - 4` as a subtraction.
-/

namespace PellObstruction

/-- Pass from a nonzero square in the finite field to a natural witness. -/
private theorem rootNat {p a : ℕ} [Fact p.Prime]
    (hne : (a : ZMod p) ≠ 0) (hsq : IsSquare (a : ZMod p)) :
    ∃ b : ℕ, ¬ p ∣ b ∧ b ^ 2 ≡ a [MOD p] := by
  obtain ⟨x, hx⟩ := hsq
  refine ⟨x.val, ?_, ?_⟩
  · rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
    intro h
    exact hne (by rw [hx, h, zero_mul])
  · rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ZMod.natCast_zmod_val, pow_two]
    exact hx.symm

private theorem avoidsFactor {p a b : ℕ} (hp : p.Prime) (h : p ∣ a * b + 1) :
    ¬ p ∣ a := by
  intro ha
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left ha b)).mpr h)

/-- Since 71 is 3 modulo 4, quadratic reciprocity reads
`(r / 71) = (-71 / r)` for odd primes different from 71. -/
private theorem rootOfPellDivisor {P u r : ℕ} (hr : r.Prime)
    (hd : r ∣ 71 * u ^ 2 * P ^ 2 + 1) :
    ∃ b : ℕ, ¬ 71 ∣ b ∧ b ^ 2 ≡ r [MOD 71] := by
  by_cases h2 : r = 2
  · subst r
    exact ⟨12, by decide, by decide⟩
  letI : Fact r.Prime := ⟨hr⟩
  letI : Fact (Nat.Prime 71) := ⟨by decide⟩
  have hr71 : 71 ≠ r := by
    intro he
    have h : ¬ r ∣ 71 := avoidsFactor (b := u ^ 2 * P ^ 2) hr (by rwa [← mul_assoc])
    exact h (he ▸ dvd_refl r)
  apply rootNat (ZMod.prime_ne_zero 71 r hr71)
  have hF : ringChar (ZMod 71) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  rw [FiniteField.isSquare_odd_prime_iff hF h2, ZMod.card,
    ZMod.χ₄_nat_three_mod_four (by decide : 71 % 4 = 3), Int.cast_neg, Int.cast_one,
    neg_one_mul, Ne, quadraticChar_neg_one_iff_not_isSquare, not_not]
  have hz := (ZMod.natCast_eq_zero_iff _ r).mpr hd
  push_cast at hz ⊢
  refine ⟨71 * (u : ZMod r) * P, ?_⟩
  calc
    -(71 : ZMod r) = 71 * (71 * (u : ZMod r) ^ 2 * P ^ 2 + 1) - 71 := by
      rw [hz, mul_zero, zero_sub]
    _ = _ := by ring

/-- Cancelling `P - 1` in the totient ratio leaves `A * P ^ 2 + 1`. -/
private theorem cancelRatio {P M A c ρ : ℕ} (hP : P.Prime) (hsq : Squarefree (P * M))
    (hM : M = A * P * (P - 1) + 1)
    (he : c * Nat.totient (P * M) = ρ * (P * M - 1)) :
    P * M - 1 = (P - 1) * (A * P ^ 2 + 1) ∧
      c * Nat.totient M = ρ * (A * P ^ 2 + 1) := by
  have hN : P * M - 1 = (P - 1) * (A * P ^ 2 + 1) := by
    have h : P * M = (P - 1) * (A * P ^ 2 + 1) + 1 := by
      calc
        P * M = (P - 1) * (A * P ^ 2) + P := by rw [hM]; ring
        _ = _ := by rw [mul_add, mul_one, add_assoc, Nat.sub_add_cancel hP.pos]
    rw [h, Nat.add_sub_cancel]
  refine ⟨hN, Nat.mul_left_cancel (Nat.sub_pos_of_lt hP.one_lt) ?_⟩
  rw [Nat.totient_mul (Nat.coprime_of_squarefree_mul hsq), Nat.totient_prime hP, hN] at he
  rw [mul_left_comm c (P - 1), mul_left_comm ρ (P - 1)] at he
  exact he

/-- Every predecessor prime either divides the residual quadratic factor,
equals three, or is covered by the common-divisor hypothesis on the denominator. -/
private theorem predecessorRoots {P M A u c ρ q : ℕ} (hP : P.Prime)
    (hsq : Squarefree (P * M)) (hM : M = A * P * (P - 1) + 1) (hu : A = 71 * u ^ 2)
    (he : c * Nat.totient (P * M) = ρ * (P * M - 1))
    (hrho : ∀ r : ℕ, r.Prime → r ∣ ρ → r ∣ P - 1 →
      ∃ a : ℕ, ¬ 71 ∣ a ∧ a ^ 2 ≡ r [MOD 71])
    (hq : q.Prime) (hqm : q ∣ M) (hshift : q - 1 ∣ 3 * (P * M - 1)) :
    ∀ r : ℕ, r.Prime → r ∣ q - 1 → ∃ b : ℕ, ¬ 71 ∣ b ∧ b ^ 2 ≡ r [MOD 71] := by
  intro r hr hrd
  obtain ⟨hN, he'⟩ := cancelRatio hP hsq hM he
  by_cases hres : r ∣ A * P ^ 2 + 1
  · rw [hu] at hres
    exact rootOfPellDivisor hr hres
  have hrφ : r ∣ Nat.totient M :=
    dvd_trans (show r ∣ Nat.totient q by rwa [Nat.totient_prime hq]) (Nat.totient_dvd_of_dvd hqm)
  have hrden : r ∣ ρ := by
    have h := dvd_mul_of_dvd_right hrφ c
    rw [he'] at h
    exact (hr.dvd_mul.mp h).resolve_right hres
  rcases hr.dvd_mul.mp (dvd_trans hrd hshift) with h3 | hpm
  · have h : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp h3
    subst r
    exact ⟨28, by decide, by decide⟩
  · rw [hN] at hpm
    exact hrho r hr hrden ((hr.dvd_mul.mp hpm).resolve_right hres)

/-- The prime 67 is excluded because 11 divides 66 and is a nonsquare modulo 71. -/
private theorem avoids67 {q : ℕ} (hq : q.Prime)
    (hpred : ∀ r : ℕ, r.Prime → r ∣ q - 1 →
      ∃ b : ℕ, ¬ 71 ∣ b ∧ b ^ 2 ≡ r [MOD 71]) :
    ¬ q ∣ 67 := by
  intro hd
  have h : q = 67 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hd
  subst q
  obtain ⟨b, _, hb⟩ := hpred 11 (by decide) (by decide)
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_ofNat] at hb
  exact (by decide : ∀ x : ZMod 71, x ^ 2 ≠ 11) _ hb

/-- Writing `D = P - 1`, we have `M = (2 * D + 1) ^ 2 + 67 * v ^ 2 * (D + 1) * D`.
If a prime divisor of `M` also divides `v`, then its square divides both terms. -/
private theorem avoidsV {D M A v q : ℕ} (hsq : Squarefree M)
    (hM : M = A * (D + 1) * D + 1) (hv : A = 67 * v ^ 2 + 4)
    (hq : q.Prime) (hqm : q ∣ M) :
    ¬ q ∣ v := by
  intro hd
  have h : M = (2 * D + 1) ^ 2 + 67 * v ^ 2 * (D + 1) * D := by
    rw [hM, hv]
    ring
  have hterm : q ^ 2 ∣ 67 * v ^ 2 * (D + 1) * D :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd 2) 67) (D + 1)) D
  rw [h] at hqm
  have hlin : q ∣ 2 * D + 1 := hq.dvd_of_dvd_pow
    ((Nat.dvd_add_iff_left (dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hterm)).mpr hqm)
  apply Nat.squarefree_iff_prime_squarefree.mp hsq q hq
  rw [← pow_two, h]
  exact dvd_add (pow_dvd_pow_of_dvd hlin 2) hterm

/-- The discriminant of `A * P * (P - 1) + 1` is `4757 * (u * v) ^ 2`.
Both factors in the denominator of our square root are units modulo `q`. -/
private theorem discriminantRoot {D M A u v q : ℕ} (hsq : Squarefree M)
    (hM : M = A * (D + 1) * D + 1) (hu : A = 71 * u ^ 2)
    (hv : A - 4 = 67 * v ^ 2) (hq : q.Prime) (hqm : q ∣ M) (hq67 : ¬q ∣ 67) :
    ∃ a : ℕ, ¬ q ∣ a ∧ a ^ 2 ≡ 4757 [MOD q] := by
  letI : Fact q.Prime := ⟨hq⟩
  have hqA : ¬ q ∣ A := avoidsFactor (b := (D + 1) * D) hq (by rwa [← mul_assoc, ← hM])
  have hq71 : ¬ q ∣ 71 := fun hd => hqA (hu.symm ▸ dvd_mul_of_dvd_left hd (u ^ 2))
  have hqu : ¬ q ∣ u := by
    intro hd
    apply hqA
    rw [hu]
    exact dvd_mul_of_dvd_right (dvd_trans hd (dvd_pow_self u (by decide : 2 ≠ 0))) 71
  have hu0 : u ≠ 0 := by
    intro h
    exact hqu (by rw [h]; exact dvd_zero q)
  have hu2 : 0 < u ^ 2 := Nat.pow_pos (Nat.pos_of_ne_zero hu0)
  have hv' : A = 67 * v ^ 2 + 4 := Nat.eq_add_of_sub_eq (by omega) hv
  have hqv := avoidsV hsq hM hv' hq hqm
  have hne : ((4757 : ℕ) : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, show (4757 : ℕ) = 71 * 67 by decide, hq.dvd_mul]
    exact not_or.mpr ⟨hq71, hq67⟩
  apply rootNat hne
  have hdisc : (A * (2 * D + 1)) ^ 2 = 4 * A * M + 4757 * (u * v) ^ 2 := by
    calc
      _ = 4 * A * M + A * (67 * v ^ 2) := by rw [hM, hv']; ring
      _ = _ := by rw [hu]; ring
  have hz := congrArg (fun n : ℕ => (n : ZMod q)) hdisc
  dsimp only at hz
  push_cast at hz ⊢
  rw [(ZMod.natCast_eq_zero_iff M q).mpr hqm, mul_zero, zero_add] at hz
  have huv : (u : ZMod q) * v ≠ 0 :=
    mul_ne_zero ((ZMod.natCast_eq_zero_iff u q).not.mpr hqu)
      ((ZMod.natCast_eq_zero_iff v q).not.mpr hqv)
  refine ⟨((A : ZMod q) * (2 * D + 1)) / (u * v), ?_⟩
  rw [← pow_two, div_pow, eq_div_iff (pow_ne_zero 2 huv)]
  exact hz.symm

/-- The two local square conditions needed for the sieve.
No size bound on `P` or coprimality condition on `c` and `ρ` is needed. -/
theorem localSquares (P M A u v c ρ : ℕ) (hP : P.Prime)
    (hsq : Squarefree (P * M)) (_hodd : Odd (P * M))
    (hshift : ∀ q : ℕ, q.Prime → q ∣ M → q - 1 ∣ 3 * (P * M - 1))
    (hM : M = A * P * (P - 1) + 1) (hu : A = 71 * u ^ 2) (hv : A - 4 = 67 * v ^ 2)
    (_hρ : 0 < ρ) (he : c * Nat.totient (P * M) = ρ * (P * M - 1))
    (hrho : ∀ r : ℕ, r.Prime → r ∣ ρ → r ∣ P - 1 →
      ∃ a : ℕ, ¬ 71 ∣ a ∧ a ^ 2 ≡ r [MOD 71]) :
    ∀ q : ℕ, q.Prime → q ∣ M →
      (∃ a : ℕ, ¬ q ∣ a ∧ a ^ 2 ≡ 4757 [MOD q]) ∧
      (∀ r : ℕ, r.Prime → r ∣ q - 1 → ∃ b : ℕ, ¬ 71 ∣ b ∧ b ^ 2 ≡ r [MOD 71]) := by
  intro q hq hqm
  have hpred := predecessorRoots hP hsq hM hu he hrho hq hqm (hshift q hq hqm)
  have hD : M = A * (P - 1 + 1) * (P - 1) + 1 := by rw [Nat.sub_add_cancel hP.pos, hM]
  have hMsq : Squarefree M := hsq.squarefree_of_dvd (dvd_mul_left M P)
  exact ⟨discriminantRoot hMsq hD hu hv hq hqm (avoids67 hq hpred), hpred⟩

end PellObstruction

/- AGOH-CHECK -/
theorem _root_.AgohLock.locked_LocalSquares : _root_.AgohLock.LocalSquares :=
  @_root_.PellObstruction.localSquares
#print axioms _root_.AgohLock.locked_LocalSquares
