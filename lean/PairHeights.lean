import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.ModEq

/- AGOH-LOCK: statements elaborated before any author declaration. -/
namespace AgohLock
set_option autoImplicit false
/-- Scale the ordinary residue height by N. The subtraction is in ℤ. -/
def pairLockJ (N z : ℕ) : ℤ :=
  (∑ p ∈ N.primeFactors, ((N / p : ℕ) : ℤ) * ((z % p : ℕ) : ℤ)) - (z : ℤ)

abbrev pairLockValues (N q r : ℕ) : Prop :=
  let x : ℕ := N / q - N / r
  let y : ℕ := N / q + (q - 1) * (N / r)
  let J : ℕ → ℤ := pairLockJ N
  let K : ℤ := J (N - 1)
  0 < x ∧ x < y ∧ y < N ∧ (q - 1) * x + y = N ∧
  J x = (N : ℤ) ∧ J (x - 1) = K ∧ J y = 0 ∧ J (y - 1) = K - (N : ℤ)

/-- Only q and r are required to satisfy the cofactor congruence. -/
def PairHeights : Prop :=
  ∀ (N q r : ℕ), 1 < N → Squarefree N →
    q ∈ N.primeFactors → r ∈ N.primeFactors → q < r →
    (N / q) % q = 1 → (N / r) % r = 1 → pairLockValues N q r

-- At 30 the two points are 4 and 22, with endpoint height 30.
example : 1 < (30 : ℕ) ∧ Squarefree (30 : ℕ) ∧
    3 ∈ (30 : ℕ).primeFactors ∧ 5 ∈ (30 : ℕ).primeFactors ∧ (3 : ℕ) < 5 ∧
    (30 / 3 : ℕ) % 3 = 1 ∧ (30 / 5 : ℕ) % 5 = 1 ∧
    pairLockJ 30 29 = 30 ∧ pairLockValues 30 3 5 := by decide +kernel

-- At 255 the third prime fails its row and the endpoint height differs from N.
example : 1 < (255 : ℕ) ∧ Squarefree (255 : ℕ) ∧
    3 ∈ (255 : ℕ).primeFactors ∧ 5 ∈ (255 : ℕ).primeFactors ∧ (3 : ℕ) < 5 ∧
    (255 / 3 : ℕ) % 3 = 1 ∧ (255 / 5 : ℕ) % 5 = 1 ∧
    17 ∈ (255 : ℕ).primeFactors ∧ (255 / 17 : ℕ) % 17 ≠ 1 ∧
    pairLockJ 255 254 = 360 ∧ pairLockValues 255 3 5 := by decide +kernel

-- Omitting the q row allows J(x) = 140 at N = 105.
example : 1 < (105 : ℕ) ∧ Squarefree (105 : ℕ) ∧
    3 ∈ (105 : ℕ).primeFactors ∧ 5 ∈ (105 : ℕ).primeFactors ∧ (3 : ℕ) < 5 ∧
    (105 / 3 : ℕ) % 3 ≠ 1 ∧ (105 / 5 : ℕ) % 5 = 1 ∧
    pairLockJ 105 (105 / 3 - 105 / 5) = 140 ∧ ¬ pairLockValues 105 3 5 := by decide +kernel

-- Omitting the r row allows J(x) = 99 at N = 165.
example : 1 < (165 : ℕ) ∧ Squarefree (165 : ℕ) ∧
    3 ∈ (165 : ℕ).primeFactors ∧ 5 ∈ (165 : ℕ).primeFactors ∧ (3 : ℕ) < 5 ∧
    (165 / 3 : ℕ) % 3 = 1 ∧ (165 / 5 : ℕ) % 5 ≠ 1 ∧
    pairLockJ 165 (165 / 3 - 165 / 5) = 99 ∧ ¬ pairLockValues 165 3 5 := by decide +kernel
end AgohLock

/- AGOH-SOURCE -/
namespace Reflection

private def digitTerm (N z p : ℕ) : ℤ :=
  ((N / p : ℕ) : ℤ) * ((z % p : ℕ) : ℤ)

private def height (N z : ℕ) : ℤ :=
  (∑ p ∈ N.primeFactors, digitTerm N z p) - (z : ℤ)

private theorem offDiagonal {N p s : ℕ} (hp : p ∈ N.primeFactors)
    (hs : s ∈ N.primeFactors) (hne : p ≠ s) : N / s ≡ 0 [MOD p] := by
  obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hsp, hsd, _⟩ := Nat.mem_primeFactors.mp hs
  have hc := (Nat.coprime_primes hsp hpp).mpr hne.symm
  exact Nat.modEq_zero_iff_dvd.mpr ((Nat.dvd_div_iff_mul_dvd hsd).mpr
    (hc.mul_dvd_of_dvd_of_dvd hsd hpd))

private theorem sumPair {N q r : ℕ} (hq : q ∈ N.primeFactors)
    (hr : r ∈ N.primeFactors) (hne : q ≠ r) (f : ℕ → ℤ)
    (hf : ∀ p ∈ N.primeFactors, p ≠ q → p ≠ r → f p = 0) :
    ∑ p ∈ N.primeFactors, f p = f q + f r := by
  have hsub : ({q, r} : Finset ℕ) ⊆ N.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hq
    · exact hr
  rw [← Finset.sum_pair hne (f := f)]
  symm
  apply Finset.sum_subset hsub
  intro p hp h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  exact hf p hp h.1 h.2

/-- An active digit loses a full copy of N relative to the endpoint subtraction. -/
private theorem active {N z p : ℕ} (hN : 1 < N) (hz : 0 < z)
    (hp : p ∈ N.primeFactors) (ha : 0 < z % p) :
    digitTerm N (z - 1) p - digitTerm N (N - 1) p = digitTerm N z p - N := by
  obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
  have hn : N ≡ p [MOD p] := hpd.modEq_zero_nat.trans Nat.modulus_modEq_zero.symm
  have hzn : (z - 1) % p = z % p - 1 :=
    Eq.trans ((Nat.mod_modEq z p).symm.sub_right hz ha)
      (Nat.mod_eq_of_lt (by have := Nat.mod_lt z hpp.pos; omega))
  have hnn : (N - 1) % p = p - 1 :=
    Eq.trans (hn.sub_right hN.le hpp.one_lt.le)
      (Nat.mod_eq_of_lt (Nat.sub_lt hpp.pos Nat.one_pos))
  unfold digitTerm
  rw [hzn, hnn, Nat.cast_sub ha, Nat.cast_sub hpp.one_lt.le, ← mul_sub,
    sub_sub_sub_cancel_right, mul_sub, ← Nat.cast_mul _ p, Nat.div_mul_cancel hpd]

/-- Two active coordinates determine both the height and its preceding value. -/
private theorem heightPair {N q r z : ℕ} (hN : 1 < N)
    (hq : q ∈ N.primeFactors) (hr : r ∈ N.primeFactors) (hne : q ≠ r)
    (hz : 0 < z) (hqa : 0 < z % q) (hra : 0 < z % r)
    (hoff : ∀ p ∈ N.primeFactors, p ≠ q → p ≠ r → z ≡ 0 [MOD p]) :
    height N z = digitTerm N z q + digitTerm N z r - z ∧
    height N (z - 1) = height N (N - 1) + height N z - N := by
  have hs := sumPair hq hr hne (digitTerm N z) (by
    intro p hp hpq hpr
    have h0 : z % p = 0 := Nat.mod_eq_zero_of_dvd
      (Nat.modEq_zero_iff_dvd.mp (hoff p hp hpq hpr))
    simp [digitTerm, h0])
  have ht := sumPair hq hr hne
    (fun p => digitTerm N (z - 1) p - digitTerm N (N - 1) p) (by
      intro p hp hpq hpr
      have hn : N ≡ 0 [MOD p] := (Nat.dvd_of_mem_primeFactors hp).modEq_zero_nat
      have h : (z - 1) % p = (N - 1) % p :=
        ((hoff p hp hpq hpr).trans hn.symm).sub_right hz hN.le
      simp [digitTerm, h])
  simp only [Finset.sum_sub_distrib, active hN hz hq hqa, active hN hz hr hra] at ht
  unfold height
  rw [hs, Nat.cast_sub hz, Nat.cast_sub hN.le]
  omega


/-- The four scaled heights for any two increasing prime factors satisfying their
own cofactor congruences. The other coordinates have no cofactor hypotheses. -/
theorem PairHeights (N q r : ℕ) (hN : 1 < N) (_hsq : Squarefree N)
    (hq : q ∈ N.primeFactors) (hr : r ∈ N.primeFactors) (hqr : q < r)
    (hqrow : (N / q) % q = 1) (hrrow : (N / r) % r = 1) :
    let x := N / q - N / r
    let y := N / q + (q - 1) * (N / r)
    let J := fun z : ℕ =>
      (∑ p ∈ N.primeFactors, ((N / p : ℕ) : ℤ) * ((z % p : ℕ) : ℤ)) - (z : ℤ)
    let K := J (N - 1)
    0 < x ∧ x < y ∧ y < N ∧ (q - 1) * x + y = N ∧
      J x = (N : ℤ) ∧ J (x - 1) = K ∧ J y = 0 ∧ J (y - 1) = K - (N : ℤ) := by
  intro x y J K
  obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
  have hq1 := hqp.one_lt
  have her : 0 < N / r := Nat.div_pos (Nat.le_of_dvd (by omega) hrd) hrp.pos
  have he : N / r < N / q := by
    apply Nat.lt_of_mul_lt_mul_left (a := q)
    rw [Nat.mul_div_cancel' hqd]
    exact (Nat.mul_lt_mul_of_pos_right hqr her).trans_eq (Nat.mul_div_cancel' hrd)
  have hx : 0 < x := Nat.sub_pos_of_lt he
  have hxy : x < y := (Nat.sub_lt (her.trans he) her).trans_le (Nat.le_add_right _ _)
  have hy := hx.trans hxy
  have hrel : (q - 1) * x + y = N := calc
    _ = N / q + (q - 1) * (x + N / r) := by rw [Nat.mul_add]; unfold y; omega
    _ = N := by
      rw [show x + N / r = N / q from Nat.sub_add_cancel he.le,
        Nat.sub_mul, Nat.mul_div_cancel' hqd, Nat.one_mul]
      have := Nat.div_le_self N q
      omega
  have hyN : y < N := by
    have := Nat.mul_pos (show 0 < q - 1 by omega) hx
    omega
  refine ⟨hx, hxy, hyN, hrel, ?_⟩
  have hqq : N / q ≡ 1 [MOD q] := hqrow.trans (Nat.mod_eq_of_lt hq1).symm
  have hrr : N / r ≡ 1 [MOD r] := hrrow.trans (Nat.mod_eq_of_lt hrp.one_lt).symm
  have hqr0 := offDiagonal hq hr hqr.ne
  have hrq0 := offDiagonal hr hq hqr.ne.symm
  have hxq : x % q = 1 :=
    Eq.trans (hqq.sub he.le (by decide) hqr0) (Nat.mod_eq_of_lt hq1)
  have hxr : x % r = r - 1 :=
    Eq.trans ((hrq0.trans Nat.modulus_modEq_zero.symm).sub he.le hrp.one_lt.le hrr)
      (Nat.mod_eq_of_lt (Nat.sub_lt hrp.pos Nat.one_pos))
  have hyq : y % q = 1 := by
    have h := hqq.add (hqr0.mul_left (q - 1))
    rw [Nat.mul_zero, Nat.add_zero] at h
    exact Eq.trans h (Nat.mod_eq_of_lt hq1)
  have hyr : y % r = q - 1 := by
    have h := hrq0.add (hrr.mul_left (q - 1))
    rw [Nat.mul_one, Nat.zero_add] at h
    exact Eq.trans h (Nat.mod_eq_of_lt (by omega))
  obtain ⟨hsx, hpx⟩ := heightPair hN hq hr hqr.ne hx (by omega) (by omega) (by
    intro p hp hpq hpr
    exact (offDiagonal hp hq hpq).sub he.le (le_refl 0) (offDiagonal hp hr hpr))
  obtain ⟨hsy, hpy⟩ := heightPair hN hq hr hqr.ne hy (by omega) (by omega) (by
    intro p hp hpq hpr
    have h := (offDiagonal hp hq hpq).add ((offDiagonal hp hr hpr).mul_left (q - 1))
    rwa [Nat.mul_zero, Nat.add_zero] at h)
  have hxval : height N x = N := by
    rw [hsx]
    unfold digitTerm
    rw [hxq, hxr, Nat.cast_one, mul_one, Nat.cast_sub hrp.one_lt.le, Nat.cast_one,
      mul_sub, mul_one, ← Nat.cast_mul, Nat.div_mul_cancel hrd]
    unfold x
    omega
  have hyval : height N y = 0 := by
    rw [hsy]
    unfold digitTerm
    rw [hyq, hyr, Nat.cast_one, mul_one, ← Nat.cast_mul, Nat.mul_comm (N / r), ← Nat.cast_add]
    exact sub_self _
  rw [hxval, add_sub_cancel_right] at hpx
  rw [hyval, add_zero] at hpy
  exact ⟨hxval, hpx, hyval, hpy⟩

end Reflection

/- AGOH-CHECK -/
theorem _root_.AgohLock.locked_PairHeights : _root_.AgohLock.PairHeights :=
  @_root_.Reflection.PairHeights
#print axioms _root_.AgohLock.locked_PairHeights
