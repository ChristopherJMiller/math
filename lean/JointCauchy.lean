import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- AGOH-LOCK: statements elaborated before any author declaration. -/
namespace AgohLock
set_option autoImplicit false
/-- Each prime has its own choice of rows OR columns, but all primes are
    tested on one matrix and on the same nonzero determinant. -/
def JointCauchy : Prop :=
  ∀ (n r : ℕ) (x y : Fin n → ℤ) (a c : ℤ)
    (M : Matrix (Fin n) (Fin n) ℤ) (S : Finset ℕ),
    c ≠ 0 → Function.Injective x → Function.Injective y →
    (∀ i j, (a - x i - y j) * M i j = c) →
    (∀ q ∈ S, Nat.Prime q ∧ ¬ (q : ℤ) ∣ a ∧ (q : ℤ) ∣ c ∧
      (((∀ j, (q : ℤ) ∣ y j) ∧ r ≤ (Finset.univ.filter (fun i => (q : ℤ) ∣ x i)).card) ∨
       ((∀ i, (q : ℤ) ∣ x i) ∧ r ≤ (Finset.univ.filter (fun j => (q : ℤ) ∣ y j)).card))) →
    M.det ≠ 0 ∧ ((↑(∏ q ∈ S, q) : ℤ) ^ (r^2)) ∣ M.det ∧
      (∏ q ∈ S, q) ^ (r^2) ≤ n.factorial * c.natAbs ^ n

/- With x = (0,3), y = (0,2), a = 7, c = 420,
   the primes 2 and 3 use opposite sides at r = 1. -/
example : ∀ i j : Fin 2,
    ((7:ℤ) - ![0,3] i - ![0,2] j) * !![60,84;105,210] i j = 420 := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num
example : (!![(60:ℤ),84;105,210]).det = 3780 ∧
    (2:ℤ) * 3 ∣ (!![(60:ℤ),84;105,210]).det := by
  norm_num [Matrix.det_fin_two]

/- Without the unit requirement on a, a one by one example has no
   determinant divisibility even though both coordinates vanish mod 3. -/
example : ((3:ℤ)-0-0)*1=3 ∧ (3:ℤ) ∣ 3 ∧ ¬ (3:ℤ) ∣ 1 := by decide
end AgohLock

/- AGOH-SOURCE -/
/- Joint Cauchy divisibility for integral data.
   One genuine determinant is used at all primes. -/

namespace AgJoint

open Finset Matrix

set_option maxHeartbeats 1200000

/-- One condensation step, with all denominators cleared in the integers. -/
private theorem pivot {n : ℕ} (x y : Fin (n+1) → ℤ) (a c : ℤ)
    (M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (he : ∀ i j, (a - x i - y j) * M i j = c) :
    (∏ i, (a - x i - y 0)) * (∏ j, (a - x 0 - y j)) * M.det =
      (a - x 0 - y 0) * c *
      (∏ i : Fin n, (x i.succ - x 0)) *
      (∏ j : Fin n, (y j.succ - y 0)) *
      (M.submatrix Fin.succ Fin.succ).det := by
  let D : Fin (n+1) → ℤ := fun i => a - x i - y 0
  let E : Fin (n+1) → ℤ := fun j => a - x 0 - y j
  let L := Matrix.of fun i j => D i * M i j
  let u : Fin (n+1) → ℤ := fun i => if i = 0 then 0 else -1
  let T := Matrix.of fun i j => L i j + u i * L 0 j
  let Z := Matrix.of fun i j => E j * T i j
  have hL : L.det = (∏ i, D i) * M.det := Matrix.det_mul_column D M
  have hT : T.det = L.det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_const u 0 (by simp [u]) (by intros; rfl)
  have hZ : Z.det = (∏ j, E j) * T.det := Matrix.det_mul_row E T
  have h00 : Z 0 0 = (a - x 0 - y 0) * c := by
    simp only [Z, T, L, u, if_true, Matrix.of_apply, zero_mul, add_zero, D, E, he]
  have hother (i : Fin n) (j : Fin (n+1)) :
      Z i.succ j = (x i.succ - x 0) * (y j - y 0) * M i.succ j := by
    simp only [Z, T, L, u, Fin.succ_ne_zero, if_false, Matrix.of_apply, D, E]
    calc
      _ = (x i.succ - x 0) * (y j - y 0) * M i.succ j +
          (a - x 0 - y 0) * ((a - x i.succ - y j) * M i.succ j -
            (a - x 0 - y j) * M 0 j) := by ring
      _ = _ := by rw [he, he, sub_self, mul_zero, add_zero]
  have hminor : (Z.submatrix Fin.succ Fin.succ).det =
      (∏ i : Fin n, (x i.succ - x 0)) * (∏ j : Fin n, (y j.succ - y 0)) *
      (M.submatrix Fin.succ Fin.succ).det := by
    rw [mul_assoc, ← Matrix.det_mul_row, ← Matrix.det_mul_column]
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, hother, mul_assoc]
  have htop : Z.det = Z 0 0 * (Z.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_column_zero, Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      cases i using Fin.cases with
      | zero => contradiction
      | succ i => simp [hother]
    · simp
  rw [h00, hminor, hZ, hT, hL] at htop
  dsimp only [D, E] at htop
  rw [mul_assoc, mul_left_comm, htop]
  ring

private theorem nonzero {n : ℕ} (x y : Fin n → ℤ) (a c : ℤ)
    (M : Matrix (Fin n) (Fin n) ℤ) (hc : c ≠ 0)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (he : ∀ i j, (a - x i - y j) * M i j = c) :
    M.det ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hminor : (M.submatrix Fin.succ Fin.succ).det ≠ 0 :=
      ih (fun i => x i.succ) (fun j => y j.succ) _
        (hx.comp (Fin.succ_injective n)) (hy.comp (Fin.succ_injective n))
        (fun i j => he i.succ j.succ)
    have hd : a - x 0 - y 0 ≠ 0 := by
      intro hd
      exact hc (by rw [← he 0 0, hd, zero_mul])
    have hx' : (∏ i : Fin n, (x i.succ - x 0)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ =>
        sub_ne_zero.mpr fun h => Fin.succ_ne_zero i (hx h)
    have hy' : (∏ j : Fin n, (y j.succ - y 0)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ =>
        sub_ne_zero.mpr fun h => Fin.succ_ne_zero j (hy h)
    have h := pivot x y a c M he
    intro hm
    rw [hm, mul_zero] at h
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hd hc) hx') hy') hminor h.symm

private theorem coprime_int {q : ℕ} {z : ℤ} (hp : Nat.Prime q)
    (h : ¬ (q : ℤ) ∣ z) : IsCoprime (q : ℤ) z := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
  change Nat.Coprime (↑q : ℤ).natAbs z.natAbs
  simpa using (hp.coprime_iff_not_dvd.mpr (by
    intro hq
    exact h (Int.natAbs_dvd_natAbs.mp (by simpa using hq))) : Nat.Coprime q z.natAbs)

private theorem prod_dvd {q : ℤ} {n : ℕ} (x : Fin n → ℤ) (h : ∀ i, q ∣ x i) :
    q^n ∣ ∏ i, x i := by
  have H : (∏ _ : Fin n, q) ∣ ∏ i, x i :=
    Finset.prod_dvd_prod_of_dvd (fun _ => q) x (fun i _ => h i)
  simpa using H

/-- If all rows and columns collapse modulo q, one condensation step
    produces 2n+1 factors in size n+1. Their sum is a square. -/
private theorem all_rows {q : ℕ} (hp : Nat.Prime q) {n : ℕ}
    (x y : Fin n → ℤ) (a c : ℤ) (M : Matrix (Fin n) (Fin n) ℤ)
    (ha : ¬ (q : ℤ) ∣ a) (hc : (q : ℤ) ∣ c)
    (hx : ∀ i, (q : ℤ) ∣ x i) (hy : ∀ j, (q : ℤ) ∣ y j)
    (he : ∀ i j, (a - x i - y j) * M i j = c) :
    (q : ℤ) ^ (n^2) ∣ M.det := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hminor : (q : ℤ) ^ (n^2) ∣ (M.submatrix Fin.succ Fin.succ).det :=
      ih (fun i => x i.succ) (fun j => y j.succ) _
        (fun i => hx i.succ) (fun j => hy j.succ) (fun i j => he i.succ j.succ)
    have hu (i j : Fin (n+1)) : IsCoprime (q : ℤ) (a - x i - y j) := by
      apply coprime_int hp
      intro hd
      apply ha
      simpa only [sub_add_cancel] using dvd_add (dvd_add hd (hy j)) (hx i)
    have hpiv : IsCoprime (q : ℤ)
        ((∏ i, (a - x i - y 0)) * (∏ j, (a - x 0 - y j))) :=
      IsCoprime.mul_right (IsCoprime.prod_right fun i _ => hu i 0)
        (IsCoprime.prod_right fun j _ => hu 0 j)
    apply hpiv.pow_left.dvd_of_dvd_mul_left
    rw [pivot x y a c M he]
    have hx' := prod_dvd (q := (q : ℤ)) (fun i : Fin n => x i.succ - x 0)
      (fun i => dvd_sub (hx i.succ) (hx 0))
    have hy' := prod_dvd (q := (q : ℤ)) (fun j : Fin n => y j.succ - y 0)
      (fun j => dvd_sub (hy j.succ) (hy 0))
    rw [show (n+1)^2 = 1 + n + n + n^2 by ring, pow_add, pow_add, pow_add, pow_one]
    exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_mul_of_dvd_right hc _) hx') hy') hminor

/-- Expansion at each exceptional row lets q choose *its own* r good rows
    without changing the final determinant. -/
private theorem many_rows {q r : ℕ} (hp : Nat.Prime q) {n : ℕ}
    (x y : Fin n → ℤ) (a c : ℤ) (M : Matrix (Fin n) (Fin n) ℤ)
    (ha : ¬ (q : ℤ) ∣ a) (hc : (q : ℤ) ∣ c)
    (hx : r ≤ (Finset.univ.filter fun i => (q : ℤ) ∣ x i).card)
    (hy : ∀ j, (q : ℤ) ∣ y j)
    (he : ∀ i j, (a - x i - y j) * M i j = c) :
    (q : ℤ) ^ (r^2) ∣ M.det := by
  induction n with
  | zero =>
    have hr : r = 0 := by simpa using hx
    simp [hr]
  | succ n ih =>
    by_cases hall : ∀ i, (q : ℤ) ∣ x i
    · have hr : r ≤ n+1 := by simpa [hall] using hx
      exact dvd_trans (pow_dvd_pow _ (Nat.pow_le_pow_left hr 2))
        (all_rows hp x y a c M ha hc hall hy he)
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hr : r ≤ (Finset.univ.filter fun k : Fin n => (q : ℤ) ∣ x (i.succAbove k)).card := by
      rw [Finset.card_filter, Fin.sum_univ_succAbove _ i, if_neg hi, zero_add] at hx
      rw [Finset.card_filter]
      exact hx
    rw [Matrix.det_succ_row M i]
    refine Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right ?_ _
    exact ih (fun k => x (i.succAbove k)) (fun k => y (j.succAbove k))
      (M.submatrix i.succAbove j.succAbove) hr (fun k => hy _)
      (fun u v => he (i.succAbove u) (j.succAbove v))

private theorem size_bound {n : ℕ} (x y : Fin n → ℤ) (a c : ℤ)
    (M : Matrix (Fin n) (Fin n) ℤ) (hc : c ≠ 0)
    (he : ∀ i j, (a - x i - y j) * M i j = c) :
    M.det.natAbs ≤ n.factorial * c.natAbs ^ n := by
  have hb (i j : Fin n) : |M i j| ≤ |c| := by
    have hd : M i j ∣ c := by rw [← he i j]; exact dvd_mul_left _ _
    have h := Nat.le_of_dvd (Int.natAbs_pos.mpr hc) (Int.natAbs_dvd_natAbs.mpr hd)
    simpa only [Int.natCast_natAbs] using (Nat.cast_le (α := ℤ)).mpr h
  have hz : |M.det| ≤ (n.factorial : ℤ) * |c|^n := by
    rw [Matrix.det_apply]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc
      _ ≤ ∑ _ : Equiv.Perm (Fin n), |c|^n := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hprod : (∏ i, |M (σ i) i|) ≤ ∏ _i : Fin n, |c| :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => hb (σ i) i)
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
          simp [hs, Finset.abs_prod] <;> simpa using hprod
      _ = _ := by simp [Fintype.card_perm]
  exact (Nat.cast_le (α := ℤ)).mp (by
    simpa only [Nat.cast_mul, Nat.cast_pow, Int.natCast_natAbs] using hz)

/-- A single integral Cauchy matrix records all local losses, even when
    different primes choose different rows or different sides. -/
theorem jointCauchy (n r : ℕ) (x y : Fin n → ℤ) (a c : ℤ)
    (M : Matrix (Fin n) (Fin n) ℤ) (S : Finset ℕ)
    (hc : c ≠ 0) (hx : Function.Injective x) (hy : Function.Injective y)
    (he : ∀ i j, (a - x i - y j) * M i j = c)
    (hS : ∀ q ∈ S, Nat.Prime q ∧ ¬ (q : ℤ) ∣ a ∧ (q : ℤ) ∣ c ∧
      (((∀ j, (q : ℤ) ∣ y j) ∧ r ≤ (Finset.univ.filter (fun i => (q : ℤ) ∣ x i)).card) ∨
       ((∀ i, (q : ℤ) ∣ x i) ∧ r ≤ (Finset.univ.filter (fun j => (q : ℤ) ∣ y j)).card))) :
    M.det ≠ 0 ∧ ((↑(∏ q ∈ S, q) : ℤ) ^ (r^2)) ∣ M.det ∧
      (∏ q ∈ S, q) ^ (r^2) ≤ n.factorial * c.natAbs ^ n := by
  have hn := nonzero x y a c M hc hx hy he
  have hd : ((↑(∏ q ∈ S, q) : ℤ) ^ (r^2)) ∣ M.det := by
    rw [Nat.cast_prod, ← Finset.prod_pow]
    apply Finset.prod_dvd_of_coprime
    · intro q hq p hp hne
      have hqp : Nat.Coprime q p := (hS q hq).1.coprime_iff_not_dvd.mpr
        (fun h => hne ((Nat.prime_dvd_prime_iff_eq (hS q hq).1 (hS p hp).1).mp h))
      exact hqp.isCoprime.pow
    · intro q hq
      obtain ⟨hp, ha, hd, hs⟩ := hS q hq
      rcases hs with hs | hs
      · exact many_rows hp x y a c M ha hd hs.2 hs.1 he
      · rw [← Matrix.det_transpose]
        apply many_rows hp y x a c M.transpose ha hd hs.2 hs.1
        intro i j
        rw [Matrix.transpose_apply, sub_right_comm]
        exact he j i
  refine ⟨hn, hd, le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) ?_)
    (size_bound x y a c M hc he)⟩
  simpa only [Int.natAbs_pow, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd

end AgJoint

/- AGOH-CHECK -/
theorem _root_.AgohLock.locked_JointCauchy : _root_.AgohLock.JointCauchy :=
  @_root_.AgJoint.jointCauchy
#print axioms _root_.AgohLock.locked_JointCauchy
