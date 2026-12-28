import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- AGOH-LOCK: statements elaborated before any author declaration. -/
namespace AgohLock
set_option autoImplicit false
/-- The two signs in each Vandermonde pair use the same orientation.
    In particular, this uses x+y, not x-y. -/
def CauchyProduct : Prop :=
  ∀ (n : ℕ) (x y : Fin n → ℚ),
    (∀ i j, x i + y j ≠ 0) →
    (Matrix.of (fun i j => (x i + y j)⁻¹)).det *
      (∏ i, ∏ j, (x i + y j)) =
        ∏ i, ∏ j ∈ Finset.Ioi i, ((x j - x i) * (y j - y i))

def CauchyNonsingular : Prop :=
  ∀ (n : ℕ) (x y : Fin n → ℚ),
    (∀ i j, x i + y j ≠ 0) → Function.Injective x → Function.Injective y →
      (Matrix.of (fun i j => (x i + y j)⁻¹)).det ≠ 0

/- Both a sign-sensitive calibration and the repeated-row boundary. -/
example : (!![(1:ℚ)/3, 1/2; 1/5, 1/4]).det * (3*2*5*4) = 2 * (-1) := by
  norm_num [Matrix.det_fin_two]
example : (!![(1:ℚ)/3,1/2;1/3,1/2]).det = 0 := by
  norm_num [Matrix.det_fin_two]
end AgohLock

/- AGOH-SOURCE -/
/-! The Cauchy determinant over the rationals, including the empty matrix. -/

namespace AgohCauchy

open Matrix

/-- Eliminate the leading column of a matrix with unit pivot. -/
private theorem pivot {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℚ)
    (h : A 0 0 = 1) :
    A.det = (Matrix.of fun i j : Fin n =>
      A i.succ j.succ - A i.succ 0 * A 0 j.succ).det := by
  let e : Fin n ⊕ Unit ≃ Fin (n+1) :=
    (Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm
  let D := Matrix.of fun i j : Fin n => A i.succ j.succ
  let B := Matrix.of fun (i : Fin n) (_ : Unit) => A i.succ 0
  let C := Matrix.of fun (_ : Unit) (j : Fin n) => A 0 j.succ
  have he : A.submatrix e e = Matrix.fromBlocks D B C 1 := by
    ext (i | i) (j | j) <;> simp [e, D, B, C, h]
  rw [← Matrix.det_submatrix_equiv_self e A, he, Matrix.det_fromBlocks_one₂₂]
  congr 1
  ext i j
  simp [D, B, C, Matrix.mul_apply]

/-- The part of the full denominator product lying outside the lower-right block. -/
private theorem split_denominator {n : ℕ} (x y : Fin (n+1) → ℚ) :
    (∏ i, ∏ j, (x i + y j)) =
      (∏ i, (x i + y 0)) * (∏ j : Fin n, (x 0 + y j.succ)) *
      (∏ i : Fin n, ∏ j : Fin n, (x i.succ + y j.succ)) := by
  conv_lhs =>
    arg 2
    ext i
    rw [Fin.prod_univ_succ]
  rw [Finset.prod_mul_distrib, Fin.prod_univ_succ
    (fun i => ∏ j : Fin n, (x i + y j.succ)), mul_assoc]

/-- Scaling by the first column and the rest of the first row clears all
denominators touched by the pivot.  This needs no distinctness hypotheses. -/
private theorem step {n : ℕ} (x y : Fin (n+1) → ℚ) (h : ∀ i j, x i + y j ≠ 0) :
    (Matrix.of fun i j => (x i + y j)⁻¹).det *
      ((∏ i, (x i + y 0)) * (∏ j : Fin n, (x 0 + y j.succ))) =
    (∏ i : Fin n, ((x i.succ - x 0) * (y i.succ - y 0))) *
      (Matrix.of fun i j : Fin n => (x i.succ + y j.succ)⁻¹).det := by
  let A := Matrix.of fun i j => (x i + y j)⁻¹
  let r := fun i => x i + y 0
  let c : Fin (n+1) → ℚ := Fin.cons 1 (fun j : Fin n => x 0 + y j.succ)
  let S := diagonal r * A * diagonal c
  have h0 : S 0 0 = 1 := by simp [S, r, c, A, h]
  let D := Matrix.of fun i j : Fin n => (x i.succ + y j.succ)⁻¹
  let u := fun i : Fin n => x i.succ - x 0
  let v := fun j : Fin n => y j.succ - y 0
  have hs : (Matrix.of fun i j : Fin n =>
      S i.succ j.succ - S i.succ 0 * S 0 j.succ) = diagonal u * D * diagonal v := by
    ext i j
    simp [S, r, c, A, D, u, v, h]
    field_simp [h]
    ring
  calc
    _ = S.det := by
      have hc : (∏ j, c j) = ∏ j : Fin n, (x 0 + y j.succ) := by
        rw [Fin.prod_univ_succ]
        simp [c]
      rw [show S = _ from rfl, det_mul, det_mul, det_diagonal, det_diagonal, hc]
      dsimp [r, A]
      ring
    _ = _ := by
      rw [pivot S h0, hs, det_mul, det_mul, det_diagonal, det_diagonal,
        Finset.prod_mul_distrib]
      dsimp [D, u, v]
      ring

/-- Cauchy's identity with all denominators cleared. -/
theorem product (n : ℕ) (x y : Fin n → ℚ) (h : ∀ i j, x i + y j ≠ 0) :
    (Matrix.of (fun i j => (x i + y j)⁻¹)).det *
      (∏ i, ∏ j, (x i + y j)) =
        ∏ i, ∏ j ∈ Finset.Ioi i, ((x j - x i) * (y j - y i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [split_denominator, ← mul_assoc, step x y h, mul_assoc]
    rw [ih (fun i => x i.succ) (fun j => y j.succ) (fun i j => h _ _)]
    conv_rhs => rw [Fin.prod_univ_succ, Fin.prod_Ioi_zero]
    simp only [Fin.prod_Ioi_succ]

/-- A Cauchy matrix with distinct row and column labels is nonsingular. -/
theorem nonsingular (n : ℕ) (x y : Fin n → ℚ) (h : ∀ i j, x i + y j ≠ 0)
    (hx : Function.Injective x) (hy : Function.Injective y) :
    (Matrix.of (fun i j => (x i + y j)⁻¹)).det ≠ 0 := by
  intro hz
  have hp := product n x y h
  rw [hz, zero_mul] at hp
  apply (Finset.prod_ne_zero_iff.mpr ?_) hp.symm
  intro i _
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have hji : j ≠ i := (Finset.mem_Ioi.mp hj).ne'
  exact mul_ne_zero (sub_ne_zero.mpr (hx.ne hji)) (sub_ne_zero.mpr (hy.ne hji))

end AgohCauchy

/- AGOH-CHECK -/
theorem _root_.AgohLock.locked_CauchyProduct : _root_.AgohLock.CauchyProduct :=
  @_root_.AgohCauchy.product
#print axioms _root_.AgohLock.locked_CauchyProduct
theorem _root_.AgohLock.locked_CauchyNonsingular : _root_.AgohLock.CauchyNonsingular :=
  @_root_.AgohCauchy.nonsingular
#print axioms _root_.AgohLock.locked_CauchyNonsingular
