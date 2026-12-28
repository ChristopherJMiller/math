import Mathlib.Tactic

/- AGOH-LOCK: statements elaborated before any author declaration. -/
namespace AgohLock
set_option autoImplicit false
def DualDetection : Prop :=
  ∀ (I J Q T : Type) [Fintype I] [Fintype J] [Fintype Q] [Fintype T] [DecidableEq I]
    (Jrow : J → I → ZMod 2) (X : Q → I → ZMod 2)
    (W : J → T → ZMod 2) (V : Q → T → ZMod 2) (Z : I → T → ZMod 2),
    (∀ i p : I, (∑ t : T, Z p t * ((∑ j : J, Jrow j i * W j t) +
      (∑ q : Q, X q i * V q t))) = if i = p then 1 else 0) →
    ∀ x : I → ZMod 2,
      (∀ j : J, (∑ i : I, Jrow j i * x i) = 0) →
      (∀ t : T, (∑ q : Q, V q t * (∑ i : I, X q i * x i)) = 0) →
      ∀ p : I, x p = 0

-- Two inputs and two outputs, with one row in each family.
def firstRow (_ : Unit) (i : Fin 2) : ZMod 2 := if i = 0 then 1 else 0
def secondRow (_ : Unit) (i : Fin 2) : ZMod 2 := if i = 1 then 1 else 0
def readout (p t : Fin 2) : ZMod 2 := if p = t then 1 else 0

def sampleIdentity : Prop :=
  ∀ i p : Fin 2, (∑ t : Fin 2, readout p t *
    ((∑ j : Unit, firstRow j i * firstRow j t) +
     (∑ q : Unit, secondRow q i * secondRow q t))) = if i = p then 1 else 0

-- Positive control with Jrow = W = firstRow and X = V = secondRow.
example : sampleIdentity ∧
    (∀ j : Unit, (∑ i : Fin 2, firstRow j i * 0) = 0) ∧
    (∀ t : Fin 2, (∑ q : Unit, secondRow q t * (∑ i : Fin 2, secondRow q i * 0)) = 0) := by
  simp [sampleIdentity, readout, Fin.forall_fin_two, Fin.sum_univ_two,
    Fintype.sum_unique, firstRow, secondRow]

-- Dropping the second vanishing test allows the nonzero vector (0,1).
example : sampleIdentity ∧
    (∀ j : Unit, (∑ i : Fin 2, firstRow j i * secondRow () i) = 0) ∧
    (∑ q : Unit, secondRow q 1 * (∑ i : Fin 2, secondRow q i * secondRow () i)) ≠ 0 ∧
    secondRow () 1 ≠ 0 := by
  simp [sampleIdentity, readout, Fin.forall_fin_two, Fin.sum_univ_two,
    Fintype.sum_unique, firstRow, secondRow]
end AgohLock

/- AGOH-SOURCE -/
theorem dualDetection (I J Q T : Type) [Fintype I] [Fintype J] [Fintype Q] [Fintype T]
    [DecidableEq I] (Jrow : J → I → ZMod 2) (X : Q → I → ZMod 2)
    (W : J → T → ZMod 2) (V : Q → T → ZMod 2) (Z : I → T → ZMod 2)
    (h : ∀ i p : I, (∑ t : T, Z p t * ((∑ j : J, Jrow j i * W j t) +
      (∑ q : Q, X q i * V q t))) = if i = p then 1 else 0)
    (x : I → ZMod 2) (hj : ∀ j : J, (∑ i : I, Jrow j i * x i) = 0)
    (hv : ∀ t : T, (∑ q : Q, V q t * (∑ i : I, X q i * x i)) = 0)
    (p : I) : x p = 0 := by
  have swap {B : Type} [Fintype B] (U : B → I → ZMod 2) (b : B → ZMod 2) :
      (∑ i, (∑ j, U j i * b j) * x i) = ∑ j, b j * (∑ i, U j i * x i) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  calc
    x p = ∑ i : I, (if i = p then (1 : ZMod 2) else 0) * x i := by simp
    _ = ∑ t : T, Z p t * ((∑ j, W j t * (∑ i, Jrow j i * x i)) +
          (∑ q, V q t * (∑ i, X q i * x i))) := by
      simp_rw [← h, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.mul_sum]
      simp only [add_mul, Finset.sum_add_distrib]
      rw [swap Jrow (fun j => W j t), swap X (fun q => V q t)]
    _ = 0 := by simp [hj,hv]

/- AGOH-CHECK -/
theorem _root_.AgohLock.locked_DualDetection : _root_.AgohLock.DualDetection :=
  @_root_.dualDetection
#print axioms _root_.AgohLock.locked_DualDetection
