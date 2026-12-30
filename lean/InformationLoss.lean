import Mathlib.Data.Real.Basic
import Mathlib.Order.Lattice
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Find

/- Statement and controls written separately from the proof. -/
namespace AgohLock
set_option autoImplicit false
/-- The bounded-rank lattice optimization in Proposition 10, through (17). -/
def InformationLossMinimum.{u} : Prop :=
  ∀ (α : Type u) [Lattice α] (r : α → ℕ) (d : ℕ)
      (e c : α → ℝ) (s : ℝ) (C : α → Prop),
    StrictMono r →
    (∀ X : α, r X ≤ d) →
    Monotone e →
    (∀ X Y : α, X ≤ Y → e Y - e X ≤ (r Y : ℝ) - (r X : ℝ)) →
    (∀ X Y : α, e X + e Y ≤ e (X ⊓ Y) + e (X ⊔ Y)) →
    (∀ X : α, C X → s - c X ≤ e X) →
    (∀ X : α,
      (∃ Y : α, X < Y ∧ r Y = r X + 1 ∧ e Y = e X + 1) ∨
      (∃ Y : α, Y < X ∧ e Y = e X) ∨
      (C X ∧ e X = s - c X)) →
    ∀ V : α, ∃ R : α,
      C R ∧ e R = s - c R ∧
      s - e V = c R + (r R : ℝ) - (r (R ⊓ V) : ℝ) ∧
      ∀ T : α, C T → s - e V ≤ c T + (r T : ℝ) - (r (T ⊓ V) : ℝ)

/- Calibration on the two-point chain. The value function is the real rank,
   the rank bound and total are one, and every cost is zero. -/
def ilBoolRank (X : Bool) : ℕ := if X then 1 else 0

abbrev ilBoolValue (X : Bool) : ℝ := (ilBoolRank X : ℝ)

abbrev ilBoolCost (_X : Bool) : ℝ := 0

def ilBoolCore : Prop :=
  StrictMono ilBoolRank ∧
  (∀ X : Bool, ilBoolRank X ≤ 1) ∧
  Monotone ilBoolValue ∧
  (∀ X Y : Bool, X ≤ Y →
    ilBoolValue Y - ilBoolValue X ≤ (ilBoolRank Y : ℝ) - (ilBoolRank X : ℝ)) ∧
  (∀ X Y : Bool, ilBoolValue X + ilBoolValue Y ≤
    ilBoolValue (X ⊓ Y) + ilBoolValue (X ⊔ Y))

def ilBoolBound (C : Bool → Prop) : Prop :=
  ∀ X : Bool, C X → (1 : ℝ) - ilBoolCost X ≤ ilBoolValue X

def ilBoolMoves (C : Bool → Prop) : Prop :=
  ∀ X : Bool,
    (∃ Y : Bool, X < Y ∧ ilBoolRank Y = ilBoolRank X + 1 ∧
      ilBoolValue Y = ilBoolValue X + 1) ∨
    (∃ Y : Bool, Y < X ∧ ilBoolValue Y = ilBoolValue X) ∨
    (C X ∧ ilBoolValue X = (1 : ℝ) - ilBoolCost X)

def ilBoolMinimum (C : Bool → Prop) : Prop :=
  ∀ V : Bool, ∃ R : Bool,
    C R ∧ ilBoolValue R = (1 : ℝ) - ilBoolCost R ∧
    (1 : ℝ) - ilBoolValue V =
      ilBoolCost R + (ilBoolRank R : ℝ) - (ilBoolRank (R ⊓ V) : ℝ) ∧
    ∀ T : Bool, C T → (1 : ℝ) - ilBoolValue V ≤
      ilBoolCost T + (ilBoolRank T : ℝ) - (ilBoolRank (T ⊓ V) : ℝ)

theorem ilBoolCoreHolds : ilBoolCore := by
  have hs : StrictMono ilBoolRank := by
    intro X Y h
    cases X <;> cases Y <;> revert h <;> decide
  refine ⟨hs, ?_, ?_, ?_, ?_⟩
  · intro X
    cases X <;> decide
  · intro X Y h
    exact Nat.cast_le.mpr (hs.monotone h)
  · intro X Y _
    exact le_rfl
  · intro X Y
    rcases le_total X Y with h | h
    · rw [inf_eq_left.mpr h, sup_eq_right.mpr h]
    · rw [inf_eq_right.mpr h, sup_eq_left.mpr h, add_comm]

theorem ilBoolMovesHold (C : Bool → Prop) (ht : C true) : ilBoolMoves C := by
  intro X
  cases X
  · left
    refine ⟨true, by decide, by decide, ?_⟩
    norm_num [ilBoolValue, ilBoolRank]
  · right
    right
    refine ⟨ht, ?_⟩
    norm_num [ilBoolCost, ilBoolValue, ilBoolRank]

/-- The controls are literal specializations of the locked proposition. -/
example (C : Bool → Prop) (h : InformationLossMinimum.{0}) (hc : ilBoolCore)
    (hb : ilBoolBound C) (hm : ilBoolMoves C) : ilBoolMinimum C :=
  h Bool ilBoolRank 1 ilBoolValue ilBoolCost 1 C hc.1 hc.2.1 hc.2.2.1
    hc.2.2.2.1 hc.2.2.2.2 hb hm

/-- All hypotheses hold together and the stated optimum is attained. -/
example :
    ilBoolCore ∧ ilBoolBound (fun X => X = true) ∧
    ilBoolMoves (fun X => X = true) ∧ ilBoolMinimum (fun X => X = true) := by
  refine ⟨ilBoolCoreHolds, ?_, ilBoolMovesHold _ rfl, ?_⟩
  · intro X hx
    subst X
    norm_num [ilBoolCost, ilBoolValue, ilBoolRank]
  · intro V
    refine ⟨true, rfl, ?_, ?_, ?_⟩
    · norm_num [ilBoolCost, ilBoolValue, ilBoolRank]
    · cases V <;> norm_num [ilBoolCost, ilBoolValue, ilBoolRank]
    · intro T ht
      subst T
      cases V <;> norm_num [ilBoolCost, ilBoolValue, ilBoolRank]

/-- Dropping the structured-element bound alone allows a false minimum. -/
example :
    ilBoolCore ∧ ilBoolMoves (fun _ => True) ∧
    ¬ ilBoolBound (fun _ => True) ∧ ¬ ilBoolMinimum (fun _ => True) := by
  refine ⟨ilBoolCoreHolds, ilBoolMovesHold _ trivial, ?_, ?_⟩
  · intro hb
    have h := hb false trivial
    norm_num [ilBoolCost, ilBoolValue, ilBoolRank] at h
  · intro hmin
    obtain ⟨_, _, _, _, h⟩ := hmin false
    have hbad := h false trivial
    norm_num [ilBoolCost, ilBoolValue, ilBoolRank] at hbad
end AgohLock

/- Proof and specialization -/
/- The arithmetic minimum: a finite-height lattice argument.
The geometric alternatives and the information inequalities are explicit
hypotheses. All rank differences are taken after casting to the reals.
-/
set_option autoImplicit false
namespace ArithmeticInformation
universe u v

/-- Optimization from the three alternatives for a hidden subspace. -/
theorem minimum (α : Type u) [Lattice α] (r : α → ℕ) (d : ℕ)
    (e c : α → ℝ) (s : ℝ) (C : α → Prop)
    (hr : StrictMono r) (hd : ∀ X, r X ≤ d)
    (he : Monotone e)
    (hstep : ∀ X Y, X ≤ Y → e Y - e X ≤ (r Y : ℝ) - (r X : ℝ))
    (hsuper : ∀ X Y, e X + e Y ≤ e (X ⊓ Y) + e (X ⊔ Y))
    (hcost : ∀ X, C X → s - c X ≤ e X)
    (halt : ∀ X,
      (∃ Y, X < Y ∧ r Y = r X + 1 ∧ e Y = e X + 1) ∨
      (∃ Y, Y < X ∧ e Y = e X) ∨ (C X ∧ e X = s - c X))
    (V : α) :
    ∃ R, C R ∧ e R = s - c R ∧
      s - e V = c R + (r R : ℝ) - (r (R ⊓ V) : ℝ) ∧
      ∀ T, C T → s - e V ≤ c T + (r T : ℝ) - (r (T ⊓ V) : ℝ) := by
  classical
  have bound : ∀ T, C T → s - e V ≤ c T + (r T : ℝ) - (r (T ⊓ V) : ℝ) := by
    intro T hT
    have a := hstep (T ⊓ V) T inf_le_left
    have b : e (T ⊓ V) ≤ e V := he inf_le_right
    linarith only [a, b, hcost T hT]
  let P : ℕ → Prop := fun n => ∃ X, X ≤ V ∧ e X = e V ∧ r X = n
  have hP : ∃ n, P n := ⟨r V, V, le_rfl, rfl, rfl⟩
  obtain ⟨U, hUV, hU, rU⟩ := Nat.find_spec hP
  have small : ∀ X, X ≤ V → e X = e V → r U ≤ r X := by
    intro X hXV hx
    rw [rU]
    exact Nat.find_min' hP ⟨X,hXV,hx,rfl⟩
  let Q : ℕ → Prop := fun n =>
    ∃ X, U ≤ X ∧ e X - e U = (r X : ℝ) - (r U : ℝ) ∧ r X = n
  have qU : Q (r U) := ⟨U, le_rfl, by simp, rfl⟩
  obtain ⟨R, hUR, hR, rR⟩ := Nat.findGreatest_spec (hd U) qU
  have big : ∀ X, U ≤ X → e X - e U = (r X : ℝ) - (r U : ℝ) → r X ≤ r R := by
    intro X hX hx
    rw [rR]
    exact Nat.le_findGreatest (hd X) ⟨X,hX,hx,rfl⟩
  have tight : C R ∧ e R = s - c R := by
    rcases halt R with ⟨Y, hRY, ry, ey⟩ | ⟨T, hTR, et⟩ | h
    · have ry' : (r Y : ℝ) = (r R : ℝ) + 1 := by rw [ry, Nat.cast_add, Nat.cast_one]
      have claim := big Y (hUR.trans hRY.le) (by linarith only [ry', ey, hR])
      exact (not_lt_of_ge claim (hr hRY)).elim
    · have a : e (U ⊓ T) ≤ e U := he inf_le_left
      have b : e (U ⊔ T) ≤ e R := he (sup_le hUR hTR.le)
      have same : e (U ⊓ T) = e V := by
        linarith only [a, b, hsuper U T, et, hU]
      have rr := small (U ⊓ T) (le_trans inf_le_left hUV) same
      have eq : U ⊓ T = U :=
        eq_of_le_of_not_lt inf_le_left (fun hlt => not_lt_of_ge rr (hr hlt))
      have hUT : U ≤ T := inf_eq_left.mp eq
      have lt' : (r T : ℝ) < (r R : ℝ) := Nat.cast_lt.mpr (hr hTR)
      exfalso
      linarith only [hstep U T hUT, lt', hR, et]
    · exact h
  have hrm : (r U : ℝ) ≤ (r (R ⊓ V) : ℝ) :=
    Nat.cast_le.mpr (hr.monotone (le_inf hUR hUV))
  refine ⟨R, tight.1, tight.2, ?_, bound⟩
  exact le_antisymm (bound R tight.1) (by linarith only [hrm, hU, hR, tight.2])

open Module

/-- The rank difference equals the dimension of the restricted image. -/
theorem rankIdentity {E : Type u} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {F : Type v} [AddCommGroup F] [Module ℝ F] (A : E →ₗ[ℝ] F) (T : Submodule ℝ E) :
    (finrank ℝ (T.map A) : ℝ) =
      (finrank ℝ T : ℝ) - (finrank ℝ (T ⊓ A.ker : Submodule ℝ E) : ℝ) := by
  have nk := (A.domRestrict T).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at nk
  have h := (Submodule.comapSubtypeEquivOfLe
    (show (T ⊓ A.ker : Submodule ℝ E) ≤ T from inf_le_left)).finrank_eq
  rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq] at h
  rw [h] at nk
  have h' := congrArg (fun n : ℕ => (n : ℝ)) nk
  simp only [Nat.cast_add] at h'
  exact eq_sub_of_add_eq h'

/-- The minimum formula for a real linear observation. The lattice and
rank hypotheses now follow from the vector space structure. -/
theorem linearMinimum {E : Type u} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {F : Type v} [AddCommGroup F] [Module ℝ F] (A : E →ₗ[ℝ] F)
    (e c : Submodule ℝ E → ℝ) (s : ℝ) (C : Submodule ℝ E → Prop)
    (he : Monotone e)
    (hstep : ∀ X Y : Submodule ℝ E, X ≤ Y →
       e Y - e X ≤ (finrank ℝ Y : ℝ) - (finrank ℝ X : ℝ))
    (hsuper : ∀ X Y, e X + e Y ≤ e (X ⊓ Y) + e (X ⊔ Y))
    (hcost : ∀ X, C X → s - c X ≤ e X)
    (halt : ∀ X : Submodule ℝ E,
      (∃ Y : Submodule ℝ E, X < Y ∧ finrank ℝ Y = finrank ℝ X + 1 ∧ e Y = e X + 1) ∨
      (∃ Y, Y < X ∧ e Y = e X) ∨ (C X ∧ e X = s - c X)) :
    ∃ R, C R ∧ e R = s - c R ∧
      s - e A.ker = c R + (finrank ℝ (R.map A) : ℝ) ∧
      ∀ T, C T → s - e A.ker ≤ c T + (finrank ℝ (T.map A) : ℝ) := by
  obtain ⟨R, hC, heR, hmin, hle⟩ :=
    minimum (Submodule ℝ E) (fun X => finrank ℝ X) (finrank ℝ E) e c s C
      Submodule.finrank_strictMono (fun X => X.finrank_le)
      he hstep hsuper hcost halt A.ker
  refine ⟨R, hC, heR, ?_, ?_⟩
  · rw [rankIdentity, ← add_sub_assoc]
    exact hmin
  · intro T hT
    rw [rankIdentity, ← add_sub_assoc]
    exact hle T hT

end ArithmeticInformation

/- Statement binding -/
theorem _root_.AgohLock.locked_InformationLossMinimum : _root_.AgohLock.InformationLossMinimum :=
  @_root_.ArithmeticInformation.minimum
#print axioms _root_.AgohLock.locked_InformationLossMinimum
