import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib

/- AGOH-LOCK: statements elaborated before any author declaration. -/
namespace AgohLock
set_option autoImplicit false
open scoped BigOperators

def RecoveryBound {V : Type} [AddCommGroup V] [Module ℚ V]
    (E P R : Submodule ℚ V) : Prop :=
  Module.finrank ℚ (E ⊓ R : Submodule ℚ V) ≤ Module.finrank ℚ (P ⊓ R : Submodule ℚ V)

def DimensionRecovery : Prop :=
  ∀ (W V : Type) [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (F : W →ₗ[ℚ] V) (P R : Submodule ℚ V) (G : W →ₗ[ℚ] V),
    Function.Injective G →
    (∀ w : W, G w ∈ P) →
    (∀ w : W, F w - G w ∈ R) →
    RecoveryBound (LinearMap.range F) P R

def WeightedBound {V : Type} [AddCommGroup V] [Module ℚ V]
    (E : Submodule ℚ V) (m : ℕ) (P R : ℕ → Submodule ℚ V)
    (J : Set ℕ) [DecidablePred (fun i : ℕ => i ∈ J)] (l v : ℕ → ℝ) (H : ℝ) : Prop :=
  let d : Submodule ℚ V → ℝ := fun A => (Module.finrank ℚ A : ℝ)
  let p : ℝ := (Module.finrank ℚ V : ℝ)
  (∑ i ∈ Finset.range m,
    (l i * d (R (i + 1)) + v i * (p - d (R i))
      - l i * d (E ⊔ R (i + 1)) - v i * d (P i) + d E * l i))
    ≤ d E * (H + ∑ i ∈ Finset.range m, if i ∈ J then v i else 0)

def WeightedInequality : Prop :=
  ∀ (W V : Type) [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (F : W →ₗ[ℚ] V) (m : ℕ) (P R : ℕ → Submodule ℚ V)
    (G : ℕ → W →ₗ[ℚ] V) (J : Set ℕ) [DecidablePred (fun i : ℕ => i ∈ J)]
    (l v : ℕ → ℝ) (H : ℝ),
    (∀ i : ℕ, i < m → R (i + 1) ≤ R i) →
    (∀ i : ℕ, i < m → P i ⊔ R i = ⊤) →
    (∀ i : ℕ, i < m → i ∉ J → Function.Injective (G i)) →
    (∀ i : ℕ, i < m → i ∉ J → ∀ w : W, G i w ∈ P i) →
    (∀ i : ℕ, i < m → i ∉ J → ∀ w : W, F w - G i w ∈ R i) →
    (∀ i : ℕ, i < m → 0 ≤ v i) →
    0 ≤ H →
    (∀ t : ℕ, t ≤ m → (∑ i ∈ Finset.range t, (l i - v i)) ≤ H) →
    WeightedBound (LinearMap.range F) m P R J l v H

-- A nonempty filtration. Both intersections have dimension one.
example :
    let F : ℚ →ₗ[ℚ] ℚ := LinearMap.id
    let P : ℕ → Submodule ℚ ℚ := fun _ => ⊤
    let R : ℕ → Submodule ℚ ℚ := fun _ => ⊤
    let G : ℕ → ℚ →ₗ[ℚ] ℚ := fun _ => LinearMap.id
    let l : ℕ → ℝ := fun _ => 1
    let v : ℕ → ℝ := fun _ => 1
    let H : ℝ := 0
    (∀ i : ℕ, i < 1 → R (i + 1) ≤ R i) ∧
    (∀ i : ℕ, i < 1 → P i ⊔ R i = ⊤) ∧
    (∀ i : ℕ, i < 1 → i ∉ (∅ : Set ℕ) → Function.Injective (G i)) ∧
    (∀ i : ℕ, i < 1 → i ∉ (∅ : Set ℕ) → ∀ w : ℚ, G i w ∈ P i) ∧
    (∀ i : ℕ, i < 1 → i ∉ (∅ : Set ℕ) → ∀ w : ℚ, F w - G i w ∈ R i) ∧
    (∀ i : ℕ, i < 1 → 0 ≤ v i) ∧ 0 ≤ H ∧
    (∀ t : ℕ, t ≤ 1 → (∑ i ∈ Finset.range t, (l i - v i)) ≤ H) ∧
    Module.finrank ℚ (LinearMap.range F ⊓ R 0 : Submodule ℚ ℚ) = 1 ∧
    Module.finrank ℚ (P 0 ⊓ R 0 : Submodule ℚ ℚ) = 1 ∧
    RecoveryBound (LinearMap.range F) (P 0) (R 0) ∧
    WeightedBound (LinearMap.range F) 1 P R ∅ l v H := by
  norm_num [RecoveryBound, WeightedBound, Function.Injective, LinearMap.range_id]
  rw [LinearMap.range_id, inf_top_eq, sup_top_eq]
  norm_num

-- Dropping injectivity breaks both conclusions. Charging the bad index repairs the bound.
example :
    let F : ℚ →ₗ[ℚ] ℚ := LinearMap.id
    let P : ℕ → Submodule ℚ ℚ := fun _ => ⊥
    let R : ℕ → Submodule ℚ ℚ := fun _ => ⊤
    let G : ℕ → ℚ →ₗ[ℚ] ℚ := fun _ => 0
    let l : ℕ → ℝ := fun _ => 1
    let v : ℕ → ℝ := fun _ => 1
    let H : ℝ := 0
    (∀ i : ℕ, i < 1 → R (i + 1) ≤ R i) ∧
    (∀ i : ℕ, i < 1 → P i ⊔ R i = ⊤) ∧
    ¬Function.Injective (G 0) ∧
    (∀ i : ℕ, i < 1 → ∀ w : ℚ, G i w ∈ P i) ∧
    (∀ i : ℕ, i < 1 → ∀ w : ℚ, F w - G i w ∈ R i) ∧
    (∀ i : ℕ, i < 1 → 0 ≤ v i) ∧ 0 ≤ H ∧
    (∀ t : ℕ, t ≤ 1 → (∑ i ∈ Finset.range t, (l i - v i)) ≤ H) ∧
    ¬RecoveryBound (LinearMap.range F) (P 0) (R 0) ∧
    ¬WeightedBound (LinearMap.range F) 1 P R ∅ l v H ∧
    WeightedBound (LinearMap.range F) 1 P R {0} l v H := by
  have hn : ¬Function.Injective (0 : ℚ →ₗ[ℚ] ℚ) :=
    fun h => zero_ne_one (h (a₁ := (0 : ℚ)) (a₂ := (1 : ℚ)) rfl)
  norm_num [RecoveryBound, WeightedBound, hn, LinearMap.range_id]
  rw [LinearMap.range_id, inf_top_eq, inf_top_eq, sup_top_eq]
  norm_num

-- The empty sum case imposes no conditions on the sequences.
example (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (E : Submodule ℚ V) (P R : ℕ → Submodule ℚ V) (J : Set ℕ)
    [DecidablePred (fun i : ℕ => i ∈ J)] (l v : ℕ → ℝ) (H : ℝ) (hH : 0 ≤ H) :
    WeightedBound E 0 P R J l v H := by
  simp only [WeightedBound, Finset.range_zero, Finset.sum_empty, add_zero]
  exact mul_nonneg (Nat.cast_nonneg _) hH
end AgohLock

/- AGOH-SOURCE -/
/- The dimension inequality and its weighted version.
   Neither lemma assumes a Collatz conjecture or a Diophantine theorem. -/
namespace OrbitCuts
open Module Submodule Finset

variable {W V : Type} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

theorem recover (F G : W →ₗ[ℚ] V) (P R : Submodule ℚ V)
    (hg : Function.Injective G) (hin : ∀ w, G w ∈ P) (hout : ∀ w, F w - G w ∈ R) :
    finrank ℚ ↥(F.range ⊓ R) ≤ finrank ℚ ↥(P ⊓ R) := by
  let A := R.comap F
  have hsub : A.map G ≤ P ⊓ R := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hz
    have fw : F w ∈ R := Submodule.mem_comap.mp hw
    exact ⟨hin w, by simpa using R.sub_mem fw (hout w)⟩
  calc
    finrank ℚ ↥(F.range ⊓ R) = finrank ℚ ↥(A.map F) := by
      rw [show A.map F = F.range ⊓ R from Submodule.map_comap_eq F R]
    _ ≤ finrank ℚ ↥A := Submodule.finrank_map_le F A
    _ = finrank ℚ ↥(A.map G) := (Submodule.equivMapOfInjective G hg A).finrank_eq
    _ ≤ _ := Submodule.finrank_mono hsub

theorem weighted_prefix (m : ℕ) (s x : ℕ → ℝ) (H : ℝ)
    (nonneg : ∀ i, 0 ≤ s i) (fall : ∀ i < m, s (i+1) ≤ s i)
    (cap : ∀ i ≤ m, ∑ j ∈ range i, x j ≤ H) :
    ∑ i ∈ range m, s (i+1) * x i ≤ s 0 * H := by
  have aux : ∀ i ≤ m,
      (∑ j ∈ range i, s (j+1) * x j) + s i * (H - ∑ j ∈ range i, x j) ≤ s 0 * H := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hlt : i < m := hi
      have hle := hlt.le
      specialize ih hle
      have h := mul_le_mul_of_nonneg_right (fall i hlt) (sub_nonneg.mpr (cap i hle))
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith only [h, ih]
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (nonneg m)
    (sub_nonneg.mpr (cap m le_rfl)))) (aux m le_rfl)

noncomputable def d (A : Submodule ℚ V) : ℝ := ↑(finrank ℚ ↥A)

theorem d_le {P R : Submodule ℚ V} (h : P ≤ R) : d P ≤ d R := by
  unfold d
  exact_mod_cast Submodule.finrank_mono h

theorem d_eq (P R : Submodule ℚ V) : d (P ⊔ R) + d (P ⊓ R) = d P + d R := by
  unfold d
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq P R

theorem bound (m : ℕ) (F : W →ₗ[ℚ] V) (P R : ℕ → Submodule ℚ V)
    (G : ℕ → W →ₗ[ℚ] V) (J : Set ℕ) [DecidablePred (· ∈ J)]
    (l v : ℕ → ℝ) (H : ℝ)
    (hH : 0 ≤ H) (hv : ∀ i < m, 0 ≤ v i)
    (hr : ∀ i < m, R (i+1) ≤ R i)
    (hs : ∀ i < m, P i ⊔ R i = ⊤)
    (hp : ∀ i < m, i ∉ J → Function.Injective (G i) ∧
      (∀ w, G i w ∈ P i) ∧ (∀ w, F w - G i w ∈ R i))
    (hc : ∀ t ≤ m, ∑ i ∈ range t, (l i - v i) ≤ H) :
    (∑ i ∈ range m,
        (l i * d (R (i+1)) + v i * ((finrank ℚ V : ℝ) - d (R i)) -
        l i * d (F.range ⊔ R (i+1)) - v i * d (P i) + d F.range * l i))
       ≤ d F.range * (H + ∑ i ∈ range m, if i ∈ J then v i else 0) := by
  let s : ℕ → ℝ := fun i => d (F.range ⊓ R i)
  have sl : ∀ i, s i ≤ d F.range := fun i => d_le inf_le_left
  have sn : ∀ i, 0 ≤ s i := fun i => Nat.cast_nonneg _
  have fall : ∀ i < m, s (i+1) ≤ s i := fun i hi =>
    d_le (inf_le_inf_left _ (hr i hi))
  have hab := weighted_prefix m s (fun i => l i - v i) H sn fall hc
  have hab' := hab.trans (mul_le_mul_of_nonneg_right (sl 0) hH)
  rw [mul_add, Finset.mul_sum]
  refine le_trans ?_ (add_le_add hab' (le_refl _))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have e1 := d_eq F.range (R (i+1))
  have e2 := d_eq (P i) (R i)
  rw [hs i hi'] at e2
  have topd : d (⊤ : Submodule ℚ V) = (finrank ℚ V : ℝ) := by
    simp [d]
  rw [topd] at e2
  have unit : s (i+1) * v i ≤ d (P i ⊓ R i) * v i +
      d F.range * (if i ∈ J then v i else 0) := by
    by_cases hij : i ∈ J
    · rw [if_pos hij]
      exact le_trans (mul_le_mul_of_nonneg_right (sl _) (hv i hi'))
        (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (hv i hi')))
    · rw [if_neg hij, mul_zero, add_zero]
      obtain ⟨a,b,c⟩ := hp i hi' hij
      have h : s i ≤ d (P i ⊓ R i) := by
        unfold s d
        exact_mod_cast recover F (G i) (P i) (R i) a b c
      exact mul_le_mul_of_nonneg_right ((fall i hi').trans h) (hv i hi')
  dsimp only [s] at unit ⊢
  linarith only [congrArg (fun t : ℝ => l i * t) e1,
    congrArg (fun t : ℝ => v i * t) e2, unit]
end OrbitCuts

/- AGOH-CHECK -/
theorem _root_.AgohLock.locked_DimensionRecovery : _root_.AgohLock.DimensionRecovery := by
    unfold AgohLock.DimensionRecovery
    intro W V _ _ _ _ _ _ F P R G inj pin pout
    exact OrbitCuts.recover F G P R inj pin pout
#print axioms _root_.AgohLock.locked_DimensionRecovery
theorem _root_.AgohLock.locked_WeightedInequality : _root_.AgohLock.WeightedInequality := by
    unfold AgohLock.WeightedInequality
    intro W V _ _ _ _ _ _ F m P R G J _ l v H hr hs hinj hp hg hv hn hc
    exact OrbitCuts.bound m F P R G J l v H hn hv hr hs (fun i hi hiJ => ⟨hinj i hi hiJ, hp i hi hiJ, hg i hi hiJ⟩) hc
#print axioms _root_.AgohLock.locked_WeightedInequality
