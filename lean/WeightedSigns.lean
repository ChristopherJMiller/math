import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/- AGOH-LOCK: statements elaborated before any author declaration. -/
namespace AgohLock
set_option autoImplicit false
/- Every word has to be realized on the same coordinate set with one fixed
   offset. No restriction on error correlations, nor on entry size. -/
def WeightedSigns : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J]
    (bits : I → J → Bool) (rows err : I → J → ℤ) (offset : J → ℤ)
    (w : J → ℝ), Function.Injective bits →
    (∀ j, 0 ≤ w j ∧ w j ≤ 1) →
    (∀ i j, Int.ModEq 4 (rows i j + err i j)
      (offset j + 2 * (if bits i j then (1 : ℤ) else 0))) →
    let r := Module.finrank ℚ
      (Submodule.span ℚ (Set.range (fun i : I => fun j : J => (rows i j : ℚ))))
    (Fintype.card I : ℝ) ^ Fintype.card I *
        (∏ i : I, ∏ j : J, (w j) ^ ((err i j).natAbs ^ 2)) ≤
      ((2 : ℝ) ^ r * ∏ j : J, (1 + 2 * w j + (w j) ^ 4)) ^ Fintype.card I

/- The two different target rows 0,2 can both be supplied by zero approximants if
   the second row pays for an error of magnitude 2. With no error this is impossible. -/
example : Function.Injective (fun i : Bool => fun _ : Unit => i) ∧
    (∀ i : Bool, Int.ModEq 4 (0 + (if i then (-2:ℤ) else 0))
       ((0:ℤ) + 2 * (if i then (1:ℤ) else 0))) ∧
    ¬ Int.ModEq 4 (0 : ℤ) (0 + 2 * 1) := by
  exact ⟨fun _ _ h => congrFun h (), by decide, by decide⟩

/- For w=1/2 and rank zero the unpenalized count for two rows would be 4.
   At w=1/4 the partition estimate fails if their binary labels coincide and
   the rows have no errors. The injectivity hypothesis excludes this. -/
example :
    (2:ℝ)^2 * (1/2)^4 ≤ (1 + 2*(1/2) + (1/2)^4)^2 ∧
    (1 + 2*(1/4) + (1/4)^4 : ℝ)^2 < 2^2 := by norm_num
end AgohLock

/- AGOH-SOURCE -/
namespace AgohJointSigns
open Module

/-- A set of at most the rational dimension many coordinates detects parity
    for all integral vectors in the subspace, simultaneously. -/
private theorem parityCoordinates {J : Type} [Fintype J] (n : ℕ)
    (W : Submodule ℚ (J → ℚ)) (hW : finrank ℚ W ≤ n) :
    ∃ s : Finset J, s.card ≤ n ∧
      ∀ v : J → ℤ, (fun j => (v j : ℚ)) ∈ W →
        (∀ j ∈ s, (2 : ℤ) ∣ v j) → ∀ j, (2 : ℤ) ∣ v j := by
  classical
  induction n using Nat.strong_induction_on generalizing W with
  | h n ih =>
    by_cases pivot : ∃ u : J → ℤ, (fun j => (u j : ℚ)) ∈ W ∧
        ∃ j, ¬ (2 : ℤ) ∣ u j
    · obtain ⟨u, hu, j, hj⟩ := pivot
      let π : (J → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj j
      let K := W ⊓ LinearMap.ker π
      have hlt : K < W := by
        refine lt_of_le_not_ge inf_le_left ?_
        intro h
        have h0 := LinearMap.mem_ker.mp (h hu).2
        change (u j : ℚ) = 0 at h0
        have hz : u j = 0 := by exact_mod_cast h0
        exact hj (hz ▸ dvd_zero _)
      have hdim := (Submodule.finrank_lt_finrank_of_lt hlt).trans_le hW
      obtain ⟨s, hcard, detect⟩ := ih (finrank ℚ K) hdim K (le_refl _)
      refine ⟨insert j s, (Finset.card_insert_le j s).trans (by omega), ?_⟩
      intro v hv he i
      let w : J → ℤ := fun a => u j * v a - v j * u a
      have hw : (fun a => (w a : ℚ)) ∈ K := by
        constructor
        · have h := W.sub_mem (W.smul_mem (u j : ℚ) hv) (W.smul_mem (v j : ℚ) hu)
          convert h using 1
          ext a
          simp [w]
        · apply LinearMap.mem_ker.mpr
          change (w j : ℚ) = 0
          simp [w, mul_comm]
      have hvj := he j (Finset.mem_insert_self _ _)
      have hwi := detect w hw (fun a ha => dvd_sub
        (dvd_mul_of_dvd_right (he a (Finset.mem_insert_of_mem ha)) _)
        (dvd_mul_of_dvd_left hvj _)) i
      have hprod : (2 : ℤ) ∣ u j * v i := by
        have hd := dvd_add hwi (dvd_mul_of_dvd_left hvj (u i))
        simpa [w] using hd
      have hodd : (2 : ℤ) ∣ 1 - u j := by omega
      have hd := dvd_add (dvd_mul_of_dvd_left hodd (v i)) hprod
      simpa [sub_mul] using hd
    · refine ⟨∅, by simp, ?_⟩
      intro v hv _ i
      exact by_contra fun hi => pivot ⟨v, hv, i, hi⟩

/-- Integer lifts of distinct binary words at a common origin modulo four
    require at least one rational dimension per bit of log cardinality. -/
theorem signBound (I J : Type) [Fintype I] [Fintype J]
    (labels : I → J → Bool) (rows : I → J → ℤ) (offset : J → ℤ)
    (inj : Function.Injective labels)
    (cong : ∀ i j, Int.ModEq 4 (rows i j)
      (offset j + 2 * (if labels i j then (1 : ℤ) else 0))) :
    Fintype.card I ≤ 2 ^ finrank ℚ
      (Submodule.span ℚ (Set.range (fun i : I => fun j : J => (rows i j : ℚ)))) := by
  classical
  let W := Submodule.span ℚ (Set.range (fun i : I => fun j : J => (rows i j : ℚ)))
  have hrows (i : I) : (fun j => (rows i j : ℚ)) ∈ W :=
    Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨s, hc, detect⟩ := parityCoordinates (finrank ℚ W) W (le_refl _)
  let f : I → (s → Bool) := fun i j => labels i j.val
  have hf : Function.Injective f := by
    intro i k e
    let v : J → ℤ := fun j => (rows i j - rows k j) / 2
    have twice (j : J) : 2 * v j = rows i j - rows k j := by
      apply Int.mul_ediv_cancel'
      have h := (cong i j).eq
      have h' := (cong k j).eq
      omega
    have hv : (fun j => (v j : ℚ)) ∈ W := by
      have eq : (fun j => (v j : ℚ)) =
          (1 / 2 : ℚ) • ((fun j => (rows i j : ℚ)) - (fun j => (rows k j : ℚ))) := by
        ext j
        have hd : (2 : ℚ) * (v j : ℚ) = (rows i j : ℚ) - (rows k j : ℚ) := by
          exact_mod_cast twice j
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        rw [← hd]
        ring
      rw [eq]
      exact W.smul_mem _ (W.sub_mem (hrows i) (hrows k))
    have hs : ∀ j ∈ s, (2 : ℤ) ∣ v j := by
      intro j hj
      have hsame : labels i j = labels k j := congrFun e ⟨j,hj⟩
      have h0 := cong i j
      rw [hsame] at h0
      have hdiv := ((cong k j).trans h0.symm).dvd
      have hh := twice j
      omega
    apply inj
    ext j
    have hj := detect v hv hs j
    have hh := twice j
    have h := (cong i j).eq
    have h' := (cong k j).eq
    cases h1 : labels i j <;> cases h2 : labels k j <;>
      simp [h1, h2] at h h' ⊢ <;> omega
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) hc)

end AgohJointSigns


namespace AgohJointSigns
open Module Finset
set_option maxHeartbeats 800000

private def residue (k : ℤ) : Fin 4 :=
  ⟨(k % 4).toNat, by omega⟩

private def distance (a : Fin 4) : ℕ :=
  if a.val = 0 then 0 else if a.val = 2 then 2 else 1

private theorem residueEq (k : ℤ) :
    Int.ModEq 4 k ((residue k).val : ℤ) := by
  unfold Int.ModEq
  simp only [residue]
  omega

private theorem distance_le (k : ℤ) : distance (residue k) ≤ k.natAbs := by
  simp only [distance, residue]
  split_ifs <;> omega

private theorem partition (x : ℝ) :
    (∑ a : Fin 4, x ^ (distance a ^ 2)) = 1 + 2 * x + x ^ 4 := by
  rw [Fin.sum_univ_four]
  norm_num [distance]
  ring

private theorem finiteAMGM {I : Type} [Fintype I]
    (p : I → ℝ) (hp : ∀ i : I, 0 ≤ p i) :
    (Fintype.card I : ℝ) ^ Fintype.card I * (∏ i, p i) ≤ (∑ i, p i) ^ Fintype.card I := by
  by_cases hi : Fintype.card I = 0
  · rw [hi, pow_zero, pow_zero, one_mul]
    have : IsEmpty I := Fintype.card_eq_zero_iff.mp hi
    simp
  have hpos : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi
  have hz : 0 ≤ ∏ i, p i := prod_nonneg (fun i _ => hp i)
  have havg := Real.geom_mean_le_arith_mean univ (fun _ : I => (1 : ℝ)) p
    (by simp) (by simpa using Nat.pos_of_ne_zero hi) (fun i _ => hp i)
  simp only [Real.rpow_one, one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at havg
  have hmul := (le_div_iff₀ hpos).mp havg
  have hpow := pow_le_pow_left₀
    (mul_nonneg (Real.rpow_nonneg hz _) hpos.le) hmul (Fintype.card I)
  rw [mul_pow, Real.rpow_inv_natCast_pow hz hi, mul_comm] at hpow
  exact hpow

/-- A finite weighted partition bound with arbitrary correlated integer errors.
    The tested row pattern uses one offset per coordinate. -/
theorem weightedSigns (I J : Type) [Fintype I] [Fintype J]
    (bits : I → J → Bool) (rows err : I → J → ℤ) (offset : J → ℤ)
    (w : J → ℝ) (hinj : Function.Injective bits)
    (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1)
    (hmod : ∀ i j, Int.ModEq 4 (rows i j + err i j)
      (offset j + 2 * (if bits i j then (1 : ℤ) else 0))) :
    let r := finrank ℚ
      (Submodule.span ℚ (Set.range (fun i : I => fun j : J => (rows i j : ℚ))))
    (Fintype.card I : ℝ) ^ Fintype.card I *
        (∏ i : I, ∏ j : J, (w j) ^ ((err i j).natAbs ^ 2)) ≤
      ((2 : ℝ) ^ r * ∏ j : J, (1 + 2 * w j + (w j) ^ 4)) ^ Fintype.card I := by
  classical
  let Y : I → J → ℚ := fun i j => (rows i j : ℚ)
  let W := Submodule.span ℚ (Set.range Y)
  let g : I → J → Fin 4 := fun i j => residue (err i j)
  let P : I → ℝ := fun i => ∏ j, w j ^ ((err i j).natAbs ^ 2)
  let B : J → Fin 4 → ℝ := fun j a => w j ^ (distance a ^ 2)
  have hP (i : I) : 0 ≤ P i :=
    prod_nonneg (fun j _ => pow_nonneg (hw j).1 _)
  have hB (j : J) (a : Fin 4) : 0 ≤ B j a := pow_nonneg (hw j).1 _
  have hfiber (e : J → Fin 4) :
      Fintype.card {i // g i = e} ≤ 2 ^ finrank ℚ W := by
    let T := {i // g i = e}
    have sep : Function.Injective (fun i : T => bits i.val) :=
      hinj.comp Subtype.val_injective
    have cong (i : T) (j : J) :
        Int.ModEq 4 (rows i.val j)
          ((offset j - ((e j).val : ℤ)) + 2 * (if bits i.val j then (1 : ℤ) else 0)) := by
      have he : residue (err i.val j) = e j := congrFun i.property j
      have ha := residueEq (err i.val j)
      rw [he] at ha
      have h := (hmod i.val j).sub ha
      rw [add_sub_cancel_right, add_sub_right_comm] at h
      exact h
    have h := signBound T J (fun i => bits i.val) (fun i => rows i.val)
      (fun j => offset j - ((e j).val : ℤ)) sep cong
    apply h.trans
    exact Nat.pow_le_pow_right (by decide)
      (Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range
        (fun i : T => i.val) Y)))
  have hsum : (∑ i, P i) ≤ (2 : ℝ) ^ finrank ℚ W * ∏ j, (1 + 2 * w j + w j ^ 4) := by
    have heq : (∏ j, (1 + 2 * w j + w j ^ 4)) =
        ∑ e : J → Fin 4, ∏ j, B j (e j) := by
      rw [← Fintype.prod_sum B]
      exact prod_congr rfl (fun j _ => (partition (w j)).symm)
    rw [heq, mul_sum, ← Fintype.sum_fiberwise g P]
    apply sum_le_sum
    intro e _
    calc
      (∑ i : {i // g i = e}, P i.val)
          ≤ ∑ _i : {i // g i = e}, ∏ j, B j (e j) := by
            apply sum_le_sum
            intro i _
            unfold P
            apply prod_le_prod (fun j _ => pow_nonneg (hw j).1 _)
            intro j _
            rw [← congrFun i.property j]
            exact pow_le_pow_of_le_one (hw j).1 (hw j).2
              (Nat.pow_le_pow_left (distance_le (err i.val j)) 2)
      _ = (Fintype.card {i // g i = e} : ℝ) * ∏ j, B j (e j) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ finrank ℚ W * ∏ j, B j (e j) := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber e)
            (prod_nonneg fun j _ => hB j (e j))
  exact (finiteAMGM P hP).trans
    (pow_le_pow_left₀ (sum_nonneg fun i _ => hP i) hsum (Fintype.card I))

end AgohJointSigns

/- AGOH-CHECK -/
theorem _root_.AgohLock.locked_WeightedSigns : _root_.AgohLock.WeightedSigns :=
  @_root_.AgohJointSigns.weightedSigns
#print axioms _root_.AgohLock.locked_WeightedSigns
