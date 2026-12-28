import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/- AGOH-LOCK: statements elaborated before any author declaration. -/
namespace AgohLock
set_option autoImplicit false
/- A fixed origin plus two times one binary word, read modulo four.
   The words and their integer lifts need not form a group. -/
def SignBound : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J]
     (labels : I → J → Bool) (rows : I → J → ℤ) (offset : J → ℤ),
    Function.Injective labels →
    (∀ i j, Int.ModEq 4 (rows i j)
      (offset j + 2 * (if labels i j then (1 : ℤ) else 0))) →
    Fintype.card I ≤ 2 ^ Module.finrank ℚ
      (Submodule.span ℚ (Set.range (fun i : I => fun j : J => (rows i j : ℚ))))

/- Equal measurements modulo two do not distinguish the two signs. -/
example : Int.ModEq 2 (-1) 1 ∧ ¬ Int.ModEq 4 (-1) 1 := by
  decide

/- The origin may vary across coordinates, never down one column. -/
example : Function.Injective (fun i : Bool => fun _ : Unit => i) ∧
    ∀ i : Bool, ∀ _ : Unit,
      Int.ModEq 4 (if i then (5 : ℤ) else -1)
        (-1 + 2 * (if i then (1 : ℤ) else 0)) := by
  constructor
  · exact fun _ _ h => congrFun h ()
  · decide

/- With repeated labels, two zero rows outnumber 2^rank. -/
example : let rows : Bool → Unit → ℚ := fun _ _ => 0
          Fintype.card Bool > 2 ^ Module.finrank ℚ
            (Submodule.span ℚ (Set.range rows)) := by

  dsimp only
  have hz : Set.range (fun _ : Bool => fun _ : Unit => (0:ℚ)) = {(0 : Unit → ℚ)} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨_,e⟩ => e.symm, fun e => ⟨false,e.symm⟩⟩
  rw [hz, Submodule.span_zero_singleton, finrank_bot]
  decide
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

/- AGOH-CHECK -/
theorem _root_.AgohLock.locked_SignBound : _root_.AgohLock.SignBound :=
  @_root_.AgohJointSigns.signBound
#print axioms _root_.AgohLock.locked_SignBound
