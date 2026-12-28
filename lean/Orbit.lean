import Mathlib
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- AGOH-LOCK: statements elaborated before any author declaration. -/
namespace AgohLock
set_option autoImplicit false
/-! # A cyclic family of unit vectors with integral pairings

The first two claims concern every nonzero modulus, including 1, in every
natural dimension. The last claim fixes the dimension from the full set
of prime divisors and imposes N ≥ 2.
-/

abbrev OrbitSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

def OrbitConditions {N : ℕ} [NeZero N] {d : ℕ} (u v : ZMod N → OrbitSpace d) : Prop :=
  (∀ i : ZMod N, inner ℝ (u i) (u i) = 1) ∧
  (∀ i j : ZMod N, ∃ a : ℤ, inner ℝ (u i) (u j) = (a : ℝ)) ∧
  (∀ i j t : ZMod N, inner ℝ (u (i + t)) (u (j + t)) = inner ℝ (u i) (u j)) ∧
  (∀ i j : ZMod N, ∃ a : ℤ, inner ℝ (u i) (v j) = (a : ℝ)) ∧
  (∀ i j t : ZMod N, inner ℝ (u (i + t)) (v (j + t)) = inner ℝ (u i) (v j)) ∧
  inner ℝ (u 0) (∑ j : ZMod N, v j) ≠ 0 ∧
  inner ℝ (∑ j : ZMod N, v j) (∑ j : ZMod N, v j) ≤ (N : ℝ)

def OrbitOrthogonal : Prop :=
  ∀ (N : ℕ) [NeZero N] (d : ℕ) (u v : ZMod N → OrbitSpace d), OrbitConditions u v →
    (∀ i j : ZMod N, inner ℝ (u i) (u j) = if i = j then 1 else 0) ∧
      |inner ℝ (u 0) (∑ j : ZMod N, v j)| = 1

def OrbitDimension : Prop :=
  ∀ (N : ℕ) [NeZero N] (d : ℕ) (u v : ZMod N → OrbitSpace d), OrbitConditions u v →
    N ≤ d

def orbitDim (N : ℕ) : ℕ := 1 + ∑ p ∈ N.primeFactors, (p - 1)

def SmallOrbitIffPrime : Prop :=
  ∀ (N : ℕ) [NeZero N], 2 ≤ N →
    ((∃ u v : ZMod N → OrbitSpace (orbitDim N), OrbitConditions u v) ↔ N.Prime)

/-! ## Controls -/

-- The standard basis works at the prescribed dimension for 3. At 4 it
-- works in dimension 4, larger than the prescribed dimension of 2.
example :
    (∃ u : ZMod 3 → OrbitSpace (orbitDim 3), OrbitConditions u u) ∧
    orbitDim 4 = 2 ∧
    (∃ u : ZMod 4 → OrbitSpace 4, OrbitConditions u u ∧
      (∀ i j : ZMod 4, inner ℝ (u i) (u j) = if i = j then 1 else 0) ∧
      |inner ℝ (u 0) (∑ j : ZMod 4, u j)| = 1) := by
  have basis (n : ℕ) [NeZero n] :
      ∃ u : ZMod n → OrbitSpace n, OrbitConditions u u ∧
        (∀ i j : ZMod n, inner ℝ (u i) (u j) = if i = j then 1 else 0) ∧
        |inner ℝ (u 0) (∑ j : ZMod n, u j)| = 1 := by
    let u : ZMod n → OrbitSpace n := fun i =>
      EuclideanSpace.single ((ZMod.finEquiv n).symm i) 1
    have gram (i j : ZMod n) : inner ℝ (u i) (u j) = if i = j then 1 else 0 := by
      simp [u, EuclideanSpace.inner_single_left]
    have integral (i j : ZMod n) : ∃ a : ℤ, inner ℝ (u i) (u j) = (a : ℝ) := by
      exact ⟨if i = j then 1 else 0, by simp [gram]⟩
    have inv (i j t : ZMod n) : inner ℝ (u (i + t)) (u (j + t)) = inner ℝ (u i) (u j) := by
      simp [gram]
    have row (i : ZMod n) : inner ℝ (u i) (∑ j : ZMod n, u j) = 1 := by
      simp [inner_sum, gram]
    refine ⟨u, ⟨fun i => by rw [gram, if_pos rfl], integral, inv, integral, inv, ?_, ?_⟩,
      gram, ?_⟩
    · simp [row]
    · rw [sum_inner]
      simp [row, ZMod.card]
    · simp [row]
  refine ⟨?_, by decide +kernel, basis 4⟩
  rw [show orbitDim 3 = 3 by decide +kernel]
  obtain ⟨u, hu, _⟩ := basis 3
  exact ⟨u, hu⟩

-- Without nonzero coupling, a repeated unit vector paired with zeros
-- satisfies the other six conditions for two indices in dimension one.
example :
    ∃ u v : ZMod 2 → OrbitSpace 1,
      (∀ i : ZMod 2, inner ℝ (u i) (u i) = 1) ∧
      (∀ i j : ZMod 2, ∃ a : ℤ, inner ℝ (u i) (u j) = (a : ℝ)) ∧
      (∀ i j t : ZMod 2, inner ℝ (u (i + t)) (u (j + t)) = inner ℝ (u i) (u j)) ∧
      (∀ i j : ZMod 2, ∃ a : ℤ, inner ℝ (u i) (v j) = (a : ℝ)) ∧
      (∀ i j t : ZMod 2, inner ℝ (u (i + t)) (v (j + t)) = inner ℝ (u i) (v j)) ∧
      inner ℝ (u 0) (∑ j : ZMod 2, v j) = 0 ∧
      inner ℝ (∑ j : ZMod 2, v j) (∑ j : ZMod 2, v j) ≤ (2 : ℝ) ∧
      (0 : ZMod 2) ≠ 1 ∧ inner ℝ (u 0) (u 1) = 1 := by
  let e : OrbitSpace 1 := EuclideanSpace.single 0 1
  have unit : inner ℝ e e = 1 := by simp [e]
  refine ⟨fun _ => e, fun _ => 0, fun _ => unit, fun _ _ => ⟨1, ?_⟩,
    fun _ _ _ => rfl, fun _ _ => ⟨0, ?_⟩, fun _ _ _ => rfl, ?_, ?_, zero_ne_one, unit⟩
  all_goals norm_num [e]
end AgohLock

/- AGOH-SOURCE -/
/- Agoh–Giuga • full support. Reused sources are identified at their boundaries. -/
-- File 2026-12-28-resume/lean/Orbit/Basic.lean

noncomputable section
namespace AgOrbit
open Finset
open scoped RealInnerProductSpace

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {N : ℕ} [NeZero N] {d : ℕ}
variable {u v : ZMod N → Space d}

/-- Gram and cross-pairing data. We need no action on the ambient lattice. -/
def Conditions (u v : ZMod N → Space d) : Prop :=
  (∀ i, ⟪u i,u i⟫ = 1) ∧
  (∀ i j, ∃ a : ℤ, ⟪u i,u j⟫ = (a:ℝ)) ∧
  (∀ i j t, ⟪u (i+t),u (j+t)⟫ = ⟪u i,u j⟫) ∧
  (∀ i j, ∃ a : ℤ, ⟪u i,v j⟫ = (a:ℝ)) ∧
  (∀ i j t, ⟪u (i+t),v (j+t)⟫ = ⟪u i,v j⟫) ∧
  (⟪u 0,∑ j, v j⟫ ≠ 0) ∧
  (⟪∑ j, v j,∑ j, v j⟫ ≤ (N:ℝ))

theorem common (H : Conditions u v) (i : ZMod N) :
    ⟪u i,∑ j, v j⟫ = ⟪u 0,∑ j, v j⟫ := by
  rw [inner_sum, inner_sum,
    ← Equiv.sum_comp (Equiv.addRight i) (fun j : ZMod N => ⟪u i,v j⟫)]
  apply sum_congr rfl
  intro j _
  simpa only [Equiv.coe_addRight, zero_add] using H.2.2.2.2.1 0 j i

theorem rotate (H : Conditions u v) :
    ⟪u 0,∑ j, v j⟫ = ∑ i, ⟪u i,v 0⟫ := by
  rw [inner_sum,← Equiv.sum_comp (Equiv.neg (ZMod N)) (fun j : ZMod N => ⟪u 0,v j⟫)]
  apply sum_congr rfl
  intro j _
  simpa using H.2.2.2.2.1 j 0 (-j)

theorem same (H : Conditions u v) (i j : ZMod N) :
    u i=u j ↔ ⟪u i,u j⟫ = 1 := by
  constructor
  · intro e;rw [e,H.1]
  · intro e
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜:=ℝ)).mp
    rw [inner_sub_left,inner_sub_right,inner_sub_right,H.1,H.1,e,real_inner_comm (u i),e]
    norm_num

theorem orth (H : Conditions u v) (i j : ZMod N) (hne : u i ≠ u j) :
    ⟪u i,u j⟫ = 0 := by
  have upper : ⟪u i,u j⟫ < 1 := by
    apply lt_of_le_of_ne _ (mt (same H i j).mpr hne)
    have hp := sq_nonneg ‖u i - u j‖
    rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,
      inner_sub_right,H.1,H.1,real_inner_comm (u i)] at hp
    linarith
  have lower : -1 < ⟪u i,u j⟫ := by
    have hne' : u i+u j ≠ 0 := by
      intro ez
      have hsum : ⟪u i+u j,∑ a, v a⟫ = 0 := by rw [ez,inner_zero_left]
      rw [inner_add_left,common H i,common H j] at hsum
      apply H.2.2.2.2.2.1
      linarith
    have hp : 0 < ‖u i+u j‖^2 := pow_pos (norm_pos_iff.mpr hne') _
    rw [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,
      inner_add_right,H.1,H.1,real_inner_comm (u i)] at hp
    linarith
  obtain ⟨a,ha⟩ := H.2.1 i j
  rw [ha] at upper lower ⊢
  have h₁ : a<1 := by exact_mod_cast upper
  have h₂ : -1<a := by exact_mod_cast lower
  rw [show a=0 by omega, Int.cast_zero]

open Classical in
theorem same_count (H : Conditions u v) (j : ZMod N) :
    (univ.filter (fun i => u i=u j)).card =
      (univ.filter (fun i => u i=u 0)).card := by
  symm
  apply card_equiv (Equiv.addRight j)
  intro i
  simp only [mem_filter,mem_univ,true_and, Equiv.coe_addRight]
  rw [same H, same H]
  have h := H.2.2.1 i 0 j
  rw [zero_add] at h
  rw [h]

end AgOrbit
end

-- File 2026-12-28-resume/lean/Orbit/Rank.lean
noncomputable section
namespace AgOrbit
open Finset
open scoped RealInnerProductSpace
variable {N : ℕ} [NeZero N] {d : ℕ}
variable {u v : ZMod N → Space d}

open Classical in
theorem orthogonal (N : ℕ) [NeZero N] (d : ℕ) (u v : ZMod N → Space d)
    (H : Conditions u v) :
    (∀ i j, ⟪u i,u j⟫ = if i=j then 1 else 0) ∧ |⟪u 0,∑ j,v j⟫|=1 := by
  let S := univ.image u
  let b := (univ.filter fun i => u i = u 0).card
  let z := ∑ j, v j
  let t := ⟪u 0,z⟫
  have ht : t ≠ 0 := H.2.2.2.2.2.1
  have hb : 0 < b := card_pos.mpr ⟨0, by simp⟩
  have hS : 0 < S.card := card_pos.mpr ⟨u 0, mem_image_of_mem u (mem_univ _)⟩
  have hs (w) (hw : w∈S) : ∃ j, u j=w := by
    obtain ⟨j,_,h⟩ := mem_image.mp hw
    exact ⟨j,h⟩
  have count (w) (hw : w∈S) : (univ.filter (fun i => u i=w)).card = b := by
    obtain ⟨j,rfl⟩ := hs w hw
    exact same_count H j
  have maps : ∀ i ∈ (univ : Finset (ZMod N)), u i∈S := fun i hi => mem_image_of_mem u hi
  have hsize : N=S.card*b := by
    have ht := card_eq_sum_card_fiberwise (s:=univ) (t:=S) (f:=u) maps
    rw [card_univ,ZMod.card] at ht
    calc
      _ = _ := ht
      _ = ∑ _w ∈ S,b := sum_congr rfl count
      _ = _ := by rw [sum_const,smul_eq_mul]
  have integer_row (w : Space d) : ∃ k : ℤ, w ∈ S → ⟪w,v 0⟫=(k:ℝ) := by
    by_cases hw : w ∈ S
    · obtain ⟨i,rfl⟩ := hs w hw
      obtain ⟨k,hk⟩ := H.2.2.2.1 i 0
      exact ⟨k,fun _ => hk⟩
    · exact ⟨0,fun h => False.elim (hw h)⟩
  choose a ha using integer_row
  let y := ∑ w ∈ S, a w
  have heq : t=(b:ℝ)*y := by
    change ⟪u 0,∑ j,v j⟫ = _
    rw [rotate H,← sum_fiberwise_of_maps_to maps]
    unfold y
    rw [Int.cast_sum,mul_sum]
    refine sum_congr rfl fun w hw => ?_
    calc
      _ = ∑ _i ∈ univ.filter (fun i => u i=w), ((a w):ℝ) := by
        exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2,ha w hw]
      _ = _ := by rw [sum_const,count _ hw,nsmul_eq_mul]
  have hon : Orthonormal ℝ (fun w : ↥S => w.val) := by
    apply orthonormal_iff_ite.mpr
    intro w w'
    obtain ⟨i,hi⟩ := hs _ w.property
    obtain ⟨j,hj⟩ := hs _ w'.property
    by_cases hw : w=w'
    · subst w'
      simp only [if_true,← hi,H.1]
    · rw [if_neg hw,← hi,← hj]
      exact orth H i j (fun h => hw (Subtype.ext (hi.symm.trans (h.trans hj))))
  have hsum : (S.card:ℝ)*t^2 ≤ (N:ℝ) := by
    have hz := hon.sum_inner_products_le (s:=univ) z
    have hones (w : ↥S) : ‖⟪w.val,z⟫‖^2 = t^2 := by
      obtain ⟨j,hj⟩ := hs _ w.property
      rw [← hj,common H j,Real.norm_eq_abs,sq_abs]
    simp only [hones,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at hz
    rw [← real_inner_self_eq_norm_sq] at hz
    exact hz.trans H.2.2.2.2.2.2
  have hbound : t^2 ≤ (b:ℝ) := by
    have he : (N:ℝ)=(S.card:ℝ)*b := by exact_mod_cast hsize
    rw [he] at hsum
    exact le_of_mul_le_mul_left hsum (by positivity)
  have hy : y ≠ 0 := by
    intro he; apply ht; rw [heq,he]; simp
  have hsq : (1:ℝ) ≤ (y:ℝ)^2 := by
    have hy' : (1:ℤ) ≤ y^2 := by
      rcases lt_or_gt_of_ne hy with h|h
      · nlinarith [show y ≤ -1 by omega]
      · nlinarith [show 1 ≤ y by omega]
    exact_mod_cast hy'
  have hg : (b:ℝ)^2 ≤ t^2 := by
    rw [heq,mul_pow]
    exact le_mul_of_one_le_right (sq_nonneg _) hsq
  have hb1 : b=1 := by
    have hbb : b^2 ≤ b := by exact_mod_cast hg.trans hbound
    nlinarith
  have ht1 : |t|=1 := by
    rw [hb1,Nat.cast_one] at hg hbound
    exact (sq_eq_sq₀ (abs_nonneg t) zero_le_one).mp
      (by rw [sq_abs,one_pow]; linarith)
  refine ⟨?_,ht1⟩
  have hinj : Set.InjOn u ↑(univ : Finset (ZMod N)) := by
    apply card_image_iff.mp
    rw [card_univ,ZMod.card]
    change S.card=N
    rw [hb1,mul_one] at hsize
    exact hsize.symm
  intro i j
  by_cases h : i=j
  · subst i; rw [if_pos rfl,H.1]
  · rw [if_neg h]; exact orth H i j (fun he => h (hinj (mem_univ _) (mem_univ _) he))

theorem dimension (N : ℕ) [NeZero N] (d : ℕ) (u v : ZMod N → Space d)
    (H : Conditions u v) : N ≤ d := by
  have hon := (orthonormal_iff_ite (𝕜:=ℝ) (v:=u)).mpr (orthogonal N d u v H).1
  have h := hon.linearIndependent.fintype_card_le_finrank
  rw [ZMod.card,finrank_euclideanSpace,Fintype.card_fin] at h
  exact h

end AgOrbit
end

-- File 2026-12-28-resume/lean/Orbit/Small.lean
noncomputable section
namespace AgOrbit
open Finset
open scoped RealInnerProductSpace

def dim (N : ℕ) := 1+∑ p ∈ N.primeFactors, (p-1)

theorem card_cost (A : Finset ℕ) (ha : ∀ i ∈ A, 2 ≤ i) :
    1 + (∑ p ∈ A, (p-1)) ≤ ∏ p ∈ A,p := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    rw [sum_insert hp,prod_insert hp]
    have ht := ih (fun i hi => ha _ (mem_insert_of_mem hi))
    have h := ha _ (mem_insert_self p T)
    have hx : 1+(p-1)=p := by omega
    rw [← Nat.add_assoc,hx]
    have hm := Nat.mul_le_mul_left p ht
    rw [Nat.mul_add,Nat.mul_one] at hm
    exact (Nat.add_le_add_left
      (Nat.le_mul_of_pos_left _ (show 0 < p by omega)) p).trans hm

theorem only_prime {N : ℕ} (hn : 2≤N) (hle : N≤dim N) : N.Prime := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
  have hm := Nat.mem_primeFactors.mpr ⟨hp,hd,(by omega : N≠0)⟩
  have hx := Nat.le_of_dvd (by omega : 0<N) (Nat.prod_primeFactors_dvd N)
  unfold dim at hle
  rw [← prod_erase_mul _ _ hm] at hx
  rw [← sum_erase_add _ _ hm] at hle
  by_cases he : N.primeFactors.erase p = ∅
  · rw [he,prod_empty,one_mul] at hx
    rw [he,sum_empty,zero_add] at hle
    have := hp.two_le
    have heq : N=p := by omega
    rwa [heq]
  · obtain ⟨q,hq⟩ := nonempty_iff_ne_empty.mpr he
    have hq' := (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq)).two_le
    have ht := card_cost (N.primeFactors.erase p)
      (fun i hi => (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hi)).two_le)
    have hs : 0 < ∑ i ∈ N.primeFactors.erase p, (i-1) :=
      lt_of_lt_of_le (by omega : 0<q-1) (single_le_sum (f:=fun i=>i-1)
        (fun _ _ => Nat.zero_le _) hq)
    have h := hp.two_le
    have h1 : 1+(p-1)=p := by omega
    have hg := Nat.mul_le_mul_right p ht
    have hg' := Nat.mul_le_mul_right (∑ i ∈ N.primeFactors.erase p, (i-1)) h
    exfalso
    nlinarith

theorem basis (N : ℕ) [NeZero N] (hp : N.Prime) :
    ∃ u v : ZMod N → Space (dim N), Conditions u v := by
  have hdim : dim N=N := by
    have := hp.two_le
    rw [dim,hp.primeFactors,sum_singleton]; omega
  let e : ZMod N ≃ Fin (dim N) := Fintype.equivOfCardEq (by
    rw [ZMod.card,Fintype.card_fin,hdim])
  let u : ZMod N → Space (dim N) := fun i => EuclideanSpace.single (e i) (1:ℝ)
  have dot (i j) : ⟪u i,u j⟫ = if i=j then 1 else 0 := by
    by_cases he : i=j
    · subst i
      simp only [u,if_true,EuclideanSpace.inner_single_left]
      simp
    · have hd : e i ≠ e j := fun h => he (e.injective h)
      rw [if_neg he]
      unfold u
      rw [EuclideanSpace.inner_single_left]
      simp [EuclideanSpace.single_apply, hd]
  have integral (i j) : ∃ a : ℤ, ⟪u i,u j⟫=(a:ℝ) := by
    refine ⟨if i=j then 1 else 0,?_⟩
    rw [dot]; split <;> simp
  have invariant (i j t : ZMod N) : ⟪u (i+t),u (j+t)⟫ = ⟪u i,u j⟫ := by
    simp only [dot, add_left_inj]
  have hup (i) : ⟪u i,∑ j,u j⟫ = 1 := by
    rw [inner_sum]
    simp only [dot]
    simp
  refine ⟨u,u,(fun i => by rw [dot, if_pos rfl]),integral,invariant,
    integral,invariant,?_,?_⟩
  · rw [hup]; norm_num
  · rw [sum_inner]
    simp [hup,ZMod.card]

theorem criterion (N : ℕ) [NeZero N] (hn : 2≤N) :
    (∃ u v : ZMod N → Space (dim N), Conditions u v) ↔ N.Prime := by
  refine ⟨?_,basis N⟩
  rintro ⟨u,v,H⟩
  exact only_prime hn (dimension N (dim N) u v H)

end AgOrbit
end

/- AGOH-CHECK -/
theorem _root_.AgohLock.locked_OrbitOrthogonal : _root_.AgohLock.OrbitOrthogonal :=
  @_root_.AgOrbit.orthogonal
#print axioms _root_.AgohLock.locked_OrbitOrthogonal
theorem _root_.AgohLock.locked_OrbitDimension : _root_.AgohLock.OrbitDimension :=
  @_root_.AgOrbit.dimension
#print axioms _root_.AgohLock.locked_OrbitDimension
theorem _root_.AgohLock.locked_SmallOrbitIffPrime : _root_.AgohLock.SmallOrbitIffPrime :=
  @_root_.AgOrbit.criterion
#print axioms _root_.AgohLock.locked_SmallOrbitIffPrime
