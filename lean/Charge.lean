import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/- AGOH-LOCK: statements elaborated before any author declaration. -/
namespace AgohLock
set_option autoImplicit false
/- The first conclusion permits the empty subset. Neither modulus needs
   to be prime. In particular d = 0 uses Nat.ModEq 0, ordinary equality. -/
def CarryAvoid : Prop :=
  ∀ q d c t u : ℕ, ∀ A : Finset ℕ, ∀ a : ℕ → ℕ,
    1 < q → 2 * q ≤ A.card + 1 →
    (∀ i ∈ A, Nat.Coprime (a i) q) →
    (∃ i ∈ A, ¬ d ∣ q * a i) →
    ∃ T : Finset ℕ, T ⊆ A ∧
      Nat.ModEq q (c + ∑ i ∈ T, a i) t ∧ ¬ Nat.ModEq d (c + ∑ i ∈ T, a i) u

/- The outside-prime statement imposes no row or squarefreeness condition.
   In both remaining statements T is nonempty and the full set is allowed.
   Each selected p divides the positive N, so the subtraction is exact. -/
def CarryOutside : Prop :=
  ∀ N : ℕ, 1 < N → ∀ q : ℕ, q.Prime → ¬ q ∣ N →
    2 * q ≤ N.primeFactors.card + 1 →
    ∃ T : Finset ℕ, T ⊆ N.primeFactors ∧ T.Nonempty ∧
      q ∣ ((∑ p ∈ T, N / p) - 1) ∧ ¬ q ^ 2 ∣ ((∑ p ∈ T, N / p) - 1)


abbrev CarryRows (N : ℕ) : Prop :=
  1 < N ∧ ¬ N.Prime ∧ Squarefree N ∧
    ∀ p : ℕ, p.Prime → p ∣ N → p ∣ N / p - 1 ∧ p - 1 ∣ N - 1

/- Here q may divide N and even the selected product. The valuation
   condition concerns the positive quotient b after removing that product. -/
def CarryCharge : Prop :=
  ∀ N : ℕ, CarryRows N → ∀ q : ℕ, q.Prime →
    2 * q ≤ N.primeFactors.card →
    ∃ T : Finset ℕ, T ⊆ N.primeFactors ∧ T.Nonempty ∧
      ∃ b : ℕ, 0 < b ∧
        ((∑ p ∈ T, N / p) - 1) = (∏ p ∈ T, p) * b ∧ q ∣ b ∧ ¬ q ^ 2 ∣ b

/- At the boundary q = 2, d = 4, c = 1, t = 0, u = 2, three unit
   summands suffice. Deleting one makes the requested pair impossible. -/
example :
    2 * 2 = (Finset.range 3).card + 1 ∧
    (∀ i ∈ Finset.range 3, Nat.Coprime ((fun _ : ℕ => 1) i) 2) ∧
    (∃ i ∈ Finset.range 3, ¬ (4 : ℕ) ∣ 2 * ((fun _ : ℕ => 1) i)) ∧
    (∃ T ∈ (Finset.range 3).powerset,
      Nat.ModEq 2 (1 + ∑ _i ∈ T, 1) 0 ∧ ¬ Nat.ModEq 4 (1 + ∑ _i ∈ T, 1) 2) ∧
    ¬ (∃ T ∈ (Finset.range 2).powerset,
      Nat.ModEq 2 (1 + ∑ _i ∈ T, 1) 0 ∧ ¬ Nat.ModEq 4 (1 + ∑ _i ∈ T, 1) 2) := by
  decide +kernel

/- Failure of the witness condition at d = q, then failure of
   coprimality for summands 2 even though 8 does not divide 2 * 2. -/
example :
    (2 : ℕ) ∣ 2 * 1 ∧
    ¬ (∃ T ∈ (Finset.range 3).powerset,
      Nat.ModEq 2 (∑ _i ∈ T, 1) 0 ∧ ¬ Nat.ModEq 2 (∑ _i ∈ T, 1) 0) ∧
    ¬ Nat.Coprime 2 2 ∧ ¬ (8 : ℕ) ∣ 2 * 2 ∧
    ¬ (∃ T ∈ (Finset.range 3).powerset,
      Nat.ModEq 2 (∑ _i ∈ T, 2) 1 ∧ ¬ Nat.ModEq 8 (∑ _i ∈ T, 2) 0) := by
  decide +kernel

/- 315 = 3^2 * 5 * 7 meets the outside threshold with q = 2.
   Taking T = {5} gives 62. The weak row at 3 fails. -/
example :
    1 < (315 : ℕ) ∧ Nat.Prime 2 ∧ ¬ (2 : ℕ) ∣ 315 ∧
    2 * 2 = (315 : ℕ).primeFactors.card + 1 ∧ ¬ (3 : ℕ) ∣ 315 / 3 - 1 ∧
    ({5} : Finset ℕ) ⊆ (315 : ℕ).primeFactors ∧
    ((∑ p ∈ ({5} : Finset ℕ), 315 / p) - 1) = 62 ∧
    (2 : ℕ) ∣ 62 ∧ ¬ (2 : ℕ) ^ 2 ∣ 62 := by
  decide +kernel

/- Below the size threshold, 65 = 5 * 13 has no such subset at 2.
   At 60 the count suffices, but the outside-prime condition fails. -/
example :
    ¬ (2 : ℕ) ∣ 65 ∧ 2 * 2 > (65 : ℕ).primeFactors.card + 1 ∧
    ¬ (∃ T ∈ (65 : ℕ).primeFactors.powerset, T.Nonempty ∧
      2 ∣ ((∑ p ∈ T, 65 / p) - 1) ∧ ¬ 2 ^ 2 ∣ ((∑ p ∈ T, 65 / p) - 1)) ∧
    (2 : ℕ) ∣ 60 ∧ 2 * 2 = (60 : ℕ).primeFactors.card + 1 ∧
    ¬ (∃ T ∈ (60 : ℕ).primeFactors.powerset, T.Nonempty ∧
      2 ∣ ((∑ p ∈ T, 60 / p) - 1) ∧ ¬ 2 ^ 2 ∣ ((∑ p ∈ T, 60 / p) - 1)) := by
  decide +kernel

/- No composite full target is known. At 858 all weak rows pass,
   the shift at 3 fails and q = 2 divides the selected product.
   The numerator has two factors of 2, the quotient exactly one. -/
example :
    (∀ p ∈ (858 : ℕ).primeFactors, p ∣ 858 / p - 1) ∧ ¬ (3 - 1 : ℕ) ∣ 858 - 1 ∧
    Nat.Prime 2 ∧ (2 : ℕ) ∣ 858 ∧ 2 * 2 = (858 : ℕ).primeFactors.card ∧
    ({2} : Finset ℕ) ⊆ (858 : ℕ).primeFactors ∧
    ((∑ p ∈ ({2} : Finset ℕ), 858 / p) - 1) = (∏ p ∈ ({2} : Finset ℕ), p) * 214 ∧
    (2 : ℕ) ^ 2 ∣ ((∑ p ∈ ({2} : Finset ℕ), 858 / p) - 1) ∧
    0 < (214 : ℕ) ∧ (2 : ℕ) ∣ 214 ∧ ¬ (2 : ℕ) ^ 2 ∣ 214 := by
  decide +kernel
end AgohLock

/- AGOH-SOURCE -/
/- Agoh–Giuga • full support. Reused sources are identified at their boundaries. -/
-- File 2026-12-28-resume/lean/Cyclic/Core.lean

namespace AgGrid
open Finset
def Target (N : ℕ) : Prop :=
  1 < N ∧ ¬ N.Prime ∧ Squarefree N ∧
  ∀ p : ℕ, p.Prime → p ∣ N → p ∣ N/p-1 ∧ p-1 ∣ N-1
def E (N p : ℕ) : ℤ := (N/p : ℕ)
theorem Elarge {N p : ℕ} (hn : Target N) (hp : p ∈ N.primeFactors) : 1 < E N p := by
  have hd := Nat.dvd_of_mem_primeFactors hp
  have hq := Nat.prime_of_mem_primeFactors hp
  have he := Nat.div_pos (Nat.le_of_dvd (Nat.zero_lt_of_lt hn.1) hd) hq.pos
  have hne : N/p ≠ 1 := by
    intro h
    have hmul := Nat.mul_div_cancel' hd
    rw [h,mul_one] at hmul
    exact hn.2.1 (hmul ▸ hq)
  unfold E
  omega
end AgGrid

namespace AgSupport
open Finset AgGrid
def weight (N : ℕ) (A : Finset ℕ) : ℕ := ∑ p ∈ A, N/p
theorem other {N p q : ℕ} (hp : p ∈ N.primeFactors) (hq : q ∈ N.primeFactors)
    (hne : p ≠ q) : p ∣ N/q := by
  have hr := Nat.prime_of_mem_primeFactors hp
  have hs := Nat.prime_of_mem_primeFactors hq
  have hc := hr.coprime_iff_not_dvd.mpr
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq hr hs).mp h))
  have hd := Nat.dvd_of_mem_primeFactors hq
  exact (Nat.dvd_div_iff_mul_dvd hd).mpr
    (hc.symm.mul_dvd_of_dvd_of_dvd hd (Nat.dvd_of_mem_primeFactors hp))

theorem outside {N p : ℕ} (hp : p ∈ N.primeFactors)
    {A : Finset ℕ} (ha : A ⊆ N.primeFactors) (h : p ∉ A) : p ∣ weight N A := by
  apply dvd_sum
  exact fun q hq => other hp (ha hq) (fun e => h (e.symm ▸ hq))

theorem inside {N p : ℕ} (hn : Target N) {A : Finset ℕ}
    (ha : A ⊆ N.primeFactors) (hp : p ∈ A) : ¬ p ∣ weight N A := by
  have hpa := ha hp
  have hpp := Nat.prime_of_mem_primeFactors hpa
  have hd := Nat.dvd_of_mem_primeFactors hpa
  have hother := AgSupport.outside hpa (Subset.trans (erase_subset p A) ha)
    (notMem_erase p A)
  unfold weight at hother ⊢
  rw [← sum_erase_add _ _ hp, Nat.dvd_add_right hother]
  intro h
  have hw := (hn.2.2.2 p hpp hd).1
  have hlo : 1 ≤ N/p := Nat.div_pos (Nat.le_of_dvd (by have := hn.1; omega) hd) hpp.pos
  have he : p ∣ 1 := (Nat.dvd_add_right hw).mp (by rwa [Nat.sub_add_cancel hlo])
  exact hpp.ne_one (Nat.dvd_one.mp he)
end AgSupport
namespace AgOutside
open Finset AgSupport AgGrid
theorem support_card_bound {N : ℕ} {T : Finset ℕ} (hs : T ⊆ N.primeFactors) :
    2 ^ T.card ≤ ∏ p ∈ T, p := by
  rw [← prod_const]
  exact prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors (hs hp)).two_le

theorem reduce_weight {N : ℕ} (hn : Target N) {T : Finset ℕ}
    (hs : T ⊆ N.primeFactors) (ht : T.Nonempty) :
    ∃ y : ℕ, 0 < y ∧ y ≤ N ∧ weight N T - 1 = (∏ p ∈ T, p) * y := by
  obtain ⟨p,hp⟩ := ht
  have he : 1 < N/p := by
    have hm := Elarge hn (hs hp)
    unfold E at hm
    exact_mod_cast hm
  have hlo : 1 < weight N T := he.trans_le
    (single_le_sum (f := fun i => N/i) (fun _ _ => Nat.zero_le _) hp)
  have hpw : 0 < weight N T - 1 := by omega
  have hsub : T ⊆ (weight N T - 1).primeFactors := by
    intro q hq
    have hq' := Nat.prime_of_mem_primeFactors (hs hq)
    refine Nat.mem_primeFactors.mpr ⟨hq',?_,hpw.ne'⟩
    have hd := (hn.2.2.2 q hq' (Nat.dvd_of_mem_primeFactors (hs hq))).1
    have hqlo : 1 ≤ N/q := by
      have hh := Elarge hn (hs hq)
      unfold E at hh
      omega
    have ho := AgSupport.outside (hs hq)
      (Subset.trans (erase_subset q T) hs) (notMem_erase q T)
    unfold weight at ho ⊢
    rw [← sum_erase_add _ _ hq, Nat.add_sub_assoc hqlo]
    exact dvd_add ho hd
  have hd := dvd_trans (prod_dvd_prod_of_subset _ _ (fun p => p) hsub)
    (Nat.prod_primeFactors_dvd _)
  obtain ⟨y,hy⟩ := hd
  have hc := support_card_bound hs
  have hp' : 0 < ∏ p ∈ T, p := lt_of_lt_of_le (by positivity) hc
  have hbound : weight N T ≤ T.card * N := by
    simpa only [smul_eq_mul] using
      (sum_le_card_nsmul T (fun i => N/i) N (fun i _ => Nat.div_le_self N i))
  refine ⟨y, ?_, ?_, hy⟩
  · rw [hy] at hpw
    exact Nat.pos_of_mul_pos_left hpw
  · apply Nat.le_of_mul_le_mul_left _ hp'
    rw [← hy]
    exact (Nat.sub_le _ 1).trans (hbound.trans
      (Nat.mul_le_mul_right N (Nat.lt_two_pow_self.le.trans hc)))
end AgOutside

-- File 2026-12-28-resume/lean/Cyclic/Carry.lean

namespace AgCarry
open Finset

def sums (q : ℕ) (a : ℕ → ℕ) (A : Finset ℕ) : Finset (ZMod q) :=
  A.powerset.image fun U => ((∑ i ∈ U, a i : ℕ) : ZMod q)

theorem mem_sum {q : ℕ} {a : ℕ → ℕ} {A : Finset ℕ} {z : ZMod q} :
    z ∈ sums q a A ↔ ∃ U : Finset ℕ, U ⊆ A ∧ ((∑ i ∈ U, a i : ℕ) : ZMod q) = z := by
  simp only [sums, mem_image, mem_powerset]

theorem translate_all {q x : ℕ} [NeZero q] (hx : x.Coprime q)
    (R : Finset (ZMod q)) (hz : 0 ∈ R)
    (h : ∀ z ∈ R, (x : ZMod q) + z ∈ R) : R = univ := by
  have hm (k : ℕ) : (x : ZMod q) * (k : ZMod q) ∈ R := by
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      rw [Nat.cast_succ, mul_add, mul_one, add_comm]
      exact h _ ih
  apply eq_univ_of_forall
  intro z
  have ht := hm ((↑x : ZMod q)⁻¹ * z).val
  rw [ZMod.natCast_zmod_val, ← mul_assoc] at ht
  have hu : (↑x : ZMod q) * (↑x : ZMod q)⁻¹ = 1 := by
    simpa only [ZMod.natCast_zmod_val] using ZMod.mul_val_inv hx
  simpa [hu] using ht

/-- Adjoining a unit strictly enlarges the image unless it already covers
the cyclic group. Distinct coefficients are not required. -/
theorem size_sum {q : ℕ} [NeZero q] (a : ℕ → ℕ) (A : Finset ℕ)
    (ha : ∀ i ∈ A, (a i).Coprime q) :
    min q (A.card+1) ≤ (sums q a A).card := by
  induction A using Finset.induction_on with
  | empty =>
    have h : (0 : ZMod q) ∈ sums q a ∅ := mem_sum.mpr ⟨∅,Subset.rfl,by simp⟩
    exact le_trans (min_le_right _ _) (by simpa using Finset.card_pos.mpr ⟨_,h⟩)
  | @insert p R hp ih =>
    have hsub : sums q a R ⊆ sums q a (insert p R) := by
      intro z hz
      obtain ⟨U,hU,hu⟩ := mem_sum.mp hz
      exact mem_sum.mpr ⟨U,Subset.trans hU (subset_insert p R),hu⟩
    have hle := ih (fun i hi => ha i (mem_insert_of_mem hi))
    by_cases he : sums q a R = sums q a (insert p R)
    · have ht : sums q a R = univ := by
        refine translate_all (ha p (mem_insert_self _ _)) _
          (mem_sum.mpr ⟨∅,empty_subset _,by simp⟩) ?_
        intro z hz
        obtain ⟨U,hU,hu⟩ := mem_sum.mp hz
        rw [he]
        refine mem_sum.mpr ⟨insert p U,insert_subset_insert p hU,?_⟩
        rw [sum_insert (fun h => hp (hU h)),Nat.cast_add,hu]
      rw [← he,ht,card_univ,ZMod.card]
      exact min_le_left _ _
    · have hlt := card_lt_card (ssubset_of_subset_of_ne hsub he)
      rw [card_insert_of_notMem hp]
      omega

theorem cover {q : ℕ} [NeZero q] {a : ℕ → ℕ} {A : Finset ℕ}
    (ha : ∀ i ∈ A, (a i).Coprime q) (hs : q ≤ A.card+1) (z : ZMod q) :
    ∃ U : Finset ℕ, U ⊆ A ∧ ((∑ i ∈ U, a i : ℕ) : ZMod q) = z := by
  apply mem_sum.mp
  have hh := size_sum a A ha
  rw [min_eq_left hs] at hh
  have he := eq_univ_of_card _ (le_antisymm (card_le_univ (sums q a A))
    (by rwa [ZMod.card]))
  rw [he]
  exact mem_univ z

end AgCarry

namespace AgCarry
open Finset

theorem cycle {q d x : ℕ} (f : ZMod q → ZMod d)
    (h : ∀ z, f (z + (x : ZMod q)) = f z + (x : ZMod d)) : d ∣ q*x := by
  have he (j : ℕ) :
      f ((j : ZMod q) * ↑x) = f 0 + (j : ZMod d)*↑x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,h,ih,add_assoc]
  have ht := he q
  rw [ZMod.natCast_self,zero_mul] at ht
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul]
  exact add_left_cancel (ht.symm.trans (add_zero _).symm)

theorem avoid (q d c t u : ℕ) (A : Finset ℕ) (a : ℕ → ℕ)
    (hq : 1 < q) (hsize : 2*q ≤ A.card+1) (hc : ∀ i ∈ A, (a i).Coprime q)
    (hp : ∃ i ∈ A, ¬ d ∣ q*a i) :
    ∃ T : Finset ℕ, T ⊆ A ∧ Nat.ModEq q (c + ∑ i ∈ T, a i) t ∧
      ¬ Nat.ModEq d (c + ∑ i ∈ T, a i) u := by
  letI : NeZero q := ⟨by omega⟩
  obtain ⟨i,hi,hbad⟩ := hp
  obtain ⟨R,hR,hcR⟩ := exists_subset_card_eq
    (show q-1 ≤ (A.erase i).card by rw [card_erase_of_mem hi];omega)
  let B := A.erase i \ R
  have hB : B ⊆ A.erase i := sdiff_subset
  have hdis : Disjoint R B := disjoint_sdiff
  have hcB : q ≤ B.card + 1 := by
    unfold B
    rw [card_sdiff_of_subset hR,card_erase_of_mem hi]
    omega
  have hR' : R ⊆ A := Subset.trans hR (erase_subset _ _)
  have hB' : B ⊆ A := Subset.trans hB (erase_subset _ _)
  choose P hP eP using cover (A := R) (a := a) (q := q)
    (fun p h => hc _ (hR' h)) (by omega)
  by_contra hn
  have forced (T : Finset ℕ) (hs : T ⊆ A)
      (he : (c : ZMod q) + ((∑ j ∈ T, a j : ℕ) : ZMod q) = ↑t) :
      (c : ZMod d) + ((∑ j ∈ T, a j : ℕ) : ZMod d) = ↑u := by
    have hmod : Nat.ModEq q (c + ∑ j ∈ T, a j) t :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [Nat.cast_add,he])
    rw [← Nat.cast_add,ZMod.natCast_eq_natCast_iff]
    exact Classical.byContradiction (fun h => hn ⟨T,hs,hmod,h⟩)
  apply hbad
  apply cycle (q := q) (x := a i)
    (fun z => ((∑ j ∈ P z, a j : ℕ) : ZMod d))
  intro z
  let z' := z + (a i : ZMod q)
  obtain ⟨V,hV,eV⟩ := cover (A := B) (a := a) (q := q)
    (fun p h => hc _ (hB' h)) hcB ((t : ZMod q) - c - z')
  have hsub (v : ZMod q) : P v ∪ V ⊆ A.erase i :=
    union_subset (Subset.trans (hP v) hR) (Subset.trans hV hB)
  have hd (v : ZMod q) : Disjoint (P v) V := Disjoint.mono (hP v) hV hdis
  have he : (c : ZMod q) + z' + ((∑ j ∈ V, a j : ℕ) : ZMod q) = ↑t := by
    rw [eV]
    ring
  have h1 := forced (P z' ∪ V) (Subset.trans (hsub _) (erase_subset _ _)) (by
    rw [sum_union (hd _),Nat.cast_add,eP,← add_assoc]; exact he)
  have hnmem : i ∉ P z ∪ V := fun h => notMem_erase i A (hsub _ h)
  have h2 := forced (insert i (P z ∪ V))
    (insert_subset hi (Subset.trans (hsub _) (erase_subset _ _))) (by
      rw [sum_insert hnmem, sum_union (hd _),Nat.cast_add,Nat.cast_add,eP]
      unfold z' at he
      exact (by rw [← he]; ring))
  rw [sum_union (hd _),Nat.cast_add] at h1
  rw [sum_insert hnmem,sum_union (hd _),Nat.cast_add,Nat.cast_add] at h2
  have hz := add_left_cancel (h1.trans h2.symm)
  rw [← add_assoc,add_comm (↑(a i) : ZMod d)] at hz
  exact add_right_cancel hz

end AgCarry

-- File 2026-12-28-resume/lean/Cyclic/Valuation.lean
namespace AgCarry
open Finset AgGrid AgSupport

theorem pivot {q : ℕ} (hq : q.Prime) {A : Finset ℕ} (a : ℕ → ℕ)
    (ha : ∀ i ∈ A, (a i).Coprime q) (hs : 2*q ≤ A.card+1) :
    ∃ i ∈ A, ¬ q^2 ∣ q*a i := by
  have hl := hq.one_lt
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
  refine ⟨i,hi,fun h => ?_⟩
  rw [sq, Nat.mul_dvd_mul_iff_left hq.pos] at h
  exact (hq.coprime_iff_not_dvd.mp (ha i hi).symm) h

theorem outside (N : ℕ) (hn : 1<N) (q : ℕ) (hq : q.Prime) (hd : ¬ q ∣ N)
    (hs : 2*q ≤ N.primeFactors.card+1) :
    ∃ T : Finset ℕ, T ⊆ N.primeFactors ∧ T.Nonempty ∧
      q ∣ ((∑ p ∈ T, N / p) - 1) ∧ ¬ q ^ 2 ∣ ((∑ p ∈ T, N / p) - 1) := by
  have ha : ∀ i ∈ N.primeFactors, (N/i).Coprime q := by
    intro i hi
    exact (hq.coprime_iff_not_dvd.mpr hd).symm.of_dvd_left
      (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hi))
  obtain ⟨T,hT,hg,hh⟩ := avoid q (q^2) 0 1 1 N.primeFactors (fun i => N/i)
    hq.one_lt hs ha (pivot hq _ ha hs)
  rw [zero_add] at hg hh
  have ht : T.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hg
    exact hq.ne_one (Nat.dvd_one.mp (Nat.modEq_zero_iff_dvd.mp hg.symm))
  obtain ⟨i,hi⟩ := ht
  have hpr := Nat.prime_of_mem_primeFactors (hT hi)
  have he : 1 ≤ ∑ p ∈ T, N / p := le_trans
    (Nat.div_pos (Nat.le_of_dvd (Nat.zero_lt_of_lt hn)
      (Nat.dvd_of_mem_primeFactors (hT hi))) hpr.pos)
    (single_le_sum (f := fun j => N/j) (fun _ _ => Nat.zero_le _) hi)
  exact ⟨T,hT,⟨i,hi⟩,(Nat.modEq_iff_dvd' he).mp hg.symm,
    fun h => hh ((Nat.modEq_iff_dvd' he).mpr h).symm⟩

theorem remove {N q d b : ℕ} (hq : q.Prime) (hm : ¬ q ∣ d)
    (he : N = d*b) (h1 : q ∣ N) (h2 : ¬ q^2 ∣ N) :
    q ∣ b ∧ ¬ q ^ 2 ∣ b := by
  rw [he] at h1 h2
  exact ⟨(hq.dvd_mul.mp h1).resolve_left hm,fun h => h2 (dvd_mul_of_dvd_right h d)⟩

theorem prime_missing {N q : ℕ} {T : Finset ℕ} (hs : T ⊆ N.primeFactors)
    (hq : q.Prime) (hm : q ∉ T) : ¬ q ∣ ∏ p ∈ T, p := by
  intro hd
  have hp (p) (h : p ∈ T) := Nat.prime_of_mem_primeFactors (hs h)
  have hpos : 0 < ∏ p ∈ T, p := Finset.prod_pos (fun p h => (hp p h).pos)
  have h := Nat.mem_primeFactors.mpr ⟨hq,hd,hpos.ne'⟩
  rw [Nat.primeFactors_prod hp] at h
  exact hm h

theorem charge (N : ℕ) (hn : Target N) (q : ℕ) (hq : q.Prime)
    (hs : 2*q ≤ N.primeFactors.card) :
    ∃ T : Finset ℕ, T ⊆ N.primeFactors ∧ T.Nonempty ∧
      ∃ b : ℕ, 0 < b ∧
        ((∑ p ∈ T, N / p) - 1) = (∏ p ∈ T, p) * b ∧ q ∣ b ∧ ¬ q ^ 2 ∣ b := by
  by_cases hd : q ∣ N
  · have hmem := Nat.mem_primeFactors.mpr ⟨hq,hd,(Nat.zero_lt_of_lt hn.1).ne'⟩
    let A := N.primeFactors.erase q
    have hs' : 2*q ≤ A.card+1 := by
      unfold A
      rw [card_erase_of_mem hmem];omega
    have hA : A ⊆ N.primeFactors := erase_subset _ _
    let a : ℕ → ℕ := fun p => N/q/p
    have hdiv (p) (h : p ∈ A) : p ∣ N/q :=
      AgSupport.other (hA h) hmem (ne_of_mem_erase h)
    have ha : ∀ p ∈ A, (a p).Coprime q := by
      intro p hp
      apply Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd (hdiv p hp))
      have hnd : ¬ q ∣ N/q := by
        simpa only [AgSupport.weight, sum_singleton] using
          (AgSupport.inside hn (show ({q} : Finset ℕ) ⊆ N.primeFactors from
            singleton_subset_iff.mpr hmem) (mem_singleton_self _))
      exact (hq.coprime_iff_not_dvd.mpr hnd).symm
    let c := (N/q-1)/q
    obtain ⟨U,hU,h1,h2⟩ := avoid q (q^2) c 0 0 A a hq.one_lt hs' ha (pivot hq a ha hs')
    rw [Nat.modEq_zero_iff_dvd] at h1 h2
    have hu : q ∉ U := fun h => notMem_erase _ _ (hU h)
    have hc : q*c = N/q-1 := Nat.mul_div_cancel' (hn.2.2.2 q hq hd).1
    have hsub := insert_subset hmem (Subset.trans hU hA)
    have hne := insert_nonempty q U
    obtain ⟨b,hb,_,he⟩ := AgOutside.reduce_weight hn hsub hne
    refine ⟨insert q U,hsub,hne,b,hb,he,?_⟩
    have hpiece : (∑ p ∈ U, N/p) = q * ∑ p ∈ U, a p := by
      rw [mul_sum]
      refine sum_congr rfl fun p hp => ?_
      apply Nat.eq_of_mul_eq_mul_left (Nat.prime_of_mem_primeFactors (hA (hU hp))).pos
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors (hA (hU hp))),mul_left_comm]
      unfold a
      rw [Nat.mul_div_cancel' (hdiv p (hU hp)),Nat.mul_div_cancel' hd]
    have hle : 1 ≤ N/q :=
      Nat.div_pos (Nat.le_of_dvd (Nat.zero_lt_of_lt hn.1) hd) hq.pos
    unfold weight at he
    rw [sum_insert hu,prod_insert hu,hpiece] at he
    have heq : c + ∑ p ∈ U, a p = (∏ p ∈ U, p) * b := by
      apply Nat.eq_of_mul_eq_mul_left hq.pos
      rw [mul_add,hc,← mul_assoc,← he]
      omega
    exact remove hq (prime_missing (Subset.trans hU hA) hq hu) heq h1 h2
  · obtain ⟨T,hT,ht,h1,h2⟩ := outside N hn.1 q hq hd (by omega)
    obtain ⟨b,hb,_,he⟩ := AgOutside.reduce_weight hn hT ht
    have hm : q ∉ T := fun h => hd (Nat.dvd_of_mem_primeFactors (hT h))
    exact ⟨T,hT,ht,b,hb,he,remove hq (prime_missing hT hq hm) he h1 h2⟩
end AgCarry

/- AGOH-CHECK -/
theorem _root_.AgohLock.locked_CarryAvoid : _root_.AgohLock.CarryAvoid :=
  @_root_.AgCarry.avoid
#print axioms _root_.AgohLock.locked_CarryAvoid
theorem _root_.AgohLock.locked_CarryOutside : _root_.AgohLock.CarryOutside :=
  @_root_.AgCarry.outside
#print axioms _root_.AgohLock.locked_CarryOutside
theorem _root_.AgohLock.locked_CarryCharge : _root_.AgohLock.CarryCharge :=
  @_root_.AgCarry.charge
#print axioms _root_.AgohLock.locked_CarryCharge
