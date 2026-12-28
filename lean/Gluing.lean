import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- AGOH-LOCK: statements elaborated before any author declaration. -/
namespace AgohLock
set_option autoImplicit false
/- All prime divisors are used. For N > 1 this set is nonempty and
   N / i ≥ 1 for every i in it, so GluingR and GluingD N - 1 are exact.
   The only support hypothesis in the claims is squarefreeness. -/
abbrev GluingSupport (N : ℕ) : Finset ℕ := N.primeFactors

abbrev GluingZ (N i : ℕ) : ℕ := (N / i) * (N / i + (N - 1))

abbrev GluingR (N i : ℕ) : ℕ := N / i - 1

abbrev GluingHeight (N : ℕ) : ℕ :=
  ∑ i ∈ GluingSupport N, (i - 1) * (GluingZ N i) ^ 2

/- The next multiple is strictly greater even when the height is a
   multiple of N. In that case the positive gap equals N. -/
abbrev GluingGap (N : ℕ) : ℕ :=
  N * (GluingHeight N / N + 1) - GluingHeight N

abbrev GluingD (N : ℕ) : ℕ :=
  ∑ i ∈ GluingSupport N, N / i

abbrev GluingF (N : ℕ) : ℕ :=
  ∏ i ∈ (GluingSupport N).filter (fun i => ¬ i ∣ GluingR N i), i

def GluingKernel : Prop :=
  ∀ N : ℕ, 1 < N → Squarefree N →
    ∀ l : ℕ, ((∀ i ∈ GluingSupport N, N ∣ l * GluingZ N i) ↔ GluingF N ∣ l)

def GluingDefect : Prop :=
  ∀ N : ℕ, 1 < N → Squarefree N →
    0 < GluingGap N ∧ GluingGap N ≤ N ∧
    Nat.gcd N (GluingGap N) = Nat.gcd N (GluingD N - 1) ∧
    Nat.gcd N (GluingGap N) * GluingF N = N ∧
    (GluingGap N = N ↔ ∀ i ∈ GluingSupport N, i ∣ GluingR N i)

/- At 561 the shifted rows all pass. The two failed weak rows at
   11 and 17 require the same multiplier to clear both components. -/
example :
    1 < (561 : ℕ) ∧ Squarefree (561 : ℕ) ∧
    (∀ i ∈ GluingSupport 561, i - 1 ∣ 561 - 1) ∧
    (GluingSupport 561).filter (fun i => ¬ i ∣ GluingR 561 i) = {11, 17} ∧
    GluingF 561 = 187 ∧
    (∀ i ∈ GluingSupport 561, 561 ∣ 187 * GluingZ 561 i) ∧
    ¬ (∀ i ∈ GluingSupport 561, 561 ∣ 11 * GluingZ 561 i) ∧
    ¬ (∀ i ∈ GluingSupport 561, 561 ∣ 17 * GluingZ 561 i) ∧
    (∀ i ∈ GluingSupport 561, 561 ∣ 0 * GluingZ 561 i) ∧
    GluingHeight 561 = 54863244828 ∧ GluingGap 561 = 378 ∧ GluingD 561 = 271 ∧
    Nat.gcd 561 (GluingGap 561) = 3 ∧ Nat.gcd 561 (GluingD 561 - 1) = 3 ∧
    Nat.gcd 561 (GluingGap 561) * GluingF 561 = 561 := by
  decide +kernel

/- The even squarefree composite 30 passes the weak rows and fails
   a shifted row. The failed-row product is empty. -/
example :
    Squarefree (30 : ℕ) ∧ ¬ (3 - 1 : ℕ) ∣ 30 - 1 ∧
    (∀ i ∈ GluingSupport 30, i ∣ GluingR 30 i) ∧
    (∀ i ∈ GluingSupport 30, 30 ∣ 1 * GluingZ 30 i) ∧
    GluingF 30 = 1 ∧ GluingD 30 = 31 ∧ GluingHeight 30 = 916200 ∧
    GluingGap 30 = 30 := by
  decide +kernel

/- A prime is in scope, with D - 1 = 0 and gcd(N, 0) = N. -/
example :
    Nat.Prime 101 ∧ Squarefree (101 : ℕ) ∧ GluingSupport 101 = {101} ∧
    GluingZ 101 101 = 101 ∧ GluingR 101 101 = 0 ∧ GluingF 101 = 1 ∧
    GluingD 101 = 1 ∧ GluingGap 101 = 101 ∧
    Nat.gcd 101 (GluingGap 101) = Nat.gcd 101 (GluingD 101 - 1) := by
  decide +kernel

/- Dropping squarefreeness breaks the defect assertion. The gap at
   9 is 9 despite the failed row, and the two gcd values differ. -/
example :
    1 < (9 : ℕ) ∧ ¬ Squarefree (9 : ℕ) ∧ GluingF 9 = 3 ∧
    GluingGap 9 = 9 ∧ ¬ (∀ i ∈ GluingSupport 9, i ∣ GluingR 9 i) ∧
    Nat.gcd 9 (GluingGap 9) = 9 ∧ Nat.gcd 9 (GluingD 9 - 1) = 1 := by
  decide +kernel
end AgohLock

/- AGOH-SOURCE -/
/- Agoh–Giuga • full support. Reused sources are identified at their boundaries. -/
-- File 2026-12-28-resume/lean/Topology/Gluing.lean

namespace AgGlue
open Finset

def z (N i : ℕ) := (N/i) * (N/i + (N-1))
def ht (N : ℕ) := ∑ i ∈ N.primeFactors, (i-1) * z N i ^ 2
def d (N : ℕ) := N * (ht N / N + 1) - ht N
def D (N : ℕ) := ∑ i ∈ N.primeFactors, N/i
def F (N : ℕ) := ∏ i ∈ N.primeFactors with ¬ i ∣ N/i-1, i

theorem outside {N i j : ℕ} (hi : i ∈ N.primeFactors) (hj : j ∈ N.primeFactors)
    (hne : i ≠ j) : i ∣ N/j := by
  have hp := Nat.prime_of_mem_primeFactors hi
  have hq := Nat.prime_of_mem_primeFactors hj
  have hc := hp.coprime_iff_not_dvd.mpr
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
  have hd := Nat.dvd_of_mem_primeFactors hj
  exact (Nat.dvd_div_iff_mul_dvd hd).mpr
    (hc.symm.mul_dvd_of_dvd_of_dvd hd (Nat.dvd_of_mem_primeFactors hi))

theorem coprime {N i : ℕ} (hs : Squarefree N) (hi : i ∈ N.primeFactors) :
    ¬ i ∣ N/i := by
  have hp := Nat.prime_of_mem_primeFactors hi
  have h : Squarefree (i*(N/i)) := by rwa [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hi)]
  exact hp.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul h)

theorem localResidue {N i : ℕ} (hn : 1 < N) (hi : i ∈ N.primeFactors) :
    i ∣ N/i + (N-1) ↔ i ∣ N/i - 1 := by
  have hd := Nat.dvd_of_mem_primeFactors hi
  have hlo := Nat.div_pos (Nat.le_of_dvd (by omega : 0<N) hd)
    (Nat.prime_of_mem_primeFactors hi).pos
  rw [show N/i+(N-1) = N + (N/i-1) by omega]
  exact Nat.dvd_add_right hd

theorem localKernel {N i : ℕ} (hn : 1 < N) (hi : i ∈ N.primeFactors) (l : ℕ) :
    N ∣ l*z N i ↔ i ∣ l ∨ i ∣ N/i-1 := by
  have hd := Nat.dvd_of_mem_primeFactors hi
  have hlo := Nat.div_pos (Nat.le_of_dvd (by omega : 0<N) hd)
    (Nat.prime_of_mem_primeFactors hi).pos
  have eq : i*(N/i) = N := Nat.mul_div_cancel' hd
  unfold z
  rw [mul_left_comm l]
  have hiff : N ∣ N/i * (l*(N/i+(N-1))) ↔ i ∣ l*(N/i+(N-1)) := by
    simpa only [mul_comm (N/i) i,eq] using
      (Nat.mul_dvd_mul_iff_left (b := i) (c := l*(N/i+(N-1))) hlo)
  rw [hiff,(Nat.prime_of_mem_primeFactors hi).dvd_mul,localResidue hn hi]

theorem kernel (N : ℕ) (hn : 1<N) (_hs : Squarefree N) (l : ℕ) :
    (∀ i ∈ N.primeFactors, N ∣ l*z N i) ↔ F N ∣ l := by
  constructor
  · intro h
    by_cases hz : l = 0
    · rw [hz]; exact dvd_zero _
    have hsub : N.primeFactors.filter (fun i => ¬ i ∣ N/i - 1) ⊆ l.primeFactors := by
      intro i hi
      obtain ⟨hm,he⟩ := mem_filter.mp hi
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hm,
        ((localKernel hn hm l).mp (h i hm)).resolve_right he,hz⟩
    exact dvd_trans (prod_dvd_prod_of_subset _ _ (fun i => i) hsub)
      (Nat.prod_primeFactors_dvd l)
  · intro h i hi
    apply (localKernel hn hi l).mpr
    by_cases hpass : i ∣ N/i-1
    · exact Or.inr hpass
    · exact Or.inl (dvd_trans (dvd_prod_of_mem (fun j => j) (mem_filter.mpr ⟨hi,hpass⟩)) h)

theorem gapPositive {N : ℕ} (hn : 1<N) : 0<d N ∧ d N ≤ N := by
  have h := Nat.div_add_mod (ht N) N
  have hm := Nat.mod_lt (ht N) (by omega : 0 < N)
  unfold d
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem detects {N i : ℕ} (hn : 1<N) (hs : Squarefree N) (hi : i ∈ N.primeFactors) :
    i ∣ d N ↔ i ∣ N/i-1 := by
  have hp := Nat.prime_of_mem_primeFactors hi
  have hd : i ∣ N := Nat.dvd_of_mem_primeFactors hi
  have hd' : i ∣ N*(ht N/N+1) := dvd_mul_of_dvd_left hd _
  have hle : ht N ≤ N*(ht N/N+1) := by
    have := (gapPositive hn).1
    unfold d at this
    omega
  have hb : i ∣ d N ↔ i ∣ ht N := by
    have he : d N + ht N = N*(ht N/N+1) := Nat.sub_add_cancel hle
    have hsum : i ∣ d N + ht N := by rw [he]; exact hd'
    exact ⟨fun h => (Nat.dvd_add_right h).mp hsum,
           fun h => (Nat.dvd_add_left h).mp hsum⟩
  rw [hb]
  have ho : i ∣ ∑ j ∈ N.primeFactors.erase i, (j-1)* z N j ^ 2 := by
    refine dvd_sum fun j hj => dvd_mul_of_dvd_right (dvd_pow ?_ (by decide : 2 ≠ 0)) _
    exact dvd_mul_of_dvd_left (outside hi (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm) _
  have h1 : ¬i ∣ i-1 := by
    intro h
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) h
    have := hp.one_lt
    omega
  have hsquare : i ∣ z N i ^ 2 ↔ i ∣ z N i :=
    ⟨hp.dvd_of_dvd_pow,fun h => dvd_pow h (by decide)⟩
  unfold ht
  rw [← sum_erase_add _ _ hi,Nat.dvd_add_right ho,hp.dvd_mul,or_iff_right h1,hsquare]
  unfold z
  rw [hp.dvd_mul,or_iff_right (coprime hs hi),localResidue hn hi]

end AgGlue

namespace AgGlue
open Finset

theorem viaIndex {N i : ℕ} (hn : 1<N) (hi : i ∈ N.primeFactors) :
    i ∣ D N - 1 ↔ i ∣ N/i-1 := by
  have ho : i ∣ ∑ j ∈ N.primeFactors.erase i, N/j :=
    dvd_sum fun j hj => outside hi (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm
  have hlo := Nat.div_pos
    (Nat.le_of_dvd (Nat.zero_lt_of_lt hn) (Nat.dvd_of_mem_primeFactors hi))
    (Nat.prime_of_mem_primeFactors hi).pos
  unfold D
  rw [← sum_erase_add _ _ hi,Nat.add_sub_assoc hlo,Nat.dvd_add_right ho]

theorem support_gcd {N T : ℕ} (hn : 1<N)
    (h : ∀ i ∈ N.primeFactors, i ∣ T ↔ i ∣ N/i-1) :
    (N.gcd T).primeFactors = N.primeFactors.filter (fun i => i ∣ N/i-1) := by
  ext i
  rw [mem_filter]
  constructor
  · intro hi
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hi
    obtain ⟨hiN,hiT⟩ := Nat.dvd_gcd_iff.mp hd
    have hm := Nat.mem_primeFactors.mpr ⟨hp,hiN,(Nat.zero_lt_of_lt hn).ne'⟩
    exact ⟨hm,(h i hm).mp hiT⟩
  · rintro ⟨hi,he⟩
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hi,
      Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hi) ((h i hi).mpr he),
      (Nat.gcd_pos_of_pos_left T (Nat.zero_lt_of_lt hn)).ne'⟩

theorem gcd_value {N T : ℕ} (hn : 1<N) (hs : Squarefree N)
    (h : ∀ i ∈ N.primeFactors, i ∣ T ↔ i ∣ N/i-1) :
    N.gcd T = ∏ i ∈ N.primeFactors with i ∣ N/i-1, i := by
  rw [← support_gcd hn h]
  exact (Nat.prod_primeFactors_of_squarefree
    (Squarefree.squarefree_of_dvd (Nat.gcd_dvd_left N T) hs)).symm

theorem defect (N : ℕ) (hn : 1 < N) (hs : Squarefree N) :
    0 < d N ∧ d N ≤ N ∧
    Nat.gcd N (d N) = Nat.gcd N (D N - 1) ∧
    Nat.gcd N (d N) * F N = N ∧
    (d N = N ↔ ∀ i ∈ N.primeFactors, i ∣ N/i-1) := by
  have hd := gcd_value (T := d N) hn hs (fun _ hi => detects hn hs hi)
  have he := gcd_value (T := D N-1) hn hs (fun _ hi => viaIndex hn hi)
  obtain ⟨hlo,hhi⟩ := gapPositive hn
  refine ⟨hlo,hhi,hd.trans he.symm,?_,?_⟩
  · unfold F
    rw [hd,prod_filter_mul_prod_filter_not,Nat.prod_primeFactors_of_squarefree hs]
  · constructor
    · intro h i hi
      apply (detects hn hs hi).mp
      rw [h]
      exact Nat.dvd_of_mem_primeFactors hi
    · intro h
      have hf : N.primeFactors.filter (fun i => i ∣ N/i-1) = N.primeFactors :=
        filter_eq_self.mpr h
      rw [hf,Nat.prod_primeFactors_of_squarefree hs] at hd
      exact le_antisymm hhi (Nat.le_of_dvd hlo (Nat.gcd_eq_left_iff_dvd.mp hd))

end AgGlue

/- AGOH-CHECK -/
theorem _root_.AgohLock.locked_GluingKernel : _root_.AgohLock.GluingKernel :=
  @_root_.AgGlue.kernel
#print axioms _root_.AgohLock.locked_GluingKernel
theorem _root_.AgohLock.locked_GluingDefect : _root_.AgohLock.GluingDefect :=
  @_root_.AgGlue.defect
#print axioms _root_.AgohLock.locked_GluingDefect
