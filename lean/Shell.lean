import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/- AGOH-LOCK: statements elaborated before any author declaration. -/
namespace AgohLock
set_option autoImplicit false
/- Gluing data use natural arithmetic up to the casts in ShellQ.
   At a prime divisor i of N the shift hypothesis gives exact division
   by i - 1. ShellC always uses the integer quotient plus one. -/
abbrev ShellSupport (N : ℕ) : Finset ℕ := N.primeFactors

abbrev ShellShift (i : ℕ) : ℕ := i - 1

abbrev ShellQuot (N i : ℕ) : ℕ := (N - 1) / ShellShift i

abbrev ShellZ (N i : ℕ) : ℕ := (N / i) * (N / i + (N - 1))

abbrev ShellHeight (N : ℕ) : ℕ :=
  ∑ i ∈ ShellSupport N, ShellShift i * (ShellZ N i) ^ 2

abbrev ShellC (N : ℕ) : ℕ := ShellHeight N / N + 1

abbrev ShellSum (x : ℕ → ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (ShellShift i), x i j

abbrev ShellQ (N : ℕ) (l : ℤ) (x : ℕ → ℕ → ℤ) : ℤ :=
  (ShellC N : ℤ) * l ^ 2 +
    ∑ i ∈ ShellSupport N,
      ((∑ j ∈ Finset.range (ShellShift i), (x i j) ^ 2) +
       (ShellQuot N i : ℤ) * (ShellSum x i) ^ 2 +
       2 * l * (ShellZ N i : ℤ) * ShellSum x i)

/- Both signs of l are allowed. The coordinates outside the displayed
   ranges play no role in the form or in the conclusion of ShellAxes. -/
def ShellUnit : Prop :=
  ∀ N : ℕ, 1 < N → ¬ N.Prime → Squarefree N →
    (∀ p : ℕ, p.Prime → p ∣ N → p - 1 ∣ N - 1) →
    ((∃ l : ℤ, ∃ x : ℕ → ℕ → ℤ, ShellQ N l x = 1) ↔
      ∀ i ∈ ShellSupport N, i ∣ N / i - 1)

def ShellAxes : Prop :=
  ∀ N : ℕ, 1 < N → ¬ N.Prime → Squarefree N →
    (∀ p : ℕ, p.Prime → p ∣ N → p - 1 ∣ N - 1) →
    ∀ l : ℤ, ∀ x : ℕ → ℕ → ℤ, ShellQ N l x = 1 →
      (l.natAbs = 1 ∧ ∀ i ∈ ShellSupport N, ∀ j ∈ Finset.range (ShellShift i),
        (N : ℤ) * x i j + l * (ShellZ N i : ℤ) = 0)

def ShellTwo : Prop :=
  ∀ N : ℕ, 1 < N → ¬ N.Prime → Squarefree N →
    (∀ p : ℕ, p.Prime → p ∣ N → p - 1 ∣ N - 1) →
    ∃ x : ℕ → ℕ → ℤ, ShellQ N 0 x = 2

/- The squarefree composite 561 satisfies every shifted row, while the
   weak row at 11 fails. A difference of two coordinates in the row
   at 3 has value 2. A single coordinate in that row has value 281. -/
example :
    1 < (561 : ℕ) ∧ ¬ Nat.Prime 561 ∧ Squarefree (561 : ℕ) ∧
    (∀ i ∈ ShellSupport 561, i - 1 ∣ 561 - 1) ∧
    ¬ (11 : ℕ) ∣ 561 / 11 - 1 ∧ ShellQuot 561 3 = 280 ∧
    ShellQ 561 0 (fun i j => if i = 3 then (if j = 0 then 1 else -1) else 0) = 2 ∧
    ShellQ 561 0 (fun i j => if i = 3 ∧ j = 0 then 1 else 0) = 281 := by
  decide +kernel

/- The prime 3 is excluded by the composite condition. It tests the
   two simultaneous sign choices and the sign of the mixed term.
   Changing the unobserved coordinates does not change the value. -/
example :
    Nat.Prime 3 ∧ ShellZ 3 3 = 3 ∧ ShellC 3 = 7 ∧
    ShellQ 3 1 (fun _ _ => -1) = 1 ∧
    ShellQ 3 (-1) (fun _ _ => 1) = 1 ∧
    ShellQ 3 1 (fun _ _ => 1) = 25 ∧
    ShellQ 3 1 (fun i j => if i = 3 ∧ j < 2 then -1 else 10) = 1 := by
  decide +kernel

/- Omitting the shift at 3 admits N = 6. For l = 2 and active
   coordinates (-7, -4, -3) the value is one, despite a failed weak
   row. This also violates both conclusions about the unit vector. -/
example :
    1 < (6 : ℕ) ∧ ¬ Nat.Prime 6 ∧ Squarefree (6 : ℕ) ∧
    ¬ (3 - 1 : ℕ) ∣ 6 - 1 ∧ ¬ (∀ i ∈ ShellSupport 6, i ∣ 6 / i - 1) ∧
    ShellQuot 6 3 = 2 ∧ ShellC 6 = 162 ∧
    ShellQ 6 2 (fun i j => if i = 2 then -7 else (if j = 0 then -4 else -3)) = 1 ∧
    (2 : ℤ).natAbs ≠ 1 ∧ (6 : ℤ) * (-7) + 2 * (ShellZ 6 2 : ℤ) ≠ 0 := by
  decide +kernel
end AgohLock

/- AGOH-SOURCE -/
/- Agoh–Giuga • full support. Reused sources are identified at their boundaries. -/
-- File 2026-12-28-resume/lean/Gluing.lean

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

-- File 2026-12-28-resume/lean/Topology/Arms.lean
namespace AgShell
open AgGlue Finset

def tot (p : ℕ) (x : ℕ → ℤ) := ∑ j ∈ range (p-1), x j
def arm (p h : ℕ) (x : ℕ → ℤ) :=
  (∑ j ∈ range (p-1), (x j)^2) + (h:ℤ) * (tot p x)^2

def vec (p : ℕ) (t : ℤ) (x : ℕ → ℤ) (j : ℕ) := (p:ℤ) * x j + t

theorem arm_nonneg (p h : ℕ) (x : ℕ → ℤ) : 0 ≤ arm p h x :=
  add_nonneg (sum_nonneg (fun j _ => sq_nonneg _)) (by positivity)

theorem tot_vec (p : ℕ) (t : ℤ) (x : ℕ → ℤ) :
    tot p (vec p t x) = (p:ℤ)*tot p x + ((p-1:ℕ):ℤ)*t := by
  simp only [tot,vec,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]

theorem square_est {p : ℕ} {r t : ℤ} (hp : 1<p)
    (he : r + (p:ℤ)*(t/(p:ℤ)) = t) (x : ℤ) :
    (2*r-(p:ℤ))*((p:ℤ)*x+t) + r*((p:ℤ)-r) ≤ ((p:ℤ)*x+t)^2 := by
  have hx := mul_add (p:ℤ) x (t/(p:ℤ))
  have hl' : 0 ≤ ((p:ℤ)*x+t-r)*((p:ℤ)*x+t-r+(p:ℤ)) := by
    by_cases hh : 0 ≤ x+t/(p:ℤ)
    · have hz := mul_nonneg (show 0≤(p:ℤ) by omega) hh
      apply mul_nonneg <;> linarith
    · have hz := mul_nonpos_of_nonneg_of_nonpos (show 0≤(p:ℤ) by omega)
        (show x+t/(p:ℤ)+1≤0 by omega)
      apply mul_nonneg_of_nonpos_of_nonpos <;> linarith
  linarith

theorem arm_cost {p h : ℕ} (hp : 1<p) (hh : p+1≤h)
    (t : ℤ) (x : ℕ → ℤ) (ht : ¬(p:ℤ) ∣ t) :
    (p:ℤ)^2 ≤ arm p h (vec p t x) := by
  let r := t%(p:ℤ)
  have hne : (p:ℤ) ≠ 0 := by omega
  have hr : 0<r := lt_of_le_of_ne (Int.emod_nonneg t hne)
    (Ne.symm (mt Int.dvd_iff_emod_eq_zero.mpr ht))
  have hl : r < (p:ℤ) := Int.emod_lt_of_pos _ (by omega)
  have he : r + (p:ℤ)*(t/(p:ℤ)) = t := Int.emod_add_mul_ediv t (p:ℤ)
  let y := vec p t x
  let w := -(tot p y)
  have hw : (p:ℤ)*(-(tot p x)-t)+t = w := by
    unfold w y
    rw [tot_vec,Int.natCast_sub (by omega : 1≤p)]
    ring
  have hwr : ¬ (p:ℤ) ∣ w := by
    rw [← hw, dvd_add_right (dvd_mul_right (p:ℤ) _)]
    exact ht
  have hw0 : w ≠ 0 := fun hz => hwr (hz ▸ dvd_zero _)
  have hw1 : (1:ℤ) ≤ w^2 := by
    rcases lt_or_gt_of_ne hw0 with h|h
    · nlinarith [show w≤-1 by omega]
    · nlinarith [show 1≤w by omega]
  have hlast := square_est hp he (-(tot p x)-t)
  rw [hw] at hlast
  have hsum : (∑ j ∈ range (p-1), ((2*r-(p:ℤ))*y j + r*((p:ℤ)-r))) ≤
      ∑ j ∈ range (p-1), (y j)^2 :=
    sum_le_sum (fun i _ => square_est hp he (x i))
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,
    Int.natCast_sub (by omega : 1≤p), Nat.cast_one] at hsum
  have hcomb : (p:ℤ)*(r*((p:ℤ)-r)) ≤ (∑ j ∈ range (p-1), (y j)^2)+w^2 := by
    unfold w tot at hlast ⊢
    linarith
  have hmin : (p:ℤ)-1 ≤ r*((p:ℤ)-r) := by
    nlinarith [mul_nonneg (show 0≤r-1 by omega) (show 0≤(p:ℤ)-r-1 by omega)]
  have hextra : (p:ℤ) ≤ ((h:ℤ)-1)*w^2 :=
    (show (p:ℤ) ≤ (h:ℤ)-1 by omega).trans
      (le_mul_of_one_le_right (by omega) hw1)
  change (p:ℤ)^2 ≤ (∑ j ∈ range (p-1), (y j)^2) + (h:ℤ)*(tot p y)^2
  rw [show (tot p y)^2=w^2 from (neg_sq _).symm]
  linarith [mul_le_mul_of_nonneg_left hmin (by omega : (0:ℤ)≤p)]

end AgShell

-- File 2026-12-28-resume/lean/Topology/Squares.lean
namespace AgShell
open AgGlue Finset

def Shift (N : ℕ) := ∀ p : ℕ, p.Prime → p ∣ N → p-1 ∣ N-1
def h (N p : ℕ) := (N-1)/(p-1)
def C (N : ℕ) := ht N / N + 1
def Q (N : ℕ) (l : ℤ) (x : ℕ → ℕ → ℤ) : ℤ :=
  (C N : ℤ)*l^2 + ∑ i ∈ N.primeFactors,
    (arm i (h N i) (x i) + 2*l*(z N i : ℤ)*tot i (x i))

def block (N i : ℕ) (l : ℤ) (x : ℕ → ℕ → ℤ) : ℤ :=
  arm i (h N i) (vec N (l*(z N i : ℤ)) (x i))

theorem shifted {N p : ℕ} (hn : 1<N) (hs : Shift N) (hi : p ∈ N.primeFactors) :
    (h N p:ℤ)*((p-1:ℕ):ℤ)+1 = N := by
  have he : h N p*(p-1)+1 = N := by
    unfold h
    rw [Nat.div_mul_cancel (hs p (Nat.prime_of_mem_primeFactors hi)
      (Nat.dvd_of_mem_primeFactors hi))]
    omega
  exact_mod_cast he

theorem lower_h {N p : ℕ} (hn : 1<N) (hc : ¬N.Prime)
    (hs : Shift N) (hi : p ∈ N.primeFactors) : p+1≤h N p := by
  have hp := Nat.prime_of_mem_primeFactors hi
  have hdiv := Nat.dvd_of_mem_primeFactors hi
  have hmul := Nat.mul_div_cancel' hdiv
  have h1 : 1 < N/p := by
    have hlo := Nat.div_pos (Nat.le_of_dvd (Nat.zero_lt_of_lt hn) hdiv) hp.pos
    have hne : N/p ≠ 1 := by
      intro he
      rw [he,mul_one] at hmul
      exact hc (hmul ▸ hp)
    omega
  have he : h N p*(p-1) = N-1 := Nat.div_mul_cancel (hs p hp hdiv)
  have hsub : p-1 ∣ N/p - 1 := by
    apply (Nat.dvd_add_right (dvd_mul_right (p-1) (N/p))).mp
    rw [show (p-1)*(N/p)+(N/p-1) = N-1 by
      rw [Nat.sub_mul,one_mul,hmul]; have := Nat.div_le_self N p; omega]
    exact hs p hp hdiv
  have he' := Nat.le_of_dvd (Nat.sub_pos_of_lt h1) hsub
  have hl := hp.one_lt
  by_contra! hbad
  have ht := Nat.mul_le_mul_right (p-1) (show h N p ≤ p by omega)
  rw [he,Nat.mul_sub,Nat.mul_one] at ht
  nlinarith [Nat.mul_le_mul_left p (show p ≤ N/p by omega),
    Nat.le_mul_of_pos_left p (show 0 < p by omega),
    Nat.sub_add_cancel (show p ≤ p*p from Nat.le_mul_of_pos_left _ hp.pos),
    Nat.sub_add_cancel (show 1≤N by omega)]

theorem expand (N p g : ℕ) (x : ℕ → ℤ) (t : ℤ)
    (he : (g:ℤ)*((p-1:ℕ):ℤ)+1 = N) :
    arm p g (vec N t x) =
      (N:ℤ)^2*(arm p g x+2*t*tot p x) + (N:ℤ)*((p-1:ℕ):ℤ)*t^2 := by
  have hm : (∑ j ∈ range (p-1), (vec N t x j)^2) =
      (N:ℤ)^2*(∑ j ∈ range (p-1), (x j)^2)+2*(N:ℤ)*t*tot p x+
        ((p-1:ℕ):ℤ)*t^2 := by
    calc
      _ = ∑ j ∈ range (p-1),((N:ℤ)^2*(x j)^2+2*(N:ℤ)*t*x j+t^2) := by
        exact sum_congr rfl fun j _ => by unfold vec; ring
      _ = _ := by simp only [tot,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  have hv : tot p (vec N t x) = (N:ℤ)*tot p x+((p-1:ℕ):ℤ)*t := by
    simp only [tot,vec,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  unfold arm
  rw [hm,hv,← he]
  ring

theorem complete {N : ℕ} (hn : 1<N) (hs : Shift N) (l : ℤ) (x : ℕ → ℕ → ℤ) :
    (N:ℤ)^2*Q N l x =
    (N:ℤ)*d N*l^2+∑ i ∈ N.primeFactors, block N i l x := by
  have hc : (N:ℤ)*C N = (d N:ℤ) + ht N := by
    have hle : ht N ≤ N*C N := by
      have := (gapPositive hn).1
      unfold d at this
      unfold C
      omega
    exact_mod_cast (show N*C N = d N + ht N from (Nat.sub_add_cancel hle).symm)
  have hblock :
      (∑ i ∈ N.primeFactors,block N i l x) =
      (N:ℤ)^2*(∑ i ∈ N.primeFactors,
        (arm i (h N i) (x i)+2*l*z N i*tot i (x i)))+
      (N:ℤ)*(ht N:ℤ)*l^2 := by
    unfold ht
    rw [Nat.cast_sum,mul_sum,mul_sum,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    unfold block
    rw [expand N i (h N i) (x i) _ (shifted hn hs hi), Nat.cast_mul,Nat.cast_pow]
    ring
  rw [hblock]
  unfold Q
  linear_combination (N:ℤ)*l^2*hc

end AgShell

-- File 2026-12-28-resume/lean/Topology/Short.lean
namespace AgShell
open AgGlue Finset

theorem scaled (p g : ℕ) (t : ℤ) (y : ℕ → ℤ) :
    arm p g (fun j => t*y j) = t^2 * arm p g y := by
  simp only [arm,tot,mul_pow,← mul_sum]
  ring

theorem small_block {N i : ℕ} (hn : 1<N) (hc : ¬N.Prime) (hs : Shift N)
    (hi : i ∈ N.primeFactors) (l : ℤ) (x : ℕ → ℕ → ℤ)
    (hb : block N i l x < (N:ℤ)^2) : (N:ℤ) ∣ l*(z N i : ℤ) := by
  let f : ℤ := (N/i:ℕ)
  let t : ℤ := l*((N/i + (N-1):ℕ):ℤ)
  have hmul : f*i=(N:ℤ) := by
    unfold f
    exact_mod_cast (Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hi))
  have hz : l*(z N i : ℤ) = f*t := by
    unfold z f t
    rw [Nat.cast_mul]
    ring
  by_cases ht : (i:ℤ) ∣ t
  · rw [hz,← hmul]
    exact mul_dvd_mul_left _ ht
  · have he := arm_cost (Nat.prime_of_mem_primeFactors hi).one_lt
      (lower_h hn hc hs hi) t (x i) ht
    have hv : vec N (l*(z N i : ℤ)) (x i) = fun j => f * vec i t (x i) j := by
      funext j
      rw [hz]
      unfold vec
      rw [← hmul]
      ring
    unfold block at hb
    rw [hv,scaled,← hmul,mul_pow] at hb
    exact False.elim (not_lt_of_ge (mul_le_mul_of_nonneg_left he (sq_nonneg f)) hb)

theorem even_square (s : Finset ℕ) (x : ℕ → ℤ) :
    (2:ℤ) ∣ (∑ i ∈ s,(x i)^2)-(∑ i ∈ s,x i) := by
  rw [← sum_sub_distrib]
  refine dvd_sum fun i _ => ?_
  have hd : (2:ℤ) ∣ x i ∨ (2:ℤ) ∣ x i - 1 := by omega
  rw [show x i ^ 2 - x i = (x i)*(x i-1) by ring]
  exact hd.elim (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)

theorem even_small_arm {p g : ℕ} (hg : 1<g) (x : ℕ → ℤ)
    (hb : arm p g x ≤ 1) : (2:ℤ) ∣ arm p g x := by
  have hh : 0 ≤ ∑ j ∈ range (p-1), (x j)^2 := sum_nonneg (fun j _ => sq_nonneg _)
  have ht : tot p x = 0 := by
    by_contra hne
    have h1 : (1:ℤ) ≤ (tot p x)^2 := by
      rcases lt_or_gt_of_ne hne with h|h
      · nlinarith [show tot p x ≤ -1 by omega]
      · nlinarith [show 1 ≤ tot p x by omega]
    unfold arm at hb
    have := le_mul_of_one_le_right (show (0:ℤ)≤g by omega) h1
    omega
  have he := even_square (range (p-1)) x
  change (2:ℤ) ∣ (∑ j ∈ range (p-1), (x j)^2) - tot p x at he
  simpa only [arm,ht,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,sub_zero] using he

theorem center_ne {N : ℕ} (hn : 1<N) (hc : ¬N.Prime) (hs : Shift N)
    {l : ℤ} {x : ℕ → ℕ → ℤ} (he : Q N l x = 1) : l ≠ 0 := by
  intro hl
  subst l
  simp only [Q,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,zero_mul,add_zero] at he
  have hh : (2:ℤ) ∣ ∑ i ∈ N.primeFactors, arm i (h N i) (x i) := by
    refine dvd_sum fun i hi => even_small_arm ?_ (x i) ?_
    · have := lower_h hn hc hs hi
      have := (Nat.prime_of_mem_primeFactors hi).one_lt
      omega
    · exact (single_le_sum (f:=fun p => arm p (h N p) (x p))
        (fun p _ => arm_nonneg _ _ _) hi).trans_eq he
  rw [he] at hh
  omega

end AgShell

-- File 2026-12-28-resume/lean/Topology/Shell.lean
namespace AgShell
open AgGlue Finset

theorem first {N : ℕ} (hn : 1<N) (hc : ¬N.Prime) (hsq : Squarefree N)
    (hs : Shift N) {l : ℤ} {x : ℕ → ℕ → ℤ} (he : Q N l x = 1) :
    l.natAbs = 1 ∧ d N = N ∧
      ∀ i ∈ N.primeFactors, ∀ j ∈ range (i-1), (N:ℤ)*x i j + l*(z N i:ℤ) = 0 := by
  have hl := center_ne hn hc hs he
  have hp : 0 < l.natAbs := by omega
  have ht := complete hn hs l x
  rw [he,mul_one] at ht
  have hd := (gapPositive hn).1
  have hcpos : 0 < (N:ℤ)*d N*l^2 := by positivity
  have hsum : 0 ≤ ∑ i ∈ N.primeFactors, block N i l x :=
    sum_nonneg fun i _ => arm_nonneg _ _ _
  have hv : F N ∣ l.natAbs := by
    apply (kernel N hn hsq l.natAbs).mp
    intro i hi
    have hb : block N i l x ≤ ∑ j ∈ N.primeFactors, block N j l x :=
      single_le_sum (f:=fun j => block N j l x) (fun j _ => arm_nonneg _ _ _) hi
    have hh := small_block hn hc hs hi l x (by omega)
    rwa [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at hh
  have hcost : d N * l.natAbs ^ 2 ≤ N := by
    have hz : (N:ℤ)*(d N*l.natAbs^2) ≤ (N:ℤ)*N := by
      rw [Int.natAbs_sq]
      nlinarith only [ht,hsum]
    exact_mod_cast (le_of_mul_le_mul_left hz (show (0:ℤ)<N by omega))
  have hf := (defect N hn hsq).2.2.2.1
  have hgeo : N ≤ d N * l.natAbs := by
    have hgle := Nat.le_of_dvd hd (Nat.gcd_dvd_right N (d N))
    exact hf.ge.trans (Nat.mul_le_mul hgle (Nat.le_of_dvd hp hv))
  have hunit : l.natAbs = 1 := by
    have ha := Nat.le_of_mul_le_mul_left (hcost.trans hgeo) hd
    nlinarith
  rw [hunit,one_pow,mul_one] at hcost
  rw [hunit,mul_one] at hgeo
  have heq := le_antisymm hcost hgeo
  refine ⟨hunit,heq,?_⟩
  have hzero : (∑ i ∈ N.primeFactors, block N i l x) = 0 := by
    rw [heq,← Int.natAbs_sq l,hunit] at ht
    push_cast at ht
    linarith
  have ha := (sum_eq_zero_iff_of_nonneg
    (f:=fun i => block N i l x) (fun i _ => arm_nonneg _ _ _)).mp hzero
  intro i hi j hj
  have hz := ha i hi
  let y := vec N (l*(z N i:ℤ)) (x i)
  have hb : (y j)^2 ≤ (∑ k ∈ range (i-1), (y k)^2) :=
    single_le_sum (f:=fun k => (y k)^2) (fun _ _ => sq_nonneg _) hj
  have hg : (y j)^2 ≤ block N i l x :=
    hb.trans (le_add_of_nonneg_right (show 0 ≤ (h N i : ℤ)*(tot i y)^2 by positivity))
  rw [hz] at hg
  exact sq_eq_zero_iff.mp (le_antisymm hg (sq_nonneg (y j)))

theorem shellUnit (N : ℕ) (hn : 1<N) (hc : ¬N.Prime) (hsq : Squarefree N)
    (hs : Shift N) :
    (∃ l : ℤ, ∃ x : ℕ → ℕ → ℤ, Q N l x = 1) ↔
      ∀ i ∈ N.primeFactors, i ∣ N/i-1 := by
  have heq := (defect N hn hsq).2.2.2.2
  constructor
  · rintro ⟨l,x,he⟩
    exact heq.mp (first hn hc hsq hs he).2.1
  · intro hw
    let x : ℕ → ℕ → ℤ := fun i _ => -((z N i / N : ℕ) : ℤ)
    have hb (i : ℕ) (hi : i ∈ N.primeFactors) : block N i 1 x = 0 := by
      have hz : N ∣ z N i := by
        simpa using (localKernel hn hi 1).mpr (Or.inr (hw i hi))
      have hv : vec N (1*(z N i:ℤ)) (x i) = fun _ => (0:ℤ) := by
        funext j
        have hd : (N:ℤ)*((z N i / N : ℕ) : ℤ) = (z N i:ℤ) := by
          exact_mod_cast (Nat.mul_div_cancel' hz)
        unfold vec x
        rw [mul_neg,hd,one_mul,neg_add_cancel]
      unfold block
      rw [hv]
      simp [arm,tot]
    refine ⟨1,x,?_⟩
    have hh := complete hn hs 1 x
    rw [sum_eq_zero hb,heq.mpr hw,one_pow,mul_one,add_zero,← sq] at hh
    exact mul_left_cancel₀ (by positivity : (N:ℤ)^2≠0) (hh.trans (mul_one _).symm)

theorem shellAxes (N : ℕ) (hn : 1<N) (hc : ¬N.Prime) (hsq : Squarefree N)
    (hs : Shift N) (l : ℤ) (x : ℕ → ℕ → ℤ) (he : Q N l x = 1) :
    l.natAbs=1 ∧ ∀ i ∈ N.primeFactors, ∀ j ∈ range (i-1),
        (N:ℤ)*x i j+l*(z N i:ℤ)=0 :=
  ⟨(first hn hc hsq hs he).1,(first hn hc hsq hs he).2.2⟩

theorem shellTwo (N : ℕ) (hn : 1<N) (hc : ¬N.Prime) (hsq : Squarefree N)
    (_hs : Shift N) : ∃ x : ℕ → ℕ → ℤ, Q N 0 x = 2 := by
  have hex : ∃ p ∈ N.primeFactors, 2<p := by
    by_contra! hh
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (by omega : N≠1)
    have hmem := Nat.mem_primeFactors.mpr ⟨hq,hd,(Nat.zero_lt_of_lt hn).ne'⟩
    have hsing : N.primeFactors={q} := by
      ext p
      rw [mem_singleton]
      constructor
      · intro hp
        have := (Nat.prime_of_mem_primeFactors hp).two_le
        have := hq.two_le
        have := hh q hmem
        have := hh p hp
        omega
      · rintro rfl; exact hmem
    have h := Nat.prod_primeFactors_of_squarefree hsq
    rw [hsing,prod_singleton] at h
    exact hc (h ▸ hq)
  obtain ⟨p,hp,hl⟩ := hex
  let a : ℕ → ℤ := fun j => (if j=0 then 1 else 0) + (if j=1 then -1 else 0)
  let x : ℕ → ℕ → ℤ := fun i => if i=p then a else fun _ => 0
  have hz : 0 ∈ range (p-1) := mem_range.mpr (by omega)
  have ho : 1 ∈ range (p-1) := mem_range.mpr (by omega)
  have ht : tot p a = 0 := by
    simp [tot,a,sum_add_distrib,hz,ho]
  have hsq' : (∑ j ∈ range (p-1), (a j)^2) = 2 := by
    have h (j : ℕ) : (a j)^2 =
        ((if j=0 then 1 else 0):ℤ) + (if j=1 then 1 else 0) := by
      by_cases h0 : j=0
      · subst j; norm_num [a]
      by_cases h1 : j=1
      · subst j; norm_num [a]
      simp [a,h0,h1]
    simp [h,sum_add_distrib,hz,ho]
  refine ⟨x,?_⟩
  simp only [Q,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,zero_mul,add_zero]
  rw [sum_eq_single_of_mem p hp]
  · simp only [x,if_true,arm,ht,hsq']
    norm_num
  · intro i hi hne
    simp [x,hne,arm,tot]

end AgShell

/- AGOH-CHECK -/
theorem _root_.AgohLock.locked_ShellUnit : _root_.AgohLock.ShellUnit :=
  @_root_.AgShell.shellUnit
#print axioms _root_.AgohLock.locked_ShellUnit
theorem _root_.AgohLock.locked_ShellAxes : _root_.AgohLock.ShellAxes :=
  @_root_.AgShell.shellAxes
#print axioms _root_.AgohLock.locked_ShellAxes
theorem _root_.AgohLock.locked_ShellTwo : _root_.AgohLock.ShellTwo :=
  @_root_.AgShell.shellTwo
#print axioms _root_.AgohLock.locked_ShellTwo
