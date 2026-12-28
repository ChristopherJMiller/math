import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log

/- AGOH-LOCK: statements elaborated before any author declaration. -/
namespace AgohLock
set_option autoImplicit false

abbrev OutsideRows (N : ℕ) : Prop :=
  1 < N ∧ ¬ N.Prime ∧ Squarefree N ∧
    ∀ p : ℕ, p.Prime → p ∣ N → p ∣ N / p - 1 ∧ p - 1 ∣ N - 1

abbrev OutsideCover (N : ℕ) (Q : Finset ℕ) : Prop :=
  ∀ T : Finset ℕ, T ⊆ N.primeFactors → T.Nonempty →
    ∀ q : ℕ, q.Prime → q ∣ ((∑ p ∈ T, N / p) - 1) → q ∣ N ∨ q ∈ Q

def OutsidePower : Prop :=
  ∀ N : ℕ, OutsideRows N →
    ∀ Q : Finset ℕ, OutsideCover N Q →
      ∀ h : ℕ, 2 ≤ h → 2 * h ≤ N.primeFactors.card →
        (2 : ℕ) ^ (h - 2) ≤ 2 + N.primeFactors.card + Q.card

def Outside8146 : Prop :=
  ∀ N : ℕ, OutsideRows N →
    ∀ Q : Finset ℕ, OutsideCover N Q →
      8146 ≤ N.primeFactors.card →
        (2 : ℕ) ^ (4071 : ℕ) ≤ 2 + N.primeFactors.card + Q.card

/- No composite full target is known. For N = 10 the three nonempty
   subsets give 4, 1 and 6 after subtraction. The outside prime 3
   suffices alone. Adding the support prime 2 and composite 4 is allowed. -/
example : OutsideCover 10 {3} ∧ OutsideCover 10 {2, 3, 4} := by
  have finiteCheck : ∀ T ∈ (10 : ℕ).primeFactors.powerset, T.Nonempty →
      0 < ((∑ p ∈ T, 10 / p) - 1) ∧
      ∀ q ∈ Finset.Icc 2 ((∑ p ∈ T, 10 / p) - 1),
        Nat.Prime q → q ∣ ((∑ p ∈ T, 10 / p) - 1) → q ∣ 10 ∨ q = 3 := by
    decide +kernel
  have cover : ∀ Q : Finset ℕ, 3 ∈ Q → OutsideCover 10 Q := by
    intro Q hQ T hT hne q hq hdiv
    obtain ⟨hpos, htest⟩ := finiteCheck T (Finset.mem_powerset.mpr hT) hne
    rcases htest q (Finset.mem_Icc.mpr ⟨hq.two_le, Nat.le_of_dvd hpos hdiv⟩) hq hdiv with h | h
    · exact Or.inl h
    · exact Or.inr (h.symm ▸ hQ)
  exact ⟨cover _ (by decide), cover _ (by decide)⟩

/- Omitting 3 loses the whole-support test. The weak row at 5 fails. -/
example : ¬ OutsideCover 10 {2, 4} ∧ ¬ (5 : ℕ) ∣ 10 / 5 - 1 := by
  refine ⟨fun h => ?_, by decide⟩
  have bad := h {2, 5} (by decide +kernel) (by decide) 3 (by decide) (by decide +kernel)
  exact (by decide : ¬ ((3 : ℕ) ∣ 10 ∨ 3 ∈ ({2, 4} : Finset ℕ))) bad

/- Check the h = 2 boundary with four primes and an overinclusive Q.
   At N = 210 the weak row at 5 fails. -/
example : OutsideCover 210 (Finset.range 247) ∧ ¬ (5 : ℕ) ∣ 210 / 5 - 1 ∧
    2 * 2 ≤ (210 : ℕ).primeFactors.card ∧
    (2 : ℕ) ^ (2 - 2 : ℕ) ≤ 2 + (210 : ℕ).primeFactors.card + (Finset.range 247).card := by
  refine ⟨?_, by decide, by decide +kernel, by decide +kernel⟩
  have sizes : ∀ T ∈ (210 : ℕ).primeFactors.powerset, T.Nonempty →
      0 < ((∑ p ∈ T, 210 / p) - 1) ∧ ((∑ p ∈ T, 210 / p) - 1) < 247 := by
    decide +kernel
  intro T hT hne q _ hdiv
  obtain ⟨hpos, hlt⟩ := sizes T (Finset.mem_powerset.mpr hT) hne
  exact Or.inr (Finset.mem_range.mpr (lt_of_le_of_lt (Nat.le_of_dvd hpos hdiv) hlt))

/- Check the specialization without evaluating a large power. -/
example : (2 : ℕ) ≤ 4073 ∧ 2 * 4073 = (8146 : ℕ) ∧ (4073 - 2 : ℕ) = 4071 := by
  decide
end AgohLock

/- AGOH-SOURCE -/
/- Agoh–Giuga • full support. Reused sources are identified at their boundaries. -/
-- File 2026-12-28-resume/lean/../../2026-12-27-full/lean/SupportApplication.lean

/- Agoh–Giuga • full support. Reused sources are identified at their boundaries. -/
-- File 2026-12-11-transfer/formal/start/Start.lean

namespace AgohStart
set_option maxHeartbeats 1200000

private theorem oddTotal (N : ℕ) (h1 : 1 < N) (hnp : ¬ Nat.Prime N)
    (hrows : ∀ p : ℕ, Nat.Prime p → p ∣ N → p ∣ N / p - 1 ∧ p - 1 ∣ N - 1) :
    Odd N := by
  by_contra hodd
  have h2 : 2 ∣ N := by
    rcases Nat.even_or_odd N with h | h
    · exact even_iff_two_dvd.1 h
    · exact absurd h hodd
  obtain ⟨m, rfl⟩ := h2
  have hw := (hrows 2 Nat.prime_two (Dvd.intro _ rfl)).1
  rw [Nat.mul_div_cancel_left m (by norm_num)] at hw
  have hm1 : m ≠ 1 := by rintro rfl; exact hnp Nat.prime_two
  have hm0 : m ≠ 0 := by rintro rfl; omega
  have hmodd : ¬ 2 ∣ m := by omega
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime hm1
  have hpm : p ∣ m := Nat.minFac_dvd m
  have hpodd : ¬ 2 ∣ p := fun h => hmodd (dvd_trans h hpm)
  have hs := (hrows p hp (dvd_trans hpm (Dvd.intro_left _ rfl))).2
  have h2p : 2 ∣ p - 1 := by have := hp.two_le; omega
  have := dvd_trans h2p hs
  omega

private theorem one_le_div {N p : ℕ} (hp : p.Prime) (h : p ∣ N) (hN : 1 < N) : 1 ≤ N / p :=
  Nat.div_pos (Nat.le_of_dvd (by omega) h) hp.pos

private def DSum (N : ℕ) : ℕ := ∑ p ∈ N.primeFactors, N / p

/-- For distinct primes `p, q ∣ N`, `p ∣ N / q`. -/
private theorem dvd_div_other {N p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpN : p ∣ N) (hqN : q ∣ N) (hne : q ≠ p) : p ∣ N / q := by
  have e : N = q * (N / q) := (Nat.mul_div_cancel' hqN).symm
  have hpq : p ∣ q * (N / q) := e ▸ hpN
  rcases (Nat.Prime.dvd_mul hp).1 hpq with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hq).1 h).symm hne
  · exact h

/-- `DSum N = N/p + S` with `p ∣ S`. -/
private theorem dsum_split {N p : ℕ} (_hsq : Squarefree N) (hp : p.Prime) (hpN : p ∣ N) (hN : N ≠ 0) :
    ∃ S, p ∣ S ∧ DSum N = N / p + S := by
  have hmem : p ∈ N.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpN, hN⟩
  refine ⟨∑ q ∈ N.primeFactors.erase p, N / q, ?_, ?_⟩
  · apply Finset.dvd_sum
    intro q hq
    obtain ⟨hne, hq'⟩ := Finset.mem_erase.1 hq
    obtain ⟨hqp, hqN, -⟩ := Nat.mem_primeFactors.1 hq'
    exact dvd_div_other hp hqp hpN hqN hne
  · unfold DSum
    exact (Finset.add_sum_erase _ _ hmem).symm

/-- Weak row at `p` ⇔ `p ∣ DSum N − 1`. -/
private theorem weak_iff_dsum {N p : ℕ} (hsq : Squarefree N) (hp : p.Prime) (hpN : p ∣ N) (hN : 1 < N) :
    (p ∣ N / p - 1) ↔ p ∣ DSum N - 1 := by
  obtain ⟨S, hS, hD⟩ := dsum_split hsq hp hpN (by omega)
  have h1 := one_le_div hp hpN hN
  have e : DSum N - 1 = (N / p - 1) + S := by omega
  rw [e]
  exact (Nat.dvd_add_left hS).symm

/-- A squarefree `N` divides every `X` divisible by all its prime factors. -/
private theorem sqfree_dvd {N X : ℕ} (hsq : Squarefree N) (h : ∀ p : ℕ, p.Prime → p ∣ N → p ∣ X) :
    N ∣ X := by
  have e := Nat.prod_primeFactors_of_squarefree hsq
  rw [← e]
  apply Finset.prod_primes_dvd
  · intro a ha; exact (Nat.prime_of_mem_primeFactors ha).prime
  · intro a ha; exact h a (Nat.prime_of_mem_primeFactors ha) (Nat.dvd_of_mem_primeFactors ha)

/-- A squarefree composite has at least two prime factors. -/
private theorem two_le_card {N : ℕ} (hsq : Squarefree N) (h1 : 1 < N) (h2 : ¬ N.Prime) :
    2 ≤ N.primeFactors.card := by
  have e := Nat.prod_primeFactors_of_squarefree hsq
  by_contra hc
  interval_cases hcard : N.primeFactors.card
  · rw [Finset.card_eq_zero.1 hcard] at e; simp at e; omega
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hcard
    have : a ∈ N.primeFactors := by rw [ha]; exact Finset.mem_singleton_self a
    rw [ha] at e; simp at e
    exact h2 (e ▸ Nat.prime_of_mem_primeFactors this)

private theorem two_le_dsum {N : ℕ} (hsq : Squarefree N) (h1 : 1 < N) (h2 : ¬ N.Prime) :
    2 ≤ DSum N := by
  have hc := two_le_card hsq h1 h2
  have := Finset.card_nsmul_le_sum N.primeFactors (fun p => N / p) 1 (fun p hp =>
    one_le_div (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp) h1)
  unfold DSum
  simp at this
  omega


private theorem massEq (N m : ℕ) (h1 : 1 < N) (he : DSum N = m * N + 1) :
    (∑ p ∈ N.primeFactors, (1 : ℚ) / p) = (m : ℚ) + 1 / N := by
  have hn : 0 < (N : ℚ) := by exact_mod_cast (show 0 < N by omega)
  have hsum : (∑ p ∈ N.primeFactors, (1 : ℚ) / p) * N = (m : ℚ) * N + 1 := by
    rw [Finset.sum_mul]
    have hnat : (∑ p ∈ N.primeFactors, ((N/p : ℕ) : ℚ)) = (m : ℚ) * N + 1 := by
      rw [← Nat.cast_sum]
      unfold DSum at he
      exact_mod_cast he
    refine Eq.trans (Finset.sum_congr rfl ?_) hnat
    intro p hp
    have hp' : 0 < (p : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    have hm : (N/p)*p = N := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)
    have hm' : ((N / p : ℕ) : ℚ)*p = N := by exact_mod_cast hm
    field_simp
    first | exact hm'.symm | linarith only [hm']
  field_simp
  linarith only [hsum]

theorem start (N : ℕ) (h1 : 1 < N) (hnp : ¬ Nat.Prime N) (hsq : Squarefree N)
    (hrows : ∀ p : ℕ, Nat.Prime p → p ∣ N → p ∣ N / p - 1 ∧ p - 1 ∣ N - 1) :
    Odd N ∧
    (∀ p ∈ N.primeFactors, Nat.Prime p) ∧
    (∀ p ∈ N.primeFactors, Odd p) ∧
    (∀ p ∈ N.primeFactors, ∀ q ∈ N.primeFactors, ¬ p ∣ q - 1) ∧
    ∃ m : ℕ, 1 ≤ m ∧ (∑ p ∈ N.primeFactors, N / p) = m * N + 1 ∧
      (∑ p ∈ N.primeFactors, (1 : ℚ) / p) = (m : ℚ) + 1 / N := by
  have hodd := oddTotal N h1 hnp hrows
  refine ⟨hodd, fun p hp => Nat.prime_of_mem_primeFactors hp, ?_, ?_, ?_⟩
  · intro p hp
    have hpN := Nat.dvd_of_mem_primeFactors hp
    rcases Nat.even_or_odd p with h | h
    · have hd : 2 ∣ N := dvd_trans (even_iff_two_dvd.1 h) hpN
      rw [Nat.odd_iff] at hodd
      omega
    · exact h
  · intro p hp q hq hpq
    have hs := (hrows q (Nat.prime_of_mem_primeFactors hq)
      (Nat.dvd_of_mem_primeFactors hq)).2
    have hdiv : p ∣ N - (N - 1) :=
      Nat.dvd_sub (Nat.dvd_of_mem_primeFactors hp) (dvd_trans hpq hs)
    rw [show N - (N - 1) = 1 by omega] at hdiv
    exact (Nat.prime_of_mem_primeFactors hp).one_lt.ne' (Nat.dvd_one.1 hdiv)
  · have hD := two_le_dsum hsq h1 hnp
    have hdvd : N ∣ DSum N - 1 := sqfree_dvd hsq (fun p hp hpN =>
      (weak_iff_dsum hsq hp hpN h1).1 (hrows p hp hpN).1)
    obtain ⟨m, hm⟩ := hdvd
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm'
      · simp at hm; omega
      · exact hm'
    have he : DSum N = m*N+1 := by rw [mul_comm]; omega
    exact ⟨m, hm1, he, massEq N m h1 he⟩

end AgohStart

-- File 2026-12-27-full/lean/Grid/Count.lean

namespace AgGrid
open Finset

/-- Cumulative length before the interval for p in a set S. -/
def origin (N : ℕ) (S : Finset ℕ) (p : ℕ) : ℕ :=
  ∑ q ∈ S with q < p, N / q

/-- The two local divisibilities are used together, before any summation. -/
theorem blockSize {N p : ℕ} (hn : 1 < N) (hp : p.Prime) (hd : p ∣ N)
    (hw : p ∣ N / p - 1) (hs : p - 1 ∣ N - 1) :
    ∃ a : ℕ, N / p = p * (p-1) * a + 1 := by
  have he : 1 ≤ N / p := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos
  have hid : N - 1 = (p-1) * (N/p) + (N/p - 1) := by
    have hm := Nat.mul_div_cancel' hd
    have : p * (N/p) = (p-1) * (N/p) + (N/p) := by
      conv => lhs; lhs; rw [← Nat.sub_add_cancel hp.one_lt.le]
      rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [hid] at hs
  have hd' : p - 1 ∣ N / p - 1 :=
    (Nat.dvd_add_right (dvd_mul_right (p-1) (N/p))).mp hs
  have hc : Nat.Coprime p (p-1) :=
    (Nat.coprime_self_sub_right hp.one_lt.le).mpr (Nat.coprime_one_right p)
  obtain ⟨a, ha⟩ := hc.mul_dvd_of_dvd_of_dvd hw hd'
  exact ⟨a, by omega⟩

theorem start_zero {N p : ℕ} {S : Finset ℕ} (hs : S ⊆ N.primeFactors)
    (hp : p ∈ N.primeFactors) : p ∣ origin N S p := by
  apply dvd_sum
  intro q hq
  obtain ⟨hq', hlt⟩ := mem_filter.mp hq
  have hqN := Nat.dvd_of_mem_primeFactors (hs hq')
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hqq := Nat.prime_of_mem_primeFactors (hs hq')
  have he : p ∣ q * (N/q) := by
    rw [Nat.mul_div_cancel' hqN]
    exact Nat.dvd_of_mem_primeFactors hp
  rcases hpp.dvd_mul.mp he with h | h
  · exact False.elim (hlt.ne' ((Nat.prime_dvd_prime_iff_eq hpp hqq).mp h))
  · exact h

/-- Each row of the incidence tensor occupies one consecutive block. -/
theorem concatenate {R : Type*} [AddCommMonoid R] (N : ℕ) (S : Finset ℕ) (f : ℕ → R) :
    (∑ p ∈ S, ∑ j ∈ range (N/p), f (origin N S p + j)) =
    ∑ j ∈ range (∑ p ∈ S, N/p), f j := by
  induction S using Finset.induction_on_max with
  | h0 => simp
  | step p S hlt ih =>
    have hp : p ∉ S := fun h => (lt_irrefl _) (hlt p h)
    have hprev : ∀ q ∈ S, origin N (insert p S) q = origin N S q := by
      intro q hq
      simp [origin, Finset.filter_insert, not_lt.mpr (hlt q hq).le]
    have hlast : origin N (insert p S) p = ∑ q ∈ S, N/q := by
      have hf : S.filter (· < p) = S := Finset.filter_eq_self.mpr hlt
      simp [origin, Finset.filter_insert, hf]
    rw [sum_insert hp, sum_insert hp, hlast, add_comm (N/p), sum_range_add, ← ih]
    rw [add_comm]
    exact congrArg (· + _) (sum_congr rfl (fun q hq => by rw [hprev q hq]))

theorem repeat_period {R : Type*} [AddCommMonoid R] {f : ℕ → R} {d : ℕ}
    (hf : ∀ j, f (j+d) = f j) (k j : ℕ) : f (j+d*k) = f j := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, hf, ih]

theorem fold_period {R : Type*} [AddCommMonoid R] {f : ℕ → R} {d : ℕ}
    (hf : ∀ j, f (j+d) = f j) (k : ℕ) :
    (∑ j ∈ range (d*k), f j) = k • (∑ j ∈ range d, f j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add, ih, succ_nsmul]
    congr 1
    exact sum_congr rfl (fun j _ => by rw [Nat.add_comm, repeat_period hf])

theorem fold_one {R : Type*} [AddCommMonoid R] {f : ℕ → R} {d : ℕ}
    (hf : ∀ j, f (j+d) = f j) (k : ℕ) :
    (∑ j ∈ range (d*k+1), f j) = k • (∑ j ∈ range d, f j) + f 0 := by
  rw [sum_range_succ, fold_period hf]
  have he := repeat_period hf k 0
  rw [Nat.zero_add] at he
  rw [he]

end AgGrid

-- File 2026-12-27-full/lean/Grid/Fold.lean

namespace AgGrid
open Finset

theorem shift_sum {R : Type*} [AddCancelCommMonoid R] {f : ℕ → R} {d : ℕ}
    (hf : ∀ j, f (j+d) = f j) (b : ℕ) :
    (∑ j ∈ range d, f (b+j)) = ∑ j ∈ range d, f j := by
  have h := sum_range_add f b d
  rw [Nat.add_comm b d, sum_range_add] at h
  have ht : (∑ j ∈ range b, f (d+j)) = ∑ j ∈ range b, f j := by
    exact sum_congr rfl fun j _ => by rw [Nat.add_comm, hf]
  rw [ht, add_comm (∑ j ∈ range d, f j)] at h
  exact (add_left_cancel h).symm

theorem count_period {R : Type*} [AddCancelCommMonoid R] {f : ℕ → R} {d : ℕ}
    (hf : ∀ j, f (j+d) = f j) (b k : ℕ) :
    (∑ j ∈ range (d*k), f (b+j)) = k • (∑ j ∈ range d, f j) := by
  rw [fold_period (f := fun j => f (b+j)) (d := d) (fun j => by dsimp; rw [← Nat.add_assoc, hf]),
    shift_sum hf]

theorem count_one {R : Type*} [AddCancelCommMonoid R] {f : ℕ → R} {d : ℕ}
    (hf : ∀ j, f (j+d) = f j) (b k : ℕ) :
    (∑ j ∈ range (d*k+1), f (b+j)) = k • (∑ j ∈ range d, f j) + f b := by
  rw [sum_range_succ, count_period hf, repeat_period hf]

def hit (d y j : ℕ) : ℕ := if j % d = y then 1 else 0

theorem hit_period (d y j : ℕ) : hit d y (j+d) = hit d y j := by
  simp [hit]

theorem hit_sum {y d : ℕ} (hy : y < d) :
    (∑ j ∈ range d, hit d y j) = 1 := by
  rw [sum_eq_single_of_mem y (mem_range.mpr hy)]
  · simp [hit, Nat.mod_eq_of_lt hy]
  · intro b hb hby
    simp [hit, Nat.mod_eq_of_lt (mem_range.mp hb), hby]

def joint (p r y z j : ℕ) : ℕ := if j % p = y ∧ j % r = z then 1 else 0

theorem joint_period (p r y z j : ℕ) :
    joint p r y z (j+p*r) = joint p r y z j := by
  simp only [joint, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_right]

theorem joint_sum {p r y z : ℕ} (co : Nat.Coprime p r) (hy : y < p) (hz : z < r) :
    (∑ j ∈ range (p*r), joint p r y z j) = 1 := by
  let k := Nat.chineseRemainder co y z
  have hk : (k : ℕ) < p*r := Nat.chineseRemainder_lt_mul co y z (by omega) (by omega)
  have hy' : (k : ℕ) % p = y := Eq.trans k.prop.1 (Nat.mod_eq_of_lt hy)
  have hz' : (k : ℕ) % r = z := Eq.trans k.prop.2 (Nat.mod_eq_of_lt hz)
  rw [sum_eq_single_of_mem k.val (mem_range.mpr hk)]
  · simp [joint, hy', hz']
  · intro b hb hbk
    have hne : ¬(b % p = y ∧ b % r = z) := by
      rintro ⟨h1,h2⟩
      have h : b ≡ k [MOD p*r] := (Nat.modEq_and_modEq_iff_modEq_mul co).mp
        ⟨show b % p = k.val % p by rw [hy',h1], show b % r = k.val % r by rw [hz',h2]⟩
      apply hbk
      exact (Nat.mod_eq_of_lt (mem_range.mp hb)).symm.trans
        (Eq.trans h (Nat.mod_eq_of_lt hk))
    simp [joint,hne]

theorem local_joint {N p : ℕ} (hn : 1 < N) (hnp : ¬ N.Prime) (hp : p ∈ N.primeFactors)
    (hw : p ∣ N / p - 1) (hs : p - 1 ∣ N - 1) :
    ∃ c : ℕ, 0 < c ∧ N/p = p * (p-1) * c + 1 ∧
        p ∣ origin N N.primeFactors p ∧
        ∀ y z : ℕ, y < p → z < p-1 →
          (∑ j ∈ range (N/p), joint p (p-1) y z (origin N N.primeFactors p + j)) =
            c + if y = 0 ∧ z = origin N N.primeFactors p % (p-1) then 1 else 0 := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨c,hc⟩ := blockSize hn hp' hd hw hs
  have hcpos : 0 < c := by
    by_contra! h
    have hc0 : c = 0 := by omega
    rw [hc0, mul_zero, zero_add] at hc
    have he := Nat.mul_div_cancel' hd
    rw [hc, mul_one] at he
    exact hnp (he ▸ hp')
  have hb := start_zero (Finset.Subset.refl _) hp
  refine ⟨c,hcpos,hc,hb,?_⟩
  intro y z hy hz
  have co : p.Coprime (p-1) :=
    (Nat.coprime_self_sub_right hp'.one_lt.le).mpr (Nat.coprime_one_right p)
  rw [hc, count_one (joint_period p (p-1) y z), joint_sum co hy hz]
  simp [joint, Nat.dvd_iff_mod_eq_zero.mp hb, eq_comm]

end AgGrid

-- File 2026-12-27-full/lean/Grid/Slice.lean

namespace AgGrid
open Finset

/-- The number of complete cycles removed outside a d-slice. -/
def outside (N d : ℕ) : ℕ :=
  ∑ p ∈ N.primeFactors with ¬ p ∣ d, N / p / d

def sliced (N d y : ℕ) : ℕ :=
  ∑ p ∈ N.primeFactors with p ∣ d,
    ∑ j ∈ range (N/p), hit d y (origin N N.primeFactors p + j)

theorem slice_account {N m d y : ℕ}
    (hs : (∑ p ∈ N.primeFactors, N / p) = m * N + 1)
    (hd : d ∣ N) (hy : y < d) :
    sliced N d y + outside N d = m * (N/d) + (if y = 0 then 1 else 0) := by
  let f := fun p => ∑ j ∈ range (N/p), hit d y (origin N N.primeFactors p + j)
  have h0 : (∑ p ∈ N.primeFactors, f p) = m * (N/d) + (if y = 0 then 1 else 0) := by
    have e : m*N = d*(m*(N/d)) := by
      rw [mul_left_comm d, Nat.mul_div_cancel' hd]
    unfold f
    rw [concatenate, hs, e, fold_one (hit_period d y), hit_sum hy]
    simp [hit, eq_comm]
  have h1 : outside N d = ∑ p ∈ N.primeFactors with ¬ p ∣ d, f p := by
    apply sum_congr rfl
    intro p hp
    obtain ⟨hpN,hpd⟩ := mem_filter.mp hp
    have hq := Nat.prime_of_mem_primeFactors hpN
    have he := Nat.dvd_of_mem_primeFactors hpN
    have hp' := hq.coprime_iff_not_dvd.mpr hpd
    have hdiv : d ∣ N/p := (Nat.dvd_div_iff_mul_dvd he).mpr
      (hp'.mul_dvd_of_dvd_of_dvd he hd)
    unfold f
    have hc := count_period (hit_period d y) (origin N N.primeFactors p) (N/p/d)
    rw [Nat.mul_div_cancel' hdiv, hit_sum hy, smul_eq_mul, mul_one] at hc
    exact hc.symm
  rw [h1]
  exact (sum_filter_add_sum_filter_not N.primeFactors (fun p => p ∣ d) f).trans h0

theorem slice_bound {N m d : ℕ}
    (hs : (∑ p ∈ N.primeFactors, N / p) = m * N + 1)
    (hd : d ∣ N) (hd1 : 1 < d) :
    ∃ a : ℕ, ∀ y : ℕ, y < d → sliced N d y = a + (if y = 0 then 1 else 0) := by
  have one := slice_account hs hd hd1
  simp only [one_ne_zero, if_false, Nat.add_zero] at one
  refine ⟨sliced N d 1, ?_⟩
  intro y hy
  have eq := slice_account hs hd hy
  omega

/-- Prime-indexed slices of a single interval tensor, all at once. -/
theorem grid (N : ℕ)
    (H : 1 < N ∧ ¬ N.Prime ∧ Squarefree N ∧
      ∀ p : ℕ, p.Prime → p ∣ N → p ∣ N/p-1 ∧ p-1 ∣ N-1) :
    ∃ m : ℕ, 0 < m ∧ (∑ p ∈ N.primeFactors, N / p) = m * N + 1 ∧
      (∀ d : ℕ, d ∣ N → 1 < d → ∃ a : ℕ, ∀ y : ℕ, y < d →
        sliced N d y = a + (if y = 0 then 1 else 0)) ∧
      ∀ p ∈ N.primeFactors, ∃ c : ℕ, 0 < c ∧ N/p = p*(p-1)*c + 1 ∧
        p ∣ origin N N.primeFactors p ∧
        ∀ y z : ℕ, y < p → z < p-1 →
          (∑ j ∈ range (N/p), joint p (p-1) y z (origin N N.primeFactors p + j)) =
            c + if y = 0 ∧ z = origin N N.primeFactors p % (p-1) then 1 else 0 := by
  obtain ⟨hn,hnp,hsq,hrows⟩ := H
  obtain ⟨_,_,_,_,m,hm,hs,_⟩ := AgohStart.start N hn hnp hsq hrows
  refine ⟨m,hm,hs,fun _ hd hd1 => slice_bound hs hd hd1, ?_⟩
  intro p hp
  obtain ⟨hw,hshift⟩ := hrows p (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)
  exact local_joint hn hnp hp hw hshift
end AgGrid

-- File 2026-12-27-full/lean/Grid/Weighted.lean

namespace AgGrid
open Finset

theorem eval_row {d : ℕ} (hd : 0 < d) (j : ℕ) (f : ℕ → ℤ) :
    f (j%d) = ∑ y ∈ range d, (hit d y j : ℤ) * f y := by
  rw [sum_eq_single_of_mem (j%d) (mem_range.mpr (Nat.mod_lt j hd))]
  · simp [hit]
  · intro y _ hy
    simp [hit, hy.symm]

theorem eval_tensor {p r : ℕ} (hp : 0 < p) (hr : 0 < r) (j : ℕ) (g : ℕ → ℕ → ℤ) :
    g (j%p) (j%r) = ∑ y ∈ range p, ∑ z ∈ range r, (joint p r y z j : ℤ) * g y z := by
  rw [sum_eq_single_of_mem (j%p) (mem_range.mpr (Nat.mod_lt j hp))]
  · rw [sum_eq_single_of_mem (j%r) (mem_range.mpr (Nat.mod_lt j hr))]
    · simp [joint]
    · intro z _ hz
      simp [joint,hz.symm]
  · intro y _ hy
    simp [joint,hy.symm]

theorem weighted_divisor {N d a : ℕ} (hd : 1 < d)
    (ha : ∀ y : ℕ, y < d → sliced N d y = a + if y = 0 then 1 else 0)
    (f : ℕ → ℤ) :
    (∑ p ∈ N.primeFactors with p ∣ d, ∑ j ∈ range (N/p),
      f ((origin N N.primeFactors p + j) % d)) =
        (a:ℤ) * (∑ y ∈ range d, f y) + f 0 := by
  have hp : 0 < d := by omega
  calc
    _ = ∑ y ∈ range d, (sliced N d y : ℤ) * f y := by
      simp_rw [eval_row hp _ f, sliced, Nat.cast_sum, Finset.sum_mul]
      simp_rw [show ∀ p : ℕ, (∑ j ∈ range (N/p), ∑ y ∈ range d,
          (hit d y (origin N N.primeFactors p + j) : ℤ) * f y) =
          ∑ y ∈ range d, ∑ j ∈ range (N/p),
          (hit d y (origin N N.primeFactors p + j) : ℤ) * f y from fun p => sum_comm]
      exact sum_comm
    _ = ∑ y ∈ range d, ((a:ℤ) * f y + if y = 0 then f 0 else 0) := by
      refine sum_congr rfl (fun y hy => ?_)
      rw [ha y (mem_range.mp hy)]
      by_cases h : y = 0 <;> simp [h, add_mul]
    _ = _ := by simp [sum_add_distrib, mul_sum, hp]

theorem weighted_joint {b p r e c : ℕ} (hp : 0 < p) (hr : 0 < r)
    (hc : ∀ y z : ℕ, y < p → z < r →
      (∑ j ∈ range e, joint p r y z (b+j)) = c + if y = 0 ∧ z = b%r then 1 else 0)
    (g : ℕ → ℕ → ℤ) :
    (∑ j ∈ range e, g ((b+j)%p) ((b+j)%r)) =
      (c:ℤ) * (∑ y ∈ range p, ∑ z ∈ range r, g y z) + g 0 (b%r) := by
  calc
    _ = ∑ y ∈ range p, ∑ z ∈ range r,
            ((∑ j ∈ range e, joint p r y z (b+j) : ℕ) : ℤ) * g y z := by
      simp_rw [eval_tensor hp hr _ g, Nat.cast_sum, Finset.sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_comm
    _ = ∑ y ∈ range p, ∑ z ∈ range r, ((c:ℤ) * g y z +
            if y = 0 then (if z = b%r then g 0 (b%r) else 0) else 0) := by
      refine sum_congr rfl fun y hy => sum_congr rfl fun z hz => ?_
      rw [hc y z (mem_range.mp hy) (mem_range.mp hz)]
      by_cases h : y = 0 <;> by_cases h' : z = b%r <;> simp [h,h',add_mul]
    _ = _ := by
      simp [sum_add_distrib, mul_sum, hp, Finset.sum_ite_irrel, Nat.mod_lt b hr]

theorem gridWeighted (N : ℕ) (H : 1 < N ∧ ¬ N.Prime ∧ Squarefree N ∧
      ∀ p : ℕ, p.Prime → p ∣ N → p ∣ N/p-1 ∧ p-1 ∣ N-1) :
    (∀ d : ℕ, d ∣ N → 1 < d → ∃ a : ℕ, ∀ f : ℕ → ℤ,
      (∑ p ∈ N.primeFactors with p ∣ d, ∑ j ∈ range (N/p),
        f ((origin N N.primeFactors p + j) % d)) =
          (a:ℤ) * (∑ y ∈ range d, f y) + f 0) ∧
    (∀ p ∈ N.primeFactors, ∃ c : ℕ, 0 < c ∧ ∀ g : ℕ → ℕ → ℤ,
      (∑ j ∈ range (N/p), g ((origin N N.primeFactors p + j)%p)
        ((origin N N.primeFactors p + j)%(p-1))) =
      (c:ℤ) * (∑ y ∈ range p, ∑ z ∈ range (p-1), g y z) +
        g 0 (origin N N.primeFactors p % (p-1))) := by
  obtain ⟨_,_,_,hD,hP⟩ := grid N H
  constructor
  · intro d hd hd1
    obtain ⟨a,ha⟩ := hD d hd hd1
    exact ⟨a, weighted_divisor hd1 ha⟩
  · intro p hp
    obtain ⟨c,hc,_,_,h⟩ := hP p hp
    have hp' := (Nat.prime_of_mem_primeFactors hp).one_lt
    exact ⟨c,hc,weighted_joint (by omega) (by omega) h⟩

end AgGrid

-- File 2026-12-27-full/lean/Grid/Entries.lean

namespace AgGrid
open Finset

def Target (N : ℕ) : Prop :=
  1 < N ∧ ¬ N.Prime ∧ Squarefree N ∧
  ∀ p : ℕ, p.Prime → p ∣ N → p ∣ N/p-1 ∧ p-1 ∣ N-1

def marking (N d : ℕ) := N.primeFactors.filter (fun p => p ∣ d)

def E (N p : ℕ) : ℤ := (N/p : ℕ)
def W (p : ℕ) : ℤ := (p:ℤ) - 1
def δ (r p : ℕ) : ℤ := if r = p then 1 else 0

def B (N r p : ℕ) : ℤ :=
  ((∑ j ∈ range (N/p), hit r 0 (origin N N.primeFactors p + j) : ℕ) : ℤ) - δ r p

def H (N r p : ℕ) : ℤ := δ r p + B N r p * W p

theorem prime_len {N p : ℕ} (hp : p ∈ N.primeFactors) :
    E N p * (p:ℤ) = (N:ℤ) := by
  unfold E
  exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)

theorem diagBlock {N p : ℕ} (hn : Target N) (hp : p ∈ N.primeFactors) :
    ∃ c : ℤ, 0 < c ∧ E N p = p * W p * c + 1 ∧ B N p p = W p * c := by
  have pprime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨hw,hs⟩ := hn.2.2.2 p pprime (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨c,hc,he,hb,_⟩ := local_joint hn.1 hn.2.1 hp hw hs
  refine ⟨(c:ℤ), by exact_mod_cast hc, ?_, ?_⟩
  · unfold E W
    rw [he, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_one,
        Int.natCast_sub pprime.one_lt.le, Nat.cast_one]
  · unfold B
    rw [he, Nat.mul_assoc, count_one (hit_period p 0), hit_sum pprime.pos]
    simp [δ, hit, Nat.dvd_iff_mod_eq_zero.mp hb, W, Int.natCast_sub pprime.one_lt.le]

theorem cellBlock {N r p : ℕ} (hn : Target N)
    (hr : r ∈ N.primeFactors) (hp : p ∈ N.primeFactors) :
    (r:ℤ) * B N r p + δ r p = E N p := by
  by_cases eq : r = p
  · subst r
    obtain ⟨c,_,he,hb⟩ := diagBlock hn hp
    rw [hb,he]
    simp [δ,mul_assoc]
  have rp := Nat.prime_of_mem_primeFactors hr
  have pp := Nat.prime_of_mem_primeFactors hp
  have cr : r.Coprime p :=
    rp.coprime_iff_not_dvd.mpr (fun h => eq ((Nat.prime_dvd_prime_iff_eq rp pp).mp h))
  have hd := Nat.dvd_of_mem_primeFactors hp
  have hr' : r ∣ N/p := (Nat.dvd_div_iff_mul_dvd hd).mpr
    (cr.symm.mul_dvd_of_dvd_of_dvd hd (Nat.dvd_of_mem_primeFactors hr))
  have he := count_period (hit_period r 0) (origin N N.primeFactors p) (N/p/r)
  rw [Nat.mul_div_cancel' hr', hit_sum rp.pos, smul_eq_mul, mul_one] at he
  simp only [B, he, δ, if_neg eq, sub_zero, add_zero, E]
  exact_mod_cast Nat.mul_div_cancel' hr'

theorem Bsymm {N r p : ℕ} (hn : Target N)
    (hr : r ∈ N.primeFactors) (hp : p ∈ N.primeFactors) :
    B N r p = B N p r := by
  by_cases eq : r = p
  · rw [eq]
  have h := cellBlock hn hr hp
  have g := cellBlock hn hp hr
  simp only [δ, if_neg eq, if_neg (Ne.symm eq), add_zero] at h g
  have hr' : (r:ℤ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).ne_zero
  have hp' : (p:ℤ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  apply mul_left_cancel₀ (mul_ne_zero hr' hp')
  linear_combination (p:ℤ)*h - (r:ℤ)*g + prime_len hp - prime_len hr

theorem complement {N r p : ℕ} (hn : Target N)
    (hr : r ∈ N.primeFactors) (hp : p ∈ N.primeFactors) :
    B N r p + H N r p = E N r := by
  unfold H W
  rw [Bsymm hn hr hp, show δ r p = δ p r by simp [δ,eq_comm]]
  linear_combination cellBlock hn hp hr

theorem shifted_cell {N r p : ℕ} (hn : Target N)
    (hr : r ∈ N.primeFactors) (hp : p ∈ N.primeFactors) :
    (r:ℤ)* H N r p - δ r p = E N p * W p := by
  have he := cellBlock hn hr hp
  have hd : (r:ℤ) * δ r p = (p:ℤ) * δ r p := by
    by_cases h : r = p
    · rw [h]
    · simp [δ,h]
  unfold H W
  linear_combination ((p:ℤ)-1)*he + hd

end AgGrid

-- File 2026-12-27-full/lean/Grid/Image.lean

namespace AgGrid
open Finset

def dot (N : ℕ) (S : Finset ℕ) (w x : ℕ → ℤ) : ℤ :=
  ∑ p ∈ S, E N p * w p * x p

def tot (N : ℕ) (S : Finset ℕ) (w : ℕ → ℤ) : ℤ :=
  ∑ p ∈ S, E N p * w p

def readout (S : Finset ℕ) (w y : ℕ → ℤ) : ℤ :=
  ∑ p ∈ S, w p * y p

theorem action {N : ℕ} {S : Finset ℕ} {w : ℕ → ℤ} {A : ℕ → ℕ → ℤ} {ε : ℤ}
    (ha : ∀ r ∈ S, ∀ p ∈ S, (r:ℤ)*A r p + ε*δ r p = E N p * w p)
    (x : ℕ → ℤ) (r : ℕ) (hr : r ∈ S) :
    (r:ℤ) * (∑ p ∈ S, A r p * x p) + ε*x r = dot N S w x := by
  have one : (∑ p ∈ S, δ r p * x p) = x r := by simp [δ, ite_mul, hr]
  conv => lhs; rhs; rhs; rw [← one]
  simp only [dot, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  linear_combination x p * ha r hr p hp

theorem dot_sub {N : ℕ} {S : Finset ℕ} (hS : S ⊆ N.primeFactors)
    (w y : ℕ → ℤ) (z : ℤ) :
    dot N S w (fun p => z - (p:ℤ)*y p) =
      tot N S w * z - (N:ℤ) * readout S w y := by
  simp only [dot, tot, readout, sum_mul, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  linear_combination -(w p * y p) * prime_len (hS hp)

theorem sol_iff {N : ℕ} {S : Finset ℕ} {w : ℕ → ℤ} {A : ℕ → ℕ → ℤ} {ε : ℤ}
    (hS : S ⊆ N.primeFactors) (hε : ε*ε=1)
    (ha : ∀ r ∈ S, ∀ p ∈ S, (r:ℤ)*A r p + ε*δ r p = E N p * w p)
    (y : ℕ → ℤ) :
    (∃ x : ℕ → ℤ, ∀ r ∈ S, (∑ p ∈ S, A r p * x p) = y r) ↔
      (tot N S w - ε) ∣ (N:ℤ) * readout S w y := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨dot N S w x, ?_⟩
    have hd : dot N S w (fun p => dot N S w x - (p:ℤ)*y p) = ε * dot N S w x := by
      unfold dot
      rw [mul_sum]
      refine sum_congr rfl fun p hp => ?_
      have he := action ha x p hp
      rw [hx p hp] at he
      change E N p * w p * (dot N S w x - (p:ℤ) * y p) = ε * (E N p * w p * x p)
      linear_combination -(E N p * w p) * he
    rw [dot_sub hS] at hd
    linear_combination -hd
  · rintro ⟨z,hz⟩
    let x := fun p : ℕ => ε * (z - (p:ℤ)*y p)
    have he : dot N S w x = z := by
      have hf : dot N S w x = ε * dot N S w (fun p => z - (p:ℤ)*y p) := by
        simp only [dot,x,mul_sum]
        exact sum_congr rfl fun p _ => by ring
      rw [hf,dot_sub hS,hz]
      linear_combination z * hε
    refine ⟨x, fun r hr => ?_⟩
    have hh := action ha x r hr
    rw [he] at hh
    have hinj : (r:ℤ) ≠ 0 := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (hS hr)).ne_zero
    apply mul_left_cancel₀ hinj
    have hεx : ε*x r = z - (r:ℤ)*y r := by
      dsimp [x]
      rw [← mul_assoc,hε,one_mul]
    rw [hεx] at hh
    linear_combination hh

theorem remove_index {N d : ℕ} (hd : d ∣ N) (hd1 : 1 < d)
    (w : ℕ → ℤ) {a ε : ℤ} (hε : ε*ε=1)
    (ha : (d:ℤ)*a = tot N (marking N d) w - ε) (s : ℤ) :
    (tot N (marking N d) w - ε ∣ (N:ℤ)*s) ↔ a ∣ s := by
  have hd0 : (d:ℤ) ≠ 0 := by omega
  have hN : (N:ℤ) = (d:ℤ)*((N/d:ℕ):ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hd).symm
  rw [← ha, hN, mul_assoc (d:ℤ) ((N/d:ℕ):ℤ), Int.mul_dvd_mul_iff_left hd0]
  have hdiv : ((N/d:ℕ):ℤ) ∣ tot N (marking N d) w := by
    apply dvd_sum
    intro p hp
    obtain ⟨hpN,hpd⟩ := mem_filter.mp hp
    apply dvd_mul_of_dvd_left
    refine ⟨((d/p:ℕ):ℤ), ?_⟩
    apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by exact_mod_cast
      (Nat.prime_of_mem_primeFactors hpN).ne_zero)
    have hp' : (p:ℤ)*((d/p:ℕ):ℤ) = (d:ℤ) := by exact_mod_cast Nat.mul_div_cancel' hpd
    linear_combination prime_len hpN + hN - ((N/d:ℕ):ℤ)*hp'
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨v,hv⟩ := hdiv
    refine ⟨ε*(v*u - (d:ℤ)*s), ?_⟩
    have hh : ε*s = a * (v*u-(d:ℤ)*s) := by
      linear_combination s*hv + v*hu + s*ha
    linear_combination ε*hh - s*hε
  · intro h
    exact dvd_mul_of_dvd_right h _

end AgGrid

-- File 2026-12-27-full/lean/Grid/Parameters.lean

namespace AgGrid
open Finset

theorem in_support (N d : ℕ) : marking N d ⊆ N.primeFactors :=
  Finset.filter_subset _ _

theorem outside_len {N d : ℕ} (hd : d ∣ N) :
    ∑ p ∈ N.primeFactors with ¬ p ∣ d, E N p = (d:ℤ) * outside N d := by
  simp only [outside, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hpN,hpd⟩ := mem_filter.mp hp
  have hdvd := Nat.dvd_of_mem_primeFactors hpN
  have hc := (Nat.prime_of_mem_primeFactors hpN).coprime_iff_not_dvd.mpr hpd
  have hh := (Nat.dvd_div_iff_mul_dvd hdvd).mpr (hc.mul_dvd_of_dvd_of_dvd hdvd hd)
  unfold E
  exact_mod_cast (Nat.mul_div_cancel' hh).symm

theorem mark_nonempty {N d : ℕ} (hn : 1<N) (hd : d ∣ N) (hd1 : 1<d) :
    (marking N d).Nonempty := by
  have hp := Nat.minFac_prime hd1.ne'
  have hp' := Nat.minFac_dvd d
  exact ⟨d.minFac, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨hp,dvd_trans hp' hd,by omega⟩,hp'⟩⟩

theorem Elarge {N p : ℕ} (hn : Target N) (hp : p ∈ N.primeFactors) : 1 < E N p := by
  have hp' := (Nat.prime_of_mem_primeFactors hp).one_lt
  have hw : 0 < W p := by unfold W; omega
  have hp0 : 0 < (p:ℤ) := by omega
  obtain ⟨c,hc,he,_⟩ := diagBlock hn hp
  rw [he]
  exact lt_add_of_pos_left _ (mul_pos (mul_pos hp0 hw) hc)

theorem parameters {N d : ℕ} (hn : Target N) (hd : d ∣ N) (hd1 : 1 < d) :
    ∃ a h : ℤ, 0 < a ∧ 0 < h ∧
    (d:ℤ)*a + 1 = (∑ p ∈ marking N d, E N p) ∧
    (d:ℤ)*h = 1 + (∑ p ∈ marking N d, W p * E N p) ∧
    a+h = ((marking N d).card:ℤ) * ((N/d:ℕ):ℤ) := by
  obtain ⟨m,_,hs,_,_⟩ := grid N hn
  let a : ℤ := (m:ℤ) * ((N/d:ℕ):ℤ) - outside N d
  let h := ((marking N d).card:ℤ) * ((N/d:ℕ):ℤ) - a
  have hdN : (d:ℤ) * ((N/d:ℕ):ℤ) = (N:ℤ) := by exact_mod_cast Nat.mul_div_cancel' hd
  have htot : ∑ p ∈ N.primeFactors, E N p = (m:ℤ) * (N:ℤ) + 1 := by
    unfold E
    exact_mod_cast hs
  have ha : (d:ℤ)*a+1 = (∑ p ∈ marking N d, E N p) := by
    rw [← sum_filter_add_sum_filter_not N.primeFactors (fun p => p ∣ d) (E N),
        outside_len hd] at htot
    unfold marking a
    linear_combination (m:ℤ)*hdN - htot
  have hsum : (∑ p ∈ marking N d, W p * E N p) =
      (marking N d).card * (N:ℤ) - ∑ p ∈ marking N d, E N p := by
    calc
      _ = ∑ p ∈ marking N d, ((N:ℤ) - E N p) := by
        refine sum_congr rfl fun p hp => ?_
        unfold W
        linear_combination prime_len (in_support N d hp)
      _ = _ := by simp [sum_sub_distrib]
  have hh : (d:ℤ)*h = 1 + ∑ p ∈ marking N d, W p * E N p := by
    rw [hsum]
    unfold h
    linear_combination ((marking N d).card:ℤ)*hdN - ha
  have ha' : 0 < a := by
    obtain ⟨p,hp⟩ := mark_nonempty hn.1 hd hd1
    have hle : E N p ≤ ∑ q ∈ marking N d, E N q := single_le_sum
      (fun q hq => le_trans (by norm_num : (0:ℤ) ≤ 1)
        (Elarge hn (in_support N d hq)).le) hp
    have := (Elarge hn (in_support N d hp)).trans_le hle
    have hpos : 0 < (d:ℤ)*a := by omega
    exact pos_of_mul_pos_right hpos (by omega)
  have hh' : 0 < h := by
    have hle : 0 ≤ ∑ p ∈ marking N d, W p * E N p := by
      apply sum_nonneg
      intro p hp
      have h1 := (Nat.prime_of_mem_primeFactors (in_support N d hp)).one_lt
      have h2 := Elarge hn (in_support N d hp)
      unfold W
      exact mul_nonneg (by omega) (by omega)
    have hpos : 0 < (d:ℤ)*h := by omega
    exact pos_of_mul_pos_right hpos (by omega)
  exact ⟨a,h,ha',hh',ha,hh,by unfold h; ring⟩

end AgGrid

-- File 2026-12-27-full/lean/Grid/Compression.lean
namespace AgGrid
open Finset

def imageOn (S : Finset ℕ) (A : ℕ → ℕ → ℤ) (y : ℕ → ℤ) : Prop :=
  ∃ x : ℕ → ℤ, ∀ r ∈ S, (∑ p ∈ S, A r p * x p) = y r

theorem compression (N : ℕ) (hn : Target N) (d : ℕ) (hd : d ∣ N) (hd1 : 1<d) :
    ∃ a h : ℤ, 0 < a ∧ 0 < h ∧
      (d:ℤ)*a + 1 = (∑ p ∈ marking N d, E N p) ∧
      (d:ℤ)*h = 1 + (∑ p ∈ marking N d, W p * E N p) ∧
      a+h = ((marking N d).card:ℤ) * ((N/d:ℕ):ℤ) ∧
      (∀ y : ℕ → ℤ, imageOn (marking N d) (B N) y ↔ a ∣ ∑ p ∈ marking N d, y p) ∧
      (∀ y : ℕ → ℤ, imageOn (marking N d) (H N) y ↔ h ∣ ∑ p ∈ marking N d, W p * y p) ∧
      (∀ r ∈ marking N d, ∀ p ∈ marking N d, B N r p + H N r p = E N r) ∧
      ∀ p ∈ marking N d, W p ∣ B N p p := by
  have hS := in_support N d
  obtain ⟨a,h,ha,hh,h1,h2,h3⟩ := parameters hn hd hd1
  refine ⟨a,h,ha,hh,h1,h2,h3,?_,?_,?_,?_⟩
  · intro y
    have hb : ∀ r ∈ marking N d, ∀ p ∈ marking N d,
        (r:ℤ) * B N r p + 1 * δ r p = E N p * 1 := fun r hr p hp => by
      simpa using cellBlock hn (hS hr) (hS hp)
    have hc : (d:ℤ)*a = tot N (marking N d) (fun _ => 1) - 1 := by
      simp only [tot,mul_one]
      omega
    have im := sol_iff (w := fun _ => 1) (ε := 1) hS (by norm_num) hb y
    have hfin := im.trans (remove_index hd hd1 (fun _ => 1) (by norm_num : (1:ℤ)*1=1) hc _)
    simpa only [imageOn,readout,one_mul] using hfin
  · intro y
    have hb : ∀ r ∈ marking N d, ∀ p ∈ marking N d,
        (r:ℤ)*H N r p + (-1)*δ r p = E N p * W p := by
      intro r hr p hp
      simpa only [neg_one_mul, sub_eq_add_neg] using shifted_cell hn (hS hr) (hS hp)
    have hc : (d:ℤ)*h = tot N (marking N d) W - (-1) := by
      unfold tot
      rw [h2, sub_neg_eq_add, add_comm]
      exact congrArg (· + 1) (sum_congr rfl fun p _ => mul_comm _ _)
    have he : (-1:ℤ)*(-1)=1 := by norm_num
    exact (sol_iff hS he hb y).trans (remove_index hd hd1 W he hc _)
  · exact fun _ hr _ hp => complement hn (hS hr) (hS hp)
  · intro p hp
    obtain ⟨c,_,_,hb⟩ := diagBlock hn (hS hp)
    exact ⟨c,hb⟩

end AgGrid

-- File 2026-12-27-full/lean/Support/Rows.lean

namespace AgSupport
open Finset AgGrid

/-- The numerator attached to a set of directional blocks. -/
def weight (N : ℕ) (A : Finset ℕ) : ℕ := ∑ p ∈ A, N/p

def Multiple (N Z : ℕ) : Prop :=
  ∀ A : Finset ℕ, A ⊆ N.primeFactors → A.Nonempty → weight N A - 1 ∣ Z*N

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

theorem distinct {N : ℕ} (hn : Target N) {A B : Finset ℕ}
    (ha : A ⊆ N.primeFactors) (hb : B ⊆ N.primeFactors)
    (he : weight N A = weight N B) : A=B := by
  apply Finset.Subset.antisymm
  · intro p hp
    by_contra h
    apply inside hn ha hp
    rw [he]
    exact AgSupport.outside (ha hp) hb h
  · intro p hp
    by_contra h
    apply inside hn hb hp
    rw [← he]
    exact AgSupport.outside (hb hp) ha h

noncomputable def sets {h : ℕ} {A : Finset ℕ} (ha : A.card = h) :
    Fin (2^h) ≃ ↥A.powerset :=
  Fintype.equivOfCardEq (by simp [Fintype.card_coe, card_powerset,ha])

noncomputable def positions (N : ℕ) {h : ℕ} {A : Finset ℕ} (ha : A.card = h)
    (i : Fin (2^h)) : ℤ := (weight N (sets ha i).val : ℤ)

theorem belongs {h : ℕ} {A : Finset ℕ} (ha : A.card = h) (i : Fin (2^h)) :
    (sets ha i).val ⊆ A := mem_powerset.mp (sets ha i).property

theorem inj {N h : ℕ} (hn : Target N) {A : Finset ℕ} (hs : A ⊆ N.primeFactors)
    (ha : A.card = h) : Function.Injective (positions N ha) := by
  intro i j he
  apply (sets ha).injective
  apply Subtype.ext
  apply distinct hn (Subset.trans (belongs ha i) hs) (Subset.trans (belongs ha j) hs)
  exact Int.ofNat_inj.mp he

theorem sparse {N q h : ℕ} (hq : q ∈ N.primeFactors) {A : Finset ℕ}
    (hs : A ⊆ N.primeFactors) (ha : A.card = h) (hnq : q ∉ A)
    (i : Fin (2^h)) : (q:ℤ) ∣ positions N ha i := by
  have hsub := belongs ha i
  exact Int.ofNat_dvd.mpr (AgSupport.outside hq (Subset.trans hsub hs) (fun hm => hnq (hsub hm)))

theorem halves {N q h : ℕ} (hq : q ∈ N.primeFactors) {A : Finset ℕ}
    (hs : A ⊆ N.primeFactors) (ha : A.card = h) :
    2^(h-1) ≤ (univ.filter (fun i => (q:ℤ) ∣ positions N ha i)).card := by
  let T := (A.erase q).powerset
  let U := univ.filter (fun i => (q:ℤ) ∣ positions N ha i)
  have hh : 2^(h-1) ≤ T.card := by
    unfold T
    rw [card_powerset,← ha]
    exact Nat.pow_le_pow_right (by decide) pred_card_le_card_erase
  have hsub : T ⊆ A.powerset := powerset_mono.mpr (erase_subset _ _)
  let g : ↥T → ↥A.powerset := fun v => ⟨v.val,hsub v.property⟩
  have hg : Function.Injective g := fun _ _ h => Subtype.ext (congrArg (fun x : ↥A.powerset => x.val) h)
  have hu (v : ↥T) : (sets ha).symm (g v) ∈ U := by
    have hv : v.val ⊆ A.erase q := mem_powerset.mp v.property
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    unfold positions
    rw [Equiv.apply_symm_apply]
    exact Int.ofNat_dvd.mpr (AgSupport.outside hq
      (Subset.trans (mem_powerset.mp (hsub v.property)) hs) (fun he => (mem_erase.mp (hv he)).1 rfl))
  let f : ↥T → ↥U := fun v => ⟨_,hu v⟩
  apply hh.trans
  apply card_le_card_of_injective (f := f)
  exact fun a b e => hg ((sets ha).symm.injective (congrArg Subtype.val e))

end AgSupport

-- File 2026-12-27-full/lean/../R3/saturation/Cauchy.lean

/- Joint Cauchy divisibility for integral data.
   One genuine determinant is used at all primes. -/

namespace AgJoint

open Finset Matrix

set_option maxHeartbeats 1200000

/-- One condensation step, with all denominators cleared in the integers. -/
private theorem pivot {n : ℕ} (x y : Fin (n+1) → ℤ) (a c : ℤ)
    (M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (he : ∀ i j, (a - x i - y j) * M i j = c) :
    (∏ i, (a - x i - y 0)) * (∏ j, (a - x 0 - y j)) * M.det =
      (a - x 0 - y 0) * c *
      (∏ i : Fin n, (x i.succ - x 0)) *
      (∏ j : Fin n, (y j.succ - y 0)) *
      (M.submatrix Fin.succ Fin.succ).det := by
  let D : Fin (n+1) → ℤ := fun i => a - x i - y 0
  let E : Fin (n+1) → ℤ := fun j => a - x 0 - y j
  let L := Matrix.of fun i j => D i * M i j
  let u : Fin (n+1) → ℤ := fun i => if i = 0 then 0 else -1
  let T := Matrix.of fun i j => L i j + u i * L 0 j
  let Z := Matrix.of fun i j => E j * T i j
  have hL : L.det = (∏ i, D i) * M.det := Matrix.det_mul_column D M
  have hT : T.det = L.det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_const u 0 (by simp [u]) (by intros; rfl)
  have hZ : Z.det = (∏ j, E j) * T.det := Matrix.det_mul_row E T
  have h00 : Z 0 0 = (a - x 0 - y 0) * c := by
    simp only [Z, T, L, u, if_true, Matrix.of_apply, zero_mul, add_zero, D, E, he]
  have hother (i : Fin n) (j : Fin (n+1)) :
      Z i.succ j = (x i.succ - x 0) * (y j - y 0) * M i.succ j := by
    simp only [Z, T, L, u, Fin.succ_ne_zero, if_false, Matrix.of_apply, D, E]
    calc
      _ = (x i.succ - x 0) * (y j - y 0) * M i.succ j +
          (a - x 0 - y 0) * ((a - x i.succ - y j) * M i.succ j -
            (a - x 0 - y j) * M 0 j) := by ring
      _ = _ := by rw [he, he, sub_self, mul_zero, add_zero]
  have hminor : (Z.submatrix Fin.succ Fin.succ).det =
      (∏ i : Fin n, (x i.succ - x 0)) * (∏ j : Fin n, (y j.succ - y 0)) *
      (M.submatrix Fin.succ Fin.succ).det := by
    rw [mul_assoc, ← Matrix.det_mul_row, ← Matrix.det_mul_column]
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, hother, mul_assoc]
  have htop : Z.det = Z 0 0 * (Z.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_column_zero, Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      cases i using Fin.cases with
      | zero => contradiction
      | succ i => simp [hother]
    · simp
  rw [h00, hminor, hZ, hT, hL] at htop
  dsimp only [D, E] at htop
  rw [mul_assoc, mul_left_comm, htop]
  ring

private theorem nonzero {n : ℕ} (x y : Fin n → ℤ) (a c : ℤ)
    (M : Matrix (Fin n) (Fin n) ℤ) (hc : c ≠ 0)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (he : ∀ i j, (a - x i - y j) * M i j = c) :
    M.det ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hminor : (M.submatrix Fin.succ Fin.succ).det ≠ 0 :=
      ih (fun i => x i.succ) (fun j => y j.succ) _
        (hx.comp (Fin.succ_injective n)) (hy.comp (Fin.succ_injective n))
        (fun i j => he i.succ j.succ)
    have hd : a - x 0 - y 0 ≠ 0 := by
      intro hd
      exact hc (by rw [← he 0 0, hd, zero_mul])
    have hx' : (∏ i : Fin n, (x i.succ - x 0)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ =>
        sub_ne_zero.mpr fun h => Fin.succ_ne_zero i (hx h)
    have hy' : (∏ j : Fin n, (y j.succ - y 0)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ =>
        sub_ne_zero.mpr fun h => Fin.succ_ne_zero j (hy h)
    have h := pivot x y a c M he
    intro hm
    rw [hm, mul_zero] at h
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hd hc) hx') hy') hminor h.symm

private theorem coprime_int {q : ℕ} {z : ℤ} (hp : Nat.Prime q)
    (h : ¬ (q : ℤ) ∣ z) : IsCoprime (q : ℤ) z := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
  change Nat.Coprime (↑q : ℤ).natAbs z.natAbs
  simpa using (hp.coprime_iff_not_dvd.mpr (by
    intro hq
    exact h (Int.natAbs_dvd_natAbs.mp (by simpa using hq))) : Nat.Coprime q z.natAbs)

private theorem prod_dvd {q : ℤ} {n : ℕ} (x : Fin n → ℤ) (h : ∀ i, q ∣ x i) :
    q^n ∣ ∏ i, x i := by
  have H : (∏ _ : Fin n, q) ∣ ∏ i, x i :=
    Finset.prod_dvd_prod_of_dvd (fun _ => q) x (fun i _ => h i)
  simpa using H

/-- If all rows and columns collapse modulo q, one condensation step
    produces 2n+1 factors in size n+1. Their sum is a square. -/
private theorem all_rows {q : ℕ} (hp : Nat.Prime q) {n : ℕ}
    (x y : Fin n → ℤ) (a c : ℤ) (M : Matrix (Fin n) (Fin n) ℤ)
    (ha : ¬ (q : ℤ) ∣ a) (hc : (q : ℤ) ∣ c)
    (hx : ∀ i, (q : ℤ) ∣ x i) (hy : ∀ j, (q : ℤ) ∣ y j)
    (he : ∀ i j, (a - x i - y j) * M i j = c) :
    (q : ℤ) ^ (n^2) ∣ M.det := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hminor : (q : ℤ) ^ (n^2) ∣ (M.submatrix Fin.succ Fin.succ).det :=
      ih (fun i => x i.succ) (fun j => y j.succ) _
        (fun i => hx i.succ) (fun j => hy j.succ) (fun i j => he i.succ j.succ)
    have hu (i j : Fin (n+1)) : IsCoprime (q : ℤ) (a - x i - y j) := by
      apply coprime_int hp
      intro hd
      apply ha
      simpa only [sub_add_cancel] using dvd_add (dvd_add hd (hy j)) (hx i)
    have hpiv : IsCoprime (q : ℤ)
        ((∏ i, (a - x i - y 0)) * (∏ j, (a - x 0 - y j))) :=
      IsCoprime.mul_right (IsCoprime.prod_right fun i _ => hu i 0)
        (IsCoprime.prod_right fun j _ => hu 0 j)
    apply hpiv.pow_left.dvd_of_dvd_mul_left
    rw [pivot x y a c M he]
    have hx' := prod_dvd (q := (q : ℤ)) (fun i : Fin n => x i.succ - x 0)
      (fun i => dvd_sub (hx i.succ) (hx 0))
    have hy' := prod_dvd (q := (q : ℤ)) (fun j : Fin n => y j.succ - y 0)
      (fun j => dvd_sub (hy j.succ) (hy 0))
    rw [show (n+1)^2 = 1 + n + n + n^2 by ring, pow_add, pow_add, pow_add, pow_one]
    exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_mul_of_dvd_right hc _) hx') hy') hminor

/-- Expansion at each exceptional row lets q choose *its own* r good rows
    without changing the final determinant. -/
private theorem many_rows {q r : ℕ} (hp : Nat.Prime q) {n : ℕ}
    (x y : Fin n → ℤ) (a c : ℤ) (M : Matrix (Fin n) (Fin n) ℤ)
    (ha : ¬ (q : ℤ) ∣ a) (hc : (q : ℤ) ∣ c)
    (hx : r ≤ (Finset.univ.filter fun i => (q : ℤ) ∣ x i).card)
    (hy : ∀ j, (q : ℤ) ∣ y j)
    (he : ∀ i j, (a - x i - y j) * M i j = c) :
    (q : ℤ) ^ (r^2) ∣ M.det := by
  induction n with
  | zero =>
    have hr : r = 0 := by simpa using hx
    simp [hr]
  | succ n ih =>
    by_cases hall : ∀ i, (q : ℤ) ∣ x i
    · have hr : r ≤ n+1 := by simpa [hall] using hx
      exact dvd_trans (pow_dvd_pow _ (Nat.pow_le_pow_left hr 2))
        (all_rows hp x y a c M ha hc hall hy he)
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hr : r ≤ (Finset.univ.filter fun k : Fin n => (q : ℤ) ∣ x (i.succAbove k)).card := by
      rw [Finset.card_filter, Fin.sum_univ_succAbove _ i, if_neg hi, zero_add] at hx
      rw [Finset.card_filter]
      exact hx
    rw [Matrix.det_succ_row M i]
    refine Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right ?_ _
    exact ih (fun k => x (i.succAbove k)) (fun k => y (j.succAbove k))
      (M.submatrix i.succAbove j.succAbove) hr (fun k => hy _)
      (fun u v => he (i.succAbove u) (j.succAbove v))

private theorem size_bound {n : ℕ} (x y : Fin n → ℤ) (a c : ℤ)
    (M : Matrix (Fin n) (Fin n) ℤ) (hc : c ≠ 0)
    (he : ∀ i j, (a - x i - y j) * M i j = c) :
    M.det.natAbs ≤ n.factorial * c.natAbs ^ n := by
  have hb (i j : Fin n) : |M i j| ≤ |c| := by
    have hd : M i j ∣ c := by rw [← he i j]; exact dvd_mul_left _ _
    have h := Nat.le_of_dvd (Int.natAbs_pos.mpr hc) (Int.natAbs_dvd_natAbs.mpr hd)
    simpa only [Int.natCast_natAbs] using (Nat.cast_le (α := ℤ)).mpr h
  have hz : |M.det| ≤ (n.factorial : ℤ) * |c|^n := by
    rw [Matrix.det_apply]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc
      _ ≤ ∑ _ : Equiv.Perm (Fin n), |c|^n := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hprod : (∏ i, |M (σ i) i|) ≤ ∏ _i : Fin n, |c| :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => hb (σ i) i)
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
          simp [hs, Finset.abs_prod] <;> simpa using hprod
      _ = _ := by simp [Fintype.card_perm]
  exact (Nat.cast_le (α := ℤ)).mp (by
    simpa only [Nat.cast_mul, Nat.cast_pow, Int.natCast_natAbs] using hz)

/-- A single integral Cauchy matrix records all local losses, even when
    different primes choose different rows or different sides. -/
theorem jointCauchy (n r : ℕ) (x y : Fin n → ℤ) (a c : ℤ)
    (M : Matrix (Fin n) (Fin n) ℤ) (S : Finset ℕ)
    (hc : c ≠ 0) (hx : Function.Injective x) (hy : Function.Injective y)
    (he : ∀ i j, (a - x i - y j) * M i j = c)
    (hS : ∀ q ∈ S, Nat.Prime q ∧ ¬ (q : ℤ) ∣ a ∧ (q : ℤ) ∣ c ∧
      (((∀ j, (q : ℤ) ∣ y j) ∧ r ≤ (Finset.univ.filter (fun i => (q : ℤ) ∣ x i)).card) ∨
       ((∀ i, (q : ℤ) ∣ x i) ∧ r ≤ (Finset.univ.filter (fun j => (q : ℤ) ∣ y j)).card))) :
    M.det ≠ 0 ∧ ((↑(∏ q ∈ S, q) : ℤ) ^ (r^2)) ∣ M.det ∧
      (∏ q ∈ S, q) ^ (r^2) ≤ n.factorial * c.natAbs ^ n := by
  have hn := nonzero x y a c M hc hx hy he
  have hd : ((↑(∏ q ∈ S, q) : ℤ) ^ (r^2)) ∣ M.det := by
    rw [Nat.cast_prod, ← Finset.prod_pow]
    apply Finset.prod_dvd_of_coprime
    · intro q hq p hp hne
      have hqp : Nat.Coprime q p := (hS q hq).1.coprime_iff_not_dvd.mpr
        (fun h => hne ((Nat.prime_dvd_prime_iff_eq (hS q hq).1 (hS p hp).1).mp h))
      exact hqp.isCoprime.pow
    · intro q hq
      obtain ⟨hp, ha, hd, hs⟩ := hS q hq
      rcases hs with hs | hs
      · exact many_rows hp x y a c M ha hd hs.2 hs.1 he
      · rw [← Matrix.det_transpose]
        apply many_rows hp y x a c M.transpose ha hd hs.2 hs.1
        intro i j
        rw [Matrix.transpose_apply, sub_right_comm]
        exact he j i
  refine ⟨hn, hd, le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) ?_)
    (size_bound x y a c M hc he)⟩
  simpa only [Int.natAbs_pow, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd

end AgJoint

-- File 2026-12-27-full/lean/Support/Cut.lean

namespace AgSupport
open AgGrid Finset

theorem scaled_entry {N Z : ℕ} (hn : Target N) (hm : Multiple N Z)
    {A B : Finset ℕ} (ha : A ⊆ N.primeFactors) (hb : B ⊆ N.primeFactors)
    (h : Disjoint A B) :
    (1 - (weight N A : ℤ) - (weight N B : ℤ)) ∣ ((Z*N : ℕ) : ℤ) := by
  have e : weight N (A ∪ B) = weight N A + weight N B := sum_union h
  by_cases hU : (A ∪ B).Nonempty
  · obtain ⟨p,hp⟩ := hU
    have hu := Finset.union_subset ha hb
    have hg : 1 ≤ weight N (A ∪ B) := by
      have he := Elarge hn (hu hp)
      unfold AgGrid.E at he
      apply le_trans _ (Finset.single_le_sum (f := fun q => N/q)
        (fun q _ => Nat.zero_le _) hp)
      exact_mod_cast he.le
    have hdiv := Int.ofNat_dvd.mpr (hm (A ∪ B) hu ⟨p,hp⟩)
    rw [Int.natCast_sub hg,e,Nat.cast_add,Nat.cast_one] at hdiv
    rw [show 1 - (weight N A : ℤ) - (weight N B : ℤ) =
      -((weight N A : ℤ) + (weight N B : ℤ) - 1) by ring, neg_dvd]
    exact hdiv
  · have he : weight N (A ∪ B) = 0 := by
      rw [not_nonempty_iff_eq_empty.mp hU]
      simp [weight]
    have hw : 1 - (weight N A : ℤ) - (weight N B : ℤ) = 1 := by omega
    rw [hw]; exact one_dvd _

theorem factorialEstimate (N : ℕ) (hn : Target N) (Z : ℕ) (hz : 0<Z)
    (hm : Multiple N Z) (h : ℕ) (_hh : 1 ≤ h) (hk : 2*h ≤ N.primeFactors.card) :
    N^((2^(h-1))^2) ≤ (2^h).factorial * (Z*N)^(2^h) := by
  obtain ⟨A,hA,hc⟩ := Finset.exists_subset_card_eq
    (by omega : h ≤ N.primeFactors.card)
  have hd : h ≤ (N.primeFactors \ A).card := by rw [card_sdiff_of_subset hA]; omega
  obtain ⟨B,hB,hf⟩ := Finset.exists_subset_card_eq hd
  have hb : B ⊆ N.primeFactors := Subset.trans hB (sdiff_subset)
  have hdis : Disjoint A B := Disjoint.mono_right hB disjoint_sdiff
  let x := positions N hc
  let y := positions N hf
  have hex (i j : Fin (2^h)) : ∃ z : ℤ, (1-x i-y j)*z=((Z*N:ℕ):ℤ) := by
    have he : 1 - x i - y j ∣ ((Z*N:ℕ):ℤ) :=
      scaled_entry hn hm (Subset.trans (belongs hc i) hA) (Subset.trans (belongs hf j) hb)
        (Disjoint.mono (belongs hc i) (belongs hf j) hdis)
    obtain ⟨z,hz⟩ := he
    exact ⟨z,hz.symm⟩
  choose f hF using hex
  have hp : 0<N := by have := hn.1; omega
  have hnum : ((Z*N:ℕ):ℤ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hz hp).ne'
  have hh := AgJoint.jointCauchy (2^h) (2^(h-1)) x y 1 ((Z*N:ℕ):ℤ) (Matrix.of f)
    N.primeFactors hnum (inj hn hA hc) (inj hn hb hf) hF
  have hk' : (∏ p ∈ N.primeFactors, p) ^ ((2^(h-1))^2) ≤
      (2^h).factorial * ((Z*N:ℕ):ℤ).natAbs^(2^h) := by
    suffices he : ∀ q ∈ N.primeFactors, Nat.Prime q ∧ ¬ (q : ℤ) ∣ 1 ∧ (q : ℤ) ∣ ((Z*N:ℕ):ℤ) ∧
      (((∀ j, (q : ℤ) ∣ y j) ∧ 2^(h-1) ≤ (univ.filter (fun i => (q : ℤ) ∣ x i)).card) ∨
       ((∀ i, (q : ℤ) ∣ x i) ∧ 2^(h-1) ≤ (univ.filter (fun j => (q : ℤ) ∣ y j)).card)) from
        (hh he).2.2
    intro q hq
    have hq' := Nat.prime_of_mem_primeFactors hq
    refine ⟨hq', ?_,Int.ofNat_dvd.mpr
      (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) _),?_⟩
    · intro h1
      exact hq'.ne_one (Nat.dvd_one.mp (Int.ofNat_dvd.mp h1))
    · by_cases hmA : q ∈ A
      · exact Or.inl ⟨sparse hq hb hf (disjoint_left.mp hdis hmA),halves hq hA hc⟩
      · exact Or.inr ⟨sparse hq hA hc hmA,halves hq hb hf⟩
  rw [Nat.prod_primeFactors_of_squarefree hn.2.2.1, Int.natAbs_natCast] at hk'
  exact hk'

theorem powerEstimate (N : ℕ) (hn : Target N) (Z : ℕ) (hz : 0<Z)
    (hm : Multiple N Z) (h : ℕ) (hh : 2 ≤ h) (hk : 2*h ≤ N.primeFactors.card) :
    N^(2^(h-2)) ≤ (2^h)*Z*N := by
  have hf := factorialEstimate N hn Z hz hm h (by omega) hk
  have he : (2^(h-1))^2 = 2^(h-2) * 2^h := by
    rw [← pow_mul, ← pow_add]
    congr 1; omega
  rw [he,pow_mul] at hf
  apply (Nat.pow_le_pow_iff_left (show 2^h≠0 by positivity)).mp
  refine hf.trans ?_
  rw [mul_assoc (2^h) Z N, mul_pow (2^h) (Z*N)]
  exact Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)
end AgSupport

-- File 2026-12-27-full/lean/Support/Compressed.lean
namespace AgSupport
open Finset AgGrid

def AllImages (N Z : ℕ) : Prop :=
  ∀ d : ℕ, d ∣ N → 1 < d → imageOn (marking N d) (B N)
    (fun p => (Z:ℤ)*E N p)

theorem clearing {N Z : ℕ} (hn : Target N) (hZ : AllImages N Z) :
    Multiple N Z := by
  intro S hs hne
  let d := ∏ p ∈ S, p
  have hd : d ∣ N := Finset.prod_primes_dvd N
    (fun p hp => (Nat.prime_of_mem_primeFactors (hs hp)).prime)
    (fun p hp => Nat.dvd_of_mem_primeFactors (hs hp))
  have h1 : 1 < d := by
    obtain ⟨p,hp⟩ := hne
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (by have := hn.1; omega)
    exact lt_of_lt_of_le (Nat.prime_of_mem_primeFactors (hs hp)).one_lt
      (Nat.le_of_dvd hd0 (Finset.dvd_prod_of_mem (fun x => x) hp))
  have hc : d.primeFactors = S := Nat.primeFactors_prod
    (fun p hp => Nat.prime_of_mem_primeFactors (hs hp))
  have hM : marking N d = S := by
    apply Finset.Subset.antisymm
    · intro p hp
      obtain ⟨hpN,hpd⟩ := mem_filter.mp hp
      rw [← hc]
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpN,hpd,by omega⟩
    · intro p hp
      exact mem_filter.mpr ⟨hs hp,Finset.dvd_prod_of_mem (fun x => x) hp⟩
  obtain ⟨a,_,_,_,ha,_,_,him,_,_,_⟩ := compression N hn d hd h1
  have ht := (him _).mp (hZ d hd h1)
  rw [← mul_sum, ← ha] at ht
  have haZ : a ∣ (Z:ℤ) := by
    have he : a ∣ (Z:ℤ)*((d:ℤ)*a) := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    rw [mul_add, mul_one] at ht
    exact (dvd_add_right he).mp ht
  rw [hM] at ha
  have he : (d:ℤ)*a+1 = (weight N S : ℤ) := by
    unfold weight
    rw [Nat.cast_sum]
    exact ha
  have hp : 1 ≤ weight N S := sum_pos
    (fun p h => Nat.div_pos (Nat.le_of_dvd (by have := hn.1; omega)
        (Nat.dvd_of_mem_primeFactors (hs h))) (Nat.prime_of_mem_primeFactors (hs h)).pos) hne
  apply Int.ofNat_dvd.mp
  rw [Int.natCast_sub hp, ← he, Nat.cast_one, add_sub_cancel_right, Nat.cast_mul, mul_comm (Z:ℤ)]
  exact mul_dvd_mul (Int.ofNat_dvd.mpr hd) haZ

theorem compressedEstimate (N : ℕ) (hn : Target N) (Z : ℕ) (hz : 0<Z)
    (hm : AllImages N Z) (h : ℕ) (hh : 2 ≤ h) (hk : 2*h ≤ N.primeFactors.card) :
    N^(2^(h-2)) ≤ (2^h)*Z*N :=
  powerEstimate N hn Z hz (clearing hn hm) h hh hk

end AgSupport

-- File 2026-12-28-resume/lean/Primes/Outside.lean

namespace AgOutside
open Finset AgGrid AgSupport

def Cover (N : ℕ) (Q : Finset ℕ) : Prop :=
  ∀ T : Finset ℕ, T ⊆ N.primeFactors → T.Nonempty →
    ∀ q : ℕ, q.Prime → q ∣ weight N T - 1 → q ∣ N ∨ q ∈ Q

def price (N : ℕ) (R : Finset ℕ) : ℕ := ∏ q ∈ R, q ^ Nat.log q N

/-- A power bound for a common multiple, using each allowed prime once. -/
theorem price_bounds {N : ℕ} (hn : 1 < N) {R : Finset ℕ} (hr : ∀ q ∈ R, Nat.Prime q) :
    0 < price N R ∧ price N R ≤ N ^ R.card := by
  refine ⟨Finset.prod_pos (fun q hq => pow_pos (hr q hq).pos _), ?_⟩
  exact prod_le_pow_card _ _ _ (fun q _ => Nat.pow_log_le_self q (by omega))

theorem dvd_price {N y : ℕ} {R : Finset ℕ}
    (hy : 0 < y) (hle : y ≤ N) (hsub : y.primeFactors ⊆ R) : y ∣ price N R := by
  have he : (∏ q ∈ y.primeFactors, q ^ y.factorization q) = y := by
    simpa only [Finsupp.prod,Nat.support_factorization] using
      (Nat.factorization_prod_pow_eq_self hy.ne')
  have h₁ : (∏ q ∈ y.primeFactors, q ^ y.factorization q) ∣
      (∏ q ∈ y.primeFactors, q ^ Nat.log q N) := by
    refine prod_dvd_prod_of_dvd _ _ fun q hq => pow_dvd_pow _ ?_
    exact Nat.le_log_of_pow_le (Nat.prime_of_mem_primeFactors hq).one_lt
      ((Nat.le_of_dvd hy (Nat.ordProj_dvd y q)).trans hle)
  rw [he] at h₁
  exact dvd_trans h₁ (prod_dvd_prod_of_subset _ _ (fun q => q ^ Nat.log q N) hsub)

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

namespace AgOutside
open Finset AgGrid AgSupport

theorem select_price {N : ℕ} (hn : Target N) (Q : Finset ℕ) (hc : Cover N Q) :
    ∃ Z : ℕ, 0 < Z ∧ Multiple N Z ∧ Z ≤ N^(N.primeFactors.card + Q.card) := by
  let R := (N.primeFactors ∪ Q).filter Nat.Prime
  have hle : R.card ≤ N.primeFactors.card + Q.card :=
    (card_filter_le _ _).trans (card_union_le _ _)
  obtain ⟨hp,hb⟩ := price_bounds hn.1
    (show ∀ q ∈ R, Nat.Prime q from fun _ hm => (mem_filter.mp hm).2)
  refine ⟨price N R,hp,?_,hb.trans (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hn.1) hle)⟩
  intro T hs ht
  obtain ⟨y,hy,hle',he⟩ := reduce_weight hn hs ht
  have hd : (∏ p ∈ T, p) ∣ N := dvd_trans
    (prod_dvd_prod_of_subset _ _ (fun p => p) hs) (Nat.prod_primeFactors_dvd _)
  have hsub : y.primeFactors ⊆ R := by
    intro q hq
    have hprime := Nat.prime_of_mem_primeFactors hq
    refine mem_filter.mpr ⟨mem_union.mpr ?_,hprime⟩
    have hd' : q ∣ weight N T - 1 := by
      rw [he]
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) _
    exact (hc T hs ht q hprime hd').imp_left fun h =>
      Nat.mem_primeFactors.mpr ⟨hprime,h,(Nat.zero_lt_of_lt hn.1).ne'⟩
  rw [he, mul_comm _ y]
  exact mul_dvd_mul (dvd_price hy hle' hsub) hd

theorem outsidePower (N : ℕ) (hn : Target N) (Q : Finset ℕ) (hc : Cover N Q)
    (h : ℕ) (hh : 2 ≤ h) (hk : 2*h ≤ N.primeFactors.card) :
    2^(h-2) ≤ 2 + N.primeFactors.card + Q.card := by
  obtain ⟨Z,hz,hm,hz'⟩ := select_price hn Q hc
  have ht := powerEstimate N hn Z hz hm h hh hk
  have hcard := support_card_bound (N := N) (Finset.Subset.refl N.primeFactors)
  rw [Nat.prod_primeFactors_of_squarefree hn.2.2.1] at hcard
  have hh' : 2^h ≤ N := le_trans (Nat.pow_le_pow_right (by decide)
    (show h ≤ N.primeFactors.card by omega)) hcard
  apply (Nat.pow_le_pow_iff_right hn.1).mp
  refine ht.trans ((Nat.mul_le_mul_right N (Nat.mul_le_mul hh' hz')).trans ?_)
  rw [show 2 + N.primeFactors.card + Q.card =
    1 + (N.primeFactors.card + Q.card) + 1 by omega,pow_succ,pow_add N 1,pow_one]

theorem outside8146 (N : ℕ) (hn : Target N) (Q : Finset ℕ) (hc : Cover N Q)
    (hk : 8146 ≤ N.primeFactors.card) :
    2^4071 ≤ 2 + N.primeFactors.card + Q.card :=
  outsidePower N hn Q hc 4073 (by decide) hk

end AgOutside

/- AGOH-CHECK -/
theorem _root_.AgohLock.locked_OutsidePower : _root_.AgohLock.OutsidePower :=
  @_root_.AgOutside.outsidePower
#print axioms _root_.AgohLock.locked_OutsidePower
theorem _root_.AgohLock.locked_Outside8146 : _root_.AgohLock.Outside8146 :=
  @_root_.AgOutside.outside8146
#print axioms _root_.AgohLock.locked_Outside8146
