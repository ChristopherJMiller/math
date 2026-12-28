import Mathlib.Data.Nat.Squarefree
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
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Positivity

/- AGOH-LOCK: statements elaborated before any author declaration. -/
namespace AgohLock
set_option autoImplicit false
/- Independent lock for the two natural number inequalities in PeriodSpec.md.
   The full target uses every divisor prime. At those primes the two rows
   make the natural quotient exact and compositeness makes it positive.
   Z may be any positive common multiple for the same support. -/
abbrev PeriodRows (N : ℕ) : Prop :=
  1 < N ∧ ¬ N.Prime ∧ Squarefree N ∧
    ∀ p : ℕ, p.Prime → p ∣ N → p ∣ N / p - 1 ∧ p - 1 ∣ N - 1

abbrev PeriodC (N p : ℕ) : ℕ := (N / p - 1) / (p * (p - 1))

abbrev PeriodMultiple (N Z : ℕ) : Prop :=
  ∀ p ∈ N.primeFactors, PeriodC N p ∣ Z

def PeriodCut : Prop :=
  ∀ N : ℕ, PeriodRows N →
    ∀ Z : ℕ, 0 < Z → PeriodMultiple N Z →
      ∀ b h u : ℕ, h ≤ N.primeFactors.card → h = b + u →
        u * (u - 1) ≤ 2 * b * (N.primeFactors.card - h) →
          N ^ h ≤ Z * N ^ (b + 3)

def PeriodRate : Prop :=
  ∀ N : ℕ, PeriodRows N →
    ∀ Z : ℕ, 0 < Z → PeriodMultiple N Z →
      N ^ (2 * (N.primeFactors.card / 5)) ≤ Z * N ^ 3

/- Arithmetic control for all k, including k < 5. Choose b = floor(k/5)
   and u = 2b. At u = 0 natural subtraction still gives u(u-1) = 0. -/
example (k : ℕ) :
    let b := k / 5
    let u := 2 * b
    let h := b + u
    h ≤ k ∧ h = b + u ∧ u * (u - 1) ≤ 2 * b * (k - h) := by
  dsimp
  exact ⟨by omega, rfl, Nat.mul_le_mul_left _ (by omega)⟩

/- At 705 both rows hold at 3 and 5. Their two counts divide 273.
   The omitted prime 47 gives zero, so the selected pair is insufficient. -/
example :
    (3 : ℕ) ∣ 705 / 3 - 1 ∧ (3 - 1 : ℕ) ∣ 705 - 1 ∧
    (5 : ℕ) ∣ 705 / 5 - 1 ∧ (5 - 1 : ℕ) ∣ 705 - 1 ∧
    PeriodC 705 3 = 39 ∧ PeriodC 705 5 = 7 ∧
    PeriodC 705 3 ∣ 273 ∧ PeriodC 705 5 ∣ 273 ∧
    PeriodC 705 47 = 0 ∧ ¬ PeriodMultiple 705 273 := by
  decide +kernel

/- A positive common multiple on an actual five-prime support. This example
   checks the arithmetic, while the weak row at 3 fails. Zero also passes
   every divisibility test and would invalidate both inequalities. -/
example :
    (2310 : ℕ).primeFactors.card = 5 ∧ ¬ (3 : ℕ) ∣ 2310 / 3 - 1 ∧
    0 < (11890816 : ℕ) ∧ PeriodMultiple 2310 11890816 ∧
    ¬ PeriodMultiple 2310 11890815 ∧ PeriodMultiple 2310 0 ∧
    3 ≤ (5 : ℕ) ∧ 3 = (1 : ℕ) + 2 ∧ 2 * (2 - 1 : ℕ) ≤ 2 * 1 * (5 - 3) ∧
    (2310 : ℕ) ^ 3 ≤ 11890816 * 2310 ^ (1 + 3) ∧
    (2310 : ℕ) ^ (2 * (5 / 5)) ≤ 11890816 * 2310 ^ 3 ∧
    ¬ (2310 : ℕ) ^ 3 ≤ 0 * 2310 ^ (1 + 3) ∧
    ¬ (2310 : ℕ) ^ (2 * (5 / 5)) ≤ 0 * 2310 ^ 3 := by
  decide +kernel

/- Boundary arithmetic at abstract count k = 10. With b = 2 the cut is
   feasible for u = 4 and fails for u = 5. These are exponent checks only. -/
example :
    4 * (4 - 1 : ℕ) ≤ 2 * 2 * (10 - 6) ∧
    ¬ 5 * (5 - 1 : ℕ) ≤ 2 * 2 * (10 - 7) ∧
    (7 : ℕ) ^ 6 = 7 * 7 ^ (2 + 3) ∧ ¬ (7 : ℕ) ^ 7 ≤ 7 * 7 ^ (2 + 3) ∧
    (7 : ℕ) ^ (2 * (10 / 5)) = 7 * 7 ^ 3 := by
  decide +kernel
end AgohLock

/- AGOH-SOURCE -/
/- Agoh–Giuga • full support. Reused sources are identified at their boundaries. -/
-- File 2026-12-11-transfer/formal/start/Start.lean

/- Adapted from the reviewed 27 November 2026 Giuga project proofs in
   structure/Structure.lean and index-form/IndexForm.lean. All row hypotheses
   are written out so the module has no dependency on other project files. -/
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

-- File 2026-12-27-full/lean/Period/Volume.lean

namespace AgPeriod
open Finset

/-- A common divisor charged when a new endpoint q is adjoined. -/
theorem join_cost (T : Finset ℕ) (c : ℕ → ℕ) (q : ℕ)
    (h : ∀ p ∈ T, (c q).gcd (c p) ∣ q-p) :
    (c q).gcd (T.lcm c) ∣ ∏ p ∈ T, (q-p) := by
  have aux : (c q).gcd (∏ p ∈ T, c p) ∣ ∏ p ∈ T, (q-p) := by
    induction T using Finset.induction with
    | empty => simp
    | @insert p S hp ih =>
      rw [prod_insert hp, prod_insert hp]
      exact dvd_trans (gcd_mul_dvd_mul_gcd (c q) (c p) (∏ i ∈ S, c i))
        (Nat.mul_dvd_mul (h p (mem_insert_self _ _))
          (ih (fun i hi => h i (mem_insert_of_mem hi))))
  exact dvd_trans (Nat.gcd_dvd_gcd_of_dvd_right _ (T.lcm_dvd_prod c)) aux

theorem excess_succ (n b : ℕ) :
    (n+1-b).choose 2 = (n-b).choose 2 + (n-b) := by
  by_cases hb : b ≤ n
  · rw [Nat.succ_sub hb, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  · rw [Nat.sub_eq_zero_of_le (by omega : n+1 ≤ b), Nat.sub_eq_zero_of_le (by omega : n ≤ b)]
    simp

/-- Successive gcd losses are charged at most b times per coordinate.
    The residual triangle is charged to a single upper endpoint. -/
theorem block_bound (N X b : ℕ) (c : ℕ → ℕ) (T : Finset ℕ)
    (hyp : ∀ p ∈ T, 0<p ∧ p≤X ∧ N ≤ p^3*c p)
    (overlap : ∀ p ∈ T, ∀ q ∈ T, p<q → (c q).gcd (c p) ∣ q-p) :
    N^T.card ≤ T.lcm c * (∏ p ∈ T, p)^(b+3) * X^((T.card-b).choose 2) := by
  induction T using Finset.induction_on_max with
  | h0 => simp
  | step q T lt ih =>
    have nq : q ∉ T := fun h => (lt_irrefl _) (lt q h)
    obtain ⟨hq,hX,hN⟩ := hyp q (mem_insert_self _ _)
    have hi := ih (fun p hp => hyp p (mem_insert_of_mem hp))
      fun i hi j hj => overlap i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    have hcost := join_cost T c q (fun p hp =>
      overlap p (mem_insert_of_mem hp) q (mem_insert_self _ _) (lt p hp))
    have hprod : 0 < ∏ p ∈ T, (q-p) :=
      prod_pos (fun p hp => Nat.sub_pos_of_lt (lt p hp))
    have hg : (c q).gcd (T.lcm c) ≤ q^T.card := by
      have he : (∏ p ∈ T, (q-p)) ≤ ∏ _ ∈ T, q :=
        prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.sub_le _ _)
      rw [prod_const] at he
      exact (Nat.le_of_dvd hprod hcost).trans he
    have hex : q^T.card ≤ q^b * X^(T.card-b) := by
      calc
        _ ≤ q^(b+(T.card-b)) := Nat.pow_le_pow_right hq (by omega)
        _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX _)
    rw [card_insert_of_notMem nq, prod_insert nq, pow_succ, excess_succ, pow_add X,
      lcm_insert]
    change N^T.card * N ≤ (c q).lcm (T.lcm c) * (q * ∏ p ∈ T, p)^(b+3) *
        (X^((T.card-b).choose 2) * X^(T.card-b))
    calc
      _ ≤ (T.lcm c * (∏ p ∈ T, p)^(b+3) * X^((T.card-b).choose 2)) * (q^3*c q) :=
        Nat.mul_le_mul hi hN
      _ = (c q).gcd (T.lcm c) * (c q).lcm (T.lcm c) *
        ((∏ p ∈ T, p)^(b+3) * X^((T.card-b).choose 2) * q^3) := by
        rw [Nat.gcd_mul_lcm]; ring
      _ ≤ (q^b * X^(T.card-b)) * (c q).lcm (T.lcm c) *
        ((∏ p ∈ T, p)^(b+3) * X^((T.card-b).choose 2) * q^3) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hg.trans hex))
      _ = _ := by rw [mul_pow, pow_add q]; ring

/-- Choose a lower part of specified cardinality without assigning
    a numerical upper bound to the individual coordinates. -/
theorem initial_cut (S : Finset ℕ) (hp : ∀ p ∈ S, 0<p) (h : ℕ) (hh : h ≤ S.card) :
    ∃ T : Finset ℕ, ∃ X : ℕ, T ⊆ S ∧ T.card=h ∧ 0<X ∧
      (∀ p ∈ T, p≤X) ∧ ∀ q ∈ S \ T, X≤q := by
  induction S using Finset.induction_on_max generalizing h with
  | h0 =>
    have he : h=0 := by simpa using hh
    exact ⟨∅,1,by simp [he]⟩
  | step q S lt ih =>
    have nq : q ∉ S := fun hq => (lt_irrefl _) (lt q hq)
    rw [card_insert_of_notMem nq] at hh
    have hq := hp q (mem_insert_self _ _)
    by_cases hle : h ≤ S.card
    · obtain ⟨T,X,hT,hc,hX,hlo,hup⟩ := ih (fun p h' => hp p (mem_insert_of_mem h')) h hle
      refine ⟨T,min X q,Subset.trans hT (subset_insert _ _),hc,lt_min hX hq,?_,?_⟩
      · exact fun p h' => le_min (hlo p h') (lt p (hT h')).le
      · intro p h'
        obtain ⟨hm,hn⟩ := mem_sdiff.mp h'
        rcases mem_insert.mp hm with e | m
        · exact e.symm ▸ min_le_right X q
        · exact (min_le_left X q).trans (hup p (mem_sdiff.mpr ⟨m,hn⟩))
    · refine ⟨insert q S,q,Subset.refl _,?_,hq,?_,by simp⟩
      · rw [card_insert_of_notMem nq]; omega
      · intro p h'
        rcases mem_insert.mp h' with rfl | hm
        · exact le_rfl
        · exact (lt p hm).le

end AgPeriod

-- File 2026-12-27-full/lean/Period/Lower.lean
namespace AgPeriod
open Finset

theorem volume {S : Finset ℕ} (N Z : ℕ) (c : ℕ → ℕ)
    (hS : ∏ p ∈ S, p = N)
    (hyp : ∀ p ∈ S, 0<p ∧ N ≤ p^3*c p)
    (overlap : ∀ p ∈ S, ∀ q ∈ S, p<q → (c q).gcd (c p) ∣ q-p)
    (hz : 0<Z) (hm : ∀ p ∈ S, c p ∣ Z)
    (b h u : ℕ) (hsize : h ≤ S.card) (hu : h=b+u)
    (hcost : u*(u-1) ≤ 2*b*(S.card-h)) :
    N^h ≤ Z * N^(b+3) := by
  obtain ⟨T,X,hT,hc,hx,hlo,hup⟩ :=
    initial_cut S (fun p hp => (hyp p hp).1) h hsize
  have hlo' := block_bound N X b c T (fun p hp =>
    ⟨(hyp p (hT hp)).1,hlo p hp,(hyp p (hT hp)).2⟩)
    (fun p hp q hq => overlap p (hT hp) q (hT hq))
  rw [hc,show h-b=u by omega] at hlo'
  have hle : T.lcm c ≤ Z :=
    Nat.le_of_dvd hz (Finset.lcm_dvd fun p hp => hm p (hT hp))
  have htail : X^(S.card-h) ≤ ∏ p ∈ S \ T, p := by
    rw [← hc, ← Finset.card_sdiff_of_subset hT, ← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) hup
  have hcl : u.choose 2 ≤ (S.card-h)*(b+3) := by
    rw [Nat.choose_two_right]
    nlinarith [Nat.div_mul_le_self (u*(u-1)) 2, Nat.sub_le S.card h]
  have hle' : X^(u.choose 2) ≤ (∏ p ∈ S \ T, p)^(b+3) := by
    calc
      _ ≤ X^((S.card-h)*(b+3)) := Nat.pow_le_pow_right hx hcl
      _ = (X^(S.card-h))^(b+3) := pow_mul _ _ _
      _ ≤ _ := Nat.pow_le_pow_left htail _
  calc
    _ ≤ _ := hlo'
    _ ≤ Z * (∏ p ∈ T, p)^(b+3) * (∏ p ∈ S \ T, p)^(b+3) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hle) hle'
    _ = _ := by
      rw [mul_assoc, ← mul_pow, mul_comm (∏ p ∈ T, p), Finset.prod_sdiff hT, hS]

def Rows (N : ℕ) : Prop :=
  1 < N ∧ ¬ N.Prime ∧ Squarefree N ∧
  ∀ p : ℕ, p.Prime → p ∣ N → p ∣ N/p-1 ∧ p-1 ∣ N-1

def cycles (N p : ℕ) : ℕ := (N/p-1)/(p*(p-1))

theorem properties {N p : ℕ} (hn : Rows N) (hp : p ∈ N.primeFactors) :
    0 < p ∧ N ≤ p^3 * cycles N p ∧ cycles N p ∣ N-p := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨hw,hs⟩ := hn.2.2.2 p hprime hd
  obtain ⟨c,hc,h1,_,_⟩ := AgGrid.local_joint hn.1 hn.2.1 hp hw hs
  have hp' := hprime.one_lt
  have h2 : cycles N p = c := by
    unfold cycles
    rw [h1,Nat.add_sub_cancel]
    exact Nat.div_eq_of_eq_mul_right (Nat.mul_pos hprime.pos (by omega)) rfl
  rw [h2]
  have he := Nat.mul_div_cancel' hd
  rw [h1] at he
  have hf : N=p+p^2*(p-1)*c := by rw [← he]; ring
  refine ⟨hprime.pos,?_,?_⟩
  · have h3 : p ≤ p^2*c := by
      calc
        p ≤ p^2 := by simpa using Nat.pow_le_pow_right hprime.pos (by decide : 1 ≤ 2)
        _ ≤ p^2*c := Nat.le_mul_of_pos_right _ hc
    calc
      N = p + p^2*(p-1)*c := hf
      _ ≤ p^2*c + p^2*(p-1)*c := Nat.add_le_add_right h3 _
      _ = p^3*c := by
        have eq := Nat.sub_add_cancel hp'.le
        calc
          _ = p^2*((p-1)+1)*c := by ring
          _ = p^3*c := by rw [eq]; ring
  · rw [hf,Nat.add_sub_cancel_left]
    exact Nat.dvd_mul_left _ _

theorem cut (N : ℕ) (hn : Rows N) (Z : ℕ) (hz : 0<Z)
    (hm : ∀ p ∈ N.primeFactors, cycles N p ∣ Z)
    (b h u : ℕ) (hsize : h ≤ N.primeFactors.card) (hu : h=b+u)
    (hcost : u*(u-1) ≤ 2*b*(N.primeFactors.card-h)) :
    N^h ≤ Z * N^(b+3) := by
  apply volume N Z (cycles N) (Nat.prod_primeFactors_of_squarefree hn.2.2.1) _
    _ hz hm b h u hsize hu hcost
  · exact fun p hp => ⟨(properties hn hp).1,(properties hn hp).2.1⟩
  · intro p hp q hq hpq
    have hc1 := dvd_trans (Nat.gcd_dvd_left (cycles N q) (cycles N p))
      (properties hn hq).2.2
    have hc2 := dvd_trans (Nat.gcd_dvd_right (cycles N q) (cycles N p))
      (properties hn hp).2.2
    have hqN : q≤N := Nat.le_of_dvd (by have := hn.1; omega) (Nat.dvd_of_mem_primeFactors hq)
    rw [show q-p=N-p-(N-q) by omega]
    exact Nat.dvd_sub hc2 hc1

theorem rate (N : ℕ) (hn : Rows N) (Z : ℕ) (hz : 0<Z)
    (hm : ∀ p ∈ N.primeFactors, cycles N p ∣ Z) :
    N^(2*(N.primeFactors.card / 5)) ≤ Z*N^3 := by
  let k := N.primeFactors.card
  let b := k/5
  let u := 2*b
  have hv : u*(u-1) ≤ 2*b*(k-(b+u)) := by
    have hw : u-1 ≤ k-(b+u) := by unfold u b; omega
    exact Nat.mul_le_mul_left u hw
  have h := cut N hn Z hz hm b (b+u) u (by unfold u b k; omega) rfl hv
  rw [pow_add, pow_add, mul_left_comm Z] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by have := hn.1; omega))

end AgPeriod

/- AGOH-CHECK -/
theorem _root_.AgohLock.locked_PeriodCut : _root_.AgohLock.PeriodCut :=
  @_root_.AgPeriod.cut
#print axioms _root_.AgohLock.locked_PeriodCut
theorem _root_.AgohLock.locked_PeriodRate : _root_.AgohLock.PeriodRate :=
  @_root_.AgPeriod.rate
#print axioms _root_.AgohLock.locked_PeriodRate
