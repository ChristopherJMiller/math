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
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/- AGOH-LOCK: statements elaborated before any author declaration. -/
namespace AgohLock
set_option autoImplicit false
/- Goals 1–3 of CompressionSpec. The rows are expanded as in FullTarget.
   All coefficients and tests are over ℤ. The intervals use natural lengths
   and start after all smaller primes of N, even those omitted from d. -/
abbrev CompressionRows (N : ℕ) : Prop :=
  1 < N ∧ ¬ N.Prime ∧ Squarefree N ∧
    ∀ p : ℕ, p.Prime → p ∣ N → p ∣ N / p - 1 ∧ p - 1 ∣ N - 1

abbrev CompressionS (N d : ℕ) : Finset ℕ :=
  N.primeFactors.filter (fun p : ℕ => p ∣ d)

abbrev CompressionE (N p : ℕ) : ℤ := ((N / p : ℕ) : ℤ)
abbrev CompressionW (p : ℕ) : ℤ := (p : ℤ) - 1

abbrev CompressionBase (N p : ℕ) : ℕ :=
  ∑ q ∈ N.primeFactors.filter (fun q : ℕ => q < p), N / q

abbrev CompressionB (N r p : ℕ) : ℤ :=
  ((∑ j ∈ Finset.range (N / p),
      if (CompressionBase N p + j) % r = 0 then (1 : ℕ) else 0 : ℕ) : ℤ) -
    (if r = p then (1 : ℤ) else 0)

abbrev CompressionH (N r p : ℕ) : ℤ :=
  (if r = p then (1 : ℤ) else 0) + CompressionB N r p * CompressionW p

abbrev CompressionImage (S : Finset ℕ) (A : ℕ → ℕ → ℤ) (y : ℕ → ℤ) : Prop :=
  ∃ x : ℕ → ℤ, ∀ r : ℕ, r ∈ S → (∑ p ∈ S, A r p * x p) = y r

def Compression : Prop :=
  ∀ N : ℕ, CompressionRows N →
    ∀ d : ℕ, d ∣ N → 1 < d →
      ∃ a h : ℤ, 0 < a ∧ 0 < h ∧
        (d : ℤ) * a + 1 = (∑ p ∈ CompressionS N d, CompressionE N p) ∧
        (d : ℤ) * h = 1 + (∑ p ∈ CompressionS N d, CompressionW p * CompressionE N p) ∧
        a + h = ((CompressionS N d).card : ℤ) * ((N / d : ℕ) : ℤ) ∧
        (∀ y : ℕ → ℤ, CompressionImage (CompressionS N d) (CompressionB N) y ↔
          a ∣ (∑ p ∈ CompressionS N d, y p)) ∧
        (∀ y : ℕ → ℤ, CompressionImage (CompressionS N d) (CompressionH N) y ↔
          h ∣ (∑ p ∈ CompressionS N d, CompressionW p * y p)) ∧
        (∀ r : ℕ, r ∈ CompressionS N d → ∀ p : ℕ, p ∈ CompressionS N d →
          CompressionB N r p + CompressionH N r p = CompressionE N r) ∧
        ∀ p : ℕ, p ∈ CompressionS N d → CompressionW p ∣ CompressionB N p p

/- At 105 the selected prime 5 passes both rows. The local parameters are
   a = 4 and h = 17. No calibration assumes a full composite target exists. -/
example : (5 : ℕ) ∣ 105 ∧ 1 < (5 : ℕ) ∧ CompressionS 105 5 = {5} ∧
    (5 : ℕ) ∣ 105 / 5 - 1 ∧ (5 - 1 : ℕ) ∣ 105 - 1 ∧ CompressionBase 105 5 = 35 ∧
    (5 : ℤ) * 4 + 1 = (∑ p ∈ CompressionS 105 5, CompressionE 105 p) ∧
    (5 : ℤ) * 17 = 1 + (∑ p ∈ CompressionS 105 5, CompressionW p * CompressionE 105 p) ∧
    (4 : ℤ) + 17 = ((CompressionS 105 5).card : ℤ) * ((105 / 5 : ℕ) : ℤ) ∧
    CompressionB 105 5 5 = 4 ∧ CompressionH 105 5 5 = 17 ∧
    CompressionW 5 ∣ CompressionB 105 5 5 := by
  decide +kernel

/- At 30 the weak rows hold and 3 is skipped by d = 10. The missing shift
   at 5 breaks precisely the diagonal requirement there. -/
example : 1 < (30 : ℕ) ∧ ¬ (30 : ℕ).Prime ∧ Squarefree (30 : ℕ) ∧
    (∀ p ∈ (30 : ℕ).primeFactors, p ∣ 30 / p - 1) ∧
    (10 : ℕ) ∣ 30 ∧ 1 < (10 : ℕ) ∧ CompressionS 30 10 = {2, 5} ∧
    CompressionBase 30 5 = 25 ∧ ¬ (5 - 1 : ℕ) ∣ 30 - 1 ∧
    ¬ CompressionW 5 ∣ CompressionB 30 5 5 ∧
    (10 : ℤ) * 2 + 1 = (∑ p ∈ CompressionS 30 10, CompressionE 30 p) ∧
    (10 : ℤ) * 4 = 1 + (∑ p ∈ CompressionS 30 10, CompressionW p * CompressionE 30 p) ∧
    (2 : ℤ) + 4 = ((CompressionS 30 10).card : ℤ) * ((30 / 10 : ℕ) : ℤ) ∧
    (∀ r ∈ CompressionS 30 10, ∀ p ∈ CompressionS 30 10,
      CompressionB 30 r p + CompressionH 30 r p = CompressionE 30 r) := by
  rw [Nat.squarefree_iff_nodup_primeFactorsList (by decide : (30 : ℕ) ≠ 0)]
  decide +kernel

/- Both image tests on a genuine two-column example, for every signed vector.
   The second matrix is asymmetric, so exchanging its rows and columns matters. -/
example (y : ℕ → ℤ) :
    (CompressionImage (CompressionS 30 10) (CompressionB 30) y ↔
      2 ∣ (∑ p ∈ CompressionS 30 10, y p)) ∧
    (CompressionImage (CompressionS 30 10) (CompressionH 30) y ↔
      4 ∣ (∑ p ∈ CompressionS 30 10, CompressionW p * y p)) := by
  have hs : CompressionS 30 10 = {2, 5} := by decide +kernel
  have hb : CompressionB 30 2 2 = 7 ∧ CompressionB 30 2 5 = 3 ∧
      CompressionB 30 5 2 = 3 ∧ CompressionB 30 5 5 = 1 := by decide +kernel
  have hh : CompressionH 30 2 2 = 8 ∧ CompressionH 30 2 5 = 12 ∧
      CompressionH 30 5 2 = 3 ∧ CompressionH 30 5 5 = 5 := by decide +kernel
  simp only [CompressionImage, hs, Finset.sum_insert (by decide : (2 : ℕ) ∉ ({5} : Finset ℕ)),
    Finset.sum_singleton, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
    hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, hh.1, hh.2.1, hh.2.2.1, hh.2.2.2,
    show CompressionW 2 = 1 by decide, show CompressionW 5 = 4 by decide]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx, hx'⟩
    omega
  · rintro ⟨k, hk⟩
    refine ⟨fun p => if p = 2 then 2 * y 5 - k else 3 * k - 5 * y 5, ?_⟩
    simp only [↓reduceIte, show (5 : ℕ) ≠ 2 by decide]
    omega
  · rintro ⟨x, hx, hx'⟩
    omega
  · rintro ⟨k, hk⟩
    refine ⟨fun p => if p = 2 then 5 * k - 8 * y 5 else -3 * k + 5 * y 5, ?_⟩
    simp only [↓reduceIte, show (5 : ℕ) ≠ 2 by decide]
    omega

/- Dropping just the composite guard admits N = d = 5. Both rows hold,
   but the first equation forces a = 0. -/
example : 1 < (5 : ℕ) ∧ Squarefree (5 : ℕ) ∧
    (∀ p : ℕ, p.Prime → p ∣ 5 → p ∣ 5 / p - 1 ∧ p - 1 ∣ 5 - 1) ∧
    (5 : ℕ) ∣ 5 ∧ ¬ ∃ a : ℤ, 0 < a ∧
      (5 : ℤ) * a + 1 = (∑ p ∈ CompressionS 5 5, CompressionE 5 p) := by
  have hp : Nat.Prime 5 := by decide
  refine ⟨hp.one_lt, hp.squarefree, ?_, dvd_refl _, ?_⟩
  · intro p hp' hd
    have he : p = 5 := (Nat.prime_dvd_prime_iff_eq hp' hp).mp hd
    subst p
    decide
  · rw [show (∑ p ∈ CompressionS 5 5, CompressionE 5 p) = 1 by decide +kernel]
    omega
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

/- AGOH-CHECK -/
theorem _root_.AgohLock.locked_Compression : _root_.AgohLock.Compression :=
  @_root_.AgGrid.compression
#print axioms _root_.AgohLock.locked_Compression
