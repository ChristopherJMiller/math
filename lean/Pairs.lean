import Mathlib.NumberTheory.Bernoulli
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.GCongr

/- AGOH-LOCK: statements elaborated before any author declaration. -/
namespace AgohLock
set_option autoImplicit false
/- Two selected rows. No assumption on the other prime factors of B. -/
def EndpointBound : Prop :=
  ∀ p q B : ℕ, Nat.Prime p → Nat.Prime q → 3 ≤ p → p < q → 0 < B →
    p * (p - 1) ∣ B * q - 1 →
    q * (q - 1) ∣ B * p - 1 →
    (p * q)^27 < 10^13 * (B * p * q)^16

/- The pair may be any two distinct prime divisors, sorted by size. -/
def GiugaPair : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ Nat.Prime n →
    (∑ a ∈ Finset.Ico 1 n, (a : ZMod n)^(n-1)) = -1 →
    ∀ p q : ℕ, p ∈ n.primeFactors → q ∈ n.primeFactors → p < q →
      (p * q)^27 < 10^13 * n^16

/- Congruence of n B_{n-1} to −1 with an invertible denominator. -/
def AgohPair : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ Nat.Prime n →
    (∃ c : ℤ, ∃ d : ℕ, 0 < d ∧ Nat.Coprime d n ∧
       (n : ℚ) * bernoulli (n - 1) + 1 = (n : ℚ) * ((c : ℚ) / (d : ℚ))) →
    ∀ p q : ℕ, p ∈ n.primeFactors → q ∈ n.primeFactors → p < q →
      (p * q)^27 < 10^13 * n^16

/- The pair 3, 5 in 705 has both selected rows and meets the bound. -/
example : Nat.Prime 3 ∧ Nat.Prime 5 ∧ (3:ℕ) ≤ 3 ∧ (3:ℕ) < 5 ∧ 0 < (47:ℕ) ∧
    3 * (3 - 1) ∣ (47:ℕ) * 5 - 1 ∧ 5 * (5 - 1) ∣ (47:ℕ) * 3 - 1 ∧
    (3 * 5:ℕ)^27 < 10^13 * (47 * 3 * 5)^16 := by decide +kernel

/- With only the row at 3, the pair 3, 7 in 21 violates the bound. -/
example : Nat.Prime 3 ∧ Nat.Prime 7 ∧
    3 * (3 - 1) ∣ (1:ℕ) * 7 - 1 ∧ ¬ 7 * (7 - 1) ∣ (1:ℕ) * 3 - 1 ∧
    ¬ (3 * 7:ℕ)^27 < 10^13 * (1 * 3 * 7)^16 := by decide +kernel

/- With only the row at 257 the bound also fails. -/
example : Nat.Prime 241 ∧ Nat.Prime 257 ∧
    ¬ 241 * (241 - 1) ∣ (273:ℕ) * 257 - 1 ∧
    257 * (257 - 1) ∣ (273:ℕ) * 241 - 1 ∧
    ¬ (241 * 257:ℕ)^27 < 10^13 * (273 * 241 * 257)^16 := by decide +kernel

/- A composite has the selected prime divisors but fails the sum test. -/
example : 2 ≤ (21:ℕ) ∧ ¬ Nat.Prime 21 ∧
    3 ∈ (21:ℕ).primeFactors ∧ 7 ∈ (21:ℕ).primeFactors ∧
    (∑ a ∈ Finset.Ico 1 (21:ℕ), (a : ZMod 21)^(21-1:ℕ)) ≠ -1 := by
  rw [Nat.mem_primeFactors, Nat.mem_primeFactors]
  decide +kernel

/- Check the endpoints of the sum and the rational witness at a prime. -/
example : (∑ a ∈ Finset.Ico 1 (3:ℕ), (a : ZMod 3)^(3-1:ℕ)) = -1 := by decide
example : ∃ c : ℤ, ∃ d : ℕ, 0 < d ∧ Nat.Coprime d 3 ∧
    (3 : ℚ) * bernoulli (3-1) + 1 = (3 : ℚ) * ((c : ℚ) / (d : ℚ)) := by
  refine ⟨1, 2, by decide, by decide, ?_⟩
  norm_num [bernoulli_two]
end AgohLock

/- AGOH-SOURCE -/
set_option Elab.async false


/- Forward implication of the project's 27 November GiugaTheorem. -/
namespace AgohInput

def WeakRow (N p : ℕ) : Prop := p ∣ N / p - 1

/-- Shifted (Korselt) row at `p`. -/
def ShiftedRow (N p : ℕ) : Prop := (p - 1) ∣ (N - 1)

/-- A full target: squarefree, composite, both rows at every prime divisor. -/
def FullTarget (N : ℕ) : Prop :=
  1 < N ∧ ¬ N.Prime ∧ Squarefree N ∧
    ∀ p : ℕ, p.Prime → p ∣ N → WeakRow N p ∧ ShiftedRow N p

/-- The individual Giuga congruence. -/

def GiugaSum (n : ℕ) : Prop := (∑ k ∈ Finset.Ico 1 n, (k : ZMod n) ^ (n - 1)) = -1

def GiugaSumModPrime : Prop := ∀ n p : ℕ, 2 ≤ n → p.Prime → p ∣ n →
  (∑ k ∈ Finset.Ico 1 n, (k : ZMod p) ^ (n - 1)) =
    if (p - 1) ∣ (n - 1) then -((n / p : ℕ) : ZMod p) else 0


theorem one_le_div {N p : ℕ} (hp : p.Prime) (h : p ∣ N) (hN : 1 < N) : 1 ≤ N / p :=
  Nat.div_pos (Nat.le_of_dvd (by omega) h) hp.pos

/-- The squarefree conjunct follows from the weak rows. -/
theorem squarefree_of_weak {N : ℕ} (hN : 1 < N)
    (hw : ∀ p : ℕ, p.Prime → p ∣ N → WeakRow N p) : Squarefree N := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hpN : p ∣ N := dvd_trans (Dvd.intro _ rfl) hpp
  have hw' := hw p hp hpN
  unfold WeakRow at hw'
  have hdiv : p ∣ N / p := by
    obtain ⟨c, rfl⟩ := hpp
    rw [mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    exact Dvd.intro _ rfl
  have h1 : 1 ≤ N / p := one_le_div hp hpN hN
  have : p ∣ 1 := (Nat.dvd_add_right hw').1 (by rwa [Nat.sub_add_cancel h1])
  exact hp.one_lt.ne' (Nat.dvd_one.1 this)


theorem sum_range_mul_periodic {R : Type*} [AddCommMonoid R] (f : ℕ → R) (p : ℕ)
    (hf : ∀ k, f (k + p) = f k) (M : ℕ) :
    ∑ k ∈ Finset.range (p * M), f k = M • ∑ j ∈ Finset.range p, f j := by
  have hper : ∀ M k, f (p * M + k) = f k := by
    intro M
    induction M with
    | zero => intro k; simp
    | succ M ih =>
      intro k
      have e : p * (M + 1) + k = (p * M + k) + p := by ring
      rw [e, hf, ih]
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, succ_nsmul]
    congr 1
    exact Finset.sum_congr rfl (fun k _ => hper M k)

/-- Summing over `0, …, p − 1` is summing over `ZMod p`. -/
theorem sum_range_eq_sum_zmod {R : Type*} [AddCommMonoid R] (p : ℕ) [NeZero p]
    (g : ZMod p → R) :
    ∑ j ∈ Finset.range p, g (j : ZMod p) = ∑ x : ZMod p, g x := by
  refine Finset.sum_nbij' (fun k => (k : ZMod p)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intro k _; exact Finset.mem_univ _
  · intro x _; exact Finset.mem_range.2 (ZMod.val_lt x)
  · intro k hk; exact ZMod.val_cast_of_lt (Finset.mem_range.1 hk)
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro k _; rfl

/-- Power sums over the field `ZMod p` with a positive exponent. -/
theorem sum_pow_zmod (p : ℕ) [Fact p.Prime] (e : ℕ) (he : e ≠ 0) :
    ∑ x : ZMod p, x ^ e = if (p - 1) ∣ e then -1 else 0 := by
  have h := FiniteField.sum_pow_units (ZMod p) e
  rw [ZMod.card] at h
  rw [← h]
  let φ : (ZMod p)ˣ ↪ ZMod p := ⟨fun x ↦ x, Units.val_injective⟩
  have hmap : Finset.univ.map φ = Finset.univ \ {0} := by
    ext x
    simpa only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      Finset.mem_sdiff, Finset.mem_singleton, φ] using isUnit_iff_ne_zero
  calc ∑ x : ZMod p, x ^ e = ∑ x ∈ Finset.univ \ {(0 : ZMod p)}, x ^ e := by
        rw [← Finset.sum_sdiff ({0} : Finset (ZMod p)).subset_univ, Finset.sum_singleton,
          zero_pow he, add_zero]
    _ = ∑ x : (ZMod p)ˣ, (x ^ e : ZMod p) := by simp [φ, ← hmap, Finset.univ.sum_map φ]

/-! ## The power sum modulo a prime divisor -/

theorem giugaSumModPrime : GiugaSumModPrime := by
  intro n p hn hp hpn
  haveI := Fact.mk hp
  obtain ⟨M, hM⟩ := hpn
  have he : n - 1 ≠ 0 := by omega
  have hdiv : n / p = M := by rw [hM]; exact Nat.mul_div_cancel_left M hp.pos
  have h0 : ∑ k ∈ Finset.range n, (k : ZMod p) ^ (n - 1)
      = ∑ k ∈ Finset.Ico 1 n, (k : ZMod p) ^ (n - 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp [zero_pow he]
  have h1 := sum_range_mul_periodic (fun k : ℕ => (k : ZMod p) ^ (n - 1)) p
    (by intro k; simp) M
  rw [← hM] at h1
  have h2 := sum_range_eq_sum_zmod p (fun x : ZMod p => x ^ (n - 1))
  rw [hdiv, ← h0, h1, h2, sum_pow_zmod p _ he]
  split_ifs <;> simp


theorem forward (n : ℕ) (hn : 2 ≤ n) (hnp : ¬ n.Prime) (hS : GiugaSum n) :
    FullTarget n := by
    have hmod := giugaSumModPrime

    unfold GiugaSum at hS
    have hrows : ∀ p : ℕ, p.Prime → p ∣ n → WeakRow n p ∧ ShiftedRow n p := by
      intro p hp hpn
      haveI := Fact.mk hp
      have h1 := congrArg (ZMod.castHom hpn (ZMod p)) hS
      simp only [map_sum, map_pow, map_natCast, map_neg, map_one] at h1
      rw [hmod n p hn hp hpn] at h1
      by_cases hd : (p - 1) ∣ (n - 1)
      · rw [if_pos hd, neg_inj] at h1
        refine ⟨?_, hd⟩
        unfold WeakRow
        have hge : 1 ≤ n / p := one_le_div hp hpn (by omega)
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hge, h1]
        simp
      · rw [if_neg hd] at h1
        exact absurd h1 (by simp)
    exact ⟨by omega, hnp, squarefree_of_weak (by omega) (fun p hp hd => (hrows p hp hd).1), hrows⟩

end AgohInput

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

/- Adapted from the project's checked 27 November 2026 Bernoulli equivalence. -/
namespace BridgeDefs
def GiugaSum (n : ℕ) : Prop := (∑ k ∈ Finset.Ico 1 n, (k : ZMod n) ^ (n - 1)) = -1

def RatDivisible (n : ℕ) (x : ℚ) : Prop :=
  ∃ c : ℤ, ∃ d : ℕ, 0 < d ∧ Nat.Coprime d n ∧ x = (n : ℚ) * ((c : ℚ) / (d : ℚ))

/-- Agoh's condition `n · B_{n−1} ≡ −1 (mod n)`. -/
def AgohCondition (n : ℕ) : Prop := RatDivisible n ((n : ℚ) * bernoulli (n - 1) + 1)

/-- Agoh's conjecture (1990): the condition characterizes primes. -/
def AgohConjecture : Prop := ∀ n : ℕ, 2 ≤ n → (AgohCondition n ↔ n.Prime)

/-- Agoh's condition and Giuga's sum condition agree at every `n ≥ 2`. -/
def AgohIffGiuga : Prop := ∀ n : ℕ, 2 ≤ n → (AgohCondition n ↔ GiugaSum n)

end BridgeDefs

namespace AgohLane
open BridgeDefs
open Finset

/-! # Agoh's Bernoulli condition is Giuga's sum condition

Everything is proved from Mathlib's Faulhaber theorem `sum_range_pow`; no external hypothesis.

* `PInt p x`: the rational `x` is `p`-integral (`p` does not divide its reduced denominator).
* `pint_prime_mul_bernoulli`: the weak half of von Staudt–Clausen, `p · B_m` is `p`-integral.
* `odd_decomp`: for odd `n` and every `m`, `∑_{k<n} k^m = n·B_m + n·Y` with `Y` `n`-integral.
  (False for even `n`: `n = 6`, `m = 5`.)
* even `n ≥ 4`: `B_{n−1} = 0` kills Agoh's condition and the reflection `k ↦ n − k` kills Giuga's.
-/

/-- `x` is `p`-integral: `p` does not divide the reduced denominator of `x`. -/
def PInt (p : ℕ) (x : ℚ) : Prop := ¬ p ∣ x.den

theorem PInt.add {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : PInt p x) (hy : PInt p y) :
    PInt p (x + y) := by
  intro h
  rcases hp.dvd_mul.1 (dvd_trans h (Rat.add_den_dvd x y)) with h | h
  · exact hx h
  · exact hy h

theorem PInt.mul {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : PInt p x) (hy : PInt p y) :
    PInt p (x * y) := by
  intro h
  rcases hp.dvd_mul.1 (dvd_trans h (Rat.mul_den_dvd x y)) with h | h
  · exact hx h
  · exact hy h

theorem PInt.neg {p : ℕ} {x : ℚ} (hx : PInt p x) : PInt p (-x) := by
  unfold PInt
  rw [Rat.den_neg_eq_den]
  exact hx

theorem PInt.sub {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : PInt p x) (hy : PInt p y) :
    PInt p (x - y) := by
  rw [sub_eq_add_neg]
  exact PInt.add hp hx hy.neg

theorem PInt.natCast {p : ℕ} (hp : p.Prime) (a : ℕ) : PInt p (a : ℚ) := by
  simpa [PInt] using hp.ne_one

theorem PInt.sum {p : ℕ} (hp : p.Prime) {ι : Type} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, PInt p (f i)) : PInt p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [PInt] using hp.ne_one
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact PInt.add hp (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- The reduced denominator of `c / d` divides `d`. -/
theorem den_div_dvd (c : ℤ) (d : ℕ) : ((c : ℚ) / (d : ℚ)).den ∣ d := by
  have h1 : (((Rat.divInt c (d : ℤ)).den : ℤ)) ∣ (d : ℤ) := Rat.den_dvd c d
  rw [Rat.divInt_eq_div] at h1
  have h2 : ((c : ℚ) / ((d : ℤ) : ℚ)).den ∣ d := Int.natCast_dvd_natCast.1 h1
  simpa using h2

theorem PInt.div_of_not_dvd {p : ℕ} (a : ℤ) {u : ℕ} (hu : ¬ p ∣ u) :
    PInt p ((a : ℚ) / (u : ℚ)) :=
  fun h => hu (dvd_trans h (den_div_dvd a u))

/-- Lemma A: if `p^e ∣ a` and `p^(e+1) ∤ b` then `a / b` is `p`-integral. -/
theorem pint_div {p a b e : ℕ} (hp : p.Prime) (hb : b ≠ 0) (ha : p ^ e ∣ a)
    (hb' : ¬ p ^ (e + 1) ∣ b) : PInt p ((a : ℚ) / (b : ℚ)) := by
  obtain ⟨v, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hb p hp.ne_one
  have hv : v ≤ e := by
    by_contra hlt
    push_neg at hlt
    exact hb' (dvd_trans (pow_dvd_pow p hlt) (Dvd.intro _ rfl))
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hv
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hu0 : (u : ℚ) ≠ 0 := by
    intro h0
    apply hu
    have : u = 0 := by exact_mod_cast h0
    rw [this]
    exact dvd_zero p
  have key : ((p ^ (v + d) * a' : ℕ) : ℚ) / ((p ^ v * u : ℕ) : ℚ)
      = (((p ^ d * a' : ℕ) : ℤ) : ℚ) / (u : ℚ) := by
    push_cast
    rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hp0) hu0) hu0]
    ring
  rw [key]
  exact PInt.div_of_not_dvd _ hu

/-- Faulhaber's formula with the top Bernoulli term split off and the binomial renormalized. -/
theorem faulhaber' (n m : ℕ) :
    (∑ k ∈ range n, (k : ℚ) ^ m) =
      (∑ i ∈ range m,
          bernoulli i * (m.choose i : ℚ) * (n : ℚ) ^ (m - i + 1) / (((m - i : ℕ) : ℚ) + 1))
        + n * bernoulli m := by
  rw [sum_range_pow, Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have h1 : m + 1 - i = m - i + 1 := by omega
    have h2 : ((m.choose i : ℕ) : ℚ) * ((m : ℚ) + 1)
        = ((m + 1).choose i : ℚ) * (((m - i : ℕ) : ℚ) + 1) := by
      have := Nat.choose_mul_succ_eq m i
      rw [h1] at this
      exact_mod_cast this
    rw [h1]
    have hm : ((m : ℚ) + 1) ≠ 0 := by positivity
    have hj : (((m - i : ℕ) : ℚ) + 1) ≠ 0 := by positivity
    rw [div_eq_div_iff hm hj]
    linear_combination (-bernoulli i * (n : ℚ) ^ (m - i + 1)) * h2
  · have h1 : m + 1 - m = 1 := by omega
    rw [h1, Nat.choose_succ_self_right]
    have hm : ((m : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp

theorem three_pow_gt (j : ℕ) (hj : 1 ≤ j) : j + 1 < 3 ^ j := by
  induction j with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · have := ih hk
      rw [pow_succ]
      omega

/-- Weak von Staudt–Clausen: `p · B_m` is `p`-integral for every prime `p` and every `m`. -/
theorem pint_prime_mul_bernoulli {p : ℕ} (hp : p.Prime) (m : ℕ) :
    PInt p ((p : ℚ) * bernoulli m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hF := faulhaber' p m
    have e : (p : ℚ) * bernoulli m = (∑ k ∈ range p, (k : ℚ) ^ m) -
        ∑ i ∈ range m,
          bernoulli i * (m.choose i : ℚ) * (p : ℚ) ^ (m - i + 1) / (((m - i : ℕ) : ℚ) + 1) := by
      rw [hF]; ring
    rw [e]
    apply PInt.sub hp
    · have : (∑ k ∈ range p, (k : ℚ) ^ m) = ((∑ k ∈ range p, k ^ m : ℕ) : ℚ) := by
        push_cast; rfl
      rw [this]
      exact PInt.natCast hp _
    · apply PInt.sum hp
      intro i hi
      rw [Finset.mem_range] at hi
      have hterm :
          bernoulli i * (m.choose i : ℚ) * (p : ℚ) ^ (m - i + 1) / (((m - i : ℕ) : ℚ) + 1)
          = ((p : ℚ) * bernoulli i) * ((m.choose i : ℕ) : ℚ)
              * (((p ^ (m - i) : ℕ) : ℚ) / ((m - i + 1 : ℕ) : ℚ)) := by
        push_cast; ring
      rw [hterm]
      refine PInt.mul hp (PInt.mul hp (ih i hi) (PInt.natCast hp _)) ?_
      apply pint_div hp (Nat.succ_ne_zero _) (dvd_refl _)
      intro hd
      have h1 := Nat.le_of_dvd (Nat.succ_pos _) hd
      have h2 : m - i + 1 < p ^ (m - i + 1) := Nat.lt_pow_self hp.one_lt
      omega

/-- For an odd prime `p ∣ n`, the tail of Faulhaber's formula divided by `n` is `p`-integral. -/
theorem pint_tail {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) (m : ℕ) :
    PInt p (∑ i ∈ range m,
      bernoulli i * (m.choose i : ℚ) * (n : ℚ) ^ (m - i) / (((m - i : ℕ) : ℚ) + 1)) := by
  apply PInt.sum hp
  intro i hi
  rw [Finset.mem_range] at hi
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hj : (((m - i : ℕ) : ℚ) + 1) ≠ 0 := by positivity
  have hterm :
      bernoulli i * (m.choose i : ℚ) * (n : ℚ) ^ (m - i) / (((m - i : ℕ) : ℚ) + 1)
      = ((p : ℚ) * bernoulli i) * ((m.choose i : ℕ) : ℚ)
          * (((n ^ (m - i) : ℕ) : ℚ) / ((p * (m - i + 1) : ℕ) : ℚ)) := by
    push_cast
    field_simp
  rw [hterm]
  refine PInt.mul hp (PInt.mul hp (pint_prime_mul_bernoulli hp i) (PInt.natCast hp _)) ?_
  apply pint_div hp (Nat.mul_ne_zero hp.ne_zero (Nat.succ_ne_zero _)) (pow_dvd_pow_of_dvd hpn _)
  intro hd
  rw [pow_succ, mul_comm] at hd
  have hd' : p ^ (m - i) ∣ m - i + 1 := (Nat.mul_dvd_mul_iff_left hp.pos).1 hd
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  have h1 := Nat.le_of_dvd (Nat.succ_pos _) hd'
  have h4 : m - i + 1 < 3 ^ (m - i) := three_pow_gt _ (by omega)
  have h5 : 3 ^ (m - i) ≤ p ^ (m - i) := Nat.pow_le_pow_left h3 _
  omega

/-- For odd `n` and every `m`: `∑_{k<n} k^m = n·B_m + n·Y` with the denominator of `Y` prime
to `n`. This is the rational congruence `S_m(n) ≡ n·B_m (mod n)`; it fails for even `n`. -/
theorem odd_decomp {n : ℕ} (hn : Odd n) (m : ℕ) :
    ∃ Y : ℚ, Nat.Coprime Y.den n ∧
      (∑ k ∈ range n, (k : ℚ) ^ m) = n * bernoulli m + n * Y := by
  refine ⟨∑ i ∈ range m,
      bernoulli i * (m.choose i : ℚ) * (n : ℚ) ^ (m - i) / (((m - i : ℕ) : ℚ) + 1), ?_, ?_⟩
  · apply Nat.coprime_of_dvd
    intro p hp hpd hpn
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 hn) (even_iff_two_dvd.2 hpn)
    exact pint_tail hp hp2 hpn m hpd
  · rw [faulhaber', Finset.mul_sum, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ring

/-! ## Rational divisibility -/

theorem ratDiv_iff {n : ℕ} {x : ℚ} :
    RatDivisible n x ↔ ∃ y : ℚ, Nat.Coprime y.den n ∧ x = n * y := by
  constructor
  · rintro ⟨c, d, _, hcop, rfl⟩
    exact ⟨(c : ℚ) / (d : ℚ), Nat.Coprime.coprime_dvd_left (den_div_dvd c d) hcop, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.num, y.den, y.den_pos, hy, by rw [Rat.num_div_den]⟩

theorem ratDiv_add {n : ℕ} {x y : ℚ} (hx : RatDivisible n x) (hy : RatDivisible n y) :
    RatDivisible n (x + y) := by
  rw [ratDiv_iff] at *
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a + b, Nat.Coprime.coprime_dvd_left (Rat.add_den_dvd a b) (Nat.Coprime.mul_left ha hb),
    by ring⟩

theorem ratDiv_neg {n : ℕ} {x : ℚ} (hx : RatDivisible n x) : RatDivisible n (-x) := by
  rw [ratDiv_iff] at *
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨-a, by rw [Rat.den_neg_eq_den]; exact ha, by ring⟩

/-- For an integer, `RatDivisible` is ordinary divisibility. -/
theorem ratDiv_int {n : ℕ} (hn : 0 < n) (z : ℤ) : RatDivisible n (z : ℚ) ↔ (n : ℤ) ∣ z := by
  rw [ratDiv_iff]
  constructor
  · rintro ⟨y, hy, h⟩
    have hn0 : (n : ℚ) ≠ 0 := by positivity
    have hy' : y = (z : ℚ) / (n : ℚ) := by
      rw [h]; field_simp
    have h1 : y.den ∣ n := by
      rw [hy']; exact den_div_dvd z n
    have h2 : y.den = 1 := Nat.Coprime.eq_one_of_dvd hy h1
    have h3 : y = (y.num : ℚ) := by
      have h4 := Rat.num_div_den y
      rw [h2] at h4
      simpa using h4.symm
    refine ⟨y.num, ?_⟩
    rw [h3] at h
    exact_mod_cast h
  · rintro ⟨k, rfl⟩
    exact ⟨(k : ℚ), by simp, by push_cast; ring⟩

/-! ## Giuga's sum as an integer divisibility -/

theorem giuga_iff_dvd {n : ℕ} (hn : 2 ≤ n) :
    GiugaSum n ↔ (n : ℤ) ∣ (((∑ k ∈ range n, k ^ (n - 1) : ℕ) : ℤ) + 1) := by
  unfold GiugaSum
  have hne : n - 1 ≠ 0 := by omega
  have h0 : (∑ k ∈ range n, (k : ZMod n) ^ (n - 1)) = ∑ k ∈ Ico 1 n, (k : ZMod n) ^ (n - 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp [hne]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [h0]
  constructor
  · intro h; rw [h]; ring
  · intro h; exact eq_neg_of_add_eq_zero_left h

/-! ## Odd `n` -/

theorem agoh_iff_giuga_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    AgohCondition n ↔ GiugaSum n := by
  obtain ⟨Y, hY, hS⟩ := odd_decomp hodd (n - 1)
  rw [giuga_iff_dvd hn, ← ratDiv_int (by omega)]
  unfold AgohCondition
  have hYd : RatDivisible n ((n : ℚ) * Y) := ratDiv_iff.2 ⟨Y, hY, rfl⟩
  have e : ((((∑ k ∈ range n, k ^ (n - 1) : ℕ) : ℤ) + 1 : ℤ) : ℚ)
      = ((n : ℚ) * bernoulli (n - 1) + 1) + (n : ℚ) * Y := by
    push_cast
    rw [hS]
    ring
  rw [e]
  constructor
  · intro h
    exact ratDiv_add h hYd
  · intro h
    have h1 := ratDiv_add h (ratDiv_neg hYd)
    simpa using h1

/-! ## Even `n ≥ 4` -/

theorem not_ratDiv_one {n : ℕ} (hn : 2 ≤ n) : ¬ RatDivisible n 1 := by
  intro h
  have h1 : RatDivisible n ((1 : ℤ) : ℚ) := by simpa using h
  rw [ratDiv_int (by omega)] at h1
  have h2 := Int.le_of_dvd one_pos h1
  omega

theorem not_agoh_even {n : ℕ} (hn : 4 ≤ n) (he : Even n) : ¬ AgohCondition n := by
  unfold AgohCondition
  have hodd : Odd (n - 1) := Nat.Even.sub_odd (by omega) he odd_one
  rw [bernoulli_eq_zero_of_odd hodd (by omega)]
  simpa using not_ratDiv_one (by omega : 2 ≤ n)

theorem not_giuga_even {n : ℕ} (hn : 4 ≤ n) (he : Even n) : ¬ GiugaSum n := by
  unfold GiugaSum
  intro h
  have hodd : Odd (n - 1) := Nat.Even.sub_odd (by omega) he odd_one
  have hrefl : (∑ k ∈ Ico 1 n, (k : ZMod n) ^ (n - 1))
      = -∑ k ∈ Ico 1 n, (k : ZMod n) ^ (n - 1) := by
    have h1 := Finset.sum_Ico_reflect (fun k : ℕ => (k : ZMod n) ^ (n - 1)) 1
      (m := n) (n := n) (by omega)
    have e1 : n + 1 - n = 1 := by omega
    have e2 : n + 1 - 1 = n := by omega
    rw [e1, e2] at h1
    rw [← Finset.sum_neg_distrib]
    conv_lhs => rw [← h1]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Ico] at hk
    simp only
    rw [Nat.cast_sub hk.2.le, ZMod.natCast_self, zero_sub, hodd.neg_pow]
  rw [h] at hrefl
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by
    have h3 : (-1 : ZMod n) = 1 := by simpa using hrefl
    push_cast
    linear_combination -h3
  rw [ZMod.natCast_eq_zero_iff] at h2
  have h4 := Nat.le_of_dvd (by norm_num) h2
  omega

/-! ## Controls on the method -/

/-- The oddness hypothesis of `odd_decomp` is needed: the conclusion fails at `n = 6`, `m = 5`
(`∑_{k<6} k^5 = 4425 ≡ 3 (mod 6)` while `6·B₅ = 0`). -/
theorem odd_decomp_fails_six :
    ¬ ∃ Y : ℚ, Nat.Coprime Y.den 6 ∧
      (∑ k ∈ range 6, (k : ℚ) ^ 5) = ((6 : ℕ) : ℚ) * bernoulli 5 + ((6 : ℕ) : ℚ) * Y := by
  rintro ⟨Y, hY, h⟩
  have hB : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by norm_num)
  have hS : (∑ k ∈ range 6, (k : ℚ) ^ 5) = ((4425 : ℤ) : ℚ) := by
    norm_num [Finset.sum_range_succ]
  rw [hB, hS, mul_zero, zero_add] at h
  have h1 : RatDivisible 6 ((4425 : ℤ) : ℚ) := ratDiv_iff.2 ⟨Y, hY, h⟩
  rw [ratDiv_int (by norm_num)] at h1
  exact absurd h1 (by decide)

/-- The condition does not depend on the sign convention for `B₁` (`bernoulli'` has `B₁ = 1/2`). -/
theorem agohCondition_convention {n : ℕ} (hn : 2 ≤ n) :
    AgohCondition n ↔ RatDivisible n ((n : ℚ) * bernoulli' (n - 1) + 1) := by
  rcases Nat.lt_or_ge n 3 with h | h
  · have h2 : n = 2 := by omega
    subst h2
    constructor
    · intro _
      refine ⟨1, 1, one_pos, Nat.coprime_one_left _, ?_⟩
      norm_num [bernoulli'_one]
    · intro _
      unfold AgohCondition
      refine ⟨0, 1, one_pos, Nat.coprime_one_left _, ?_⟩
      norm_num [bernoulli_one]
  · unfold AgohCondition
    rw [bernoulli_eq_bernoulli'_of_ne_one (by omega)]

/-! ## The locked claims -/

theorem agohIffGiuga : AgohIffGiuga := by
  intro n hn
  rcases Nat.even_or_odd n with he | ho
  · rcases Nat.lt_or_ge n 4 with h4 | h4
    · have h2 : n = 2 := by
        obtain ⟨k, rfl⟩ := he
        omega
      subst h2
      constructor
      · intro _
        unfold GiugaSum
        decide
      · intro _
        unfold AgohCondition
        refine ⟨0, 1, one_pos, Nat.coprime_one_left _, ?_⟩
        norm_num [bernoulli_one]
    · exact ⟨fun h => absurd h (not_agoh_even h4 he), fun h => absurd h (not_giuga_even h4 he)⟩
  · exact agoh_iff_giuga_odd hn ho

end AgohLane

set_option Elab.async false
namespace AgohPairCost
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def penalty (t e f w : ℤ) : ℤ :=
  4*(t+1)^2+(4-6*t)*(e*f)*(t+1)+(e*f)^2+4*t*f^2*w

theorem secondDivisor (t D e f h u v w : ℤ)
    (hd : D=e*h+1) (hf : f*u=D+t) (hw : h*w=2*t*v-2*u-e)
    (he : t*v*(u+v)-D*u^2 = 2*e*u-w) :
    h ∣ penalty t e f w := by
  have hs : (h*w+(t+2)*u+e)^2 - t*(t+4*D)*u^2-8*t*e*u+4*t*w = 0 := by
    rw [hw]
    linear_combination 4*t*he
  let A := 4*(f*u+t+1)+(4-6*t)*e*f
  have hd' : f*u-(t+1)=e*h := by omega
  refine ⟨-(f^2*w*(h*w+2*(t+2)*u+2*e)+e*A-4*t*e*(f*u)^2), ?_⟩
  unfold penalty A
  linear_combination f^2*hs - (4*(f*u+t+1)+(4-6*t)*e*f)*hd' + 4*t*(f*u)^2*hd

theorem costBound (t D e f h u v w : ℤ)
    (ht : 1 ≤ t) (he : 1 ≤ e) (hf : 1 ≤ f) (hh : 1 ≤ h) (hu : 1 ≤ u)
    (hv : u<v) (hd : 2*t < D) (hdh : D=e*h+1) (hfu : f*u=D+t)
    (hw : h*w=2*t*v-2*u-e)
    (hdiv : h ∣ penalty t e f w)
    (hlo : D*u^2 < 2*t*v^2)
    (hhi : (2*t*v)^2 < 9*t*D*u^2) :
    D ≤ 10^4*t^3*e^2*(e*f)^2 := by
  let n := e*f
  have hn : 1 ≤ n := by
    unfold n
    exact one_le_mul_of_one_le_of_one_le he hf
  have ht0 : 0<t := by omega
  have hu0 : 0<u := by omega
  have hh0 : 0<h := by omega
  have he0 : 0<e := by omega
  have hf0 : 0<f := by omega
  have hn0 : 0<n := by omega
  have hv0 : 0<v := by omega
  have hD0 : 0<D := by omega
  by_contra! ha
  change 10^4*t^3*e^2*n^2 < D at ha
  have hmain : 10000*t^3*e^2*n^2 < D := by norm_num at ha; exact ha
  have hpow : t^3*e^2*n^2 ≥ 1 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht) (one_le_pow₀ he)) (one_le_pow₀ hn)
  have henu : e<u := by
    have h1 : e*f ≤ t^3*e^2*n^2 := by
      change n ≤ t^3*e^2*n^2
      calc
        n ≤ n^2 := by nlinarith only [hn]
        _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _)
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht) (one_le_pow₀ he))
    apply lt_of_mul_lt_mul_left _ hf0.le
    linarith only [h1,hfu,ht,hmain,hpow,mul_comm e f]
  have hhu : h*e < f*u := by linarith only [hdh,hfu,ht,mul_comm h e]
  have hhu' : f*u ≤ 2*e*h := by nlinarith only [hd,hdh,hfu,ht]
  have hL : 120*t^2*e*n*u < 2*t*v := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    have c1 := mul_lt_mul_of_pos_right hmain (show 0<2*t*u^2 by positivity)
    have c2 := mul_lt_mul_of_pos_left hlo (show 0<2*t by positivity)
    have c3 : 0 < t^4*e^2*n^2*u^2 := by positivity
    nlinarith only [c1,c2,c3]
  have hguard : 1 ≤ t^2*e*n :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht) he) hn
  have hWL : 100*t^2*e^2*n < f*w := by
    have huwe : 100*t^2*e*n*u < h*w := by
      have hx := mul_le_mul_of_nonneg_right hguard hu0.le
      linarith only [hx,hL,henu,hw,hu]
    have c1 := mul_lt_mul_of_pos_left hhu (show 0<100*t^2*e*n by positivity)
    have c2 := mul_lt_mul_of_pos_left huwe hf0
    apply lt_of_mul_lt_mul_left _ hh0.le
    linarith only [c1,c2]
  have hw0 : 0 < w := pos_of_mul_pos_right
    (lt_trans (by positivity) hWL) (by omega)
  have hWU : (f*w)^2 < 36*e^2*t*D := by
    have c1 := mul_le_mul_of_nonneg_left hhu' hw0.le
    have c2 := mul_lt_mul_of_pos_left (show h*w < 2*t*v by omega)
      (show 0 < 2*e by positivity)
    have c3 : (f*w)*u < 2*e*(2*t*v) := by linarith only [c1,c2]
    have c4 := pow_lt_pow_left₀ c3 (by positivity) (by decide : (2:ℕ) ≠ 0)
    have c5 := mul_lt_mul_of_pos_left hhi (show 0 < 4*e^2 by positivity)
    apply lt_of_mul_lt_mul_right _ (sq_nonneg u)
    linarith only [c4,c5]
  have hR : 0 < penalty t e f w := by
    have big : t*e ≤ t^2*e^2*n := by
      calc
        t*e ≤ (t*e)^2 := by nlinarith only [one_le_mul_of_one_le_of_one_le ht he]
        _ = t^2*e^2 := by ring
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hn
    have hft' : 6*e*(t+1) < 4*(f*w) := by
      nlinarith only [big,hWL,ht,he]
    have h'' := mul_lt_mul_of_pos_left hft' (show 0<t*f by positivity)
    unfold penalty
    have ex : 0 < e*f*(t+1) := by positivity
    nlinarith only [h'',ex,sq_nonneg (t+1),sq_nonneg (e*f)]
  have hR' := Int.le_of_dvd hR hdiv
  have hup : D < 2*e*(n^2+16*t^2+4*t*f^2*w) := by
    have c : h ≤ n^2+16*t^2+4*t*f^2*w := by
      unfold penalty at hR'
      have eq : e*f=n := rfl
      rw [eq] at hR'
      have le : 0 ≤ (6*t-4)*n*(t+1) := by
        have : 0 ≤ 6*t-4 := by omega
        positivity
      nlinarith only [hR',le,ht]
    linarith only [mul_le_mul_of_nonneg_left c he0.le,hdh,ht,hd]
  have hZ : 16*t*n*(f*w)<D := by
    apply lt_of_pow_lt_pow_left₀ 2 hD0.le
    have c1 := mul_lt_mul_of_pos_left hWU (show 0<256*t^2*n^2 by positivity)
    have c2 := mul_lt_mul_of_pos_right hmain hD0
    have c3 : 0<t^3*e^2*n^2*D := by positivity
    linarith only [c1,c2,c3]
  have aux : 4*e*n^2+64*e*t^2<D := by
    have E2 : e≤e^2 := by nlinarith only [he]
    have T3 : t^2≤t^3 := by nlinarith only [ht,sq_nonneg (t-1),mul_le_mul_of_nonneg_left ht (sq_nonneg t)]
    have c1 : e*n^2 ≤ t^3*e^2*n^2 := by
      exact mul_le_mul_of_nonneg_right
        (E2.trans (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ ht))) (sq_nonneg _)
    have c2 : t^2*e ≤ t^3*e^2*n^2 :=
      (mul_le_mul T3 E2 he0.le (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hn))
    linarith only [c1,c2,hmain,hpow]
  have hfn : e*f^2*w*t=n*t*(f*w) := by unfold n; ring
  linarith only [hup,hfn,aux,hZ]
end AgohPairCost

namespace AgohPairCost
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem smaller (p q t D e f : ℤ)
    (hp : 3 ≤ p) (hpq : p<q) (ht : 1 ≤ t) (hd : 2*t<D)
    (he : 1 ≤ e) (hf : 1 ≤ f)
    (hcost : D ≤ 10^4*t^3*e^2*(e*f)^2)
    (hprod : (p-1)*(e*f)=(D-1)*(D+t))
    (hpair : D*p^2=t*(q-1)*(p+q)+1) :
    p^9 < 6000*t^5*q^7 := by
  let n := e*f
  have hn : 1 ≤ n := one_le_mul_of_one_le_of_one_le he hf
  have hn0 : 0<n := by omega
  have hp0 : 0<p := by omega
  have hq0 : 0<q := by omega
  have ht0 : 0<t := by omega
  have hD0 : 0<D := by omega
  have hstep : D ≤ 10^4*t^3*n^4 := by
    have le : e ≤ n := by unfold n; nlinarith only [he,hf]
    have x := pow_le_pow_left₀ (by omega : 0≤e) le 2
    calc
      D ≤ 10^4*t^3*e^2*n^2 := hcost
      _ ≤ 10^4*t^3*n^2*n^2 := by gcongr
      _ = _ := by ring
  have hnine : 4*p*n < 9*D^2 := by
    change (p-1)*n=(D-1)*(D+t) at hprod
    have c1 := mul_le_mul_of_nonneg_right (show 2*p ≤ 3*(p-1) by omega) hn0.le
    have c2 := mul_lt_mul_of_pos_left hd hD0
    linarith only [c1,c2,hprod,ht,hD0]
  have hDq : D*p^2<2*t*q^2 := by
    have c1 := mul_lt_mul_of_pos_left hpq (show 0<t*(q-1) by
      have : 0<q-1 := by omega
      positivity)
    have c2 : 1 ≤ t*q := one_le_mul_of_one_le_of_one_le ht (by omega)
    linarith only [c1,c2,hpair]
  have h4 : 4^4 * p^4 < 9^4*10^4*t^3*D^7 := by
    have c1 := pow_lt_pow_left₀ hnine (by positivity) (by decide : (4:ℕ) ≠ 0)
    have c2 := mul_le_mul_of_nonneg_left hstep (show 0≤9^4*D^7 by positivity)
    apply lt_of_mul_lt_mul_right _ (show 0≤n^4 by positivity)
    linarith only [c1,c2]
  have h18 : 4^4 * (p^9)^2 < 4^4 * (6000*t^5*q^7)^2 := by
    calc
      _ = (4^4*p^4)*p^14 := by ring
      _ < (9^4*10^4*t^3*D^7)*p^14 := mul_lt_mul_of_pos_right h4 (by positivity)
      _ = (9^4*10^4*t^3)*(D*p^2)^7 := by ring
      _ < (9^4*10^4*t^3)*(2*t*q^2)^7 :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hDq (by positivity) (by decide)) (by positivity)
      _ = (9^4*10^4*2^7)*t^10*q^14 := by ring
      _ ≤ (4^4*6000^2)*t^10*q^14 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by norm_num : (9:ℤ)^4*10^4*2^7 ≤ 4^4*6000^2) (by positivity)) (by positivity)
      _ = _ := by ring
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (lt_of_mul_lt_mul_left h18 (by positivity))

theorem productBound (N p q t : ℤ) (hp : 0<p) (hq : 5≤q) (ht : 1≤t)
    (hN : N=q+t*q^2*(q-1)) (hs : p^9<6000*t^5*q^7) :
    (p*q)^27 < 10^13*N^16 := by
  have hq0 : 0<q := by omega
  have ht0 : 0<t := by omega
  have hc : 4*(t*q^3)<5*N := by
    linarith only [hN,hq0,mul_le_mul_of_nonneg_left hq (show 0≤t*q^2 by positivity)]
  have hx : (4:ℤ)^16*(p*q)^27 < 4^16*(10^13*N^16) := by
    calc
      _ = 4^16*(p^9)^3*q^27 := by ring
      _ < 4^16*(6000*t^5*q^7)^3*q^27 :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
          (pow_lt_pow_left₀ hs (by positivity) (by decide)) (by positivity)) (by positivity)
      _ = 6000^3 * (4^16*t^15*q^48) := by ring
      _ ≤ 6000^3 * (4^16*t^15*q^48*t) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) ht) (by norm_num)
      _ = 6000^3 * (4*(t*q^3))^16 := by ring
      _ < 6000^3 * (5*N)^16 :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hc (by positivity) (by decide)) (by norm_num)
      _ = (6000^3*5^16)*N^16 := by ring
      _ ≤ (4^16*10^13)*N^16 :=
        mul_le_mul_of_nonneg_right (by norm_num : (6000:ℤ)^3*5^16 ≤ 4^16*10^13)
          (Even.pow_nonneg (by decide : Even (16:ℕ)) N)
      _ = _ := by ring
  exact lt_of_mul_lt_mul_left hx (by norm_num)

end AgohPairCost
namespace AgohPairCost
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem inIntegers (p q B t D h u v f : ℤ)
    (hp : 3≤p) (hq : 5≤q) (hpq : p<q) (hb : 0<B) (ht : 1≤t)
    (hh : 0<h) (hu : 0<u) (huv : u<v)
    (heq : B*p=t*q*(q-1)+1)
    (hDp : B+(q-1)*t=p*D)
    (hpu : h*u=p-1) (hqv : h*v=q-1)
    (hfu : f*u=D+t) :
    (p*q)^27 < 10^13*(B*p*q)^16 := by
  have hp0 : 0<p := by omega
  have ht0 : 0<t := by omega
  have hv0 : 0<v := by omega
  have hq0 : 0<q := by omega
  have hq1 : 0<q-1 := by omega
  have hpair : D*p^2=t*(q-1)*(p+q)+1 := by
    linear_combination heq - p*hDp
  have hd : 2*t<D := by
    apply lt_of_mul_lt_mul_right _ (show 0<p^2 by positivity).le
    have c1 := mul_le_mul_of_nonneg_left (show p≤q-1 by omega)
      (show 0≤t*(p+q) by positivity)
    have c2 := mul_lt_mul_of_pos_left hpq (show 0<t*p by positivity)
    linarith only [hpair,c1,c2]
  have hD0 : 0<D := by omega
  have hf : 0<f := pos_of_mul_pos_left (by rw [hfu];omega) hu.le
  have hDB : D<B := by
    have hi : p+q < p*q := by nlinarith only [hp,hq]
    have ha : D*p*q = B*(p+q)-1 := by linear_combination -heq - q*hDp
    apply lt_of_mul_lt_mul_right _ (show 0 < p*q by positivity).le
    linarith only [ha,mul_lt_mul_of_pos_left hi hb]
  let E := t*v*(u+v)-D*u^2
  let F := D*u-t*v
  have hF : h*F=B-D := by
    unfold F
    linear_combination D*hpu - t*hqv - hDp
  have hEE : h^2*E=2*h*F+D-1 := by
    have he' := hpair
    rw [show p=1+h*u by omega,show q=1+h*v by omega] at he'
    unfold E F
    linear_combination -he'
  have hepos : 0<E := by
    apply pos_of_mul_pos_right _ (sq_nonneg h)
    linarith only [hF,hEE,hDB,ht,hd]
  let e := h*E-2*F
  have hde : D=e*h+1 := by unfold e;linarith only [hEE]
  have he : 0<e := pos_of_mul_pos_left (by linarith only [hde,ht,hd]) hh.le
  let w := 2*e*u-E
  have hw : h*w=2*t*v-2*u-e := by
    have hEF : e=h*E-2*(D*u-t*v) := rfl
    change h*(2*e*u-E)=_
    linear_combination -2*u*hde + hEF
  have hdiv := secondDivisor t D e f h u v w hde hfu hw (by unfold w E; ring)
  have hlo : D*u^2 < 2*t*v^2 := by
    have c := mul_lt_mul_of_pos_left huv (show 0<t*v by positivity)
    unfold E at hepos
    linarith only [hepos,c]
  have hhi : (2*t*v)^2 < 9*t*D*u^2 := by
    have c1 : t*(q-1)^2 < D*p^2 := by
      have c := mul_lt_mul_of_pos_left (show q-1<p+q by omega) (show 0<t*(q-1) by positivity)
      linarith only [hpair,c]
    have c2 := mul_lt_mul_of_pos_left c1 (show 0<4*t by positivity)
    have c3 := pow_le_pow_left₀ (show 0≤2*p by omega)
      (show 2*p≤3*(p-1) by omega) 2
    have c4 := mul_le_mul_of_nonneg_left c3 (show 0≤t*D by positivity)
    rw [← hpu] at c4
    rw [← hqv] at c2
    apply lt_of_mul_lt_mul_right _ (sq_nonneg h)
    linarith only [c2,c4]
  have hcost := costBound t D e f h u v w ht (by omega) (by omega)
    (by omega) (by omega) huv hd hde hfu hw hdiv hlo hhi
  have hprod : (p-1)*(e*f)=(D-1)*(D+t) := by
    rw [← hpu,← hfu,hde]
    ring
  have hs := smaller p q t D e f hp hpq ht hd (by omega) (by omega) hcost hprod hpair
  exact productBound (B*p*q) p q t hp0 hq ht (by linear_combination q*heq) hs
end AgohPairCost
namespace AgohPairCost
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem endpoint (p q B : ℕ)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hp3 : 3≤p) (hpq : p<q)
    (hb : 0<B) (hpr : p*(p-1) ∣ B*q-1) (hqr : q*(q-1) ∣ B*p-1) :
    (p*q)^27 < 10^13*(B*p*q)^16 := by
  have hne : q ≠ 4 := by
    intro he
    have : Nat.Prime 4 := he ▸ hq
    exact (by decide : ¬ Nat.Prime 4) this
  have hq5 : 5≤q := by omega
  obtain ⟨t,het⟩ := hqr
  obtain ⟨T,heT⟩ := hpr
  have hpB := Nat.le_mul_of_pos_left p hb
  have hqB := Nat.le_mul_of_pos_left q hb
  have hbp : B*p = q*(q-1)*t+1 := by omega
  have hbq : B*q = p*(p-1)*T+1 := by omega
  have ht : 1≤t := by
    by_contra! ht'
    rw [show t=0 by omega,mul_zero] at hbp
    omega
  have he : p*(B+(p-1)*T) = q*(B+(q-1)*t) := by
    calc
      _ = B*p+p*(p-1)*T := by ring
      _ = B*q+q*(q-1)*t := by omega
      _ = _ := by ring
  have hco : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hdi : p ∣ B+(q-1)*t := hco.dvd_of_dvd_mul_left (he ▸ dvd_mul_right p (B+(p-1)*T))
  obtain ⟨D,hD⟩ := hdi
  have hE : B+(p-1)*T=q*D := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [he,hD]
    ring
  let h := Nat.gcd (p-1) (q-1)
  let u := (p-1)/h
  let v := (q-1)/h
  have hh : 0<h := Nat.gcd_pos_of_pos_left _ (by omega)
  have huv : u.Coprime v := Nat.coprime_div_gcd_div_gcd hh
  have hu : h*u=p-1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hv : h*v=q-1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hu0 : 0<u := Nat.div_pos (Nat.le_of_dvd (by omega : 0<p-1) (Nat.gcd_dvd_left (p-1) (q-1))) hh
  have hlt : u<v := lt_of_mul_lt_mul_left (show h*u<h*v by omega) (by omega)
  have hvu : (D+t)*v=(D+T)*u := by
    apply Nat.eq_of_mul_eq_mul_left hh
    calc
      _ = D*(q-1)+(q-1)*t := by rw [← hv];ring
      _ = D*(p-1)+(p-1)*T := by
        have pD : D*(p-1)+D=p*D := by
          rw [← mul_add_one, show p-1+1=p by omega,mul_comm]
        have qD : D*(q-1)+D=q*D := by
          rw [← mul_add_one, show q-1+1=q by omega,mul_comm]
        omega
      _ = _ := by rw [← hu];ring
  have hfi : u ∣ D+t := huv.dvd_of_dvd_mul_right (by rw [hvu];exact dvd_mul_left _ _)
  obtain ⟨f,hf⟩ := hfi
  have cp : ((p:ℤ)-1) = ((p-1:ℕ):ℤ) := by omega
  have cq : ((q:ℤ)-1) = ((q-1:ℕ):ℤ) := by omega
  have ep : (B:ℤ)*p=(t:ℤ)*q*((q:ℤ)-1)+1 := by
    rw [show (t:ℤ)*q*((q:ℤ)-1)=(q:ℤ)*((q:ℤ)-1)*t by ring,cq]
    exact_mod_cast hbp
  have eq : (B:ℤ)+((q:ℤ)-1)*t=(p:ℤ)*D := by
    rw [cq]
    exact_mod_cast hD
  have ep' : (h:ℤ)*u=(p:ℤ)-1 := by
    rw [cp]
    exact_mod_cast hu
  have eq' : (h:ℤ)*v=(q:ℤ)-1 := by
    rw [cq]
    exact_mod_cast hv
  have ef : (f:ℤ)*u=(D:ℤ)+t := by
    rw [mul_comm]
    exact_mod_cast hf.symm
  have bound := inIntegers p q B t D h u v f (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ep eq ep' eq' ef
  exact_mod_cast bound

end AgohPairCost
namespace AgohPairCost
set_option maxHeartbeats 2400000

private theorem fullRow (N p : ℕ) (hn : 1<N) (hp : p.Prime)
    (h : p ∣ N) (hweak : p ∣ N/p-1) (hshift : p-1 ∣ N-1) :
    p*(p-1) ∣ N/p-1 := by
  have h1 : 1 ≤ N/p := Nat.div_pos (Nat.le_of_dvd (by omega) h) hp.pos
  have h2 := hp.two_le
  have hmul := Nat.mul_div_cancel' h
  have he : N-1 = (p-1)*(N/p)+(N/p-1) := by
    rw [Nat.sub_mul,one_mul]
    have := Nat.le_mul_of_pos_left (N/p) hp.pos
    omega
  rw [he] at hshift
  have hs := (Nat.dvd_add_right (Nat.dvd_mul_right (p-1) (N/p))).mp hshift
  have hc : Nat.Coprime p (p-1) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h'
    have := Nat.le_of_dvd (by omega) h'
    omega
  exact hc.mul_dvd_of_dvd_of_dvd hweak hs

theorem giugaPair (n : ℕ) (hn : 2≤n) (hnp : ¬ Nat.Prime n)
    (hS : (∑ a ∈ Finset.Ico 1 n, (a : ZMod n)^(n-1)) = -1)
    (p q : ℕ) (hpm : p ∈ n.primeFactors) (hqm : q ∈ n.primeFactors) (hpq : p<q) :
    (p*q)^27 < 10^13*n^16 := by
  obtain ⟨hlt,_,hsq,hrows⟩ := AgohInput.forward n hn hnp hS
  obtain ⟨_,hpall,hodd,_⟩ := AgohStart.start n hlt hnp hsq hrows
  have hp := hpall p hpm
  have hq := hpall q hqm
  have hp3 : 3≤p := by
    obtain ⟨r,hr⟩ := hodd p hpm
    have := hp.two_le
    omega
  have ha := Nat.dvd_of_mem_primeFactors hpm
  have hb := Nat.dvd_of_mem_primeFactors hqm
  have hcop := (Nat.coprime_primes hp hq).mpr hpq.ne
  obtain ⟨B,hB⟩ := hcop.mul_dvd_of_dvd_of_dvd ha hb
  have hB0 : 0<B := by
    by_contra! h
    rw [show B=0 by omega,mul_zero] at hB
    omega
  have hr : ∀ x : ℕ, x.Prime → x ∣ n → x*(x-1) ∣ n/x-1 := by
    intro x hx hd
    exact fullRow n x hlt hx hd (hrows x hx hd).1 (hrows x hx hd).2
  have h1 := hr p hp ha
  have h2 := hr q hq hb
  rw [show n=p*(B*q) by rw [hB];ring,Nat.mul_div_cancel_left _ hp.pos] at h1
  rw [show n=q*(B*p) by rw [hB];ring,Nat.mul_div_cancel_left _ hq.pos] at h2
  rw [show n=B*p*q by rw [hB];ring]
  exact endpoint p q B hp hq hp3 hpq hB0 h1 h2

theorem agohPair (n : ℕ) (hn : 2≤n) (hnp : ¬ Nat.Prime n)
    (hs : ∃ c : ℤ, ∃ d : ℕ, 0 < d ∧ Nat.Coprime d n ∧
       (n : ℚ) * bernoulli (n-1) + 1 = (n : ℚ) * ((c : ℚ) / (d : ℚ)))
    (p q : ℕ) (hpm : p ∈ n.primeFactors) (hqm : q ∈ n.primeFactors) (hpq : p<q) :
    (p*q)^27 < 10^13*n^16 :=
  giugaPair n hn hnp ((AgohLane.agohIffGiuga n hn).mp hs) p q hpm hqm hpq
end AgohPairCost

/- AGOH-CHECK -/
theorem _root_.AgohLock.locked_EndpointBound : _root_.AgohLock.EndpointBound :=
  @_root_.AgohPairCost.endpoint
#print axioms _root_.AgohLock.locked_EndpointBound
theorem _root_.AgohLock.locked_GiugaPair : _root_.AgohLock.GiugaPair :=
  @_root_.AgohPairCost.giugaPair
#print axioms _root_.AgohLock.locked_GiugaPair
theorem _root_.AgohLock.locked_AgohPair : _root_.AgohLock.AgohPair :=
  @_root_.AgohPairCost.agohPair
#print axioms _root_.AgohLock.locked_AgohPair
