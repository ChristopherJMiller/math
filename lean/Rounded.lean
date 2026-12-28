import Mathlib
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/- AGOH-LOCK: statements elaborated before any author declaration. -/
namespace AgohLock
set_option autoImplicit false

/-- Weak (Giuga) row at `p`. -/
def WeakRow (N p : ℕ) : Prop := p ∣ N / p - 1

/-- Shifted (Korselt) row at `p`. -/
def ShiftedRow (N p : ℕ) : Prop := (p - 1) ∣ (N - 1)

/-- A full target: squarefree, composite, both rows at every prime divisor. -/
def FullTarget (N : ℕ) : Prop :=
  1 < N ∧ ¬ N.Prime ∧ Squarefree N ∧
    ∀ p : ℕ, p.Prime → p ∣ N → WeakRow N p ∧ ShiftedRow N p

/-- The project target. A proof of this is a proof of the conjecture in row form. -/
def NoFullTarget : Prop := ∀ N : ℕ, ¬ FullTarget N

/-- A counterexample in row form. A proof of this is a disproof. -/
def SomeFullTarget : Prop := ∃ N : ℕ, FullTarget N

/-- Giuga's sum condition `1^(n−1) + … + (n−1)^(n−1) ≡ −1 (mod n)`. -/
def GiugaSum (n : ℕ) : Prop := (∑ k ∈ Finset.Ico 1 n, (k : ZMod n) ^ (n - 1)) = -1

/-- Giuga's 1950 formulation: the sum condition characterizes primes. -/
def ClassicalConjecture : Prop := ∀ n : ℕ, 2 ≤ n → (GiugaSum n ↔ n.Prime)

/-- `30 = 2·3·5`: every weak row passes, a shifted row fails, so 30 is not a full target. -/
def Control30 : Prop :=
  (∀ p : ℕ, p.Prime → p ∣ 30 → WeakRow 30 p) ∧ ¬ ShiftedRow 30 3 ∧ ¬ FullTarget 30

/-- `561 = 3·11·17`: every shifted row passes, a weak row fails. -/
def Control561 : Prop :=
  (∀ p : ℕ, p.Prime → p ∣ 561 → ShiftedRow 561 p) ∧ ¬ WeakRow 561 11 ∧ ¬ FullTarget 561

/-- `9` passes its single shifted row and is not squarefree. (It also fails its weak row, so
this does not isolate the squarefree conjunct, which is redundant: see `ControlGiugaForm`.) -/
def Control9 : Prop := ShiftedRow 9 3 ∧ ¬ Squarefree 9 ∧ ¬ FullTarget 9

/-- A prime is not a full target (`101`). -/
def Control101 : Prop := ¬ FullTarget 101

/-- `0` and `1` are not full targets. -/
def Control01 : Prop := ¬ FullTarget 0 ∧ ¬ FullTarget 1

/-- Shape control. `FullTarget N` holds exactly when `N` is composite and Giuga's two original
conditions hold over ℤ at every prime divisor. No squarefree conjunct and no truncated
subtraction appear on the right; `(N:ℤ) / (p:ℤ)` is an exact quotient because `p ∣ N`. -/
def ControlGiugaForm : Prop :=
  ∀ N : ℕ, FullTarget N ↔ (1 < N ∧ ¬ N.Prime ∧
    ∀ p : ℕ, p.Prime → p ∣ N →
      ((p:ℤ) ∣ (N:ℤ) / (p:ℤ) - 1) ∧ (((p:ℤ) - 1) ∣ (N:ℤ) / (p:ℤ) - 1))

def ControlDomainForm : Prop :=
  ∀ N : ℕ, FullTarget N ↔ (1 < N ∧ ¬ N.Prime ∧
    ∀ p : ℕ, p.Prime → p ∣ N → p ^ 2 * (p - 1) ∣ N - p)

/-- The sum condition holds at the primes 2, 3, 5, 7 and fails at 4, 6 and the Giuga number 30. -/
def ControlSum : Prop :=
  GiugaSum 2 ∧ GiugaSum 3 ∧ GiugaSum 5 ∧ GiugaSum 7 ∧ ¬ GiugaSum 4 ∧ ¬ GiugaSum 6 ∧ ¬ GiugaSum 30

/-- Fermat's direction of `ClassicalConjecture`: every prime satisfies the sum condition. -/
def ControlFermat : Prop := ∀ p : ℕ, p.Prime → GiugaSum p

/-! ## Lane claims: Giuga's theorem (lock written by the coordinator before the proof) -/

/-- Giuga's theorem (1950), composite case: the sum condition holds exactly at full targets. -/
def GiugaTheorem : Prop := ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → (GiugaSum n ↔ FullTarget n)

/-- The power sum modulo a prime divisor `p ∣ n`: in `ZMod p` it equals `−(n/p)` when
`p − 1 ∣ n − 1` and `0` otherwise. (Intermediate statement; optional.) -/
def GiugaSumModPrime : Prop := ∀ n p : ℕ, 2 ≤ n → p.Prime → p ∣ n →
  (∑ k ∈ Finset.Ico 1 n, (k : ZMod p) ^ (n - 1)) =
    if (p - 1) ∣ (n - 1) then -((n / p : ℕ) : ZMod p) else 0

/-- Giuga's formulation and the project's row-form target are the same statement. -/
def ClassicalIffTarget : Prop := ClassicalConjecture ↔ NoFullTarget

/-! ## Lane claims: Agoh's Bernoulli form (lock written by the coordinator before the proof)

`bernoulli` is Mathlib's sequence with `B₁ = −1/2`. A rational `x` is "divisible by `n`" when
`x = n · (c/d)` with `d` coprime to `n`; this is the usual meaning of a congruence modulo `n`
between rationals whose denominators are prime to `n`, and it is false when `x` is not
`n`-integral. -/

/-- `x ≡ 0 (mod n)` for a rational `x`. -/
def RatDivisible (n : ℕ) (x : ℚ) : Prop :=
  ∃ c : ℤ, ∃ d : ℕ, 0 < d ∧ Nat.Coprime d n ∧ x = (n : ℚ) * ((c : ℚ) / (d : ℚ))

/-- Agoh's condition `n · B_{n−1} ≡ −1 (mod n)`. -/
def AgohCondition (n : ℕ) : Prop := RatDivisible n ((n : ℚ) * bernoulli (n - 1) + 1)

/-- Agoh's conjecture (1990): the condition characterizes primes. -/
def AgohConjecture : Prop := ∀ n : ℕ, 2 ≤ n → (AgohCondition n ↔ n.Prime)

/-- Agoh's condition and Giuga's sum condition agree at every `n ≥ 2`. -/
def AgohIffGiuga : Prop := ∀ n : ℕ, 2 ≤ n → (AgohCondition n ↔ GiugaSum n)

/-- The two classical formulations are the same statement. -/
def AgohIffClassical : Prop := AgohConjecture ↔ ClassicalConjecture

/-- Control: the condition holds at 2, 3, 5, 7 and fails at 4, 6, 9. -/
def ControlAgoh : Prop :=
  AgohCondition 2 ∧ AgohCondition 3 ∧ AgohCondition 5 ∧ AgohCondition 7 ∧
    ¬ AgohCondition 4 ∧ ¬ AgohCondition 6 ∧ ¬ AgohCondition 9

/-! ## The rounded form on the complete set of prime divisors

All five statements below include every natural N ≥ 2. The parameters are
natural numbers. Only the form and its coordinate equations use integers.
For an active p, p ≥ 2 and N / p ≥ 1, so subtraction in the coefficients
and in both rows is exact. The definition of d uses natural subtraction
because c = ⌊H / N⌋ + 1 gives N * c > H for positive N.
-/

def roundedS (p : ℕ) : ℕ := p - 1

def roundedE (N p : ℕ) : ℕ := N / p

def roundedZ (N p : ℕ) : ℕ := roundedE N p * (roundedE N p + N - 1)

def roundedA (N p : ℕ) : ℕ := 1 + roundedS p * ((N - 2) / roundedS p + 1)

def roundedH (N : ℕ) : ℕ := ∑ p ∈ N.primeFactors, roundedS p * roundedZ N p ^ 2

def roundedC (N : ℕ) : ℕ := roundedH N / N + 1

def roundedD (N : ℕ) : ℕ := N * roundedC N - roundedH N

def roundedQ (N : ℕ) (l : ℤ) (x : ℕ → ℤ) : ℤ :=
  (roundedC N : ℤ) * l ^ 2 +
    ∑ p ∈ N.primeFactors, (roundedS p : ℤ) *
      ((roundedA N p : ℤ) * x p ^ 2 + 2 * l * (roundedZ N p : ℤ) * x p)

def RoundedRows : Prop :=
  ∀ N : ℕ, 2 ≤ N →
    ((∃ l : ℤ, ∃ x : ℕ → ℤ, roundedQ N l x = 1) ↔
      ∀ p : ℕ, p.Prime → p ∣ N → WeakRow N p ∧ ShiftedRow N p)

def RoundedAxes : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ (l : ℤ) (x : ℕ → ℤ), roundedQ N l x = 1 →
    |l| = 1 ∧ ∀ p : ℕ, p ∈ N.primeFactors → (N : ℤ) * x p + l * (roundedZ N p : ℤ) = 0

def RoundedGiuga : Prop :=
  ∀ N : ℕ, 2 ≤ N →
    (GiugaSum N ↔ ∃ l : ℤ, ∃ x : ℕ → ℤ, roundedQ N l x = 1)

def RoundedAgoh : Prop :=
  ∀ N : ℕ, 2 ≤ N →
    (AgohCondition N ↔ ∃ l : ℤ, ∃ x : ℕ → ℤ, roundedQ N l x = 1)

def RoundedPositive : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ (l : ℤ) (x : ℕ → ℤ),
    (l ≠ 0 ∨ ∃ p : ℕ, p ∈ N.primeFactors ∧ x p ≠ 0) → 0 < roundedQ N l x

/-! ## Numerical controls -/

-- The endpoint N = 2 and an odd prime, with opposite choices of sign.
example : 2 ≤ (2 : ℕ) ∧ roundedA 2 2 = 2 ∧ roundedD 2 = 2 ∧
    roundedQ 2 1 (fun _ => -1) = 1 := by decide +kernel

example : Nat.Prime 5 ∧ roundedC 5 = 21 ∧ roundedD 5 = 5 ∧
    roundedQ 5 (-1) (fun _ => 1) = 1 := by decide +kernel

-- At 9 the only shift passes, but the weak row fails.
example : ¬ Squarefree (9 : ℕ) ∧ ShiftedRow 9 3 ∧ ¬ WeakRow 9 3 ∧
    roundedA 9 3 = 9 ∧ roundedZ 9 3 = 33 ∧ roundedQ 9 1 (fun _ => -4) = 3 := by
  unfold ShiftedRow WeakRow
  decide +kernel

-- At 30 all three weak rows pass. Rounding at 3 and 5 raises the value
-- even at x = -z/N, where every coordinate equation holds.
example : WeakRow 30 2 ∧ WeakRow 30 3 ∧ WeakRow 30 5 ∧
    ShiftedRow 30 2 ∧ ¬ ShiftedRow 30 3 ∧ ¬ ShiftedRow 30 5 ∧
    roundedA 30 2 = 30 ∧ roundedA 30 3 = 31 ∧ roundedA 30 5 = 33 ∧
    roundedQ 30 1 (fun p => -((roundedZ 30 p / 30 : ℕ) : ℤ)) = 927 := by
  unfold ShiftedRow WeakRow
  decide +kernel

-- The positivity guard must ignore coordinates outside the support.
example : roundedQ 2 0 (fun p => if p = 3 then 1 else 0) = 0 ∧
    roundedQ 2 0 (fun p => if p = 2 then 1 else 0) = 2 := by decide +kernel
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

-- File 2026-12-28-resume/lean/Rounded/Core.lean

namespace AgRound
open AgGlue Finset

/-- The least integer at least N that is one modulo p-1. -/
def a (N p : ℕ) := 1+(p-1)*((N-2)/(p-1)+1)
def c (N : ℕ) := ht N/N+1
def Q (N : ℕ) (l : ℤ) (x : ℕ → ℤ) :=
  (c N : ℤ)*l^2 + ∑ p ∈ N.primeFactors,
  ((p-1:ℕ):ℤ)*((a N p:ℤ)*(x p)^2 + 2*l*(z N p:ℤ)*x p)
def Reps (N : ℕ) := ∃ l : ℤ, ∃ x : ℕ → ℤ, Q N l x = 1
def R (N : ℕ) := ∀ p : ℕ, Nat.Prime p → p ∣ N → p ∣ N/p-1 ∧ p-1 ∣ N-1

/-- Contribution of the pth label after completing squares. -/
def J (N p : ℕ) (l y : ℤ) :=
  ((p-1:ℕ):ℤ)*(((N:ℤ)*y+l*(z N p:ℤ))^2+(N:ℤ)*((a N p:ℤ)-N)*y^2)

theorem ceil (N p : ℕ) (hn : 2≤N) (hp : 2≤p) :
    N ≤ a N p ∧ (a N p = N ↔ p-1 ∣ N-1) := by
  have hq := Nat.div_add_mod (N-2) (p-1)
  have hr := Nat.mod_lt (N-2) (by omega : 0<p-1)
  have he : a N p = 1+(p-1)*((N-2)/(p-1))+(p-1) := by
    unfold a
    rw [Nat.mul_add,Nat.mul_one,add_assoc]
  have hd : p-1 ∣ a N p - 1 := by
    unfold a
    rw [Nat.add_sub_cancel_left]
    exact dvd_mul_right _ _
  refine ⟨by omega,?_⟩
  constructor
  · intro h; rwa [h] at hd
  · intro h
    by_contra hne
    have hg : p-1 ∣ a N p - N := by
      rw [show a N p-N=(a N p-1)-(N-1) by omega]
      exact Nat.dvd_sub hd h
    have := Nat.le_of_dvd (by omega : 0<a N p-N) hg
    omega

theorem energy {N : ℕ} (hn : 2≤N) (l : ℤ) (x : ℕ → ℤ) :
    (N:ℤ)*Q N l x = (d N:ℤ)*l^2 +
      ∑ p ∈ N.primeFactors, J N p l (x p) := by
  have hc : (N:ℤ)*c N=(d N:ℤ)+ht N := by
    have hle : ht N ≤ N*c N := by
      have := (gapPositive hn).1
      unfold d at this
      unfold c
      omega
    exact_mod_cast (show N*c N = d N + ht N from (Nat.sub_add_cancel hle).symm)
  have hj : (∑ p ∈ N.primeFactors, J N p l (x p)) =
      (N:ℤ)*(∑ p ∈ N.primeFactors,
        ((p-1:ℕ):ℤ)*((a N p:ℤ)*(x p)^2 + 2*l*(z N p:ℤ)*x p))+
        (ht N:ℤ)*l^2 := by
    unfold ht
    rw [Nat.cast_sum,mul_sum,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold J
    rw [Nat.cast_mul,Nat.cast_pow]
    ring
  rw [hj]
  unfold Q
  linear_combination l^2*hc

theorem j_nonneg {N p : ℕ} (hn : 2≤N) (hp : p.Prime) (l y : ℤ) :
    0 ≤ J N p l y := by
  have := (ceil _ _ hn hp.two_le).1
  have he : (0:ℤ) ≤ (a N p:ℤ)-N := by omega
  unfold J
  exact mul_nonneg (by positivity) (add_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg (by positivity) he) (sq_nonneg _)))

theorem natSquare {x : ℤ} : ((x.natAbs^2:ℕ):ℤ)=x^2 := by
  rw [Nat.cast_pow,Int.natAbs_sq]

theorem zlarge {N p : ℕ} (hn : 2≤N) (hp : p.Prime) (hd : p ∣ N) :
    N ≤ z N p := by
  have he := Nat.div_pos (Nat.le_of_dvd (Nat.zero_lt_of_lt hn) hd) hp.pos
  unfold z
  exact le_trans (show N ≤ N/p+(N-1) by omega) (Nat.le_mul_of_pos_left _ he)

theorem small {N p : ℕ} (hn : 2≤N) (hp : p.Prime) (hd : p ∣ N)
    (l y : ℤ) (hl : l≠0) (hj : J N p l y < N) :
    (p-1 ∣ N-1) ∧ ((N:ℤ) ∣ l*(z N p:ℤ)) := by
  let w := (N:ℤ)*y+l*(z N p:ℤ)
  have hs : (1:ℤ) ≤ ((p-1:ℕ):ℤ) := by have := hp.two_le;omega
  have hg : (0:ℤ) ≤ (a N p:ℤ)-N := by have := (ceil _ _ hn hp.two_le).1; omega
  have hg' : 0≤(N:ℤ)*((a N p:ℤ)-N)*y^2 :=
    mul_nonneg (mul_nonneg (by positivity) hg) (sq_nonneg _)
  have hsqr : ((p-1:ℕ):ℤ)*w^2 < (N:ℤ) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hg') (by omega)) hj
  have hnat : (p-1)*w.natAbs^2<N := by
    rw [← natSquare] at hsqr
    exact_mod_cast hsqr
  have hw : w.natAbs < N := by
    have h0 := Nat.le_mul_of_pos_left (w.natAbs^2) (show 0<p-1 by omega)
    by_cases hzero : w.natAbs=0
    · omega
    have hlow := Nat.le_mul_of_pos_left w.natAbs (show 0<w.natAbs by omega)
    rw [← sq] at hlow
    exact (hlow.trans h0).trans_lt hnat
  have hy : y ≠ 0 := by
    intro he
    have h : w.natAbs = l.natAbs*(z N p) := by
      simp [w,he,Int.natAbs_mul]
    have := zlarge hn hp hd
    have := Nat.le_mul_of_pos_left (z N p) (show 0<l.natAbs by omega)
    omega
  have hceil := ceil _ _ hn hp.two_le
  refine ⟨hceil.2.mp ?_, ?_⟩
  · by_contra hne
    have h1 : (1:ℤ) ≤ (a N p:ℤ)-N := by omega
    have h2 : (1:ℤ) ≤ y^2 := by
      rw [← natSquare]
      exact_mod_cast Nat.one_le_pow _ _ (show 1≤y.natAbs by omega)
    have h3 : (N:ℤ) ≤ (N:ℤ)*((a N p:ℤ)-N)*y^2 :=
      (le_mul_of_one_le_right (by omega) h1).trans (le_mul_of_one_le_right (by positivity) h2)
    have h4 := h3.trans (le_add_of_nonneg_left (sq_nonneg w))
    exact not_lt_of_ge (h4.trans (le_mul_of_one_le_left (by omega) hs)) hj
  · by_cases hw0 : w=0
    · exact ⟨-y,by unfold w at hw0; rw [mul_neg]; linarith⟩
    have hdiv : ((N/p:ℕ):ℤ) ∣ w := by
      refine dvd_add (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (Nat.div_dvd_of_dvd hd)) _) ?_
      exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (dvd_mul_right (N/p) _)) _
    have hle := Nat.le_of_dvd (show 0<w.natAbs by omega) (Int.natCast_dvd.mp hdiv)
    have he := Nat.div_pos (Nat.le_of_dvd (Nat.zero_lt_of_lt hn) hd) hp.pos
    by_cases he1 : N/p=1
    · have hz : z N p = N := by unfold z; rw [he1,one_mul];omega
      rw [hz]; exact dvd_mul_left _ _
    have hmul : p ≤ (p-1)*(N/p) := by
      have h := Nat.mul_le_mul_left (p-1) (show 2≤N/p by omega)
      have := hp.two_le
      omega
    have hb : N ≤ (p-1)*(N/p)^2 := by
      rw [sq,← mul_assoc]
      exact (Nat.mul_div_cancel' hd).ge.trans (Nat.mul_le_mul_right _ hmul)
    exact False.elim (not_lt_of_ge (hb.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _))) hnat)

end AgRound

-- File 2026-12-28-resume/lean/Rounded/Rows.lean
namespace AgRound
open AgGlue Finset

theorem center {N : ℕ} (hn : 2≤N) {l : ℤ} {x : ℕ → ℤ}
    (he : Q N l x = 1) : l ≠ 0 := by
  intro hl
  subst l
  simp only [Q, zero_pow (by decide : 2≠0),zero_mul,mul_zero,zero_add,add_zero] at he
  have hex : ∃ p ∈ N.primeFactors, x p ≠ 0 := by
    by_contra! hzero
    have hz := sum_eq_zero (s := N.primeFactors)
      (f:=fun p => ((p-1:ℕ):ℤ)*((a N p:ℤ)*(x p)^2)) (by
        intro p hp
        simp [hzero p hp])
    exact (zero_ne_one : (0:ℤ) ≠ 1) (hz.symm.trans he)
  obtain ⟨p,hp,hx⟩ := hex
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  have h2 := (ceil _ _ hn hp2).1
  have hy : (1:ℤ) ≤ (x p)^2 := by
    rw [← natSquare]
    exact_mod_cast Nat.one_le_pow _ _ (show 1≤(x p).natAbs by omega)
  have hb := single_le_sum (s := N.primeFactors)
    (f:=fun p => ((p-1:ℕ):ℤ)*((a N p:ℤ)*(x p)^2)) (fun j _ => by positivity) hp
  rw [he] at hb
  dsimp only at hb
  have hh := le_mul_of_one_le_left (by positivity : 0≤(a N p:ℤ)*(x p)^2)
    (show (1:ℤ)≤((p-1:ℕ):ℤ) by omega)
  have := (le_mul_of_one_le_right (by positivity : 0≤(a N p:ℤ)) hy).trans hh
  omega

theorem units {N : ℕ} (hn : 2≤N) {l : ℤ} {x : ℕ → ℤ}
    (he : Q N l x = 1) :
    (∀ p ∈ N.primeFactors, p-1 ∣ N-1) ∧
    |l| = 1 ∧ ∀ p ∈ N.primeFactors, (N:ℤ)*x p + l*(z N p:ℤ) = 0 := by
  have hl := center hn he
  have hp : 0 < l.natAbs := by omega
  have hd := (gapPositive hn).1
  have h := energy hn l x
  rw [he,mul_one] at h
  have hx : 0<(d N:ℤ)*l^2 := by positivity
  have hsmall (p) (hmem : p∈N.primeFactors) :
      (p-1 ∣ N-1) ∧ ((N:ℤ) ∣ l*(z N p:ℤ)) := by
    have hb := single_le_sum (f:=fun j=>J N j l (x j))
      (fun j hmem' => j_nonneg hn (Nat.prime_of_mem_primeFactors hmem') _ _) hmem
    exact small hn (Nat.prime_of_mem_primeFactors hmem)
      (Nat.dvd_of_mem_primeFactors hmem) l (x p) hl (by linarith)
  have hheight : N ∣ l.natAbs * ht N := by
    unfold ht
    rw [mul_sum]
    refine dvd_sum fun p hmem => ?_
    have hloc := (hsmall p hmem).2
    rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at hloc
    rw [show l.natAbs*((p-1)*z N p^2)=l.natAbs*z N p*((p-1)*z N p) by ring]
    exact dvd_mul_of_dvd_left hloc _
  have hbound : N ∣ d N * l.natAbs := by
    rw [mul_comm,d,Nat.mul_sub]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) hheight
  have hsum := sum_nonneg (s:=N.primeFactors) (f:=fun j=>J N j l (x j))
    (fun j hj => j_nonneg hn (Nat.prime_of_mem_primeFactors hj) _ _)
  have hhi : d N*l.natAbs^2 ≤ N := by
    have ht : (d N:ℤ)*((l.natAbs^2 : ℕ):ℤ) ≤ (N:ℤ) := by
      rw [natSquare]
      linarith
    exact_mod_cast ht
  have hlo := Nat.le_of_dvd (Nat.mul_pos hd hp) hbound
  have hunit : l.natAbs = 1 := by
    have ha := Nat.le_of_mul_le_mul_left (hhi.trans hlo) hd
    nlinarith
  rw [hunit,mul_one] at hlo
  rw [hunit,one_pow,mul_one] at hhi
  have hdN := le_antisymm hhi hlo
  refine ⟨fun p hm => (hsmall p hm).1,by rw [← Int.natCast_natAbs,hunit,Nat.cast_one],?_⟩
  have hzero : (∑ p ∈ N.primeFactors, J N p l (x p)) = 0 := by
    rw [hdN,← Int.natAbs_sq l,hunit] at h
    push_cast at h
    linarith
  have hterms := (sum_eq_zero_iff_of_nonneg
    (f:=fun p=>J N p l (x p)) (fun p hm => j_nonneg hn (Nat.prime_of_mem_primeFactors hm) _ _)).mp hzero
  intro p hm
  have hj := hterms p hm
  have hpr := (Nat.prime_of_mem_primeFactors hm).two_le
  have hs := (ceil _ _ hn hpr).2.mpr (hsmall p hm).1
  have hsp : p-1 ≠ 0 := by omega
  simpa [J,hs,hsp] using hj

theorem rows (N : ℕ) (hn : 2≤N) : Reps N ↔ R N := by
  constructor
  · rintro ⟨l,x,he⟩ p hp hd
    have hm := Nat.mem_primeFactors.mpr ⟨hp,hd,(Nat.zero_lt_of_lt hn).ne'⟩
    obtain ⟨hs,hu,hz⟩ := units hn he
    have hdd : (N:ℤ) ∣ l*(z N p:ℤ) := by
      refine ⟨-x p,?_⟩
      rw [mul_neg]
      linarith only [hz p hm]
    rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast,
      show l.natAbs = 1 by rw [← Int.natCast_natAbs] at hu; exact_mod_cast hu] at hdd
    have ht := (localKernel hn hm 1).mp hdd
    exact ⟨ht.resolve_left hp.not_dvd_one, hs p hm⟩
  · intro hr
    have hsq : Squarefree N := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro i hi hmul
      have hd : i ∣ N := dvd_trans (dvd_mul_right _ _) hmul
      have h1 := Nat.div_pos (Nat.le_of_dvd (Nat.zero_lt_of_lt hn) hd) hi.pos
      have hdiv := (Nat.dvd_div_iff_mul_dvd hd).mpr hmul
      have hw := (hr i hi hd).1
      exact hi.not_dvd_one ((Nat.dvd_add_right hw).mp (by rwa [Nat.sub_add_cancel h1]))
    have hd := (defect N hn hsq).2.2.2.2.mpr (fun p hm =>
      (hr p (Nat.prime_of_mem_primeFactors hm) (Nat.dvd_of_mem_primeFactors hm)).1)
    let x := fun i => -((z N i/N:ℕ):ℤ)
    have ht (i) (hi : i∈N.primeFactors) : J N i 1 (x i) = 0 := by
      have hpr := Nat.prime_of_mem_primeFactors hi
      obtain ⟨hw,hs⟩ := hr i hpr (Nat.dvd_of_mem_primeFactors hi)
      have hz : N ∣ z N i := by simpa using (localKernel hn hi 1).mpr (Or.inr hw)
      have he : (N:ℤ)*x i=-(z N i:ℤ) := by
        unfold x
        rw [mul_neg]
        exact congrArg Neg.neg (Int.ofNat_inj.mpr (Nat.mul_div_cancel' hz)
            |> (fun h => by simpa only [Nat.cast_mul] using h))
      simp [J,he,(ceil _ _ hn hpr.two_le).2.mpr hs]
    refine ⟨1,x,?_⟩
    have h := energy hn 1 x
    rw [hd,sum_eq_zero ht,one_pow,mul_one,add_zero] at h
    exact mul_left_cancel₀ (by omega : (N:ℤ)≠0) (h.trans (mul_one _).symm)

end AgRound

namespace AgRound
open AgGlue Finset

theorem axes (N : ℕ) (hn : 2≤N) (l : ℤ) (x : ℕ → ℤ) (he : Q N l x = 1) :
    |l|=1 ∧ ∀ p ∈ N.primeFactors, (N:ℤ)*x p+l*(z N p:ℤ)=0 :=
  (units hn he).2

theorem positive (N : ℕ) (hn : 2≤N) (l : ℤ) (x : ℕ → ℤ)
    (hx : l≠0 ∨ ∃ p ∈ N.primeFactors, x p ≠ 0) : 0 < Q N l x := by
  by_cases hl : l=0
  · obtain ⟨p,hp,hp'⟩ := hx.resolve_left (not_not.mpr hl)
    subst l
    simp only [Q,zero_pow (by decide : 2≠0),mul_zero,zero_add,zero_mul,add_zero]
    apply sum_pos'
    · intro p _; positivity
    · refine ⟨p,hp,?_⟩
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      have h1 : 0 < p-1 := by omega
      have h2 : 0 < a N p := lt_of_lt_of_le (by omega) (ceil N p hn this).1
      positivity
  · have h := energy hn l x
    have hd := (gapPositive hn).1
    have h1 : 0<(d N:ℤ)*l^2 := by positivity
    have h2 : 0 ≤ ∑ p ∈ N.primeFactors, J N p l (x p) :=
      sum_nonneg fun p hp => j_nonneg hn (Nat.prime_of_mem_primeFactors hp) _ _
    have hpos := (add_pos_of_pos_of_nonneg h1 h2).trans_eq h.symm
    exact pos_of_mul_pos_right hpos (by positivity)

end AgRound

-- File 2026-12-28-resume/lean/../../2026-11-27-lean-swarm/giuga-theorem/GiugaTheorem.lean

namespace GiugaLane
open AgohLock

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

/-- Fermat's direction: every prime satisfies the sum condition. -/
theorem controlFermat : ControlFermat := by
  intro p hp
  haveI := Fact.mk hp
  unfold GiugaSum
  have h1 : ∀ k ∈ Finset.Ico 1 p, (k : ZMod p) ^ (p - 1) = 1 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    apply ZMod.pow_card_sub_one_eq_one
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  rw [Finset.sum_congr rfl h1]
  simp [Nat.cast_sub hp.one_lt.le]

/-! ## Counting lemmas -/

/-- A `p`-periodic function summed over `p * M` consecutive naturals. -/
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

/-! ## Giuga's theorem -/

theorem giugaTheorem : GiugaTheorem := by
  intro n hn hnp
  have hmod := giugaSumModPrime
  constructor
  · intro hS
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
  · rintro ⟨h1, -, hsq, hrows⟩
    unfold GiugaSum
    have key : ∏ p ∈ n.primeFactors, p ∣ (∑ k ∈ Finset.Ico 1 n, k ^ (n - 1)) + 1 := by
      apply Finset.prod_primes_dvd
      · intro p hp; exact (Nat.prime_of_mem_primeFactors hp).prime
      · intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpn := Nat.dvd_of_mem_primeFactors hp
        haveI := Fact.mk hpp
        obtain ⟨hw, hs⟩ := hrows p hpp hpn
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        have hs' : (p - 1) ∣ (n - 1) := hs
        rw [hmod n p hn hpp hpn, if_pos hs']
        unfold WeakRow at hw
        have hge : 1 ≤ n / p := one_le_div hpp hpn h1
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hge, Nat.cast_one, sub_eq_zero] at hw
        rw [hw]
        simp
    rw [Nat.prod_primeFactors_of_squarefree hsq] at key
    have h2 := (ZMod.natCast_eq_zero_iff _ n).2 key
    push_cast at h2
    exact eq_neg_of_add_eq_zero_left h2

/-! ## Giuga's formulation is the row-form target -/

theorem classicalIffTarget : ClassicalIffTarget := by
  unfold ClassicalIffTarget ClassicalConjecture NoFullTarget
  constructor
  · intro hC N hF
    have h2 : 2 ≤ N := hF.1
    exact hF.2.1 ((hC N h2).1 ((giugaTheorem N h2 hF.2.1).2 hF))
  · intro hNo n hn
    constructor
    · intro hS
      by_contra hnp
      exact hNo n ((giugaTheorem n hn hnp).1 hS)
    · exact controlFermat n

end GiugaLane

-- File 2026-12-28-resume/lean/../../2026-11-27-lean-swarm/agoh-bridge/AgohBridge.lean

namespace AgohLane
open AgohLock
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

theorem agohIffClassical : AgohIffClassical := by
  unfold AgohIffClassical AgohConjecture ClassicalConjecture
  constructor
  · intro h n hn
    rw [← agohIffGiuga n hn]
    exact h n hn
  · intro h n hn
    rw [agohIffGiuga n hn]
    exact h n hn

theorem controlAgoh : ControlAgoh := by
  have g := agohIffGiuga
  refine ⟨(g 2 (by norm_num)).2 ?_, (g 3 (by norm_num)).2 ?_, (g 5 (by norm_num)).2 ?_,
    (g 7 (by norm_num)).2 ?_, fun h => absurd ((g 4 (by norm_num)).1 h) ?_,
    fun h => absurd ((g 6 (by norm_num)).1 h) ?_,
    fun h => absurd ((g 9 (by norm_num)).1 h) ?_⟩ <;> (unfold GiugaSum; decide)

end AgohLane

-- File 2026-12-28-resume/lean/Rounded/Bind.lean
namespace AgRound
open AgohLock

theorem coupling (N : ℕ) (hn : 2≤N) (i : ℕ) : roundedZ N i = AgGlue.z N i := by
  unfold roundedZ roundedE AgGlue.z
  rw [Nat.add_sub_assoc (by omega : 1≤N)]

theorem form_eq_locked (N : ℕ) (hn : 2≤N) (l : ℤ) (x : ℕ → ℤ) :
    roundedQ N l x = Q N l x := by
  simp only [roundedQ,roundedC,roundedH,coupling N hn]
  rfl

theorem witnessRows : RoundedRows := by
  intro N hn
  simp only [form_eq_locked N hn]
  exact rows N hn

theorem witnessAxes : RoundedAxes := by
  intro N hn l x h
  rw [form_eq_locked N hn] at h
  simp only [coupling N hn]
  exact axes N hn l x h

theorem witnessPositive : RoundedPositive := by
  intro N hn l x h
  rw [form_eq_locked N hn]
  exact positive N hn l x h

theorem giuga : RoundedGiuga := by
  intro N hn
  rw [witnessRows N hn]
  by_cases hpr : N.Prime
  · refine iff_of_true (GiugaLane.controlFermat N hpr) ?_
    intro p hp hd
    have he := (Nat.prime_dvd_prime_iff_eq hp hpr).mp hd
    subst p
    simp [WeakRow,ShiftedRow,Nat.div_self hpr.pos]
  · rw [GiugaLane.giugaTheorem N hn hpr]
    refine ⟨fun h => h.2.2.2, fun h => ⟨hn,hpr,?_,h⟩⟩
    exact GiugaLane.squarefree_of_weak hn (fun p hp hd => (h p hp hd).1)

theorem agoh : RoundedAgoh := by
  intro N hn
  exact (AgohLane.agohIffGiuga N hn).trans (giuga N hn)

end AgRound

/- AGOH-CHECK -/
theorem _root_.AgohLock.locked_RoundedRows : _root_.AgohLock.RoundedRows :=
  @_root_.AgRound.witnessRows
#print axioms _root_.AgohLock.locked_RoundedRows
theorem _root_.AgohLock.locked_RoundedAxes : _root_.AgohLock.RoundedAxes :=
  @_root_.AgRound.witnessAxes
#print axioms _root_.AgohLock.locked_RoundedAxes
theorem _root_.AgohLock.locked_RoundedGiuga : _root_.AgohLock.RoundedGiuga :=
  @_root_.AgRound.giuga
#print axioms _root_.AgohLock.locked_RoundedGiuga
theorem _root_.AgohLock.locked_RoundedAgoh : _root_.AgohLock.RoundedAgoh :=
  @_root_.AgRound.agoh
#print axioms _root_.AgohLock.locked_RoundedAgoh
theorem _root_.AgohLock.locked_RoundedPositive : _root_.AgohLock.RoundedPositive :=
  @_root_.AgRound.witnessPositive
#print axioms _root_.AgohLock.locked_RoundedPositive
