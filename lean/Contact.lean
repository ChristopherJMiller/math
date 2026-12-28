import Mathlib
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Intervals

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

/-! ## Cyclotomic contact

The same integral polynomial must work at every prime divisor of N.
For N ≥ 2 and p a prime dividing N, 2 ≤ p ≤ N, so the natural
subtractions N − 1, p − 1 and N − p are exact.
-/

def Contact (N r : ℕ) : Prop :=
  ∃ F : Polynomial ℤ, Polynomial.eval (1 : ℤ) F = 1 ∧
    ∀ p : ℕ, Nat.Prime p → p ∣ N →
      (Polynomial.cyclotomic p ℤ) ^ r ∣
        Polynomial.C ((p - 1 : ℕ) : ℤ) * F - Polynomial.C ((N - 1 : ℕ) : ℤ)

def ContactRows : Prop :=
  ∀ N r : ℕ, 2 ≤ N → 0 < r →
    (Contact N r ↔ ∀ p : ℕ, Nat.Prime p → p ∣ N → p ^ r * (p - 1) ∣ N - p)

def ContactOne : Prop :=
  ∀ N : ℕ, 2 ≤ N →
    (Contact N 1 ↔ ∀ p : ℕ, Nat.Prime p → p ∣ N → p - 1 ∣ N - 1)

def ContactTwoSum : Prop :=
  ∀ N : ℕ, 2 ≤ N → (Contact N 2 ↔ GiugaSum N)

def ContactTwoAgoh : Prop :=
  ∀ N : ℕ, 2 ≤ N → (Contact N 2 ↔ AgohCondition N)

def ContactThree : Prop :=
  ∀ N : ℕ, 2 ≤ N → (Contact N 3 ↔ N.Prime)

/-- The order-three witness may differ from the order-two witness. -/
def ContactExtension : Prop :=
  ∀ N : ℕ, 2 ≤ N → Contact N 2 → Contact N 3

def ExtensionCriteria : Prop :=
  (ContactExtension ↔ NoFullTarget) ∧
  (ContactExtension ↔ ClassicalConjecture) ∧
  (ContactExtension ↔ AgohConjecture)

open Polynomial

-- The smallest prime has the constant witness 1 at every order.
example (r : ℕ) : Contact 2 r := by
  refine ⟨1, eval_one, ?_⟩
  intro p hp hd
  have he : p = 2 := (Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp hd
  subst p
  simp

-- The nonsquarefree input 9 has a normalized order-one witness 4 − Φ₃.
example : Contact 9 1 := by
  refine ⟨C 4 - cyclotomic 3 ℤ, ?_, ?_⟩
  · norm_num [eval_sub]
  intro p hp hd
  have he : p = 3 := (Nat.dvd_prime_two_le Nat.prime_three hp.two_le).mp
    (hp.dvd_of_dvd_pow (show p ∣ 3 ^ 2 from hd))
  subst p
  refine ⟨C (-2), ?_⟩
  norm_num
  ring

-- At order two, evaluation at 1 would force 9 to divide −6.
example : ¬ Contact 9 2 := by
  rintro ⟨F, hF, h⟩
  have he := eval_dvd (x := (1 : ℤ)) (h 3 Nat.prime_three (by decide))
  norm_num [eval_pow, eval_sub, eval_mul, hF] at he

-- Removing the normalization would admit the constant 4 even at order two.
example : ∃ F : Polynomial ℤ, eval (1 : ℤ) F ≠ 1 ∧
    ∀ p : ℕ, Nat.Prime p → p ∣ 9 →
      (cyclotomic p ℤ) ^ 2 ∣ C ((p - 1 : ℕ) : ℤ) * F - C ((9 - 1 : ℕ) : ℤ) := by
  refine ⟨C 4, by norm_num, ?_⟩
  intro p hp hd
  have he : p = 3 := (Nat.dvd_prime_two_le Nat.prime_three hp.two_le).mp
    (hp.dvd_of_dvd_pow (show p ∣ 3 ^ 2 from hd))
  subst p
  norm_num
end AgohLock

/- AGOH-SOURCE -/
/- Agoh–Giuga • full support. Reused sources are identified at their boundaries. -/
-- File 2026-12-28-global/lean/Contact/Interp.lean

namespace AgContact
open Polynomial Finset

/-- The geometric sums at distinct primes are comaximal over the integers. -/
theorem separate {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    IsCoprime (cyclotomic p ℤ) (cyclotomic q ℤ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact q.Prime := ⟨hq⟩
  obtain ⟨m, hm, hn⟩ := Nat.chineseRemainder ((Nat.coprime_primes hp hq).mpr hne) 1 0
  have ht : 1 ≤ m := by
    by_contra! h
    have := hp.one_lt
    rw [Nat.ModEq, Nat.mod_eq_of_lt (show m < p by omega),Nat.mod_eq_of_lt this] at hm
    omega
  obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' ht).mp hm.symm
  obtain ⟨j,hj⟩ := Nat.modEq_zero_iff_dvd.mp hn
  have h : q*j = p*i+1 := by omega
  let u := ∑ b ∈ range i, ((X:ℤ[X])^p)^b
  let v := ∑ b ∈ range j, ((X:ℤ[X])^q)^b
  refine ⟨-X*u,v,?_⟩
  apply mul_right_cancel₀ (show (X:ℤ[X])-1 ≠ 0 by simpa using X_sub_C_ne_zero (R:=ℤ) 1)
  calc
    _ = -X * (u * (cyclotomic p ℤ * (X - 1))) +
        v * (cyclotomic q ℤ * (X - 1)) := by ring
    _ = 1 * (X-1) := by
      dsimp only [u,v]
      rw [cyclotomic_prime_mul_X_sub_one,cyclotomic_prime_mul_X_sub_one,
        geom_sum_mul,geom_sum_mul, ← pow_mul, ← pow_mul, h, pow_succ]
      ring

def cond (N r p : ℕ) (f : ℤ[X]) :=
  cyclotomic p ℤ ^ r ∣ C ((p-1:ℕ):ℤ)*f - C ((N-1:ℕ):ℤ)

theorem shift_of_cond {N r p : ℕ} {f : ℤ[X]} (hr : 0<r)
    (hp : p.Prime) (hc : cond N r p f) : p-1 ∣ N-1 := by
  have hm := cyclotomic.monic p ℤ
  have hd := dvd_trans (dvd_pow_self (cyclotomic p ℤ) hr.ne') hc
  have h := modByMonic_eq_of_dvd_sub hm hd
  have hdeg : (C ((N-1:ℕ):ℤ)).degree < (cyclotomic p ℤ).degree := by
    refine degree_C_le.trans_lt ?_
    rw [degree_cyclotomic]
    exact_mod_cast Nat.totient_pos.mpr hp.pos
  rw [C_mul', smul_modByMonic, ← C_mul', (modByMonic_eq_self_iff hm).mpr hdeg] at h
  have heq := congrArg (eval (1:ℤ)) h
  rw [eval_mul, eval_C, eval_C] at heq
  exact Int.natCast_dvd_natCast.mp ⟨_,heq.symm⟩

theorem row_of_cond {N r p : ℕ} {f : ℤ[X]} (hr : 0<r)
    (hp : p.Prime) (hle : p ≤ N) (h1 : f.eval 1=1) (hc : cond N r p f) :
    p^r*(p-1) ∣ N-p := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hs := shift_of_cond hr hp hc
  have hu := hp.two_le
  have ha : p-1 ∣ N-p :=
    (Nat.dvd_add_iff_left (dvd_refl (p-1))).mpr (by rwa [show N-p+(p-1) = N-1 by omega])
  apply ((Nat.coprime_self_sub_right (show 1 ≤ p by omega)).mpr (Nat.coprime_one_right p)
    |>.pow_left r).mul_dvd_of_dvd_of_dvd _ ha
  obtain ⟨w,hw⟩ := hc
  have he := congrArg (eval (1:ℤ)) hw
  rw [eval_sub,eval_mul,eval_C,eval_C,h1,mul_one,eval_mul,eval_pow,
    eval_one_cyclotomic_prime] at he
  refine Int.natCast_dvd_natCast.mp ⟨-w.eval 1,?_⟩
  rw [Nat.cast_pow, mul_neg, ← he]
  omega

theorem one_label {N r p : ℕ} (hp : p.Prime) (hle : p ≤ N)
    (hd : p^r * (p-1) ∣ N-p) :
    ∃ f : ℤ[X], f.eval 1=1 ∧ cond N r p f := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := hd
  have hnp : ((N-1:ℕ):ℤ) = ((p-1:ℕ):ℤ) + (p:ℤ)^r * ((p-1:ℕ):ℤ)*a := by
    have h : N-1=p-1+p^r*(p-1)*a := by have := hp.two_le; omega
    exact_mod_cast h
  refine ⟨1+C (a:ℤ) * (C ((p:ℤ)^r)-cyclotomic p ℤ^r), ?_, ?_⟩
  · simp only [eval_add,eval_one,eval_mul,eval_C,eval_sub,eval_pow,eval_one_cyclotomic_prime]
    ring
  · refine ⟨-(C ((p-1:ℕ):ℤ)*C (a:ℤ)),?_⟩
    rw [hnp,map_add,map_mul,map_mul]
    ring

theorem transfer {N r p : ℕ} {f g : ℤ[X]} (hf : cond N r p f)
    (hfg : cyclotomic p ℤ^r ∣ g-f) : cond N r p g := by
  unfold cond at hf ⊢
  have := dvd_add (dvd_mul_of_dvd_right hfg (C ((p-1:ℕ):ℤ))) hf
  convert this using 1
  ring

theorem assemble {N r : ℕ} (s : Finset ℕ)
    (h : ∀ p ∈ s, Nat.Prime p ∧ p≤N ∧ p^r*(p-1) ∣ N-p) :
    ∃ f : ℤ[X], f.eval 1=1 ∧ ∀ p ∈ s, cond N r p f := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp,by simp⟩
  | @insert p s hp ih =>
    have hi := h p (mem_insert_self p s)
    have hs := fun q hq => h q (mem_insert_of_mem hq)
    obtain ⟨f,hf,cp⟩ := one_label hi.1 hi.2.1 hi.2.2
    obtain ⟨g,hg,cg⟩ := ih hs
    let L := ∏ q ∈ s, cyclotomic q ℤ^r
    have hcop : IsCoprime (cyclotomic p ℤ^r) L := by
      apply IsCoprime.prod_right
      intro q hq
      exact (separate hi.1 (hs q hq).1 (by rintro rfl; exact hp hq)).pow
    obtain ⟨u,v,huv⟩ := hcop
    refine ⟨f+(g-f)*(u*cyclotomic p ℤ^r),?_,?_⟩
    · rw [eval_add,eval_mul,eval_sub,hf,hg,sub_self,zero_mul,add_zero]
    intro q hq
    rcases mem_insert.mp hq with rfl|hm
    · apply transfer cp
      rw [add_sub_cancel_left]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    · apply transfer (cg q hm)
      have hh : cyclotomic q ℤ^r ∣ L :=
        dvd_prod_of_mem (fun j => cyclotomic j ℤ^r) hm
      rw [show f+(g-f)*(u*cyclotomic p ℤ^r)-g=(f-g)*(v*L) by
          linear_combination (g-f)*huv]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hh _) _

end AgContact

-- File 2026-12-28-global/lean/Contact/Size.lean

namespace AgContact
open Finset

def squareSum (N : ℕ) : ℤ := ∑ p ∈ N.primeFactors, ((N / p : ℕ) : ℤ)^2

theorem telescope {N : ℕ} (hn : 2≤N) :
    (∑ p ∈ N.primeFactors, (1:ℚ)/(p:ℚ)^2) < 1 := by
  let f : ℕ → ℚ := fun i => -1/((i:ℚ)-1)
  have hsub : N.primeFactors ⊆ Ico 2 (N+1) := by
    intro i hi
    exact mem_Ico.mpr ⟨(Nat.prime_of_mem_primeFactors hi).two_le,
      Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hi))⟩
  calc
    _ ≤ ∑ i ∈ Ico 2 (N+1), (1:ℚ)/(i:ℚ)^2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ i ∈ Ico 2 (N+1), (f (i+1)-f i) := by
      apply sum_le_sum
      intro i hi
      have hi2 : (2:ℚ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
      have ih : 0 < (i:ℚ) := by linarith
      have ih1 : 0 < (i:ℚ)-1 := by linarith
      simp only [f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      field_simp
      nlinarith
    _ = 1-1/(N:ℚ) := by
      rw [sum_Ico_eq_sub _ (by omega : 2≤N+1), sum_range_sub, sum_range_sub]
      simp only [f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,Nat.cast_ofNat]
      ring
    _ < 1 := sub_lt_self _ (by positivity)

theorem shorter {N : ℕ} (hn : 2≤N) : squareSum N < (N:ℤ)^2 := by
  have hN : 0 < (N:ℚ) := by positivity
  have he : ((squareSum N:ℤ):ℚ) =
      (N:ℚ)^2 * ∑ i ∈ N.primeFactors, (1:ℚ)/(i:ℚ)^2 := by
    rw [squareSum,Int.cast_sum,mul_sum]
    apply sum_congr rfl
    intro i hi
    have hp := (Nat.prime_of_mem_primeFactors hi).pos
    have h := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hi)
    have hh : ((N / i : ℕ):ℚ) * (i:ℚ)= N := by exact_mod_cast h
    have hi' : 0 < (i:ℚ) := by positivity
    simp only [Int.cast_pow, Int.cast_natCast]
    field_simp
    nlinarith [congrArg (fun x : ℚ => x^2) hh]
  have ht : ((squareSum N:ℤ):ℚ)<(N:ℚ)^2 := by
    rw [he]
    exact mul_lt_of_lt_one_right (by positivity) (telescope hn)
  exact_mod_cast ht

theorem large {N : ℕ} (hn : 2 ≤ N) (hcomp : ¬N.Prime) :
    1 < squareSum N := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show N≠1 by omega)
  have hpm : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩
  have hv : 2 ≤ N/p := by
    have h1 := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos
    have hd1 := Nat.mul_div_cancel' hd
    by_contra! h
    rw [show N/p=1 by omega,mul_one] at hd1
    exact hcomp (hd1 ▸ hp)
  apply lt_of_lt_of_le _ (single_le_sum (f:=fun i => ((N/i:ℕ):ℤ)^2)
       (fun _ _ => sq_nonneg _) hpm)
  have ht : 2 ≤ ((N/p:ℕ):ℤ) := by exact_mod_cast hv
  nlinarith

theorem third_cost {N : ℕ} (hn : 2 ≤ N) (hs : Squarefree N)
    (hh : ∀ p : ℕ, p.Prime → p ∣ N → p^2 ∣ N/p-1) :
    (N:ℤ)^2 ∣ squareSum N-1 := by
  have hrow (p) (hp : p ∈ N.primeFactors) :
      (p:ℤ)^2 ∣ squareSum N-1 := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have h1 := Nat.div_pos (Nat.le_of_dvd (show 0<N by omega) hd) hpr.pos
    have hj : (p:ℤ)^2 ∣ ((N/p:ℕ):ℤ)-1 := by
      have hv := Int.natCast_dvd_natCast.mpr (hh p hpr hd)
      rw [Nat.cast_pow,Nat.cast_sub h1,Nat.cast_one] at hv
      exact hv
    rw [squareSum,← sum_erase_add _ _ hp,add_sub_assoc]
    apply dvd_add
    · apply Finset.dvd_sum
      intro i hi
      obtain ⟨hne,his⟩ := mem_erase.mp hi
      have hi' := Nat.dvd_of_mem_primeFactors his
      have hc := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors his) hpr).mpr hne
      have hx : p ∣ N/i := (Nat.dvd_div_iff_mul_dvd hi').mpr
        (hc.mul_dvd_of_dvd_of_dvd hi' hd)
      exact pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hx) _
    · have ht := dvd_mul_of_dvd_left hj (((N/p:ℕ):ℤ)+1)
      rw [show ((N/p:ℕ):ℤ)^2-1=(((N/p:ℕ):ℤ)-1)*(((N/p:ℕ):ℤ)+1) by ring]
      exact ht
  have hf : (∏ p ∈ N.primeFactors,(p:ℤ)^2) ∣ squareSum N-1 := by
    apply Finset.prod_dvd_of_coprime _ hrow
    intro i hi j hj hne
    exact (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes
      (Nat.prime_of_mem_primeFactors hi) (Nat.prime_of_mem_primeFactors hj)).mpr hne)).pow
  have hx := congrArg (fun z : ℕ => (z:ℤ)) (Nat.prod_primeFactors_of_squarefree hs)
  simp only [Nat.cast_prod] at hx
  rw [Finset.prod_pow,hx] at hf
  exact hf

theorem only_prime {N : ℕ} (hn : 2 ≤ N) (hs : Squarefree N)
    (hh : ∀ p : ℕ, p.Prime → p ∣ N → p^2 ∣ N/p-1) : N.Prime := by
  by_contra h
  have hlo := large hn h
  have hcost := third_cost hn hs hh
  have hsize := Int.le_of_dvd (show 0 < squareSum N - 1 by omega) hcost
  have hsm := shorter hn
  omega

end AgContact

-- File 2026-12-28-global/lean/../../2026-11-27-lean-swarm/giuga-theorem/GiugaTheorem.lean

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

-- File 2026-12-28-global/lean/../../2026-11-27-lean-swarm/agoh-bridge/AgohBridge.lean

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

-- File 2026-12-28-global/lean/Contact/Finish.lean

namespace AgContact
open AgohLock

theorem rowPower {N p : ℕ} (hn : 2≤N) (hp : p.Prime) (hd : p ∣ N) (r : ℕ) :
    p^(r+1)*(p-1) ∣ N-p ↔ p^r ∣ N/p-1 ∧ p-1 ∣ N-1 := by
  have hle := Nat.le_of_dvd (show 0<N by omega) hd
  have h1 := hp.two_le
  have hh : p-1 ∣ N-1 ↔ p-1 ∣ N-p := by
    rw [Nat.dvd_add_iff_left (m:=N-p) (dvd_refl (p-1)),show N-p+(p-1)=N-1 by omega]
  have he : p^(r+1) ∣ N-p ↔ p^r ∣ N/p-1 := by
    rw [show N-p = p*(N/p-1) by rw [Nat.mul_sub,Nat.mul_one,Nat.mul_div_cancel' hd],
      pow_succ', Nat.mul_dvd_mul_iff_left hp.pos]
  rw [hh,← he]
  constructor
  · intro h
    exact ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩
  · rintro ⟨ha,hb⟩
    have hc := (Nat.coprime_self_sub_right (show 1 ≤ p by omega)).mpr
      (Nat.coprime_one_right p)
    exact (hc.pow_left _).mul_dvd_of_dvd_of_dvd ha hb

theorem rows : ContactRows := by
  intro N r hn hr
  constructor
  · rintro ⟨f,hf,h⟩ p hp hd
    exact row_of_cond hr hp (Nat.le_of_dvd (by omega) hd) hf (h p hp hd)
  · intro h
    have hs (p : ℕ) (hm : p ∈ N.primeFactors) :
        p.Prime ∧ p≤N ∧ p^r*(p-1) ∣ N-p := by
      have hp := Nat.prime_of_mem_primeFactors hm
      have hd := Nat.dvd_of_mem_primeFactors hm
      exact ⟨hp,Nat.le_of_dvd (by omega) hd,h p hp hd⟩
    obtain ⟨f,hf,hc⟩ := assemble N.primeFactors hs
    exact ⟨f,hf,fun p hp hd => hc p (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩)⟩

theorem one : ContactOne := by
  intro N hn
  rw [rows N 1 hn (by decide)]
  exact forall_congr' fun p => forall_congr' fun hp => forall_congr' fun hd =>
    (rowPower hn hp hd 0).trans (by simp)

theorem prime_contact {N : ℕ} (hp : N.Prime) (r : ℕ) : Contact N r := by
  refine ⟨1,Polynomial.eval_one,?_⟩
  intro p hq hd
  have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
  subst p
  simp

theorem twoSum : ContactTwoSum := by
  intro N hn
  by_cases hN : N.Prime
  · exact iff_of_true (prime_contact hN 2) (GiugaLane.controlFermat N hN)
  rw [GiugaLane.giugaTheorem N hn hN, rows N 2 hn (by decide)]
  constructor
  · intro h
    have hall (p : ℕ) (hp : p.Prime) (hd : p ∣ N) : WeakRow N p ∧ ShiftedRow N p := by
      have h2 := (rowPower hn hp hd 1).mp (h p hp hd)
      rwa [pow_one] at h2
    exact ⟨by omega,hN,GiugaLane.squarefree_of_weak (by omega) (fun p hp hd => (hall p hp hd).1),hall⟩
  · rintro ⟨_,_,_,h⟩ p hp hd
    apply (rowPower hn hp hd 1).mpr
    rw [pow_one]
    exact h p hp hd

theorem twoAgoh : ContactTwoAgoh := by
  intro N hn
  exact (twoSum N hn).trans (AgohLane.agohIffGiuga N hn).symm

theorem three : ContactThree := by
  intro N hn
  refine ⟨?_,fun h => prime_contact h 3⟩
  rw [rows N 3 hn (by decide)]
  intro h
  have hh (p) (hp : Nat.Prime p) (hd : p ∣ N) : p^2 ∣ N/p-1 :=
    ((rowPower hn hp hd 2).mp (h p hp hd)).1
  have hs := GiugaLane.squarefree_of_weak (show 1<N by omega)
    (fun p hp hd => dvd_trans (dvd_pow_self p (by decide : 2≠0)) (hh p hp hd))
  exact only_prime hn hs hh

theorem criteria : ExtensionCriteria := by
  have he : ContactExtension ↔ ClassicalConjecture := by
    constructor
    · intro h N hn
      exact ⟨fun ht => (three N hn).mp (h N hn ((twoSum N hn).mpr ht)),
        fun hp => GiugaLane.controlFermat N hp⟩
    · intro h N hn ht
      exact (three N hn).mpr ((h N hn).mp ((twoSum N hn).mp ht))
  exact ⟨he.trans GiugaLane.classicalIffTarget, he, he.trans AgohLane.agohIffClassical.symm⟩

end AgContact

/- AGOH-CHECK -/
theorem _root_.AgohLock.locked_ContactRows : _root_.AgohLock.ContactRows :=
  @_root_.AgContact.rows
#print axioms _root_.AgohLock.locked_ContactRows
theorem _root_.AgohLock.locked_ContactOne : _root_.AgohLock.ContactOne :=
  @_root_.AgContact.one
#print axioms _root_.AgohLock.locked_ContactOne
theorem _root_.AgohLock.locked_ContactTwoSum : _root_.AgohLock.ContactTwoSum :=
  @_root_.AgContact.twoSum
#print axioms _root_.AgohLock.locked_ContactTwoSum
theorem _root_.AgohLock.locked_ContactTwoAgoh : _root_.AgohLock.ContactTwoAgoh :=
  @_root_.AgContact.twoAgoh
#print axioms _root_.AgohLock.locked_ContactTwoAgoh
theorem _root_.AgohLock.locked_ContactThree : _root_.AgohLock.ContactThree :=
  @_root_.AgContact.three
#print axioms _root_.AgohLock.locked_ContactThree
theorem _root_.AgohLock.locked_ExtensionCriteria : _root_.AgohLock.ExtensionCriteria :=
  @_root_.AgContact.criteria
#print axioms _root_.AgohLock.locked_ExtensionCriteria
