import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.ModEq

/- AGOH-LOCK: statements elaborated before any author declaration. -/
namespace AgohLock
set_option autoImplicit false
open scoped BigOperators

/- Each row refers to an actual prime factor. The inverse is chosen in
   [1, p), with no constraint on u outside the prime factors of N. -/
abbrev GridUnits (N : ℕ) (u : ℕ → ℕ) : Prop :=
  ∀ p : ℕ, p ∈ N.primeFactors →
    0 < u p ∧ u p < p ∧ (u p * (N / p)) % p = 1

abbrev GridWeak (N : ℕ) : Prop :=
  ∀ p : ℕ, p ∈ N.primeFactors → p ∣ (N / p - 1)

/- Strict inequality. The reduced residue is taken after multiplication
   by u p. All subtraction, division, residues and counts are in ℕ. -/
abbrev GridCount (N P : ℕ) (u : ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ p ∈ N.primeFactors,
    if p - u p < (u p * (t * ((N - 1) / (P - 1)))) % p then 1 else 0

abbrev GridZero (N P : ℕ) (u : ℕ → ℕ) : Prop :=
  ∀ t : ℕ, t < P - 1 → GridCount N P u t = 0

/- Only the shift at the largest prime is assumed here. -/
def GridDetect : Prop :=
  ∀ (N P : ℕ) (u : ℕ → ℕ),
    1 < N →
    P ∈ N.primeFactors →
    (∀ p : ℕ, p ∈ N.primeFactors → p ≤ P) →
    (P - 1) ∣ (N - 1) →
    GridUnits N u →
    (GridZero N P u ↔ GridWeak N)

def GridInverse : Prop :=
  ∀ N : ℕ, 1 < N → Squarefree N → ∃ u : ℕ → ℕ, GridUnits N u

/- Controls use the very same predicates as the two locks. -/

-- Prime case. Both sides of the equivalence hold.
example :
    1 < (3 : ℕ) ∧ 3 ∈ (3 : ℕ).primeFactors ∧
    (∀ p : ℕ, p ∈ (3 : ℕ).primeFactors → p ≤ 3) ∧
    (3 - 1 : ℕ) ∣ (3 - 1) ∧ GridUnits 3 (fun _ => 1) ∧
    GridZero 3 3 (fun _ => 1) ∧ GridWeak 3 := by decide +kernel

-- Composite case. All hypotheses hold. The step is 23 and t = 1
-- detects both 7 and 11. The weak rows fail.
example :
    1 < (231 : ℕ) ∧ 11 ∈ (231 : ℕ).primeFactors ∧
    (∀ p : ℕ, p ∈ (231 : ℕ).primeFactors → p ≤ 11) ∧
    (11 - 1 : ℕ) ∣ (231 - 1) ∧
    GridUnits 231 (fun p => if p = 7 then 3 else p - 1) ∧
    1 < (11 - 1 : ℕ) ∧
    GridCount 231 11 (fun p => if p = 7 then 3 else p - 1) 1 = 2 ∧
    ¬ GridWeak 231 := by decide +kernel

-- Choosing the smaller P = 2 loses the failing row at 3.
example :
    1 < (6 : ℕ) ∧ 2 ∈ (6 : ℕ).primeFactors ∧
    ¬ (∀ p : ℕ, p ∈ (6 : ℕ).primeFactors → p ≤ 2) ∧
    (2 - 1 : ℕ) ∣ (6 - 1) ∧ GridUnits 6 (fun p => p - 1) ∧
    GridZero 6 2 (fun p => p - 1) ∧ ¬ GridWeak 6 := by decide +kernel

-- With the maximum P = 3 but its shift missing, division rounds down.
-- At t = 1 the residue equals the threshold for p = 3.
example :
    1 < (6 : ℕ) ∧ 3 ∈ (6 : ℕ).primeFactors ∧
    (∀ p : ℕ, p ∈ (6 : ℕ).primeFactors → p ≤ 3) ∧
    ¬ (3 - 1 : ℕ) ∣ (6 - 1) ∧ GridUnits 6 (fun p => p - 1) ∧
    GridZero 6 3 (fun p => p - 1) ∧ ¬ GridWeak 6 := by decide +kernel

-- A squarefree composite admits the required inverses.
example : 1 < (6 : ℕ) ∧ Squarefree (6 : ℕ) ∧ GridUnits 6 (fun p => p - 1) := by
  decide +kernel

-- At a repeated prime the cofactor can have no inverse.
example : 1 < (9 : ℕ) ∧ ¬ Squarefree (9 : ℕ) ∧ ¬ ∃ u : ℕ → ℕ, GridUnits 9 u := by
  refine ⟨by decide, by decide +kernel, ?_⟩
  rintro ⟨u, hu⟩
  have h := (hu 3 (by decide +kernel)).2.2
  rw [show (9 : ℕ) / 3 = 3 by decide, Nat.mul_mod_left] at h
  exact Nat.zero_ne_one h
end AgohLock

/- AGOH-SOURCE -/
namespace Reflection

/-- A squarefree integer has simultaneous least positive cofactor inverses. -/
theorem GridInverse (N : ℕ) (hN : 1 < N) (hsq : Squarefree N) :
    ∃ u : ℕ → ℕ, ∀ p ∈ N.primeFactors,
      0 < u p ∧ u p < p ∧ (u p * (N / p)) % p = 1 := by
  refine Classical.axiomOfChoice (r := fun (p v : ℕ) =>
    p ∈ N.primeFactors → 0 < v ∧ v < p ∧ (v * (N / p)) % p = 1) ?_
  intro p
  by_cases hmem : p ∈ N.primeFactors
  · obtain ⟨hp, hd⟩ := (Nat.mem_primeFactors_of_ne_zero (by omega : N ≠ 0)).mp hmem
    have he : 0 < N / p := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos
    have hc : p.Coprime (N / p) :=
      Nat.coprime_of_squarefree_mul (by rwa [Nat.mul_div_cancel' hd])
    -- The CRT representative is the desired inverse times the cofactor.
    let w := Nat.chineseRemainder hc 1 0
    have hw : w.val < p * (N / p) :=
      Nat.chineseRemainder_lt_mul hc 1 0 hp.ne_zero he.ne'
    have hdiv := Nat.modEq_zero_iff_dvd.mp w.property.2
    let v := w.val / (N / p)
    have hinv : (v * (N / p)) % p = 1 := by
      unfold v
      rw [Nat.div_mul_cancel hdiv]
      exact Eq.trans w.property.1 (Nat.mod_eq_of_lt hp.one_lt)
    refine ⟨v, fun _ => ⟨?_, (Nat.div_lt_iff_lt_mul he).mpr hw, hinv⟩⟩
    exact Nat.pos_of_ne_zero fun hv => by simp [hv] at hinv
  · exact ⟨0, fun hp => False.elim (hmem hp)⟩

private theorem row_iff {N p u : ℕ} (hN : 1 < N) (hp : p.Prime) (hd : p ∣ N)
    (hu : u < p) (hinv : (u * (N / p)) % p = 1) :
    p ∣ N / p - 1 ↔ u = 1 := by
  have he : 1 ≤ N / p := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos
  have hi : u * (N / p) ≡ 1 [MOD p] := hinv.trans (Nat.mod_eq_of_lt hp.one_lt).symm
  rw [← Nat.modEq_iff_dvd' he]
  constructor
  · intro h
    have h1 := (h.mul_left u).trans hi
    rw [mul_one] at h1
    exact h1.eq_of_lt_of_lt hu hp.one_lt
  · rintro rfl
    rw [one_mul] at hi
    exact hi.symm

/-- A failed row hits residue p − 1 inside the half-open grid. -/
private theorem hit {N P p u : ℕ} (hN : 1 < N) (hP : 1 < P) (hp : p.Prime)
    (hd : p ∣ N) (hle : p ≤ P) (hs : P - 1 ∣ N - 1)
    (hinv : (u * (N / p)) % p = 1) (hbad : ¬p ∣ N / p - 1) :
    ∃ t : ℕ, t < P - 1 ∧ (u * (t * ((N - 1) / (P - 1)))) % p = p - 1 := by
  let t := ((P - 1) * (N / p)) % p
  have ht : t ≡ (P - 1) * (N / p) [MOD p] := Nat.mod_modEq _ _
  have htlt : t < p := Nat.mod_lt _ hp.pos
  refine ⟨t, ?_, ?_⟩
  · -- Only p = P could put the witness at the excluded endpoint.
    by_contra h
    have heq : t = P - 1 := by omega
    have hc : p.Coprime (P - 1) := hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have he : 1 ≤ N / p := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos
    apply hbad
    apply (Nat.modEq_iff_dvd' he).mp
    apply Nat.ModEq.cancel_left_of_coprime hc
    rw [heq] at ht
    rw [mul_one]
    exact ht
  · have hi : u * (N / p) ≡ 1 [MOD p] := hinv.trans (Nat.mod_eq_of_lt hp.one_lt).symm
    have hNp : N ≡ p [MOD p] := hd.modEq_zero_nat.trans Nat.modulus_modEq_zero.symm
    let s := (N - 1) / (P - 1)
    have hs' : (P - 1) * s = N - 1 := Nat.mul_div_cancel' hs
    have hr : u * (t * s) ≡ p - 1 [MOD p] := calc
      u * (t * s) ≡ u * (((P - 1) * (N / p)) * s) [MOD p] := (ht.mul_right s).mul_left u
      _ = u * (N / p) * ((P - 1) * s) := by ac_rfl
      _ = u * (N / p) * (N - 1) := by rw [hs']
      _ ≡ 1 * (N - 1) [MOD p] := hi.mul_right _
      _ = N - 1 := one_mul _
      _ ≡ p - 1 [MOD p] := hNp.sub_right hN.le hp.one_lt.le
    exact Eq.trans hr (Nat.mod_eq_of_lt (Nat.sub_lt hp.pos Nat.one_pos))

/-- All grid counts vanish exactly when every cofactor is one modulo its prime. -/
theorem GridDetect (N P : ℕ) (u : ℕ → ℕ) (hN : 1 < N) (hP : P ∈ N.primeFactors)
    (hmax : ∀ p ∈ N.primeFactors, p ≤ P) (hs : P - 1 ∣ N - 1)
    (hu : ∀ p ∈ N.primeFactors, 0 < u p ∧ u p < p ∧ (u p * (N / p)) % p = 1) :
    (∀ t : ℕ, t < P - 1 →
      (∑ p ∈ N.primeFactors,
        if p - u p < (u p * (t * ((N - 1) / (P - 1)))) % p then 1 else 0 : ℕ) = 0) ↔
      ∀ p ∈ N.primeFactors, p ∣ N / p - 1 := by
  constructor
  · intro hz p hm
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hm
    obtain ⟨hpos, hlt, hi⟩ := hu p hm
    by_contra hbad
    have hne := mt (row_iff hN hp hd hlt hi).mpr hbad
    obtain ⟨t, ht, hr⟩ := hit hN (Nat.prime_of_mem_primeFactors hP).one_lt hp hd
      (hmax p hm) hs hi hbad
    have hzero := Finset.sum_eq_zero_iff.mp (hz t ht) p hm
    rw [hr, if_pos (show p - u p < p - 1 by omega)] at hzero
    exact Nat.one_ne_zero hzero
  · intro hdvd t _
    apply Finset.sum_eq_zero
    intro p hm
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hm
    obtain ⟨_, hlt, hi⟩ := hu p hm
    have hu1 := (row_iff hN hp hd hlt hi).mp (hdvd p hm)
    apply if_neg
    rw [hu1]
    exact not_lt.mpr (Nat.le_pred_of_lt (Nat.mod_lt _ hp.pos))

end Reflection

/- AGOH-CHECK -/
theorem _root_.AgohLock.locked_GridDetect : _root_.AgohLock.GridDetect :=
  @_root_.Reflection.GridDetect
#print axioms _root_.AgohLock.locked_GridDetect
theorem _root_.AgohLock.locked_GridInverse : _root_.AgohLock.GridInverse :=
  @_root_.Reflection.GridInverse
#print axioms _root_.AgohLock.locked_GridInverse
