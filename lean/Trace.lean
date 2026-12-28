import Mathlib.Data.Nat.Squarefree
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith

/- AGOH-LOCK: statements elaborated before any author declaration. -/
namespace AgohLock
set_option autoImplicit false
/- The basis is indexed by all prime factors. The column condition places
   the image in the kernel of the coordinate sum. The row modulus is
   computed in ℕ, then cast to ℤ before taking any differences. -/
abbrev TraceIndex (N : ℕ) := ↥(N.primeFactors)

abbrev TraceColumnZero (N : ℕ) (A : Matrix (TraceIndex N) (TraceIndex N) ℤ) : Prop :=
  ∀ j : TraceIndex N, (∑ i : TraceIndex N, A i j) = 0

abbrev TraceRow (N : ℕ) (A : Matrix (TraceIndex N) (TraceIndex N) ℤ) : Prop :=
  ∀ i j : TraceIndex N,
    ((N / i.val : ℕ) : ℤ) ∣ A i j - (if i = j then (i.val : ℤ) else 0)

def TraceGap : Prop :=
  ∀ N : ℕ, Squarefree N → 3 ≤ N.primeFactors.card →
    ∀ A : Matrix (TraceIndex N) (TraceIndex N) ℤ,
      TraceColumnZero N A → TraceRow N A →
        ((N : ℤ) ∣ A.trace - ∑ p ∈ N.primeFactors, (p : ℤ)) ∧
          N.primeFactors.card < A.trace.natAbs

def TraceNoPeriod : Prop :=
  ∀ N : ℕ, Squarefree N → 3 ≤ N.primeFactors.card →
    ∀ A : Matrix (TraceIndex N) (TraceIndex N) ℤ,
      TraceColumnZero N A → TraceRow N A →
        ∀ t : ℕ, 0 < t → A ^ (t + 1) ≠ A

/- The matrix may have a kernel. The exponent condition fixes its image. -/
def LinearTracePeriod : Prop :=
  ∀ n : ℕ, ∀ A : Matrix (Fin n) (Fin n) ℤ, ∀ t : ℕ,
    0 < t → A ^ (t + 1) = A → A.trace.natAbs ≤ n

/- At the three-prime threshold the trace can be negative. Here the
   diagonal is (-28,3,5), and the signed difference from the prime
   sum is -30. This matrix need not be invertible on its image. -/
def TraceThirty : Matrix (TraceIndex 30) (TraceIndex 30) ℤ :=
  Matrix.of fun i j =>
    if i.val = 2 then (if j.val = 2 then -28 else -15)
    else if i.val = 3 then (if j.val = 3 then 3 else 10)
    else if j.val = 2 then 18 else if j.val = 3 then 12 else 5

example :
    Squarefree (30 : ℕ) ∧ 3 ≤ (30 : ℕ).primeFactors.card ∧
    TraceColumnZero 30 TraceThirty ∧ TraceRow 30 TraceThirty ∧
    TraceThirty.trace = -20 ∧
    TraceThirty.trace - (∑ p ∈ (30 : ℕ).primeFactors, (p : ℤ)) = -30 ∧
    (30 : ℤ) ∣ TraceThirty.trace - (∑ p ∈ (30 : ℕ).primeFactors, (p : ℤ)) ∧
    (30 : ℕ).primeFactors.card < TraceThirty.trace.natAbs ∧
    TraceThirty ^ (1 + 1 : ℕ) ≠ TraceThirty := by
  decide +kernel

/- At two primes the same row and column requirements admit period two
   and the absolute trace is smaller than the number of primes. -/
def TraceSix : Matrix (TraceIndex 6) (TraceIndex 6) ℤ :=
  Matrix.of fun i j => if i.val = 2 then (j.val : ℤ) else -(j.val : ℤ)

example :
    Squarefree (6 : ℕ) ∧ (6 : ℕ).primeFactors.card = 2 ∧
    TraceColumnZero 6 TraceSix ∧ TraceRow 6 TraceSix ∧
    TraceSix.trace = -1 ∧ ¬ (6 : ℕ).primeFactors.card < TraceSix.trace.natAbs ∧
    TraceSix ^ (2 + 1 : ℕ) = TraceSix := by
  decide +kernel

/- Dropping the column condition leaves a trace of -2, outside the
   required congruence class modulo 30. -/
def TraceBadColumns : Matrix (TraceIndex 30) (TraceIndex 30) ℤ :=
  Matrix.diagonal fun i => if i.val = 5 then -7 else (i.val : ℤ)

example :
    TraceRow 30 TraceBadColumns ∧ ¬ TraceColumnZero 30 TraceBadColumns ∧
    TraceBadColumns.trace = -2 ∧
    ¬ (30 : ℤ) ∣ TraceBadColumns.trace - (∑ p ∈ (30 : ℕ).primeFactors, (p : ℤ)) ∧
    ¬ (30 : ℕ).primeFactors.card < TraceBadColumns.trace.natAbs := by
  decide +kernel

/- The zero matrix preserves the column condition and has period one,
   but the diagonal residues fail. -/
example :
    TraceColumnZero 30 0 ∧ ¬ TraceRow 30 0 ∧
    (0 : Matrix (TraceIndex 30) (TraceIndex 30) ℤ) ^ (1 + 1 : ℕ) = 0 := by
  decide +kernel

/- The generic bound can be sharp at a negative trace. Allowing t = 0
   would include [2], for which the dimension bound fails. -/
example :
    let A : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ => -1
    let B : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ => 2
    (0 : ℕ) < 2 ∧ A ^ (2 + 1 : ℕ) = A ∧ A.trace.natAbs = 1 ∧
    B ^ (0 + 1 : ℕ) = B ∧ ¬ B.trace.natAbs ≤ 1 := by
  decide +kernel
end AgohLock

/- AGOH-SOURCE -/
/- Agoh–Giuga • full support. Reused sources are identified at their boundaries. -/
-- File 2026-12-28-resume/lean/Topology/Period.lean

namespace AgTrace
open Matrix Polynomial

theorem unit_or_zero {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (t : ℕ) (ht : 0 < t) (hf : A^(t+1) = A) {z : ℂ} (hz : z ∈ A.charpoly.roots) :
    ‖z‖ ≤ 1 := by
  have hroot := (Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hz
  rw [Polynomial.IsRoot, eval_charpoly] at hroot
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hroot
  have heig : A *ᵥ v = z • v := by
    rw [sub_mulVec, sub_eq_zero, Matrix.scalar_apply, ← smul_one_eq_diagonal,
      smul_mulVec, one_mulVec] at he
    exact he.symm
  have hpow (n : ℕ) : (A^n) *ᵥ v = z^n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,← mulVec_mulVec,heig,mulVec_smul,ih,smul_smul,pow_succ',mul_comm]
  have ha := hpow (t+1)
  rw [hf,heig] at ha
  have h : z^(t+1) = z := smul_left_injective ℂ hv ha.symm
  by_cases h0 : z = 0
  · simp [h0]
  have hu : z^t = 1 := mul_right_cancel₀ h0 (by rwa [one_mul,← pow_succ])
  exact ((pow_left_inj₀ (norm_nonneg z) zero_le_one ht.ne').mp
    (by rw [← norm_pow,hu,norm_one,one_pow])).le

theorem trace_bound {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
    (t : ℕ) (ht : 0 < t) (hf : A^(t+1) = A) :
    A.trace.natAbs ≤ Fintype.card ι := by
  let f := Int.castRingHom ℂ
  let B := f.mapMatrix A
  have hb : B^(t+1) = B := by
    unfold B
    rw [← map_pow,hf]
  have htrace : (A.trace : ℂ) = B.trace := AddMonoidHom.map_trace f A
  have hsize : B.charpoly.roots.card ≤ Fintype.card ι :=
    B.charpoly.card_roots'.trans (by rw [charpoly_natDegree_eq_dim])
  have hsum : ‖B.trace‖ ≤ (Fintype.card ι : ℝ) := by
    rw [Matrix.trace_eq_sum_roots_charpoly]
    refine (norm_multiset_sum_le _).trans ?_
    have he := Multiset.sum_le_card_nsmul
      (B.charpoly.roots.map (fun z => ‖z‖)) 1 (by
        intro v hv
        obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hv
        exact unit_or_zero B t ht hb hz)
    rw [Multiset.card_map,nsmul_eq_mul,mul_one] at he
    exact he.trans (by exact_mod_cast hsize)
  have hs : (A.trace.natAbs : ℝ) ≤ (Fintype.card ι : ℝ) := by
    rw [Nat.cast_natAbs,Int.cast_abs,← Complex.norm_intCast,htrace]
    exact hsum
  exact_mod_cast hs

theorem linearPeriod (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (t : ℕ) (ht : 0 < t) (hf : A^(t+1) = A) : A.trace.natAbs ≤ n := by
  simpa using trace_bound A t ht hf

end AgTrace

-- File 2026-12-28-resume/lean/Topology/Trace.lean

namespace AgTrace
open Matrix Finset

theorem large_prod {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) (hk : 2 ≤ S.card) :
    2 * (S.card + 1) ≤ ∏ p ∈ S, p := by
  have hex : ∃ p ∈ S, 3 ≤ p := by
    by_contra! h
    have hsub : S ⊆ {2} := by
      intro p hp
      rw [mem_singleton]
      have := h p hp
      have := (hs p hp).two_le
      omega
    have := card_le_card hsub
    rw [card_singleton] at this
    omega
  obtain ⟨p,hp,hle⟩ := hex
  have hcard := card_erase_of_mem hp
  have hw : 2^(S.erase p).card ≤ ∏ i ∈ S.erase p, i := by
    rw [← prod_const]
    exact prod_le_prod' fun i hi => (hs i (mem_of_mem_erase hi)).two_le
  rw [← prod_erase_mul S _ hp]
  have hpow := Nat.lt_two_pow_self (n := (S.erase p).card)
  refine le_trans ?_ (Nat.mul_le_mul hw hle)
  omega

theorem range_sum {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) (hk : 3 ≤ S.card) :
    S.card < ∑ p ∈ S, p ∧ (∑ p ∈ S, p) + S.card < ∏ p ∈ S, p := by
  let x := S.max' (card_pos.mp (show 0 < S.card by omega))
  have hx : x ∈ S := max'_mem S _
  have hlo : S.card * 2 ≤ ∑ p ∈ S, p := by
    simpa only [sum_const,smul_eq_mul] using
      (sum_le_sum (s := S) (f := fun _ => 2) (g := id) fun p hp => (hs p hp).two_le)
  have hhi : (∑ p ∈ S, p) ≤ S.card * x := by
    simpa only [smul_eq_mul] using
      (sum_le_card_nsmul S (fun p => p) x fun p hp => le_max' S p hp)
  have hx2 := (hs x hx).two_le
  have herase := card_erase_of_mem hx
  have hp := large_prod (S := S.erase x) (fun p h => hs p (mem_of_mem_erase h)) (by omega)
  rw [show (S.erase x).card + 1 = S.card by omega] at hp
  refine ⟨by omega,?_⟩
  rw [← prod_erase_mul S _ hx]
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right x hp)
  nlinarith

abbrev Idx (N : ℕ) := ↥N.primeFactors
def Balanced (N : ℕ) (A : Matrix (Idx N) (Idx N) ℤ) :=
  ∀ j : Idx N, (∑ i : Idx N, A i j) = 0
def Rows (N : ℕ) (A : Matrix (Idx N) (Idx N) ℤ) :=
  ∀ i j : Idx N, ((N / i.val : ℕ) : ℤ) ∣ A i j - if i = j then (i.val : ℤ) else 0

theorem diagonal {N : ℕ} (hn : Squarefree N) {A : Matrix (Idx N) (Idx N) ℤ}
    (hc : Balanced N A) (hr : Rows N A) (j : Idx N) :
    (N : ℤ) ∣ A j j - (j.val : ℤ) := by
  have hp := Nat.prime_of_mem_primeFactors j.property
  have hd := Nat.dvd_of_mem_primeFactors j.property
  have hoff (i : Idx N) (hi : i ≠ j) : (j.val : ℤ) ∣ A i j := by
    have hip := Nat.prime_of_mem_primeFactors i.property
    have hin := Nat.dvd_of_mem_primeFactors i.property
    have hcop := hip.coprime_iff_not_dvd.mpr
      (fun h => hi (Subtype.ext ((Nat.prime_dvd_prime_iff_eq hip hp).mp h)))
    have hdi := (Nat.dvd_div_iff_mul_dvd hin).mpr (hcop.mul_dvd_of_dvd_of_dvd hin hd)
    exact dvd_trans (Int.ofNat_dvd.mpr hdi) (by simpa [hi] using hr i j)
  have hmod : (j.val : ℤ) ∣ A j j := by
    have hz := hc j
    rw [← sum_erase_add _ _ (mem_univ j)] at hz
    have hs : (j.val : ℤ) ∣ ∑ i ∈ (univ : Finset (Idx N)).erase j, A i j :=
      dvd_sum fun i h => hoff i (ne_of_mem_erase h)
    exact (dvd_add_right hs).mp (by rw [hz];exact dvd_zero _)
  have he := Nat.mul_div_cancel' hd
  have hco := Nat.coprime_of_squarefree_mul (show Squarefree (j.val*(N/j.val)) from he.symm ▸ hn)
  have hd1 : (j.val : ℤ) ∣ A j j - (j.val : ℤ) := dvd_sub hmod dvd_rfl
  have hd2 : ((N/j.val : ℕ) : ℤ) ∣ A j j - (j.val : ℤ) := by simpa using hr j j
  rw [Int.natCast_dvd]
  have hfin := hco.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hd1) (Int.natCast_dvd.mp hd2)
  rw [he] at hfin
  exact hfin

end AgTrace

namespace AgTrace
open Matrix Finset

theorem traceGap (N : ℕ) (hn : Squarefree N) (hk : 3 ≤ N.primeFactors.card)
    (A : Matrix (Idx N) (Idx N) ℤ) (hc : Balanced N A) (hr : Rows N A) :
    ((N : ℤ) ∣ A.trace - ∑ p ∈ N.primeFactors, (p : ℤ)) ∧
    N.primeFactors.card < A.trace.natAbs := by
  have hd : (N : ℤ) ∣ A.trace - ∑ p ∈ N.primeFactors, (p : ℤ) := by
    rw [← sum_coe_sort N.primeFactors (fun p => (p:ℤ))]
    unfold Matrix.trace
    rw [← sum_sub_distrib]
    exact dvd_sum (fun i _ => diagonal hn hc hr i)
  refine ⟨hd,?_⟩
  obtain ⟨hlo,hhi⟩ := range_sum
    (fun p hp => Nat.prime_of_mem_primeFactors hp) hk
  rw [Nat.prod_primeFactors_of_squarefree hn] at hhi
  have e : (∑ p ∈ N.primeFactors, (p : ℤ)) =
      ((∑ p ∈ N.primeFactors, p : ℕ) : ℤ) := by simp
  rw [e, Int.natCast_dvd] at hd
  by_contra! ht
  have hpos : 0 < (A.trace - ((∑ p ∈ N.primeFactors, p : ℕ) : ℤ)).natAbs := by omega
  have := Nat.le_of_dvd hpos hd
  omega

theorem noPeriod (N : ℕ) (hn : Squarefree N) (hk : 3 ≤ N.primeFactors.card)
    (A : Matrix (Idx N) (Idx N) ℤ) (hc : Balanced N A) (hr : Rows N A)
    (t : ℕ) (ht : 0 < t) : A^(t+1) ≠ A := by
  intro he
  have hle := trace_bound A t ht he
  have hcard : Fintype.card (Idx N) = N.primeFactors.card := Fintype.card_coe _
  rw [hcard] at hle
  exact (not_lt_of_ge hle) (traceGap N hn hk A hc hr).2

end AgTrace

/- AGOH-CHECK -/
theorem _root_.AgohLock.locked_TraceGap : _root_.AgohLock.TraceGap :=
  @_root_.AgTrace.traceGap
#print axioms _root_.AgohLock.locked_TraceGap
theorem _root_.AgohLock.locked_TraceNoPeriod : _root_.AgohLock.TraceNoPeriod :=
  @_root_.AgTrace.noPeriod
#print axioms _root_.AgohLock.locked_TraceNoPeriod
theorem _root_.AgohLock.locked_LinearTracePeriod : _root_.AgohLock.LinearTracePeriod :=
  @_root_.AgTrace.linearPeriod
#print axioms _root_.AgohLock.locked_LinearTracePeriod
