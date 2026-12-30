import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.Real.Cardinality
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Algebra.Rat

/- AGOH-LOCK: statements elaborated before any author declaration. -/
namespace AgohLock
set_option autoImplicit false
def transValue (B : ℝ) (D : Finset (Polynomial ℚ)) (n : ℕ) (z : ℝ) : Prop :=
  ∃ a : ℕ → Polynomial ℚ, (∀ i : ℕ, i < n → a i ∈ D) ∧
    z = ∑ i ∈ Finset.range n, (a i).eval₂ (algebraMap ℚ ℝ) B * B ^ i

def TranscendentalCarry : Prop :=
  ∀ B : ℝ, Transcendental ℚ B → ∀ D : Finset (Polynomial ℚ),
    ∃ C : Finset ℝ, ∀ (n m : ℕ) (P P' Q Q' : ℝ),
      transValue B D n P → transValue B D n P' →
      transValue B D m Q → transValue B D m Q' →
      B ^ m * P + Q = B ^ m * P' + Q' → P - P' ∈ C

/- Control predicates and tests. -/
def transTrial (B : ℝ) (D : Finset (Polynomial ℚ)) (C : Finset ℝ) : Prop :=
  ∀ (n m : ℕ) (P P' Q Q' : ℝ),
    transValue B D n P → transValue B D n P' →
    transValue B D m Q → transValue B D m Q' →
    B ^ m * P + Q = B ^ m * P' + Q' → P - P' ∈ C

example : TranscendentalCarry ↔
    (∀ B : ℝ, Transcendental ℚ B → ∀ D : Finset (Polynomial ℚ),
      ∃ C : Finset ℝ, transTrial B D C) := Iff.rfl

example (B : ℝ) (D : Finset (Polynomial ℚ)) (z : ℝ) : transValue B D 0 z ↔ z = 0 := by
  constructor
  · rintro ⟨a, _, rfl⟩
    simp
  · rintro rfl
    exact ⟨fun _ => 0, by simp, by simp⟩

theorem transZeroControl (B : ℝ) (D : Finset (Polynomial ℚ)) (h : 0 ∈ D) (n : ℕ) :
    transValue B D n 0 := by
  exact ⟨fun _ => 0, fun _ _ => h, by simp⟩

noncomputable def transControlDigits : Finset (Polynomial ℚ) :=
  {0, Polynomial.X, Polynomial.X ^ 2}

theorem transPositiveControl :
    ∃ B : ℝ, Transcendental ℚ B ∧ 1 < B ∧
      transValue B transControlDigits 1 B ∧ transValue B transControlDigits 1 0 ∧
      transValue B transControlDigits 2 0 ∧ transValue B transControlDigits 2 (B ^ 3) ∧
      B ^ 2 * B + 0 = B ^ 2 * 0 + B ^ 3 ∧
      ∀ C : Finset ℝ, transTrial B transControlDigits C → B ∈ C ∧ -B ∈ C := by
  have hsub : ¬ Set.Ioi (1 : ℝ) ⊆ {x : ℝ | IsAlgebraic ℚ x} := by
    intro hs
    have h := Cardinal.le_aleph0_iff_set_countable.mpr ((Algebraic.countable ℚ ℝ).mono hs)
    rw [Cardinal.mk_Ioi_real] at h
    exact Cardinal.aleph0_lt_continuum.not_ge h
  obtain ⟨B, hB, ht⟩ := Set.not_subset.mp hsub
  have hz : 0 ∈ transControlDigits := by simp [transControlDigits]
  have h1 := transZeroControl B transControlDigits hz 1
  have h2 := transZeroControl B transControlDigits hz 2
  have hp : transValue B transControlDigits 1 B := by
    exact ⟨fun _ => Polynomial.X, fun _ _ => by simp [transControlDigits], by simp⟩
  have hq : transValue B transControlDigits 2 (B ^ 3) := by
    refine ⟨fun i => if i = 0 then 0 else Polynomial.X ^ 2, ?_, ?_⟩
    · intro i _
      by_cases hi : i = 0 <;> simp [hi, transControlDigits]
    · simp [Finset.sum_range_succ, pow_succ]
  have heq : B ^ 2 * B + 0 = B ^ 2 * 0 + B ^ 3 := by simp [pow_succ]
  refine ⟨B, ht, hB, hp, h1, h2, hq, heq, ?_⟩
  intro C hc
  constructor
  · simpa using hc 1 2 B 0 0 (B ^ 3) hp h1 h2 hq heq
  · simpa using hc 1 2 0 B (B ^ 3) 0 h1 hp hq h2 heq.symm

theorem transNegativeControl :
    ¬ Transcendental ℚ (1 : ℝ) ∧ ¬ ∃ C : Finset ℝ, transTrial 1 {0, 1} C := by
  refine ⟨fun ht => ht isAlgebraic_one, ?_⟩
  rintro ⟨C, hc⟩
  have hn : ∀ n : ℕ, (n : ℝ) ∈ C := by
    intro n
    have hzero := transZeroControl 1 {0, 1} (by simp) n
    have hone : transValue 1 {0, 1} n (n : ℝ) :=
      ⟨fun _ => 1, fun _ _ => by simp, by simp⟩
    simpa using hc n n (n : ℝ) 0 0 (n : ℝ) hone hzero hzero hone (by simp)
  apply Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))
  apply C.finite_toSet.subset
  rintro _ ⟨n, rfl⟩
  exact hn n
end AgohLock

/- AGOH-SOURCE -/
open Polynomial

/- Exact carries for digits obtained by evaluating rational polynomials. -/
namespace TransCarry

noncomputable def word (a : ℕ → ℚ[X]) (n : ℕ) : ℚ[X] :=
  ∑ i ∈ Finset.range n, a i * X ^ i

theorem finiteSums {R : Type} [AddCommMonoid R] (s : Finset ℕ)
    (A : ℕ → Finset R) :
    ∃ F : Finset R, ∀ f : ℕ → R, (∀ i ∈ s, f i ∈ A i) →
      (∑ i ∈ s, f i) ∈ F := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨{0}, fun f _ => by simp⟩
  | @insert i s hi ih =>
    obtain ⟨F, hF⟩ := ih
    refine ⟨((A i) ×ˢ F).image (fun p => p.1 + p.2), ?_⟩
    intro f hf
    rw [Finset.sum_insert hi]
    exact Finset.mem_image.mpr ⟨(f i, ∑ j ∈ s, f j),
      Finset.mem_product.mpr ⟨hf i (by simp), hF f (fun j hj =>
        hf j (Finset.mem_insert_of_mem hj))⟩, rfl⟩

theorem low (D : Finset ℚ[X]) (k : ℕ) :
    ∃ F : Finset ℚ, ∀ (a : ℕ → ℚ[X]) (n : ℕ),
      (∀ i < n, a i ∈ D) → (word a n).coeff k ∈ F := by
  classical
  let A := fun i : ℕ => insert (0 : ℚ) (D.image fun p => (p * X ^ i).coeff k)
  obtain ⟨F, hF⟩ := finiteSums (Finset.range (k+1)) A
  refine ⟨F, ?_⟩
  intro a n ha
  let f : ℕ → ℚ := fun i => if i < n then (a i * X ^ i).coeff k else 0
  have hf : ∀ i ∈ Finset.range (k+1), f i ∈ A i := by
    intro i _
    dsimp [f, A]
    split
    · next h =>
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a i, ha i h, rfl⟩)
    · simp
  have hz : ∀ i : ℕ, k < i → f i = 0 := by
    intro i hi
    simp [f, coeff_mul_X_pow', Nat.not_le_of_lt hi]
  have hbase : (word a n).coeff k = ∑ i ∈ Finset.range n, f i := by
    rw [word, finset_sum_coeff]
    exact Finset.sum_congr rfl fun i hi => (if_pos (Finset.mem_range.mp hi)).symm
  rw [hbase]
  have e : ∑ i ∈ Finset.range n, f i = ∑ i ∈ Finset.range (k+1), f i := by
    rcases le_total n (k+1) with h | h
    · apply Finset.sum_subset (Finset.range_mono h)
      intro i _ hi
      exact if_neg (fun hin => hi (Finset.mem_range.mpr hin))
    · symm
      apply Finset.sum_subset (Finset.range_mono h)
      intro i _ hi
      exact hz i (Nat.lt_of_succ_le (Nat.le_of_not_gt (mt Finset.mem_range.mpr hi)))
  rw [e]
  exact hF f hf

theorem high {D : Finset ℚ[X]} {a : ℕ → ℚ[X]} {m j : ℕ}
    (ha : ∀ i < m, a i ∈ D) (hj : D.sup natDegree < j) :
    (word a m).coeff (j + m) = 0 := by
  rw [word, finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  have him := Finset.mem_range.mp hi
  have hd : (a i).natDegree ≤ D.sup natDegree := Finset.le_sup (ha i him)
  rw [coeff_mul_X_pow', if_pos (by omega)]
  apply coeff_eq_zero_of_natDegree_lt
  omega

theorem evaluate (B : ℝ) (a : ℕ → ℚ[X]) (n : ℕ) :
    aeval B (word a n) =
      ∑ i ∈ Finset.range n, (a i).eval₂ (algebraMap ℚ ℝ) B * B ^ i := by
  simp only [word, map_sum, map_mul, map_pow, aeval_X]
  simp only [aeval_def]


def value (B : ℝ) (D : Finset ℚ[X]) (n : ℕ) (z : ℝ) : Prop :=
  ∃ a : ℕ → ℚ[X], (∀ i < n, a i ∈ D) ∧
    z = ∑ i ∈ Finset.range n, (a i).eval₂ (algebraMap ℚ ℝ) B * B ^ i

theorem finiteCarry (B : ℝ) (hB : Transcendental ℚ B) (D : Finset ℚ[X]) :
    ∃ C : Finset ℝ, ∀ (n m : ℕ) (P P' Q Q' : ℝ),
      value B D n P → value B D n P' → value B D m Q → value B D m Q' →
      B^m * P + Q = B^m * P' + Q' → P - P' ∈ C := by
  classical
  choose A hA using low D
  let k := D.sup natDegree
  let L : ℕ → Finset ℝ := fun i =>
    ((A i) ×ˢ (A i)).image (fun p => (p.1 - p.2) • B ^ i)
  obtain ⟨F, hF⟩ := finiteSums (Finset.range (k+1)) L
  refine ⟨F, ?_⟩
  rintro n m P P' Q Q' ⟨a, ha, rfl⟩ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩ ⟨e, he, rfl⟩ h
  rw [← evaluate, ← evaluate, ← evaluate, ← evaluate] at h
  rw [← evaluate, ← evaluate, ← map_sub]
  have hp : X ^ m * word a n + word d m = X ^ m * word c n + word e m := by
    apply transcendental_iff_injective.mp hB
    simpa only [map_add, map_mul, map_pow, aeval_X] using h
  have hdeg : (word a n - word c n).natDegree ≤ k := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    have eq := congrArg (fun p : ℚ[X] => p.coeff (j + m)) hp
    simp only [coeff_add, coeff_X_pow_mul, high hd hj, high he hj, add_zero] at eq
    exact (coeff_sub _ _ _).trans (sub_eq_zero.mpr eq)
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  apply hF
  intro i _
  rw [coeff_sub]
  exact Finset.mem_image.mpr ⟨(_, _),
    Finset.mem_product.mpr ⟨hA i a n ha, hA i c n hc⟩, rfl⟩

end TransCarry

/- AGOH-CHECK -/
theorem _root_.AgohLock.locked_TranscendentalCarry : _root_.AgohLock.TranscendentalCarry :=
  @_root_.TransCarry.finiteCarry
#print axioms _root_.AgohLock.locked_TranscendentalCarry
