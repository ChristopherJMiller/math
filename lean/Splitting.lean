import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/- AGOH-LOCK: statements elaborated before any author declaration. -/
namespace AgohLock
set_option autoImplicit false
/-- Realizability of one row of an exact label. The coefficient at position
    zero is the final (least significant) digit of the row. -/
def splitValue.{v} {K : Type v} [Field K] (B : K) (D : Finset K)
    (n : ℕ) (z : K) : Prop :=
  ∃ a : ℕ → K, (∀ j : ℕ, j < n → a j ∈ D) ∧
    z = ∑ j ∈ Finset.range n, B ^ j * a j

/-- M0035, Lemma 5. The prefix lengths are unrestricted. All constants
    precede the lengths, the total labels and the indexed family of pairs. -/
def ExactArithmeticSplit.{u,v,w} : Prop :=
  ∀ (J : Type u) [Fintype J] (K : J → Type v)
    [∀ i : J, Field (K i)] [∀ i : J, NumberField (K i)]
    (B : ∀ i : J, K i) (D : ∀ i : J, Finset (K i)),
    (∀ i : J, B i ≠ 0) →
    ∃ C d : ℕ, 0 < C ∧
      ∀ (h m : J → ℕ) (L : ℕ) (z : ∀ i : J, K i)
        (I : Type w) [Fintype I] (P Q : I → ∀ i : J, K i),
        (∀ i : J, m i ≤ L) →
        (∀ (u : I) (i : J), splitValue (B i) (D i) (h i) (P u i)) →
        (∀ (u : I) (i : J), splitValue (B i) (D i) (m i) (Q u i)) →
        (∀ (u : I) (i : J), B i ^ (m i) * P u i + Q u i = z i) →
        Function.Injective (fun u : I => (P u, Q u)) →
        Fintype.card I ≤ C * (L + 1)^d

/- A complete one-row control. At B = 1 over the rationals, row digits 0
   and 1 produce exactly the integer interval from zero to the length. -/
def splitTrial (limit : ℕ → ℕ → Prop) (C d : ℕ) : Prop :=
  ∀ (h m : Unit → ℕ) (L : ℕ) (z : Unit → ℚ)
    (I : Type) [Fintype I] (P Q : I → Unit → ℚ),
    (∀ i : Unit, limit (m i) L) →
    (∀ (u : I) (i : Unit), splitValue (1 : ℚ) {0, 1} (h i) (P u i)) →
    (∀ (u : I) (i : Unit), splitValue (1 : ℚ) {0, 1} (m i) (Q u i)) →
    (∀ (u : I) (i : Unit), (1 : ℚ) ^ (m i) * P u i + Q u i = z i) →
    Function.Injective (fun u : I => (P u, Q u)) →
    Fintype.card I ≤ C * (L + 1)^d

/-- A type check that the control is a special case of the actual lock. -/
example (claim : ExactArithmeticSplit.{0,0,0}) :
    ∃ C d : ℕ, 0 < C ∧ splitTrial Nat.le C d :=
  claim Unit (fun _ => ℚ) (fun _ => 1) (fun _ => {0, 1}) (fun _ => one_ne_zero)

theorem splitCountOnes (n : ℕ) (z : ℚ) (hz : splitValue (1 : ℚ) {0, 1} n z) :
    ∃ t : Fin (n+1), z = (t.val : ℚ) := by
  obtain ⟨a, ha, rfl⟩ := hz
  let S := (Finset.range n).filter (fun j => a j = 1)
  have hs : S.card ≤ n := by
    exact (Finset.card_filter_le (Finset.range n) _).trans_eq (Finset.card_range n)
  refine ⟨⟨S.card, Nat.lt_succ_of_le hs⟩, ?_⟩
  change ∑ j ∈ Finset.range n, (1 : ℚ) ^ j * a j = (S.card : ℚ)
  calc
    _ = ∑ j ∈ S, (1 : ℚ) := by
      unfold S
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j hj
      have h01 : a j = 0 ∨ a j = 1 := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using
          ha j (Finset.mem_range.mp hj)
      rcases h01 with h | h <;> simp [h]
    _ = _ := by simp

theorem splitMakeOnes (n t : ℕ) (ht : t ≤ n) :
    splitValue (1 : ℚ) {0, 1} n (t : ℚ) := by
  refine ⟨fun j => if j < t then 1 else 0, ?_, ?_⟩
  · intro j _
    by_cases hj : j < t <;> simp [hj]
  · have he : (Finset.range n).filter (fun j => j < t) = Finset.range t := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h ht, h⟩⟩
    simp only [one_pow, one_mul]
    rw [← Finset.sum_filter (fun j => j < t) (fun _ => (1 : ℚ)), he]
    simp

/-- The uniform bound C = d = 1 holds at every prefix and suffix length. -/
theorem splitTrialHolds : splitTrial Nat.le 1 1 := by
  intro h m L z I inst P Q hm _ hQ htotal hinj
  have hall (u : I) : ∃ t : Fin (m () + 1), Q u () = (t.val : ℚ) :=
    splitCountOnes (m ()) (Q u ()) (hQ u ())
  let g : I → Fin (m () + 1) := fun u => Classical.choose (hall u)
  have hg (u : I) : Q u () = ((g u).val : ℚ) := Classical.choose_spec (hall u)
  have hg_inj : Function.Injective g := by
    intro u v huv
    have hq : Q u = Q v := by
      funext i
      cases i
      rw [hg u, hg v, huv]
    have hp : P u = P v := by
      funext i
      have hh := (htotal u i).trans (htotal v i).symm
      rw [hq, one_pow, one_mul, one_mul] at hh
      exact add_right_cancel hh
    apply hinj
    exact Prod.ext hp hq
  have hcard := Fintype.card_le_of_injective g hg_inj
  rw [Fintype.card_fin] at hcard
  rw [pow_one, one_mul]
  exact hcard.trans (Nat.add_le_add_right (hm ()) 1)

/-- Every t from 0 through n gives a different pair (t, n-t) at total n. -/
theorem splitTrialNecessary (limit : ℕ → ℕ → Prop) (C d n L : ℕ)
    (trial : splitTrial limit C d) (hn : limit n L) : n+1 ≤ C * (L+1)^d := by
  let P : Fin (n+1) → Unit → ℚ := fun t _ => (t.val : ℚ)
  let Q : Fin (n+1) → Unit → ℚ := fun t _ => ((n - t.val : ℕ) : ℚ)
  have htotal (t : Fin (n+1)) (i : Unit) : (1 : ℚ)^n * P t i + Q t i = (n : ℚ) := by
    simp only [one_pow, one_mul, P, Q, ← Nat.cast_add, Nat.add_sub_of_le
      (Nat.le_of_lt_succ t.isLt)]
  have hinj : Function.Injective (fun u => (P u, Q u)) := by
    intro u v huv
    have hval : (u.val : ℚ) = (v.val : ℚ) :=
      congrArg (fun z : (Unit → ℚ) × (Unit → ℚ) => z.1 ()) huv
    exact Fin.ext (Nat.cast_inj.mp hval)
  have hc := trial (fun _ => n) (fun _ => n) L (fun _ => (n : ℚ)) (Fin (n+1)) P Q
    (fun _ => hn)
    (fun u _ => splitMakeOnes n u.val (Nat.le_of_lt_succ u.isLt))
    (fun u _ => splitMakeOnes n (n - u.val) (Nat.sub_le n u.val)) htotal hinj
  rwa [Fintype.card_fin] at hc

/-- Satisfiability and sharpness of the linear suffix bound for this row. -/
example : (1 : ℚ) ≠ 0 ∧ 0 < (1 : ℕ) ∧ splitTrial Nat.le 1 1 ∧
    ∀ n : ℕ, n+1 ≤ 1 * (n+1)^1 :=
  ⟨one_ne_zero, Nat.zero_lt_one, splitTrialHolds, fun n =>
    splitTrialNecessary Nat.le 1 1 n n splitTrialHolds (le_refl n)⟩

/-- Without the suffix bound no choice of C and d works even for this row. -/
example : (1 : ℚ) ≠ 0 ∧ ¬ (∃ C d : ℕ, 0 < C ∧ splitTrial (fun _ _ => True) C d) := by
  refine ⟨one_ne_zero, ?_⟩
  rintro ⟨C, d, _, h⟩
  have hbad := splitTrialNecessary (fun _ _ => True) C d C 0 h trivial
  rw [Nat.zero_add, one_pow, mul_one] at hbad
  exact Nat.not_succ_le_self C hbad

/- A carry in radix two. Both (0,2) and (1,0) have the same total 2. -/
def splitCarryP (u : Bool) (_i : Unit) : ℚ := if u then 1 else 0

def splitCarryQ (u : Bool) (_i : Unit) : ℚ := if u then 0 else 2

theorem splitOneDigit (B : ℚ) (D : Finset ℚ) (x : ℚ) (hx : x ∈ D) :
    splitValue B D 1 x := by
  refine ⟨fun _ => x, fun _ _ => hx, ?_⟩
  simp

example :
    (2 : ℚ) ≠ 0 ∧
    (∀ u : Bool, ∀ i : Unit, splitValue (2 : ℚ) {0, 1, 2} 1 (splitCarryP u i)) ∧
    (∀ u : Bool, ∀ i : Unit, splitValue (2 : ℚ) {0, 1, 2} 1 (splitCarryQ u i)) ∧
    (∀ u : Bool, ∀ i : Unit, (2 : ℚ)^(1 : ℕ) * splitCarryP u i + splitCarryQ u i = 2) ∧
    Function.Injective (fun u : Bool => (splitCarryP u, splitCarryQ u)) ∧
    Fintype.card Bool = 2 := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, Fintype.card_bool⟩
  · intro u i
    apply splitOneDigit
    cases u <;> simp [splitCarryP]
  · intro u i
    apply splitOneDigit
    cases u <;> simp [splitCarryQ]
  · intro u i
    cases u <;> norm_num [splitCarryP, splitCarryQ]
  · intro u v huv
    have hp : splitCarryP u () = splitCarryP v () :=
      congrArg (fun z : (Unit → ℚ) × (Unit → ℚ) => z.1 ()) huv
    cases u <;> cases v <;> simp_all [splitCarryP]
end AgohLock

/- AGOH-SOURCE -/
set_option autoImplicit false
noncomputable section
open scoped Classical NumberField
open NumberField Finset
namespace ArithmeticSplitting

universe u v w
variable {K : Type u} [Field K] [NumberField K]


/-- One coordinate row of a prefix in radix B, in least-significant-first order. -/
def digits (B : K) (D : Finset K) (n : ℕ) (z : K) : Prop :=
  ∃ a : ℕ → K, (∀ j : ℕ, j < n → a j ∈ D) ∧
    z = ∑ j ∈ Finset.range n, B ^ j * a j

lemma fin_nonneg (v : FinitePlace K) (a : K) : 0 ≤ v a := by
  rw [← FinitePlace.norm_embedding_eq]
  exact norm_nonneg _

lemma fin_int (v : FinitePlace K) (x : 𝓞 K) : v (x : K) ≤ 1 := by
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
  exact FinitePlace.norm_le_one _ x

lemma fin_mul {a b : K} (v : FinitePlace K) (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v (a*b) ≤ 1 := by
  rw [map_mul]
  exact (mul_le_mul ha hb (fin_nonneg v b) zero_le_one).trans (by simp)

/-- A common denominator for the whole finite digit alphabet. -/
theorem clear_rows (D : Finset K) :
    ∃ c : K, c ≠ 0 ∧ (∀ v : FinitePlace K, v c ≤ 1) ∧
      ∀ a ∈ D, ∀ v : FinitePlace K, v (c*a) ≤ 1 := by
  induction D using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp, by simp⟩
  | @insert d D _ ih =>
    obtain ⟨c, hc, hc', hd⟩ := ih
    obtain ⟨p, q, hq, he⟩ := IsFractionRing.div_surjective (A := 𝓞 K) d
    have hn : (q : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (nonZeroDivisors.ne_zero hq)
    have hqd : (q : K)*d = (p : K) := by
      rw [← he]
      exact mul_div_cancel₀ _ hn
    refine ⟨c*(q : K), mul_ne_zero hc hn, fun v => fin_mul v (hc' v) (fin_int v q), ?_⟩
    intro a ha v
    rcases mem_insert.mp ha with rfl | ha
    · rw [mul_assoc, hqd]
      exact fin_mul v (hc' v) (fin_int v p)
    · rw [mul_right_comm]
      exact fin_mul v (hd a ha v) (fin_int v q)

/-- Product formula separation in at least one complex embedding. -/
theorem separation {a : K} (ha : a ≠ 0) (hav : ∀ v : FinitePlace K, v a ≤ 1) :
    ∃ w : InfinitePlace K, 1 ≤ ‖w.embedding a‖ := by
  by_contra hh
  have hlt (w : InfinitePlace K) : w a < 1 := by
    rw [← InfinitePlace.norm_embedding_eq]
    exact lt_of_not_ge (fun h => hh ⟨w,h⟩)
  have hpos (w : InfinitePlace K) : 0 < w a := InfinitePlace.pos_iff.mpr ha
  have hi : (∏ w : InfinitePlace K, w a ^ w.mult) < ∏ _w : InfinitePlace K, (1:ℝ) :=
    prod_lt_prod_of_nonempty (fun w _ => pow_pos (hpos w) _)
      (fun w _ => pow_lt_one₀ (hpos w).le (hlt w) InfinitePlace.mult_ne_zero)
      univ_nonempty
  rw [prod_const_one] at hi
  have hf : (∏ᶠ v : FinitePlace K, v a) ≤ (1:ℝ) := by
    rw [finprod_eq_prod _ (FinitePlace.mulSupport_finite ha)]
    exact prod_le_one (fun v _ => fin_nonneg v a) (fun v _ => hav v)
  have hprod := prod_abs_eq_one ha
  have hnn : 0 ≤ ∏ w : InfinitePlace K, w a ^ w.mult :=
    prod_nonneg (fun w _ => (pow_pos (hpos w) _).le)
  exact (not_lt_of_ge ((hprod.ge).trans (mul_le_of_le_one_right hnn hf))) hi


lemma fin_sub (v : FinitePlace K) (a b : K) (M : ℝ) (ha : v a ≤ M) (hb : v b ≤ M) :
    v (a-b) ≤ M := by
  rw [sub_eq_add_neg]
  apply (v.add_le a (-b)).trans
  have hn : v (-b) = v b := by
    change v.val (-b) = v.val b
    simp
  exact max_le ha (hn.le.trans hb)

lemma fin_sum (v : FinitePlace K) (s : Finset ℕ) (a : ℕ → K) (M : ℝ)
    (hM : 0 ≤ M) (ha : ∀ i ∈ s, v (a i) ≤ M) : v (∑ i ∈ s, a i) ≤ M := by
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s h ih =>
    rw [sum_insert h]
    apply (v.add_le _ _).trans
    exact max_le (ha _ (mem_insert_self _ _))
      (ih fun j hmem => ha j (mem_insert_of_mem hmem))

lemma fin_bound {B c z : K} {D : Finset K} {n : ℕ} (hz : digits B D n z)
    (hc : ∀ a ∈ D, ∀ v : FinitePlace K, v (c*a) ≤ 1)
    (v : FinitePlace K) (M : ℝ)
    (hM : 0 ≤ M) (hpow : ∀ j < n, (v B)^j ≤ M) :
    v (c*z) ≤ M := by
  obtain ⟨a, ha, rfl⟩ := hz
  rw [Finset.mul_sum]
  refine fin_sum v _ _ _ hM ?_
  intro j hj
  have hj' := mem_range.mp hj
  rw [mul_left_comm, map_mul, map_pow]
  exact (mul_le_of_le_one_right (pow_nonneg (fin_nonneg v B) j)
    (hc _ (ha j hj') v)).trans (hpow j hj')

omit [NumberField K] in
lemma end_relation {B c P Q P' Q' z : K} {m : ℕ}
    (he : B^m*P+Q = z) (he' : B^m*P'+Q' = z) :
    B^m*(c*P-c*P') = c*Q'-c*Q := by
  have h : B^m*P-B^m*P' = Q'-Q := by
    apply sub_eq_sub_iff_add_eq_add.mpr
    rw [he, add_comm Q', he']
  rw [← mul_sub, mul_left_comm, mul_sub (B^m), h, mul_sub]

theorem split_finite {B c P Q P' Q' z : K} {h m : ℕ} {D : Finset K}
    (hc : ∀ a ∈ D, ∀ v : FinitePlace K, v (c*a) ≤ 1)
    (hp : digits B D h P) (hp' : digits B D h P')
    (hq : digits B D m Q) (hq' : digits B D m Q')
    (he : B^m*P+Q = z) (he' : B^m*P'+Q' = z) :
    ∀ v : FinitePlace K, v (c*P-c*P') ≤ 1 := by
  intro v
  rcases le_total (v B) 1 with hv | hv
  · have hb (j : ℕ) (_ : j < h) := pow_le_one₀ (fin_nonneg v B) hv (n := j)
    exact fin_sub v _ _ _ (fin_bound hp hc v _ zero_le_one hb)
      (fin_bound hp' hc v _ zero_le_one hb)
  · have hb (j : ℕ) (hj : j < m) := pow_le_pow_right₀ hv hj.le
    have hnn := pow_nonneg (fin_nonneg v B) m
    have hx := fin_sub v _ _ _ (fin_bound hq' hc v _ hnn hb)
        (fin_bound hq hc v _ hnn hb)
    rw [← end_relation he he', map_mul, map_pow] at hx
    exact (mul_le_mul_iff_right₀ (pow_pos (zero_lt_one.trans_le hv) m)).mp
      (hx.trans (mul_one _).ge)


def radius (c : K) (D : Finset K) (σ : K →+* ℂ) : ℝ :=
  ∑ d ∈ D, ‖σ (c*d)‖

omit [NumberField K] in
lemma rad_nn (c : K) (D : Finset K) (σ : K →+* ℂ) : 0 ≤ radius c D σ :=
  sum_nonneg (fun _ _ => norm_nonneg _)

omit [NumberField K] in
lemma arch_sum {B z : K} {D : Finset K} {n : ℕ} (hz : digits B D n z)
    (c : K) (σ : K →+* ℂ) :
    ‖σ (c*z)‖ ≤ (∑ j ∈ range n, ‖σ B‖^j) * radius c D σ := by
  obtain ⟨a, ha, rfl⟩ := hz
  rw [Finset.mul_sum, map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro j hj
  rw [mul_left_comm, map_mul, map_pow, norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg _) _)
  exact single_le_sum (f := fun d => ‖σ (c*d)‖) (fun d _ => norm_nonneg _)
    (ha j (mem_range.mp hj))

def bound (B c : K) (D : Finset K) (σ : K →+* ℂ) : ℝ :=
  if ‖σ B‖ < 1 then 2 * radius c D σ / (1 - ‖σ B‖) else 2 * radius c D σ

omit [NumberField K] in
lemma bound_nn (B c : K) (D : Finset K) (σ : K →+* ℂ) : 0 ≤ bound B c D σ := by
  unfold bound
  have hb := rad_nn c D σ
  split
  · exact div_nonneg (by positivity) (by linarith)
  · positivity

omit [NumberField K] in
theorem arch_bound {B c P Q P' Q' z : K} {h m : ℕ} {D : Finset K}
    (hp : digits B D h P) (hp' : digits B D h P')
    (hq : digits B D m Q) (hq' : digits B D m Q')
    (he : B^m*P+Q = z) (he' : B^m*P'+Q' = z) (σ : K →+* ℂ) :
    ‖σ (c*P-c*P')‖ ≤ bound B c D σ * (m+1:ℝ) := by
  let r := ‖σ B‖
  have hr : 0 ≤ r := norm_nonneg _
  have hM := rad_nn c D σ
  unfold bound
  split
  next hr1 =>
    have hg : (∑ j ∈ range h, r^j) ≤ 1 / (1-r) := by
      apply (le_div_iff₀ (sub_pos.mpr hr1)).mpr
      rw [geom_sum_mul_neg]
      exact sub_le_self _ (pow_nonneg hr _)
    have hm := mul_le_mul_of_nonneg_right hg hM
    have hx := (arch_sum hp c σ).trans hm
    have hy := (arch_sum hp' c σ).trans hm
    rw [map_sub]
    refine (norm_sub_le _ _).trans ?_
    have h' : 0 ≤ 2 * radius c D σ / (1 - ‖σ B‖) :=
      div_nonneg (by positivity) (sub_pos.mpr hr1).le
    apply le_trans _ (le_mul_of_one_le_right h' (by simp))
    dsimp only [r] at hx hy
    apply (add_le_add hx hy).trans
    exact le_of_eq (by simp only [div_eq_mul_inv]; ring)
  next hr1 =>
    have hr1' : 1 ≤ r := le_of_not_gt hr1
    have hg : (∑ j ∈ range m, r^j) ≤ (m:ℝ) * r^m := by
      refine (sum_le_card_nsmul _ _ (r^m)
        (fun j hj => pow_le_pow_right₀ hr1' (mem_range.mp hj).le)).trans ?_
      simp [nsmul_eq_mul]
    have hm := mul_le_mul_of_nonneg_right hg hM
    have hx := (arch_sum hq' c σ).trans hm
    have hy := (arch_sum hq c σ).trans hm
    have hrel : r^m * ‖σ (c*P-c*P')‖ = ‖σ (c*Q'-c*Q)‖ := by
      rw [← end_relation he he', map_mul, map_pow, norm_mul, norm_pow]
    apply (mul_le_mul_iff_right₀ (pow_pos (zero_lt_one.trans_le hr1') m)).mp
    rw [hrel, map_sub]
    refine (norm_sub_le _ _).trans ?_
    have hm' : 0 ≤ r^m * radius c D σ := mul_nonneg (pow_nonneg hr m) hM
    linarith only [hx,hy,hm']

def size (B c : K) (D : Finset K) : ℕ :=
  ⌈∑ v : InfinitePlace K, bound B c D v.embedding⌉₊

lemma arch_size {B c P Q P' Q' z : K} {h m L : ℕ} {D : Finset K}
    (hp : digits B D h P) (hp' : digits B D h P')
    (hq : digits B D m Q) (hq' : digits B D m Q')
    (he : B^m*P+Q = z) (he' : B^m*P'+Q' = z) (hm : m ≤ L)
    (v : InfinitePlace K) :
    ‖v.embedding (c*P-c*P')‖ ≤ (size B c D : ℝ) * (L+1:ℝ) := by
  apply (arch_bound hp hp' hq hq' he he' v.embedding).trans
  refine mul_le_mul ?_ (by exact_mod_cast Nat.add_le_add_right hm 1) (by positivity) (by positivity)
  refine le_trans ?_ (Nat.le_ceil _)
  exact single_le_sum (f := fun u : InfinitePlace K => bound B c D u.embedding)
    (fun _ _ => bound_nn _ _ _ _) (mem_univ v)


/-- Half-unit bins suffice in the two coordinates of a complex embedding. -/
def cell (R : ℕ) (x : ℝ) (hx : |x| ≤ R) : Fin (4*R+1) :=
  ⟨⌊2*(x+(R:ℝ))⌋₊, by
    obtain ⟨hlo,hhi⟩ := abs_le.mp hx
    rw [Nat.floor_lt (by linarith)]
    push_cast
    linarith⟩

lemma cell_close {R : ℕ} {x y : ℝ} {hx : |x| ≤ R} {hy : |y| ≤ R}
    (he : cell R x hx = cell R y hy) : |x-y| < 1/2 := by
  have hx0 : 0 ≤ 2*(x+(R:ℝ)) := by linarith [(abs_le.mp hx).1]
  have hy0 : 0 ≤ 2*(y+(R:ℝ)) := by linarith [(abs_le.mp hy).1]
  have h := congrArg Fin.val he
  change ⌊2*(x+(R:ℝ))⌋₊ = ⌊2*(y+(R:ℝ))⌋₊ at h
  have ax := Nat.lt_floor_add_one (2*(x+(R:ℝ)))
  have ay := Nat.lt_floor_add_one (2*(y+(R:ℝ)))
  have bx := Nat.floor_le hx0
  have by' := Nat.floor_le hy0
  rw [h] at ax bx
  apply abs_lt.mpr
  constructor <;> linarith only [ax,ay,bx,by']

def bin (R : ℕ) (x : ℂ) (h : ‖x‖ ≤ R) : Fin (4*R+1) × Fin (4*R+1) :=
  (cell R x.re ((Complex.abs_re_le_norm x).trans h),
   cell R x.im ((Complex.abs_im_le_norm x).trans h))

lemma bin_close {R : ℕ} {x y : ℂ} {hx : ‖x‖ ≤ R} {hy : ‖y‖ ≤ R}
    (he : bin R x hx = bin R y hy) : ‖x-y‖ < 1 := by
  unfold bin at he
  have ha := cell_close (Prod.mk.inj he).1
  have hb := cell_close (Prod.mk.inj he).2
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  rw [Complex.sub_re, Complex.sub_im]
  linarith only [ha,hb]


/-- The arithmetic label splitting estimate. There can be any finite number
of rows. Each has its own number field, base, digit alphabet and two
lengths. The constants do not depend on any prefix length. -/
theorem exactSplit (J : Type u) [Fintype J] (F : J → Type v)
    [∀ i : J, Field (F i)] [∀ i : J, NumberField (F i)]
    (B : ∀ i : J, F i) (D : ∀ i : J, Finset (F i))
    (_hB : ∀ i : J, B i ≠ 0) :
    ∃ C d : ℕ, 0 < C ∧
      ∀ (h m : J → ℕ) (L : ℕ) (z : ∀ i : J, F i)
        (I : Type w) [Fintype I] (P Q : I → ∀ i : J, F i),
        (∀ i : J, m i ≤ L) →
        (∀ u i, digits (B i) (D i) (h i) (P u i)) →
        (∀ u i, digits (B i) (D i) (m i) (Q u i)) →
        (∀ u i, B i ^ (m i) * P u i + Q u i = z i) →
        Function.Injective (fun u : I => (P u, Q u)) →
        Fintype.card I ≤ C * (L + 1)^d := by
  classical
  choose c hc using fun i => clear_rows (D i)
  let M := ∑ i, size (B i) (c i) (D i)
  let Θ := Σ i, InfinitePlace (F i)
  let d := 2 * Fintype.card Θ
  refine ⟨(4*M+1)^d, d, by positivity, ?_⟩
  intro h m L z I _ P Q hm hp hq ht hinj
  by_cases hex : Nonempty I
  · obtain ⟨u₀⟩ := hex
    let N := M*(L+1)
    let points : I → Θ → ℂ := fun u v =>
      v.2.embedding (c v.1 * P u v.1 - c v.1 * P u₀ v.1)
    have bounded : ∀ u v, ‖points u v‖ ≤ (N:ℝ) := by
      rintro u ⟨i,v⟩
      have h₁ := arch_size (c := c i) (hp u i) (hp u₀ i) (hq u i) (hq u₀ i)
        (ht u i) (ht u₀ i) (hm i) v
      have h₂ : size (B i) (c i) (D i) ≤ M :=
        single_le_sum (f := fun j => size (B j) (c j) (D j))
          (fun _ _ => Nat.zero_le _) (mem_univ i)
      apply h₁.trans
      dsimp only [N]
      push_cast
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₂) (by positivity)
    let tag : I → Θ → Fin (4*N+1) × Fin (4*N+1) :=
      fun u v => bin N (points u v) (bounded u v)
    have htag : Function.Injective tag := by
      intro x y heq
      have hpq : P x = P y := by
        funext i
        by_contra hne
        have hn : c i * P x i - c i * P y i ≠ 0 :=
          sub_ne_zero.mpr (fun eq => hne (mul_left_cancel₀ (hc i).1 eq))
        obtain ⟨v,hv⟩ := separation hn (split_finite (hc i).2.2
          (hp x i) (hp y i) (hq x i) (hq y i) (ht x i) (ht y i))
        have hsmall : ‖points x ⟨i,v⟩ - points y ⟨i,v⟩‖ < 1 :=
          bin_close (congrFun heq ⟨i,v⟩)
        dsimp only [points] at hsmall
        rw [← map_sub, sub_sub_sub_cancel_right] at hsmall
        exact (not_lt_of_ge hv) hsmall
      apply hinj
      apply Prod.ext hpq
      change Q x = Q y
      funext i
      have eq := (ht x i).trans (ht y i).symm
      rw [hpq] at eq
      exact add_left_cancel eq
    refine (Fintype.card_le_of_injective tag htag).trans ?_
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← sq, ← pow_mul, ← mul_pow]
    apply Nat.pow_le_pow_left
    dsimp only [N]
    nlinarith
  · haveI : IsEmpty I := ⟨fun i => hex ⟨i⟩⟩
    rw [Fintype.card_eq_zero]
    exact Nat.zero_le _

-- The axiom report for the independently specified statement follows below.




end ArithmeticSplitting

/- AGOH-CHECK -/
theorem _root_.AgohLock.locked_ExactArithmeticSplit : _root_.AgohLock.ExactArithmeticSplit :=
  @_root_.ArithmeticSplitting.exactSplit
#print axioms _root_.AgohLock.locked_ExactArithmeticSplit
