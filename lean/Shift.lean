import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- AGOH-LOCK: statements elaborated before any author declaration. -/
namespace AgohLock
set_option autoImplicit false
def shiftGood {S : Type} {q : ℕ} (L : ℕ) (X Y : S → Fin q → ℝ)
    (z : Fin q → ℝ) (i j : S) : Prop :=
  ∀ c : Fin q, |X j c - X i c - z c| ≤ 1 / (L : ℝ) ∧
    |Y j c - Y i c| ≤ 1 / (L : ℝ)

noncomputable def shiftBadMass {S : Type} [Fintype S] {q : ℕ}
    (p : S → ℝ) (K : S → S → ℝ) (L : ℕ) (X Y : S → Fin q → ℝ)
    (z : Fin q → ℝ) : ℝ := by
  classical
  exact ∑ i : S, ∑ j : S, if shiftGood L X Y z i j then 0 else p i * K i j

noncomputable def shiftU {S : Type} {q : ℕ} (X : S → Fin q → ℝ)
    (i : S) (c : Fin q) : ℤ := ⌊X i c⌋

noncomputable def shiftV {S : Type} {q : ℕ} (L : ℕ) (X Y : S → Fin q → ℝ)
    (i : S) : (Fin q → ℤ) × (Fin q → ℤ) :=
  (fun c : Fin q => ⌊X i c / (L : ℝ)⌋, fun c : Fin q => ⌊Y i c⌋)

noncomputable def shiftEntropy {S : Type} [Fintype S] {α : Type} [DecidableEq α]
    (p : S → ℝ) (F : S → α) : ℝ :=
  -(∑ i : S, p i * Real.log (∑ j : S, if F j = F i then p j else 0))

def StationaryShift : Prop :=
  ∀ (S : Type) [Fintype S] [Nonempty S] (p : S → ℝ) (K : S → S → ℝ)
    (q C D L : ℕ) (X Y : S → Fin q → ℝ) (z : Fin q → ℝ) (ε : ℝ),
    (∀ i : S, 0 ≤ p i) →
    (∑ i : S, p i) = 1 →
    (∀ i j : S, 0 ≤ K i j) →
    (∀ i : S, (∑ j : S, K i j) = 1) →
    (∀ j : S, (∑ i : S, p i * K i j) = p j) →
    0 < D → 0 < L →
    (∀ c : Fin q, |z c| ≤ (C : ℝ)) →
    (∃ c : Fin q, 1 / (D : ℝ) ≤ |z c|) →
    0 ≤ ε → shiftBadMass p K L X Y z ≤ ε →
    shiftEntropy p (fun i : S => (shiftU X i, shiftV L X Y i)) -
      shiftEntropy p (shiftV L X Y) ≥
        (1 - (L : ℝ) * ε) * Real.log (L : ℝ) -
          Real.log (((((2 * C + 5) ^ q * 5 ^ q) * (4 * D + 1)) : ℕ) : ℝ) - 1

/- The uniform three-cycle has one bad edge and positive 1 - L * ε. -/
theorem shiftPositiveControl :
    let p : Fin 3 → ℝ := fun _ => 1 / 3
    let K : Fin 3 → Fin 3 → ℝ := fun i j => if j.val = (i.val + 1) % 3 then 1 else 0
    let X : Fin 3 → Fin 1 → ℝ := fun i _ => (i.val : ℝ)
    let Y : Fin 3 → Fin 1 → ℝ := fun _ _ => 0
    let z : Fin 1 → ℝ := fun _ => 1
    let ε : ℝ := 1 / 3
    (∀ i : Fin 3, 0 ≤ p i) ∧ (∑ i : Fin 3, p i) = 1 ∧
    (∀ i j : Fin 3, 0 ≤ K i j) ∧ (∀ i : Fin 3, (∑ j : Fin 3, K i j) = 1) ∧
    (∀ j : Fin 3, (∑ i : Fin 3, p i * K i j) = p j) ∧
    0 < (1 : ℕ) ∧ 0 < (2 : ℕ) ∧
    (∀ c : Fin 1, |z c| ≤ (1 : ℝ)) ∧ (∃ c : Fin 1, 1 / (1 : ℝ) ≤ |z c|) ∧
    0 ≤ ε ∧ shiftBadMass p K 2 X Y z = ε ∧ 0 < 1 - 2 * ε := by
  intro p K X Y z ε
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide, by decide, ?_, ⟨0, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    norm_num [p]
  · norm_num [p, Fin.sum_univ_succ]
  · intro i j
    unfold K
    split <;> norm_num
  · intro i
    simp only [Fin.sum_univ_succ]
    fin_cases i <;> norm_num [K]
  · intro j
    fin_cases j <;> norm_num [p, K, Fin.sum_univ_succ]
  · intro c
    norm_num [z]
  · norm_num [z]
  · norm_num [ε]
  · norm_num [shiftBadMass, shiftGood, Fin.sum_univ_succ, Fin.forall_fin_one, p, K, X, Y, z, ε]
  · norm_num [ε]

/- Integer floors at a negative noninteger, with only X coarsened. -/
example :
    let X : Unit → Fin 1 → ℝ := fun _ _ => -3 / 2
    let Y : Unit → Fin 1 → ℝ := fun _ _ => 3 / 2
    shiftU X () 0 = -2 ∧ (shiftV 2 X Y ()).1 0 = -1 ∧ (shiftV 2 X Y ()).2 0 = 1 := by
  norm_num [shiftU, shiftV]

/- Both a null state and its possible zero-mass label contribute zero. -/
theorem shiftPointControl {α : Type} [DecidableEq α] (F : Bool → α) :
    shiftEntropy (fun i : Bool => if i then 0 else 1) F = 0 := by
  simp [shiftEntropy]

/- Two equally likely states have the same coarse label and distinct fine labels. -/
theorem shiftEntropyControl :
    let p : Bool → ℝ := fun _ => 1 / 2
    let X : Bool → Fin 1 → ℝ := fun i _ => if i then 1 else 0
    let Y : Bool → Fin 1 → ℝ := fun _ _ => 0
    shiftEntropy p (fun i : Bool => (shiftU X i, shiftV 2 X Y i)) -
      shiftEntropy p (shiftV 2 X Y) = Real.log 2 := by
  intro p X Y
  have hu : shiftU X true ≠ shiftU X false := by
    intro h
    have h0 := congrFun h 0
    norm_num [shiftU, X] at h0
  have hv : shiftV 2 X Y true = shiftV 2 X Y false := by
    norm_num [shiftV, X, Y]
  simp only [shiftEntropy, Fintype.sum_bool, p]
  norm_num [hu, Ne.symm hu, hv]
  have hl : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  linarith

/- Dropping stationarity allows a deterministic move from the sole weighted state. -/
theorem shiftNegativeControl :
    let p : Bool → ℝ := fun i => if i then 0 else 1
    let K : Bool → Bool → ℝ := fun _ j => if j then 1 else 0
    let X : Bool → Fin 1 → ℝ := fun i _ => if i then 1 else 0
    let Y : Bool → Fin 1 → ℝ := fun _ _ => 0
    let z : Fin 1 → ℝ := fun _ => 1
    let ε : ℝ := 0
    (∀ i : Bool, 0 ≤ p i) ∧ (∑ i : Bool, p i) = 1 ∧
    (∀ i j : Bool, 0 ≤ K i j) ∧ (∀ i : Bool, (∑ j : Bool, K i j) = 1) ∧
    (¬ ∀ j : Bool, (∑ i : Bool, p i * K i j) = p j) ∧
    0 < (1 : ℕ) ∧ 0 < (525 : ℕ) ∧
    (∀ c : Fin 1, |z c| ≤ (1 : ℝ)) ∧ (∃ c : Fin 1, 1 / (1 : ℝ) ≤ |z c|) ∧
    0 ≤ ε ∧ shiftBadMass p K 525 X Y z ≤ ε ∧
    shiftEntropy p (fun i : Bool => (shiftU X i, shiftV 525 X Y i)) -
      shiftEntropy p (shiftV 525 X Y) <
        (1 - (525 : ℝ) * ε) * Real.log (525 : ℝ) -
          Real.log (((((2 * 1 + 5) ^ 1 * 5 ^ 1) * (4 * 1 + 1)) : ℕ) : ℝ) - 1 := by
  intro p K X Y z ε
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide, by decide, ?_, ⟨0, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    cases i <;> norm_num [p]
  · norm_num [p, Fintype.sum_bool]
  · intro i j
    cases j <;> norm_num [K]
  · intro i
    norm_num [K, Fintype.sum_bool]
  · intro h
    have hf := h false
    norm_num [K, p, Fintype.sum_bool] at hf
  · intro c
    norm_num [z]
  · norm_num [z]
  · norm_num [ε]
  · norm_num [shiftBadMass, shiftGood, Fintype.sum_bool, Fin.forall_fin_one, p, K, X, Y, z, ε]
  · have hlog : 1 < Real.log 3 :=
      (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)).2 Real.exp_one_lt_three
    have hmul : Real.log 525 = Real.log 3 + Real.log 175 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    norm_num [ε, p, shiftPointControl]
    linarith
end AgohLock

/- AGOH-SOURCE -/
open Finset
open scoped Classical
noncomputable section
namespace ClockShift

variable {S : Type} [Fintype S] {q C D L : ℕ} {p : S → ℝ} {K : S → S → ℝ}
variable {X Y : S → Fin q → ℝ} {z : Fin q → ℝ} {ε : ℝ}

/- Transition probabilities and the distribution of displacements. -/
def walk (K : S → S → ℝ) : ℕ → S → S → ℝ
  | 0, i, j => if i = j then 1 else 0
  | t+1, i, j => ∑ a, walk K t i a * K a j

theorem walk_nn (hn : ∀ i j, 0 ≤ K i j) (t : ℕ) (i j : S) :
    0 ≤ walk K t i j := by
  induction t generalizing j with
  | zero => simp [walk]; split <;> norm_num
  | succ t ih =>
    rw [walk]
    exact sum_nonneg fun a _ => mul_nonneg (ih a) (hn a j)

theorem rows (hr : ∀ i, ∑ j, K i j = 1) (t : ℕ) (i : S) :
    ∑ j, walk K t i j = 1 := by
  induction t with
  | zero => simp [walk]
  | succ t ih =>
    simp only [walk]
    rw [sum_comm]
    simp only [← mul_sum, hr, mul_one, ih]

theorem stationary (hi : ∀ j, ∑ i, p i * K i j = p j) (t : ℕ) (j : S) :
    ∑ i, p i * walk K t i j = p j := by
  induction t generalizing j with
  | zero => simp [walk]
  | succ t ih =>
    simp only [walk, mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul, ih, hi]

def good (L : ℕ) (X Y : S → Fin q → ℝ) (z : Fin q → ℝ) (i j : S) : Prop :=
  ∀ c, |X j c - X i c - z c| ≤ 1 / (L : ℝ) ∧ |Y j c - Y i c| ≤ 1 / (L : ℝ)

def close (L : ℕ) (X Y : S → Fin q → ℝ) (z : Fin q → ℝ) (t : ℕ) (i j : S) : Prop :=
  ∀ c, |X j c - X i c - (t : ℝ) * z c| ≤ (t : ℝ) / L ∧
    |Y j c - Y i c| ≤ (t : ℝ) / L

omit [Fintype S] in
theorem init_close (i : S) : close L X Y z 0 i i := by
  simp [close]

omit [Fintype S] in
theorem next_close {i j k : S} {t : ℕ}
    (h : close L X Y z t i j) (g : good L X Y z j k) :
    close L X Y z (t+1) i k := by
  intro c
  have hx := abs_le.mp (h c).1
  have hy := abs_le.mp (h c).2
  have gx := abs_le.mp (g c).1
  have gy := abs_le.mp (g c).2
  simp only [Nat.cast_add, Nat.cast_one, add_div, add_mul, one_mul]
  constructor <;> rw [abs_le] <;> constructor <;> linarith

def fail (p : S → ℝ) (K : S → S → ℝ) (L : ℕ)
    (X Y : S → Fin q → ℝ) (z : Fin q → ℝ) : ℝ :=
  ∑ i, ∑ j, if good L X Y z i j then 0 else p i * K i j

def delayFail (p : S → ℝ) (K : S → S → ℝ) (L : ℕ)
    (X Y : S → Fin q → ℝ) (z : Fin q → ℝ) (t : ℕ) : ℝ :=
  ∑ i, ∑ j, if close L X Y z t i j then 0 else p i * walk K t i j

theorem progress (hp : ∀ i, 0 ≤ p i) (hn : ∀ i j, 0 ≤ K i j)
    (hr : ∀ i, ∑ j, K i j = 1) (hi : ∀ j, ∑ i, p i * K i j = p j)
    (hb : fail p K L X Y z ≤ ε) (t : ℕ) :
    delayFail p K L X Y z t ≤ (t : ℝ) * ε := by
  induction t with
  | zero =>
    simp only [delayFail, walk, Nat.cast_zero, zero_mul]
    apply le_of_eq
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    by_cases h : i = j
    · subst j
      simp [init_close]
    · simp [h]
  | succ t ih =>
    have h1 (i j : S) :
        (if close L X Y z (t+1) i j then (0 : ℝ) else p i * walk K (t+1) i j)
        ≤ (∑ a, (if close L X Y z t i a then 0 else p i * walk K t i a) * K a j) +
          ∑ a, p i * walk K t i a * (if good L X Y z a j then 0 else K a j) := by
      have hif (P : Prop) [Decidable P] (f : S → ℝ) :
          (if P then 0 else ∑ a, f a) = ∑ a, if P then 0 else f a := by
        by_cases h : P <;> simp [h]
      rw [← sum_add_distrib, walk, mul_sum, hif]
      apply sum_le_sum
      intro a _
      have ha := mul_nonneg (mul_nonneg (hp i) (walk_nn hn t i a)) (hn a j)
      rw [← mul_assoc]
      by_cases h : close L X Y z t i a
      · by_cases g : good L X Y z a j
        · simp [h, g, next_close h g]
        · simp [h, g]
          split <;> linarith
      · by_cases g : good L X Y z a j <;> simp [h, g] <;> split <;> linarith
    have h2 (i : S) :
        (∑ j, ∑ a, (if close L X Y z t i a then 0 else p i * walk K t i a) * K a j) =
        ∑ a, if close L X Y z t i a then 0 else p i * walk K t i a := by
      rw [sum_comm]
      simp only [← mul_sum, hr, mul_one]
    have h3 : (∑ i, ∑ j, ∑ a, p i * walk K t i a *
          (if good L X Y z a j then 0 else K a j)) = fail p K L X Y z := by
      rw [sum_comm]
      unfold fail
      rw [sum_comm (s := univ) (t := univ) (f := fun a j =>
        if good L X Y z a j then 0 else p a * K a j)]
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [← sum_mul, stationary hi]
      split <;> simp
    have h4 := sum_le_sum (s := univ) (fun i _ =>
      sum_le_sum (s := univ) (fun j _ => h1 i j))
    simp only [sum_add_distrib, h2, h3] at h4
    rw [Nat.cast_succ, add_mul, one_mul]
    exact h4.trans (add_le_add ih hb)

/- Geometry of a string of successful steps, in fine-grid units. -/
def fine (X : S → Fin q → ℝ) (i : S) : Fin q → ℤ :=
  fun c => ⌊X i c⌋

def coarse (L : ℕ) (X Y : S → Fin q → ℝ) (i : S) : (Fin q → ℤ) × (Fin q → ℤ) :=
  (fun c => ⌊X i c / (L : ℝ)⌋, fun c => ⌊Y i c⌋)

def nearBins (v : Fin q → ℤ) (d : ℕ) : Finset (Fin q → ℤ) :=
  Fintype.piFinset fun c => Icc (v c - d) (v c + d)

theorem nearBins_card (v : Fin q → ℤ) (d : ℕ) :
    (nearBins v d).card = (2*d+1)^q := by
  have he (c : Fin q) : (Icc (v c - d) (v c + d)).card = 2*d+1 := by
    rw [Int.card_Icc]
    omega
  rw [nearBins, Fintype.card_piFinset]
  simp only [he, prod_const, card_univ, Fintype.card_fin]

def box (L C : ℕ) (X Y : S → Fin q → ℝ) (i : S) : Finset ((Fin q → ℤ) × (Fin q → ℤ)) :=
  nearBins (coarse L X Y i).1 (C+2) ×ˢ nearBins (coarse L X Y i).2 2

omit [Fintype S] in
theorem box_card (i : S) : (box L C X Y i).card = (2*C+5)^q * 5^q := by
  rw [box, card_product, nearBins_card, nearBins_card, show 2*(C+2)+1 = 2*C+5 by omega]

theorem floor_near {u v : ℝ} {d : ℕ} (h : |v-u| ≤ (d : ℝ)) :
    ⌊v⌋ ∈ Icc (⌊u⌋ - ((d+1 : ℕ) : ℤ)) (⌊u⌋ + ((d+1 : ℕ) : ℤ)) := by
  have h₁ := Int.floor_le v
  have h₂ := Int.lt_floor_add_one v
  have h₃ := Int.floor_le u
  have h₄ := Int.lt_floor_add_one u
  have hh := abs_le.mp h
  rw [mem_Icc]
  constructor
  · have hl : (⌊u⌋ : ℝ) - (d+1) ≤ (⌊v⌋ : ℝ) := by linarith
    exact_mod_cast hl
  · have hu : (⌊v⌋ : ℝ) ≤ (⌊u⌋ : ℝ) + (d+1) := by linarith
    exact_mod_cast hu

omit [Fintype S] in
theorem box_mem (hL : 0 < L) (hz : ∀ c, |z c| ≤ (C : ℝ))
    {i j : S} {k : ℕ} (hk : k < L) (hs : close L X Y z k i j) :
    coarse L X Y j ∈ box L C X Y i := by
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hkle : (k : ℝ) ≤ L := by exact_mod_cast hk.le
  have hd : (k : ℝ) / L ≤ 1 := (div_le_iff₀ hLp).mpr (by linarith)
  apply mem_product.mpr
  constructor
  · apply Fintype.mem_piFinset.mpr
    intro c
    apply floor_near (d := C+1)
    rw [← sub_div, abs_div, abs_of_pos hLp, div_le_iff₀ hLp]
    have he := (hs c).1.trans hd
    have hu : |(k : ℝ) * z c| ≤ (L : ℝ) * C := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul hkle (hz c) (abs_nonneg _) hLp.le
    push_cast
    rw [abs_le] at he hu ⊢
    constructor <;> nlinarith
  · apply Fintype.mem_piFinset.mpr
    intro c
    apply floor_near (d := 1)
    simpa using (hs c).2.trans hd

omit [Fintype S] in
theorem gap (hD : 0 < D) (hL : 0 < L)
    (hz : ∃ c, 1 / (D : ℝ) ≤ |z c|)
    {i j j' : S} {k k' : ℕ} (hk : k < L) (hk' : k' < L)
    (h : close L X Y z k i j) (h' : close L X Y z k' i j')
    (he : fine X j = fine X j') : k ≤ k' + 4 * D := by
  obtain ⟨c, hc⟩ := hz
  have hDp : (0 : ℝ) < D := by exact_mod_cast hD
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  have hlim (t : ℕ) (ht : t < L) : (t : ℝ) / L ≤ 1 := by
    rw [div_le_iff₀ hLp, one_mul]
    exact_mod_cast ht.le
  have hx := abs_le.mp ((h c).1.trans (hlim k hk))
  have hx' := abs_le.mp ((h' c).1.trans (hlim k' hk'))
  have hfloor : ⌊X j c⌋ = ⌊X j' c⌋ := congrFun he c
  have h₁ := Int.floor_le (X j c)
  have h₂ := Int.lt_floor_add_one (X j c)
  rw [hfloor] at h₁ h₂
  have h₃ := Int.floor_le (X j' c)
  have h₄ := Int.lt_floor_add_one (X j' c)
  have hm : |((k : ℝ) - k') * z c| ≤ 4 := by
    rw [abs_le, sub_mul]
    constructor <;> linarith
  rw [abs_mul] at hm
  have he' : |(k : ℝ) - k'| * (1 / (D : ℝ)) ≤ 4 :=
    (mul_le_mul_of_nonneg_left hc (abs_nonneg _)).trans hm
  rw [← mul_div_assoc, mul_one, div_le_iff₀ hDp] at he'
  have ht : (k : ℝ) ≤ k' + 4 * (D : ℝ) := by
    linarith [le_abs_self ((k : ℝ) - k')]
  exact_mod_cast ht

def times (L : ℕ) (X Y : S → Fin q → ℝ) (z : Fin q → ℝ)
    (i : S) (u : Fin q → ℤ) : Finset ℕ :=
  (range L).filter fun k => ∃ j, close L X Y z k i j ∧ fine X j = u

theorem times_card (hD : 0 < D) (hL : 0 < L) (hz : ∃ c, 1 / (D : ℝ) ≤ |z c|)
    (i : S) (u : Fin q → ℤ) : (times L X Y z i u).card ≤ 4*D+1 := by
  let t := times L X Y z i u
  change t.card ≤ 4*D+1
  by_cases ht : t.Nonempty
  · let b := t.min' ht
    have hb : b ∈ t := t.min'_mem ht
    obtain ⟨hb', j', hj', he'⟩ := mem_filter.mp hb
    have hs : t ⊆ Icc b (b+4*D) := by
      intro k hk
      refine mem_Icc.mpr ⟨t.min'_le k hk, ?_⟩
      obtain ⟨hk', j, hj, he⟩ := mem_filter.mp hk
      exact gap hD hL hz (mem_range.mp hk') (mem_range.mp hb') hj hj' (he.trans he'.symm)
    refine (card_le_card hs).trans ?_
    rw [Nat.card_Icc]
    omega
  · rw [not_nonempty_iff_eq_empty.mp ht]
    simp

/- Probability of a fine label conditioned on the coarser pair. -/
variable {A B : Type} [DecidableEq A] [DecidableEq B]

def weight (p : S → ℝ) (F : S → A) (a : A) : ℝ :=
  ∑ j, if F j = a then p j else 0

def entropy (p : S → ℝ) (F : S → A) : ℝ :=
  -(∑ i, p i * Real.log (weight p F (F i)))

def prob (p : S → ℝ) (U : S → A) (V : S → B) (u : A) (v : B) : ℝ :=
  weight p (fun j => (U j, V j)) (u,v) / weight p V v

theorem weight_nn (hp : ∀ i, 0 ≤ p i) (U : S → A) (u : A) :
    0 ≤ weight p U u := by
  exact sum_nonneg fun i _ => by split <;> simp [hp]

theorem weight_le (hp : ∀ i, 0 ≤ p i) (U : S → A) (V : S → B) (u : A) (v : B) :
    weight p (fun j => (U j, V j)) (u,v) ≤ weight p V v := by
  unfold weight
  apply sum_le_sum
  intro j _
  simp only [Prod.mk.injEq]
  by_cases h : V j = v <;> simp [h]
  split <;> simp [hp]

theorem weight_hit (hp : ∀ i, 0 ≤ p i) (U : S → A) {j : S} (hj : 0 < p j) :
    0 < weight p U (U j) := by
  apply lt_of_lt_of_le hj
  simpa using single_le_sum (s := univ) (f := fun i => if U i = U j then p i else 0)
    (fun i _ => by dsimp only; split <;> simp [hp]) (mem_univ j)

theorem prob_nn (hp : ∀ i, 0 ≤ p i) (U : S → A) (V : S → B) (u : A) (v : B) :
    0 ≤ prob p U V u v :=
  div_nonneg (weight_nn hp _ _) (weight_nn hp _ _)

theorem prob_le (hp : ∀ i, 0 ≤ p i) (U : S → A) (V : S → B) (u : A) (v : B) :
    prob p U V u v ≤ 1 := by
  have h := weight_nn hp V v
  rcases h.eq_or_lt with h | h
  · simp [prob, ← h]
  · exact (div_le_iff₀ h).mpr (by simpa using weight_le hp U V u v)

theorem prob_sum (U : S → A) (V : S → B) (p : S → ℝ) (v : B) :
    ∑ u ∈ univ.image U, prob p U V u v ≤ 1 := by
  have hsum : ∑ u ∈ univ.image U, weight p (fun j => (U j, V j)) (u,v) =
      weight p V v := by
    unfold weight
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp only [Prod.mk.injEq, ite_and]
    rw [sum_ite_eq_of_mem _ (U j) (fun _ => if V j = v then p j else 0)
      (mem_image_of_mem U (mem_univ j))]
  unfold prob
  simp only [div_eq_mul_inv, ← sum_mul, hsum]
  rw [← div_eq_mul_inv]
  by_cases h : weight p V v = 0
  · simp [h]
  · rw [div_self h]

def score (p : S → ℝ) (U : S → A) (V : S → B) (j : S) : ℝ :=
  prob p U V (U j) (V j)

theorem score_entropy (hp : ∀ i, 0 ≤ p i) (U : S → A) (V : S → B) :
    entropy p (fun j => (U j, V j)) - entropy p V =
        ∑ j, p j * (-Real.log (score p U V j)) := by
  unfold entropy
  simp only [← sum_neg_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rcases (hp j).eq_or_lt with he | he
  · simp [← he]
  · rw [score, prob, Real.log_div (weight_hit hp (fun j => (U j,V j)) he).ne'
      (weight_hit hp V he).ne']
    ring

/- A uniform bound on the total conditional probabilities seen from one start. -/
def budget (p : S → ℝ) (C L : ℕ) (X Y : S → Fin q → ℝ) (z : Fin q → ℝ)
    (i : S) (k : ℕ) : ℝ :=
  ∑ v ∈ box L C X Y i, ∑ u ∈ univ.image (fine X),
    if k ∈ times L X Y z i u then prob p (fine X) (coarse L X Y) u v else 0

theorem budget_nn (hp : ∀ i, 0 ≤ p i) (i : S) (k : ℕ) :
    0 ≤ budget p C L X Y z i k := by
  unfold budget
  apply sum_nonneg
  intro v _
  apply sum_nonneg
  intro u _
  split
  · exact prob_nn hp _ _ _ _
  · exact le_rfl

theorem budget_hit (hp : ∀ i, 0 ≤ p i) (hL : 0 < L)
    (hz : ∀ c, |z c| ≤ (C : ℝ)) (i j : S) {k : ℕ} (hk : k < L)
    (hs : close L X Y z k i j) :
    score p (fine X) (coarse L X Y) j ≤ budget p C L X Y z i k := by
  have ht : k ∈ times L X Y z i (fine X j) :=
    mem_filter.mpr ⟨mem_range.mpr hk, j, hs, rfl⟩
  have hnn (u v) : 0 ≤
      (if k ∈ times L X Y z i u then prob p (fine X) (coarse L X Y) u v else 0) := by
    split
    · exact prob_nn hp _ _ _ _
    · exact le_rfl
  unfold budget
  refine le_trans ?_ (single_le_sum (fun v _ => sum_nonneg (fun u _ => hnn u v))
    (box_mem hL hz hk hs))
  refine le_trans ?_ (single_le_sum (fun u _ => hnn u _) (mem_image_of_mem (fine X) (mem_univ j)))
  rw [if_pos ht]
  exact le_rfl

theorem budget_total (hp : ∀ i, 0 ≤ p i) (hD : 0 < D) (hL : 0 < L)
    (hz : ∃ c, 1 / (D : ℝ) ≤ |z c|) (i : S) :
    ∑ k ∈ range L, budget p C L X Y z i k ≤
      (((2*C+5)^q * 5^q * (4*D+1) : ℕ) : ℝ) := by
  unfold budget
  rw [sum_comm, ← box_card (L := L) (X := X) (Y := Y) (i := i), Nat.cast_mul]
  have he : ((box L C X Y i).card : ℝ) * ((4*D+1 : ℕ) : ℝ) =
      ∑ _ ∈ box L C X Y i, ((4*D+1 : ℕ) : ℝ) := by rw [sum_const, nsmul_eq_mul]
  rw [he]
  apply sum_le_sum
  intro v _
  rw [sum_comm]
  let U := fine X
  let V := coarse L X Y
  have hsum : (∑ u ∈ univ.image U, ((4*D+1 : ℕ) : ℝ) * prob p U V u v) ≤
       ((4*D+1 : ℕ) : ℝ) := by
    rw [← mul_sum]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (prob_sum U V p v)
  refine le_trans ?_ hsum
  apply sum_le_sum
  intro u _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hs : ((range L).filter fun k => k ∈ times L X Y z i u) = times L X Y z i u := by
    ext k
    simp [times]
  rw [hs]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (times_card hD hL hz i u)) (prob_nn hp U V u v)

theorem scalar_price {u r l : ℝ} (hu : 0 < u) (hr : 0 < r) (hl : 0 < l) :
    Real.log l ≤ -Real.log u + Real.log r + u * (l / r) := by
  have h := Real.log_le_sub_one_of_pos (mul_pos hu (div_pos hl hr))
  rw [Real.log_mul hu.ne' (div_pos hl hr).ne', Real.log_div hl.ne' hr.ne'] at h
  linarith

theorem price (hp : ∀ i, 0 ≤ p i) (hn : ∀ i j, 0 ≤ K i j)
    (hi : ∀ j, ∑ i, p i * K i j = p j)
    (hL : 0 < L) (hz : ∀ c, |z c| ≤ (C : ℝ))
    (i j : S) {k : ℕ} (hk : k < L) {r : ℝ} (hR : 1 ≤ r) :
    p i * walk K k i j * Real.log L ≤
      p i * walk K k i j * (-Real.log (score p (fine X) (coarse L X Y) j)) +
      p i * walk K k i j * Real.log r +
      (if close L X Y z k i j then 0 else p i * walk K k i j) * Real.log L +
      p i * walk K k i j * (budget p C L X Y z i k * (L / r)) := by
  have hw := mul_nonneg (hp i) (walk_nn hn k i j)
  have hr : 0 < r := by linarith
  have hl : (0 : ℝ) < L := by exact_mod_cast hL
  have hbud := budget_nn (q := q) (X := X) (Y := Y) (z := z) (L := L) (C := C) hp i k
  rcases hw.eq_or_lt with he | hw
  · simp [← he]
  have hj : 0 < p j := by
    rw [← stationary hi k j]
    exact hw.trans_le (single_le_sum (s := univ) (f := fun a => p a * walk K k a j)
      (fun a _ => mul_nonneg (hp a) (walk_nn hn k a j)) (mem_univ i))
  have hq : 0 < score p (fine X) (coarse L X Y) j :=
    div_pos (weight_hit hp (fun i => (fine X i,coarse L X Y i)) hj)
      (weight_hit hp _ hj)
  split
  · next hs =>
      have he := (scalar_price hq hr hl).trans
        (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
          (budget_hit hp hL hz i j hk hs) (div_pos hl hr).le))
      simpa only [zero_mul, add_zero, mul_add] using mul_le_mul_of_nonneg_left he hw.le
  · have hq1 : score p (fine X) (coarse L X Y) j ≤ 1 := prob_le hp _ _ _ _
    have hq2 := mul_nonneg hw.le (neg_nonneg.mpr (Real.log_nonpos hq.le hq1))
    have h3 := mul_nonneg hw.le (Real.log_nonneg hR)
    have h4 := mul_nonneg hw.le (mul_nonneg hbud (div_pos hl hr).le)
    linarith only [hq2, h3, h4]

theorem rowcost (hr : ∀ i, ∑ j, K i j = 1) (p : S → ℝ) (k : ℕ) (F : S → ℝ) :
    ∑ i, ∑ j, p i * walk K k i j * F i = ∑ i, p i * F i := by
  simp only [← sum_mul, ← mul_sum, rows hr, mul_one]

theorem colcost (hi : ∀ j, ∑ i, p i * K i j = p j) (k : ℕ) (F : S → ℝ) :
    ∑ i, ∑ j, p i * walk K k i j * F j = ∑ j, p j * F j := by
  rw [sum_comm]
  simp only [← sum_mul, stationary hi]

/-- One observation time. Every cost except the geometric budget has already
been averaged into a term that does not depend on the starting state. -/
theorem averaged_price (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hn : ∀ i j, 0 ≤ K i j) (hr : ∀ i, ∑ j, K i j = 1)
    (hi : ∀ j, ∑ i, p i * K i j = p j)
    (hL : 0 < L) (hz : ∀ c, |z c| ≤ (C : ℝ))
    (hε : 0 ≤ ε) (hb : fail p K L X Y z ≤ ε)
    {k : ℕ} (hk : k < L) {r : ℝ} (hR : 1 ≤ r) :
    Real.log L ≤
      (entropy p (fun j => (fine X j, coarse L X Y j)) - entropy p (coarse L X Y)) +
        Real.log r + L * ε * Real.log L +
        (∑ i, p i * budget p C L X Y z i k) * (L / r) := by
  have hall := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => price (X := X) (Y := Y) hp hn hi hL hz i j hk hR))
  have hconst (a : ℝ) : ∑ i, ∑ j, p i * walk K k i j * a = a := by
    rw [rowcost hr p k (fun _ => a), ← sum_mul, ht, one_mul]
  have hind : (∑ i, ∑ j,
      (if close L X Y z k i j then 0 else p i * walk K k i j) * Real.log L) ≤
      L * ε * Real.log L := by
    simp only [← sum_mul]
    exact mul_le_mul_of_nonneg_right ((progress hp hn hr hi hb k).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk.le) hε))
      (Real.log_nonneg (by exact_mod_cast hL))
  simp only [sum_add_distrib] at hall
  rw [hconst, colcost hi k (fun j => -Real.log (score p (fine X) (coarse L X Y) j)),
    hconst, rowcost hr p k (fun i => budget p C L X Y z i k * (L / r))] at hall
  rw [score_entropy hp]
  have hpay : (∑ i, p i * (budget p C L X Y z i k * (L / r))) =
      (∑ i, p i * budget p C L X Y z i k) * (L/r) := by simp only [← mul_assoc, sum_mul]
  rw [hpay] at hall
  exact hall.trans (add_le_add (add_le_add (le_refl _) hind) (le_refl _))

/-- Iterating a stationary near-translation forces a large conditional grid entropy. -/
theorem stationaryShift (S : Type) [Fintype S] [Nonempty S] (p : S → ℝ) (K : S → S → ℝ)
    (q C D L : ℕ) (X Y : S → Fin q → ℝ) (z : Fin q → ℝ) (ε : ℝ)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hn : ∀ i j, 0 ≤ K i j) (hr : ∀ i, ∑ j, K i j = 1)
    (hi : ∀ j, ∑ i, p i * K i j = p j)
    (hD : 0 < D) (hL : 0 < L)
    (hz : ∀ c, |z c| ≤ (C : ℝ)) (hz' : ∃ c, 1 / (D : ℝ) ≤ |z c|)
    (hε : 0 ≤ ε) (hb : fail p K L X Y z ≤ ε) :
    entropy p (fun i => (fine X i, coarse L X Y i)) - entropy p (coarse L X Y) ≥
      (1 - (L : ℝ) * ε) * Real.log L -
      Real.log (((2*C+5)^q * 5^q * (4*D+1) : ℕ) : ℝ) - 1 := by
  let r : ℝ := (((2*C+5)^q * 5^q * (4*D+1) : ℕ) : ℝ)
  have hR : 1 ≤ r := by
    dsimp only [r]
    have hh : 0 < (2*C+5)^q * 5^q * (4*D+1) := by positivity
    exact_mod_cast hh
  have hrp : 0 < r := by linarith only [hR]
  have hl : (0 : ℝ) < L := by exact_mod_cast hL
  have hbud : (∑ k ∈ range L, ∑ i, p i * budget p C L X Y z i k) ≤ r := by
    rw [sum_comm]
    simp only [← mul_sum]
    have h : ∑ i, p i * r = r := by rw [← sum_mul, ht, one_mul]
    refine le_trans ?_ h.le
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (budget_total (X := X) (Y := Y) (C := C) hp hD hL hz' i) (hp i)
  have hpaid : (∑ k ∈ range L, ∑ i, p i * budget p C L X Y z i k) * (L / r) ≤ L := by
    refine (mul_le_mul_of_nonneg_right hbud (div_pos hl hrp).le).trans ?_
    rw [mul_div_cancel₀ _ hrp.ne']
  have h := sum_le_sum (s := range L) (fun k hk =>
    averaged_price hp ht hn hr hi hL hz hε hb (mem_range.mp hk) hR)
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at h
  rw [← sum_mul] at h
  apply le_of_mul_le_mul_left _ hl
  change (L : ℝ) * ((1 - (L : ℝ) * ε) * Real.log L - Real.log r - 1) ≤ _
  linarith only [h, hpaid]

end ClockShift
end

/- AGOH-CHECK -/
theorem _root_.AgohLock.locked_StationaryShift : _root_.AgohLock.StationaryShift :=
  @_root_.ClockShift.stationaryShift
#print axioms _root_.AgohLock.locked_StationaryShift
