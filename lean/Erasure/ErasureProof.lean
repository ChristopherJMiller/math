import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases

/-!
# Erasure entropy of confined Collatz trajectories

The standalone statement is at the beginning of this file. The mathematical
arguments in this file use the explicit projective input in ToInteger. The file
Erasure.lean supplies it from the compiled Subspace Theorem for number fields.
The two interpretations of conditional entropy are identified in Readout.
-/

/-! ## Statement -/

/-!
# Statement of the erasure theorem

This file has only Mathlib imports. The observable is specified directly by fibre
masses on the original sample space. No assumptions on independence, product
structure, cycle closure or a common phase appear here.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace CollatzStatement

def gap (x : ℕ) : ℕ := multiplicity 2 (3*x+1)
def oddReturn (x : ℕ) : ℕ := (3*x+1) / 2^(gap x)
def count (x i : ℕ) : ℕ := ∑ j ∈ range i, gap (oddReturn^[j] x)
def m (Y : ℕ) : ℝ := Real.logb 2 Y
def digitLength (Y : ℕ) : ℕ := ⌈m Y⌉₊
def gapLength (Y : ℕ) (R : ℝ) : ℕ :=
  ⌈(m Y + Real.logb 2 R + 4) / Real.logb 2 3⌉₊

def allowed (R : ℝ) (Y : ℕ) (a : ℤ) (x : ℕ) : Prop :=
  0<x ∧ Odd x ∧ a ≤ (x:ℤ) ∧ (x:ℤ) < a+Y ∧
  ∃ φ : ℝ, ∀ i ≤ digitLength Y,
    0 ≤ φ + i*Real.logb 2 3 - count x i ∧
    φ + i*Real.logb 2 3 - count x i ≤ Real.logb 2 R

variable {Ω : Type} [Fintype Ω]

/-- Conditional entropy of a block, in bits. The numerator in the logarithm
    is the mass matching off the erased block and the denominator the mass
    matching everywhere. Terms of zero sampling weight contribute zero. -/
def uncertainty (w : Ω → ℝ) (Z : ℕ → Ω → ℤ) (D lo hi : ℕ) : ℝ :=
  ∑ u, w u * Real.logb 2
    ((∑ v, if (∀ t < D, (t<lo ∨ hi≤t) → Z t v=Z t u) then w v else 0) /
     (∑ v, if (∀ t < D, Z t v=Z t u) then w v else 0))

def fine (w : Ω → ℝ) (Z : ℕ → Ω → ℤ) (D : ℕ) (mesh budget : ℝ) : Prop :=
  ∀ J : ℕ, ∀ b : ℕ → ℕ, b 0 = 0 → b J = D →
    (∀ i < J, b i < b (i+1)) →
    (∀ i < J, (b (i+1) : ℝ) - b i ≤ mesh) →
    (∑ i ∈ range J, uncertainty w Z D (b i) (b (i+1))) ≤ budget

/-- A single mesh and threshold work for every interval, distribution and
    block partition of both records. Source digits are read low bit first. -/
def AllWidths : Prop :=
  ∀ R : ℝ, 1 < R → ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∃ Y₀ : ℕ,
      ∀ Y : ℕ, 2 ≤ Y → Y₀ ≤ Y → ∀ a : ℤ,
      ∀ {Ω : Type} [Fintype Ω] (x : Ω → ℕ) (w : Ω → ℝ),
        Function.Injective x → (∀ u, allowed R Y a (x u)) →
        (∀ u, 0 ≤ w u) → (∑ u, w u) = 1 →
        fine w (fun j u => (((x u:ℤ)-a)/2^j)%2) (digitLength Y) (δ*m Y) (ε*m Y) ∧
        fine w (fun j u => (gap (oddReturn^[j] (x u)):ℤ)) (gapLength Y R) (δ*m Y) (ε*m Y)

end CollatzStatement
end

/-! ## Places -/

set_option autoImplicit false
namespace ErasureCheck

/- All forms are integral. Measures at 2 and 3 are the actual rational p-adic norms. -/
abbrev Row := ℤ × ℤ
abbrev Frame := Row × Row
def evalRow (f : Row) (u v : ℤ) := f.1 * u + f.2 * v
def regular (f : Frame) : Prop := f.1.1*f.2.2 - f.1.2*f.2.1 ≠ 0
def realForms : Frame := ((1,0),(-1,1))
def localForms : Frame := ((1,0),(0,1))

noncomputable def cost (A B C : Frame) (u v : ℤ) : ℚ :=
    ((evalRow A.1 u v).natAbs : ℚ) * (evalRow A.2 u v).natAbs *
    (padicNorm 2 (evalRow B.1 u v) * padicNorm 2 (evalRow B.2 u v)) *
    (padicNorm 3 (evalRow C.1 u v) * padicNorm 3 (evalRow C.2 u v))

/-- A restricted input from the classical Subspace Theorem. The exponent is 1/r.
    The representation of the finitely many exceptional lines uses integral normals. -/
def ThreePlace : Prop :=
  ∀ r : ℕ, 0 < r → ∃ lines : Finset Row,
    ∀ u v : ℤ, u ≠ 0 →
      cost realForms localForms localForms u v ^ r * (max u.natAbs v.natAbs : ℕ) ≤ 1 →
      ∃ f ∈ lines, f ≠ (0,0) ∧ evalRow f u v = 0

theorem framesOK : regular realForms ∧ regular localForms := by
  norm_num [regular, realForms, localForms]

theorem norm_bound (p n : ℕ) [Fact (Nat.Prime p)] (z : ℤ)
    (h : (p:ℤ)^n ∣ z) : padicNorm p z ≤ ((p:ℚ)^n)⁻¹ := by
  have hh : ((p^n:ℕ):ℤ) ∣ z := by exact_mod_cast h
  simpa only [zpow_neg, zpow_natCast] using (padicNorm.dvd_iff_norm_le.mp hh)

theorem product_bound (u v : ℤ) (T j a b H L : ℕ) (hj : j ≤ T)
    (hu : u.natAbs ≤ 3^T * H) (he : (v-u).natAbs ≤ 3^T * L)
    (hu2 : (2:ℤ)^a ∣ u) (hv2 : (2:ℤ)^b ∣ v)
    (hu3 : (3:ℤ)^T ∣ u) (hv3 : (3:ℤ)^j ∣ v) :
    cost realForms localForms localForms u v ≤
      ((H:ℚ)*L*3^(T-j))/(2^a*2^b) := by
  have h2 := norm_bound 2 a u hu2
  have h2' := norm_bound 2 b v hv2
  have h3 := norm_bound 3 T u hu3
  have h3' := norm_bound 3 j v hv3
  norm_num at h2 h2' h3 h3'
  have hbound : (u.natAbs:ℚ) ≤ 3^T * H := by exact_mod_cast hu
  have hebound : ((v-u).natAbs:ℚ) ≤ 3^T * L := by exact_mod_cast he
  have hu2n := padicNorm.nonneg (p := 2) u
  have hv2n := padicNorm.nonneg (p := 2) v
  have hu3n := padicNorm.nonneg (p := 3) u
  have hv3n := padicNorm.nonneg (p := 3) v
  have fact : (3:ℚ)^T = (3:ℚ)^j * 3^(T-j) := by rw [← pow_add, Nat.add_sub_of_le hj]
  simp only [cost, realForms, localForms, evalRow, one_mul, neg_one_mul,
    zero_mul, zero_add, add_zero, show -u+v = v-u by ring]
  calc
    _ ≤ ((3:ℚ)^T * H) * (3^T * L) *
        (((2:ℚ)^a)⁻¹ * ((2:ℚ)^b)⁻¹) * (((3:ℚ)^T)⁻¹ * ((3:ℚ)^j)⁻¹) := by
      gcongr
    _ = _ := by
      rw [fact]
      field_simp

theorem height_bound (u v : ℤ) (T H L : ℕ)
    (hu : u.natAbs ≤ 3^T * H) (he : (v-u).natAbs ≤ 3^T * L) :
    max u.natAbs v.natAbs ≤ 3^T * (H+L) := by
  have hv := Int.natAbs_add_le (v-u) u
  rw [sub_add_cancel] at hv
  rw [Nat.mul_add]
  omega


theorem line_bound (u v : ℤ) (f : Row) (hf : f ≠ (0,0)) (h : evalRow f u v = 0) :
    v = u ∨ u.natAbs ≤ f.2.natAbs * (v-u).natAbs := by
  unfold evalRow at h
  by_cases hsum : f.1+f.2=0
  · have hs : f.2 ≠ 0 := by
      intro hn
      apply hf
      exact Prod.ext (by simp [hn] at hsum; exact hsum) hn
    have hz : f.2*(v-u) = 0 := by
      linear_combination h - u * hsum
    exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hs))
  · have hh : (f.1+f.2)*u = -(f.2*(v-u)) := by
      linear_combination h
    have h1 := Int.natAbs_pos.mpr hsum
    have eq := congrArg Int.natAbs hh
    rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_mul] at eq
    right
    rw [← eq]
    exact Nat.le_mul_of_pos_left _ h1

theorem diag_excluded (d : ℤ) (T b H : ℕ)
    (hd : d.natAbs ≤ H) (hH : H < 2^b)
    (h : (2:ℤ)^b ∣ (3:ℤ)^T*d) : d=0 := by
  have h' := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_pow] at h'
  change (2:ℕ)^b ∣ 3^T*d.natAbs at h'
  have cop : Nat.Coprime (2^b) (3^T) := Nat.Coprime.pow b T (by decide)
  have hdvd := cop.dvd_of_dvd_mul_left h'
  by_contra hn
  have hb := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hdvd
  omega

theorem small_cost (u v : ℤ) (T j a b H L r : ℕ)
    (hc : cost realForms localForms localForms u v ≤
      ((H:ℚ)*L*3^(T-j))/(2^a*2^b))
    (hh : max u.natAbs v.natAbs ≤ 3^T * (H+L))
    (hs : (H*L*3^(T-j))^r * (3^T*(H+L)) ≤ (2^a*2^b)^r) :
    cost realForms localForms localForms u v ^ r * (max u.natAbs v.natAbs : ℕ) ≤ 1 := by
  have hc0 : 0 ≤ cost realForms localForms localForms u v := by
    unfold cost
    exact mul_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (padicNorm.nonneg _) (padicNorm.nonneg _)))
      (mul_nonneg (padicNorm.nonneg _) (padicNorm.nonneg _))
  have hh' : ((max u.natAbs v.natAbs : ℕ):ℚ) ≤ 3^T*((H:ℚ)+L) := by exact_mod_cast hh
  calc
    _ ≤ (((H:ℚ)*L*3^(T-j))/(2^a*2^b))^r * (3^T*((H:ℚ)+L)) := by gcongr
    _ ≤ 1 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
      exact_mod_cast hs


/-- Uniform collision exclusion. d is the difference of starts, w the difference
    at the cut, and j is 0 for digits or T minus the right block end for gaps. -/
theorem separation (subspace : ThreePlace) (r : ℕ) (hr : 0 < r) :
    ∃ C : ℕ, ∀ (d w : ℤ) (T P a ℓ j H L M : ℕ),
      j ≤ T → d.natAbs ≤ H → H < 2^(P+ℓ) →
      (M:ℤ) ∣ d → C * L < M →
      (2:ℤ)^a ∣ d → (2:ℤ)^ℓ ∣ w →
      (3:ℤ)^j ∣ 2^P*w-3^T*d →
      (2^P*w-3^T*d).natAbs ≤ 3^T * L →
      (H*L*3^(T-j))^r * (3^T*(H+L)) ≤ (2^a*2^(P+ℓ))^r → d=0 := by
  obtain ⟨lines, lines_cover⟩ :=
    subspace r hr
  let C := lines.sup (fun f : Row => f.2.natAbs)
  refine ⟨C, ?_⟩
  intro d w T P a ℓ j H L M hj hd hH hMd hCM ha hℓ h3 he hs
  by_contra hn
  let u := (3:ℤ)^T*d
  let v := (2:ℤ)^P*w
  have hu : u.natAbs = 3^T * d.natAbs := by
    dsimp [u]
    rw [Int.natAbs_mul, Int.natAbs_pow]
    rfl
  have hu0 : u ≠ 0 := mul_ne_zero (by positivity) hn
  have hub : u.natAbs ≤ 3^T * H := by rw [hu]; exact Nat.mul_le_mul_left _ hd
  have hu2 : (2:ℤ)^a ∣ u := dvd_mul_of_dvd_right ha _
  have hv2 : (2:ℤ)^(P+ℓ) ∣ v := by
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) hℓ
  have hu3 : (3:ℤ)^T ∣ u := dvd_mul_right _ _
  have hv3 : (3:ℤ)^j ∣ v := by
    have tmp : (3:ℤ)^j ∣ (v-u)+u :=
      dvd_add h3 (dvd_trans (pow_dvd_pow _ hj) hu3)
    simpa only [sub_add_cancel] using tmp
  have prod := product_bound u v T j a (P+ℓ) H L hj hub he hu2 hv2 hu3 hv3
  have height := height_bound u v T H L hub he
  obtain ⟨f, hf, hf0, hfuv⟩ := lines_cover u v hu0
    (small_cost u v T j a (P+ℓ) H L r prod height hs)
  rcases line_bound u v f hf0 hfuv with eq | neq
  · rw [eq] at hv2
    exact hn (diag_excluded d T (P+ℓ) H hd hH hv2)
  · have hfC : f.2.natAbs ≤ C := Finset.le_sup (f := fun z : Row => z.2.natAbs) hf
    have hdM : M ≤ d.natAbs := by
      simpa using Int.natAbs_le_of_dvd_ne_zero hMd hn
    have bad : 3^T*M < 3^T*M := calc
      _ ≤ 3^T * d.natAbs := Nat.mul_le_mul_left _ hdM
      _ = u.natAbs := hu.symm
      _ ≤ f.2.natAbs*(v-u).natAbs := neq
      _ ≤ C*(3^T*L) := Nat.mul_le_mul hfC he
      _ = 3^T*(C*L) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left hCM (by positivity)
    exact (Nat.lt_irrefl _ bad)

/-- Finite scale conversion. g is a positive fraction of the bit length,
    and a fixed integer r accommodates the growth of the integral height. -/
theorem slack (T P a ℓ j H L g r : ℕ)
    (hl : L ≤ 2^g) (hh : 3^T*(H+L) ≤ 2^(g*r))
    (hs : H*3^(T-j)*2^(2*g) ≤ 2^a*2^(P+ℓ)) :
    (H*L*3^(T-j))^r * (3^T*(H+L)) ≤ (2^a*2^(P+ℓ))^r := by
  calc
    _ ≤ (H*L*3^(T-j))^r * 2^(g*r) := Nat.mul_le_mul_left _ hh
    _ = (H*L*3^(T-j)*2^g)^r := by rw [pow_mul, ← mul_pow]
    _ ≤ (H*2^g*3^(T-j)*2^g)^r := by gcongr
    _ = (H*3^(T-j)*2^(2*g))^r := by rw [two_mul, pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_left hs _


/-- Each p lists cumulative halving counts for a trajectory X at odd cuts.
    The affine recurrence below is the ordinary return equation with clocks cleared. -/
def Path (T : ℕ) (X : ℕ → ℤ) (p : ℕ → ℕ) : Prop :=
  p 0 = 0 ∧ ∀ i < T, (2:ℤ)^(p (i+1))*X (i+1) = (2:ℤ)^(p i)*(3*X i+1)

def delta (X X' : ℕ → ℤ) (p p' : ℕ → ℕ) (i : ℕ) : ℤ :=
  2^(p i)*X i - 2^(p' i)*X' i

variable {T : ℕ} {X X' : ℕ → ℤ} {p p' : ℕ → ℕ}

theorem delta_step (h : Path T X p) (h' : Path T X' p') (i : ℕ) (hi : i < T) :
    delta X X' p p' (i+1) = 3*delta X X' p p' i + (2^(p i)-2^(p' i)) := by
  unfold delta
  rw [h.2 i hi, h'.2 i hi]
  ring

theorem equal_clocks (h : Path T X p) (h' : Path T X' p') (a b : ℕ) (hb : a+b ≤ T)
    (heq : ∀ i, a ≤ i → i < a+b → p i = p' i) :
    delta X X' p p' (a+b) = 3^b * delta X X' p p' a := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, delta_step h h' _ (by omega), heq (a+b) (by omega) (by omega),
        ih (by omega) (fun i h1 h2 => heq i h1 (by omega)), pow_succ]
    ring

theorem gap_prefix (h : Path T X p) (h' : Path T X' p') (a : ℕ) (ha : a ≤ T)
    (heq : ∀ i, i ≤ a → p i = p' i) :
    (2:ℤ)^(p a) ∣ X 0-X' 0 := by
  have he := equal_clocks h h' 0 a (by omega) (fun i _ hi => heq i (by omega))
  simp only [delta, Nat.zero_add, h.1, h'.1, pow_zero, one_mul,
    ← heq a le_rfl, ← mul_sub] at he
  have hh : (2:ℤ)^(p a) ∣ 3^a*(X 0-X' 0) := by rw [← he]; exact dvd_mul_right _ _
  have hn := Int.natAbs_dvd_natAbs.mpr hh
  rw [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_pow] at hn
  have cop : Nat.Coprime (2^(p a)) (3^a) := Nat.Coprime.pow _ _ (by decide)
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_pow]
  exact cop.dvd_of_dvd_mul_left hn

theorem gap_suffix (h : Path T X p) (h' : Path T X' p') (b : ℕ) (hb : b ≤ T)
    (heq : ∀ i, b ≤ i → i ≤ T → p i = p' i) :
    (3:ℤ)^(T-b) ∣ 2^(p T)*(X T-X' T) - 3^T*(X 0-X' 0) := by
  have he := equal_clocks h h' b (T-b) (by omega) (fun i h1 h2 => heq i h1 (by omega))
  rw [Nat.add_sub_of_le hb] at he
  have hh : (3:ℤ)^(T-b) ∣ delta X X' p p' T := by
    rw [he]; exact dvd_mul_right _ _
  simp only [delta, ← heq T hb le_rfl, ← mul_sub] at hh
  exact dvd_sub hh (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)


/-- Real discrepancy with an explicit constant, before any limits. -/
theorem affine_error (h : Path T X p) (h' : Path T X' p') (B : ℕ)
    (hp : ∀ i < T, 2^(p i) ≤ B*3^i)
    (hp' : ∀ i < T, 2^(p' i) ≤ B*3^i)
    (hP : p T = p' T) :
    (2^(p T)*(X T-X' T)-3^T*(X 0-X' 0)).natAbs ≤ 3^T*(B*T) := by
  have hb : ∀ n ≤ T, (delta X X' p p' n-3^n*(X 0-X' 0)).natAbs ≤
      3^n*(B*n) := by
    intro n
    induction n with
    | zero => simp [delta, h.1, h'.1]
    | succ n ih =>
      intro hn
      have err : ((2:ℤ)^(p n)-2^(p' n)).natAbs ≤ B*3^n+B*3^n := by
        rw [sub_eq_add_neg]
        apply le_trans (Int.natAbs_add_le _ _)
        rw [Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_pow]
        exact Nat.add_le_add (hp n hn) (hp' n hn)
      rw [delta_step h h' n hn, pow_succ]
      rw [show 3*delta X X' p p' n + (2^(p n)-2^(p' n)) - 3^n*3*(X 0-X' 0) =
          3*(delta X X' p p' n-3^n*(X 0-X' 0)) + (2^(p n)-2^(p' n)) by ring]
      apply le_trans (Int.natAbs_add_le _ _)
      rw [Int.natAbs_mul]
      have step := Nat.add_le_add (Nat.mul_le_mul_left 3 (ih (by omega))) err
      apply le_trans step
      rw [pow_succ]
      nlinarith [Nat.zero_le (B*3^n)]
  have hh := hb T le_rfl
  simp only [delta, ← hP, ← mul_sub] at hh
  exact hh

/-- Bit and gap records use different scale comparisons. -/
def OneBlock (X X' : ℕ → ℤ) (p p' : ℕ → ℕ) (T a j H B g ℓ : ℕ) : Prop :=
  (j=0 ∧ ∃ (s : ℕ) (z : ℤ), H = 2^(a+s) ∧ X 0-X' 0 = 2^a*z ∧
    z.natAbs ≤ 2^s ∧ B*2^s*2^(2*g) ≤ 2^ℓ) ∨
  (∃ i b : ℕ, i ≤ b ∧ b ≤ T ∧ a=p i ∧ j=T-b ∧
    (∀ t, t ≤ i → p t=p' t) ∧ (∀ t, b ≤ t → t ≤ T → p t=p' t) ∧
    (X 0-X' 0).natAbs ≤ H ∧ B*3^(b-i)*2^(2*g) ≤ 2^ℓ)

theorem block_data (h : Path T X p) (h' : Path T X' p')
    (a j H B g ℓ : ℕ) (hH : H ≤ 2^(p T)) (hp : ∀ i ≤ T, 3^i ≤ B*2^(p i))
    (hb : OneBlock X X' p p' T a j H B g ℓ) :
    j ≤ T ∧ (X 0-X' 0).natAbs ≤ H ∧ (2:ℤ)^a ∣ X 0-X' 0 ∧
    (3:ℤ)^j ∣ 2^(p T)*(X T-X' T) - 3^T*(X 0-X' 0) ∧
    H*3^(T-j)*2^(2*g) ≤ 2^a*2^(p T+ℓ) := by
  rcases hb with ⟨rfl,s,z,rfl,hd,hz,hg⟩ | ⟨i,b,hi,ht,rfl,rfl,pref,suff,hd,hg⟩
  · refine ⟨Nat.zero_le _, ?_, ⟨z, hd⟩, by simp, ?_⟩
    · rw [hd, Int.natAbs_mul, Int.natAbs_pow, pow_add]
      exact Nat.mul_le_mul_left _ hz
    · rw [Nat.sub_zero]
      calc
        _ ≤ 2^(a+s)*(B*2^(p T))*2^(2*g) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hp T le_rfl))
        _ = 2^a*(2^(p T)*(B*2^s*2^(2*g))) := by rw [pow_add]; ring
        _ ≤ 2^a*(2^(p T)*2^ℓ) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hg)
        _ = _ := by rw [pow_add]
  · refine ⟨Nat.sub_le _ _, hd, gap_prefix h h' i (by omega) pref, gap_suffix h h' b ht suff, ?_⟩
    rw [Nat.sub_sub_self ht]
    have hbpow : (3:ℕ)^b = 3^i * 3^(b-i) := by rw [← pow_add, Nat.add_sub_of_le hi]
    calc
      _ = H*(3^i * 3^(b-i))*2^(2*g) := by rw [← hbpow]
      _ ≤ 2^(p T)*(B*2^(p i)*3^(b-i))*2^(2*g) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hH (Nat.mul_le_mul_right _ (hp i (by omega))))
      _ = 2^(p i)*(2^(p T)*(B*3^(b-i)*2^(2*g))) := by ring
      _ ≤ 2^(p i)*(2^(p T)*2^ℓ) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hg)
      _ = _ := by rw [pow_add]


/-- This is the finite implication used for conditional injectivity at one axis. -/
theorem axis_injective (subspace : ThreePlace) (r : ℕ) (hr : 0 < r) :
    ∃ C : ℕ, ∀ (T a j H B g ℓ M : ℕ) (X X' : ℕ → ℤ) (p p' : ℕ → ℕ),
      Path T X p → Path T X' p' → p T=p' T →
      (∀ i ≤ T, 3^i ≤ B*2^(p i)) →
      (∀ i < T, 2^(p i) ≤ B*3^i) →
      (∀ i < T, 2^(p' i) ≤ B*3^i) →
      H ≤ 2^(p T) → 0 < ℓ →
      B*T ≤ 2^g → 3^T*(H+B*T) ≤ 2^(g*r) →
      (M:ℤ) ∣ X 0-X' 0 → C*(B*T) < M →
      OneBlock X X' p p' T a j H B g ℓ →
      (2:ℤ)^ℓ ∣ X T-X' T → X 0=X' 0 := by
  obtain ⟨C,hc⟩ := separation subspace r hr
  refine ⟨C, ?_⟩
  intro T a j H B g ℓ M X X' p p' h h' hP hlo hup hup' hh hℓ hl hht hM hC hb hw
  obtain ⟨hj,hd,ha,hsuf,hs⟩ := block_data h h' a j H B g ℓ hh hlo hb
  have bound : H < 2^(p T + ℓ) :=
    lt_of_le_of_lt hh (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
  exact sub_eq_zero.mp (hc _ _ T (p T) a ℓ j H (B*T) M hj hd bound hM hC ha hw
    hsuf (affine_error h h' B hup hup' hP) (slack _ _ _ _ _ _ _ _ _ hl hht hs))


end ErasureCheck

/-! ## Entropy -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace ErasureEntropy

variable {Ω A B C : Type} [Fintype Ω]

def mass (w : Ω → ℝ) (X : Ω → A) (a : A) : ℝ :=
  ∑ i, if X i = a then w i else 0

def H (w : Ω → ℝ) (X : Ω → A) : ℝ :=
  -∑ i, w i * Real.log (mass w X (X i))

def joinObs (X : Ω → A) (Y : Ω → B) : Ω → A × B := fun i => (X i, Y i)

def givenH (w : Ω → ℝ) (X : Ω → A) (Y : Ω → B) : ℝ :=
  H w (joinObs X Y) - H w Y

theorem mass_nonneg {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i) (X : Ω → A) (a : A) :
    0 ≤ mass w X a := by
  exact sum_nonneg (fun i _ => by split <;> simp [hw])

theorem mass_pos {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i) (X : Ω → A) {i : Ω}
    (hi : 0 < w i) : 0 < mass w X (X i) := by
  unfold mass
  apply lt_of_lt_of_le hi
  have hb := Finset.single_le_sum (f := fun j => if X j = X i then w j else 0)
    (fun j (_ : j ∈ univ) => by split <;> simp [hw]) (mem_univ i)
  simpa using hb

theorem push [Fintype A] (w : Ω → ℝ) (X : Ω → A) (f : A → ℝ) :
    ∑ i, w i * f (X i) = ∑ a, mass w X a * f a := by
  simp only [mass, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

theorem total [Fintype A] (w : Ω → ℝ) (X : Ω → A) :
    ∑ a, mass w X a = ∑ i, w i := by
  simpa using (push w X (fun _ => 1)).symm

theorem marginal [Fintype A] (w : Ω → ℝ) (X : Ω → A) (Y : Ω → B) (b : B) :
    ∑ a, mass w (joinObs X Y) (a,b) = mass w Y b := by
  simp only [mass, joinObs, Prod.mk.injEq]
  rw [Finset.sum_comm]
  simp [ite_and]

/-- Cross-entropy inequality for an arbitrary comparison mass with no larger total.
    Inputs with zero weight are permitted. -/
theorem compare_mass [Fintype A] {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i)
    (X : Ω → A) (q : A → ℝ) (hq : ∀ a, 0 ≤ q a) (hsupp : ∀ a, 0 < mass w X a → 0 < q a)
    (ht : ∑ a, q a ≤ ∑ i, w i) :
    ∑ i, w i * (Real.log (q (X i)) - Real.log (mass w X (X i))) ≤ 0 := by
  rw [push w X (fun a => Real.log (q a) - Real.log (mass w X a))]
  calc
    _ ≤ ∑ a, (q a - mass w X a) := by
      apply sum_le_sum
      intro a _
      rcases (mass_nonneg hw X a).eq_or_lt with hm | hm
      · rw [← hm, zero_mul, sub_zero]
        exact hq a
      have hz := hsupp a hm
      have hb := Real.log_le_sub_one_of_pos (div_pos hz hm)
      rw [Real.log_div hz.ne' hm.ne'] at hb
      have hc := mul_le_mul_of_nonneg_left hb hm.le
      rwa [mul_sub _ (q a / mass w X a), mul_div_cancel₀ _ hm.ne', mul_one] at hc
    _ ≤ 0 := by rw [sum_sub_distrib, total]; exact sub_nonpos.mpr ht


theorem mass_mono {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i) (X : Ω → A)
    (Y : Ω → B) (a : A) (b : B) (h : ∀ i, X i = a → Y i = b) :
    mass w X a ≤ mass w Y b := by
  unfold mass
  apply sum_le_sum
  intro i _
  by_cases hi : X i = a
  · simp [hi, h i hi]
  · simp only [ite_eq_right hi]
    split <;> simp [hw]

/-- Conditioning on Y is stronger than conditioning on an arbitrary function of Y.
    This proof starts with the masses. There is no independence premise. -/
theorem reduces [Fintype A] [Fintype B] {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i)
    (X : Ω → A) (Y : Ω → B) (g : B → C) :
    givenH w X Y ≤ givenH w X (g ∘ Y) := by
  let Z := g ∘ Y
  let q : A × B → ℝ := fun ab =>
    mass w (joinObs X Z) (ab.1, g ab.2) * mass w Y ab.2 / mass w Z (g ab.2)
  have hq : ∀ a, 0 ≤ q a := fun _ =>
    div_nonneg (mul_nonneg (mass_nonneg hw _ _) (mass_nonneg hw _ _)) (mass_nonneg hw _ _)
  have hpos : ∀ a, 0 < mass w (joinObs X Y) a → 0 < q a := by
    rintro ⟨a,b⟩ hab
    have h1 := lt_of_lt_of_le hab (mass_mono hw (joinObs X Y) (joinObs X Z) (a,b) (a,g b)
      (by intro i hi; simp [joinObs] at hi; simp [joinObs, Z, hi.1, hi.2]))
    have h2 := lt_of_lt_of_le hab (mass_mono hw (joinObs X Y) Y (a,b) b
      (by intro i hi; simp [joinObs] at hi; exact hi.2))
    have h3 := lt_of_lt_of_le h2 (mass_mono hw Y Z b (g b) (by intro i hi; simp [Z,hi]))
    exact div_pos (mul_pos h1 h2) h3
  have htot : ∑ ab, q ab ≤ ∑ i, w i := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, ← total w Y]
    apply sum_le_sum
    intro b _
    simp only [q, div_eq_mul_inv, ← Finset.sum_mul, marginal]
    by_cases h0 : mass w Z (g b) = 0
    · simpa [h0] using mass_nonneg hw Y b
    · rw [← div_eq_mul_inv, mul_comm, mul_div_cancel_right₀ _ h0]
  have hc := compare_mass hw (joinObs X Y) q hq hpos htot
  have he : ∀ i : Ω, w i * (Real.log (q (joinObs X Y i)) -
      Real.log (mass w (joinObs X Y) (joinObs X Y i))) =
      w i * Real.log (mass w (joinObs X Z) (joinObs X Z i)) +
      w i * Real.log (mass w Y (Y i)) - w i * Real.log (mass w Z (Z i)) -
      w i * Real.log (mass w (joinObs X Y) (joinObs X Y i)) := by
    intro i
    rcases (hw i).eq_or_lt with h0 | hi
    · simp [← h0]
    have h1 := mass_pos hw (joinObs X Z) hi
    have h2 := mass_pos hw Y hi
    have h3 := mass_pos hw Z hi
    rw [show q (joinObs X Y i) =
       mass w (joinObs X Z) (joinObs X Z i) * mass w Y (Y i) / mass w Z (Z i) by rfl,
      Real.log_div (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne']
    ring
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hc
  change givenH w X Y ≤ givenH w X Z
  unfold givenH H
  linarith


theorem same_partition (w : Ω → ℝ) (X : Ω → A) (Y : Ω → B)
    (h : ∀ i j, X i=X j ↔ Y i=Y j) :
    H w X = H w Y := by
  unfold H
  congr 1
  apply sum_congr rfl
  intro i _
  have he : mass w X (X i) = mass w Y (Y i) := by
    unfold mass
    apply sum_congr rfl
    intro j _
    simp only [h j i]
  rw [he]

variable {ι : Type} [Fintype ι]
def joint (X : ι → Ω → A) : Ω → ι → A := fun i t => X t i
def tc (w : Ω → ℝ) (X : ι → Ω → A) : ℝ :=
  (∑ i, H w (X i)) - H w (joint X)
def tcGiven (w : Ω → ℝ) (X : ι → Ω → A) (Y : Ω → B) : ℝ :=
  (∑ i, givenH w (X i) Y) - givenH w (joint X) Y

theorem conditional_charge [Fintype A] [Fintype B]
    {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i) (X : ι → Ω → A) (Y : ι → Ω → B) :
    tcGiven w X (joint Y) ≤ tc w (fun i => joinObs (X i) (Y i)) - tc w Y := by
  have hsum : (∑ i, givenH w (X i) (joint Y)) ≤ ∑ i, givenH w (X i) (Y i) := by
    apply sum_le_sum
    intro i _
    exact reduces hw (X i) (joint Y) (fun v => v i)
  have heq : H w (joint (fun i => joinObs (X i) (Y i))) =
      H w (joinObs (joint X) (joint Y)) := by
    apply same_partition
    intro i j
    simp only [joint, joinObs, funext_iff, Prod.mk.injEq, forall_and]
  unfold tcGiven tc
  rw [heq]
  simp only [givenH, sum_sub_distrib] at hsum ⊢
  linarith

/-- The prefix accumulated by each axis contains exactly its former prefix
    and the current window. The joint law can be arbitrarily dependent. -/
theorem telescoping [Fintype A] [Fintype B]
    {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i) (X : ℕ → ι → Ω → A) (Y : ℕ → ι → Ω → B)
    (n : ℕ)
    (h : ∀ t < n, ∀ (i : ι) (u v : Ω), Y (t+1) i u = Y (t+1) i v ↔
      X t i u = X t i v ∧ Y t i u = Y t i v) :
    (∑ t ∈ Finset.range n, tcGiven w (X t) (joint (Y t))) ≤ tc w (Y n) - tc w (Y 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step := conditional_charge hw (X n) (Y n)
    have hn := h n (Nat.lt_succ_self n)
    have ht : tc w (Y (n+1)) = tc w (fun i => joinObs (X n i) (Y n i)) := by
      unfold tc
      congr 1
      · apply sum_congr rfl
        intro i _
        apply same_partition
        intro u v
        simp only [joinObs, Prod.mk.injEq, hn]
      · apply same_partition
        intro u v
        simp only [joint, joinObs, funext_iff, Prod.mk.injEq, hn]
    have earlier := ih (fun t ht => h t (by omega))
    rw [sum_range_succ, ht]
    linarith


def record (X : ι → Ω → A) (s : Finset ι) : Ω → ι → Option A :=
  fun u i => if i ∈ s then some (X i u) else none

omit [Fintype Ω] [Fintype ι] in
theorem record_eq (X : ι → Ω → A) (s : Finset ι) (u v : Ω) :
    record X s u = record X s v ↔ ∀ i ∈ s, X i u=X i v := by
  constructor
  · intro h i hi
    have he := congrFun h i
    simpa [record, hi] using he
  · intro h
    funext i
    by_cases hi : i ∈ s
    · simp [record, hi, h i hi]
    · simp [record, hi]

theorem same_cond (w : Ω → ℝ) (X : Ω → A) (Y : Ω → B) (Z : Ω → C)
    (h : ∀ i j, X i=X j ↔ Y i=Y j) :
    givenH w X Z = givenH w Y Z := by
  unfold givenH
  rw [same_partition w (joinObs X Z) (joinObs Y Z) (by
    intro i j; simp only [joinObs, Prod.mk.injEq, h])]

theorem full_record (w : Ω → ℝ) (X : ι → Ω → A) (Z : Ω → B) :
    givenH w (record X univ) Z = givenH w (joint X) Z := by
  apply same_cond
  intro i j
  rw [record_eq]
  simp [joint, funext_iff]

omit [Fintype ι] in
theorem empty_record (w : Ω → ℝ) (X : ι → Ω → A) (Z : Ω → B) :
    givenH w (record X ∅) Z = 0 := by
  unfold givenH
  apply sub_eq_zero.mpr
  apply same_partition
  intro i j
  simp [joinObs, record_eq]

omit [Fintype ι] in
theorem insert_record (w : Ω → ℝ) (X : ι → Ω → A) (Z : Ω → B) (s : Finset ι) (i : ι) :
    givenH w (record X (insert i s)) Z - givenH w (record X s) Z =
    givenH w (X i) (joinObs (record X s) Z) := by
  have he : H w (joinObs (record X (insert i s)) Z) =
      H w (joinObs (X i) (joinObs (record X s) Z)) := by
    apply same_partition
    intro u v
    simp only [joinObs, Prod.mk.injEq, record_eq, Finset.forall_mem_insert, and_assoc]
  unfold givenH
  rw [he]
  ring

theorem subadd [Fintype A] [Fintype B] {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i)
    (X : ι → Ω → A) (Z : Ω → B) (s : Finset ι) :
    givenH w (record X s) Z ≤ ∑ i ∈ s, givenH w (X i) Z := by
  induction s using Finset.induction_on with
  | empty => simp [empty_record]
  | @insert i s hi ih =>
    have hb := reduces hw (X i) (joinObs (record X s) Z) Prod.snd
    change givenH w (X i) (joinObs (record X s) Z) ≤ givenH w (X i) Z at hb
    rw [← insert_record] at hb
    rw [sum_insert hi]
    linarith

theorem tcGiven_nonneg [Fintype A] [Fintype B] {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i)
    (X : ι → Ω → A) (Z : Ω → B) : 0 ≤ tcGiven w X Z := by
  have h := subadd hw X Z Finset.univ
  rw [full_record] at h
  exact sub_nonneg.mpr h

def privateH (w : Ω → ℝ) (X : ι → Ω → A) (Z : Ω → B) (i : ι) : ℝ :=
  givenH w (X i) (joinObs (record X (univ.erase i)) Z)

def dcGiven (w : Ω → ℝ) (X : ι → Ω → A) (Z : Ω → B) : ℝ :=
  givenH w (joint X) Z - ∑ i, privateH w X Z i

theorem erase_le_increment [Fintype A] [Fintype B] {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i)
    (X : ι → Ω → A) (Z : Ω → B) (s : Finset ι) (i : ι) (hi : i ∉ s) :
    privateH w X Z i ≤ givenH w (record X (insert i s)) Z - givenH w (record X s) Z := by
  rw [insert_record]
  let g : (ι → Option A) × B → (ι → Option A) × B :=
    fun p => ((fun j => if j ∈ s then p.1 j else none), p.2)
  have eq : g ∘ (joinObs (record X (univ.erase i)) Z) = joinObs (record X s) Z := by
    funext u
    apply Prod.ext
    · funext j
      by_cases hj : j ∈ s
      · have hh : j ≠ i := by intro he; subst j; contradiction
        simp [g, joinObs, record, hj, hh]
      · simp [g, joinObs, record, hj]
    · rfl
  have h := reduces hw (X i) (joinObs (record X (univ.erase i)) Z) g
  rw [eq] at h
  exact h


theorem private_increment [Fintype A] [Fintype B] {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i)
    (X : ι → Ω → A) (Z : Ω → B) (s t : Finset ι) (hd : Disjoint s t) :
    (∑ i ∈ s, privateH w X Z i) ≤
      givenH w (record X (s ∪ t)) Z - givenH w (record X t) Z := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hp := Finset.disjoint_insert_left.mp hd
    have hnot : i ∉ s ∪ t := by simp [hi, hp.1]
    have step := erase_le_increment hw X Z (s ∪ t) i hnot
    rw [sum_insert hi, Finset.insert_union]
    linarith [ih hp.2]

theorem dcGiven_nonneg [Fintype A] [Fintype B] {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i)
    (X : ι → Ω → A) (Z : Ω → B) : 0 ≤ dcGiven w X Z := by
  have h := private_increment hw X Z univ ∅ (by simp)
  simp only [Finset.union_empty, full_record, empty_record, sub_zero] at h
  exact sub_nonneg.mpr h

theorem compare_correlations [Fintype A] [Fintype B] {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i)
    (X : ι → Ω → A) (Z : Ω → B) :
    tcGiven w X Z ≤ ((Fintype.card ι : ℝ)-1) * dcGiven w X Z := by
  have hb : ∀ i, givenH w (X i) Z - privateH w X Z i ≤ dcGiven w X Z := by
    intro i
    have hp := private_increment hw X Z (univ.erase i) {i} (by simp)
    have hu : univ.erase i ∪ {i} = univ := by ext j; simp
    have he : givenH w (record X {i}) Z = givenH w (X i) Z := by
      apply same_cond
      intro a b
      simp [record_eq]
    rw [hu, full_record, he] at hp
    have hsum := Finset.sum_erase_add univ (privateH w X Z) (mem_univ i)
    unfold dcGiven
    linarith
  have hh := sum_le_sum (s := univ) (fun i _ => hb i)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ] at hh
  unfold tcGiven
  have he : dcGiven w X Z = givenH w (joint X) Z - ∑ i, privateH w X Z i := rfl
  linarith

theorem givenH_nonneg {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i)
    (X : Ω → A) (Y : Ω → B) : 0 ≤ givenH w X Y := by
  unfold givenH H
  apply sub_nonneg.mpr
  apply neg_le_neg
  apply sum_le_sum
  intro i _
  rcases (hw i).eq_or_lt with h0 | hi
  · simp [← h0]
  apply mul_le_mul_of_nonneg_left _ hi.le
  apply Real.log_le_log (mass_pos hw (joinObs X Y) hi)
  exact mass_mono hw _ _ _ _ (fun j h => congrArg Prod.snd h)

theorem remove_class {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i)
    (X : Ω → A) (Z : Ω → B) (D : Ω → C) :
    givenH w X Z ≤ givenH w X (joinObs D Z) + givenH w D Z := by
  have h := givenH_nonneg hw D (joinObs X Z)
  have he : H w (joinObs D (joinObs X Z)) = H w (joinObs X (joinObs D Z)) := by
    apply same_partition
    intro i j
    simp only [joinObs, Prod.mk.injEq]
    tauto
  unfold givenH at *
  rw [he] at h
  linarith

theorem class_cost [Fintype A] [Fintype B] [Fintype C] {w : Ω → ℝ}
    (hw : ∀ i, 0 ≤ w i) (X : ι → Ω → A) (Z : Ω → B) (D : Ω → C) :
    tcGiven w X (joinObs D Z) ≤ tcGiven w X Z + givenH w D Z := by
  have hb : (∑ i, givenH w (X i) (joinObs D Z)) ≤ ∑ i, givenH w (X i) Z := by
    apply sum_le_sum
    intro i _
    exact reduces hw (X i) (joinObs D Z) Prod.snd
  unfold tcGiven
  linarith [remove_class hw (joint X) Z D]


end ErasureEntropy
end

/-! ## Info -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace ErasureEntropy
variable {Ω A B C : Type} [Fintype Ω]

/-- Masses in this development are on arbitrary finite spaces. -/
structure Law (w : Ω → ℝ) : Prop where
  nn : ∀ i, 0 ≤ w i
  one : ∑ i, w i = 1

variable {w : Ω → ℝ}

theorem gap_mass [Fintype A] {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i)
    (X : Ω → A) (q : A → ℝ) (hq : ∀ a, 0 ≤ q a) (hsupp : ∀ a, 0 < mass w X a → 0 < q a)
 :
    ∑ i, w i * (Real.log (q (X i)) - Real.log (mass w X (X i))) ≤ (∑ a, q a) - ∑ i, w i := by
  rw [push w X (fun a => Real.log (q a) - Real.log (mass w X a))]
  calc
    _ ≤ ∑ a, (q a - mass w X a) := by
      apply sum_le_sum
      intro a _
      rcases (mass_nonneg hw X a).eq_or_lt with hm | hm
      · rw [← hm, zero_mul, sub_zero]
        exact hq a
      have hz := hsupp a hm
      have hb := Real.log_le_sub_one_of_pos (div_pos hz hm)
      rw [Real.log_div hz.ne' hm.ne'] at hb
      have hc := mul_le_mul_of_nonneg_left hb hm.le
      rwa [mul_sub _ (q a / mass w X a), mul_div_cancel₀ _ hm.ne', mul_one] at hc
    _ = _ := by rw [sum_sub_distrib, total]

theorem law_nonempty (hw : Law w) : Nonempty Ω := by
  by_contra! h
  have hh := hw.one
  simp at hh

theorem lower_H (hw : ∀ i, 0 ≤ w i) (X : Ω → A) (Y : Ω → B)
    (h : ∀ u v, Y u = Y v → X u = X v) : H w X ≤ H w Y := by
  unfold H
  apply neg_le_neg
  refine sum_le_sum fun i _ => ?_
  rcases (hw i).eq_or_lt with h0 | hi
  · simp [← h0]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (mass_pos hw Y hi)
    (mass_mono hw _ _ _ _ (fun j => h j i))) hi.le

theorem lower_given (hw : ∀ i, 0 ≤ w i) (X : Ω → A) (Y : Ω → B)
    (Z : Ω → C) (h : ∀ u v, Z u = Z v → Y u = Y v → X u = X v) :
    givenH w X Z ≤ givenH w Y Z := by
  unfold givenH
  apply sub_le_sub <;> [skip; exact le_rfl]
  exact lower_H hw (joinObs X Z) (joinObs Y Z) (by
    intro u v he
    simp only [joinObs, Prod.mk.injEq] at he ⊢
    exact ⟨h u v he.2 he.1, he.2⟩)

/-- Replace any observation by one taking values in the finite sample space. -/
def canon (X : Ω → A) (i : Ω) : Ω :=
  Classical.choose (show ∃ u, X u = X i from ⟨i, rfl⟩)

omit [Fintype Ω] in
theorem canon_correct (X : Ω → A) (i : Ω) : X (canon X i) = X i :=
  Classical.choose_spec (show ∃ u, X u = X i from ⟨i, rfl⟩)

omit [Fintype Ω] in
theorem canon_eq (X : Ω → A) (u v : Ω) : canon X u = canon X v ↔ X u = X v := by
  constructor
  · intro h
    rw [← canon_correct X u, ← canon_correct X v, h]
  · intro h
    unfold canon
    congr 1
    funext i
    rw [h]

theorem given_same_right (X : Ω → A) (Y : Ω → B) (Z : Ω → C)
    (h : ∀ u v, Y u = Y v ↔ Z u = Z v) :
    givenH w X Y = givenH w X Z := by
  have he : H w (joinObs X Y) = H w (joinObs X Z) :=
    same_partition w _ _ (by intro i j; simp only [joinObs, Prod.mk.injEq, h])
  unfold givenH
  rw [he, same_partition w Y Z h]

theorem refine_condition (hw : ∀ i, 0 ≤ w i) (X : Ω → A) (Y : Ω → B) (Z : Ω → C)
    (h : ∀ u v, Y u = Y v → Z u = Z v) : givenH w X Y ≤ givenH w X Z := by
  have he : Z ∘ canon Y = Z := funext (fun u => h _ _ (canon_correct Y u))
  rw [← same_cond w (canon X) X Y (canon_eq X),
      ← same_cond w (canon X) X Z (canon_eq X),
      ← given_same_right (w:=w) (canon X) (canon Y) Y (canon_eq Y)]
  simpa only [he] using reduces hw (canon X) (canon Y) Z

theorem Hcard [Fintype A] (hw : Law w) (X : Ω → A) :
    H w X ≤ Real.log (Fintype.card A) := by
  obtain ⟨x⟩ := law_nonempty hw
  let _ : Nonempty A := ⟨X x⟩
  have hc : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h := compare_mass hw.nn X (fun _ => (Fintype.card A:ℝ)⁻¹)
    (fun _ => by positivity) (fun _ _ => by positivity) (by
      rw [hw.one, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc.ne'])
  simp only [Real.log_inv, mul_sub, sum_sub_distrib, ← sum_mul, hw.one, one_mul] at h
  unfold H
  linarith

theorem Hrange (hw : Law w) (X : Ω → A) (s : Finset A)
    (hs : ∀ i, X i ∈ s) : H w X ≤ Real.log s.card := by
  let X' := fun i => (⟨X i, hs i⟩ : s)
  have hh := Hcard hw X'
  rw [Fintype.card_coe] at hh
  exact (lower_H hw.nn X X' (fun _ _ h => congrArg Subtype.val h)).trans hh

theorem Hconstant (hw : Law w) (X : Ω → A) (h : ∀ i j, X i=X j) :
    H w X = 0 := by
  have hm : ∀ i, mass w X (X i) = 1 := by
    intro i
    unfold mass
    apply Eq.trans _ hw.one
    apply sum_congr rfl
    intro j _
    exact ite_eq_left (h j i)
  simp [H,hm]

theorem given_upper (hw : Law w) (X : Ω → A) (Y : Ω → B) :
    givenH w X Y ≤ H w X := by
  let t : Ω → Unit := fun _ => ()
  have e := refine_condition hw.nn X Y t (fun _ _ _ => rfl)
  have h := same_partition w (joinObs X t) X (by intro i j; simp [joinObs,t])
  unfold givenH at *
  rwa [h, Hconstant hw t (fun _ _ => rfl), sub_zero] at e

def slice (w : Ω → ℝ) (Y : Ω → B) (b : B) (i : Ω) :=
  (if Y i = b then w i else 0) / mass w Y b

theorem slice_law (hw : Law w) (Y : Ω → B) (b : B) (hb : 0 < mass w Y b) :
    Law (slice w Y b) := by
  constructor
  · intro i
    apply div_nonneg _ hb.le
    split <;> simp [hw.nn]
  · simp only [slice, div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hb.ne'

theorem slice_mass (X : Ω → A) (Y : Ω → B) (b : B) (a : A) :
    mass (slice w Y b) X a = mass w (joinObs X Y) (a,b) / mass w Y b := by
  unfold mass
  simp only [slice, mass, div_eq_mul_inv, Finset.sum_mul, joinObs, Prod.mk.injEq]
  apply sum_congr rfl
  intro i _
  by_cases hi : X i = a <;> simp [hi]

theorem slicing [Fintype B] (hw : Law w) (X : Ω → A) (Y : Ω → B) :
    givenH w X Y = ∑ b, mass w Y b * H (slice w Y b) X := by
  simp only [givenH, H, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := (univ : Finset B))]
  rw [show ∀ a b : ℝ, -a - -b = -(a-b) from fun a b => by ring, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  symm
  rw [Finset.sum_eq_single (Y i)]
  · rcases (hw.nn i).eq_or_lt with hz | hi
    · simp [slice, ← hz]
    · have hy := mass_pos hw.nn Y hi
      have hx := mass_pos hw.nn (joinObs X Y) hi
      rw [slice_mass]
      change mass w Y (Y i) * (slice w Y (Y i) i *
        Real.log (mass w (joinObs X Y) (joinObs X Y i) / mass w Y (Y i))) = _
      rw [Real.log_div hx.ne' hy.ne']
      simp only [slice, ite_true]
      field_simp
  · intro b _ hne
    simp [slice, Ne.symm hne]
  · simp

variable {ι : Type} [Fintype ι]

theorem mix_bound [Fintype B] (hw : Law w) (X : ι → Ω → A) (Y : Ω → B)
    (c d : ℝ) (h : ∀ u : Ω → ℝ, Law u → H u (joint X) ≤ c + d * tc u X) :
    givenH w (joint X) Y ≤ c + d * tcGiven w X Y := by
  have hg : tcGiven w X Y = ∑ b, mass w Y b * tc (slice w Y b) X := by
    simp only [tcGiven, tc, slicing hw, mul_sub, sum_sub_distrib, mul_sum]
    rw [sum_comm (s := (univ:Finset ι))]
  rw [slicing hw,hg]
  calc
    _ ≤ ∑ b, mass w Y b * (c + d * tc (slice w Y b) X) := by
      apply sum_le_sum
      intro b _
      rcases (mass_nonneg hw.nn Y b).eq_or_lt with h0 | hp
      · simp [← h0]
      · exact mul_le_mul_of_nonneg_left (h _ (slice_law hw Y b hp)) hp.le
    _ = _ := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, total, hw.one, one_mul]
      simp only [Finset.mul_sum, mul_left_comm]

theorem tc_const (hw : Law w) (X : ι → Ω → A) (h : ∀ i u v, X i u=X i v) :
    tc w X = 0 := by
  have h0 := Hconstant hw (joint X) (by intro u v; funext i; exact h i u v)
  simp only [tc, h0, fun i => Hconstant hw (X i) (h i), sum_const_zero, sub_zero]

theorem tc_append [Fintype A] [Fintype B] (hw : Law w)
    (X : ι → Ω → A) (Y : ι → Ω → B) (Z : ι → Ω → C)
    (h : ∀ i u v, Z i u=Z i v ↔ X i u=X i v ∧ Y i u=Y i v) :
    tcGiven w X (joint Y) ≤ tc w Z - tc w Y := by
  have ht : tc w Z = tc w (fun i => joinObs (X i) (Y i)) := by
    unfold tc
    congr 1
    · apply sum_congr rfl
      intro i _
      apply same_partition
      intro u v
      simp only [joinObs, Prod.mk.injEq, h]
    · apply same_partition
      intro u v
      simp only [joint, joinObs, funext_iff, Prod.mk.injEq,h]
  rw [ht]
  exact conditional_charge hw.nn X Y
end ErasureEntropy
end

/-! ## Residues -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace ErasureEntropy

variable {ι : Type} {B : ℕ} [NeZero B]

/-- A nonempty set of residues stable under translation by a unit is the whole group. -/
theorem cycle_full (s : Finset (ZMod B)) (hs : s.Nonempty) (u : ZMod B) (hu : IsUnit u)
    (closed : ∀ a ∈ s, u+a ∈ s) : s = univ := by
  obtain ⟨a,ha⟩ := hs
  have hi : ∀ n : ℕ, (n : ZMod B)*u + a ∈ s := by
    intro n
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_comm _ u, add_assoc]
      exact closed _ ih
  obtain ⟨v,hv⟩ := hu.exists_left_inv
  apply eq_univ_of_forall
  intro x
  have h := hi ((x-a)*v).val
  rwa [ZMod.natCast_zmod_val, mul_assoc, hv, mul_one, sub_add_cancel] at h

def sums (d : ι → ZMod B) (s : Finset ι) : Finset (ZMod B) :=
  s.powerset.image fun t => ∑ i ∈ t, d i

omit [NeZero B] in
theorem sums_mem (d : ι → ZMod B) (s : Finset ι) {x : ZMod B} :
    x ∈ sums d s ↔ ∃ t ⊆ s, ∑ i ∈ t, d i = x := by
  simp only [sums, mem_image, mem_powerset]

theorem sums_growth (d : ι → ZMod B) (s : Finset ι) (h : ∀ i ∈ s, IsUnit (d i))
    (hsmall : sums d s ≠ univ) : s.card < (sums d s).card := by
  induction s using Finset.induction_on with
  | empty => simp [sums]
  | @insert i s hi ih =>
    have he : sums d s ⊆ sums d (insert i s) := by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := (sums_mem _ _).mp hx
      exact (sums_mem _ _).mpr ⟨t, ht.trans (subset_insert _ _), rfl⟩
    have lt : sums d s ⊂ sums d (insert i s) := by
      refine ⟨he, ?_⟩
      intro hback
      have hem : (sums d s).Nonempty :=
        ⟨0,(sums_mem _ _).mpr ⟨∅,empty_subset _,sum_empty⟩⟩
      have full : sums d s = univ := by
        apply cycle_full _ hem _ (h i (mem_insert_self i s))
        intro x hx
        obtain ⟨t,ht,rfl⟩ := (sums_mem _ _).mp hx
        apply hback
        apply (sums_mem _ _).mpr
        exact ⟨insert i t, insert_subset_insert i ht,
          sum_insert (fun hit => hi (ht hit))⟩
      apply hsmall
      exact (Subset.antisymm he hback).symm.trans full
    have hs : sums d s ≠ univ := by
      intro eq
      exact lt.2 (eq.symm ▸ subset_univ _)
    have hprev := ih (fun a ha => h _ (mem_insert_of_mem ha)) hs
    have hlt := card_lt_card lt
    rw [card_insert_of_notMem hi]
    omega

theorem all_sums (d : ι → ZMod B) (s : Finset ι) (h : ∀ i ∈ s, IsUnit (d i))
    (hc : B ≤ s.card) (z : ZMod B) : ∃ t ⊆ s, ∑ i ∈ t, d i = z := by
  by_cases hx : sums d s = univ
  · exact (sums_mem _ _).mp (hx.symm ▸ mem_univ z)
  have hu := sums_growth d s h hx
  have hi : (sums d s).card ≤ B := by simpa [ZMod.card] using card_le_univ (sums d s)
  omega

def side (a : ZMod B) : Bool := decide (Odd a.val)

theorem unit_of_sides {K : ℕ} (u v : ZMod (2^K)) (h : side u ≠ side v) :
    IsUnit (u-v) := by
  rw [← ZMod.natCast_zmod_val (u-v)]
  apply (ZMod.isUnit_iff_coprime _ _).mpr
  apply Nat.Coprime.pow_right
  apply Nat.coprime_two_right.mpr
  by_contra he
  have hk : 0 < K := by
    by_contra! hh
    have hz : K = 0 := by omega
    subst K
    have hz : u=v := by
      exact Subsingleton.elim (α:=ZMod 1) u v
    exact h (congrArg _ hz)
  have div : 2 ∣ 2^K := dvd_pow_self _ hk.ne'
  let f := ZMod.castHom div (ZMod 2)
  have ev : (↑(u-v).val : ZMod 2) = 0 := by
    have hh : Even (u-v).val := by simpa using he
    obtain ⟨n,hn⟩ := hh
    rw [hn, Nat.cast_add]
    have h2 : (2:ZMod 2) = 0 := by decide
    rw [← two_mul, h2, zero_mul]
  have hc (x : ZMod (2^K)) : f x = (↑x.val : ZMod 2) := by
    have hh := map_natCast f x.val
    rw [ZMod.natCast_zmod_val] at hh
    exact hh
  have eq : (↑u.val : ZMod 2) = ↑v.val := by
    apply sub_eq_zero.mp
    calc
      _ = f (u-v) := by rw [map_sub,hc,hc]
      _ = _ := (hc _).trans ev
  have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp eq
  unfold Nat.ModEq at hm
  exact h (by simp [side,Nat.odd_iff,hm])
end ErasureEntropy
end

/-! ## ProductMass -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace ErasureEntropy
variable {Ω A B C : Type} [Fintype Ω]

variable {ι : Type} [Fintype ι] {w : Ω → ℝ}

theorem hole_penalty [Fintype A] (hw : Law w) (X : ι → Ω → A)
    (absent : ι → A) (h : ∀ t, 0 < w t → joint X t ≠ absent) :
    (∏ i, mass w (X i) (absent i)) ≤ tc w X := by
  let q : (ι → A) → ℝ := fun a => ∏ i, mass w (X i) (a i)
  let q' := fun a => if a=absent then (0:ℝ) else q a
  have hsum : (∑ a, q a) = 1 := by
    unfold q
    rw [← Fintype.prod_sum (fun i => mass w (X i))]
    simp [total, hw.one]
  have hs : (∑ a, q' a) = 1 - q absent := by
    have he : ∀ a, q' a = q a - (if a=absent then q a else 0) := by
      intro a
      by_cases ha : a = absent <;> simp [q',ha]
    simp only [he, sum_sub_distrib, hsum]
    simp
  have hq : ∀ a, 0 ≤ q' a := by
    intro a
    unfold q'
    split
    · exact le_rfl
    · exact prod_nonneg (fun _ _ => mass_nonneg hw.nn _ _)
  have hn : ∀ a, 0 < mass w (joint X) a → 0 < q' a := by
    intro a ha
    have hne : a ≠ absent := by
      rintro rfl
      apply not_le.mpr ha
      unfold mass
      apply sum_nonpos
      intro i _
      split
      · rename_i he
        exact le_of_not_gt (fun hi => h i hi he)
      · exact le_rfl
    simp only [q', ite_eq_right hne]
    apply prod_pos
    intro i _
    exact lt_of_lt_of_le ha (mass_mono hw.nn (joint X) (X i) a (a i)
      (fun _ he => congrFun he i))
  have hc := gap_mass hw.nn (joint X) q' hq hn
  have he : ∀ i, w i * Real.log (q' (joint X i)) =
      ∑ j, w i * Real.log (mass w (X j) (X j i)) := by
    intro i
    rcases (hw.nn i).eq_or_lt with h0 | hi
    · simp [← h0]
    simp only [q',ite_eq_right (h i hi),q,joint]
    rw [Real.log_prod (fun j _ => (mass_pos hw.nn (X j) hi).ne'),Finset.mul_sum]
  simp only [mul_sub, sum_sub_distrib, he, hs, hw.one] at hc
  rw [Finset.sum_comm] at hc
  unfold tc H
  rw [Finset.sum_neg_distrib]
  change q absent ≤ _
  linarith

theorem entropy_binary (hw : Law w) (X : Ω → Bool) (b : Bool) :
    H w X = Real.negMulLog (mass w X b) + Real.negMulLog (1-mass w X b) := by
  have hs := total w X
  rw [hw.one, Fintype.sum_bool] at hs
  unfold H
  rw [push w X (fun a => Real.log (mass w X a)),Fintype.sum_bool]
  cases b
  · rw [show 1 - mass w X false = mass w X true by linarith]
    simp only [Real.negMulLog_eq_neg]
    ring
  · rw [show 1 - mass w X true = mass w X false by linarith]
    simp only [Real.negMulLog_eq_neg]
    ring

/-- A small atom of a two-point distribution forces arbitrarily small entropy. -/
theorem binary_threshold (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ p : ℝ, 0 ≤ p →
      ε ≤ Real.negMulLog p + Real.negMulLog (1-p) → η ≤ p := by
  have hc : Continuous (fun p : ℝ => Real.negMulLog p + Real.negMulLog (1-p)) :=
    Real.continuous_negMulLog.add
      (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))
  obtain ⟨δ,hd,hu⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=0)) ε hε
  refine ⟨δ,hd,?_⟩
  intro p hp h
  by_contra! hlt
  have hh := hu (x:=p) (by simpa [Real.dist_eq, abs_of_nonneg hp] using hlt)
  simp only [sub_zero,Real.negMulLog_one, Real.negMulLog_zero, add_zero, Real.dist_eq] at hh
  exact not_le.mpr hh (h.trans (le_abs_self _))

theorem mass_comp [Fintype A] (X : Ω → A) (f : A → Bool) (b : Bool) :
    mass w (f ∘ X) b = ∑ a, (if f a=b then mass w X a else 0) := by
  have hh := push w X (fun a => if f a=b then (1:ℝ) else 0)
  simp only [mul_ite, mul_one, mul_zero] at hh
  refine Eq.trans ?_ hh
  unfold mass
  apply sum_congr rfl
  intro i _
  by_cases he : f (X i) = b <;> simp [he]

theorem heavy_fibre [Fintype A] (hw : Law w) (X : Ω → A) (f : A → Bool) (b : Bool)
    (η : ℝ) (hη : 0 < η) (hc : η ≤ mass w (f ∘ X) b) :
    ∃ x, f x=b ∧ η / (Fintype.card A:ℝ) ≤ mass w X x := by
  obtain ⟨i⟩ := law_nonempty hw
  let _ : Nonempty A := ⟨X i⟩
  have hcard : 0 < (Fintype.card A:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [mass_comp] at hc
  by_contra! hnone
  have hh : (∑ a, (if f a=b then mass w X a else 0)) <
      ∑ _ : A, η / (Fintype.card A:ℝ) := by
    apply Finset.sum_lt_sum_of_nonempty univ_nonempty
    intro a _
    split
    · exact hnone a ‹_›
    · exact div_pos hη hcard
  rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hcard.ne'] at hh
  exact not_le.mpr hh hc

theorem heavy_any [Fintype A] (hw : Law w) (X : Ω → A) (η : ℝ)
    (hη : 0 < η) (h1 : η ≤ 1) :
    ∃ x, η / (Fintype.card A:ℝ) ≤ mass w X x := by
  have h := heavy_fibre hw X (fun _ => true) true η hη (by simp [mass,hw.one,h1])
  obtain ⟨x,_,hx⟩ := h
  exact ⟨x,hx⟩
end ErasureEntropy
end

/-! ## LocalBound -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace ErasureEntropy
variable {Ω A B C : Type} [Fintype Ω]

variable {ι : Type} [Fintype ι] {w : Ω → ℝ} {K : ℕ}

theorem replace_sum (u v : ι → ZMod (2^K)) (s : Finset ι)
    (h : ∀ i ∈ s, side (v i) ≠ side (u i))
    (hb : 2^K ≤ s.card) (z : ZMod (2^K)) :
    ∃ g : ι → ZMod (2^K), (∀ i, g i=u i ∨ g i=v i) ∧ ∑ i, g i = z := by
  obtain ⟨t,_,ht⟩ := all_sums (fun i => v i-u i) s
    (fun i hi => unit_of_sides _ _ (h i hi)) hb (z-∑ i, u i)
  refine ⟨fun i => u i + (if i ∈ t then v i-u i else 0), ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ t <;> simp [hi]
  · rw [sum_add_distrib, ← sum_filter]
    have he : univ.filter (fun i => i ∈ t) = t := by ext; simp
    rw [he,ht]
    abel

theorem enough_choices (hw : Law w) (X : ι → Ω → ZMod (2^K))
    (ε η : ℝ) (hη : 0 < η) (h1 : η ≤ 1)
    (small : ∀ p : ℝ, 0 ≤ p → ε ≤ Real.negMulLog p + Real.negMulLog (1-p) → η ≤ p)
    (s : Finset ι) (hs : ∀ i ∈ s, ε ≤ H w (side ∘ X i))
    (hc : 2^K ≤ s.card) (hole : ∃ z, ∀ t, 0 < w t → ∑ i, X i t ≠ z) :
    (η / (2:ℝ)^K) ^ Fintype.card ι ≤ tc w X := by
  let d := η/(2:ℝ)^K
  have hx : ∀ i, ∃ a b, d ≤ mass w (X i) a ∧ d ≤ mass w (X i) b ∧
      (i ∈ s → side b ≠ side a) := by
    intro i
    by_cases hi : i ∈ s
    · have hboth (b : Bool) : η ≤ mass w (side ∘ X i) b := by
        apply small _ (mass_nonneg hw.nn _ _)
        rw [← entropy_binary hw]
        exact hs i hi
      obtain ⟨u,hu,hu'⟩ := heavy_fibre hw (X i) side false η hη (hboth false)
      obtain ⟨v,hv,hv'⟩ := heavy_fibre hw (X i) side true η hη (hboth true)
      rw [ZMod.card, Nat.cast_pow, Nat.cast_ofNat] at hu' hv'
      exact ⟨u,v,hu',hv',fun _ => by simp [hu,hv]⟩
    · obtain ⟨u,hu⟩ := heavy_any hw (X i) η hη h1
      rw [ZMod.card,Nat.cast_pow,Nat.cast_ofNat] at hu
      exact ⟨u,u,hu,hu,fun hv => (hi hv).elim⟩
  choose u v hu hv h using hx
  obtain ⟨z,hz⟩ := hole
  obtain ⟨g,hg,he⟩ := replace_sum u v s h hc z
  have miss : ∀ t, 0 < w t → joint X t ≠ g := by
    intro t ht bad
    apply hz t ht
    rw [← he, ← bad]
    rfl
  apply le_trans _ (hole_penalty hw X g miss)
  change d^(Fintype.card ι) ≤ _
  rw [← Finset.card_univ, ← prod_const]
  apply prod_le_prod₀ (fun _ _ => by unfold d; positivity)
  intro i _
  rcases hg i with hu' | hv'
  · rw [hu']; exact hu i
  · rw [hv']; exact hv i

def baseK (K : ℕ) : ℝ := 1 + 2^K * Real.log 2

theorem coeff (K k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [Fintype Ω] {w : Ω → ℝ}, Law w →
    ∀ X : Fin k → Ω → ZMod (2^K),
      (∃ z, ∀ t, 0 < w t → ∑ i, X i t ≠ z) →
      (∑ i, H w (side ∘ X i)) ≤ baseK K + C * tc w X := by
  let ε := (k:ℝ)⁻¹
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  obtain ⟨η',hp,he⟩ := binary_threshold ε (by unfold ε; positivity)
  let η := min η' 1
  have hη : 0 < η := lt_min hp one_pos
  let d := (η / (2:ℝ)^K)^k
  have hd : 0 < d := by unfold d; positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨k*Real.log 2/d, by positivity, ?_⟩
  intro Ω inst w hw X hhole
  let s := univ.filter fun i => ε ≤ H w (side ∘ X i)
  have ha (i : Fin k) : H w (side ∘ X i) ≤ Real.log 2 := by
    simpa only [Fintype.card_bool,Nat.cast_ofNat] using Hcard hw (side ∘ X i)
  have htc : 0 ≤ tc w X := by
    have hh := tcGiven_nonneg hw.nn X (fun _ => ())
    have hconst {D : Type} (Y : Ω → D) : givenH w Y (fun _ => ()) = H w Y := by
      unfold givenH
      rw [Hconstant hw (fun _ => ()) (fun _ _ => rfl),sub_zero]
      apply same_partition
      intro i j
      simp [joinObs]
    unfold tcGiven at hh
    simp only [hconst] at hh
    exact hh
  by_cases hc : 2^K ≤ s.card
  · have hl := enough_choices hw X ε η hη (min_le_right _ _)
      (fun p hp h => (min_le_left _ _).trans (he p hp h))
      s (fun i hi => (mem_filter.mp hi).2) hc hhole
    rw [Fintype.card_fin] at hl
    have hmul : (k:ℝ)*Real.log 2 ≤ k*Real.log 2/d * tc w X := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hd]
      exact mul_le_mul_of_nonneg_left hl (by positivity)
    calc
      _ ≤ ∑ _ : Fin k, Real.log 2 := sum_le_sum (fun i _ => ha i)
      _ = k*Real.log 2 := by simp
      _ ≤ _ := hmul.trans (le_add_of_nonneg_left (by unfold baseK; positivity))
  · have hs : (s.card:ℝ) ≤ 2^K := by exact_mod_cast (lt_of_not_ge hc).le
    calc
      _ ≤ ∑ i : Fin k, (ε + if i ∈ s then Real.log 2 else 0) := by
        apply sum_le_sum
        intro i _
        by_cases hi : i ∈ s
        · rw [ite_eq_left hi]; exact (ha i).trans (le_add_of_nonneg_left (by unfold ε; positivity))
        · rw [ite_eq_right hi, add_zero]
          by_contra! hlt
          exact hi (mem_filter.mpr ⟨mem_univ i,hlt.le⟩)
      _ = 1 + (s.card:ℝ)*Real.log 2 := by
        rw [sum_add_distrib, ← sum_filter, show univ.filter (fun i => i ∈ s) = s by ext; simp]
        simp [ε,hk'.ne']
      _ ≤ baseK K := add_le_add le_rfl (mul_le_mul_of_nonneg_right hs hlog.le)
      _ ≤ _ := le_add_of_nonneg_right (by positivity)

theorem conditional_coeff (K k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω A : Type} [Fintype Ω] [Fintype A] {w : Ω → ℝ}, Law w →
    ∀ (X : Fin k → Ω → ZMod (2^K)) (Y : Ω → A),
      (∀ a, ∃ z, ∀ t, Y t=a → ∑ i, X i t ≠ z) →
      (∑ i, givenH w (side ∘ X i) Y) ≤ baseK K + C * tcGiven w X Y := by
  obtain ⟨C,hC,h⟩ := coeff K k hk
  refine ⟨C,hC,?_⟩
  intro Ω A iΩ iA w hw X Y hh
  have he : tcGiven w X Y = ∑ a, mass w Y a * tc (slice w Y a) X := by
    simp only [tcGiven,tc,slicing hw,mul_sub,sum_sub_distrib,mul_sum]
    rw [sum_comm (s := (univ:Finset (Fin k)))]
  rw [he]
  simp only [slicing hw]
  rw [sum_comm]
  calc
    _ ≤ ∑ a, mass w Y a * (baseK K + C * tc (slice w Y a) X) := by
      apply sum_le_sum
      intro a _
      rw [← Finset.mul_sum]
      rcases (mass_nonneg hw.nn Y a).eq_or_lt with h0 | hp
      · simp [← h0]
      obtain ⟨z,hz⟩ := hh a
      apply mul_le_mul_of_nonneg_left _ hp.le
      apply h (slice_law hw Y a hp) X
      refine ⟨z, fun t ht => hz t ?_⟩
      by_contra hne
      simp [slice,hne] at ht
    _ = _ := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, total, hw.one, one_mul]
      simp only [Finset.mul_sum, mul_left_comm]
end ErasureEntropy
end

/-! ## Window -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace ErasureEntropy
variable {Ω A B C : Type} [Fintype Ω]

variable {k K : ℕ}

def pre (e : ℕ) (x : ℤ) : ZMod (2^e) := x
def win (e K : ℕ) (x : ℤ) : ZMod (2^K) := (x / 2^e : ℤ)
def fronts (V : Fin k → Ω → ℤ) (e : ℕ) := fun i => pre e ∘ V i
def windows (V : Fin k → Ω → ℤ) (e K : ℕ) := fun i => win e K ∘ V i

theorem pre_eq (e : ℕ) (a b : ℤ) : pre e a = pre e b ↔ (2:ℤ)^e ∣ a-b := by
  rw [eq_comm]
  unfold pre
  rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
  norm_cast

theorem pre_mod (e : ℕ) (a b : ℤ) : pre e a = pre e b ↔ a%2^e = b%2^e := by
  unfold pre
  rw [ZMod.intCast_eq_intCast_iff]
  unfold Int.ModEq
  norm_cast

theorem pre_mono {e t : ℕ} (h : e ≤ t) {a b : ℤ} (h2 : pre t a = pre t b) :
    pre e a = pre e b :=
  (pre_eq _ a b).mpr (dvd_trans (pow_dvd_pow _ h) ((pre_eq t a b).mp h2))

theorem pre_extend (e K : ℕ) (a b : ℤ) :
    pre (e+K) a = pre (e+K) b ↔
    win e K a = win e K b ∧ pre e a = pre e b := by
  have key (hh : pre e a = pre e b) : pre (e+K) a = pre (e+K) b ↔ win e K a = win e K b := by
    have he := (pre_mod e a b).mp hh
    have id : a-b = 2^e*(a/2^e-b/2^e) := by
      rw [mul_sub]
      linarith only [Int.emod_add_mul_ediv a (2^e),Int.emod_add_mul_ediv b (2^e),he]
    change _ ↔ pre K _ = pre K _
    rw [pre_eq,pre_eq,id,pow_add, mul_dvd_mul_iff_left (by positivity)]
  constructor
  · intro h
    have hh := pre_mono (Nat.le_add_right e K) h
    exact ⟨(key hh).mp h,hh⟩
  · exact fun h => (key h.2).mpr h.1

theorem side_mod (hK : 0 < K) (a : ℤ) :
    side (pre K a) = true ↔ a%2=1 := by
  simp only [side, decide_eq_true_eq, Nat.odd_iff]
  have hs : ((pre K a).val:ℤ) % 2 = a%2 := by
    unfold pre
    rw [ZMod.val_intCast]
    norm_cast
    exact Int.emod_emod_of_dvd a (dvd_pow_self _ hK.ne')
  rw [← hs]
  norm_cast

theorem pre_bit (e : ℕ) (hK : 0 < K) (a b : ℤ) :
    pre (e+1) a = pre (e+1) b ↔
    side (win e K a) = side (win e K b) ∧ pre e a = pre e b := by
  rw [pre_extend]
  apply and_congr_left
  intro _
  change pre 1 (a/2^e) = pre 1 (b/2^e) ↔ side (pre K (a/2^e)) = side (pre K (b/2^e))
  rw [pre_mod, pow_one, Bool.eq_iff_iff, side_mod hK, side_mod hK]
  constructor
  · intro h; rw [h]
  · intro h
    have ha := Int.emod_two_eq_zero_or_one (a/2^e)
    have hb := Int.emod_two_eq_zero_or_one (b/2^e)
    omega

def Missing (K l : ℕ) (y : Ω → ℤ) : Prop :=
  ∀ e < l, ∀ a : ℤ, ∃ b : ℤ, ∀ t, ¬(2:ℤ)^(e+K) ∣ y t - (a + 2^e*b)

omit [Fintype Ω] in
theorem window_miss (e K : ℕ) (V : Fin k → Ω → ℤ) (y : Ω → ℤ)
    (sumEq : ∀ t, ∑ i, V i t = y t)
    (miss : ∀ a : ℤ, ∃ b : ℤ, ∀ t, ¬(2:ℤ)^(e+K) ∣ y t - (a + 2^e*b)) :
    ∀ q, ∃ z, ∀ t, joint (fronts V e) t = q → ∑ i, windows V e K i t ≠ z := by
  intro q
  let r : Fin k → ℤ := fun i => ((q i).val:ℤ)
  obtain ⟨b,hb⟩ := miss (∑ i, r i)
  refine ⟨pre K b, ?_⟩
  intro t ht hs
  have he (i : Fin k) : V i t = r i + 2^e * (V i t / 2^e) := by
    have h1 : pre e (V i t) = q i := congrFun ht i
    unfold r
    rw [← h1]
    unfold pre
    rw [ZMod.val_intCast]
    norm_cast
    exact (Int.emod_add_mul_ediv _ _).symm
  have hg : (2:ℤ)^K ∣ (∑ i, V i t / 2^e) - b := by
    rw [← pre_eq]
    simpa only [windows,win,pre,Function.comp_apply,Int.cast_sum] using hs
  apply hb t
  have h2 := sum_congr (s₁:=univ) rfl (fun i _ => he i)
  rw [sumEq t, sum_add_distrib, ← mul_sum] at h2
  rw [h2, add_sub_add_left_eq_sub, ← mul_sub, pow_add]
  exact mul_dvd_mul (dvd_refl _) hg

variable {w : Ω → ℝ}
theorem front_step (hw : Law w) (V : Fin k → Ω → ℤ) (e K : ℕ) :
    tcGiven w (windows V e K) (joint (fronts V e)) ≤
    tc w (fronts V (e+K)) - tc w (fronts V e) := by
  apply tc_append hw
  intro i a b
  exact pre_extend e K _ _

theorem tc_front_mono (hw : Law w) (V : Fin k → Ω → ℤ) :
    Monotone (fun e => tc w (fronts V e)) := by
  intro i j hij
  have h := le_trans (tcGiven_nonneg hw.nn _ _) (front_step hw V i (j-i))
  rw [Nat.add_sub_of_le hij] at h
  exact sub_nonneg.mp h

theorem Hfront (hw : Law w) (V : Fin k → Ω → ℤ) (e : ℕ) (hK : 0 < K) :
    H w (joint (fronts V (e+1))) - H w (joint (fronts V e)) ≤
    ∑ i, givenH w (side ∘ windows V e K i) (joint (fronts V e)) := by
  let low := fun i => side ∘ windows V e K i
  have he : H w (joint (fronts V (e+1))) = H w (joinObs (joint low) (joint (fronts V e))) := by
    apply same_partition
    intro a b
    simp only [joint, fronts, low, windows, joinObs, Prod.mk.injEq, Function.comp_apply,
      funext_iff, pre_bit e hK, forall_and]
  rw [he]
  exact sub_nonneg.mp (tcGiven_nonneg hw.nn low (joint (fronts V e)))

theorem sliding (c : ℕ → ℝ) (h : Monotone c) (hz : c 0 = 0) (l K : ℕ) :
    (∑ i ∈ range l, (c (i+K)-c i)) ≤ K*c (l+K) := by
  have he : (∑ i ∈ range l, (c (i+K)-c i)) =
      (∑ i ∈ range K, c (l+i)) - (∑ i ∈ range K, c i) := by
    have he := Finset.sum_range_add c K l
    rw [Nat.add_comm K l, Finset.sum_range_add] at he
    simp_rw [Nat.add_comm K] at he
    rw [sum_sub_distrib]
    linarith
  rw [he]
  apply le_trans (sub_le_self _ (sum_nonneg fun i _ => hz ▸ h (Nat.zero_le i)))
  simpa using (Finset.sum_le_sum (s:=range K) (f:=fun i => c (l+i)) (g:=fun _ => c (l+K))
    (fun i hi => h (by have := mem_range.mp hi; omega)))

theorem porous_information (K k : ℕ) (hK : 0 < K) (hk : 0 < k) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type} [Fintype Ω] {w : Ω → ℝ}, Law w →
      ∀ (V : Fin k → Ω → ℤ) (y : Ω → ℤ) (l : ℕ),
        (∀ t, ∑ i, V i t=y t) → Missing K l y →
        H w (joint (fronts V l)) ≤ (l:ℝ)*baseK K + c * tc w (fronts V (l+K)) := by
  obtain ⟨C,hC,hh⟩ := conditional_coeff K k hk
  refine ⟨C*K,by positivity,?_⟩
  intro Ω inst w hw V y l hsum hmiss
  let c := fun i => tc w (fronts V i)
  let g := fun i => H w (joint (fronts V i))
  have he : ∀ i u v, fronts V 0 i u = fronts V 0 i v := by
    intro i u v
    exact (pre_eq 0 _ _).mpr (by simp)
  have hc0 : c 0 = 0 := tc_const hw _ he
  have hg0 : g 0 = 0 := Hconstant hw _ (by intro u v; funext i; exact he i u v)
  have hlocal : ∀ i ∈ range l, g (i+1)-g i ≤ baseK K+C*(c (i+K)-c i) := by
    intro i hi
    have ha := hh hw _ _ (window_miss i K V y hsum (hmiss i (mem_range.mp hi)))
    exact (Hfront hw V i hK).trans (ha.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (front_step hw V i K) hC.le)))
  have final := sum_le_sum hlocal
  rw [sum_range_sub, hg0,sub_zero, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
     ← Finset.mul_sum] at final
  rw [mul_assoc]
  refine le_trans final (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hC.le))
  exact sliding c (tc_front_mono hw V) hc0 l K

variable {ι : Type} [Fintype ι]
theorem mix_cross [Fintype B] (hw : Law w) (Z : Ω → C) (X : ι → Ω → A) (Y : Ω → B)
    (c d : ℝ) (h : ∀ u : Ω → ℝ, Law u → H u Z ≤ c + d * tc u X) :
    givenH w Z Y ≤ c + d * tcGiven w X Y := by
  have hg : tcGiven w X Y = ∑ b, mass w Y b * tc (slice w Y b) X := by
    simp only [tcGiven, tc, slicing hw, mul_sub, sum_sub_distrib, mul_sum]
    rw [sum_comm (s := (univ:Finset ι))]
  rw [slicing hw,hg]
  calc
    _ ≤ ∑ b, mass w Y b * (c + d * tc (slice w Y b) X) := by
      apply sum_le_sum
      intro b _
      rcases (mass_nonneg hw.nn Y b).eq_or_lt with h0 | hp
      · simp [← h0]
      · exact mul_le_mul_of_nonneg_left (h _ (slice_law hw Y b hp)) hp.le
    _ = _ := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, total, hw.one, one_mul]
      simp only [Finset.mul_sum, mul_left_comm]
end ErasureEntropy
end

/-! ## Shortcut -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace ErasureEntropy

open ErasureCheck
def shortcut (x : ℤ) : ℤ := if 2 ∣ x then x/2 else (3*x+1)/2

theorem short_shift (x t : ℤ) :
    shortcut (x+2*t) = shortcut x + (if 2 ∣ x then 1 else 3)*t := by
  unfold shortcut
  have hh : 2 ∣ x+2*t ↔ 2 ∣ x := by omega
  rw [if_congr hh rfl rfl]
  split <;> omega

theorem iter_shift (e : ℕ) (x : ℤ) :
    ∃ n : ℕ, ∀ t : ℤ, shortcut^[e] (x+2^e*t) = shortcut^[e] x + 3^n*t := by
  induction e generalizing x with
  | zero => exact ⟨0,by simp⟩
  | succ e ih =>
    obtain ⟨n,hn⟩ := ih (shortcut x)
    refine ⟨n + if 2 ∣ x then 0 else 1, ?_⟩
    intro t
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply, pow_succ',
      mul_assoc,short_shift]
    by_cases hx : 2 ∣ x
    · simp only [ite_eq_left hx,one_mul,Nat.add_zero,hn]
    · simp only [ite_eq_right hx,pow_succ]
      rw [show 3*((2:ℤ)^e*t) = 2^e*(3*t) by ring, hn]
      ring

theorem kill (a : ℤ) (e K : ℕ) :
    ∃ b : ℤ, ∀ y : ℤ, (2:ℤ)^(e+K) ∣ y - (a + 2^e*b) → 2^K ∣ shortcut^[e] y := by
  obtain ⟨n,hn⟩ := iter_shift e a
  have hunit : IsUnit ((3:ZMod (2^K))^n) := by
    have hu := (ZMod.isUnit_iff_coprime 3 (2^K)).mpr (Nat.Coprime.pow_right K (by decide))
    norm_num at hu
    exact hu.pow n
  obtain ⟨z,hz⟩ := hunit.exists_right_inv
  let b : ℤ := (-(shortcut^[e] a : ZMod (2^K)) * z).val
  have hzero : (2:ℤ)^K ∣ shortcut^[e] (a+2^e*b) := by
    rw [hn]
    have h := ZMod.intCast_zmod_eq_zero_iff_dvd (shortcut^[e] a + 3^n*b) (2^K)
    norm_num only [Nat.cast_pow,Nat.cast_ofNat] at h
    apply h.mp
    simp only [b,Int.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,ZMod.natCast_zmod_val]
    rw [mul_left_comm,hz,mul_one,add_neg_cancel]
  refine ⟨b,?_⟩
  rintro y ⟨t,ht⟩
  obtain ⟨r,hr⟩ := iter_shift e (a+2^e*b)
  have he : y = a+2^e*b + 2^e*(2^K*t) := by rw [pow_add] at ht; linear_combination ht
  rw [he, hr]
  exact dvd_add hzero (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

theorem run_even (g : ℕ) (x : ℤ) : shortcut^[g] (2^g*x)=x := by
  induction g with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,Function.iterate_succ_apply]
    have h (z : ℤ) : shortcut (2*z)=z := by unfold shortcut; split <;> omega
    rw [h,ih]

theorem even_short (x : ℤ) (h : 2 ∣ x) : shortcut x = x/2 := by simp [shortcut,h]

theorem no_odd (g t : ℕ) (x : ℤ) (h : t < g) (hd : 2^g ∣ x) :
    2 ∣ shortcut^[t] x := by
  obtain ⟨v,rfl⟩ := hd
  rw [show (2:ℤ)^g=2^t * 2^(g-t) by rw [← pow_add]; congr 1; omega,
      mul_assoc,run_even]
  exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _

theorem return_one (g : ℕ) (hg : 0 < g) (x y : ℤ)
    (hx : ¬2 ∣ x) (h : 2^g*y = 3*x+1) :
    shortcut^[g] x = y := by
  cases g with
  | zero => omega
  | succ r =>
    rw [Function.iterate_succ_apply]
    rw [pow_succ',mul_assoc] at h
    have he : shortcut x = 2^r*y := by simp [shortcut,hx,← h]
    rw [he,run_even]

/-- A finite, uniform strip. R is an integer upper bound on the ratio. -/
structure Family {Ω : Type} (n T R : ℕ) (X : Ω → ℕ → ℤ) (p : Ω → ℕ → ℕ) : Prop where
  pos : 0 < R
  tsmall : T ≤ n
  tsize : 3^T ≤ 2^(2*n)
  start_inj : Function.Injective (fun u => X u 0)
  distance : ∀ u v, (X u 0-X v 0).natAbs ≤ 2^n
  path : ∀ u, Path n (X u) (p u)
  odd : ∀ u i, i ≤ n → ¬2 ∣ X u i
  inc : ∀ u, StrictMono (p u)
  low : ∀ u i, i ≤ n → 3^i ≤ R*2^(p u i)
  high : ∀ u i, i ≤ n → 2^(p u i) ≤ R*3^i
  cut : ∀ u, n ≤ p u T
  tail : ∀ u, 2*p u T+n ≤ 2*p u n

def depth (R : ℕ) := 3*R*R

variable {Ω : Type} {n T R : ℕ} {X : Ω → ℕ → ℤ} {p : Ω → ℕ → ℕ}
variable (f : Family n T R X p)
include f

theorem Family.prefix (u : Ω) : Path T (X u) (p u) :=
  ⟨(f.path u).1,fun _ hi => (f.path u).2 _ (hi.trans_le f.tsmall)⟩

theorem Family.clock (u : Ω) (i : ℕ) (hi : i ≤ n) : p u i ≤ 2*n+R := by
  have h := f.high u i hi
  have ha : R*3^i ≤ 2^(2*n+R) := by
    rw [Nat.add_comm, pow_add, pow_mul]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self.le) ((Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) i).trans
      (Nat.pow_le_pow_right (by decide) hi))
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h.trans ha)

theorem Family.gap_bound (u : Ω) (i : ℕ) (hi : i < n) :
    p u (i+1)-p u i ≤ depth R := by
  have he := f.high u (i+1) hi
  have lo := f.low u i hi.le
  rw [pow_succ] at he
  have pr : p u i < p u (i+1) := f.inc u (Nat.lt_succ_self i)
  apply le_trans Nat.lt_two_pow_self.le
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(p u i))
  rw [← pow_add, Nat.add_sub_of_le pr.le]
  calc
    _ ≤ R*(3^i*3) := he
    _ ≤ R*(R*2^(p u i)*3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ lo)
    _ = _ := by unfold depth; ring

theorem Family.advance (u : Ω) (i : ℕ) (hi : i < n) :
    shortcut^[p u (i+1)-p u i] (X u i) = X u (i+1) := by
  have pr : p u i < p u (i+1) := f.inc u (Nat.lt_succ_self i)
  apply return_one _ (by omega) _ _ (f.odd u i hi.le)
  apply mul_left_cancel₀ (show (2:ℤ)^(p u i) ≠ 0 by positivity)
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le pr.le]
  exact (f.path u).2 i hi

theorem Family.to_cut (u : Ω) (i : ℕ) (hT : T ≤ i) (hi : i ≤ n) :
    shortcut^[p u i - p u T] (X u T) = X u i := by
  induction i, hT using Nat.le_induction with
  | base => simp
  | succ i hti ih =>
    have pr : p u i < p u (i+1) := f.inc u (Nat.lt_succ_self i)
    have lo := (f.inc u).monotone hti
    rw [show p u (i+1)-p u T=(p u (i+1)-p u i)+(p u i-p u T) by omega,
      Function.iterate_add_apply, ih (by omega), f.advance u i hi]

theorem Family.porous (l : ℕ) (hl : 2*l ≤ n) : Missing (depth R) l (fun u => X u T) := by
  intro e he a
  obtain ⟨b,hb⟩ := kill a e (depth R)
  refine ⟨b,?_⟩
  intro u hd
  have hdiv := hb (X u T) hd
  have tail := f.tail u
  have hex : ∃ i, i ≤ n ∧ p u T+e ≤ p u i := ⟨n,le_rfl,by omega⟩
  let i := Nat.find hex
  have hi : i ≤ n ∧ p u T+e ≤ p u i := Nat.find_spec hex
  have ht : T ≤ i := (f.inc u).le_iff_le.mp (by omega)
  have lt : p u i - p u T - e < depth R := by
    by_cases heq : i = T
    · have hr := f.pos
      rw [heq]
      simp only [Nat.sub_self,Nat.zero_sub]
      unfold depth
      positivity
    have hprev : ¬(i-1 ≤ n ∧ p u T+e ≤ p u (i-1)) :=
      Nat.find_min hex (show i-1 < i by omega)
    have hg := f.gap_bound u (i-1) (by omega)
    rw [show i-1+1=i by omega] at hg
    omega
  have heven := no_odd _ _ _ lt hdiv
  rw [← Function.iterate_add_apply, show p u i-p u T-e+e=p u i-p u T by omega,
      f.to_cut u i ht hi.1] at heven
  exact f.odd u i hi.1 heven
end ErasureEntropy
end

/-! ## Combine -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace ErasureEntropy
variable {Ω A B C : Type} [Fintype Ω]

variable {k : ℕ} {w : Ω → ℝ}

/-- F is the common data. U i reveals the complement of child i.
    The required implications only compare records that actually occur. -/
structure Separates (F : Ω → C) (U : Fin k → Ω → B) (V : Fin k → Ω → A) : Prop where
  other : ∀ i u v, F u=F v → U i u=U i v → ∀ j, j ≠ i → V j u=V j v
  same : ∀ i u v, F u=F v → U i u=U i v → V i u=V i v → u=v

theorem neq_of_in {I : Type} [Fintype I] {i j : I} (h : j ∈ univ.erase i) : j ≠ i :=
  (mem_erase.mp h).1

theorem recover_erase (hw : Law w) (F : Ω → C) (U : Fin k → Ω → B)
    (V : Fin k → Ω → A) (sep : Separates F U V) (i : Fin k) :
    givenH w id (joinObs (U i) F) ≤ privateH w V F i := by
  refine le_trans (lower_given hw.nn id (V i) (joinObs (U i) F) ?_) ?_
  · intro u v h
    simp only [joinObs, Prod.mk.injEq] at h
    exact sep.same i u v h.2 h.1
  · apply refine_condition hw.nn
    intro u v h
    simp only [joinObs, Prod.mk.injEq, record_eq] at h ⊢
    exact ⟨fun j hj => sep.other i u v h.2 h.1 j (neq_of_in hj), h.2⟩

theorem total_private [Fintype A] [Fintype C] (hw : Law w) (F : Ω → C)
    (U : Fin k → Ω → B) (V : Fin k → Ω → A) (sep : Separates F U V) :
    (∑ i, givenH w id (joinObs (U i) F)) ≤ givenH w (joint V) F := by
  have hs := sum_le_sum (s:=univ) (fun i _ => recover_erase hw F U V sep i)
  exact hs.trans (sub_nonneg.mp (dcGiven_nonneg hw.nn V F))

theorem cost_private [Fintype A] [Fintype C] (hk : 0 < k) (hw : Law w) (F : Ω → C)
    (U : Fin k → Ω → B) (V : Fin k → Ω → A) (sep : Separates F U V) :
    tcGiven w V F ≤ ((k:ℝ)-1) * (givenH w id F - ∑ i, givenH w id (joinObs (U i) F)) := by
  have hs := sum_le_sum (s:=univ) (fun i _ => recover_erase hw F U V sep i)
  have hc := compare_correlations hw.nn V F
  rw [Fintype.card_fin] at hc
  have hk' : 0 ≤ (k:ℝ)-1 := by exact sub_nonneg.mpr (by exact_mod_cast hk)
  refine hc.trans (mul_le_mul_of_nonneg_left (sub_le_sub ?_ hs) hk')
  exact lower_given hw.nn _ _ _ (fun u v _ hh => congrArg (joint V) hh)

def Combine (K k : ℕ) (D : ℝ) : Prop :=
  ∀ {Ω A B C : Type} [Fintype Ω] {w : Ω → ℝ}, Law w →
  ∀ (P : Ω → A) (U : Fin k → Ω → B) (F : Ω → C) (V : Fin k → Ω → ℤ) (l : ℕ) (y : Ω → ℤ),
   (∀ i u v, U i u=U i v → P u=P v) →
   (∀ t, ∑ i, V i t=y t) → Missing K l y →
   (∀ i u v, P u=P v → F u=F v → U i u=U i v → ∀ j, j ≠ i → V j u=V j v) →
   (∀ i u v, P u=P v → F u=F v → U i u=U i v → pre l (V i u)=pre l (V i v) → u=v) →
   (∑ i, givenH w id (U i)) ≤
      (1-1/D)*givenH w id P + 1/D*(l*baseK K) + k*H w F

theorem combine (K k : ℕ) (hK : 0 < K) (hk : 0 < k) : ∃ D : ℝ, 1 ≤ D ∧ Combine K k D := by
  obtain ⟨c,hc,hi⟩ := porous_information K k hK hk
  let d := c*((k:ℝ)-1)
  have hd : 0 ≤ d := mul_nonneg hc.le (sub_nonneg.mpr (by exact_mod_cast hk))
  refine ⟨1+d,by linarith, ?_⟩
  intro Ω A B C inst w hw P U F V l y hu hsum hmiss hother hsame
  let Z := canon (joinObs P F)
  have eq (u v : Ω) : Z u=Z v ↔ P u=P v ∧ F u=F v := by rw [canon_eq]; simp [joinObs]
  have all (n : ℕ) (hn : l ≤ n) : Separates Z U (fronts V n) := by
    constructor
    · intro i u v hz hh j hj
      obtain ⟨hP,hF⟩ := (eq u v).mp hz
      exact congrArg (pre n) (hother i u v hP hF hh j hj)
    · intro i u v hz hh he
      obtain ⟨hP,hF⟩ := (eq u v).mp hz
      exact hsame i u v hP hF hh (pre_mono hn he)
  have hs := all l le_rfl
  have hs' := all (l+K) (by omega)
  have h1 := total_private hw Z U (fronts V l) hs
  have h2 := mix_cross hw (joint (fronts V l)) (fronts V (l+K)) Z (l*baseK K) c
    (fun _ hw' => hi hw' V y l hsum hmiss)
  have h3 := cost_private hk hw Z U _ hs'
  have h4 := (h1.trans h2).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 hc.le))
  let S := ∑ i, givenH w id (joinObs (U i) Z)
  have h5 : givenH w id Z ≤ givenH w id P := refine_condition hw.nn _ _ _
    (fun u v h => ((eq u v).mp h).1)
  have h6 : (1+d)*S ≤ l*baseK K + d*givenH w id P := by
    change S ≤ _ + c * (_ * (givenH w id Z - S)) at h4
    rw [← mul_assoc] at h4
    change S ≤ _ + d * (givenH w id Z - S) at h4
    linarith [mul_le_mul_of_nonneg_left h5 hd]
  have h7 : (∑ i, givenH w id (U i)) ≤ S + k*H w F := by
    unfold S
    rw [show (k:ℝ)*H w F = ∑ _ : Fin k, H w F by simp, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have h := remove_class hw.nn id (U i) F
    have he : givenH w id (joinObs F (U i)) = givenH w id (joinObs (U i) Z) := by
      apply given_same_right
      intro u v
      simp only [joinObs, Prod.mk.injEq, eq]
      exact ⟨fun h => ⟨h.2, hu i u v h.2,h.1⟩, fun h => ⟨h.2.2,h.1⟩⟩
    rw [he] at h
    exact h.trans (add_le_add le_rfl (given_upper hw _ _))
  refine h7.trans (add_le_add ?_ le_rfl)
  have hpos : 0 < 1+d := by linarith
  rw [← mul_le_mul_iff_of_pos_left hpos]
  refine h6.trans_eq ?_
  field_simp
  ring
end ErasureEntropy
end

/-! ## Records -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace ErasureEntropy

open ErasureCheck
variable {Ω : Type} {n T R D : ℕ} {X : Ω → ℕ → ℤ} {p : Ω → ℕ → ℕ}


def digits (origin : ℤ) (X : Ω → ℕ → ℤ) (i : ℕ) (u : Ω) : ℤ :=
  ((X u 0 - origin) / 2^i)%2

def gaps (p : Ω → ℕ → ℕ) (i : ℕ) (u : Ω) : ℤ :=
  (p u (i+1):ℤ) - p u i

def agrees (Z : ℕ → Ω → ℤ) (D a b : ℕ) (u v : Ω) : Prop :=
  ∀ t < D, t < a ∨ b ≤ t → Z t u=Z t v

def shape (d : ℤ) (p p' : ℕ → ℕ) (T a b : ℕ) : Prop :=
  (∃ z : ℤ, d=2^a*z ∧ z.natAbs ≤ 2^(b-a)) ∨
  (b ≤ T ∧ (∀ i, i ≤ a → p i=p' i) ∧ (∀ i, b ≤ i → i ≤ T → p i=p' i))

/-- The output is the sum of the scores and a class-dependent constant. -/
structure Encoding (n T R D : ℕ) (X : Ω → ℕ → ℤ) (p : Ω → ℕ → ℕ)
    (Z score : ℕ → Ω → ℤ) (key : Ω → ℤ) : Prop where
  size : D ≤ n
  close : ∀ u v, p u T=p v T → (key u-key v).natAbs ≤ (R*R+3)*(n+1)
  residue : ∀ u v, p u T=p v T → key u=key v →
    X u T-∑ i ∈ range D, score i u = X v T-∑ i ∈ range D, score i v
  outside : ∀ u v, p u T=p v T → ∀ i < D,
    ((∀ j, j ≤ i → Z j u=Z j v) ∨ (∀ j, i ≤ j → j < D → Z j u=Z j v)) →
    score i u=score i v
  block : ∀ u v, p u T=p v T → ∀ a b, a ≤ b → b ≤ D → agrees Z D a b u v →
    shape (X u 0-X v 0) (p u) (p v) T a b

theorem digit_expand (x : ℤ) (n : ℕ) :
    (∑ i ∈ range n, (2:ℤ)^i*((x/2^i)%2)) + 2^n*(x/2^n) = x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ, ← Int.ediv_ediv_of_nonneg (by positivity : 0 ≤ (2:ℤ)^n)]
    rw [add_assoc,mul_assoc,← mul_add,Int.emod_add_mul_ediv]
    exact ih

theorem digit_tail (x : ℤ) (n i : ℕ) (hi : i ≤ n)
    (h0 : 0 ≤ x) (h : x < 2^n) :
    (∑ t ∈ Ico i n, (2:ℤ)^t*((x/2^t)%2)) = 2^i*(x/2^i) := by
  have h1 := digit_expand x n
  have h2 := digit_expand x i
  have h3 := sum_range_add_sum_Ico (fun t => (2:ℤ)^t*((x/2^t)%2)) hi
  have hq : x / 2^n = 0 := Int.ediv_eq_zero_of_lt h0 h
  rw [hq, mul_zero,add_zero] at h1
  rw [h1] at h3
  have h3' := h3.trans h2.symm
  -- cancel identical lower digits
  exact add_left_cancel h3'

theorem digit_block (origin : ℤ) (X : Ω → ℕ → ℤ)
    (hb : ∀ u, 0 ≤ X u 0-origin ∧ X u 0-origin < 2^n)
    (u v : Ω) (a b : ℕ) (hab : a ≤ b) (hn : b ≤ n)
    (he : agrees (digits origin X) n a b u v) :
    ∃ z : ℤ, X u 0-X v 0=2^a*z ∧ z.natAbs ≤ 2^(b-a) := by
  let x := X u 0-origin
  let y := X v 0-origin
  have low : (∑ i ∈ range a, (2:ℤ)^i*((x/2^i)%2)) =
      ∑ i ∈ range a, (2:ℤ)^i*((y/2^i)%2) := by
    refine sum_congr rfl fun i hi => ?_
    exact congrArg ((2:ℤ)^i * ·) (he i ((mem_range.mp hi).trans_le (hab.trans hn))
      (Or.inl (mem_range.mp hi)))
  have high : (∑ i ∈ Ico b n, (2:ℤ)^i*((x/2^i)%2)) =
      ∑ i ∈ Ico b n, (2:ℤ)^i*((y/2^i)%2) := by
    refine sum_congr rfl fun i hi => ?_
    exact congrArg ((2:ℤ)^i * ·) (he i (mem_Ico.mp hi).2 (Or.inr (mem_Ico.mp hi).1))
  have ex := digit_expand x a
  have ey := digit_expand y a
  rw [low] at ex
  have hd : X u 0-X v 0=(2:ℤ)^a*(x/2^a-y/2^a) := by
    have hxy : x-y=X u 0-X v 0 := by unfold x y; ring
    rw [← hxy,mul_sub]
    linarith
  refine ⟨_,hd,?_⟩
  rw [digit_tail x n b hn (hb u).1 (hb u).2, digit_tail y n b hn (hb v).1 (hb v).2] at high
  have hq : x/2^b=y/2^b := mul_left_cancel₀ (by positivity) high
  rw [show (2:ℤ)^b = 2^a*2^(b-a) by rw [← pow_add,Nat.add_sub_of_le hab],
    ← Int.ediv_ediv_of_nonneg (by positivity : 0 ≤ (2:ℤ)^a),
    ← Int.ediv_ediv_of_nonneg (by positivity : 0 ≤ (2:ℤ)^a)] at hq
  have hx := Int.emod_add_mul_ediv (x/2^a) (2^(b-a))
  have hy := Int.emod_add_mul_ediv (y/2^a) (2^(b-a))
  rw [hq] at hx
  have hlo z := Int.emod_nonneg z (by positivity : (2:ℤ)^(b-a) ≠ 0)
  have hup z := Int.emod_lt_of_pos z (by positivity : (0:ℤ) < 2^(b-a))
  have h1 := hlo (x/2^a)
  have h2 := hlo (y/2^a)
  have h3 := hup (x/2^a)
  have h4 := hup (y/2^a)
  have heq : (2:ℤ)^(b-a) = ((2^(b-a):ℕ):ℤ) := by norm_cast
  omega
end ErasureEntropy
end

/-! ## BitEncoding -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace ErasureEntropy

open ErasureCheck
variable {Ω : Type} {n T R D : ℕ} {X : Ω → ℕ → ℤ} {p : Ω → ℕ → ℕ}


theorem abs_sum_lt (n P : ℕ) (z : ℕ → ℤ)
    (h : ∀ i, 0 ≤ z i ∧ z i < 2^P) :
    (∑ i ∈ range n, z i).natAbs ≤ 2^P*n := by
  have h0 : 0 ≤ ∑ i ∈ range n,z i := sum_nonneg (fun i _ => (h i).1)
  have h1 : (∑ i ∈ range n,z i) ≤ (2:ℤ)^P*n := by
    calc
      _ ≤ ∑ _ ∈ range n, (2:ℤ)^P := sum_le_sum (fun i _ => (h i).2.le)
      _ = _ := by simp [mul_comm]
  rw [← Int.natAbs_of_nonneg h0] at h1
  exact_mod_cast h1

def rawBit (T : ℕ) (a : ℤ) (X : Ω → ℕ → ℤ) (i : ℕ) (u : Ω) : ℤ :=
  3^T * (2^i*digits a X i u)

def bitScore (T : ℕ) (a : ℤ) (X : Ω → ℕ → ℤ) (p : Ω → ℕ → ℕ) (i : ℕ) (u : Ω) :=
  rawBit T a X i u / 2^(p u T)

def bitKey (n T : ℕ) (a : ℤ) (X : Ω → ℕ → ℤ) (p : Ω → ℕ → ℕ) (u : Ω) :=
  X u T - ∑ i ∈ range n, bitScore T a X p i u

def bitCarry (n T : ℕ) (a : ℤ) (X : Ω → ℕ → ℤ) (p : Ω → ℕ → ℕ) (u : Ω) :=
  ∑ i ∈ range n, (rawBit T a X i u % 2^(p u T))

theorem bitFormula (n T : ℕ) (a : ℤ) (X : Ω → ℕ → ℤ) (p : Ω → ℕ → ℕ) (u : Ω)
    (hx : 0 ≤ X u 0-a ∧ X u 0-a < 2^n) :
    2^(p u T)*bitKey n T a X p u =
      (2^(p u T)*X u T - 3^T * (X u 0-a)) + bitCarry n T a X p u := by
  have hsum : ∑ i ∈ range n, rawBit T a X i u = 3^T*(X u 0-a) := by
    simp only [rawBit,digits,← mul_sum]
    have hh := digit_expand (X u 0-a) n
    rw [Int.ediv_eq_zero_of_lt hx.1 hx.2,mul_zero,add_zero] at hh
    rw [hh]
  have hh : bitCarry n T a X p u +
      2^(p u T)*(∑ i ∈ range n, bitScore T a X p i u) = 3^T*(X u 0-a) := by
    rw [← hsum, mul_sum]
    unfold bitCarry bitScore
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => Int.emod_add_mul_ediv _ _)
  unfold bitKey
  rw [mul_sub]
  linarith

theorem bitCarrySmall (n T : ℕ) (a : ℤ) (X : Ω → ℕ → ℤ) (p : Ω → ℕ → ℕ) (u : Ω) :
    (bitCarry n T a X p u).natAbs ≤ 2^(p u T)*n :=
  abs_sum_lt n _ _ fun _ =>
    ⟨Int.emod_nonneg _ (by positivity),Int.emod_lt_of_pos _ (by positivity)⟩

theorem bitEncoding (f : Family n T R X p) (a : ℤ)
    (hx : ∀ u, 0 ≤ X u 0-a ∧ X u 0-a < 2^n) :
    Encoding n T R n X p (digits a X) (bitScore T a X p) (bitKey n T a X p) := by
  constructor
  · exact le_rfl
  · intro u v hP
    have he := affine_error (f.prefix u) (f.prefix v) R
      (fun i hi => f.high u i (hi.le.trans f.tsmall))
      (fun i hi => f.high v i (hi.le.trans f.tsmall)) hP
    have heq : 2^(p u T)*(bitKey n T a X p u-bitKey n T a X p v) =
        (2^(p u T)*(X u T-X v T)-3^T*(X u 0-X v 0)) +
        (bitCarry n T a X p u-bitCarry n T a X p v) := by
      have h1 := bitFormula n T a X p u (hx u)
      have h2 := bitFormula n T a X p v (hx v)
      rw [← hP] at h2
      linear_combination h1 - h2
    have hbu := bitCarrySmall n T a X p u
    have hbv := bitCarrySmall n T a X p v
    rw [← hP] at hbv
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(p u T))
    have hcast (z : ℤ) : 2^(p u T)*z.natAbs = ((2:ℤ)^(p u T)*z).natAbs := by
      rw [Int.natAbs_mul,Int.natAbs_pow]
      rfl
    rw [hcast,heq]
    apply le_trans (Int.natAbs_add_le _ _)
    apply le_trans (Nat.add_le_add he ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add hbu hbv)))
    calc
      _ ≤ R*2^(p u T)*(R*n) + (2^(p u T)*n + 2^(p u T)*n) := by
        gcongr
        · exact f.low u T f.tsmall
        · exact f.tsmall
      _ ≤ _ := by
        rw [show R*2^(p u T)*(R*n) + (2^(p u T)*n + 2^(p u T)*n) =
          2^(p u T) * ((R*R+2)*n) by ring]
        gcongr <;> omega
  · intro u v _ hh
    exact hh
  · intro u v hP i hidx hh
    have hd : digits a X i u=digits a X i v := by
      rcases hh with h | h
      · exact h i le_rfl
      · exact h i le_rfl hidx
    unfold bitScore rawBit
    rw [hP,hd]
  · intro u v _ i j hi hj hh
    exact Or.inl (digit_block a X hx u v i j hi hj hh)
end ErasureEntropy
end

/-! ## GapEncoding -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace ErasureEntropy

open ErasureCheck
variable {Ω : Type} {n T R D : ℕ} {X : Ω → ℕ → ℤ} {p : Ω → ℕ → ℕ}


theorem clocks_from_start {u v : Ω} (f : Family n T R X p)
    (i : ℕ) (he : ∀ j < i, gaps p j u = gaps p j v) : p u i = p v i := by
  induction i with
  | zero => rw [(f.path u).1,(f.path v).1]
  | succ i ih =>
    have prev := ih (fun j hj => he j (by omega))
    have hh := he i (Nat.lt_succ_self _)
    unfold gaps at hh
    change p u (i+1) = p v (i+1)
    omega

theorem clocks_from_end {u v : Ω} (hp : p u T=p v T)
    (i : ℕ) (hi : i ≤ T) (he : ∀ j, i ≤ j → j < T → gaps p j u = gaps p j v) :
    p u i=p v i := by
  induction hi using Nat.decreasingInduction with
  | self => exact hp
  | of_succ i hi ih =>
    have hh := he i le_rfl hi
    have prev := ih (fun j hj ht => he j (by omega) ht)
    unfold gaps at hh
    omega

theorem invScore (T P : ℕ) (d : ℤ) :
    ∃ u : ℤ, (0 ≤ u ∧ u < 2^P) ∧ (2:ℤ)^P ∣ 3^T*u+d := by
  have hunit : IsUnit ((3:ZMod (2^P))^T) := by
    have hu := (ZMod.isUnit_iff_coprime 3 (2^P)).mpr (Nat.Coprime.pow_right P (by decide))
    norm_num at hu
    exact hu.pow T
  obtain ⟨z,hz⟩ := hunit.exists_right_inv
  let a : ZMod (2^P) := z * (-d)
  refine ⟨a.val, ⟨by positivity, ?_⟩, ?_⟩
  · exact_mod_cast a.val_lt
  have h := ZMod.intCast_zmod_eq_zero_iff_dvd ((3:ℤ)^T*a.val+d) (2^P)
  norm_num only [Nat.cast_pow,Nat.cast_ofNat] at h
  apply h.mp
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat,
    ZMod.natCast_zmod_val,a,← mul_assoc,hz,one_mul,neg_add_cancel]

def intercept (T i t : ℕ) : ℤ := 3^(T-1-i)*2^t
def repTerm (T P : ℕ) (d : ℤ) := Classical.choose (invScore T P d)
def gapRep (T : ℕ) (p : Ω → ℕ → ℕ) (i : ℕ) (u : Ω) :=
  repTerm T (p u T) (intercept T i (p u i))
def gapScore (T : ℕ) (p : Ω → ℕ → ℕ) (i : ℕ) (u : Ω) :=
  (3^T * gapRep T p i u + intercept T i (p u i))/2^(p u T)
def gapKey (T : ℕ) (X : Ω → ℕ → ℤ) (p : Ω → ℕ → ℕ) (u : Ω) :=
  (X u 0 - ∑ i ∈ range T, gapRep T p i u)/2^(p u T)

theorem gap_formula {x : ℕ → ℤ} {q : ℕ → ℕ} (h : Path T x q) :
    2^(q T)*x T = 3^T*x 0 + ∑ i ∈ range T, intercept T i (q i) := by
  induction T with
  | zero => simp [h.1]
  | succ n ih =>
    have hs := ih ⟨h.1, fun _ hj => h.2 _ (by omega)⟩
    have fact : (∑ i ∈ range n, intercept (n+1) i (q i)) =
        3*∑ i ∈ range n, intercept n i (q i) := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have lt := mem_range.mp hi
      unfold intercept
      rw [show n+1-1-i=n-1-i+1 by omega, pow_succ']
      ring
    rw [h.2 n (by omega), sum_range_succ, fact, pow_succ,
      show intercept (n+1) n (q n) = 2^(q n) by simp [intercept]]
    linear_combination 3*hs

theorem coprime_dvd {p t : ℕ} {d : ℤ} (h : (2:ℤ)^p ∣ 3^t*d) : (2:ℤ)^p ∣ d := by
  have h' := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_pow] at h'
  have cop : Nat.Coprime (2^p) (3^t) := Nat.Coprime.pow _ _ (by decide)
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_pow]
  exact cop.dvd_of_dvd_mul_left h'

theorem gap_identity (f : Family n T R X p) (u : Ω) :
    2^(p u T)*gapKey T X p u = X u 0-∑ i ∈ range T, gapRep T p i u ∧
    X u T - ∑ i ∈ range T, gapScore T p i u = 3^T * gapKey T X p u := by
  have hs : 2^(p u T)*(∑ i ∈ range T, gapScore T p i u) =
      3^T*(∑ i ∈ range T, gapRep T p i u) + ∑ i ∈ range T, intercept T i (p u i) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    exact Int.mul_ediv_cancel' (Classical.choose_spec (invScore T (p u T) (intercept T i (p u i)))).2
  have he : 3^T*(X u 0-∑ i ∈ range T, gapRep T p i u) =
      2^(p u T)*(X u T-∑ i ∈ range T, gapScore T p i u) := by
    rw [mul_sub,mul_sub,hs,gap_formula (f.prefix u)]
    ring
  have hd := coprime_dvd (show (2:ℤ)^(p u T) ∣ 3^T*(X u 0-∑ i ∈ range T, gapRep T p i u)
      by rw [he]; exact dvd_mul_right _ _)
  have hx : 2^(p u T)*gapKey T X p u = X u 0-∑ i ∈ range T, gapRep T p i u :=
    Int.mul_ediv_cancel' hd
  refine ⟨hx,?_⟩
  apply mul_left_cancel₀ (by positivity : (2:ℤ)^(p u T) ≠ 0)
  rw [← he,← hx]
  ring

theorem gapEncoding (f : Family n T R X p) :
    Encoding n T R T X p (gaps p) (gapScore T p) (gapKey T X p) := by
  constructor
  · exact f.tsmall
  · intro u v hP
    have he : 2^(p u T)*(gapKey T X p u-gapKey T X p v) =
        (X u 0-X v 0) - ((∑ i ∈ range T, gapRep T p i u) -
                          (∑ i ∈ range T, gapRep T p i v)) := by
      rw [mul_sub, (gap_identity f u).1,hP,(gap_identity f v).1]
      ring
    have hrep (t : Ω) : (∑ i ∈ range T, gapRep T p i t).natAbs ≤ 2^(p t T)*T :=
      abs_sum_lt T (p t T) _ fun i =>
        (Classical.choose_spec (invScore T (p t T) (intercept T i (p t i)))).1
    have hrv := hrep v
    rw [← hP] at hrv
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(p u T))
    have hcast (z : ℤ) : 2^(p u T)*z.natAbs = ((2:ℤ)^(p u T)*z).natAbs := by
      rw [Int.natAbs_mul,Int.natAbs_pow]
      rfl
    rw [hcast,he]
    apply le_trans (Int.natAbs_sub_le _ _)
    have hx := (f.distance u v).trans (Nat.pow_le_pow_right (by decide) (f.cut u))
    apply le_trans (Nat.add_le_add hx ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add (hrep u) hrv)))
    rw [show (2:ℕ)^(p u T)+(2^(p u T)*T+2^(p u T)*T) = 2^(p u T)*(1+2*T) by ring]
    apply Nat.mul_le_mul_left
    have ht := f.tsmall
    nlinarith
  · intro u v _ eq
    rw [(gap_identity f u).2,(gap_identity f v).2,eq]
  · intro u v hP i hi h
    have eq : p u i=p v i := by
      rcases h with hp | hp
      · exact clocks_from_start f i (fun j hj => hp _ hj.le)
      · exact clocks_from_end hP i hi.le hp
    unfold gapScore gapRep
    rw [eq,hP]
  · intro u v hP a b hab hb he
    refine Or.inr ⟨hb,?_,?_⟩
    · intro i hi
      exact clocks_from_start f i (fun j hj => he _ (by omega) (Or.inl (by omega)))
    · intro i hi ht
      exact clocks_from_end hP i ht (fun j hj hlt => he j hlt (Or.inr (by omega)))
end ErasureEntropy
end

/-! ## Blocks -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace ErasureEntropy

open ErasureCheck
variable {Ω : Type} {n T R D : ℕ} {X : Ω → ℕ → ℤ} {p : Ω → ℕ → ℕ}


def visible (D : ℕ) (Z : ℕ → Ω → ℤ) (ρ : ℕ → ℕ) (a s : ℕ) (u : Ω) (t : ℕ) :=
  if t < D ∧ (ρ t < a ∨ a+s ≤ ρ t) then Z t u else 0

def entire (D : ℕ) (Z : ℕ → Ω → ℤ) (u : Ω) (i : ℕ) :=
  if i < D then Z i u else 0

theorem vis_eq (D : ℕ) (Z : ℕ → Ω → ℤ) (ρ : ℕ → ℕ) (a s : ℕ) (u v : Ω) :
    visible D Z ρ a s u = visible D Z ρ a s v ↔
    ∀ t < D, ρ t < a ∨ a+s ≤ ρ t → Z t u = Z t v := by
  constructor
  · intro h t ht hp
    have hh := congrFun h t
    simpa [visible,ht,hp] using hh
  · intro h
    funext t
    unfold visible
    split
    · exact h t (by tauto) (by tauto)
    · rfl

theorem ent_eq (D : ℕ) (Z : ℕ → Ω → ℤ) (u v : Ω) :
    entire D Z u = entire D Z v ↔ ∀ t < D, Z t u = Z t v := by
  constructor
  · intro h t ht
    simpa [entire,ht] using congrFun h t
  · intro h
    funext t
    unfold entire
    split
    · exact h _ (by assumption)
    · rfl

theorem vis_refine {Z : ℕ → Ω → ℤ} {ρ : ℕ → ℕ} {a b s t : ℕ} {u v : Ω}
    (hab : a ≤ b) (ht : b+t ≤ a+s) (h : visible D Z ρ b t u = visible D Z ρ b t v) :
    visible D Z ρ a s u = visible D Z ρ a s v := by
  rw [vis_eq] at h ⊢
  intro i hi hp
  exact h i hi (by omega)

variable [Fintype Ω] {w : Ω → ℝ}

theorem cond_as_diff (w : Ω → ℝ) (D : ℕ) (Z : ℕ → Ω → ℤ) (ρ : ℕ → ℕ) (a s : ℕ) :
    givenH w (entire D Z) (visible D Z ρ a s) =
    H w (entire D Z) - H w (visible D Z ρ a s) := by
  unfold givenH
  congr 1
  apply same_partition
  intro u v
  simp only [joinObs,Prod.mk.injEq,ent_eq,vis_eq]
  exact ⟨And.left, fun h => ⟨h,fun i hi _ => h i hi⟩⟩

theorem split_loss (hw : Law w) (D : ℕ) (Z : ℕ → Ω → ℤ) (ρ : ℕ → ℕ) (a s t : ℕ) :
    givenH w (entire D Z) (visible D Z ρ a s) +
    givenH w (entire D Z) (visible D Z ρ (a+s) t) ≤
    givenH w (entire D Z) (visible D Z ρ a (s+t)) := by
  let L := visible D Z ρ a s
  let R := visible D Z ρ (a+s) t
  let P := visible D Z ρ a (s+t)
  have e : H w (joinObs L R) = H w (entire D Z) := by
    apply same_partition
    intro u v
    simp only [joinObs,Prod.mk.injEq,L,R,ent_eq,vis_eq]
    constructor
    · rintro ⟨hl,hr⟩ i hi
      by_cases h : ρ i < a+s
      · exact hr i hi (Or.inl h)
      · exact hl i hi (Or.inr (by omega))
    · exact fun h => ⟨fun i hi _ => h i hi, fun i hi _ => h i hi⟩
  have e' : H w (joinObs L P) = H w L := by
    apply same_partition
    intro u v
    simp only [joinObs,Prod.mk.injEq]
    exact ⟨And.left,fun h => ⟨h,vis_refine le_rfl (by omega) h⟩⟩
  have hh := refine_condition hw.nn L R P
    (fun _ _ he => vis_refine (by omega) (by omega) he)
  unfold givenH at hh
  rw [e,e'] at hh
  simp only [cond_as_diff]
  unfold L R P at hh
  linarith

def erased (w : Ω → ℝ) (Z : ℕ → Ω → ℤ) (D : ℕ) (ρ : ℕ → ℕ) (a s : ℕ) : ℝ :=
  ∑ j ∈ range s, givenH w (entire D Z) (visible D Z ρ (a+j) 1)

def unresolved (w : Ω → ℝ) (Z : ℕ → Ω → ℤ) (D : ℕ) (ρ : ℕ → ℕ) (a s : ℕ) : ℝ :=
  givenH w id (visible D Z ρ a s)

theorem erased_sub (hw : Law w) (Z : ℕ → Ω → ℤ) (D : ℕ) (ρ : ℕ → ℕ) (a s : ℕ) :
    erased w Z D ρ a s ≤ unresolved w Z D ρ a s := by
  have he : erased w Z D ρ a s ≤ givenH w (entire D Z) (visible D Z ρ a s) := by
    induction s with
    | zero => simpa [erased] using givenH_nonneg hw.nn (entire D Z) (visible D Z ρ a 0)
    | succ s ih =>
      unfold erased at *
      rw [sum_range_succ]
      exact (add_le_add ih le_rfl).trans (split_loss hw _ _ _ _ _ _)
  exact he.trans (lower_given hw.nn _ id _ (fun _ _ _ h => congrArg _ h))

theorem erased_le_longer (hw : Law w) (Z : ℕ → Ω → ℤ) (D : ℕ) (ρ : ℕ → ℕ)
    {a s t : ℕ} (hs : s ≤ t) : erased w Z D ρ a s ≤ erased w Z D ρ a t := by
  apply sum_le_sum_of_subset_of_nonneg (range_mono hs)
  intro i _ _
  exact givenH_nonneg hw.nn _ _

theorem erased_split (w : Ω → ℝ) (Z : ℕ → Ω → ℤ) (D : ℕ) (ρ : ℕ → ℕ) (a k s : ℕ) :
    erased w Z D ρ a (k*s) =
    ∑ i : Fin k, erased w Z D ρ (a+i.val*s) s := by
  rw [Fin.sum_univ_eq_sum_range (fun i => erased w Z D ρ (a+i*s) s) k]
  induction k with
  | zero => simp [erased]
  | succ k ih =>
    rw [Nat.succ_mul,sum_range_succ,← ih]
    unfold erased
    rw [sum_range_add]
    simp only [Nat.add_assoc]
end ErasureEntropy
end

/-! ## Tag -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace ErasureEntropy

open ErasureCheck
variable {Ω : Type} {n T R D : ℕ} {X : Ω → ℕ → ℤ} {p : Ω → ℕ → ℕ}

variable {k M : ℕ} {Z score : ℕ → Ω → ℤ} {key : Ω → ℤ}

def modulus (C R n : ℕ) : ℕ := (C*R+R*R+R+10)*(n+1)

def classTag (M T : ℕ) (X : Ω → ℕ → ℤ) (p : Ω → ℕ → ℕ) (key : Ω → ℤ)
    (u : Ω) : ZMod M × ZMod M × ZMod M := (p u T, X u 0, key u)

theorem tag_eq (f : Family n T R X p) (e : Encoding n T R D X p Z score key) (C : ℕ)
    (u v : Ω) (h : classTag (modulus C R n) T X p key u =
      classTag (modulus C R n) T X p key v) :
    p u T = p v T ∧ ((modulus C R n):ℤ) ∣ X u 0-X v 0 ∧ key u=key v := by
  let m := modulus C R n
  simp only [classTag,Prod.mk.injEq] at h
  have hlo : 2*n+R < m := by
    unfold m modulus
    have h := Nat.mul_le_mul_right (n+1) (show R+10 ≤ C*R+R*R+R+10 by omega)
    nlinarith
  have hhi : (R*R+3)*(n+1)<m := by
    unfold m modulus
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have he : p u T=p v T := by
    have heq := (ZMod.natCast_eq_natCast_iff _ _ m).mp h.1
    unfold Nat.ModEq at heq
    rwa [Nat.mod_eq_of_lt ((f.clock u T f.tsmall).trans_lt hlo),
      Nat.mod_eq_of_lt ((f.clock v T f.tsmall).trans_lt hlo)] at heq
  have hv := ((ZMod.intCast_eq_intCast_iff _ _ m).mp h.2.1.symm).dvd
  have hv' := ((ZMod.intCast_eq_intCast_iff _ _ m).mp h.2.2.symm).dvd
  refine ⟨he,hv,?_⟩
  by_contra hn
  have bad : m ≤ (key u-key v).natAbs := by
    simpa using Int.natAbs_le_of_dvd_ne_zero hv' (sub_ne_zero.mpr hn)
  exact not_le.mpr ((e.close u v he).trans_lt hhi) bad

theorem tag_entropy [Fintype Ω] {w : Ω → ℝ} (hw : Law w) (C : ℕ)
    (n T R : ℕ) (X : Ω → ℕ → ℤ) (p : Ω → ℕ → ℕ) (key : Ω → ℤ) :
    H w (classTag (modulus C R n) T X p key) ≤ 3*Real.log (modulus C R n) := by
  have hm : 0 < modulus C R n := by unfold modulus; positivity
  let _ : NeZero (modulus C R n) := ⟨hm.ne'⟩
  have hh := Hcard hw (classTag (modulus C R n) T X p key)
  simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul] at hh
  have h0 : (modulus C R n:ℝ) ≠ 0 := by positivity
  rw [Real.log_mul h0 (mul_ne_zero h0 h0),Real.log_mul h0 h0] at hh
  linarith

/-- Arithmetic suited to the block tree. The slack variable is the child mesh s. -/
def ExclusionAt (r C : ℕ) : Prop :=
  ∀ (T a j H B g ℓ M : ℕ) (X X' : ℕ → ℤ) (p p' : ℕ → ℕ),
      Path T X p → Path T X' p' → p T=p' T →
      (∀ i ≤ T, 3^i ≤ B*2^(p i)) →
      (∀ i < T, 2^(p i) ≤ B*3^i) →
      (∀ i < T, 2^(p' i) ≤ B*3^i) →
      H ≤ 2^(p T) → 0 < ℓ →
      B*T ≤ 2^g → 3^T*(H+B*T) ≤ 2^(g*r) →
      (M:ℤ) ∣ X 0-X' 0 → C*(B*T) < M →
      OneBlock X X' p p' T a j H B g ℓ →
      (2:ℤ)^ℓ ∣ X T-X' T → X 0=X' 0

theorem block_injective (f : Family n T R X p) (e : Encoding n T R D X p Z score key)
    {C r s : ℕ} (he : ExclusionAt r C)
    (hs : 0<s) (hsn : s ≤ n) (hbig : R*n ≤ 2^s) (hr : 4*n ≤ s*r)
    (u v : Ω) (h : classTag (modulus C R n) T X p key u =
      classTag (modulus C R n) T X p key v)
    (a b : ℕ) (ha : a≤b) (hb : b≤D) (hlen : b-a≤2*s)
    (hagree : agrees Z D a b u v) (hxe : pre (8*s) (X u T)=pre (8*s) (X v T)) : u=v := by
  obtain ⟨hP,hM,_⟩ := tag_eq f e C u v h
  have ht := f.tsmall
  have hu := f.cut u
  have hR : R ≤ 2^s := le_trans (Nat.le_mul_of_pos_right R (by omega : 0 < n)) hbig
  have hT := (Nat.mul_le_mul_left R ht).trans hbig
  have hCM : C*(R*T) < modulus C R n := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left C (Nat.mul_le_mul_left R ht))
    unfold modulus
    nlinarith
  have non : 0 < 8*s := by omega
  have hw := (pre_eq _ _ _).mp hxe
  have finish (i j H : ℕ) (hh : H ≤ 2^n)
      (block : OneBlock (X u) (X v) (p u) (p v) T i j H R s (8*s)) : u=v := by
    have ht' : R*T ≤ 2^n := hT.trans (Nat.pow_le_pow_right (by decide) hsn)
    have hh' : 3^T * (H+R*T) ≤ 2^(s*r) := calc
      _ ≤ 2^(2*n)*(2^n+2^n) := Nat.mul_le_mul f.tsize (Nat.add_le_add hh ht')
      _ = 2^(2*n+(n+1)) := by rw [pow_add, pow_succ]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    apply f.start_inj
    exact he _ _ _ _ _ _ _ _ _ _ _ _ (f.prefix u) (f.prefix v) hP
      (fun i hi => f.low u i (hi.trans ht))
      (fun i hi => f.high u i (hi.le.trans ht))
      (fun i hi => f.high v i (hi.le.trans ht))
      (hh.trans (Nat.pow_le_pow_right (by decide) hu)) non hT hh' hM hCM block hw
  rcases e.block u v hP a b ha hb hagree with ⟨z,hz,hwid⟩ | ⟨hbT,hpref,hsuf⟩
  · apply finish a 0 (2^(a+(b-a))) (Nat.pow_le_pow_right (by decide) (by have := e.size; omega))
    refine Or.inl ⟨rfl,b-a,z,rfl,hz,hwid,?_⟩
    calc
      _ ≤ 2^s*2^(2*s)*2^(2*s) := by gcongr
      _ = 2^(s+2*s+2*s) := by rw [← pow_add,← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  · apply finish (p u a) (T-b) (2^n) le_rfl
    refine Or.inr ⟨a,b,ha,hbT,rfl,rfl,hpref,hsuf,f.distance u v,?_⟩
    calc
      _ ≤ 2^s*(2^2)^(2*s)*2^(2*s) := by gcongr <;> omega
      _ = 2^(s+2*(2*s)+2*s) := by rw [← pow_mul,← pow_add,← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
end ErasureEntropy
end

/-! ## Parent -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace ErasureEntropy

open ErasureCheck
variable {Ω : Type} {n T R D : ℕ} {X : Ω → ℕ → ℤ} {p : Ω → ℕ → ℕ}

variable {k : ℕ} {Z score : ℕ → Ω → ℤ} {key : Ω → ℤ}

def inside (a s : ℕ) (i : Fin k) (b : ℕ) : Prop := a+i.val*s ≤ b ∧ b < a+i.val*s+s

def owner (hk : 0 < k) (a s b : ℕ) : Fin k :=
  if h : ∃ i : Fin k, inside a s i b then Classical.choose h else ⟨0,hk⟩

theorem owner_inside (hk : 0 < k) (a s b : ℕ) (i : Fin k) (h : inside a s i b) :
    owner hk a s b = i := by
  have hx : ∃ i : Fin k, inside a s i b := ⟨i,h⟩
  unfold owner
  rw [dite_eq_left hx]
  let j := Classical.choose hx
  have hj : inside a s j b := Classical.choose_spec hx
  change j=i
  unfold inside at hj h
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with lt | eq | gt
  · have h0 := Nat.mul_le_mul_right s (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at h0
    omega
  · exact eq.symm
  · have h0 := Nat.mul_le_mul_right s (Nat.succ_le_of_lt gt)
    rw [Nat.succ_mul] at h0
    omega

def contributions (hk : 0 < k) (T D a s : ℕ) (X : Ω → ℕ → ℤ) (score : ℕ → Ω → ℤ)
    (ρ : ℕ → ℕ) (i : Fin k) (u : Ω) : ℤ :=
  (if i=⟨0,hk⟩ then X u T - ∑ t ∈ range D, score t u else 0) +
  ∑ t ∈ range D, if owner hk a s (ρ t)=i then score t u else 0

theorem contributions_sum (hk : 0 < k) (T D a s : ℕ) (X : Ω → ℕ → ℤ)
    (score : ℕ → Ω → ℤ) (ρ : ℕ → ℕ) (u : Ω) :
    ∑ i, contributions hk T D a s X score ρ i u = X u T := by
  simp only [contributions,sum_add_distrib]
  rw [sum_comm (s:=univ) (t:=range D)]
  simp

theorem other_contribution (hk : 0 < k) (e : Encoding n T R D X p Z score key)
    (a s : ℕ) (ρ : ℕ → ℕ) (hρ : Monotone ρ)
    (i : Fin k) (u v : Ω) (hp : p u T=p v T) (hkey : key u=key v)
    (hvis : visible D Z ρ (a+i.val*s) s u = visible D Z ρ (a+i.val*s) s v)
    (j : Fin k) (hne : j≠i) :
    contributions hk T D a s X score ρ j u = contributions hk T D a s X score ρ j v := by
  unfold contributions
  rw [e.residue u v hp hkey]
  congr 1
  apply sum_congr rfl
  intro t ht
  split
  · rename_i hj
    have hout : ¬inside a s i (ρ t) := fun h =>
      hne (hj.symm.trans (owner_inside hk a s _ i h))
    unfold inside at hout
    rw [vis_eq] at hvis
    apply e.outside u v hp t (mem_range.mp ht)
    by_cases hlt : ρ t < a+i.val*s
    · exact Or.inl (fun r hr => hvis r (hr.trans_lt (mem_range.mp ht))
        (Or.inl ((hρ hr).trans_lt hlt)))
    · have hgt : a+i.val*s+s ≤ ρ t := by omega
      exact Or.inr (fun r hr hr' => hvis r hr' (Or.inr (hgt.trans (hρ hr))))
  · rfl

def labelsOK (ρ : ℕ → ℕ) (D s : ℕ) : Prop :=
  Monotone ρ ∧ ∀ i < D, ρ i ≤ i ∧ i ≤ ρ i+s

theorem encloses {ρ : ℕ → ℕ} (a s : ℕ) (hρ : labelsOK ρ D s) (u v : Ω)
    (hv : visible D Z ρ a s u = visible D Z ρ a s v) :
    agrees Z D (min a D) (min (a+2*s) D) u v := by
  intro i hi hout
  have hh := hρ.2 i hi
  exact (vis_eq _ _ _ _ _ _ _).mp hv i hi (by omega)

variable [Fintype Ω] {w : Ω → ℝ}

theorem parent_estimate (f : Family n T R X p) (e : Encoding n T R D X p Z score key)
    (hw : Law w) (hk : 0 < k) (A : ℝ) (hA : Combine (depth R) k A)
    {r C : ℕ} (he : ExclusionAt r C) (ρ : ℕ → ℕ) (a s : ℕ)
    (hρ : labelsOK ρ D s) (hs : 0<s) (hsn : 16*s ≤ n)
    (hbig : R*n ≤ 2^s) (hr : 4*n ≤ s*r) :
    (∑ i : Fin k, unresolved w Z D ρ (a+i.val*s) s) ≤
     (1-1/A)*unresolved w Z D ρ a (k*s) + 1/A*(↑(8*s)*baseK (depth R)) +
         k*(3*Real.log (modulus C R n)) := by
  let V := contributions hk T D a s X score ρ
  let cl := classTag (modulus C R n) T X p key
  let U : Fin k → Ω → ℕ → ℤ := fun i => visible D Z ρ (a+i.val*s) s
  have ho (i : Fin k) (u v : Ω) (hcl : cl u=cl v) (hvis : U i u=U i v)
      (j : Fin k) (hj : j ≠ i) : V j u=V j v := by
    obtain ⟨hp,_,hkey⟩ := tag_eq f e C u v hcl
    exact other_contribution hk e a s ρ hρ.1 i u v hp hkey hvis j hj
  have g (u : Ω) : ∑ i, V i u = X u T :=
    contributions_sum hk T D a s X score ρ u
  refine le_trans (hA hw (visible D Z ρ a (k*s)) U cl V (8*s) (fun t => X t T) ?_
    g (f.porous _ (by omega)) (fun i u v _ => ho i u v) ?_) ?_
  · intro i u v hcl
    have ht := Nat.mul_le_mul_right s i.isLt
    rw [Nat.succ_mul] at ht
    exact vis_refine (Nat.le_add_right _ _) (by omega) hcl
  · intro i u v _ hcl hvis hpre
    have hu : pre (8*s) (X u T) = pre (8*s) (X v T) := by
      rw [← g, ← g]
      unfold pre
      rw [Int.cast_sum, Int.cast_sum]
      apply sum_congr rfl
      intro j _
      by_cases h : j = i
      · subst j; exact hpre
      · rw [ho i u v hcl hvis j h]
    apply block_injective f e he hs (by omega) hbig hr u v hcl (min (a+i.val*s) D)
      (min (a+i.val*s+2*s) D) (by omega) (by omega) (by omega) _ hu
    exact encloses _ _ hρ u v hvis
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (tag_entropy hw C n T R X p key) (by positivity))
end ErasureEntropy
end

/-! ## Tree -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace ErasureEntropy

open ErasureCheck
variable {Ω : Type} {n T R D : ℕ} {X : Ω → ℕ → ℤ} {p : Ω → ℕ → ℕ}

variable {k : ℕ} {Z score : ℕ → Ω → ℤ} {key : Ω → ℤ}

theorem base_pos (K : ℕ) : 0 < baseK K := by
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold baseK
  positivity

theorem contract (A : ℝ) (ha : 1 ≤ A) : 0 ≤ 1-1/A ∧ 1-1/A < 1 := by
  have h0 : 0 < A := by linarith
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ h0).mpr (by linarith)),
    sub_lt_self _ (by positivity)⟩

def price (R k : ℕ) := 16*baseK (depth R)/(k:ℝ)

theorem iterate_price {A : ℝ} (ha : 1 ≤ A) (z β : ℝ) (s k : ℕ) (hk : 0 < k)
    (d : ℕ) (u t : ℝ) (h : u ≤ (1-1/A)*z + 1/A*((↑(8*s):ℝ)*β) + t)
    (ht : t ≤ 1/A*(8*s*β)) :
    (1-1/A)^d*u + (↑k:ℝ)*((1-(1-1/A)^d)*(16*β/k)*s) ≤
      (1-1/A)^(d+1)*z + (1-(1-1/A)^(d+1))*(16*β/k)*(↑(k*s):ℝ) := by
  have hc := (contract _ ha).1
  have hk' : (k:ℝ) ≠ 0 := by positivity
  push_cast at h ⊢
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left
    (h.trans (add_le_add le_rfl ht)) (pow_nonneg hc d)) le_rfl) ?_
  right
  rw [pow_succ]
  generalize (1 - 1/A)^d = q
  have hne : A ≠ 0 := by linarith
  field_simp
  ring

variable [Fintype Ω] {w : Ω → ℝ}

theorem tree_bound (f : Family n T R X p) (e : Encoding n T R D X p Z score key)
    (hw : Law w) (hk : 32 ≤ k) (A : ℝ) (ha : 1 ≤ A) (hA : Combine (depth R) k A)
    {r C : ℕ} (he : ExclusionAt r C) (ρ : ℕ → ℕ) (L : ℕ)
    (hρ : labelsOK ρ D L) (hL : 0<L) (hbig : R*n ≤ 2^L) (hr : 4*n ≤ L*r)
    (htag : (k:ℝ)*(3*Real.log (modulus C R n)) ≤ 1/A*(8*L*baseK (depth R)))
    (d a : ℕ) (hroot : k^d*L ≤ 2*n) :
    erased w Z D ρ a (k^d*L) ≤
      (1-1/A)^d*unresolved w Z D ρ a (k^d*L) +
       (1-(1-1/A)^d)*price R k*(↑(k^d*L):ℝ) := by
  have hk' : 0 < k := by omega
  induction d generalizing a with
  | zero => simpa using erased_sub hw Z D ρ a L
  | succ d ih =>
    let s := k^d*L
    have hls : L ≤ s := Nat.le_mul_of_pos_left _ (by positivity)
    have hroot' : k*s ≤ 2*n := by rw [pow_succ',mul_assoc] at hroot; exact hroot
    have hsn : 16*s ≤ n := by nlinarith [Nat.mul_le_mul_right s hk]
    have hq : labelsOK ρ D s := ⟨hρ.1,fun i hi =>
      ⟨(hρ.2 i hi).1,le_trans (hρ.2 i hi).2 (Nat.add_le_add_left hls _)⟩⟩
    have hpar := parent_estimate f e hw hk' A hA he ρ a s hq (by omega) hsn
      (hbig.trans (Nat.pow_le_pow_right (by decide) hls))
      (hr.trans (Nat.mul_le_mul_right _ hls))
    have htag' : (k:ℝ)*(3*Real.log (modulus C R n)) ≤ 1/A*(8*s*baseK (depth R)) := by
      have hA0 : 0 < A := by linarith
      have hβ := base_pos (depth R)
      apply le_trans htag
      gcongr
    have step := sum_le_sum (s:=univ) (fun i : Fin k => fun _ =>
      ih (a+i.val*s) (show k^d*L ≤ 2*n from (show s ≤ 2*n by omega)))
    rw [sum_add_distrib, ← Finset.mul_sum, sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul] at step
    rw [pow_succ' k, mul_assoc (k:ℕ), erased_split]
    exact step.trans (iterate_price ha _ _ s k hk' d _ _ hpar htag')
end ErasureEntropy
end

/-! ## Scales -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace ErasureEntropy

open ErasureCheck
variable {Ω : Type} {n T R D : ℕ} {X : Ω → ℕ → ℤ} {p : Ω → ℕ → ℕ}


theorem square_pow (L : ℕ) (h : 4 ≤ L) : L*L ≤ 2^L := by
  induction L, h using Nat.le_induction with
  | base => decide
  | succ i hi ih => rw [pow_succ]; nlinarith

theorem eventually_log (c : ℝ) (hc : 0 < c) (q : ℕ) (hq : 0 < q) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, Real.log ((q:ℝ)*L) ≤ c*L := by
  let t := c / 2
  have ht : 0 < t := by unfold t; positivity
  have hq' : 0 < (q:ℝ) := by positivity
  obtain ⟨u,hu⟩ := exists_nat_gt (Real.log (q/t)/t)
  refine ⟨u+1,?_⟩
  intro L hL
  have hp : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : Real.log (q/t) ≤ L*t :=
    (div_le_iff₀ ht).mp (hu.le.trans (by exact_mod_cast (show u ≤ L by omega)))
  have e : (q:ℝ)*L = q/t*(L*t) := by field_simp
  rw [e,Real.log_mul (by positivity) (by positivity)]
  have h2 := Real.log_le_sub_one_of_pos (mul_pos hp ht)
  linarith [show c * (L:ℝ) = 2*(L*t) by unfold t; ring]

theorem tag_budget (R C k q : ℕ) (hk : 0 < k) (A : ℝ) (ha : 1 ≤ A) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n ≤ q*L,
      (k:ℝ)*(3*Real.log (modulus C R n)) ≤ 1/A*(8*L*baseK (depth R)) := by
  let Q := (C*R+R*R+R+10)*(q+1)
  have hq : 0<Q := by unfold Q; positivity
  let c := (8*baseK (depth R))/(3*A*k)
  have hb := base_pos (depth R)
  have ha' : 0<A := by linarith
  have hc : 0<c := by unfold c; positivity
  obtain ⟨L₀,hL₀⟩ := eventually_log c hc Q hq
  refine ⟨L₀+1,?_⟩
  intro L hL n hn
  have hscale : modulus C R n ≤ Q*L := by
    unfold modulus Q
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    nlinarith
  have hlog := (Real.log_le_log (by unfold modulus; positivity)
    (show (modulus C R n:ℝ) ≤ (Q:ℝ)*L by exact_mod_cast hscale)).trans (hL₀ L (by omega))
  calc
    _ ≤ (k:ℝ)*(3*(c*L)) := by gcongr
    _ = _ := by unfold c; field_simp

theorem scales (R q n L₀ : ℕ) (hq : 0 < q)
    (hn : (L₀+4+R*q+1)*q ≤ n) :
    let L := n/q+1
    0<L ∧ L₀ ≤ L ∧ n ≤ q*L ∧ q*L ≤ 2*n ∧ R*n ≤ 2^L := by
  let L := n/q+1
  have h := (Nat.le_div_iff_mul_le hq).mpr hn
  have hle : n ≤ q*L := by
    unfold L
    rw [Nat.mul_comm, Nat.add_mul,one_mul]
    exact (Nat.lt_div_mul_add hq).le
  have hqle : q ≤ n := (Nat.le_mul_of_pos_left q (by omega)).trans hn
  refine ⟨by omega,by omega,hle,?_,?_⟩
  · change q*L ≤ _
    unfold L
    rw [Nat.mul_comm,Nat.add_mul,one_mul]
    have ht := Nat.div_mul_le_self n q
    omega
  · change R*n ≤ 2^L
    calc
      R*n ≤ R*(q*L) := Nat.mul_le_mul_left _ hle
      _ = R*q*L := (Nat.mul_assoc _ _ _).symm
      _ ≤ L*L := Nat.mul_le_mul_right _ (by unfold L; omega)
      _ ≤ 2^L := square_pow _ (by unfold L; omega)

theorem source_ent [Fintype Ω] {w : Ω → ℝ} (hw : Law w)
    (f : Family n T R X p) :
    H w (id : Ω → Ω) ≤ (n:ℝ)+1 := by
  let a := fun i : Ω => pre (n+1) (X i 0)
  have e : H w id ≤ H w a := by
    apply lower_H hw.nn
    intro i j h
    apply f.start_inj
    apply sub_eq_zero.mp
    by_contra hn
    have hd := (pre_eq _ _ _).mp h
    have hb := Int.natAbs_le_of_dvd_ne_zero hd hn
    rw [Int.natAbs_pow] at hb
    have hh : 2^(n+1) ≤ 2^n := hb.trans (f.distance i j)
    exact (Nat.pow_lt_pow_right (by decide : (1:ℕ)<2) (Nat.lt_succ_self n)).not_ge hh
  have hh := Hcard hw a
  rw [ZMod.card,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hh
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hnon := Real.log_nonneg (by norm_num : (1:ℝ)≤2)
  apply e.trans
  apply hh.trans
  push_cast
  nlinarith

theorem width_choice (R : ℕ) (b : ℝ) (hb : 0 < b) :
    ∃ k : ℕ, 32 ≤ k ∧ price R k ≤ b/4 := by
  obtain ⟨k,h⟩ := exists_nat_gt (64 * baseK (depth R) / b)
  refine ⟨k+32,by omega,?_⟩
  unfold price
  rw [div_le_iff₀ (by positivity)]
  push_cast
  have hh := (div_lt_iff₀ hb).mp h
  nlinarith

theorem finite_erasure (sp : ThreePlace) (R : ℕ) (hR : 0 < R) (b : ℝ) (hb : 0 < b) :
    ∃ q N : ℕ, 0 < q ∧ ∀ n ≥ N, ∀ {Ω : Type} [Fintype Ω] {w : Ω → ℝ}, Law w →
    ∀ {T D : ℕ} {X : Ω → ℕ → ℤ} {p : Ω → ℕ → ℕ}
      {Z score : ℕ → Ω → ℤ} {key : Ω → ℤ}, Family n T R X p →
    Encoding n T R D X p Z score key →
    ∀ (ρ : ℕ → ℕ), labelsOK ρ D (n/q+1) → erased w Z D ρ 0 D ≤ b*n := by
  obtain ⟨k,hk,hprice⟩ := width_choice R b hb
  have hk' : 0 < k := by omega
  obtain ⟨A,ha,hA⟩ := combine (depth R) k (by unfold depth; positivity) hk'
  obtain ⟨d,hd⟩ := exists_pow_lt_of_lt_one (show 0 < b/4 by positivity) (contract A ha).2
  let q := k^d
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨C,hc⟩ := axis_injective sp (4*q) (by positivity)
  have he : ExclusionAt (4*q) C := hc
  obtain ⟨L₀,hL₀⟩ := tag_budget R C k q hk' A ha
  refine ⟨q,(L₀+4+R*q+1)*q,hq,?_⟩
  intro n hn Ω inst w hw T D X p Z score key f enc ρ hρ
  let L := n/q+1
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  obtain ⟨hl,h0,hroot,hsize,hlarge⟩ := scales R q n L₀ hq hn
  have first := tree_bound f enc hw hk A ha hA he ρ L hρ hl hlarge
    (show 4*n ≤ L*(4*q) by change n ≤ q*L at hroot; nlinarith)
    (hL₀ _ h0 n hroot) d 0 hsize
  have hx := erased_le_longer (a:=0) hw Z D ρ (enc.size.trans hroot)
  have hcount : unresolved w Z D ρ 0 (q*L) ≤ 2*(n:ℝ) := by
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn0
    exact (given_upper hw id _).trans ((source_ent hw f).trans (by linarith))
  have hqL : ((q*L:ℕ):ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast hsize
  have hpow := pow_nonneg (contract A ha).1 d
  have h1 := pow_le_one₀ (contract A ha).1 (contract A ha).2.le (n:=d)
  have hp : 0 ≤ price R k := div_nonneg (mul_nonneg (by norm_num) (base_pos _).le) (by positivity)
  refine (hx.trans first).trans ?_
  change (1-1/A)^d*unresolved w Z D ρ 0 (q*L)+(1-(1-1/A)^d)*price R k*↑(q*L) ≤ _
  calc
    _ ≤ (b/4)*(2*n) + (1:ℝ)*(b/4)*(2*n) :=
      add_le_add
        ((mul_le_mul_of_nonneg_left hcount hpow).trans
          (mul_le_mul_of_nonneg_right hd.le (by positivity)))
        (mul_le_mul (mul_le_mul (by linarith) hprice hp one_pos.le)
          hqL (by positivity) (by positivity))
    _ = _ := by ring
end ErasureEntropy
end

/-! ## Strip -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace ErasureEntropy

open ErasureCheck

def gap (x : ℕ) : ℕ := multiplicity 2 (3*x+1)
def S (x : ℕ) : ℕ := (3*x+1)/2^(gap x)
def site (x i : ℕ) : ℕ := S^[i] x
def clock (x i : ℕ) : ℕ := ∑ j ∈ range i, gap (site x j)

theorem gap_eq (x : ℕ) : 2^(gap x)*S x=3*x+1 :=
  Nat.mul_div_cancel' (pow_multiplicity_dvd _ _)

theorem gap_pos (x : ℕ) (hx : Odd x) : 0 < gap x := by
  refine (show 1 ≤ multiplicity 2 (3*x+1) from ?_)
  rw [← multiplicity_dvd_iff_le (by omega : 3*x+1 ≠ 0),pow_one]
  rw [Nat.odd_iff] at hx
  omega

theorem S_odd (x : ℕ) : Odd (S x) := by
  have hn : ¬2^(gap x + 1) ∣ 3*x+1 := pow_succ_multiplicity_not_dvd (by omega)
  have hh : ¬(2:ℕ) ∣ S x := by
    intro hd
    apply hn
    rw [pow_succ,← gap_eq x]
    exact mul_dvd_mul (dvd_refl _) hd
  rw [Nat.odd_iff]
  omega

theorem site_odd (x : ℕ) (hx : Odd x) (i : ℕ) : Odd (site x i) := by
  cases i with
  | zero => exact hx
  | succ i => rw [show site x (i+1) = S (site x i) by exact Function.iterate_succ_apply' _ _ _]; exact S_odd (site x i)

theorem clock_next (x i : ℕ) : clock x (i+1) = clock x i + gap (site x i) :=
  sum_range_succ _ _

theorem forward (x T : ℕ) : Path T (fun i => (site x i:ℤ)) (clock x) := by
  constructor
  · simp [clock]
  · intro i _
    dsimp only
    rw [clock_next,pow_add,mul_assoc]
    have eq : site x (i+1) = S (site x i) := Function.iterate_succ_apply' _ _ _
    rw [eq, show (2:ℤ)^(gap (site x i))*S (site x i) = 3*(site x i:ℤ)+1 by
      exact_mod_cast gap_eq (site x i)]

theorem clock_inc (x : ℕ) (h : Odd x) : StrictMono (clock x) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [clock_next]
  exact Nat.lt_add_of_pos_right (gap_pos _ (site_odd x h i))

def alpha : ℝ := Real.logb 2 3
def m (Y : ℕ) : ℝ := Real.logb 2 Y
def nBits (Y : ℕ) := ⌈m Y⌉₊
def cut (R : ℝ) (Y : ℕ) := ⌈(m Y + Real.logb 2 R + 4)/alpha⌉₊

def admissible (R : ℝ) (Y : ℕ) (a : ℤ) (x : ℕ) : Prop :=
  0 < x ∧ Odd x ∧ a ≤ (x:ℤ) ∧ (x:ℤ) < a+Y ∧
  ∃ φ : ℝ, ∀ i ≤ nBits Y, 0 ≤ φ+i*alpha-clock x i ∧ φ+i*alpha-clock x i ≤ Real.logb 2 R

theorem base_two (n : ℕ) : Real.logb 2 ((2:ℝ)^n) = (n:ℝ) := by
  rw [Real.logb_pow, Real.logb, div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',mul_one]

theorem alphab : (19:ℝ)/12 ≤ alpha ∧ alpha ≤ 2 := by
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by norm_num : 0 < (2:ℝ)^19) (by norm_num : (2:ℝ)^19 ≤ 3^12)
  rw [base_two, Real.logb_pow] at h
  have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<3)
    (by norm_num : (3:ℝ) ≤ 2^2)
  rw [base_two] at hh
  unfold alpha
  norm_num at h hh
  constructor <;> linarith

theorem to_powers {R : ℝ} (hR : 1 < R) {i j : ℕ}
    (hlo : (i:ℝ)*alpha - j ≤ Real.logb 2 R)
    (hhi : (j:ℝ) - i*alpha ≤ Real.logb 2 R) :
    3^i ≤ ⌈R⌉₊*2^j ∧ 2^j ≤ ⌈R⌉₊*3^i := by
  have hr : 0 < R := by linarith
  have h1 : (3:ℝ)^i ≤ R*2^j := by
    rw [← Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity),
      Real.logb_mul hr.ne' (by positivity),base_two,Real.logb_pow]
    unfold alpha at hlo
    linarith
  have h2 : (2:ℝ)^j ≤ R*3^i := by
    rw [← Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity),
      Real.logb_mul hr.ne' (by positivity),base_two,Real.logb_pow]
    unfold alpha at hhi
    linarith
  have hh1 := h1.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil R) (by positivity))
  have hh2 := h2.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil R) (by positivity))
  exact ⟨by exact_mod_cast hh1, by exact_mod_cast hh2⟩

theorem strip (R : ℝ) (Y : ℕ) (a : ℤ) {x : ℕ} (hx : admissible R Y a x)
    (i : ℕ) (hi : i ≤ nBits Y) :
    i*alpha - clock x i ≤ Real.logb 2 R ∧ (clock x i:ℝ) - i*alpha ≤ Real.logb 2 R := by
  obtain ⟨_,_,_,_,φ,hφ⟩ := hx
  have h0 := hφ 0 (Nat.zero_le _)
  simp [clock] at h0
  have hh := hφ i hi
  constructor <;> linarith

variable {Ω : Type}

def states (x : Ω → ℕ) (u : Ω) (i : ℕ) : ℤ := site (x u) i
def clocks (x : Ω → ℕ) (u : Ω) := clock (x u)

theorem bits_bound (Y : ℕ) (hy : 0<Y) : Y ≤ 2^(nBits Y) := by
  have hh : Real.logb 2 Y ≤ (nBits Y:ℝ) := Nat.le_ceil _
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity),Real.rpow_natCast] at hh
  exact_mod_cast hh

theorem time_bounds (R : ℝ) (Y : ℕ) (hR : 1<R) (hy : 0<Y)
    (hbig : 48*(Real.logb 2 R+2) ≤ m Y) :
    cut R Y ≤ nBits Y ∧ 3^(cut R Y) ≤ 2^(2*nBits Y) ∧
    (∀ a x, admissible R Y a x →
      nBits Y ≤ clock x (cut R Y) ∧
      2*clock x (cut R Y)+nBits Y ≤ 2*clock x (nBits Y)) := by
  have hr := Real.logb_pos (by norm_num : (1:ℝ)<2) hR
  have hm := Real.logb_nonneg (by norm_num : (1:ℝ)<2)
    (by exact_mod_cast hy : (1:ℝ) ≤ Y)
  change 0 ≤ m Y at hm
  obtain ⟨ha,hb⟩ := alphab
  have ha' : 0 < alpha := by linarith
  have ht0 : 0 ≤ (m Y+Real.logb 2 R+4)/alpha := by positivity
  have ht : (cut R Y : ℝ) < (m Y+Real.logb 2 R+4)/alpha+1 := Nat.ceil_lt_add_one ht0
  have ht' : ((cut R Y:ℝ)-1)*alpha < m Y + Real.logb 2 R + 4 :=
    (lt_div_iff₀ ha').mp (by linarith)
  have ht2 : m Y+Real.logb 2 R+4 ≤ (cut R Y:ℝ)*alpha :=
    (div_le_iff₀ ha').mp (Nat.le_ceil _)
  have hn : m Y ≤ (nBits Y:ℝ) := Nat.le_ceil _
  have hn2 : (nBits Y:ℝ) < m Y + 1 := Nat.ceil_lt_add_one hm
  have hcut : cut R Y ≤ nBits Y := by
    have hc : (cut R Y:ℝ) ≤ nBits Y := by
      nlinarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) (cut R Y))]
    exact_mod_cast hc
  refine ⟨hcut,?_,?_⟩
  · have hc : (3:ℝ)^(cut R Y) ≤ 2^(2*nBits Y) := by
      rw [← Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity),
        base_two,Real.logb_pow]
      push_cast
      change (cut R Y:ℝ)*alpha ≤ _
      linarith
    exact_mod_cast hc
  · intro a x hx
    obtain ⟨hc,hc'⟩ := strip R Y a hx _ hcut
    have hp := (strip R Y a hx (nBits Y) le_rfl).1
    have h1 : (nBits Y:ℝ) ≤ clock x (cut R Y) := by linarith
    have h2 : 2*(clock x (cut R Y):ℝ)+nBits Y ≤ 2*clock x (nBits Y) := by
      nlinarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) (nBits Y))]
    exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩

theorem actual_family (R : ℝ) (Y : ℕ) (a : ℤ) (hR : 1<R) (hy : 0<Y)
    (hbig : 48*(Real.logb 2 R+2) ≤ m Y)
    (x : Ω → ℕ) (inj : Function.Injective x) (valid : ∀ u, admissible R Y a (x u)) :
    Family (nBits Y) (cut R Y) ⌈R⌉₊ (states x) (clocks x) := by
  obtain ⟨ht,hs,hw⟩ := time_bounds R Y hR hy hbig
  have hv u := hw a (x u) (valid u)
  have hb (u : Ω) (i : ℕ) (hi : i ≤ nBits Y) :=
    to_powers hR (strip R Y a (valid u) i hi).1 (strip R Y a (valid u) i hi).2
  refine ⟨Nat.ceil_pos.mpr (by linarith),ht,hs,?_,?_,
    fun u => forward _ _,?_,fun u => clock_inc _ (valid u).2.1,
    fun u i hi => (hb u i hi).1,fun u i hi => (hb u i hi).2,
    fun u => (hv u).1,fun u => (hv u).2⟩
  · intro u v h
    apply inj
    exact_mod_cast (show (x u:ℤ)=x v from h)
  · intro u v
    change ((x u:ℤ)-x v).natAbs ≤ _
    apply le_trans _ (bits_bound Y hy)
    have hu := (valid u).2.2
    have hv' := (valid v).2.2
    omega
  · intro u i _
    have hn := Nat.odd_iff.mp (site_odd _ (valid u).2.1 i)
    unfold states
    omega
end ErasureEntropy
end

/-! ## Partition -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace ErasureEntropy

variable {D J L : ℕ} {b : ℕ → ℕ}

structure Partition (D J : ℕ) (b : ℕ → ℕ) (width : ℝ) : Prop where
  first : b 0 = 0
  last : b J = D
  ordered : ∀ i j, i<j → j≤J → b i < b j
  mesh : ∀ i < J, ((b (i+1)-b i:ℕ):ℝ) ≤ width

def left (J : ℕ) (b : ℕ → ℕ) (i : ℕ) :=
  ((range J).filter (fun j => b j ≤ i)).sup b

variable {δ : ℝ} (p : Partition D J b δ)
include p

theorem cell (i : ℕ) (hi : i < D) : ∃ j < J, b j ≤ i ∧ i < b (j+1) := by
  have hh : ∀ t : ℕ, i < b t → ∃ j < t, b j ≤ i ∧ i < b (j+1) := by
    intro t
    induction t with
    | zero => simp [p.first]
    | succ t ih =>
      intro ht
      by_cases h : b t ≤ i
      · exact ⟨t, Nat.lt_succ_self _,h,ht⟩
      · obtain ⟨j,hj,hj'⟩ := ih (by omega)
        exact ⟨j,by omega,hj'⟩
  exact hh J (by rwa [p.last])

theorem left_of (i j : ℕ) (hj : j<J) (h1 : b j ≤ i) (h2 : i < b (j+1)) :
    left J b i = b j := by
  apply le_antisymm
  · apply Finset.sup_le
    intro t ht
    obtain ⟨hjt,ht'⟩ := mem_filter.mp ht
    have hle : t<J := mem_range.mp hjt
    rcases lt_trichotomy t j with h | h | h
    · exact (p.ordered _ _ h hj.le).le
    · rw [h]
    · rcases Nat.eq_or_lt_of_le (show j+1≤t by omega) with rfl | ht
      · omega
      · have := p.ordered _ _ ht hle.le
        omega
  · exact Finset.le_sup (f:=b) (mem_filter.mpr ⟨mem_range.mpr hj,h1⟩)

theorem left_cell (i : ℕ) (hi : i<D) (j : ℕ) (hj : j<J) :
    left J b i=b j ↔ b j ≤ i ∧ i < b (j+1) := by
  refine ⟨?_,fun h => left_of p _ _ hj h.1 h.2⟩
  obtain ⟨t,ht,h1,h2⟩ := cell p i hi
  rw [left_of p _ _ ht h1 h2]
  intro he
  rcases lt_trichotomy t j with h|h|h
  · have := p.ordered _ _ h hj.le; omega
  · subst t; exact ⟨h1,h2⟩
  · have := p.ordered _ _ h ht.le; omega

theorem labels_of_partition (hd : δ ≤ L) : labelsOK (left J b) D L := by
  constructor
  · intro i j hij
    apply Finset.sup_le
    intro t ht
    obtain ⟨ht,hb⟩ := mem_filter.mp ht
    exact le_sup (f:=b) (mem_filter.mpr ⟨ht,hb.trans hij⟩)
  · intro i hi
    obtain ⟨j,hj,h1,h2⟩ := cell p i hi
    rw [left_of p _ _ hj h1 h2]
    have hsz : b (j+1)-b j ≤ L := by exact_mod_cast (p.mesh j hj).trans hd
    omega

omit p
variable {Ω : Type} [Fintype Ω] {w : Ω → ℝ}

/-- A block and its complement each retain their original coordinate labels. -/
def kept (D : ℕ) (Z : ℕ → Ω → ℤ) (a b : ℕ) (u : Ω) (t : ℕ) : ℤ :=
  if t < D ∧ (t<a ∨ b≤t) then Z t u else 0
def hidden (Z : ℕ → Ω → ℤ) (a b : ℕ) (u : Ω) (t : ℕ) : ℤ :=
  if a ≤ t ∧ t < b then Z t u else 0

def eraseBits (w : Ω → ℝ) (Z : ℕ → Ω → ℤ) (D J : ℕ) (b : ℕ → ℕ) : ℝ :=
  (∑ i ∈ range J, givenH w (hidden Z (b i) (b (i+1)))
                            (kept D Z (b i) (b (i+1)))) / Real.log 2

include p
theorem exact_term (w : Ω → ℝ) (Z : ℕ → Ω → ℤ) (i : ℕ) (hi : i<J) :
    givenH w (hidden Z (b i) (b (i+1))) (kept D Z (b i) (b (i+1))) =
    givenH w (entire D Z) (visible D Z (left J b) (b i) 1) := by
  have hk : kept D Z (b i) (b (i+1)) = visible D Z (left J b) (b i) 1 := by
    funext u t
    have hq : (t<D ∧ (t<b i ∨ b (i+1)≤t)) ↔
        (t<D ∧ (left J b t < b i ∨ b i+1≤left J b t)) := by
      by_cases h : t<D
      · have := left_cell p t h i hi; omega
      · simp [h]
    simp only [kept,visible,hq]
  have ht : b (i+1) ≤ D := by
    rw [← p.last]
    rcases Nat.eq_or_lt_of_le (show i+1 ≤ J by omega) with he|he
    · rw [he]
    exact (p.ordered _ _ he le_rfl).le
  have hj : H w (joinObs (hidden Z (b i) (b (i+1))) (kept D Z (b i) (b (i+1)))) =
            H w (entire D Z) := by
    apply same_partition
    intro u v
    rw [ent_eq]
    simp only [joinObs,Prod.mk.injEq]
    constructor
    · rintro ⟨h1,h2⟩ t h
      by_cases h3 : b i≤t ∧ t < b (i+1)
      · simpa [hidden,h3] using congrFun h1 t
      · have h4 : t < b i ∨ b (i+1) ≤ t := by omega
        simpa [kept,h,h4] using congrFun h2 t
    · intro h
      constructor
      · funext t
        unfold hidden
        split
        · exact h t (by omega)
        · rfl
      · funext t
        unfold kept
        split
        · exact h t (by omega)
        · rfl
  rw [cond_as_diff]
  unfold givenH
  rw [hj,hk]

theorem partition_erased (hw : Law w) (Z : ℕ → Ω → ℤ) :
    eraseBits w Z D J b * Real.log 2 ≤ erased w Z D (left J b) 0 D := by
  have hne := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  unfold eraseBits erased
  rw [div_mul_cancel₀ _ hne]
  simp only [Nat.zero_add]
  let cost := fun i => givenH w (entire D Z) (visible D Z (left J b) i 1)
  have inj : Set.InjOn b (↑(range J)) := by
    intro i hi j hj he
    have h1 : i < J := mem_range.mp hi
    have h2 : j < J := mem_range.mp hj
    rcases lt_trichotomy i j with h|h|h
    · have := p.ordered _ _ h h2.le; omega
    · exact h
    · have := p.ordered _ _ h h1.le; omega
  have sub : (range J).image b ⊆ range D := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    apply mem_range.mpr
    rw [← p.last]
    exact p.ordered _ _ (mem_range.mp hj) le_rfl
  apply le_trans (b:=∑ i ∈ (range J).image b, cost i)
  · rw [sum_image inj]
    exact le_of_eq (sum_congr rfl (fun i hi => exact_term p w Z i (mem_range.mp hi)))
  · exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => givenH_nonneg hw.nn _ _)
end ErasureEntropy
end

/-! ## Erasure -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace ErasureEntropy

open ErasureCheck

/-- The record of actual gap counts, in integers. -/
def gapRecord {Ω : Type} (x : Ω → ℕ) (j : ℕ) (u : Ω) : ℤ :=
  gap (site (x u) j)

/-- All interval origins, all laws on distinct starts and every consecutive
    partition of either record are covered by the same mesh and threshold.
    The bound here is in bits, including the division by log 2 in eraseBits. -/
def Erasure : Prop :=
  ∀ R : ℝ, 1 < R → ∀ ε : ℝ, 0 < ε →
  ∃ δ : ℝ, 0 < δ ∧ ∃ Y₀ : ℕ,
  ∀ Y : ℕ, 2 ≤ Y → Y₀ ≤ Y → ∀ a : ℤ,
  ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ), Law w →
  ∀ x : Ω → ℕ, Function.Injective x → (∀ u, admissible R Y a (x u)) →
    (∀ (J : ℕ) (b : ℕ → ℕ), Partition (nBits Y) J b (δ*m Y) →
      eraseBits w (digits a (states x)) (nBits Y) J b ≤ ε*m Y) ∧
    (∀ (J : ℕ) (b : ℕ → ℕ), Partition (cut R Y) J b (δ*m Y) →
      eraseBits w (gapRecord x) (cut R Y) J b ≤ ε*m Y)

theorem gapRecord_eq {Ω : Type} (x : Ω → ℕ) : gapRecord x = gaps (clocks x) := by
  funext i u
  simp [gapRecord, gaps,clocks,clock_next]

theorem erasure_from_subspace (sp : ThreePlace) : Erasure := by
  intro R hR ε hε
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hB : 0 < ⌈R⌉₊ := Nat.ceil_pos.mpr (by linarith)
  let b₀ := ε * Real.log 2 / 2
  have hb : 0 < b₀ := by unfold b₀; positivity
  obtain ⟨q,N,hq,hfin⟩ := finite_erasure sp ⌈R⌉₊ hB b₀ hb
  let M := ⌈48*(Real.logb 2 R+2)⌉₊
  let L := N+M+1
  refine ⟨1/(q:ℝ),by positivity,2^L,?_⟩
  intro Y h2Y hY a Ω inst w hw x inj valid
  have hy : 0 < Y := by omega
  have hm : (L:ℝ) ≤ m Y := by
    have hp : (2:ℝ)^L ≤ (Y:ℝ) := by exact_mod_cast hY
    simpa only [base_two,m] using Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
      (by positivity : (0:ℝ)<2^L) hp
  have hmL : (M:ℝ) ≤ m Y := le_trans (by exact_mod_cast (show M ≤ L by unfold L; omega)) hm
  have hbig : 48*(Real.logb 2 R+2) ≤ m Y := (Nat.le_ceil _).trans hmL
  have hn : m Y ≤ (nBits Y:ℝ) := Nat.le_ceil _
  have hN : N ≤ nBits Y := by
    have he : (N:ℝ) ≤ nBits Y := (le_trans
      (show (N:ℝ) ≤ L by exact_mod_cast (show N≤L by unfold L; omega)) hm).trans hn
    exact_mod_cast he
  have hm1 : (1:ℝ) ≤ m Y :=
    (show (1:ℝ) ≤ L by exact_mod_cast (show 1≤L by unfold L; omega)).trans hm
  have hn2 : (nBits Y:ℝ) ≤ 2*m Y := by
    have ht : (nBits Y:ℝ) < m Y+1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ m Y)
    linarith
  have hd : 1/(q:ℝ) * m Y ≤ ((nBits Y/q+1:ℕ):ℝ) := by
    have hq' : (0:ℝ) < q := by positivity
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hq']
    apply hn.trans
    exact_mod_cast (show nBits Y ≤ (nBits Y/q+1)*q by
      rw [Nat.add_mul,one_mul]
      exact (Nat.lt_div_mul_add hq).le)
  have f := actual_family R Y a hR hy hbig x inj valid
  have finish {D : ℕ} {Z score : ℕ → Ω → ℤ} {key : Ω → ℤ}
      (en : Encoding (nBits Y) (cut R Y) ⌈R⌉₊ D (states x) (clocks x) Z score key)
      (J : ℕ) (b : ℕ → ℕ) (hparts : Partition D J b (1/(q:ℝ)*m Y)) :
      eraseBits w Z D J b ≤ ε*m Y := by
    let ρ := left J b
    have hmesh := labels_of_partition hparts hd
    have final := hfin _ hN hw f en ρ hmesh
    apply (mul_le_mul_iff_of_pos_right h2).mp
    apply (partition_erased hparts hw Z).trans
    apply final.trans
    calc
      _ ≤ b₀*(2*m Y) := mul_le_mul_of_nonneg_left hn2 hb.le
      _ = _ := by unfold b₀; ring
  constructor
  · apply finish (bitEncoding f a ?_)
    intro u
    have h := (valid u).2.2
    have hd' : ((Y:ℕ):ℤ) ≤ (2:ℤ)^(nBits Y) := by exact_mod_cast bits_bound Y hy
    change 0 ≤ (x u:ℤ)-a ∧ (x u:ℤ)-a < 2^(nBits Y)
    omega
  · rw [gapRecord_eq]
    exact finish (gapEncoding f)
end ErasureEntropy
end

/-! ## Readout -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace ErasureEntropy

variable {Ω : Type} [Fintype Ω] {w : Ω → ℝ}

omit [Fintype Ω] in
theorem kept_eq (D : ℕ) (Z : ℕ → Ω → ℤ) (a b : ℕ) (u v : Ω) :
    kept D Z a b u = kept D Z a b v ↔
    ∀ t < D, t < a ∨ b ≤ t → Z t u=Z t v := by
  constructor
  · intro h t ht hp
    have hh := congrFun h t
    simpa [kept,ht,hp] using hh
  · intro h
    funext t
    unfold kept
    split
    · exact h t (by tauto) (by tauto)
    · rfl

theorem block_uncertainty (hw : Law w) (D a b : ℕ) (hb : b≤D) (Z : ℕ → Ω → ℤ) :
    CollatzStatement.uncertainty w Z D a b =
      givenH w (hidden Z a b) (kept D Z a b) / Real.log 2 := by
  have jointEq : H w (joinObs (hidden Z a b) (kept D Z a b)) = H w (entire D Z) := by
    apply same_partition
    intro u v
    rw [ent_eq]
    simp only [joinObs,Prod.mk.injEq,kept_eq]
    constructor
    · rintro ⟨h1,h2⟩ t h
      by_cases h3 : a≤t ∧ t<b
      · simpa [hidden,h3] using congrFun h1 t
      · exact h2 t h (by omega)
    · intro h
      refine ⟨?_, fun t ht _ => h t ht⟩
      funext t
      unfold hidden
      split
      · exact h t (by omega)
      · rfl
  have eq1 (i : Ω) : mass w (kept D Z a b) (kept D Z a b i) =
      ∑ v, if (∀ t < D, (t<a ∨ b≤t) → Z t v=Z t i) then w v else 0 := by
    unfold mass
    apply sum_congr rfl
    intro j _
    simp only [kept_eq]
  have eq2 (i : Ω) : mass w (entire D Z) (entire D Z i) =
      ∑ v, if (∀ t < D, Z t v=Z t i) then w v else 0 := by
    unfold mass
    apply sum_congr rfl
    intro j _
    simp only [ent_eq]
  unfold givenH
  rw [jointEq]
  unfold H
  rw [neg_sub_neg, ← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
  unfold CollatzStatement.uncertainty
  apply sum_congr rfl
  intro i _
  rw [← eq1,← eq2]
  rcases (hw.nn i).eq_or_lt with hz | hpos
  · simp [← hz]
  rw [Real.logb, Real.log_div (mass_pos hw.nn _ hpos).ne' (mass_pos hw.nn _ hpos).ne']
  ring

theorem explicit_record (hw : Law w) (Z : ℕ → Ω → ℤ) (D : ℕ) (mesh budget : ℝ)
    (h : ∀ J b, Partition D J b mesh → eraseBits w Z D J b ≤ budget) :
    CollatzStatement.fine w Z D mesh budget := by
  intro J b init last inc len
  have ord : ∀ i j, i < j → j≤J → b i < b j := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact inc i hj
    | succ j hprev ih => exact lt_trans (ih (by omega)) (inc _ hj)
  have sz : ∀ i < J, ((b (i+1)-b i:ℕ):ℝ)≤mesh := by
    intro i hi
    rw [Nat.cast_sub (inc i hi).le]
    exact len _ hi
  apply le_trans _ (h J b ⟨init,last,ord,sz⟩)
  unfold eraseBits
  rw [div_eq_mul_inv,Finset.sum_mul]
  apply sum_le_sum
  intro i hi
  have hlt : i < J := mem_range.mp hi
  have hb : b (i+1)≤D := by
    rw [← last]
    rcases Nat.eq_or_lt_of_le (show i+1 ≤ J by omega) with he|he
    · rw [he]
    exact (ord _ _ he le_rfl).le
  rw [block_uncertainty hw D _ _ hb, div_eq_mul_inv]

theorem direct_statement (h : Erasure) : CollatzStatement.AllWidths := by
  intro R hR ε hε
  obtain ⟨δ,hδ,Y₀,hall⟩ := h R hR ε hε
  refine ⟨δ,hδ,Y₀,?_⟩
  intro Y hy hY a Ω _ x w inj hx hn ht
  have hw : Law w := ⟨hn,ht⟩
  obtain ⟨hb,hg⟩ := hall Y hy hY a w hw x inj hx
  exact ⟨explicit_record hw _ _ _ _ hb,explicit_record hw _ _ _ _ hg⟩
end ErasureEntropy
end

/-! ## FinitePlaces -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset NumberField Height Module
namespace ErasureBridge
open ErasureCheck

abbrev FPlace := FinitePlace ℚ
def places : Finset FPlace :=
  (FinitePlace.hasFiniteMulSupport (by norm_num : (2:ℚ) ≠ 0)).toFinset ∪
  (FinitePlace.hasFiniteMulSupport (by norm_num : (3:ℚ) ≠ 0)).toFinset

def productAt (x : ℚ) : ℝ := ∏ v ∈ places, v x

theorem product_two : productAt 2 = (2:ℝ)⁻¹ := by
  have hp : Function.mulSupport (fun v : FPlace => v 2) ⊆ (places : Set FPlace) := by
    intro v hv
    apply mem_union.mpr
    left
    exact (Set.Finite.mem_toFinset (FinitePlace.hasFiniteMulSupport
      (by norm_num : (2:ℚ) ≠ 0))).mpr hv
  unfold productAt
  rw [← finprod_eq_prod_of_mulSupport_subset _ hp,
    FinitePlace.prod_eq_inv_abs_norm (by norm_num : (2:ℚ)≠0)]
  norm_num

theorem product_three : productAt 3 = (3:ℝ)⁻¹ := by
  have hp : Function.mulSupport (fun v : FPlace => v 3) ⊆ (places : Set FPlace) := by
    intro v hv
    apply mem_union.mpr
    right
    exact (Set.Finite.mem_toFinset (FinitePlace.hasFiniteMulSupport
      (by norm_num : (3:ℚ) ≠ 0))).mpr hv
  unfold productAt
  rw [← finprod_eq_prod_of_mulSupport_subset _ hp,
    FinitePlace.prod_eq_inv_abs_norm (by norm_num : (3:ℚ)≠0)]
  norm_num

theorem places_nonempty : places.Nonempty := by
  by_contra! he
  have hh := product_two
  norm_num [productAt,he] at hh

theorem place_int (z : ℤ) (v : FPlace) : v (z:ℚ) ≤ 1 := by
  have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
  exact hv.apply_intCast_le_one (map_zero_le v 1) (map_one v) (map_neg_eq_map v)

theorem team_mul (x y : ℚ) : productAt (x*y)=productAt x * productAt y := by
  simp only [productAt,map_mul,Finset.prod_mul_distrib]

def pairNorm (z : ℤ) : ℝ := ((padicNorm 2 z * padicNorm 3 z : ℚ) : ℝ)

theorem pair_mul (x y : ℤ) : pairNorm (x*y)=pairNorm x * pairNorm y := by
  simp only [pairNorm, Int.cast_mul, padicNorm.mul, Rat.cast_mul]
  ring

theorem pair_two : pairNorm 2 = (2:ℝ)⁻¹ := by
  have h2 := padicNorm.padicNorm_p (by decide : 1<2)
  have h3 := padicNorm.padicNorm_of_prime_of_ne (by decide : 3≠2)
  norm_num at h2 h3
  norm_num [pairNorm,h2,h3]

theorem pair_three : pairNorm 3 = (3:ℝ)⁻¹ := by
  have h3 := padicNorm.padicNorm_p (by decide : 1<3)
  have h2 := padicNorm.padicNorm_of_prime_of_ne (by decide : 2≠3)
  norm_num at h2 h3
  norm_num [pairNorm,h2,h3]

/-- The selected places include all those contributing at 2 or 3.
    This avoids choosing any identification of number-field places with primes. -/
theorem finite_product_le (z : ℤ) : productAt z ≤ pairNorm z := by
  induction z using (measure Int.natAbs).wf.induction with
  | h z ih =>
    by_cases hz : z=0
    · subst z
      have h0 : productAt 0=0 := by
        obtain ⟨v,hv⟩ := places_nonempty
        apply Finset.prod_eq_zero hv
        simp
      simp [h0,pairNorm]
    by_cases h2 : 2 ∣ z
    · obtain ⟨w,rfl⟩ := h2
      have h := ih w (show w.natAbs < ((2:ℤ)*w).natAbs by norm_num [Int.natAbs_mul]; omega)
      rw [Int.cast_mul,team_mul,pair_mul,pair_two,Int.cast_ofNat,product_two]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    by_cases h3 : 3 ∣ z
    · obtain ⟨w,rfl⟩ := h3
      have h := ih w (show w.natAbs < ((3:ℤ)*w).natAbs by norm_num [Int.natAbs_mul]; omega)
      rw [Int.cast_mul,team_mul,pair_mul,pair_three,Int.cast_ofNat,product_three]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    have h2' : padicNorm 2 z=1 := (padicNorm.int_eq_one_iff z).mpr (by simpa using h2)
    have h3' : padicNorm 3 z=1 := (padicNorm.int_eq_one_iff z).mpr (by simpa using h3)
    simp only [pairNorm,h2',h3',mul_one,Rat.cast_one]
    exact Finset.prod_le_one₀ (fun v _ => apply_nonneg v _) (fun v _ => place_int z v)
end ErasureBridge
end

/-! ## HeightBridge -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset NumberField Height Module
namespace ErasureBridge
open ErasureCheck


def point (u v : ℤ) : Fin 2 → ℚ := ![(u:ℚ),(v:ℚ)]

def high (u v : ℤ) : ℝ := (max u.natAbs v.natAbs : ℕ)
def size (u v : ℤ) (w : FPlace) : ℝ := max (w u) (w v)
def ratio (u v : ℤ) : ℝ := ∏ w ∈ places, size u v w

theorem point_ne {u v : ℤ} (hu : u ≠ 0) : point u v ≠ 0 := by
  intro h
  have hh : (u:ℚ) = 0 := congrFun h 0
  exact hu (by exact_mod_cast hh)

theorem sup_two (g : Fin 2 → ℝ) : (⨆ i, g i) = max (g 0) (g 1) := by
  apply eq_of_forall_ge_iff
  intro b
  simp [ciSup_le_iff, Fin.forall_fin_two]

theorem sup_fin (u v : ℤ) (w : FPlace) : (⨆ i, w (point u v i)) = size u v w :=
  sup_two _

theorem real_int (w : InfinitePlace ℚ) (u : ℤ) : w u = (u.natAbs : ℝ) := by
  rw [Rat.infinitePlace_apply,Rat.cast_abs,Rat.cast_intCast, ← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

theorem sup_arch (u v : ℤ) (w : InfinitePlace ℚ) :
    (⨆ i, w (point u v i)) = high u v := by
  rw [sup_two]
  change max (w (u:ℚ)) (w (v:ℚ)) = _
  rw [real_int,real_int,high,Nat.cast_max]

theorem high_pos {u v : ℤ} (hu : u ≠ 0) : 0 < high u v :=
  Nat.cast_pos.mpr (lt_of_lt_of_le (Int.natAbs_pos.mpr hu) (le_max_left _ _))

theorem size_pos {u : ℤ} (hu : u ≠ 0) (v : ℤ) (w : FPlace) : 0 < size u v w := by
  have h : 0 < w (u:ℚ) := w.val.pos_iff.mpr (by exact_mod_cast hu)
  exact h.trans_le (le_max_left _ _)

theorem size_le (u v : ℤ) (w : FPlace) : size u v w ≤ 1 :=
  max_le (place_int u w) (place_int v w)

theorem ratio_le (u v : ℤ) : ratio u v ≤ 1 :=
  prod_le_one₀ (fun w _ => le_trans (apply_nonneg w (u:ℚ)) (le_max_left _ _))
    (fun w _ => size_le u v w)

theorem prod_arch_const (z : ℝ) : (∏ w : InfinitePlace ℚ, z ^ w.mult) = z := by
  rw [Finset.prod_pow_eq_pow_sum]
  simp

theorem projective_le {u : ℤ} (hu : u ≠ 0) (v : ℤ) :
    mulHeight (point u v) ≤ high u v * ratio u v := by
  rw [NumberField.mulHeight_eq (point_ne hu)]
  simp only [sup_fin,sup_arch,prod_arch_const]
  apply mul_le_mul_of_nonneg_left _ (high_pos hu).le
  let U := FinitePlace.hasFiniteMulSupport (show (u:ℚ) ≠ 0 by exact_mod_cast hu)
  let T := places ∪ U.toFinset
  have sub : Function.mulSupport (size u v) ⊆ (T : Set FPlace) := by
    intro w hw
    apply mem_union.mpr
    right
    apply (Set.Finite.mem_toFinset U).mpr
    intro he
    have h : w (u:ℚ)=1 := he
    apply hw
    exact le_antisymm (size_le u v w) (le_trans h.ge (le_max_left _ _))
  rw [finprod_eq_prod_of_mulSupport_subset _ sub]
  exact prod_le_prod_of_subset_of_le_one₀ subset_union_left
    (fun w _ => (size_pos hu v w).le) (fun w _ _ => size_le u v w)
end ErasureBridge
end

/-! ## Normalize -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset NumberField Height Module
namespace ErasureBridge
open ErasureCheck


def arch : Fin 2 → Fin 2 → ℚ := ![![1,0],![-1,1]]
def loc : Fin 2 → Fin 2 → ℚ := ![![1,0],![0,1]]

theorem arch_li : LinearIndependent ℚ arch :=
  Matrix.linearIndependent_rows_of_det_ne_zero (A:= Matrix.of arch)
    (by norm_num [Matrix.det_fin_two,arch])

theorem loc_li : LinearIndependent ℚ loc :=
  Matrix.linearIndependent_rows_of_det_ne_zero (A:= Matrix.of loc)
    (by norm_num [Matrix.det_fin_two,loc])

def leftSide (x : Fin 2 → ℚ) : ℝ :=
  (∏ w : InfinitePlace ℚ, ∏ i, (w (arch i ⬝ᵥ x) / ⨆ j, w (x j)) ^ w.mult) *
    ∏ v ∈ places, ∏ i, v (loc i ⬝ᵥ x) / ⨆ j, v (x j)

theorem arch_product (u v : ℤ) :
   (∏ w : InfinitePlace ℚ, ∏ i, (w (arch i ⬝ᵥ point u v) / ⨆ j, w (point u v j)) ^ w.mult)
    = u.natAbs*(↑(v-u).natAbs:ℝ) / high u v ^ 2 := by
  have he : arch 0 ⬝ᵥ point u v = (u:ℚ) := by simp [arch,dotProduct,Fin.sum_univ_two,point]
  have he' : arch 1 ⬝ᵥ point u v = ((v-u:ℤ):ℚ) := by
    simp [arch,dotProduct,Fin.sum_univ_two,point]
    ring
  simp only [Fin.prod_univ_two,he,he',sup_arch,real_int,← mul_pow,prod_arch_const]
  rw [div_mul_div_comm, sq]

theorem finite_product (u v : ℤ) :
    (∏ w ∈ places, ∏ i, w (loc i ⬝ᵥ point u v) / ⨆ j, w (point u v j))
     = productAt u * productAt v / ratio u v ^ 2 := by
  have he : loc 0 ⬝ᵥ point u v = (u:ℚ) := by simp [loc,dotProduct,Fin.sum_univ_two,point]
  have he' : loc 1 ⬝ᵥ point u v = (v:ℚ) := by simp [loc,dotProduct,Fin.sum_univ_two,point]
  simp only [Fin.prod_univ_two,he,he',sup_fin,prod_div_distrib,
    prod_mul_distrib,productAt,ratio,sq]

theorem numerator_le (u v : ℤ) :
    (u.natAbs:ℝ)*((v-u).natAbs:ℝ)*(productAt u * productAt v) ≤
      (cost realForms localForms localForms u v : ℝ) := by
  calc
    _ ≤ (u.natAbs:ℝ)*((v-u).natAbs:ℝ)*(pairNorm u * pairNorm v) := by
      have h₁ : 0 ≤ productAt v := prod_nonneg (fun w _ => apply_nonneg w _)
      have h₂ : 0 ≤ pairNorm u :=
        le_trans (prod_nonneg (fun w _ => apply_nonneg w _)) (finite_product_le u)
      exact mul_le_mul_of_nonneg_left (mul_le_mul (finite_product_le u)
        (finite_product_le v) h₁ h₂) (by positivity)
    _ = _ := by
      simp only [pairNorm, cost,realForms,localForms,evalRow,one_mul,zero_mul,add_zero,
        zero_add,neg_one_mul,show -u+v=v-u by ring,Rat.cast_mul,Rat.cast_natCast]
      ring

theorem normalized (u v : ℤ) :
    leftSide (point u v) =
      (u.natAbs:ℝ)*((v-u).natAbs:ℝ)*(productAt u * productAt v) /
        (high u v * ratio u v)^2 := by
  unfold leftSide
  rw [arch_product, finite_product, div_mul_div_comm, mul_pow]

theorem power_to_slope {m b h w : ℝ} {r : ℕ} (hr : 0 < r) (hm : 0<m)
    (h1 : m ≤ b) (h2 : b ≤ h) (hw : 0 ≤ w) (small : w^r*h ≤ 1) :
    w/b^2 ≤ m ^ (-((2:ℕ) + (r:ℝ)⁻¹ : ℝ)) := by
  have hb : 0 < b := hm.trans_le h1
  have hh : 0 < h := hb.trans_le h2
  have hr' : 0 < (r:ℝ) := by positivity
  have h3 : w ≤ h ^ (-(r:ℝ)⁻¹) := by
    rw [Real.rpow_neg hh.le]
    apply (pow_le_pow_iff_left₀ hw (by positivity) hr.ne').mp
    rw [inv_pow, Real.rpow_inv_natCast_pow hh.le hr.ne', ← one_div, le_div_iff₀ hh]
    exact small
  calc
    _ ≤ b^(-(r:ℝ)⁻¹)/b^2 :=
      div_le_div_of_nonneg_right (h3.trans (Real.rpow_le_rpow_of_nonpos hb h2
        (neg_nonpos.mpr (by positivity)))) (by positivity)
    _ = b ^ (-((2:ℕ) + (r:ℝ)⁻¹ : ℝ)) := by
      rw [Real.rpow_neg hb.le, Real.rpow_neg hb.le, Real.rpow_add hb, Real.rpow_natCast]
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos hm h1 (neg_nonpos.mpr (by positivity))

theorem convert_condition (r : ℕ) (hr : 0 < r) (u v : ℤ) (hu : u ≠ 0)
    (h : cost realForms localForms localForms u v ^ r * (max u.natAbs v.natAbs : ℕ) ≤ 1) :
    leftSide (point u v) ≤ mulHeight (point u v) ^ (-((2:ℕ) + (r:ℝ)⁻¹ : ℝ)) := by
  have hc : 0 ≤ cost realForms localForms localForms u v := by
    unfold cost
    exact mul_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (padicNorm.nonneg _) (padicNorm.nonneg _)))
      (mul_nonneg (padicNorm.nonneg _) (padicNorm.nonneg _))
  have hcast : ((cost realForms localForms localForms u v):ℝ)^r*high u v ≤ 1 := by
    have hh := (Rat.cast_le (K := ℝ)).mpr h
    simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_one,high] using hh
  rw [normalized]
  exact (div_le_div_of_nonneg_right (numerator_le u v) (sq_nonneg _)).trans
    (power_to_slope hr (mulHeight_pos _) (projective_le hu v)
      (mul_le_of_le_one_right (high_pos hu).le (ratio_le u v)) (by exact_mod_cast hc) hcast)
end ErasureBridge
end

/-! ## ToInteger -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset NumberField Height Module
namespace ErasureBridge
open ErasureCheck


theorem normal (W : Submodule ℚ (Fin 2 → ℚ)) (hW : W ≠ ⊤) :
    ∃ f : Row, f ≠ (0,0) ∧ ∀ u v : ℤ, u ≠ 0 → point u v ∈ W → evalRow f u v=0 := by
  by_cases h : ∃ u v : ℤ, u≠0 ∧ point u v ∈ W
  · obtain ⟨u,v,hu,hw⟩ := h
    refine ⟨(-v,u),by simp [hu],?_⟩
    intro x y _ hx
    by_contra hd
    have h0 : u*y-v*x ≠ 0 := by
      intro he
      apply hd
      change -v*x+u*y=0
      linear_combination he
    have hdet : (u:ℚ)*y-v*x ≠ 0 := by exact_mod_cast h0
    apply hW
    apply top_unique
    intro z _
    let a := (z 0*y-z 1*x)/((u:ℚ)*y-v*x)
    let b := (u*z 1-v*z 0)/((u:ℚ)*y-v*x)
    have hz : a • point u v + b • point x y = z := by
      funext i
      fin_cases i
      · change a*(u:ℚ)+b*x=z 0
        unfold a b
        rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff hdet]
        ring
      · change a*(v:ℚ)+b*y=z 1
        unfold a b
        rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff hdet]
        ring
    rw [← hz]
    exact W.add_mem (W.smul_mem _ hw) (W.smul_mem _ hx)
  · exact ⟨(1,0),by simp,fun x y hx hm => (h ⟨x,y,hx,hm⟩).elim⟩

/-- This statement is specialized to our two frames, the places above two
    and three, the rational field, and dimension two. -/
def ProjectiveStatement : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ T : Finset (Submodule ℚ (Fin 2 → ℚ)), (∀ V ∈ T, V ≠ ⊤) ∧
    ∀ x : Fin 2 → ℚ, x ≠ 0 →
      leftSide x ≤ mulHeight x ^ (-((2:ℕ) + ε : ℝ)) →
      ∃ V ∈ T, x ∈ V

theorem to_integer (h : ProjectiveStatement) : ThreePlace := by
  intro r hr
  obtain ⟨T,proper,cover⟩ := h (r:ℝ)⁻¹ (by positivity)
  have supplied (V : T) := normal _ (proper _ V.property)
  choose f hf hmem using supplied
  refine ⟨T.attach.image f, ?_⟩
  intro u v hu hs
  obtain ⟨V,hV,hx⟩ := cover _ (point_ne hu) (convert_condition r hr u v hu hs)
  let V' : T := ⟨V,hV⟩
  exact ⟨f V', mem_image.mpr ⟨V',mem_attach T V',rfl⟩, hf V', hmem V' u v hu hx⟩
end ErasureBridge
end

#print axioms ErasureEntropy.direct_statement
#print axioms ErasureEntropy.erasure_from_subspace
#print axioms ErasureBridge.to_integer
