import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/- AGOH-LOCK: statements elaborated before any author declaration. -/
namespace AgohLock
set_option autoImplicit false


def MomentData (q B T d : ℕ) (g l : Fin q → ℤ) (a c : Fin q) : Prop :=
  3 ≤ q ∧ Odd q ∧ 1 < B ∧ Odd B ∧ B = q * T + 1 ∧
  0 < d ∧ d ≤ q * B ∧ B ∣ d ∧ (∑ b, g b) = (d : ℤ) ∧
  (∀ b : Fin q, |g b| ≤ l b ∧ l b ≤ (B : ℤ) ∧ g b ≡ l b [ZMOD 2] ∧
    (l b = (B : ℤ) → g b = (B : ℤ))) ∧
  (∀ b : Fin q, g c ≤ g b ∧ g b ≤ g a)

def MomentW (q B T : ℕ) (g l : Fin q → ℤ) (a c : Fin q) : ℤ :=
  (B : ℤ) * (l a - l c) - 2 * (T : ℤ) * (g a - g c)

def MomentBalance : Prop :=
  ∀ (q B T d : ℕ) (g l : Fin q → ℤ) (a c : Fin q),
    MomentData q B T d g l a c →
    ((B : ℤ) ^ 2 ∣ MomentW q B T g l a c ↔ d = q * B)

def MomentRigid : Prop :=
  ∀ (q B T d : ℕ) (g l : Fin q → ℤ) (a c : Fin q),
    MomentData q B T d g l a c →
    (B : ℤ) ^ 2 ∣ MomentW q B T g l a c →
    MomentW q B T g l a c = 0 ∧
      ∀ i : Fin q, g i = (B : ℤ) ∧ l i = (B : ℤ)

-- Full size with two distinct, tied extrema.
example :
    let f : Fin 3 → ℤ := fun _ => 7
    MomentData 3 7 2 21 f f 0 1 ∧ (7 : ℤ) ^ 2 ∣ MomentW 3 7 2 f f 0 1 ∧
      MomentW 3 7 2 f f 0 1 = 0 := by
  unfold MomentData MomentW
  decide

-- A smaller admissible family gives W = 21, which fails the square test.
example :
    let f : Fin 3 → ℤ := fun i => if i = 0 then 7 else 0
    MomentData 3 7 2 7 f f 0 1 ∧ (7 : ℕ) ≠ 3 * 7 ∧
      MomentW 3 7 2 f f 0 1 = 21 ∧ ¬ (7 : ℤ) ^ 2 ∣ MomentW 3 7 2 f f 0 1 := by
  unfold MomentData MomentW
  decide

-- Using a nonminimal c on exactly the same data would give a false positive.
example :
    let f : Fin 3 → ℤ := fun i => if i = 0 then 7 else 0
    MomentData 3 7 2 7 f f 0 1 ∧ f 1 < f 0 ∧
      (7 : ℤ) ^ 2 ∣ MomentW 3 7 2 f f 0 0 ∧ (7 : ℕ) ≠ 3 * 7 ∧ f 1 ≠ 7 := by
  unfold MomentData MomentW
  decide
end AgohLock

/- AGOH-SOURCE -/
/- Agoh–Giuga • full support. Reused sources are identified at their boundaries. -/
-- File 2026-12-28-global/lean/Moment/Core.lean

/- The integer component of the single-comparison test. The lock supplies
   the lists, the parameters and the formula for the moment difference. -/
namespace AgMoment
open AgohLock Finset

private theorem two_cases {B q t x y : ℤ} (hp : 0 < B)
    (oddB : Odd B) (eq : B = q*t+1) (lo : 0 ≤ x) (hi : x < 2*B)
    (hw : B^2 ∣ B*y-2*t*x) : x = 0 ∨ x = B := by
  obtain ⟨z, hz⟩ := hw
  obtain ⟨b, hb⟩ := oddB
  have hx2 : 2*x = B*(2*x-q*(y-B*z)) := by
    linear_combination q * hz - 2*x * eq
  let v := x-b*(2*x-q*(y-B*z))
  have hx : x = B*v := by
    unfold v
    linear_combination -b * hx2 - x * hb
  by_cases h : v ≤ 0
  · have := mul_nonpos_of_nonneg_of_nonpos hp.le h
    left
    omega
  by_cases h' : 2 ≤ v
  · have := mul_le_mul_of_nonneg_left h' hp.le
    nlinarith
  right
  rw [hx, show v=1 by omega, mul_one]

private theorem forced_jump {B t y : ℤ} (hp : 0 < B)
    (ht : 0 < t) (hlt : 2*t < B) (hy : -B ≤ y) (hu : y ≤ B)
    (hodd : Odd y) (hw : B^2 ∣ B*y-2*t*B) : y = 2*t-B := by
  obtain ⟨z,hz⟩ := hw
  have he : y = 2*t + B*z := by
    apply mul_left_cancel₀ hp.ne'
    linear_combination hz
  by_cases h : z ≤ -2
  · have := mul_le_mul_of_nonneg_left h hp.le
    nlinarith
  by_cases h' : 1 ≤ z
  · have := mul_le_mul_of_nonneg_left h' hp.le
    nlinarith
  obtain ⟨a,ha⟩ := hodd
  have h0 : z ≠ 0 := by
    intro e
    rw [e,mul_zero] at he
    omega
  rw [he, show z = -1 by omega]
  ring

variable {q B T d : ℕ} {g l : Fin q → ℤ} {a c : Fin q}

private theorem sums (h : MomentData q B T d g l a c) (i : Fin q) :
    g a - g i ≤ (q:ℤ)*g a - d := by
  obtain ⟨_,_,_,_,_,_,_,_,hs,_,hext⟩ := h
  have h1 : g a - g i ≤ ∑ b, (g a - g b) :=
    single_le_sum (f:=fun b => g a-g b) (fun j _ => sub_nonneg.mpr (hext j).2) (mem_univ i)
  simpa only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hs] using h1

private theorem equal_case (h : MomentData q B T d g l a c)
    (hh : g a = g c) : d = q*B := by
  obtain ⟨_,_,hB,_,he,hd,_,hdiv,hs,hg,hx⟩ := h
  have hall (i : Fin q) : g i=g a := le_antisymm (hx i).2 (hh.symm ▸ (hx i).1)
  have hda : (q:ℤ)*g a = (d:ℤ) := by
    simpa only [hall, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using hs
  have ha : 0 < g a := by
    apply pos_of_mul_pos_right (a:=(q:ℤ)) _ (by positivity)
    rw [hda]
    exact_mod_cast hd
  have he' : (B:ℤ) = (q:ℤ)*T+1 := by exact_mod_cast he
  obtain ⟨x,hx'⟩ := hdiv
  have hxd : (d:ℤ) = (B:ℤ)*x := by exact_mod_cast hx'
  have ht : (B:ℤ) ∣ g a := by
    refine ⟨g a - T*x, ?_⟩
    linear_combination -(g a)*he' - T*hda - T*hxd
  have hg1 : g a=(B:ℤ) := le_antisymm
    ((le_abs_self _).trans ((hg a).1.trans (hg a).2.1)) (Int.le_of_dvd ha ht)
  rw [hg1] at hda
  exact_mod_cast hda.symm

private theorem full (h : MomentData q B T d g l a c)
    (hw : (B:ℤ)^2 ∣ MomentW q B T g l a c) : d=q*B := by
  have hsum := sums h c
  have heq := equal_case h
  obtain ⟨hq,_,hB,hodd,he,hd,_,hdiv,_,hg,hx⟩ := h
  have hp : 0 < (B:ℤ) := by omega
  have he' : (B:ℤ) = (q:ℤ)*T+1 := by exact_mod_cast he
  have ht : 0 < (T:ℤ) := by
    by_contra! hu
    have htu : T=0 := by omega
    simp [htu] at he
    omega
  have hlt : 2*(T:ℤ)<B := by nlinarith [show (3:ℤ)≤q by omega]
  obtain ⟨b,hb⟩ := hodd
  have hb' : (B:ℤ)=2*(b:ℤ)+1 := by exact_mod_cast hb
  have hbd : Odd (B:ℤ) := ⟨b,hb'⟩
  obtain ⟨ha,ha1,ha2,_⟩ := hg a
  obtain ⟨hc,hc1,hc2,hc3⟩ := hg c
  have hal := abs_le.mp ha
  have hcl := abs_le.mp hc
  have hc4 : -(B:ℤ)<g c := by
    by_cases hcc : l c=(B:ℤ)
    · have := hc3 hcc
      omega
    omega
  unfold MomentW at hw
  have hc5 := (hx a).1
  rcases two_cases hp hbd he' (by omega : 0≤g a-g c) (by omega) hw with eq|eq
  · exact heq (sub_eq_zero.mp eq)
  rw [eq] at hw hsum
  have ho : Odd (l a-l c) := by
    have hl : (g a-g c) ≡ (l a-l c) [ZMOD 2] := ha2.sub hc2
    rw [eq] at hl
    change (B:ℤ) % 2 = (l a-l c) % 2 at hl
    exact ⟨(l a-l c)/2,by omega⟩
  have hj := forced_jump hp ht hlt (by omega) (by omega) ho hw
  have hab : g a ≤ 2*(T:ℤ) := by omega
  have hd1 := Nat.le_of_dvd hd hdiv
  have hmx := mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg (α:=ℤ) q)
  nlinarith [show (B:ℤ)≤d by exact_mod_cast hd1]

private theorem rigid_at_size (h : MomentData q B T d g l a c) (hd : d=q*B) :
    MomentW q B T g l a c = 0 ∧ ∀ i : Fin q, g i=(B:ℤ) ∧ l i=(B:ℤ) := by
  have gaps := sums h
  have ha := h.2.2.2.2.2.2.2.2.2.1
  have hmax := ((le_abs_self _).trans (ha a).1).trans (ha a).2.1
  have hsize : (d:ℤ)=(q:ℤ)*B := by exact_mod_cast hd
  have ht := mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg (α:=ℤ) q)
  have hall (i : Fin q) : g i=(B:ℤ) ∧ l i=(B:ℤ) := by
    have hm := gaps i
    have hi := (le_abs_self _).trans (ha i).1
    have hi2 := (ha i).2.1
    have hq : (0:ℤ)<q := by have := h.1; omega
    have he : g a=(B:ℤ) := by
      have hm1 := gaps a
      exact mul_left_cancel₀ hq.ne' (by linarith)
    omega
  refine ⟨?_,hall⟩
  rw [MomentW,(hall a).1,(hall a).2,(hall c).1,(hall c).2]
  ring

theorem balance : MomentBalance := by
  intro q B T d g l a c h
  refine ⟨full h, fun hd => ?_⟩
  rw [(rigid_at_size h hd).1]
  exact dvd_zero _

theorem rigid : MomentRigid := by
  intro q B T d g l a c h hw
  exact rigid_at_size h (full h hw)

end AgMoment

/- AGOH-CHECK -/
theorem _root_.AgohLock.locked_MomentBalance : _root_.AgohLock.MomentBalance :=
  @_root_.AgMoment.balance
#print axioms _root_.AgohLock.locked_MomentBalance
theorem _root_.AgohLock.locked_MomentRigid : _root_.AgohLock.MomentRigid :=
  @_root_.AgMoment.rigid
#print axioms _root_.AgohLock.locked_MomentRigid
