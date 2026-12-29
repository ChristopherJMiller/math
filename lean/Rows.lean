import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/- AGOH-LOCK: statements elaborated before any author declaration. -/
namespace AgohLock
set_option autoImplicit false
abbrev moved (M p : ℕ) [NeZero M] : ℕ :=
  (Finset.univ.filter (fun x : ZMod M => (p : ZMod M) * x ≠ x)).card

def RowContact : Prop :=
  ∀ (M p r : ℕ) [NeZero M] (hp : Nat.Prime p) (hd : p ∣ M + 1) (hr : 0 < r),
    p ^ r ∣ moved M p ↔ (p - 1 ∣ M) ∧ (p ^ r ∣ (M + 1) - p)

def RowWeak : Prop :=
  ∀ (M p : ℕ) [NeZero M] (hp : Nat.Prime p) (hd : p ∣ M + 1),
    p ^ 2 ∣ moved M p ↔ (p - 1 ∣ M) ∧ (p ∣ (M + 1) / p - 1)

-- Both tests succeed for M + 1 = 21 at p = 3 and depth 2.
example : Nat.Prime 3 ∧ 3 ∣ 20 + 1 ∧ 0 < (2 : ℕ) ∧
    moved 20 3 = 18 ∧ 3 ^ 2 ∣ moved 20 3 ∧ (3 - 1 ∣ 20) ∧
    (3 ^ 2 ∣ (20 + 1) - 3) ∧ (3 ∣ (20 + 1) / 3 - 1) := by decide

-- At depth zero the contact test loses the condition p - 1 ∣ M.
example : Nat.Prime 3 ∧ 3 ∣ 5 + 1 ∧ (3 ^ 0 ∣ moved 5 3) ∧
    ¬ ((3 - 1 ∣ 5) ∧ (3 ^ 0 ∣ (5 + 1) - 3)) := by decide

-- Omitting the prime-divisor condition breaks each equivalence.
example : Nat.Prime 3 ∧ ¬ (3 ∣ 7 + 1) ∧ 0 < (1 : ℕ) ∧
    (3 ^ 1 ∣ moved 7 3) ∧ ¬ ((3 - 1 ∣ 7) ∧ (3 ^ 1 ∣ (7 + 1) - 3)) := by decide

example : Nat.Prime 2 ∧ ¬ (2 ∣ 6 + 1) ∧ ¬ (2 ^ 2 ∣ moved 6 2) ∧
    (2 - 1 ∣ 6) ∧ (2 ∣ (6 + 1) / 2 - 1) := by decide
end AgohLock

/- AGOH-SOURCE -/
namespace CyclotomicRows

def moved (M p : ℕ) [NeZero M] : ℕ :=
  (Finset.univ.filter fun x : ZMod M => (p : ZMod M) * x ≠ x).card

theorem movedFormula (M p : ℕ) [NeZero M] (hp : 1 ≤ p) :
    moved M p = M - Nat.gcd M (p-1) := by
  have hcard := IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod M) (p-1)
  have hker : (Finset.univ.filter fun x : ZMod M => (p : ZMod M) * x = x).card =
      Nat.gcd M (p-1) := by
    classical
    let V := (nsmulAddMonoidHom (p-1) : ZMod M →+ ZMod M).ker
    have hm : Nat.card (ZMod M) = M := by
      rw [Nat.card_eq_fintype_card, ZMod.card]
    rw [hm] at hcard
    have eq : ∀ x : ZMod M, x ∈ V ↔ (p : ZMod M) * x = x := by
      intro x
      change (p-1) • x = 0 ↔ _
      rw [nsmul_eq_mul, Nat.cast_sub hp, Nat.cast_one, sub_mul, one_mul, sub_eq_zero]
    have h := (Fintype.card_subtype fun x : ZMod M => x ∈ V)
    have hf : (Finset.univ.filter fun x : ZMod M => (p : ZMod M) * x = x)
        = Finset.univ.filter (fun x : ZMod M => x ∈ V) := by
      ext x
      simp only [Finset.mem_filter, eq]
    rw [hf, ← h, ← Nat.card_eq_fintype_card]
    exact hcard
  have hc := Finset.card_filter_add_card_filter_not (s:=Finset.univ)
    (fun x : ZMod M => (p : ZMod M) * x = x)
  rw [Finset.card_univ, ZMod.card, hker] at hc
  change Nat.gcd M (p-1) + moved M p = M at hc
  omega

theorem rowContact (M p r : ℕ) [NeZero M] (hp : Nat.Prime p) (hd : p ∣ M+1)
    (hr : 0 < r) :
    p^r ∣ moved M p ↔ (p-1 ∣ M) ∧ (p^r ∣ M+1-p) := by
  have hpp := hp.two_le
  have hle : p ≤ M+1 := Nat.le_of_dvd (by omega) hd
  have hsub : M+1-p = M-(p-1) := by omega
  rw [movedFormula M p (by omega), hsub]
  constructor
  · intro h
    have hpd : p ∣ M - M.gcd (p-1) :=
      dvd_trans (dvd_pow_self p (by omega : r ≠ 0)) h
    have hbd : M.gcd (p-1) ≤ p-1 :=
      Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right M (p-1))
    have hpi := Nat.dvd_sub hd hpd
    have hsmall : M+1-(M-M.gcd (p-1)) = M.gcd (p-1)+1 := by omega
    rw [hsmall] at hpi
    have hge := Nat.le_of_dvd (by omega) hpi
    have hgd : M.gcd (p-1) = p-1 := by omega
    exact ⟨Nat.gcd_eq_right_iff_dvd.mp hgd, hgd ▸ h⟩
  · rintro ⟨hs,h⟩
    rw [Nat.gcd_eq_right hs]
    exact h

theorem rowWeak (M p : ℕ) [NeZero M] (hp : Nat.Prime p) (hd : p ∣ M+1) :
    p^2 ∣ moved M p ↔ (p-1 ∣ M) ∧ (p ∣ (M+1)/p - 1) := by
  rw [rowContact M p 2 hp hd (by decide)]
  have he : M+1-p = p*((M+1)/p-1) := by
    rw [Nat.mul_sub, Nat.mul_div_cancel' hd, mul_one]
  rw [he, sq, Nat.mul_dvd_mul_iff_left hp.pos]

end CyclotomicRows

/- AGOH-CHECK -/
theorem _root_.AgohLock.locked_RowContact : _root_.AgohLock.RowContact :=
  @_root_.CyclotomicRows.rowContact
#print axioms _root_.AgohLock.locked_RowContact
theorem _root_.AgohLock.locked_RowWeak : _root_.AgohLock.RowWeak :=
  @_root_.CyclotomicRows.rowWeak
#print axioms _root_.AgohLock.locked_RowWeak
