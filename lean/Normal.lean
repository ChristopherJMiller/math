import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Field.Basic

/- AGOH-LOCK: statements elaborated before any author declaration. -/
namespace AgohLock
set_option autoImplicit false
/-- Exceptional primes cannot have too many smaller members in the family.
The two products may be empty. We do not assume a normal set for this step. -/
def NormalCount : Prop :=
  ∀ (S : Finset ℕ) (p : ℕ), p ∈ S →
    (∀ q ∈ S, Nat.Prime q ∧ Odd q) →
    (∀ A B : Finset ℕ, A ⊆ S.erase p → B ⊆ S.erase p →
      A.card ≤ 2 → B.card ≤ 2 →
      Nat.ModEq (p-1) (A.prod id) (B.prod id) →
      Nat.ModEq p (A.prod id) (B.prod id)) →
    3 + (S.filter (fun q => q < p)).card *
      ((S.filter (fun q => q < p)).card + 1) ≤ p

example : (3 : ℕ) ∈ ({3} : Finset ℕ) ∧ Nat.Prime 3 ∧ Odd (3 : ℕ) ∧
    (∀ A B : Finset ℕ, A ⊆ ({3} : Finset ℕ).erase 3 →
      B ⊆ ({3} : Finset ℕ).erase 3 →
      Nat.ModEq 3 (A.prod id) (B.prod id)) := by
  refine ⟨by simp, by decide, ⟨1, rfl⟩, ?_⟩
  intro A B ha hb
  simp only [Finset.erase_singleton, Finset.subset_empty] at ha hb
  rw [ha, hb]

/-- Without the residue implication, size two below seven is possible. -/
example : (7 : ℕ) ∈ ({3, 5, 7} : Finset ℕ) ∧
    (∀ q ∈ ({3, 5, 7} : Finset ℕ), Nat.Prime q ∧ Odd q) ∧
    ¬ (3 + (({3, 5, 7} : Finset ℕ).filter (fun q => q < 7)).card *
       ((({3, 5, 7} : Finset ℕ).filter (fun q => q < 7)).card + 1) ≤ 7) := by
  refine ⟨by simp, ?_, by decide⟩
  intro q h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl
  · exact ⟨by decide, ⟨1,rfl⟩⟩
  · exact ⟨by decide, ⟨2,rfl⟩⟩
  · exact ⟨by decide, ⟨3,rfl⟩⟩

/-- Reciprocal contribution after the first j exceptional primes. The exception test
uses all squarefree products of at most two primes apart from p, including 1. -/
def NormalTail : Prop :=
  ∀ (S E : Finset ℕ) (j : ℕ), E ⊆ S → 0 < j →
    (∀ q ∈ S, Nat.Prime q ∧ Odd q) →
    (∀ p ∈ E, ∀ A B : Finset ℕ, A ⊆ S.erase p → B ⊆ S.erase p →
      A.card ≤ 2 → B.card ≤ 2 → Nat.ModEq (p-1) (A.prod id) (B.prod id) →
      Nat.ModEq p (A.prod id) (B.prod id)) →
    (∑ p ∈ E.filter (fun p => j ≤ (E.filter (fun q => q < p)).card),
        (1 : ℚ) / p) < 1 / (j : ℚ)

/-- The exceptional subfamily in a normal set has reciprocal sum less than one half. -/
def NormalMass : Prop :=
  ∀ (S E : Finset ℕ), E ⊆ S → 3 ≤ S.card →
    (∀ q ∈ S, Nat.Prime q ∧ Odd q) →
    (∀ p ∈ S, ∀ q ∈ S, ¬ p ∣ q-1) →
    (∀ p ∈ E, ∀ A B : Finset ℕ, A ⊆ S.erase p → B ⊆ S.erase p →
      A.card ≤ 2 → B.card ≤ 2 → Nat.ModEq (p-1) (A.prod id) (B.prod id) →
      Nat.ModEq p (A.prod id) (B.prod id)) →
    (∑ p ∈ E, (1 : ℚ) / p) < 1/2
end AgohLock

/- AGOH-SOURCE -/
/-!
# Distinct products of smaller primes

For a prime p with the stated implication between the two residue maps,
the smaller support primes give an injection of the empty set, singletons
and two-element subsets into the odd residues modulo p - 1.
-/

namespace NormalProducts

open Finset

private def short (S : Finset ℕ) : Finset (Finset ℕ) :=
  (S.powersetCard 0 ∪ S.powersetCard 1) ∪ S.powersetCard 2

private lemma short_spec {S A : Finset ℕ} (ha : A ∈ short S) :
    A ⊆ S ∧ A.card ≤ 2 := by
  simp only [short, mem_union, mem_powersetCard] at ha
  rcases ha with ((⟨h,e⟩ | ⟨h,e⟩) | ⟨h,e⟩) <;> exact ⟨h, by omega⟩

private lemma short_size (S : Finset ℕ) :
    2 * (short S).card = 2 + S.card * (S.card + 1) := by
  have first : Disjoint (S.powersetCard 0) (S.powersetCard 1) := by
    refine disjoint_left.mpr ?_
    intro A h k
    have := (mem_powersetCard.mp h).2
    have := (mem_powersetCard.mp k).2
    omega
  have last : Disjoint (S.powersetCard 0 ∪ S.powersetCard 1) (S.powersetCard 2) := by
    refine disjoint_left.mpr ?_
    intro A h k
    have := (mem_powersetCard.mp k).2
    rcases mem_union.mp h with h|h <;> have := (mem_powersetCard.mp h).2 <;> omega
  rw [short, card_union_of_disjoint last, card_union_of_disjoint first]
  simp only [card_powersetCard, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.choose_two_right]
  have e := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self S.card)
  have t : S.card * (S.card + 1) = S.card * (S.card - 1) + 2 * S.card := by
    cases S.card with
    | zero => decide
    | succ h => simp only [Nat.succ_sub_one]; ring
  omega

private def code (p : ℕ) (A : Finset ℕ) : ℕ :=
  (A.prod id % (p - 1)) / 2

/-- The smaller primes force a quadratic lower bound at each exceptional prime. -/
theorem count (S : Finset ℕ) (p : ℕ) (hp : p ∈ S)
    (hs : ∀ q ∈ S, Nat.Prime q ∧ Odd q)
    (he : ∀ A B : Finset ℕ, A ⊆ S.erase p → B ⊆ S.erase p →
      A.card ≤ 2 → B.card ≤ 2 →
      Nat.ModEq (p-1) (A.prod id) (B.prod id) →
      Nat.ModEq p (A.prod id) (B.prod id)) :
    3 + (S.filter (fun q => q < p)).card *
      ((S.filter (fun q => q < p)).card + 1) ≤ p := by
  let T := S.filter (fun q => q < p)
  have hp2 := (hs p hp).1.two_le
  have hpodd := (hs p hp).2
  have heven : 2 ∣ p - 1 := by
    obtain ⟨a,e⟩ := hpodd
    exact ⟨a, by omega⟩
  have ht : T ⊆ S.erase p := by
    intro q h
    obtain ⟨hq,hlt⟩ := mem_filter.mp h
    exact mem_erase.mpr ⟨hlt.ne,hq⟩
  have members : ∀ A ∈ short T, ∀ q ∈ A, Nat.Prime q ∧ Odd q := by
    intro A h q hq
    exact hs q (mem_filter.mp ((short_spec h).1 hq)).1
  have bound : ∀ A ∈ short T, A.prod id < p * (p - 1) := by
    intro A h
    obtain ⟨sub,card⟩ := short_spec h
    calc
      A.prod id ≤ (p-1)^A.card := prod_le_pow_card A id (p-1) (by
        intro q hq
        have := (mem_filter.mp (sub hq)).2
        change q ≤ p - 1
        omega)
      _ ≤ (p-1)^2 := Nat.pow_le_pow_right (by omega) card
      _ < p * (p-1) := by
        rw [sq]
        exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have oddrem : ∀ A ∈ short T, A.prod id % (p-1) % 2 = 1 := by
    intro A h
    rw [Nat.mod_mod_of_dvd _ heven, ← Nat.odd_iff]
    exact prod_induction id Odd (fun _ _ ha hb => ha.mul hb) odd_one
      (fun q hq => (members A h q hq).2)
  have injective : Set.InjOn (code p) ↑(short T) := by
    intro A ha B hb eq
    change A ∈ short T at ha
    change B ∈ short T at hb
    have m : Nat.ModEq (p-1) (A.prod id) (B.prod id) := by
      have := oddrem A ha
      have := oddrem B hb
      unfold code at eq
      unfold Nat.ModEq
      omega
    obtain ⟨sa,ca⟩ := short_spec ha
    obtain ⟨sb,cb⟩ := short_spec hb
    have n := he A B (sa.trans ht) (sb.trans ht) ca cb m
    have cp : Nat.Coprime p (p-1) :=
      (Nat.coprime_self_sub_right (by omega)).mpr (Nat.coprime_one_right p)
    have z := (Nat.modEq_and_modEq_iff_modEq_mul cp).mp ⟨n,m⟩
    have eqprod := z.eq_of_lt_of_lt (bound A ha) (bound B hb)
    have a : Nat.primeFactors (A.prod id) = A :=
      Nat.primeFactors_prod (fun q hq => (members A ha q hq).1)
    have b : Nat.primeFactors (B.prod id) = B :=
      Nat.primeFactors_prod (fun q hq => (members B hb q hq).1)
    exact a.symm.trans ((congrArg Nat.primeFactors eqprod).trans b)
  have maps : Set.MapsTo (code p) ↑(short T) ↑(range ((p-1)/2)) := by
    intro A h
    apply mem_range.mpr
    unfold code
    have := Nat.mod_lt (A.prod id) (show 0 < p-1 by omega)
    obtain ⟨a,e⟩ := hpodd
    omega
  have hcard := card_le_card_of_injOn (code p) maps injective
  rw [card_range] at hcard
  have := short_size T
  change 3 + T.card * (T.card + 1) ≤ p
  omega

private def before (E : Finset ℕ) (p : ℕ) : ℕ :=
  (E.filter (fun q => q < p)).card

private lemma before_lt {E : Finset ℕ} {p q : ℕ} (h : p ∈ E) (hlt : p < q) :
    before E p < before E q := by
  apply card_lt_card
  have sub : E.filter (fun x => x < p) ⊆ E.filter (fun x => x < q) := by
    intro i hi
    obtain ⟨hE, hip⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hE,hip.trans hlt⟩
  exact (ssubset_iff_of_subset sub).mpr
    ⟨p, mem_filter.mpr ⟨h,hlt⟩, by simp⟩

private lemma before_inj {E F : Finset ℕ} (h : F ⊆ E) :
    Set.InjOn (before E) ↑F := by
  intro a ha b hb hab
  rcases lt_trichotomy a b with ab|ab|ab
  · exact ((before_lt (h ha) ab).ne hab).elim
  · exact ab
  · exact ((before_lt (h hb) ab).ne hab.symm).elim

private lemma tail_cost (E : Finset ℕ) (j : ℕ) (hj : 0 < j)
    (h : ∀ p ∈ E, 3 + before E p * (before E p + 1) ≤ p) :
    (∑ p ∈ E.filter (fun p => j ≤ before E p), (1 : ℚ) / p) < 1 / (j : ℚ) := by
  let W := E.filter (fun p => j ≤ before E p)
  let g : ℕ → ℚ := fun i => -(1 / (i : ℚ))
  let f : ℕ → ℚ := fun i => g (i+1) - g i
  have tel (i : ℕ) (hi : 0 < i) : f i = 1 / ((i : ℚ) * (i+1)) := by
    have hpos : 0 < (i : ℚ) := by exact_mod_cast hi
    dsimp [f,g]
    push_cast
    field_simp
    ring
  have sub : W.image (before E) ⊆ Ico j (E.card+j) := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    have hle : before E p ≤ E.card := card_le_card (filter_subset _ _)
    exact mem_Ico.mpr ⟨(mem_filter.mp hp).2, by omega⟩
  calc
    _ ≤ ∑ p ∈ W, f (before E p) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpE,hpj⟩ := mem_filter.mp hp
      have hpos := hj.trans_le hpj
      rw [tel _ hpos]
      apply one_div_le_one_div_of_le (by positivity)
      have hle : before E p * (before E p + 1) ≤ p :=
        le_trans (Nat.le_add_left _ 3) (h p hpE)
      exact_mod_cast hle
    _ = ∑ i ∈ W.image (before E), f i :=
      (sum_image (f := f) (before_inj (show W ⊆ E from filter_subset _ _))).symm
    _ ≤ ∑ i ∈ Ico j (E.card+j), f i := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro i hi _
      have hpos := hj.trans_le (mem_Ico.mp hi).1
      rw [tel _ hpos]
      positivity
    _ = g (E.card+j) - g j := sum_Ico_sub g (by omega)
    _ < 1 / (j : ℚ) := by
      have hpos : 0 < (1 : ℚ) / ((E.card+j : ℕ) : ℚ) := by positivity
      dsimp only [g]
      linarith

/-- The reciprocal sum after removing the first j exceptional primes is less than 1/j. -/
theorem tail (S E : Finset ℕ) (j : ℕ) (hE : E ⊆ S) (hj : 0 < j)
    (hs : ∀ q ∈ S, Nat.Prime q ∧ Odd q)
    (he : ∀ p ∈ E, ∀ A B : Finset ℕ, A ⊆ S.erase p → B ⊆ S.erase p →
      A.card ≤ 2 → B.card ≤ 2 → Nat.ModEq (p-1) (A.prod id) (B.prod id) →
      Nat.ModEq p (A.prod id) (B.prod id)) :
    (∑ p ∈ E.filter (fun p => j ≤ (E.filter (fun q => q < p)).card),
       (1 : ℚ) / p) < 1 / (j : ℚ) := by
  apply tail_cost E j hj
  intro p hp
  have hle : before E p ≤ before S p := by
    apply card_le_card
    intro q hq
    obtain ⟨hqE,hqp⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hE hqE,hqp⟩
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul hle (Nat.add_le_add_right hle 1)) 3)
    (count S p (hE hp) hs (he p hp))

private def pass (S : Finset ℕ) (p : ℕ) : Prop :=
  ∀ A B : Finset ℕ, A ⊆ S.erase p → B ⊆ S.erase p →
    A.card ≤ 2 → B.card ≤ 2 → Nat.ModEq (p-1) (A.prod id) (B.prod id) →
    Nat.ModEq p (A.prod id) (B.prod id)

private lemma not_one {S : Finset ℕ} {p q : ℕ} (hp : p ∈ S)
    (hs : ∀ q ∈ S, Nat.Prime q ∧ Odd q) (hn : ∀ p ∈ S, ∀ q ∈ S, ¬ p ∣ q-1)
    (he : pass S p) (hq : q ∈ S.erase p) :
    ¬Nat.ModEq (p-1) 1 q := by
  intro h
  have eq := he ∅ {q} (empty_subset _) (singleton_subset_iff.mpr hq)
    (by simp) (by simp) (by simpa using h)
  have t : Nat.ModEq p 1 q := by simpa using eq
  have mem := (mem_erase.mp hq).2
  exact hn p hp q mem ((Nat.modEq_iff_dvd' (hs q mem).1.one_lt.le).mp t)

private lemma neg_pair {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) (hc : 3 ≤ S.card)
    (hs : ∀ q ∈ S, Nat.Prime q ∧ Odd q) (hn : ∀ p ∈ S, ∀ q ∈ S, ¬ p ∣ q-1)
    (he : pass S p) (h : p = 5 ∨ p = 7) (q : ℕ) (hq : q ∈ S.erase p) :
    (p * (p-1)) ∣ q + 1 := by
  have neg (i : ℕ) (hi : i ∈ S.erase p) : i % (p-1) = p-2 := by
    have o := Nat.odd_iff.mp (hs i (mem_erase.mp hi).2).2
    have n := not_one hp hs hn he hi
    have nd := hn i (mem_erase.mp hi).2 p hp
    unfold Nat.ModEq at n
    rcases h with h|h
    · subst p; omega
    · subst p
      have ni : i % 3 ≠ 0 := by
        intro eq
        rcases (hs i (mem_erase.mp hi).2).1.eq_one_or_self_of_dvd 3
          (Nat.dvd_of_mod_eq_zero eq) with e|e
        · omega
        · apply nd
          rw [← e]
          decide
      omega
  have hx : 0 < ((S.erase p).erase q).card := by
    rw [card_erase_of_mem hq, card_erase_of_mem hp]
    omega
  obtain ⟨v,hv⟩ := card_pos.mp hx
  obtain ⟨hne,hv⟩ := mem_erase.mp hv
  have a := neg q hq
  have b := neg v hv
  have e : Nat.ModEq p q v := by
    have u := he {q} {v} (singleton_subset_iff.mpr hq)
      (singleton_subset_iff.mpr hv) (by simp) (by simp)
    simpa using u (by simpa [Nat.ModEq] using a.trans b.symm)
  have u := he ∅ {v,q} (empty_subset _)
    (insert_subset hv (singleton_subset_iff.mpr hq))
    (by simp) (by rw [card_pair hne])
  rw [prod_empty, prod_pair hne] at u
  have k : Nat.ModEq p 1 (v*q) := u (by
    change 1 % (p-1) = v*q % (p-1)
    rw [Nat.mul_mod,b,a]
    rcases h with rfl|rfl <;> decide)
  have d : ¬p ∣ q-1 := hn p hp q (mem_erase.mp hq).2
  have d' : ¬ Nat.ModEq p 1 q := fun x => d ((Nat.modEq_iff_dvd'
    (hs q (mem_erase.mp hq).2).1.one_lt.le).mp x)
  unfold Nat.ModEq at k e d'
  rw [Nat.mul_mod, ← e] at k
  rcases h with rfl | rfl
  · have hz : q % 5 = 4 := by
      have bound := Nat.mod_lt q (show 0 < 5 by decide)
      interval_cases z : q%5 <;> simp at k d' ⊢
    omega
  · have hz : q % 7 = 6 := by
      have bound := Nat.mod_lt q (show 0 < 7 by decide)
      interval_cases z : q%7 <;> simp at k d' ⊢
    omega

private lemma head_tail {S E : Finset ℕ} (hE : E ⊆ S)
    (hs : ∀ q ∈ S, Nat.Prime q ∧ Odd q) (he : ∀ p ∈ E, pass S p)
    (j : ℕ) (hj : 0 < j) (f : ℕ → ℕ) (hpos : ∀ i, 0 < f i)
    (hl : ∀ p ∈ E, before E p < j → f (before E p) ≤ p)
    (hcost : (∑ i ∈ range j, (1:ℚ) / f i) + 1 / (j:ℚ) ≤ 1/2) :
    (∑ p ∈ E, (1 : ℚ) / p) < 1/2 := by
  have t := tail S E j hE hj hs he
  let W := E.filter (fun p => before E p < j)
  have lt : (∑ p ∈ W, (1:ℚ) / p) ≤ ∑ i ∈ range j, (1:ℚ) / f i := by
    calc
      _ ≤ ∑ p ∈ W, (1:ℚ) / f (before E p) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hP,hj'⟩ := mem_filter.mp hp
        apply one_div_le_one_div_of_le (by exact_mod_cast hpos _)
        exact_mod_cast hl p hP hj'
      _ = ∑ i ∈ W.image (before E), (1:ℚ) / f i :=
        (sum_image (f := fun i => (1:ℚ) / f i)
          (before_inj (show W ⊆ E from filter_subset _ _))).symm
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro i hi
          obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
          exact mem_range.mpr (mem_filter.mp hp).2
        · intros; positivity
  have e := sum_filter_add_sum_filter_not E (fun p => before E p < j)
    (fun i => (1:ℚ) / i)
  simp only [not_lt] at e
  rw [← e]
  exact lt_of_lt_of_le (add_lt_add_of_le_of_lt lt t) hcost

-- A strictly increasing code on the prescribed support bounds every index.
private lemma index_bound {E : Finset ℕ} (f : ℕ → ℕ)
    (hf : ∀ x ∈ E, ∀ y ∈ E, x < y → f x < f y)
    (p : ℕ) (h : p ∈ E) : before E p ≤ f p := by
  let T := E.filter (fun q => q < p)
  have sub : T ⊆ E := filter_subset _ _
  have maps : Set.MapsTo f ↑T ↑(range (f p)) := by
    intro x hx
    exact mem_range.mpr (hf x (sub hx) p h (mem_filter.mp hx).2)
  have inj : Set.InjOn f ↑T := by
    intro x hx y hy hh
    rcases lt_trichotomy x y with lt|eq|gt
    · exact ((hf x (sub hx) y (sub hy) lt).ne hh).elim
    · exact eq
    · exact ((hf y (sub hy) x (sub hx) gt).ne hh.symm).elim
  simpa only [card_range] using card_le_card_of_injOn f maps inj

private lemma eleven {S E : Finset ℕ} (hE : E ⊆ S)
    (hs : ∀ q ∈ S, Nat.Prime q ∧ Odd q) (hn : ∀ p ∈ S, ∀ q ∈ S, ¬ p ∣ q-1)
    (he : ∀ p ∈ E, pass S p) (h11 : 11 ∈ E)
    (hl : ∀ q ∈ E, 11 ≤ q) (p : ℕ) (hp : p ∈ E) (hi : 4 ≤ before E p) :
    100 ≤ p := by
  by_contra! small
  let T := E.filter (fun x => x ≤ p)
  have sub : T ⊆ E := filter_subset _ _
  have lt : before E p < T.card := by
    have inc : E.filter (fun x => x < p) ⊆ T := by
      intro q hq
      obtain ⟨h,h'⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨h, h'.le⟩
    exact card_lt_card ((ssubset_iff_of_subset inc).mpr
      ⟨p, mem_filter.mpr ⟨hp,le_rfl⟩, by simp⟩)
  have loc (x : ℕ) (hx : x ∈ T) : x % 10 ∈ ({1,3,7,9} : Finset ℕ) := by
    obtain ⟨h₁,h₂⟩ := hs x (hE (sub hx))
    have h3 := Nat.odd_iff.mp h₂
    have h4 := hl x (sub hx)
    have h5 := (Nat.prime_def_lt'.mp h₁).2 5 (by decide) (by omega)
    simp only [mem_insert,mem_singleton]
    omega
  have uniq (x : ℕ) (hx : x ∈ T) (a : x ≠ 11) : x % 10 ≠ 1 := by
    have k := not_one (hE h11) hs hn (he 11 h11) (mem_erase.mpr ⟨a,hE (sub hx)⟩)
    unfold Nat.ModEq at k
    omega
  have inj : Set.InjOn (fun x => x%10) ↑T := by
    intro x hx y hy hxy
    change x % 10 = y % 10 at hxy
    by_cases a : x = 11
    · by_cases b : y = 11
      · exact a.trans b.symm
      · have := uniq y hy b
        omega
    by_cases b : y = 11
    · have := uniq x hx a
      omega
    have h := he 11 h11 {x} {y}
      (singleton_subset_iff.mpr (mem_erase.mpr ⟨a,hE (sub hx)⟩))
      (singleton_subset_iff.mpr (mem_erase.mpr ⟨b,hE (sub hy)⟩))
      (by simp) (by simp)
    have m : Nat.ModEq 10 x y := hxy
    have n : Nat.ModEq 11 x y := by simpa using h (by simpa using m)
    have u := (Nat.modEq_and_modEq_iff_modEq_mul (show Nat.Coprime 10 11 by decide)).mp ⟨m,n⟩
    have lx := (mem_filter.mp hx).2
    have ly := (mem_filter.mp hy).2
    exact u.eq_of_lt_of_lt (by omega) (by omega)
  have size : T.card ≤ ({1,3,7,9} : Finset ℕ).card :=
    card_le_card_of_injOn _ (fun x hx => loc x hx) inj
  have : ({1,3,7,9} : Finset ℕ).card = 4 := by decide
  omega

/-- Every subfamily of exceptional primes in a finite normal set of at
least three odd primes has reciprocal sum strictly below one half. -/
theorem mass (S E : Finset ℕ) (hE : E ⊆ S) (hc : 3 ≤ S.card)
    (hs : ∀ q ∈ S, Nat.Prime q ∧ Odd q)
    (hn : ∀ p ∈ S, ∀ q ∈ S, ¬ p ∣ q-1)
    (he : ∀ p ∈ E, ∀ A B : Finset ℕ, A ⊆ S.erase p → B ⊆ S.erase p →
      A.card ≤ 2 → B.card ≤ 2 → Nat.ModEq (p-1) (A.prod id) (B.prod id) →
      Nat.ModEq p (A.prod id) (B.prod id)) :
    (∑ p ∈ E, (1 : ℚ) / p) < 1/2 := by
  have odd (x : ℕ) (h : x ∈ E) : x % 2 = 1 := Nat.odd_iff.mp (hs x (hE h)).2
  have low (x : ℕ) (h : x ∈ E) : 5 ≤ x := by
    have := (hs x (hE h)).1.two_le
    have := odd x h
    by_contra! bad
    have eq : x = 3 := by omega
    subst x
    have ha : 0 < (S.erase 3).card := by
      rw [card_erase_of_mem (hE h)]
      omega
    obtain ⟨q,hq⟩ := card_pos.mp ha
    have k := not_one (hE h) hs hn (he 3 h) hq
    have o := Nat.odd_iff.mp (hs q (mem_erase.mp hq).2).2
    unfold Nat.ModEq at k
    omega
  by_cases h5 : 5 ∈ E
  · have prog (x : ℕ) (h : x ∈ E) : x = 5 ∨ 20 ∣ x+1 := by
      by_cases e : x = 5
      · exact Or.inl e
      right
      exact neg_pair (hE h5) hc hs hn (he 5 h5) (Or.inl rfl) x
        (mem_erase.mpr ⟨e,hE h⟩)
    have inc : ∀ x ∈ E, ∀ y ∈ E, x < y → (x+1)/20 < (y+1)/20 := by
      intro x hx y hy hxy
      have := prog x hx
      have := prog y hy
      omega
    apply head_tail hE hs he 6 (by decide)
      (fun i => if i = 0 then 5 else 20*i-1)
    · intro i; split <;> omega
    · intro p hp _
      have b := index_bound _ inc p hp
      have := low p hp
      split <;> omega
    · decide +kernel
  by_cases h7 : 7 ∈ E
  · have prog (x : ℕ) (h : x ∈ E) : x = 7 ∨ 42 ∣ x+1 := by
      by_cases e : x = 7
      · exact Or.inl e
      right
      exact neg_pair (hE h7) hc hs hn (he 7 h7) (Or.inr rfl) x
        (mem_erase.mpr ⟨e,hE h⟩)
    have inc : ∀ x ∈ E, ∀ y ∈ E, x < y → (x+1)/42 < (y+1)/42 := by
      intro x hx y hy hxy
      have := prog x hx
      have := prog y hy
      omega
    apply head_tail hE hs he 4 (by decide)
      (fun i => if i = 0 then 7 else 42*i-1)
    · intro i; split <;> omega
    · intro p hp _
      have b := index_bound _ inc p hp
      have := prog p hp
      split <;> omega
    · decide +kernel
  have not_fifteen (x : ℕ) (h : x ∈ E) : x ≠ 15 := by
    rintro rfl
    exact (show ¬ Nat.Prime 15 by decide) (hs 15 (hE h)).1
  have least (x : ℕ) (h : x ∈ E) : 11 ≤ x := by
    have e5 : x ≠ 5 := fun heq => h5 (heq ▸ h)
    have e7 : x ≠ 7 := fun heq => h7 (heq ▸ h)
    have e9 : x ≠ 9 := by
      rintro rfl
      exact (show ¬ Nat.Prime 9 by decide) (hs 9 (hE h)).1
    have := low x h
    have := odd x h
    omega
  by_cases h11 : 11 ∈ E
  · let idx := fun x : ℕ => if x < 15 then (x-11)/2 else (x-13)/2
    have inc : ∀ x ∈ E, ∀ y ∈ E, x < y → idx x < idx y := by
      intro x hx y hy hxy
      have := odd x hx
      have := odd y hy
      have := least x hx
      have := not_fifteen y hy
      unfold idx
      split <;> split <;> omega
    apply head_tail hE hs he 5 (by decide)
      (fun i => if 4 ≤ i then 100 else if i < 2 then 11+2*i else 13+2*i)
    · intro i; split_ifs <;> omega
    · intro p hp _
      have b := index_bound _ inc p hp
      have := least p hp
      split
      · exact eleven hE hs hn he h11 least p hp (by assumption)
      · unfold idx at b
        split <;> split at b <;> omega
    · decide +kernel
  have last (x : ℕ) (h : x ∈ E) : 13 ≤ x := by
    have : x ≠ 11 := fun e => h11 (e ▸ h)
    have := odd x h
    have := least x h
    omega
  let idx := fun x : ℕ => if x < 15 then 0 else (x-15)/2
  have inc : ∀ x ∈ E, ∀ y ∈ E, x < y → idx x < idx y := by
    intro x hx y hy hxy
    have := odd x hx
    have := odd y hy
    have := last x hx
    have := not_fifteen y hy
    unfold idx
    split <;> split <;> omega
  apply head_tail hE hs he 6 (by decide)
    (fun i => if i = 0 then 13 else 15+2*i)
  · intro i; split <;> omega
  · intro p hp _
    have b := index_bound _ inc p hp
    have := last p hp
    unfold idx at b
    split <;> split at b <;> omega
  · decide +kernel

end NormalProducts

/- AGOH-CHECK -/
theorem _root_.AgohLock.locked_NormalCount : _root_.AgohLock.NormalCount :=
  @_root_.NormalProducts.count
#print axioms _root_.AgohLock.locked_NormalCount
theorem _root_.AgohLock.locked_NormalTail : _root_.AgohLock.NormalTail :=
  @_root_.NormalProducts.tail
#print axioms _root_.AgohLock.locked_NormalTail
theorem _root_.AgohLock.locked_NormalMass : _root_.AgohLock.NormalMass :=
  @_root_.NormalProducts.mass
#print axioms _root_.AgohLock.locked_NormalMass
