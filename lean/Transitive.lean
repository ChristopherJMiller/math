import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- AGOH-LOCK: statements elaborated before any author declaration. -/
namespace AgohLock
set_option autoImplicit false
/-! # Units with integral pairings and permuted columns

Each pair of columns has its own permutation. The permutations need not be
compatible, and the positive pairings with the vertex sum may vary with i.
Squared norms are written as real self-pairings.
-/

abbrev TransitiveSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

def TransitiveColumns {N r d : ℕ} (u : Fin r → TransitiveSpace d)
    (v : Fin N → TransitiveSpace d) : Prop :=
  ∀ x y : Fin N, ∃ σ : Equiv.Perm (Fin r), ∀ i : Fin r,
    inner ℝ (u i) (v x) = inner ℝ (u (σ i)) (v y)

def TransitiveConditions {N r d : ℕ} (u : Fin r → TransitiveSpace d)
    (v : Fin N → TransitiveSpace d) : Prop :=
  0 < N ∧
  0 < r ∧
  Function.Injective u ∧
  (∀ i : Fin r, inner ℝ (u i) (u i) = 1) ∧
  (∀ i j : Fin r, ∃ a : ℤ, inner ℝ (u i) (u j) = (a : ℝ)) ∧
  (∀ (i : Fin r) (x : Fin N), ∃ a : ℤ, inner ℝ (u i) (v x) = (a : ℝ)) ∧
  (∀ i : Fin r, 0 < inner ℝ (u i) (∑ x : Fin N, v x)) ∧
  inner ℝ (∑ x : Fin N, v x) (∑ x : Fin N, v x) ≤ (N : ℝ) ∧
  TransitiveColumns u v

def TransitiveRigidity : Prop :=
  ∀ (N r d : ℕ) (u : Fin r → TransitiveSpace d) (v : Fin N → TransitiveSpace d),
    TransitiveConditions u v →
      r = N ∧
      (∀ i : Fin r, inner ℝ (u i) (∑ x : Fin N, v x) = 1) ∧
      (∑ x : Fin N, v x) = (∑ i : Fin r, u i) ∧
      (∀ i j : Fin r, inner ℝ (u i) (u j) = if i = j then 1 else 0)

def TransitiveRank : Prop :=
  ∀ (N r d : ℕ) (u : Fin r → TransitiveSpace d) (v : Fin N → TransitiveSpace d),
    TransitiveConditions u v → N ≤ d

/- The two coordinate vectors serve as both units and vertices.
   The swap taking x to y also takes the column at x to the column at y. -/
example : ∃ u : Fin 2 → TransitiveSpace 2, TransitiveConditions u u := by
  let u : Fin 2 → TransitiveSpace 2 := fun i => EuclideanSpace.single i 1
  have gram (i j : Fin 2) : inner ℝ (u i) (u j) = if i = j then 1 else 0 := by
    simp [u, EuclideanSpace.inner_single_left]
  have inj : Function.Injective u := by
    intro i j h
    by_contra hne
    have hzero : inner ℝ (u i) (u j) = 0 := by rw [gram, if_neg hne]
    rw [h, gram, if_pos rfl] at hzero
    exact one_ne_zero hzero
  have integral (i j : Fin 2) : ∃ a : ℤ, inner ℝ (u i) (u j) = (a : ℝ) :=
    ⟨if i = j then 1 else 0, by simp [gram]⟩
  have coupling (i : Fin 2) : inner ℝ (u i) (∑ x : Fin 2, u x) = 1 := by
    simp only [inner_sum, gram]
    exact Fintype.sum_ite_eq i (fun _ => (1 : ℝ))
  refine ⟨u, by decide, by decide, inj, fun i => by rw [gram, if_pos rfl],
    integral, integral, fun i => by rw [coupling]; exact zero_lt_one, ?_, ?_⟩
  · rw [sum_inner]
    simp only [coupling]
    norm_num
  · intro x y
    refine ⟨Equiv.swap x y, fun i => ?_⟩
    have h : Equiv.swap x y i = y ↔ i = x := calc
      Equiv.swap x y i = y ↔ Equiv.swap x y i = Equiv.swap x y x := by
        rw [Equiv.swap_apply_left]
      _ ↔ i = x := (Equiv.swap x y).injective.eq_iff
    simp [gram, h]

/- In dimension one let the vertices be the unit and zero. Every other
   condition holds, but the unequal columns cannot be permuted into each
   other. Both r = N and N ≤ d fail. -/
example :
    ∃ (u : Fin 1 → TransitiveSpace 1) (v : Fin 2 → TransitiveSpace 1),
      0 < (2 : ℕ) ∧ 0 < (1 : ℕ) ∧ Function.Injective u ∧
      (∀ i : Fin 1, inner ℝ (u i) (u i) = 1) ∧
      (∀ i j : Fin 1, ∃ a : ℤ, inner ℝ (u i) (u j) = (a : ℝ)) ∧
      (∀ (i : Fin 1) (x : Fin 2), ∃ a : ℤ, inner ℝ (u i) (v x) = (a : ℝ)) ∧
      (∀ i : Fin 1, 0 < inner ℝ (u i) (∑ x : Fin 2, v x)) ∧
      inner ℝ (∑ x : Fin 2, v x) (∑ x : Fin 2, v x) ≤ (2 : ℝ) ∧
      inner ℝ (u 0) (v 0) = 1 ∧ inner ℝ (u 0) (v 1) = 0 ∧
      ¬ TransitiveColumns u v ∧ (1 : ℕ) ≠ 2 ∧ ¬ (2 : ℕ) ≤ 1 := by
  let e : TransitiveSpace 1 := EuclideanSpace.single 0 1
  let u : Fin 1 → TransitiveSpace 1 := fun _ => e
  let v : Fin 2 → TransitiveSpace 1 := fun x => if x = 0 then e else 0
  have unit : inner ℝ e e = 1 := by simp [e]
  have total : (∑ x : Fin 2, v x) = e := by simp [v]
  refine ⟨u, v, by decide, by decide, fun i j _ => Subsingleton.elim i j,
    fun _ => unit, fun _ _ => ⟨1, by simp [u, e]⟩, ?_, ?_, ?_, ?_, ?_, ?_,
    by decide, by decide⟩
  · intro i x
    by_cases hx : x = 0
    · exact ⟨1, by simp [u, v, hx, e]⟩
    · exact ⟨0, by simp [u, v, hx]⟩
  · intro i
    rw [total]
    simp [u, e]
  · rw [total, unit]
    norm_num
  · simp [u, v, e]
  · simp [v]
  · intro columns
    obtain ⟨σ, hσ⟩ := columns 0 1
    have h := hσ 0
    simp [u, v, e] at h
end AgohLock

/- AGOH-SOURCE -/
/- Agoh–Giuga • full support. Reused sources are identified at their boundaries. -/
-- File 2026-12-28-resume/lean/Transitive/Columns.lean

/- Units with permuted columns. Definitions are in the independent lock. -/
noncomputable section
namespace AgTransitive
open AgohLock Finset
open scoped RealInnerProductSpace

variable {N r d : ℕ} {u : Fin r → TransitiveSpace d} {v : Fin N → TransitiveSpace d}

theorem gram (H : TransitiveConditions u v) (i j : Fin r) :
    ⟪u i,u j⟫ = if i=j then 1 else 0 := by
  obtain ⟨_,_,inj,hunit,hint,_,hp,_,_⟩ := H
  by_cases hij : i=j
  · subst j
    rw [if_pos rfl,hunit]
  rw [if_neg hij]
  have hs : u i+u j ≠ 0 := by
    intro he
    have hw : ⟪u i+u j,∑ x, v x⟫ = 0 := by rw [he,inner_zero_left]
    rw [inner_add_left] at hw
    exact (add_pos (hp i) (hp j)).ne' hw
  have hd : u i-u j ≠ 0 := sub_ne_zero.mpr (inj.ne hij)
  have hu : 0 < ‖u i-u j‖^2 := pow_pos (norm_pos_iff.mpr hd) _
  have hl : 0 < ‖u i+u j‖^2 := pow_pos (norm_pos_iff.mpr hs) _
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_sub_right, hunit, hunit, real_inner_comm (u i)] at hu
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_add_right, hunit, hunit, real_inner_comm (u i)] at hl
  obtain ⟨a,ha⟩ := hint i j
  have hu' : (a:ℝ)<1 := by linarith
  have hl' : -1<(a:ℝ) := by linarith
  have ha₁ : a<1 := by exact_mod_cast hu'
  have ha₂ : -1<a := by exact_mod_cast hl'
  rw [ha,show a=0 by omega,Int.cast_zero]

theorem atLeastOne {y : ℝ} (hp : 0<y) (hi : ∃ a : ℤ, y=(a:ℝ)) : 1 ≤ y := by
  obtain ⟨a,rfl⟩ := hi
  have ha : 0<a := by exact_mod_cast hp
  exact_mod_cast (show (1:ℤ) ≤ a by omega)

/-- The same column total is enough. Even the row totals may vary a priori. -/
theorem rigidity : TransitiveRigidity := by
  intro N r d u v H
  have ho := gram H
  obtain ⟨hN,hr,_,_,_,hi,hp,hz,hcol⟩ := H
  let Y := ∑ i, u i
  let Z := ∑ x, v x
  let x₀ : Fin N := ⟨0,hN⟩
  have hrow (i : Fin r) : 1 ≤ ⟪u i,Z⟫ := by
    refine atLeastOne (hp i) ?_
    choose a ha using hi i
    refine ⟨∑ x, a x,?_⟩
    simp only [Z,inner_sum,ha,Int.cast_sum]
  have hy (i : Fin r) : ⟪u i,Y⟫=1 := by simp [Y,inner_sum,ho]
  have hyy : ⟪Y,Y⟫ = (r:ℝ) := by
    change ⟪∑ i, u i,Y⟫ = _
    rw [sum_inner]
    simp [hy]
  have hlow : (r:ℝ) ≤ ⟪Y,Z⟫ := by
    change _ ≤ ⟪∑ i, u i,Z⟫
    rw [sum_inner]
    simpa using sum_le_sum (s:=univ) (fun i _ => hrow i)
  have hconst (x : Fin N) : ⟪Y,v x⟫ = ⟪Y,v x₀⟫ := by
    obtain ⟨σ,hσ⟩ := hcol x x₀
    simp only [Y,sum_inner,hσ]
    exact Equiv.sum_comp σ (fun i => ⟪u i,v x₀⟫)
  have hind : ⟪Y,Z⟫=(N:ℝ)*⟪Y,v x₀⟫ := by
    change ⟪Y,∑ x,v x⟫ = _
    rw [inner_sum]
    simp only [hconst,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hc : 1 ≤ ⟪Y,v x₀⟫ := by
    apply atLeastOne
    · have hpos : 0 < (N:ℝ)*⟪Y,v x₀⟫ := by
        rw [← hind]
        exact lt_of_lt_of_le (by positivity) hlow
      exact pos_of_mul_pos_right hpos (by positivity)
    · choose a ha using fun i => hi i x₀
      refine ⟨∑ i, a i,?_⟩
      simp only [Y,sum_inner,ha,Int.cast_sum]
  have hhigh : (N:ℝ) ≤ ⟪Y,Z⟫ := by
    rw [hind]
    exact le_mul_of_one_le_right (by positivity) hc
  change ⟪Z,Z⟫ ≤ (N:ℝ) at hz
  have hd : 0 ≤ ⟪Z-Y,Z-Y⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have he : ⟪Z-Y,Z-Y⟫ = ⟪Z,Z⟫ - 2*⟪Y,Z⟫ + (r:ℝ) := by
    rw [inner_sub_left,inner_sub_right,inner_sub_right,hyy,real_inner_comm Z Y]
    ring
  have hsize : (r:ℝ)=(N:ℝ) := by linarith
  have hzyeq : Z=Y := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜:=ℝ)).mp
    linarith
  refine ⟨by exact_mod_cast hsize, ?_, hzyeq, ho⟩
  intro i
  change ⟪u i,Z⟫ = 1
  rw [hzyeq,hy]

theorem dimension : TransitiveRank := by
  intro N r d u v H
  obtain ⟨hs,_,_,hg⟩ := rigidity N r d u v H
  have hu : Orthonormal ℝ u := orthonormal_iff_ite.mpr hg
  have h := hu.linearIndependent.fintype_card_le_finrank
  simpa only [finrank_euclideanSpace,Fintype.card_fin,hs] using h

end AgTransitive
end

/- AGOH-CHECK -/
theorem _root_.AgohLock.locked_TransitiveRigidity : _root_.AgohLock.TransitiveRigidity :=
  @_root_.AgTransitive.rigidity
#print axioms _root_.AgohLock.locked_TransitiveRigidity
theorem _root_.AgohLock.locked_TransitiveRank : _root_.AgohLock.TransitiveRank :=
  @_root_.AgTransitive.dimension
#print axioms _root_.AgohLock.locked_TransitiveRank
