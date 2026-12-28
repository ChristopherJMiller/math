import Mathlib

/- AGOH-LOCK: statements elaborated before any author declaration. -/
namespace AgohLock
set_option autoImplicit false
/- A nondecreasing list may be empty and may contain repeated elements.
   D and a have either sign. The separation condition concerns every
   integer b and every natural denominator t strictly between zero and g.
   The iterate always uses the length of the original input. -/
def SeparationBound : Prop :=
  ∀ (g C V Z : ℕ) (D : ℤ) (L : List ℕ) (a : ℤ),
    0 < g → 0 < C → 0 < V → 0 < Z →
    (∀ x ∈ L, 2 ≤ x) → L.Pairwise (· ≤ ·) →
    (∀ (t : ℕ) (b : ℤ), 0 < t → t < g →
      (g : ℤ) ≤ (C : ℤ) * t * |(t : ℤ) * D - b * g|) →
    (L.map (fun x : ℕ => 1 / (x : ℚ))).sum =
        (D : ℚ) / g + (a : ℚ) / Z + (V : ℚ)^2 / ((g : ℚ) * Z * L.prod) →
    g ≤ C * V^2 * ((fun z : ℕ => (L.length + 1) * C * z^3)^[L.length] Z)

/- Full hypotheses with g = C = 3, V = Z = a = 1, D = -1, L = [2,5].
   Both t = 1 and t = 2 have to be tested. -/
example :
    0 < (3 : ℕ) ∧ 0 < (3 : ℕ) ∧ 0 < (1 : ℕ) ∧ 0 < (1 : ℕ) ∧
    (∀ x ∈ ([2, 5] : List ℕ), 2 ≤ x) ∧
    ([2, 5] : List ℕ).Pairwise (· ≤ ·) ∧
    (∀ (t : ℕ) (b : ℤ), 0 < t → t < 3 →
      (3 : ℤ) ≤ 3 * (t : ℤ) * |(t : ℤ) * (-1) - b * 3|) ∧
    (([2, 5] : List ℕ).map (fun x : ℕ => 1 / (x : ℚ))).sum =
       (-1 : ℚ) / 3 + 1 / 1 + 1^2 / (3 * 1 * (([2, 5] : List ℕ).prod : ℚ)) := by
  norm_num [List.pairwise_cons]
  intro t b ht hu
  have ht' : t = 1 ∨ t = 2 := by omega
  rcases ht' with rfl | rfl <;> rw [abs_eq_max_neg] <;> norm_num <;> omega

/- Dropping separation would fail at g = 4, C = V = Z = a = 1,
   D = -3, L = [3]. Take t = 1 and b = -1. -/
example :
    0 < (4 : ℕ) ∧ 0 < (1 : ℕ) ∧ 0 < (1 : ℕ) ∧ 0 < (1 : ℕ) ∧
    (∀ x ∈ ([3] : List ℕ), 2 ≤ x) ∧ ([3] : List ℕ).Pairwise (· ≤ ·) ∧
    (([3] : List ℕ).map (fun x : ℕ => 1 / (x : ℚ))).sum =
       (-3 : ℚ) / 4 + 1 / 1 + 1^2 / (4 * 1 * (([3] : List ℕ).prod : ℚ)) ∧
    ¬ ((4 : ℤ) ≤ 1 * 1 * |1 * (-3 : ℤ) - (-1) * 4|) ∧
    ¬ ((4 : ℕ) ≤ 1 * 1^2 * ((fun z : ℕ => (1 + 1) * 1 * z^3)^[1] 1)) := by
  norm_num [List.pairwise_cons]
end AgohLock

/- AGOH-SOURCE -/
namespace AgohQuant
set_option maxHeartbeats 1600000

private theorem productPositive (L : List ℕ) (h : ∀ x ∈ L, 2 ≤ x) : 0 < L.prod := by
  induction L with
  | nil => simp
  | cons q L ih =>
    have hq := h q (by simp)
    have hL := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.prod_cons]
    exact Nat.mul_pos (by omega) hL

private theorem sumBounds (L : List ℕ) (q : ℕ) (hq : 0 < q)
    (h : ∀ x ∈ L, q ≤ x) :
    0 ≤ (L.map (fun x : ℕ => (1:ℚ) / x)).sum ∧
    (L.map (fun x : ℕ => (1:ℚ) / x)).sum ≤ (L.length:ℚ) / q := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨hn, hu⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (by simp)
    have hterm : (1:ℚ) / x ≤ (1:ℚ) / q :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hx)
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        add_div, add_comm ((L.length:ℚ) / q)]
    exact ⟨add_nonneg (by positivity) hn, add_le_add hterm hu⟩

private theorem grow (B C n Z : ℕ) (hb : 0 < B) (hc : 0 < C) (hz : 0 < Z) :
    Z ≤ (fun z : ℕ => B*C*z^3)^[n] Z := by
  induction n generalizing Z with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    apply le_trans _ (ih (B*C*Z^3) (by positivity))
    exact (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ (by positivity))

private theorem stepBound (g C V Z q B T : ℕ) (D a : ℤ) (s : ℚ)
    (hg : 0 < g) (hc : 0 < C) (hz : 0 < Z) (hq : 0 < q) (ht : 0 < T)
    (hv : V^2 < g)
    (hsep : (g:ℤ) ≤ (C:ℤ)*Z*|(Z:ℤ)*D-(-a)*g|)
    (hs : s = (D:ℚ)/g+(a:ℚ)/Z+(V:ℚ)^2/((g:ℚ)*Z*((q*T:ℕ):ℚ)))
    (hlo : 0 ≤ s) (hhi : s ≤ ((B:ℚ)-1)/q) :
    Z * q ≤ B*C*Z^3 := by
  have hp : (0:ℚ) < q := by positivity
  have hg' : (0:ℚ) < g := by positivity
  have hz' : (1:ℚ) ≤ Z := by exact_mod_cast hz
  have ht' : (1:ℚ) ≤ T := by exact_mod_cast ht
  have hv' : (V:ℚ)^2 ≤ (g:ℚ) := by exact_mod_cast hv.le
  have heq : (Z:ℚ)*D + (a:ℚ)*g = (g:ℚ)*Z*s - (V:ℚ)^2/((q:ℚ)*T) := by
    rw [hs, Nat.cast_mul]
    field_simp
    ring
  have hsmall : (V:ℚ)^2/((q:ℚ)*T) ≤ (g:ℚ)*Z/q := by
    rw [mul_comm (q:ℚ) (T:ℚ), ← div_div]
    apply div_le_div_of_nonneg_right _ hp.le
    exact (div_le_self (by positivity) ht').trans
      (hv'.trans (le_mul_of_one_le_right hg'.le hz'))
  have hsep' : (g:ℚ) ≤ (C:ℚ)*Z*|(Z:ℚ)*D+(a:ℚ)*g| := by
    rw [neg_mul, sub_neg_eq_add] at hsep
    exact_mod_cast hsep
  have habs : |(Z:ℚ)*D + (a:ℚ)*g| ≤ (g:ℚ)*Z*B/q := by
    rw [heq]
    calc
      _ ≤ |(g:ℚ)*Z*s| + |(V:ℚ)^2/((q:ℚ)*T)| := abs_sub _ _
      _ ≤ (g:ℚ)*Z*(((B:ℚ)-1)/q) + (g:ℚ)*Z/q := by
        rw [abs_of_nonneg (by positivity : (0:ℚ) ≤ g*Z*s),
            abs_of_nonneg (by positivity : (0:ℚ) ≤ (V:ℚ)^2/((q:ℚ)*T))]
        exact add_le_add (mul_le_mul_of_nonneg_left hhi (by positivity)) hsmall
      _ = _ := by ring
  have hx := hsep'.trans (mul_le_mul_of_nonneg_left habs (by positivity))
  rw [← mul_div_assoc, le_div_iff₀ hp] at hx
  have hq' : (q:ℚ) ≤ (B:ℚ)*C*(Z:ℚ)^2 := by
    apply le_of_mul_le_mul_left _ hg'
    convert hx using 1
    ring
  have hq'' : q ≤ B*C*Z^2 := by exact_mod_cast hq'
  exact (Nat.mul_le_mul_left Z hq'').trans_eq (by ring)

private theorem growsAlong (B C n z w : ℕ) (hz : z ≤ w) :
    (fun y : ℕ => B*C*y^3)^[n] z ≤ (fun y : ℕ => B*C*y^3)^[n] w := by
  induction n generalizing z w with
  | zero => exact hz
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih _ _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz _))

private theorem sepAux (g C V B : ℕ) (D : ℤ) (L : List ℕ)
    (hg : 0 < g) (hc : 0 < C) (hv : 0 < V)
    (hsep : ∀ t : ℕ, 0 < t → t < g → ∀ b : ℤ,
      (g:ℤ) ≤ (C:ℤ)*t*|(t:ℤ)*D-b*g|)
    (Z : ℕ) (a : ℤ) (hz : 0 < Z) (hB : L.length+1 ≤ B)
    (hL : ∀ x ∈ L, 2 ≤ x) (ho : L.Pairwise (· ≤ ·))
    (hs : (L.map (fun x : ℕ => (1:ℚ)/x)).sum =
      (D:ℚ)/g + (a:ℚ)/Z + (V:ℚ)^2/((g:ℚ)*Z*L.prod)) :
    g ≤ C*V^2*((fun z : ℕ => B*C*z^3)^[L.length] Z) := by
  induction L generalizing Z a with
  | nil =>
    simp only [List.length_nil, Function.iterate_zero_apply]
    by_cases hx : Z < g
    · have h := hsep Z hz hx (-a)
      have heq : (Z:ℤ)*D + a*g = -(V:ℤ)^2 := by
        simp only [List.map_nil, List.sum_nil, List.prod_nil, Nat.cast_one, mul_one] at hs
        have e : (Z:ℚ)*D+(a:ℚ)*g = -(V:ℚ)^2 := by
          field_simp at hs
          linarith
        exact_mod_cast e
      rw [neg_mul, sub_neg_eq_add, heq, abs_neg, abs_of_nonneg (sq_nonneg _)] at h
      rw [mul_right_comm] at h
      exact_mod_cast h
    · exact (le_of_not_gt hx).trans (Nat.le_mul_of_pos_left _ (by positivity))
  | cons q L ih =>
    have hb : 0 < B := by omega
    have hq : 0 < q := by have := hL q (by simp); omega
    have htail : ∀ x ∈ L, 2 ≤ x := fun x hx => hL x (List.mem_cons_of_mem _ hx)
    have ht := productPositive L htail
    have hinc := grow B C (q::L).length Z hb hc hz
    by_cases hx : Z < g
    · by_cases hvg : V^2 < g
      · have hqq : ∀ x ∈ q :: L, q ≤ x := by
          simp only [List.mem_cons, forall_eq_or_imp]
          exact ⟨le_rfl, (List.pairwise_cons.mp ho).1⟩
        have hbound := sumBounds (q::L) q hq hqq
        have hlen : (((q::L).length:ℕ):ℚ) ≤ (B:ℚ)-1 := by
          rw [le_sub_iff_add_le]
          exact_mod_cast hB
        have he := stepBound g C V Z q B L.prod D a _ hg hc hz hq ht hvg
          (hsep Z hz hx (-a)) hs hbound.1
          (hbound.2.trans (div_le_div_of_nonneg_right hlen (by positivity)))
        have hs' : (L.map (fun x : ℕ => (1:ℚ)/x)).sum =
            (D:ℚ)/g + ((a*q-Z:ℤ):ℚ)/(Z*q:ℕ) + (V:ℚ)^2/((g:ℚ)*(Z*q:ℕ)*L.prod) := by
          simp only [List.map_cons,List.sum_cons,List.prod_cons,Nat.cast_mul] at hs
          rw [eq_sub_of_add_eq' hs]
          push_cast
          field_simp
          ring
        have hstep := ih (Z*q) (a*q-Z) (by positivity) (by simp at hB; omega)
          htail (List.pairwise_cons.mp ho).2 hs'
        rw [List.length_cons, Function.iterate_succ_apply]
        exact hstep.trans (Nat.mul_le_mul_left _ (growsAlong B C L.length _ _ he))
      · exact (le_of_not_gt hvg).trans ((Nat.le_mul_of_pos_left _ hc).trans
          (Nat.le_mul_of_pos_right _ (hz.trans_le hinc)))
    · exact (le_of_not_gt hx).trans (hinc.trans (Nat.le_mul_of_pos_left _ (by positivity)))

theorem separation (g C V Z : ℕ) (D : ℤ) (L : List ℕ) (a : ℤ)
    (hg : 0 < g) (hc : 0 < C) (hv : 0 < V) (hz : 0 < Z)
    (hL : ∀ x ∈ L, 2 ≤ x) (ho : L.Pairwise (· ≤ ·))
    (hsep : ∀ (t : ℕ) (b : ℤ), 0 < t → t < g →
      (g:ℤ) ≤ (C:ℤ)*t*|(t:ℤ)*D-b*g|)
    (hs : (L.map (fun x : ℕ => (1:ℚ)/x)).sum =
      (D:ℚ)/g + (a:ℚ)/Z + (V:ℚ)^2/((g:ℚ)*Z*L.prod)) :
    g ≤ C*V^2*((fun z : ℕ => (L.length+1)*C*z^3)^[L.length] Z) :=
  sepAux g C V (L.length+1) D L hg hc hv (fun t ht htg b => hsep t b ht htg) Z a hz le_rfl hL ho hs

end AgohQuant

/- AGOH-CHECK -/
theorem _root_.AgohLock.locked_SeparationBound : _root_.AgohLock.SeparationBound :=
  @_root_.AgohQuant.separation
#print axioms _root_.AgohLock.locked_SeparationBound
