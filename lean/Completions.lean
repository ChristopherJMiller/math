import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- AGOH-LOCK: statements elaborated before any author declaration. -/
namespace AgohLock
set_option autoImplicit false
/- All factors in a pair are odd primes. B is allowed to be composite. -/
def LockedPairCore (B D p q : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime q ∧ 3 ≤ p ∧ p < q ∧
  D * p * q + 1 = B * (p + q) ∧
  p * (p - 1) ∣ B * q - 1 ∧ q * (q - 1) ∣ B * p - 1

/- Fix a common B and D. Positive products have no three-term increasing list. -/
def TwoPossibleProducts : Prop :=
  ∀ B D p q r s u v : ℕ, 0 < B → 0 < D →
    LockedPairCore B D p q → LockedPairCore B D r s → LockedPairCore B D u v →
    p * q < r * s → r * s < u * v → False

/- The larger of two different products exceeds twice the smaller one. -/
def ProductGap : Prop :=
  ∀ B D p q r s : ℕ, 0 < B → 0 < D →
    LockedPairCore B D p q → LockedPairCore B D r s →
    p * q < r * s → 2 * (p * q) < r * s

/- One actual completion at the stated charge. -/
example : LockedPairCore 47 25 3 5 := by unfold LockedPairCore; decide +kernel

/- Prime pairs at the same charge, lacking a required divisibility. -/
example : Nat.Prime 17 ∧ Nat.Prime 19 ∧ Nat.Prime 13 ∧ Nat.Prime 29 ∧
    1 * 17 * 19 + 1 = 9 * (17 + 19) ∧ 1 * 13 * 29 + 1 = 9 * (13 + 29) ∧
    17 * 19 < 13 * 29 ∧ ¬ 2 * (17 * 19) < 13 * 29 ∧
    ¬ LockedPairCore 9 1 17 19 := by unfold LockedPairCore; decide +kernel

/- The charge alone permits three increasing products of ordered prime pairs. -/
example : Nat.Prime 29 ∧ Nat.Prime 31 ∧ Nat.Prime 23 ∧ Nat.Prime 43 ∧
    Nat.Prime 19 ∧ Nat.Prime 71 ∧
    29 * 31 + 1 = 15 * (29 + 31) ∧ 23 * 43 + 1 = 15 * (23 + 43) ∧
    19 * 71 + 1 = 15 * (19 + 71) ∧ 29 * 31 < 23 * 43 ∧ 23 * 43 < 19 * 71 ∧
    ¬ LockedPairCore 15 1 29 31 := by unfold LockedPairCore; decide +kernel
end AgohLock

/- AGOH-SOURCE -/
/-!
An integer proof of the two-completion theorem. The natural divisibilities are
used only with subtrahends known to be at most the corresponding minuends.
-/
namespace PairClosure
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def Rows (B D p q : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime q ∧ 3 ≤ p ∧ p < q ∧
  D * p * q + 1 = B * (p + q) ∧
  p * (p - 1) ∣ B * q - 1 ∧ q * (q - 1) ∣ B * p - 1

structure Pair (B D p q : ℤ) : Prop where
  bpos : 0 < B
  dpos : 0 < D
  p3 : 3 ≤ p
  lt : p < q
  evenP : 2 ∣ p - 1
  evenQ : 2 ∣ q - 1
  eqn : D*p*q + 1 = B*(p+q)
  left : q - 1 ∣ D*p-B
  right : p - 1 ∣ D*q-B
  big : q-1 ≤ D*p-B

theorem toPair {B D p q : ℕ} (hb : 0 < B) (hd : 0 < D) (hr : Rows B D p q) :
    Pair B D p q := by
  obtain ⟨hp,hq,hp3,hlt,he,⟨u,hu⟩,⟨v,hv⟩⟩ := hr
  have hpm := Nat.le_mul_of_pos_left p hb
  have hqm := Nat.le_mul_of_pos_left q hb
  have hnq : B*q = p*(p-1)*u+1 := by omega
  have hnp : B*p = q*(q-1)*v+1 := by omega
  have hvpos : 1 ≤ v := by
    by_contra! hk
    rw [show v = 0 by omega, mul_zero] at hnp
    omega
  have he' : (D:ℤ)*p*q+1 = (B:ℤ)*((p:ℤ)+q) := by exact_mod_cast he
  have hnq' : (B:ℤ)*q=(p:ℤ)*((p:ℤ)-1)*u+1 := by
    rw [show (p:ℤ)-1 = ((p-1:ℕ):ℤ) by omega]
    exact_mod_cast hnq
  have hnp' : (B:ℤ)*p=(q:ℤ)*((q:ℤ)-1)*v+1 := by
    rw [show (q:ℤ)-1 = ((q-1:ℕ):ℤ) by omega]
    exact_mod_cast hnp
  have hL : (D:ℤ)*p-B=((q:ℤ)-1)*v := by
    apply mul_left_cancel₀ (show (q:ℤ) ≠ 0 by omega)
    linear_combination he' + hnp'
  have hR : (D:ℤ)*q-B=((p:ℤ)-1)*u := by
    apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by omega)
    linear_combination he' + hnq'
  obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨b,hb'⟩ := hq.odd_of_ne_two (by omega)
  refine ⟨by omega,by omega,by omega,by omega,⟨a,by omega⟩,⟨b,by omega⟩,
    he',⟨v,hL⟩,⟨u,hR⟩,?_⟩
  rw [hL]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ v by omega)
    (show 0 ≤ (q:ℤ)-1 by omega)

variable {B D p q r s a b c g : ℤ}

lemma Pair.pp (H : Pair B D p q) : 0 < p := by have := H.p3; omega
lemma Pair.qp (H : Pair B D p q) : 0 < q := by have := H.p3; have := H.lt; omega
lemma Pair.pos (H : Pair B D p q) : 0 < (p-1)*(q-1) :=
  mul_pos (by have := H.p3; omega) (by have := H.p3; have := H.lt; omega)

lemma Pair.db (H : Pair B D p q) : D < B := by
  have hp := H.pp
  have hq := H.qp
  have hh : p+q < p*q := by nlinarith only [H.p3,H.lt]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ p*q by positivity)
  linarith only [H.eqn, mul_lt_mul_of_pos_left hh H.bpos]

lemma Pair.cop (H : Pair B D p q) : IsCoprime (B-D) D := by
  refine ⟨p+q,p+q-p*q,?_⟩
  linear_combination -H.eqn

lemma Pair.tot (H : Pair B D p q) :
    B*((p-1)*(q-1)) = (B-D)*(p*q)+B-1 := by
  linear_combination H.eqn

lemma Pair.factors (H : Pair B D p q) :
    B^2-D = (D*p-B)*(D*q-B) := by
  linear_combination -D*H.eqn

lemma Pair.detpos (H : Pair B D p q) : 0 < B^2-D := by
  have hb := H.bpos
  nlinarith only [H.db, show 1 ≤ B by omega]

/-- If u,v are coprime, D is a unit modulo c and D v is c modulo u,
then u is a unit modulo c as well. -/
lemma shiftCop {u v t : ℤ} (h : IsCoprime u v) (hc : IsCoprime D c)
    (hrel : D*v-c=u*t) : IsCoprime u c := by
  obtain ⟨i,j,hij⟩ := h
  obtain ⟨x,y,hxy⟩ := hc
  refine ⟨i*x*D+j*x*t, y+j*x,?_⟩
  linear_combination x*D*hij + hxy - j*x*hrel

lemma copDiff {x y t : ℤ} (h : IsCoprime x c) (he : x-c=y*t) : IsCoprime t c := by
  have h' : IsCoprime (y*t) c := by
    apply IsCoprime.of_add_mul_left_left (z:=1)
    rw [← he]
    convert h using 1
    ring
  exact h'.of_mul_left_right

/-- The shifted product divisor and its complement. The two integral
combinations below characterize g² as the common positive gcd. -/
structure Normal (B D p q g c b : ℤ) : Prop where
  pdiv : g ∣ p-1
  qdiv : g ∣ q-1
  g2 : 2 ≤ g
  cpos : 0 < c
  bpos : 0 < b
  gc : B-D = g*c
  fact : B^2-D = (p-1)*(q-1)*b
  gres : c ∣ D^2-b
  divD : g^2 ∣ B^2-D
  bez : ∃ i j : ℤ, g^2=i*(B-D)^2+j*(B^2-D)

lemma normalize (H : Pair B D p q) : ∃ g c b : ℤ, Normal B D p q g c b := by
  have hp3 := H.p3
  have h0 := Int.gcd_pos_of_ne_zero_left (q-1) (show p-1 ≠ 0 by omega)
  let g : ℤ := (p-1).gcd (q-1)
  have hg : 0 < g := Int.natCast_pos.mpr h0
  have htwo : 2 ≤ g := Int.le_of_dvd hg (Int.dvd_coe_gcd H.evenP H.evenQ)
  obtain ⟨u,v,hcop,hu,hv⟩ := Int.exists_gcd_one h0
  change p-1=u*g at hu
  change q-1=v*g at hv
  have huv : IsCoprime u v := by
    refine ⟨u.gcdA v,u.gcdB v,?_⟩
    have key := Int.gcd_eq_gcd_ab u v
    rw [hcop, Int.natCast_one] at key
    linear_combination -key
  obtain ⟨t,ht⟩ := H.left
  obtain ⟨T,hT⟩ := H.right
  let c := D*u-v*t
  have hgc : B-D=g*c := by
    unfold c
    linear_combination D*hu - t*hv - ht
  have hc : 0 < c := pos_of_mul_pos_right (by rw [← hgc]; exact sub_pos.mpr H.db) hg.le
  have h1 : D*u-c = v*t := by unfold c; ring
  have h2 : D*v-c = u*T := by
    apply mul_left_cancel₀ hg.ne'
    linear_combination -D*hv + hgc + hT + T*hu
  have hdc : IsCoprime D c := by
    have h := H.cop.symm
    rw [hgc] at h
    exact h.of_mul_right_right
  have huc := shiftCop huv hdc h2
  have hvc := shiftCop huv.symm hdc h1
  have htc := copDiff (hdc.mul_left huc) h1
  have hTc := copDiff (hdc.mul_left hvc) h2
  let b := t*T
  have hbc : IsCoprime b c := htc.mul_left hTc
  have hprod : B^2-D=(p-1)*(q-1)*b := by
    rw [H.factors,ht,hT]
    unfold b
    ring
  have hb : 0 < b :=
    pos_of_mul_pos_right (by rw [← hprod]; exact H.detpos) H.pos.le
  have hdiv : c ∣ D^2-b := by
    apply huc.symm.dvd_of_dvd_mul_right
    refine ⟨D+t,?_⟩
    unfold b
    linear_combination D*h1 + t*h2
  have hshift : B^2-D=g^2*(u*v*b) := by
    rw [hprod,hu,hv]
    ring
  refine ⟨g,c,b,Int.gcd_dvd_left _ _,Int.gcd_dvd_right _ _,htwo,hc,hb,
    hgc,hprod,hdiv,⟨u*v*b,hshift⟩,?_⟩
  have h : IsCoprime c (u*v*b) := ((huc.mul_left hvc).mul_left hbc).symm
  obtain ⟨i,j,hij⟩ := h.mul_left h
  refine ⟨i,j,?_⟩
  rw [hgc,hshift]
  linear_combination -(g^2)*hij

variable {g' c' b' : ℤ}

lemma Normal.square_dvd (U : Normal B D p q g c b) (V : Normal B D r s g' c' b') :
    g^2 ∣ g'^2 := by
  obtain ⟨i,j,h⟩ := V.bez
  rw [h]
  apply dvd_add
  · apply dvd_mul_of_dvd_right
    rw [U.gc,mul_pow]
    exact dvd_mul_right _ _
  · exact dvd_mul_of_dvd_right U.divD _

lemma Normal.same (U : Normal B D p q g c b) (V : Normal B D r s g' c' b') :
    g=g' ∧ c=c' := by
  have hu := U.g2
  have hv := V.g2
  have h : g^2=g'^2 := Int.dvd_antisymm (sq_nonneg g) (sq_nonneg g')
    (U.square_dvd V) (V.square_dvd U)
  have eg : g=g' := by
    apply mul_right_cancel₀ (show g+g' ≠ 0 by omega)
    linear_combination h
  refine ⟨eg,?_⟩
  apply mul_left_cancel₀ (show g ≠ 0 by omega)
  calc
    _ = B-D := U.gc.symm
    _ = g'*c' := V.gc
    _ = _ := by rw [eg]

/-- A decrease in product moves the endpoints strictly inwards. -/
structure Step (B D p q r s g k : ℤ) : Prop where
  order : p < r
  upper : s < q
  pos : 0 < k
  ge : g ≤ k
  product : B*k=p*q-r*s
  total : D*k=p+q-r-s
  cross : k*(q-1)<p^2

lemma comparePairs (H : Pair B D p q) (I : Pair B D r s)
    (U : Normal B D p q g c b) (V : Normal B D r s g c b')
    (ho : r*s<p*q) : ∃ k : ℤ, Step B D p q r s g k := by
  let k := (r+s)*(p*q)-(p+q)*(r*s)
  have hB : B*k=p*q-r*s := by
    unfold k
    linear_combination (r*s)*H.eqn - (p*q)*I.eqn
  have hD : D*k=p+q-r-s := by
    unfold k
    linear_combination (r+s)*H.eqn - (p+q)*I.eqn
  have hk : 0 < k :=
    pos_of_mul_pos_right (by rw [hB]; exact sub_pos.mpr ho) H.bpos.le
  have hdk : 0<D*k := mul_pos H.dpos hk
  have kg : g ≤ k := by
    apply Int.le_of_dvd hk
    have h := H.cop
    rw [U.gc] at h
    apply h.of_mul_left_left.dvd_of_dvd_mul_left
    rw [hD,show p+q-r-s=(p-1+(q-1))-(r-1+(s-1)) by ring]
    exact dvd_sub (dvd_add U.pdiv U.qdiv) (dvd_add V.pdiv V.qdiv)
  have inter : (r-p)*(q-r)=k*(D*r-B) := by
    linear_combination hB - r*hD
  have hpr : p < r := by
    have hr : 0<D*r-B := lt_of_lt_of_le (by have := I.lt; have := I.p3; omega) I.big
    have hpos := mul_pos hk hr
    by_contra! hle
    have hnn := mul_nonneg (sub_nonneg.mpr hle) (show 0≤q-r by have := H.lt; omega)
    linarith only [inter,hpos,hnn]
  have hsq : s < q := by omega
  have cp : (r-p)*(s-p)=k*(D*p-B) := by
    linear_combination hB - p*hD
  have hprod : 0 < p*r*s := mul_pos (mul_pos H.pp I.pp) I.qp
  have hbound : (r-p)*(s-p)<p^2 := by
    apply lt_of_mul_lt_mul_left _ H.qp.le
    have id : k=q*(p^2-(r-p)*(s-p))-p*r*s := by unfold k; ring
    linarith only [id,hk,hprod]
  refine ⟨k,hpr,hsq,hk,kg,hB,hD,?_⟩
  rw [cp] at hbound
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left H.big hk.le) hbound

/-- A spacing lemma for two complementary divisors of the same integer.
The normalized step controls the difference in the first divisors, while
the complementary divisors are congruent modulo c. -/
lemma divisorSpacing {x y u v z g c k : ℤ}
    (hx : 0<x) (hy : 0<y) (hu : 0<u) (hz : 0<z)
    (hg : 0<g) (hc : 0<c) (hkg : g≤k)
    (hxu : z=x*u) (hyv : z=y*v) (hxy : x-y=(g*c)*k)
    (hdiv : c ∣ v-u) :
    c*y<z ∧ x*y ≤ z*k^2 := by
  have hk := lt_of_lt_of_le hg hkg
  have diff : 0 < x-y := by rw [hxy]; positivity
  have hd : 0 < v-u := by
    apply pos_of_mul_pos_right _ hy.le
    rw [show y*(v-u)=(x-y)*u by linear_combination hxu - hyv]
    exact mul_pos diff hu
  have hcuv := Int.le_of_dvd hd hdiv
  constructor
  · rw [hyv,mul_comm c y]
    exact mul_lt_mul_of_pos_left (by omega) hy
  · apply le_of_mul_le_mul_left _ hc
    calc
      c*(x*y) ≤ (v-u)*(x*y) := mul_le_mul_of_nonneg_right hcuv (mul_pos hx hy).le
      _ = z*(x-y) := by linear_combination y*hxu - x*hyv
      _ = c*z*(g*k) := by rw [hxy]; ring
      _ ≤ c*z*k^2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hkg hk.le) (mul_pos hc hz).le
      _ = _ := by ring

/-- The gap in shifted products and an upper bound on the inner pair. -/
lemma separation {k : ℤ} (H : Pair B D p q) (I : Pair B D r s)
    (U : Normal B D p q g c b) (V : Normal B D r s g c b')
    (K : Step B D p q r s g k) :
    (B-D)*((r-1)*(s-1))<g*(B^2-D) ∧
    ((p-1)*(q-1))*((r-1)*(s-1)) < (p*q-r*s)^2 := by
  have hg : 0 < g := by have := U.g2; omega
  have df : (p-1)*(q-1)-(r-1)*(s-1)=(g*c)*k := by
    rw [← U.gc]
    linear_combination K.total - K.product
  have hd : c ∣ b'-b := by
    rw [show b'-b=(D^2-b)-(D^2-b') by ring]
    exact dvd_sub U.gres V.gres
  obtain ⟨hlo,hgt⟩ := divisorSpacing H.pos I.pos U.bpos H.detpos hg U.cpos
    K.ge U.fact V.fact df hd
  constructor
  · rw [U.gc,mul_assoc]
    exact mul_lt_mul_of_pos_left hlo hg
  · apply lt_of_le_of_lt hgt
    rw [← K.product,mul_pow]
    exact mul_lt_mul_of_pos_right (sub_lt_self _ H.dpos) (pow_pos K.pos 2)

/-- The outer pair cannot start at 3. -/
lemma outerPrime {k : ℤ} (H : Pair B D p q) (I : Pair B D r s)
    (hg : 2 ≤ g) (K : Step B D p q r s g k) : 5 ≤ p := by
  have hp := H.p3
  have he := H.evenP
  have hpr := K.order
  have hrs := I.lt
  have hsq := K.upper
  have hkg := K.ge
  by_contra! hlt
  have h3 : p=3 := by omega
  have hten : (2:ℤ)*5≤k*(q-1) :=
    mul_le_mul (by omega) (by omega) (by norm_num) (by omega)
  have h := K.cross
  rw [h3] at h
  linarith only [h,hten]

/-- Four successive integer lower bounds give a telescoping factor of two. -/
lemma fourShifts (hp : 5 ≤ p) (hpr : p<r) (hrs : r<s) (hsq : s<q) :
    (p*q)*(r*s) ≤ 2*((p-1)*(q-1))*((r-1)*(s-1)) := by
  have h1 : 4*p ≤ 5*(p-1) := by omega
  have h2 : 5*r ≤ 6*(r-1) := by omega
  have h3 : 6*s ≤ 7*(s-1) := by omega
  have h4 : 7*q ≤ 8*(q-1) := by omega
  have h12 := mul_le_mul h1 h2 (by omega) (by omega)
  have h34 := mul_le_mul h3 h4 (by omega) (by omega)
  have hpos : 0≤(6*s)*(7*q) := mul_nonneg (by omega) (by omega)
  have hpos' : 0≤(5*(p-1))*(6*(r-1)) := mul_nonneg (by omega) (by omega)
  have h := mul_le_mul h12 h34 hpos hpos'
  linarith only [h]

lemma gapInt (H : Pair B D p q) (I : Pair B D r s) (ho : r*s<p*q) :
    2*(r*s)<p*q := by
  obtain ⟨g,c,b,U⟩ := normalize H
  obtain ⟨g',c',b',V⟩ := normalize I
  obtain ⟨rfl,rfl⟩ := U.same V
  obtain ⟨k,K⟩ := comparePairs H I U V ho
  have hp5 := outerPrime H I U.g2 K
  have low := fourShifts hp5 K.order I.lt K.upper
  have high := (separation H I U V K).2
  by_contra! hclose
  have pos : 0<r*s := mul_pos I.pp I.qp
  have key := mul_nonneg (sub_nonneg.mpr hclose) (show 0≤2*(p*q)-r*s by omega)
  linarith only [key,low,high]

/-- The middle pair's smaller and larger shift would have incompatible bounds. -/
lemma noMiddle {v w k : ℤ} (hd : 0 < D) (hc : D < B-D) (hg : 2 ≤ g)
    (hk : g ≤ k) (hv : 4 ≤ v) (hw : v+D*g+2 < w)
    (hs : k*w < (v+1)^2) (he : w ≤ D*v-(B-D))
    (ho : (B-D)*(v*w)<g*(B^2-D)) : False := by
  have hg0 : 0<g := by omega
  have hc0 : 0<B-D := by omega
  have hv0 : 0<v := by omega
  have hdg : 2*D≤D*g := by
    have := mul_le_mul_of_nonneg_left hg hd.le
    linarith only [this]
  have hw0 : 0<w := by omega
  have hvw : g*(D*v) < v*w := by
    rw [show g*(D*v)=v*(D*g) by ring]
    exact mul_lt_mul_of_pos_left (by omega) hv0
  have top : (B-D)*(D*v) < B^2-D := by
    apply lt_of_mul_lt_mul_left _ hg0.le
    calc
      _ = (B-D)*(g*(D*v)) := by ring
      _ < (B-D)*(v*w) := mul_lt_mul_of_pos_left hvw hc0
      _ < _ := ho
  have aux : D*v-(B-D)<3*D := by
    apply lt_of_mul_lt_mul_left _ hc0.le
    have h := mul_lt_mul_of_pos_left hc hd
    linarith only [h,hd,top]
  have lo : D*(v-3)<B-D := by linarith only [aux]
  have hi : (B-D)*(v+2) < D*(D-1) := by
    have h := mul_lt_mul_of_pos_left
      (show 2*D+v+2<D*v-(B-D) by omega) hc0
    linarith only [h,top]
  have ht : (v+2)*(v-3)<D-1 := by
    apply lt_of_mul_lt_mul_left _ hd.le
    have h := mul_lt_mul_of_pos_right lo (show 0<v+2 by omega)
    linarith only [h,hi]
  have hs' : 4*D<(v+1)^2 := by
    have h := mul_le_mul_of_nonneg_right (show 2≤k by omega) hw0.le
    have h' : 2*D<w := by omega
    linarith only [h,h',hs]
  linarith only [ht,hs',sq_nonneg (v-4),hv]

lemma noThreeInt {u v : ℤ} (H : Pair B D p q) (I : Pair B D r s) (J : Pair B D u v)
    (hi : r*s<p*q) (hj : u*v<r*s) : False := by
  obtain ⟨g,c,b,U⟩ := normalize H
  obtain ⟨g',c',b',V⟩ := normalize I
  obtain ⟨g'',c'',b'',W⟩ := normalize J
  obtain ⟨rfl,rfl⟩ := U.same V
  obtain ⟨rfl,rfl⟩ := U.same W
  obtain ⟨t,L⟩ := comparePairs H I U V hi
  obtain ⟨k,K⟩ := comparePairs I J V W hj
  have upper := (separation H I U V L).1
  have hr5 := outerPrime I J V.g2 K
  have hc : D<B-D := by
    have less : 2*(r+s)<r*s := by nlinarith only [hr5,I.lt]
    have h : 2*D < B := by
      apply lt_of_mul_lt_mul_right _ (mul_pos I.pp I.qp).le
      linarith only [I.eqn,mul_lt_mul_of_pos_left less I.bpos]
    omega
  have gap : (r-1)+D*g+2<s-1 := by
    have h := mul_le_mul_of_nonneg_left K.ge I.dpos.le
    have hu := K.order
    have hv := J.lt
    have hsum := K.total
    omega
  apply noMiddle I.dpos hc V.g2 K.ge (show 4≤r-1 by omega) gap _ _ upper
  · rw [sub_add_cancel]
    exact K.cross
  · linarith only [I.big]

theorem productGap (B D p q r s : ℕ) (hb : 0 < B) (hd : 0 < D)
    (h1 : Rows B D p q) (h2 : Rows B D r s) (ho : p*q < r*s) :
    2*(p*q)<r*s := by
  have result := gapInt (toPair hb hd h2) (toPair hb hd h1)
    (show (p:ℤ)*q < (r:ℤ)*s by exact_mod_cast ho)
  exact_mod_cast result

theorem twoProducts (B D p q r s u v : ℕ) (hb : 0 < B) (hd : 0 < D)
    (h1 : Rows B D p q) (h2 : Rows B D r s) (h3 : Rows B D u v)
    (hlo : p*q < r*s) (hhi : r*s < u*v) : False := by
  exact noThreeInt (toPair hb hd h3) (toPair hb hd h2) (toPair hb hd h1)
    (by exact_mod_cast hhi) (by exact_mod_cast hlo)

end PairClosure

/- AGOH-CHECK -/
theorem _root_.AgohLock.locked_ProductGap : _root_.AgohLock.ProductGap :=
  @_root_.PairClosure.productGap
#print axioms _root_.AgohLock.locked_ProductGap
theorem _root_.AgohLock.locked_TwoPossibleProducts : _root_.AgohLock.TwoPossibleProducts :=
  @_root_.PairClosure.twoProducts
#print axioms _root_.AgohLock.locked_TwoPossibleProducts
