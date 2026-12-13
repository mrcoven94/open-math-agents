import OMAStatements.S_mo_287038
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp

/- The first terms of the point-count congruence and bounds on the two degrees. -/
namespace OMA.Obstruction

open Finset

def den (q : ℤ) (n : ℕ) := ∏ i ∈ range n, (1 - q^(i+1))
def num (q : ℤ) (r k : ℕ) :=
  ∏ i ∈ range k, ((1 - q^(r+i+1)) * (1 + q^(r+i)))

variable {q : ℤ} {d r k a b : ℕ}

lemma reducePow {x y : ℤ} (h : x ≡ y [ZMOD q^b]) (hd : d ≤ b) :
    x ≡ y [ZMOD q^d] := h.of_dvd (pow_dvd_pow q hd)

lemma low {i : ℕ} (h : d ≤ i) : q^i ≡ 0 [ZMOD q^d] :=
  Int.modEq_zero_iff_dvd.mpr (pow_dvd_pow q h)

lemma minus {i : ℕ} (h : d ≤ i) : 1 - q^i ≡ 1 [ZMOD q^d] := by
  simpa only [sub_zero] using (Int.ModEq.refl 1).sub (low (q := q) h)

lemma plus {i : ℕ} (h : d ≤ i) : 1 + q^i ≡ 1 [ZMOD q^d] := by
  simpa only [add_zero] using (Int.ModEq.refl 1).add (low (q := q) h)

lemma den_low (h : d ≤ a+1) (ha : a ≤ b) : den q b ≡ den q a [ZMOD q^d] := by
  induction b, ha using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    unfold den at *
    rw [prod_range_succ]
    simpa using ih.mul (minus (q := q) (i := b+1) (by omega))

lemma cancel_den {x y : ℤ} (h : den q a * x ≡ den q a * y [ZMOD q^d]) :
    x ≡ y [ZMOD q^d] := by
  have H : den q a ≡ 1 [ZMOD q] := by
    simpa [den] using den_low (q := q) (a := 0) (b := a) (d := 1) le_rfl (Nat.zero_le _)
  obtain ⟨z,hz⟩ := H.dvd
  have hc : IsCoprime q (den q a) := ⟨z,1,by linarith⟩
  apply Int.modEq_iff_dvd.mpr
  apply (hc.pow_left (m := d)).dvd_of_dvd_mul_left
  rw [mul_sub]
  exact h.dvd

lemma num_low (h : d ≤ r) : num q r k ≡ 1 [ZMOD q^d] := by
  induction k with
  | zero => simp [num]
  | succ k ih =>
    unfold num at *
    rw [prod_range_succ]
    simpa using ih.mul ((minus (i := r+k+1) (q := q) (by omega : d ≤ _)).mul
      (plus (i := r+k) (by omega : d ≤ _)))

lemma num_top (hk : 0 < k) : num q r k ≡ 1 + q^r [ZMOD q^(r+1)] := by
  cases k with
  | zero => omega
  | succ k =>
    have e : num q r (k+1) = num q (r+1) k * ((1-q^(r+1))*(1+q^r)) := by
      unfold num
      rw [prod_range_succ']
      simp only [add_zero]
      congr 1
      apply prod_congr rfl
      intro i _
      rw [show r + (i + 1) = r + 1 + i by omega]
    rw [e]
    simpa using (num_low (q := q) (k := k) (r := r+1) le_rfl).mul
      ((minus le_rfl).mul (Int.ModEq.refl (1+q^r)))

lemma sep (hq : 2 < q) {x y : ℤ} (h : x < y) (h' : y - x ≤ 2)
    (he : 1 + q^d*x ≡ 1 + q^d*y [ZMOD q^(d+1)]) : False := by
  rw [pow_succ] at he
  have h₁ := Int.ModEq.mul_left_cancel' (pow_ne_zero d (by omega : q ≠ 0))
    ((Int.ModEq.refl _).add_left_cancel he)
  have := Int.le_of_dvd (by omega : 0 < y-x) h₁.dvd
  omega


lemma num_pair (hd : d ≤ 2*r) :
    (1-q^r) * num q r k ≡ 1-q^(r+k) [ZMOD q^d] := by
  induction k with
  | zero => simp [num]
  | succ k ih =>
    unfold num at *
    rw [prod_range_succ, ← mul_assoc]
    refine (ih.mul (Int.ModEq.refl _)).trans ?_
    rw [← add_assoc r k 1, show (1-q^(r+k))*((1-q^(r+k+1))*(1+q^(r+k))) =
      (1-q^(2*(r+k)))*(1-q^(r+k+1)) by rw [mul_comm 2, pow_mul]; ring]
    simpa using (minus (q := q) (show d ≤ 2*(r+k) by omega)).mul (Int.ModEq.refl (1-q^(r+k+1)))

lemma den_succ (q : ℤ) (a : ℕ) : den q (a+1) = den q a * (1-q^(a+1)) := by
  simp only [den, prod_range_succ]

lemma compare (hq : 2 < q) (hk : 2 ≤ k) (ha : a ≤ b)
    (he : den q a * num q r k ≡ den q k [ZMOD q^b])
    (hu : 4*k*r+k*k ≤ 2*a*b+k) :
    k < a ∧ r = k+1 := by
  have aux (hr : r < b) (h1 : r ≤ a) (h2 : r ≤ k) : False := by
    have H := (reducePow he hr).trans (den_low (a := r) le_rfl h2)
    have e := ((den_low (a := r) le_rfl h1).mul (num_top (q := q) (r := r) (k := k)
      (by omega))).symm.trans H
    rw [← mul_one (den q r)] at e
    have f : 1 + q^r ≡ 1 [ZMOD q^(r+1)] := by
      apply cancel_den (a := r)
      simpa using e
    apply sep (d := r) hq (x := 0) (y := 1) (by decide) (by decide)
    simpa using f.symm
  by_cases hka : a ≤ k
  · have hr : r < b := by
      by_contra! hh
      have hp := Nat.mul_le_mul hka hh
      nlinarith
    by_cases h : r ≤ a
    · exact (aux hr h (by omega)).elim
    have hak : a < k := by
      by_contra! h'
      have : a = k := by omega
      subst a
      have f : 1 + q^r ≡ 1 [ZMOD q^(r+1)] := by
        apply cancel_den (a := k)
        have H := ((Int.ModEq.refl _).mul (num_top (q := q) (r := r) (k := k) (by omega))).symm.trans (reducePow he hr)
        simpa using H
      apply sep (d := r) hq (x := 0) (y := 1) (by decide) (by decide)
      simpa using f.symm
    by_cases hr' : a+1 < b
    · have HH := (reducePow he (show a+2 ≤ b by omega)).trans (den_low (a := a+1) le_rfl hak)
      rw [den_succ] at HH
      have e := cancel_den HH
      rcases (show a+1 ≤ r by omega).eq_or_lt with h1|h1
      · subst r
        exfalso
        apply sep (d := a+1) hq (x := -1) (y := 1) (by decide) (by decide)
        simpa only [mul_neg_one, mul_one, sub_eq_add_neg] using
          e.symm.trans (num_top (by omega))
      · exfalso
        apply sep (d := a+1) hq (x := -1) (y := 0) (by decide) (by decide)
        simpa only [mul_neg_one, mul_zero, add_zero, sub_eq_add_neg] using
          e.symm.trans (num_low h1)
    · omega
  · have hlt : k < a := by omega
    refine ⟨hlt, ?_⟩
    have hr : k < r := by
      by_contra! hh
      exact aux (by omega) (by omega) hh
    by_contra hn
    have hb : k+1 < b := by
      by_contra! hh
      have h1 : a = k+1 := by omega
      have h2 : b = k+1 := by omega
      rw [h1,h2] at hu
      nlinarith
    have H := ((den_low (a := k+1) le_rfl hlt).mul
      (num_low (q := q) (k := k) (by omega : k+2 ≤ r))).symm.trans (reducePow he hb)
    rw [den_succ, mul_one] at H
    have e : 1 - q^(k+1) ≡ 1 [ZMOD q^(k+2)] := by
      apply cancel_den (a := k)
      simpa using H
    exfalso
    apply sep (d := k+1) hq (x := -1) (y := 0) (by decide) (by decide)
    simpa only [mul_neg_one, mul_zero, add_zero, sub_eq_add_neg] using e


theorem impossible (hq : 2 < q) (hk : 2 ≤ k) (ha : a ≤ b) (hn : Even (a+b))
    (he : den q a * num q r k ≡ den q k [ZMOD q^b])
    (hu : 4*k*r+k*k ≤ 2*a*b+k)
    (hl : 2*a*b+k ≤ 4*k*r+k*k+2) : False := by
  obtain ⟨hka, rfl⟩ := compare hq hk ha he hu
  have step {d : ℕ} (hd : d ≤ b) (hd' : d ≤ 2*(k+1)) {u : ℤ}
      (hh : den q a ≡ den q (k+1)*u [ZMOD q^d]) :
      (1 - q^(k+1+k))*u ≡ 1 [ZMOD q^d] := by
    rw [den_succ] at hh
    have H := (hh.mul (Int.ModEq.refl _)).symm.trans (reducePow he hd)
    rw [show den q k * (1-q^(k+1))*u*num q (k+1) k =
      den q k * ((1-q^(k+1))*num q (k+1) k*u) by ring] at H
    apply ((num_pair hd').mul (Int.ModEq.refl u)).symm.trans
    apply cancel_den (a := k)
    simpa using H
  obtain ⟨n,hn⟩ := hn
  rcases (show k+1 ≤ a from hka).eq_or_lt with h|h
  · subst a
    have hb : k+1+k < b := by
      by_contra! hh
      by_cases h4 : 4 ≤ k
      · nlinarith
      rcases (show k = 2 ∨ k = 3 by omega) with h|h <;> subst k <;> omega
    have H := step hb (by omega) (u := 1) (by simp)
    apply sep (d := k+1+k) hq (x := -1) (y := 0) (by decide) (by decide)
    simpa only [mul_neg_one, mul_zero, add_zero, sub_eq_add_neg, mul_one] using H
  · have hb : k+2 < b := by
      by_contra! hh
      have h1 : a = k+2 := by omega
      have h2 : b = k+2 := by omega
      rw [h1,h2] at hu hl
      by_cases h3 : 3 ≤ k
      · nlinarith
      have : k = 2 := by omega
      subst k
      omega
    have hh := den_low (q := q) (a := k+2) le_rfl (show k+2 ≤ a by omega)
    rw [den_succ] at hh
    have H := step hb (by omega) hh
    have e := ((minus (q := q) (show k+3 ≤ k+1+k by omega)).mul
      (Int.ModEq.refl _)).symm.trans H
    apply sep (d := k+2) hq (x := -1) (y := 0) (by decide) (by decide)
    simpa only [mul_neg_one, mul_zero, add_zero, sub_eq_add_neg, one_mul] using e

end OMA.Obstruction

namespace OMA.Obstruction
open Finset

variable {q x y : ℤ} {d e c f r k a b : ℕ}

def gnum (q : ℤ) (b a : ℕ) := ∏ i ∈ range a, (1-q^(b+i+1))

def Size (q x : ℤ) (d c : ℕ) : Prop :=
  q^d ≤ 2^c * x^2 ∧ x^2 ≤ 2^c * q^d

lemma Size.mul (hq : 2 < q) (hx : Size q x d c) (hy : Size q y e f) :
    Size q (x*y) (d+e) (c+f) := by
  have : 0 < q := by omega
  unfold Size
  rw [pow_add, pow_add, mul_pow]
  constructor
  · rw [mul_mul_mul_comm]
    exact mul_le_mul hx.1 hy.1 (by positivity) (by positivity)
  · rw [mul_mul_mul_comm]
    exact mul_le_mul hx.2 hy.2 (by positivity) (by positivity)

lemma Size.le (hq : 2 < q) (hx : Size q x d c) (hy : Size q y e f)
    (h : x^2 ≤ y^2) (hbig : 2^(c+f) < q) : d ≤ e := by
  have hq' : 1 ≤ q := by omega
  by_contra! hd
  have H := hx.1.trans (mul_le_mul_of_nonneg_left (h.trans hy.2) (by positivity))
  rw [← mul_assoc, ← pow_add] at H
  have h' := pow_le_pow_right₀ hq' hd
  rw [pow_succ, mul_comm] at h'
  exact (mul_lt_mul_of_pos_right hbig (by positivity : 0 < q^e)).not_ge (h'.trans H)

lemma sz_sub (hq : 2 < q) (i : ℕ) : Size q (1-q^(i+1)) (2*(i+1)) 2 := by
  have := le_self_pow₀ (by omega : 1 ≤ q) (show i+1 ≠ 0 by omega)
  unfold Size
  rw [mul_comm 2 (i+1), pow_mul]
  constructor <;> nlinarith

lemma sz_add (hq : 2 < q) (i : ℕ) : Size q (1+q^i) (2*i) 2 := by
  have := one_le_pow₀ (by omega : 1 ≤ q) (n := i)
  unfold Size
  rw [mul_comm 2 i, pow_mul]
  constructor <;> nlinarith

lemma sz_num (hq : 2 < q) : Size q (num q r k) (4*k*r+2*k*k) (4*k) := by
  induction k with
  | zero => simp [num, Size]
  | succ k ih =>
    unfold num at *
    rw [prod_range_succ]
    convert ih.mul hq ((sz_sub hq (r+k)).mul hq (sz_add hq (r+k))) using 1 <;> ring

lemma sz_gnum (hq : 2 < q) : Size q (gnum q b a) (2*a*b+a*a+a) (2*a) := by
  induction a with
  | zero => simp [gnum, Size]
  | succ a ih =>
    unfold gnum at *
    rw [prod_range_succ]
    convert ih.mul hq (sz_sub hq (b+a)) using 1 <;> ring

lemma sz_den (hq : 2 < q) : Size q (den q a) (a*a+a) (2*a) := by
  simpa [den,gnum] using sz_gnum (a := a) (b := 0) hq

lemma gnum_low : gnum q b a ≡ 1 [ZMOD q^b] := by
  induction a with
  | zero => simp [gnum]
  | succ a ih =>
    unfold gnum at *
    rw [prod_range_succ]
    simpa using ih.mul (minus (q := q) (show b ≤ b+a+1 by omega))

theorem count_obstruction (hq : 2 < q) (hk : 2 ≤ k) (ha : a ≤ b) (hn : Even (a+b))
    (hbig : 2^(6*k+4*a+2) < q)
    (ho : x * den q k = num q r k) (hg : y * den q a = gnum q b a)
    (hx : 0 ≤ x) (hu : x ≤ y) (hl : y ≤ 2*q*x) (hc : x ≡ y [ZMOD q^b]) : False := by
  have H := (sz_den (a := a) hq).mul hq (sz_num (r := r) (k := k) hq)
  have G := (sz_den (a := k) hq).mul hq (sz_gnum (a := a) (b := b) hq)
  have H' : Size q (2*q) 2 2 := by
    simp only [Size, mul_pow]
    constructor <;> nlinarith [sq_nonneg q]
  apply impossible (r := r) hq hk ha hn
  · rw [← ho, show den q a * (x * den q k) = den q k * (x * den q a) by ring]
    apply ((hc.mul_right _).mul_left _).trans
    rw [hg]
    simpa using (gnum_low (a := a) (b := b) (q := q)).mul_left (den q k)
  · have U := H.le hq G (by
      rw [← ho, ← hg, show den q a * (x * den q k) = (den q k * den q a) * x by ring,
        show den q k * (y * den q a) = (den q k * den q a) * y by ring, mul_pow (den q k * den q a), mul_pow (den q k * den q a)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hu 2) (sq_nonneg _))
      (lt_of_le_of_lt (pow_le_pow_right₀ (by decide) (by omega)) hbig)
    nlinarith
  · have U := G.le hq (H'.mul hq H) (by
      rw [← ho, ← hg, show 2*q*(den q a * (x * den q k)) = (den q k * den q a) * (2*q*x) by ring,
        show den q k * (y * den q a) = (den q k * den q a) * y by ring, mul_pow (den q k * den q a), mul_pow (den q k * den q a)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx.trans hu) hl 2) (sq_nonneg _))
      (lt_of_le_of_lt (pow_le_pow_right₀ (by decide) (by omega)) hbig)
    nlinarith

end OMA.Obstruction

/- Numerical consequences of counting flags in the complement of a section. -/
namespace OMA.Obstruction

variable {q x y u v : ℤ} {a b k r : ℕ}

lemma flags (hq : 2 < q) (ha : 2 ≤ a) (hb : a ≤ b)
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hv : u ≤ v)
    (h1 : (y-x)*(q^a-1) = u*q^b*(q-1))
    (h2 : y*(q^a-1) = v*(q^(b+1)-1)) :
    x ≤ y ∧ y ≤ 2*q*x ∧ x ≡ y [ZMOD q^b] := by
  have hq' : 1 ≤ q := by omega
  have hqa := le_self_pow₀ hq' (show a ≠ 0 by omega)
  have hqb := le_self_pow₀ hq' (show b ≠ 0 by omega)
  have h0 : 0 < q^a-1 := by omega
  have h3 : 0 ≤ u*q^b*(q-1) := mul_nonneg (mul_nonneg hu (by omega)) (by omega)
  have hxy : x ≤ y := by
    have := nonneg_of_mul_nonneg_left (h1.symm ▸ h3 : 0 ≤ (y-x)*(q^a-1)) h0
    omega
  refine ⟨hxy,?_,?_⟩
  · have ineq : (y-x)*(q^(b+1)-1) ≤ y*(q^b*(q-1)) := by
      apply le_of_mul_le_mul_right _ h0
      calc
        _ = (y-x)*(q^a-1)*(q^(b+1)-1) := by ring
        _ = u*(q^b*(q-1)*(q^(b+1)-1)) := by rw [h1]; ring
        _ ≤ v*(q^b*(q-1)*(q^(b+1)-1)) := by
          apply mul_le_mul_of_nonneg_right hv
          rw [pow_succ]
          exact mul_nonneg (mul_nonneg (by omega) (by omega)) (by nlinarith)
        _ = y*(q^b*(q-1))*(q^a-1) := by
          rw [show y*(q^b*(q-1))*(q^a-1) = y*(q^a-1)*(q^b*(q-1)) by ring,h2]; ring
    rw [pow_succ] at ineq
    apply le_of_mul_le_mul_right _ (show 0 < q^b by omega)
    have : 0 ≤ y := hx.trans hxy
    linarith [mul_nonneg this (show 0 ≤ q^b-2 by omega)]
  · have co : IsCoprime q (q^a-1) := by
      obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a by omega)
      refine ⟨q^i,-1,?_⟩
      rw [hi,pow_add,pow_one]; ring
    apply Int.modEq_iff_dvd.mpr
    apply (co.pow_left (m := b)).dvd_of_dvd_mul_right
    rw [h1]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem flag_obstruction (hq : 2 < q) (hk : 2 ≤ k) (ha : 2 ≤ a) (hb : a ≤ b)
    (hn : Even (a+b)) (hbig : 2^(6*k+4*a+2) < q)
    (ho : x * den q k = num q r k) (hg : y * den q a = gnum q b a)
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hv : u ≤ v)
    (h1 : (y-x)*(q^a-1) = u*q^b*(q-1))
    (h2 : y*(q^a-1) = v*(q^(b+1)-1)) : False := by
  obtain ⟨hxy,hl,hc⟩ := flags hq ha hb hx hu hv h1 h2
  exact count_obstruction hq hk hb hn hbig ho hg hx hxy hl hc

end OMA.Obstruction

/- Projective scaling, finite principal-open covers, and reconstruction by minors. -/
namespace OMA.Obstruction

open S_mo_287038 MvPolynomial Matrix

section Maps

variable {ι κ : Type} {A : Set (ι → ℂ)} {f : A → (κ → ℂ)}

lemma scale_eval {p : MvPolynomial ι ℂ} {d : ℕ} (h : p.IsHomogeneous d)
    (x : ι → ℂ) (a : ℂ) : eval (a • x) p = a^d * eval x p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← h.degree_eq_sum_deg_support hm]
  ring

lemma sp_symm {x y : ι → ℂ} (h : SamePoint x y) : SamePoint y x := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨a⁻¹, inv_ne_zero ha, (inv_smul_smul₀ ha y).symm⟩

lemma sp_trans {x y z : ι → ℂ} (h : SamePoint x y) (g : SamePoint y z) : SamePoint x z := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := g
  exact ⟨a*b,mul_ne_zero ha hb,(mul_smul a b z).symm⟩

lemma regular_respects (h : IsRegular A f) (x y : A) (hs : SamePoint x.val y.val) :
    SamePoint (f x) (f y) := by
  obtain ⟨d,e,Q,P,hQ,hP,hq,hp⟩ := h y
  obtain ⟨a,ha,hxy⟩ := hs
  refine sp_trans (hp x ?_) (sp_trans ?_ (sp_symm (hp y hq)))
  · rw [hxy,scale_eval hQ]
    exact mul_ne_zero (pow_ne_zero e ha) hq
  · refine ⟨a^d,pow_ne_zero _ ha,?_⟩
    funext j
    exact hxy.symm ▸ scale_eval (hP j) y.val a

lemma finite_charts [Finite ι] (h : IsRegular A f) :
    ∃ (t : Finset (MvPolynomial ι ℂ)) (P : ↥t → κ → MvPolynomial ι ℂ),
      (∀ x : A, ∃ i : ↥t, eval x.val i.val ≠ 0) ∧
      ∀ (i : ↥t) (x : A), eval x.val i.val ≠ 0 →
        SamePoint (f x) (fun j => eval x.val (P i j)) := by
  classical
  choose d e Q P hQ hP hq hp using h
  let R := MvPolynomial ι ℂ
  obtain ⟨t,ht,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := R)
    (Set.range Q)).mp (IsNoetherian.noetherian _)
  choose u hu using (fun i : ↥t => show ∃ x, Q x = i.val from ht i.property)
  refine ⟨t, fun i => P (u i), ?_, ?_⟩
  · intro x
    by_contra! hh
    have sub : Submodule.span R (Set.range Q) ≤ RingHom.ker (eval x.val) := by
      rw [he,Submodule.span_le]
      exact fun p hpt => RingHom.mem_ker.mpr (hh ⟨p,hpt⟩)
    exact hq x (RingHom.mem_ker.mp (sub (Submodule.subset_span (Set.mem_range_self x))))
  · intro i x hx
    apply hp
    rwa [hu i]

end Maps

section Frames

variable {F : Type} [Field F] {m k : ℕ}

abbrev Frame (F : Type) (m k : ℕ) := Matrix (Rows m) (Fin k) F
abbrev Pl (F : Type) (m k : ℕ) := Coordinates m k → F

noncomputable def pl (X : Frame F m k) : Pl F m k :=
  fun i => (X.submatrix i id).det

noncomputable def rebuild (z : Pl F m k) (i : Coordinates m k) : Frame F m k :=
  Matrix.of fun r j =>
    if h : Function.Injective (Function.update (⇑i) j r) then
      z ⟨_,h⟩ else 0

lemma pl_mul (X : Frame F m k) (A : Matrix (Fin k) (Fin k) F) :
    pl (X * A) = A.det • pl X := by
  funext i
  simp only [pl, submatrix_mul X A i id id Function.bijective_id, submatrix_id_id,
    det_mul, Pi.smul_apply, smul_eq_mul, mul_comm]

lemma rebuild_pl (X : Frame F m k) (i : Coordinates m k) :
    rebuild (pl X) i = X * (X.submatrix i id).adjugate := by
  ext r j
  let A := X.submatrix i id
  have h : (X * A.adjugate) r j = (A.updateRow j (X r)).det := by
    rw [← det_transpose, ← updateCol_transpose, ← cramer_apply, cramer_eq_adjugate_mulVec,
      ← adjugate_transpose]
    simp only [mul_apply, mulVec, dotProduct, transpose_apply, mul_comm]
  have he : A.updateRow j (X r) = X.submatrix (Function.update (⇑i) j r) id := by
    ext u v
    simp [A,updateRow_apply,Function.update_apply]
    split <;> rfl
  rw [h,he]
  simp only [rebuild, of_apply]
  split
  · rfl
  · rename_i hn
    unfold Function.Injective at hn
    push Not at hn
    obtain ⟨u,v,hu,hv⟩ := hn
    symm
    apply det_zero_of_row_eq hv
    funext l
    simp only [submatrix_apply, hu]

end Frames
end OMA.Obstruction

/- The quaternionic descent operator and the parity of an invariant hyperplane. -/
namespace OMA.Obstruction
open S_mo_287038
variable {m k : ℕ}

lemma flip_twice (j : Coordinates m k) :
    (j.trans (swapRows m).toEmbedding).trans (swapRows m).toEmbedding = j := by
  ext i <;> simp [swapRows]

lemma desc_twice (z : S_mo_287038.Vector m k) :
    descend (descend z) = ((-1 : ℂ)^k) • z := by
  funext j
  unfold descend
  rw [flip_twice, star_mul,star_star, mul_comm (z j), ← mul_assoc, Pi.smul_apply,smul_eq_mul]
  congr 1
  rw [star_prod, ← Finset.prod_mul_distrib]
  have h (i : Fin k) : (if (j i).2 then (1 : ℂ) else -1) *
      star (if (j.trans (swapRows m).toEmbedding i).2 then (1 : ℂ) else -1) = -1 := by
    cases he : (j i).2 <;> simp [swapRows,he]
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma desc_smul (z : S_mo_287038.Vector m k) (c : ℂ) :
    descend (c • z) = star c • descend z := by
  ext j : 1
  simp only [descend,Pi.smul_apply,smul_eq_mul,star_mul]
  ring

lemma desc_sub (z y : S_mo_287038.Vector m k) :
    descend (z-y) = descend z - descend y := by
  funext j
  simp [descend, mul_sub]

lemma even_target (L : S_mo_287038.Vector m k →ₗ[ℂ] ℂ)
    (hL : ∀ z, L (descend z) = 0 ↔ L z = 0)
    (z : S_mo_287038.Vector m k) (hz : L z ≠ 0) : Even k := by
  by_contra hn
  have ho : Odd k := Nat.not_even_iff_odd.mp hn
  let c := L (descend z) / L z
  have h : L (descend z - c • z) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hz,sub_self]
  have h' := (hL _).mpr h
  rw [desc_sub,desc_twice,desc_smul,ho.neg_one_pow,map_sub,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul] at h'
  have he : L (descend z) = c * L z := (div_mul_cancel₀ _ hz).symm
  rw [he,← mul_assoc,← sub_mul] at h'
  have hneg := sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right hz)
  have hc : star c * c = (Complex.normSq c : ℂ) := Complex.normSq_eq_conj_mul_self.symm
  rw [hc] at hneg
  have hreal : (-1 : ℝ) = Complex.normSq c := by
    exact_mod_cast hneg
  linarith [Complex.normSq_nonneg c]
end OMA.Obstruction

/- An ultraproduct of countably infinite algebraically closed fields. -/
namespace OMA.Obstruction
open Filter Cardinal Polynomial
noncomputable section
abbrev U := (hyperfilter ℕ).toFilter

variable (K : ℕ → Type) [∀ i, Field (K i)]

def van : Ideal (∀ i, K i) where
  carrier := {x | ∀ᶠ i in U, x i = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro x y hx hy
    exact (Eventually.and hx hy).mono fun i ⟨h,g⟩ => by simp [h,g]
  smul_mem' := by
    intro x y hy
    exact Eventually.mono hy fun i h => by simp [h]

abbrev residue := (∀ i, K i) ⧸ van K
abbrev quo := Ideal.Quotient.mk (van K)

lemma quo_eq (x y : ∀ i, K i) : quo K x = quo K y ↔ ∀ᶠ i in U, x i = y i := by
  rw [Ideal.Quotient.eq]
  change (∀ᶠ i in U, x i - y i = 0) ↔ _
  simp only [sub_eq_zero]

lemma quo_zero (x : ∀ i, K i) : quo K x = 0 ↔ ∀ᶠ i in U, x i = 0 :=
  Ideal.Quotient.eq_zero_iff_mem

instance maximalVan : (van K).IsMaximal := by
  apply Ideal.Quotient.maximal_of_isField
  refine ⟨⟨quo K 1,0,?_⟩,mul_comm,?_⟩
  · rw [Ne,quo_zero]
    intro h
    obtain ⟨i,hi⟩ := h.exists
    exact one_ne_zero hi
  intro a ha
  obtain ⟨x,rfl⟩ := (Ideal.Quotient.mk_surjective (I := van K)) a
  have H : ∀ᶠ i in U, x i ≠ 0 := Ultrafilter.eventually_not.mpr
    (mt (quo_zero K x).mpr ha)
  refine ⟨quo K (fun i => (x i)⁻¹),?_⟩
  rw [← map_mul, ← map_one (quo K), quo_eq]
  exact H.mono fun i hi => mul_inv_cancel₀ hi

instance residueField : Field (residue K) := Ideal.Quotient.field _

lemma algClosedRes [∀ i, IsAlgClosed (K i)] : IsAlgClosed (residue K) := by
  apply IsAlgClosed.of_exists_root
  intro P _ hp
  obtain ⟨p,rfl⟩ := Polynomial.map_surjective (quo K) Ideal.Quotient.mk_surjective P
  let d := (p.map (quo K)).natDegree
  have hd : 0 < d := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp)
  have hne : (p.map (quo K)).coeff d ≠ 0 := leadingCoeff_ne_zero.mpr hp.ne_zero
  rw [coeff_map] at hne
  have H : ∀ᶠ i in U, (p.coeff d) i ≠ 0 := Ultrafilter.eventually_not.mpr
    (mt (quo_zero K _).mpr hne)
  let E (i : ℕ) := Pi.evalRingHom K i
  have he (i : ℕ) (hi : p.coeff d i ≠ 0) : ∃ y : K i, (p.map (E i)).eval y = 0 := by
    apply IsAlgClosed.exists_root
    apply ne_of_gt
    apply natDegree_pos_iff_degree_pos.mp
    apply hd.trans_le
    apply le_natDegree_of_ne_zero
    rw [coeff_map]
    exact hi
  classical
  let x (i : ℕ) := if h : p.coeff d i ≠ 0 then (he i h).choose else 0
  refine ⟨quo K x,?_⟩
  rw [eval_map_apply, quo_zero]
  filter_upwards [H] with i hi
  change E i (p.eval x) = 0
  rw [← eval_map_apply]
  change (p.map (E i)).eval (x i) = 0
  simp only [x,dif_pos hi]
  exact (he i hi).choose_spec

lemma sizeRes [∀ i, Infinite (K i)] [∀ i, Countable (K i)] : #(residue K) = 𝔠 := by
  have card : #(ℕ → ℕ) = 𝔠 := by simp [aleph0_power_aleph0]
  rw [← card]
  apply le_antisymm
  · apply (mk_le_of_surjective (Ideal.Quotient.mk_surjective (I := van K))).trans
    let f (i : ℕ) : K i ↪ ℕ := ⟨_,(exists_injective_nat (K i)).choose_spec⟩
    apply mk_le_of_injective (f := fun (x : ∀ i, K i) i => f i (x i))
    intro x y h
    exact funext fun i => (f i).injective (congrFun h i)
  · have emb (i : ℕ) : Nonempty ((Fin i → ℕ) ↪ K i) := by
      let g : (Fin i → ℕ) ↪ ℕ := ⟨_,(exists_injective_nat (Fin i → ℕ)).choose_spec⟩
      exact ⟨g.trans (Infinite.natEmbedding _)⟩
    let f (i : ℕ) := (emb i).some
    apply mk_le_of_injective (f := fun x : ℕ → ℕ => quo K (fun i => f i (fun j => x j)))
    intro x y h
    rw [quo_eq] at h
    funext j
    obtain ⟨i,hi,hij⟩ := (h.and ((eventually_gt_atTop j).filter_mono Nat.hyperfilter_le_atTop)).exists
    exact congrFun ((f i).injective hi) ⟨j,hij⟩
end
end OMA.Obstruction

/- Specialization of any finite set of complex coefficients to finite fields. -/
namespace OMA.Obstruction
open Cardinal Filter
noncomputable section

def prime (i : ℕ) := (Nat.exists_infinite_primes (i+1)).choose
instance primeFact (i : ℕ) : Fact (prime i).Prime :=
  ⟨(Nat.exists_infinite_primes (i+1)).choose_spec.2⟩

abbrev Kp (i : ℕ) := AlgebraicClosure (ZMod (prime i))

instance primeCount (i : ℕ) : Countable (Kp i) := by
  apply mk_le_aleph0_iff.mp
  exact (Algebra.IsAlgebraic.cardinalMk_le_max (ZMod (prime i)) (Kp i)).trans
    (max_le (lt_aleph0_of_finite _).le le_rfl)

instance primeChar : CharZero (residue Kp) where
  cast_injective m n h := by
    have h' : quo Kp m = quo Kp n := by simpa using h
    have H := (quo_eq Kp _ _).mp h'
    obtain ⟨i,hi,hj⟩ := (H.and ((eventually_ge_atTop (max m n)).filter_mono
      Nat.hyperfilter_le_atTop)).exists
    have hp : i+1 ≤ prime i := (Nat.exists_infinite_primes (i+1)).choose_spec.1
    have hmn : (m : ZMod (prime i)) = n := by
      apply (algebraMap (ZMod (prime i)) (Kp i)).injective
      rw [map_natCast,map_natCast]
      exact hi
    simpa only [ZMod.val_natCast_of_lt (show m < prime i by omega),
      ZMod.val_natCast_of_lt (show n < prime i by omega)] using congrArg ZMod.val hmn

lemma complexRes : Nonempty (residue Kp ≃+* ℂ) := by
  let := algClosedRes Kp
  apply IsAlgClosed.ringEquiv_of_equiv_of_charZero
  · rw [sizeRes]; exact aleph0_lt_continuum
  · apply Cardinal.eq.mp
    rw [sizeRes, mk_complex]
end

structure Reduction where
  F : ℕ → Type
  field : ∀ i, Field (F i)
  finite : ∀ i, Finite (F i)
  large : ∀ i, i < Nat.card (F i)
  lim : (∀ i, F i) →+* ℂ
  test : ∀ x, lim x = 0 ↔ ∀ᶠ i in U, x i = 0

instance (D : Reduction) (i : ℕ) : Field (D.F i) := D.field i
instance (D : Reduction) (i : ℕ) : Finite (D.F i) := D.finite i

lemma reduction (s : Set ℂ) (hs : s.Finite) : ∃ D : Reduction, s ⊆ Set.range D.lim := by
  classical
  obtain ⟨e⟩ := complexRes
  let θ : (∀ i, Kp i) →+* ℂ := e.toRingHom.comp (quo Kp)
  have ht : Function.Surjective θ := e.surjective.comp Ideal.Quotient.mk_surjective
  choose f hf using ht
  let S i := (fun z => f z i) '' s
  let B i := IntermediateField.adjoin (ZMod (prime i)) (S i)
  have fin (i : ℕ) : Finite (B i) := by
    have : Finite (S i) := hs.image _
    have : FiniteDimensional (ZMod (prime i)) (B i) :=
      IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
    exact Module.finite_of_finite (ZMod (prime i))
  have big (i : ℕ) : i < Nat.card (B i) := by
    have h := Nat.card_le_card_of_injective (algebraMap (ZMod (prime i)) (B i))
      (algebraMap (ZMod (prime i)) (B i)).injective
    rw [Nat.card_eq_fintype_card,ZMod.card] at h
    exact lt_of_lt_of_le (Nat.exists_infinite_primes (i+1)).choose_spec.1 h
  let j : (∀ i, B i) →+* (∀ i, Kp i) :=
    RingHom.pi fun i => (B i).subtype.comp (Pi.evalRingHom (fun i => ↥(B i)) i)
  have test (x : ∀ i, B i) : θ (j x) = 0 ↔ ∀ᶠ i in U, x i = 0 := by
    change e (quo Kp (j x)) = 0 ↔ _
    rw [map_eq_zero_iff e e.injective,quo_zero]
    exact eventually_congr (Eventually.of_forall fun i =>
      show (x i : Kp i) = 0 ↔ x i = 0 from ⟨fun h => Subtype.ext h,fun h => by rw [h]; rfl⟩)
  refine ⟨⟨fun i => B i,fun _ => inferInstance,fin,big,θ.comp j,test⟩,?_⟩
  intro z hz
  exact ⟨fun i => ⟨f z i,IntermediateField.subset_adjoin _ _ (Set.mem_image_of_mem _ hz)⟩,hf z⟩

end OMA.Obstruction

/- Transfer of projective equality and polynomial evaluation. -/
namespace OMA.Obstruction
open Filter S_mo_287038
noncomputable section

variable {ι κ : Type}

def Ray {K : Type} [Field K] (x y : ι → K) := ∃ a : K, a ≠ 0 ∧ x = a • y

lemma ray_refl {K : Type} [Field K] (x : ι → K) : Ray x x := ⟨1,one_ne_zero,(one_smul _ _).symm⟩

lemma ray_symm {K : Type} [Field K] {x y : ι → K} (h : Ray x y) : Ray y x := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨a⁻¹, inv_ne_zero ha, (inv_smul_smul₀ ha y).symm⟩

lemma ray_trans {K : Type} [Field K] {x y z : ι → K} (h : Ray x y) (g : Ray y z) : Ray x z := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := g
  exact ⟨a*b,mul_ne_zero ha hb,(mul_smul a b z).symm⟩

lemma parallel {K : Type} [Field K] {x y : ι → K} (hx : x ≠ 0) (hy : y ≠ 0) :
    Ray x y ↔ ∀ j l, x j*y l = x l*y j := by
  constructor
  · rintro ⟨a,_,rfl⟩ j l
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  intro h
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hy
  change y l ≠ 0 at hl
  have e : x = (x l/y l) • y := by
    funext j
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [div_mul_eq_mul_div,eq_div_iff hl,h]
  refine ⟨_,?_,e⟩
  intro ha
  rw [ha,zero_smul] at e
  exact hx e

namespace Reduction
variable (D : Reduction)

abbrev Seq (ι : Type) := ∀ i, ι → D.F i

def vec (x : D.Seq ι) : ι → ℂ := fun j => D.lim (fun i => x i j)

lemma eq (x y : ∀ i, D.F i) : D.lim x = D.lim y ↔ ∀ᶠ i in U, x i = y i := by
  rw [← sub_eq_zero,← map_sub,D.test]
  simp only [Pi.sub_apply, sub_eq_zero]

lemma vec_zero [Finite ι] (x : D.Seq ι) : D.vec x = 0 ↔ ∀ᶠ i in U, x i = 0 := by
  simp only [funext_iff,Pi.zero_apply,vec,D.test,eventually_all]

lemma vec_ne [Finite ι] (x : D.Seq ι) : D.vec x ≠ 0 ↔ ∀ᶠ i in U, x i ≠ 0 :=
  (not_congr (D.vec_zero x)).trans Ultrafilter.eventually_not.symm

lemma vec_ray [Finite ι] (x y : D.Seq ι) (hx : D.vec x ≠ 0) (hy : D.vec y ≠ 0) :
    Ray (D.vec x) (D.vec y) ↔ ∀ᶠ i in U, Ray (x i) (y i) := by
  rw [parallel hx hy]
  have h : (∀ᶠ i in U, Ray (x i) (y i)) ↔ ∀ᶠ i in U,
      ∀ j l, x i j*y i l = x i l*y i j := by
    apply eventually_congr
    filter_upwards [(D.vec_ne _).mp hx,(D.vec_ne _).mp hy] with i hi hj
    exact parallel hi hj
  rw [h]
  simp only [eventually_all,vec,← map_mul,D.eq,Pi.mul_apply]

open MvPolynomial

lemma lift_poly (p : MvPolynomial ι ℂ) (hp : (p.coeffs : Set ℂ) ⊆ Set.range D.lim) :
    ∃ P : ∀ i, MvPolynomial ι (D.F i), ∀ x : D.Seq ι,
      D.lim (fun i => eval (x i) (P i)) = eval (D.vec x) p := by
  obtain ⟨q,rfl⟩ := mem_range_map_iff_coeffs_subset.mpr hp
  let e i := Pi.evalRingHom D.F i
  refine ⟨fun i => map (e i) q, fun x => ?_⟩
  let z : ι → ∀ i, D.F i := fun j i => x i j
  have he {K : Type} [CommRing K] (f : (∀ i, D.F i) →+* K) :
      eval (f ∘ z) (map f q) = f (eval z q) := by
    rw [← eval₂_eq_eval_map,eval₂_comp]
  change D.lim (fun i => eval (e i ∘ z) (map (e i) q)) = eval (D.lim ∘ z) (map D.lim q)
  simp only [he]
  rfl

end Reduction

lemma allSeq {X : ℕ → Type} [∀ i, Nonempty (X i)] {P : ∀ i, X i → Prop}
    (h : ∀ x : ∀ i, X i, ∀ᶠ i in U, P i (x i)) : ∀ᶠ i in U, ∀ x, P i x := by
  classical
  have hc (i : ℕ) : ∃ x, P i x → ∀ y, P i y := by
    by_cases hh : ∀ y, P i y
    · exact ⟨Classical.arbitrary _,fun _ => hh⟩
    push Not at hh
    obtain ⟨x,hx⟩ := hh
    exact ⟨x,fun hp => (hx hp).elim⟩
  choose x hx using hc
  exact (h x).mono hx
end
end OMA.Obstruction

/- Lift a regular map to a sequence of maps over the finite fields. -/
namespace OMA.Obstruction
open Filter S_mo_287038 MvPolynomial

variable {ι κ : Type} [Finite ι] [Finite κ]
variable {A : Set (ι → ℂ)} {f : A → (κ → ℂ)}

lemma lift_regular (h : IsRegular A f) :
    ∃ s : Set ℂ, s.Finite ∧ ∀ D : Reduction, s ⊆ Set.range D.lim →
      ∃ F : ∀ i, (ι → D.F i) → (κ → D.F i),
        ∀ (x : D.Seq ι) (hx : D.vec x ∈ A),
          SamePoint (f ⟨D.vec x,hx⟩) (D.vec (fun i => F i (x i))) := by
  classical
  obtain ⟨t,P,ht,hp⟩ := finite_charts h
  let s (i : ↥t) := (i.val.coeffs : Set ℂ) ∪ ⋃ j, ((P i j).coeffs : Set ℂ)
  have hs (i : ↥t) : (s i).Finite :=
    (Finset.finite_toSet _).union (Set.finite_iUnion fun _ => Finset.finite_toSet _)
  refine ⟨⋃ i, s i, Set.finite_iUnion hs, ?_⟩
  intro D hd
  have hi (i : ↥t) := Set.Subset.trans (Set.subset_iUnion s i) hd
  choose q hq using (fun i : ↥t => D.lift_poly i.val (fun _ hz => hi i (Or.inl hz)))
  choose p hpp using (fun i : ↥t => fun j => D.lift_poly (P i j)
    (fun _ hz => hi i (Or.inr (Set.mem_iUnion.mpr ⟨j,hz⟩))))
  let ok (n : ℕ) (x : ι → D.F n) (i : ↥t) := eval x (q i n) ≠ 0
  let F (n : ℕ) (x : ι → D.F n) : κ → D.F n :=
    if ho : ∃ i, ok n x i then fun j => eval x (p ho.choose j n) else 0
  refine ⟨F,?_⟩
  intro x hx
  obtain ⟨i,hi'⟩ := ht ⟨_,hx⟩
  change eval (D.vec x) i.val ≠ 0 at hi'
  rw [← hq,Ne,D.test,← Ultrafilter.eventually_not] at hi'
  have H : ∀ᶠ n in U, ∃ l, ok n (x n) l ∧ F n (x n) = fun j => eval (x n) (p l j n) := by
    filter_upwards [hi'] with n hn
    have he : ∃ l, ok n (x n) l := ⟨i,hn⟩
    exact ⟨he.choose, he.choose_spec, dif_pos he⟩
  obtain ⟨l,hl⟩ := Ultrafilter.eventually_exists_iff.mp H
  have hF : D.vec (fun n => F n (x n)) = fun j => eval (D.vec x) (P l j) := by
    funext j
    rw [← hpp]
    apply (D.eq _ _).mpr
    exact hl.mono fun n hn => congrFun hn.2 j
  rw [hF]
  apply hp l
  change eval (D.vec x) l.val ≠ 0
  rw [← hq, Ne, D.test, ← Ultrafilter.eventually_not]
  exact hl.mono fun _ hn => hn.1

end OMA.Obstruction

/- Transfer of injectivity on projective points. -/
namespace OMA.Obstruction
open Filter S_mo_287038
noncomputable section
variable {m k n l : ℕ} {K : Type} [Field K] {ι : Type}

def pt (x : ι → K) := {y | Ray x y}

lemma pt_eq {x y : ι → K} : pt x = pt y ↔ Ray x y := by
  constructor
  · intro e
    change y ∈ pt x
    rw [e]
    exact ray_refl y
  intro h
  ext z
  exact ⟨ray_trans (ray_symm h),ray_trans h⟩

def pts (A : Set (Frame K m k)) := (fun X => pt (pl X)) '' A

lemma inj_pts [Finite K] {A : Set (Frame K m k)} {B : Set (Frame K n l)}
    (f : Pl K m k → Pl K n l)
    (hf : ∀ X ∈ A, pt (f (pl X)) ∈ pts B)
    (hi : ∀ X ∈ A, ∀ Y ∈ A, pt (f (pl X)) = pt (f (pl Y)) → pt (pl X) = pt (pl Y)) :
    Nat.card (pts A) ≤ Nat.card (pts B) := by
  classical
  choose g hg he using (fun u : pts A => show ∃ X ∈ A, pt (pl X) = u.val from u.property)
  apply Nat.card_le_card_of_injective (fun u : pts A => (⟨_,hf _ (hg u)⟩ : pts B))
  intro u v huv
  apply Subtype.ext
  rw [← he,← he]
  exact hi _ (hg u) _ (hg v) (congrArg Subtype.val huv)

lemma impU {p q : ℕ → Prop} (h : (∀ᶠ i in U, p i) → ∀ᶠ i in U, q i) :
    ∀ᶠ i in U, p i → q i := by
  by_cases hp : ∀ᶠ i in U, p i
  · exact (h hp).mono fun _ hq _ => hq
  exact (Ultrafilter.eventually_not.mpr hp).mono fun _ hn h' => (hn h').elim

variable {D : Reduction}

structure Model (D : Reduction) (A : Set (Pl ℂ m k))
    (S : ∀ i, Set (Frame (D.F i) m k)) : Prop where
  nz : ∀ x : A, x.val ≠ 0
  sound : ∀ X : ∀ i, Frame (D.F i) m k, (∀ᶠ i in U, X i ∈ S i) →
    D.vec (fun i => pl (X i)) ∈ A
  lift : ∀ (z : D.Seq (Coordinates m k)) (x : A), SamePoint x.val (D.vec z) →
    ∀ᶠ i in U, pt (z i) ∈ pts (S i)

lemma transfer_inj {A : Set (Pl ℂ m k)} {B : Set (Pl ℂ n l)}
    {S : ∀ i, Set (Frame (D.F i) m k)} {T : ∀ i, Set (Frame (D.F i) n l)}
    (hs : Model D A S) (ht : Model D B T)
    (f : A → B) (g : B → A) (hg : IsRegular B (fun y => (g y).val))
    (inv : ∀ x, SamePoint (g (f x)).val x.val)
    (F : ∀ i, Pl (D.F i) m k → Pl (D.F i) n l)
    (hf : ∀ (x : D.Seq (Coordinates m k)) (hx : D.vec x ∈ A),
      SamePoint (f ⟨D.vec x,hx⟩).val (D.vec (fun i => F i (x i)))) :
    ∀ᶠ i in U, Nat.card (pts (S i)) ≤ Nat.card (pts (T i)) := by
  have good : ∀ᶠ i in U, ∀ X ∈ S i, pt (F i (pl X)) ∈ pts (T i) := by
    apply allSeq
    intro X
    apply impU
    intro hx
    exact ht.lift _ _ (hf _ (hs.sound X hx))
  have inj : ∀ᶠ i in U, ∀ X Y : Frame (D.F i) m k, X ∈ S i ∧ Y ∈ S i ∧
      pt (F i (pl X)) = pt (F i (pl Y)) → pt (pl X) = pt (pl Y) := by
    apply allSeq
    intro X
    apply allSeq
    intro Y
    apply impU
    intro H
    simp only [eventually_and,pt_eq] at H
    let x : A := ⟨_,hs.sound X H.1⟩
    let y : A := ⟨_,hs.sound Y H.2.1⟩
    have hx := hf _ x.property
    have hy := hf _ y.property
    have nz {x : B} {z} (h : SamePoint x.val z) : z ≠ 0 := by
      obtain ⟨a,_,he⟩ := h
      intro hz
      rw [hz,smul_zero] at he
      exact ht.nz x he
    have hxy := (D.vec_ray _ _ (nz hx) (nz hy)).mpr H.2.2
    have hfg := regular_respects hg (f x) (f y) (sp_trans hx (sp_trans hxy (sp_symm hy)))
    simp only [pt_eq]
    exact (D.vec_ray _ _ (hs.nz x) (hs.nz y)).mp
      (sp_trans (sp_symm (inv x)) (sp_trans hfg (inv y)))
  filter_upwards [good,inj] with i hi hj
  exact inj_pts (F i) hi (fun X hX Y hY e => hj X Y ⟨hX,hY,e⟩)

end
end OMA.Obstruction

/- Verification of the two matrix models over the finite fields. -/
namespace OMA.Obstruction
open Filter S_mo_287038 Matrix
noncomputable section

variable {m k n l : ℕ} {K : Type} [Field K]

def isoFrames (K : Type) [Field K] (m k : ℕ) : Set (Frame K m k) :=
  {X | pl X ≠ 0 ∧ Xᵀ * X = 0}

def cutFrames (L : Pl K m k →ₗ[K] K) : Set (Frame K m k) :=
  {X | pl X ≠ 0 ∧ L (pl X) = 0}

namespace Reduction

variable (D : Reduction)

def mat (X : ∀ i, Frame (D.F i) m k) : Frame ℂ m k :=
  Matrix.of fun r j => D.lim (fun i => X i r j)

lemma pl_mat (X : ∀ i, Frame (D.F i) m k) :
    pl (D.mat X) = D.vec (fun i => pl (X i)) := by
  funext j
  let A : Matrix (Fin k) (Fin k) (∀ i, D.F i) :=
    Matrix.of fun a b i => X i (j a) b
  have h : A.det = fun i => pl (X i) j := by
    funext i
    exact (Pi.evalRingHom D.F i).map_det A
  change _ = D.lim (fun i => pl (X i) j)
  rw [← h,D.lim.map_det]
  rfl

lemma mat_iso (X : ∀ i, Frame (D.F i) m k) :
    (D.mat X)ᵀ * D.mat X = 0 ↔ ∀ᶠ i in U, (X i)ᵀ * X i = 0 := by
  have eq (j l : Fin k) : ((D.mat X)ᵀ * D.mat X) j l =
      D.lim (fun i => ((X i)ᵀ * X i) j l) := by
    have he : (fun i => ((X i)ᵀ * X i) j l) =
        ∑ r : Rows m, (fun i => X i r j) * (fun i => X i r l) := by
      funext i
      simp [mul_apply,Finset.sum_apply]
    rw [he,map_sum]
    simp [mat,mul_apply]
  constructor
  · intro h
    have H : ∀ᶠ i in U, ∀ j l, ((X i)ᵀ * X i) j l = 0 := by
      rw [eventually_all]
      intro j
      rw [eventually_all]
      intro l
      rw [← D.test,← eq,h]; rfl
    exact H.mono fun i hi => Matrix.ext hi
  intro h
  ext j l : 2
  rw [eq,Matrix.zero_apply,D.test]
  exact h.mono fun i hi => by rw [hi]; rfl

lemma mat_rebuild (z : D.Seq (Coordinates m k)) (j : Coordinates m k) :
    D.mat (fun i => rebuild (z i) j) = rebuild (D.vec z) j := by
  ext r u
  by_cases h : Function.Injective (Function.update (⇑j) u r)
  · simp [mat,rebuild,vec,h]
  · simp only [mat,rebuild,of_apply,dif_neg h]
    exact D.lim.map_zero

lemma lift_frame (z : D.Seq (Coordinates m k)) (X : Frame ℂ m k)
    (hx : pl X ≠ 0) (h : SamePoint (pl X) (D.vec z)) :
    ∃ (Y : ∀ i, Frame (D.F i) m k) (A : Matrix (Fin k) (Fin k) ℂ),
      D.mat Y = X * A ∧ ∀ᶠ i in U, pl (Y i) ≠ 0 ∧ pt (pl (Y i)) = pt (z i) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  change pl X j ≠ 0 at hj
  obtain ⟨a,ha,he⟩ := sp_symm h
  let Y (i : ℕ) := rebuild (z i) j
  let A := a • (X.submatrix j id).adjugate
  have hA : A.det ≠ 0 := by
    unfold A
    rw [det_smul,det_adjugate]
    exact mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hj)
  have e : D.mat Y = X * A := by
    have hs : rebuild (a • pl X) j = a • rebuild (pl X) j := by
      ext r u
      simp only [rebuild,of_apply,Matrix.smul_apply,Pi.smul_apply]
      split <;> simp
    unfold Y
    rw [D.mat_rebuild,he,hs,rebuild_pl]
    exact (Matrix.mul_smul _ _ _).symm
  refine ⟨Y,A,e,?_⟩
  have ey : D.vec (fun i => pl (Y i)) = A.det • pl X := by rw [← D.pl_mat,e,pl_mul]
  have hz : D.vec z ≠ 0 := by rw [he]; exact smul_ne_zero ha hx
  have hy : D.vec (fun i => pl (Y i)) ≠ 0 := by rw [ey]; exact smul_ne_zero hA hx
  simp only [pt_eq,eventually_and]
  exact ⟨(D.vec_ne _).mp hy,(D.vec_ray _ z hy hz).mp (ray_trans ⟨_,hA,ey⟩ h)⟩

lemma orthogonalModel (m k : ℕ) :
    Model D (orthogonalGrass m k) (fun i => isoFrames (D.F i) m k) where
  nz x := x.property.1
  sound X hx := by
    exact ⟨(D.vec_ne _).mpr (hx.mono fun _ h => h.1),D.mat X,
      (D.mat_iso X).mpr (hx.mono fun _ h => h.2),D.pl_mat X⟩
  lift z x h := by
    obtain ⟨hx,X,hX,e⟩ := x.property
    change pl X = x.val at e
    rw [← e] at hx h
    obtain ⟨Y,A,hy,he⟩ := D.lift_frame z X hx h
    have hi : (D.mat Y)ᵀ * D.mat Y = 0 := by
      rw [hy,transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Aᵀ,hX,mul_zero,zero_mul]
    filter_upwards [he,(D.mat_iso Y).mp hi] with i hi hj
    exact ⟨Y i,⟨hi.1,hj⟩,hi.2⟩

lemma cutModel (L : Pl ℂ n l →ₗ[ℂ] ℂ) (T : ∀ i, Pl (D.F i) n l →ₗ[D.F i] D.F i)
    (ht : ∀ x : D.Seq (Coordinates n l), L (D.vec x) = D.lim (fun i => T i (x i))) :
    Model D {z ∈ grass n l | L z = 0} (fun i => cutFrames (T i)) where
  nz x := x.property.1.1
  sound X hx := by
    refine ⟨⟨(D.vec_ne _).mpr (hx.mono fun _ h => h.1),D.mat X,D.pl_mat X⟩,?_⟩
    rw [ht,D.test]
    exact hx.mono fun _ h => h.2
  lift z x h := by
    obtain ⟨⟨hx,X,e⟩,hl⟩ := x.property
    change pl X = x.val at e
    rw [← e] at hx h hl
    obtain ⟨Y,A,hy,he⟩ := D.lift_frame z X hx h
    have hi : L (D.vec (fun i => pl (Y i))) = 0 := by
      rw [← D.pl_mat,hy,pl_mul,map_smul,hl,smul_zero]
    rw [ht,D.test] at hi
    filter_upwards [he,hi] with i h₁ h₂
    exact ⟨Y i,⟨h₁.1,h₂⟩,h₁.2⟩

end Reduction
end
end OMA.Obstruction

/- A complex isomorphism would give equal finite point counts. -/
namespace OMA.Obstruction
open Filter S_mo_287038

variable {m k n l : ℕ}

lemma specialize (N : ℕ) (L : Pl ℂ n l →ₗ[ℂ] ℂ)
    (h : HasRealIsomorphism (orthogonalGrass m k) {z ∈ grass n l | L z = 0})
    (H : ∀ (F : Type) [Field F] [Finite F], N < Nat.card F → (2 : F) ≠ 0 →
      ∀ u : F, u^2 = -1 → ∀ T : Pl F n l →ₗ[F] F,
      Nat.card (pts (isoFrames F m k)) ≠ Nat.card (pts (cutFrames T))) : False := by
  classical
  obtain ⟨f,g,hf,hg,fg,gf,_⟩ := h
  obtain ⟨s,hs,fs⟩ := lift_regular hf
  obtain ⟨t,ht,gt⟩ := lift_regular hg
  let c (j : Coordinates n l) := L (Pi.single j 1)
  obtain ⟨D,hD⟩ := reduction (insert Complex.I ((s ∪ t) ∪ Set.range c))
    (((hs.union ht).union (Set.finite_range c)).insert _)
  obtain ⟨u,hu⟩ := hD (Set.mem_insert _ _)
  choose a ha using fun j => hD (Set.mem_insert_of_mem _ (Or.inr (Set.mem_range_self j)))
  let T (i : ℕ) : Pl (D.F i) n l →ₗ[D.F i] D.F i :=
    ∑ j, a j i • LinearMap.proj j
  have hT (x : D.Seq (Coordinates n l)) : L (D.vec x) = D.lim (fun i => T i (x i)) := by
    have he : D.vec x = ∑ j, (D.vec x j) • Pi.single j (1 : ℂ) := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply]
    have he' : (fun i => T i (x i)) = ∑ j, a j * (fun i => x i j) := by
      funext i
      simp [T,LinearMap.sum_apply, Finset.sum_apply]
    rw [he,he',map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,smul_eq_mul,map_mul,ha,mul_comm]
    rfl
  obtain ⟨F,hF⟩ := fs D (fun _ hz => hD (Set.mem_insert_of_mem _ (Or.inl (Or.inl hz))))
  obtain ⟨G,hG⟩ := gt D (fun _ hz => hD (Set.mem_insert_of_mem _ (Or.inl (Or.inr hz))))
  have U1 := transfer_inj (D.orthogonalModel m k) (D.cutModel L T hT) f g hg fg F hF
  have U2 := transfer_inj (D.cutModel L T hT) (D.orthogonalModel m k) g f hf gf G hG
  have hu' : ∀ᶠ i in U, (u i)^2 = -1 := by
    have he : D.lim (u ^ 2) = D.lim (-1) := by rw [map_pow,hu,Complex.I_sq,map_neg,map_one]
    exact (D.eq _ _).mp he
  have hn : ∀ᶠ i in U, (2 : D.F i) ≠ 0 := by
    have he : D.lim 2 ≠ 0 := by rw [map_ofNat]; norm_num
    exact Ultrafilter.eventually_not.mpr (mt (D.test 2).mpr he)
  have hN : ∀ᶠ i in U, N ≤ i := (eventually_ge_atTop _).filter_mono Nat.hyperfilter_le_atTop
  obtain ⟨i,h₁,h₂,h₃,h₄,h₅⟩ := (U1.and (U2.and (hu'.and (hn.and hN)))).exists
  exact H (D.F i) (h₅.trans_lt (D.large i)) h₄ (u i) h₃ (T i) (le_antisymm h₁ h₂)
end OMA.Obstruction

/- Full rank and the change of basis action on frames. -/
namespace OMA.Obstruction
open Matrix S_mo_287038 Module
variable {K : Type} [Field K] {m k : ℕ}

lemma full (X : Frame K m k) : pl X ≠ 0 ↔ LinearIndependent K X.col := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    have hr := X.rank_submatrix_le j id
    rw [rank_of_det_ne_zero (show (X.submatrix j id).det ≠ 0 from hj)] at hr
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Set.finrank,← X.rank_eq_finrank_span_cols]
    exact le_antisymm hr X.rank_le_card_width
  intro h
  obtain ⟨I,a,ha,hs,hi⟩ := exists_linearIndependent' K X.row
  let : Fintype I := Fintype.ofInjective a ha
  have hc := finrank_span_eq_card hi
  rw [hs,← X.rank_eq_finrank_span_row,X.rank_eq_finrank_span_cols,
    finrank_span_eq_card h] at hc
  let e := Fintype.equivOfCardEq hc
  let j : Coordinates m k := e.toEmbedding.trans ⟨a,ha⟩
  have hli : LinearIndependent K (X.submatrix j id).row := hi.comp e e.injective
  rw [linearIndependent_rows_iff_isUnit,isUnit_iff_isUnit_det,isUnit_iff_ne_zero] at hli
  exact fun hz => hli (congrFun hz j)

abbrev GLk (K : Type) [Field K] (k : ℕ) := (Matrix (Fin k) (Fin k) K)ˣ

lemma orbit {X Y : Frame K m k} (hx : pl X ≠ 0) (h : pt (pl Y) = pt (pl X)) :
    ∃ A : GLk K k, X * A.val = Y := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  change pl X j ≠ 0 at hj
  obtain ⟨a,ha,he⟩ := pt_eq.mp h
  have hy : pl Y j ≠ 0 := by rw [he]; exact mul_ne_zero ha hj
  have unit (Z : Frame K m k) (hz : pl Z j ≠ 0) : IsUnit (Z.submatrix j id).adjugate := by
    rw [isUnit_iff_isUnit_det,det_adjugate,isUnit_iff_ne_zero]
    exact pow_ne_zero _ hz
  have hY := unit Y hy
  have hu : IsUnit (a • (X.submatrix j id).adjugate) := by
    rw [isUnit_iff_isUnit_det,det_smul,det_adjugate,isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hj)
  have hs : rebuild (a • pl X) j = a • rebuild (pl X) j := by
    ext u v
    simp only [rebuild,of_apply,Matrix.smul_apply,Pi.smul_apply]
    split <;> simp
  have H : X * hu.unit.val = Y * hY.unit.val := by
    change X * (a • (X.submatrix j id).adjugate) = Y * (Y.submatrix j id).adjugate
    rw [Matrix.mul_smul,← rebuild_pl,← rebuild_pl,he,hs]
  refine ⟨hu.unit * hY.unit⁻¹,?_⟩
  rw [Units.val_mul,← Matrix.mul_assoc,H,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]

lemma act_cancel {X : Frame K m k} (hx : pl X ≠ 0) (A B : GLk K k)
    (h : X * A.val = X * B.val) : A = B := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  have hu : IsUnit (X.submatrix j id) :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hj)
  have he := congrArg (fun Z : Frame K m k => Z.submatrix j id) h
  simp only [submatrix_mul _ _ j id id Function.bijective_id,submatrix_id_id] at he
  exact Units.ext (hu.mul_left_cancel he)

lemma GLdet (A : GLk K k) : A.val.det ≠ 0 :=
  isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp A.isUnit)

lemma orbit_count [Finite K] (S : Set (Frame K m k)) (hn : ∀ X ∈ S, pl X ≠ 0)
    (hs : ∀ X ∈ S, ∀ A : GLk K k, X * A.val ∈ S) :
    Nat.card S = Nat.card (pts S) * Nat.card (GLk K k) := by
  classical
  choose g hg he using (fun u : pts S => show ∃ X ∈ S, pt (pl X) = u.val from u.property)
  let f : pts S × GLk K k → S := fun p => ⟨_,hs _ (hg p.1) p.2⟩
  have H (x : pts S) (a : GLk K k) : pt (pl (f (x,a)).val) = x.val := by
    rw [← he x]
    exact pt_eq.mpr ⟨_,GLdet a,pl_mul _ _⟩
  rw [← Nat.card_prod]
  symm
  apply Nat.card_congr (Equiv.ofBijective f _)
  constructor
  · rintro ⟨x,a⟩ ⟨y,b⟩ h
    have e : x = y := Subtype.ext (by rw [← H x a,h,H])
    subst y
    exact Prod.ext rfl (act_cancel (hn _ (hg x)) a b (congrArg Subtype.val h))
  · intro Y
    let x : pts S := ⟨pt (pl Y.val),Y.val,Y.property,rfl⟩
    obtain ⟨a,ha⟩ := orbit (hn _ (hg x)) (he x).symm
    exact ⟨(x,a),Subtype.ext ha⟩
end OMA.Obstruction

/- Counting fibers of maps between finite sets. -/
namespace OMA.Obstruction
noncomputable section
open Finset
variable {A B : Type}

def sz (A : Type) : ℤ := Nat.card A
def ct (p : A → Prop) : ℤ := sz { x // p x }
open scoped Classical in
def ind (p : Prop) : ℤ := if p then 1 else 0

lemma ct_eq [Fintype A] (p : A → Prop) : ct p = ∑ x, ind (p x) := by
  classical
  simp only [ct,sz,Nat.card_eq_fintype_card,Fintype.card_subtype,ind,
    ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

lemma ct_eqv (p : A → Prop) (q : B → Prop) (e : A ≃ B) (h : ∀ a, p a ↔ q (e a)) :
    ct p = ct q := by
  unfold ct sz
  rw [Nat.card_congr (e.subtypeEquiv h)]

lemma ct_congr {p q : A → Prop} (h : ∀ a, p a ↔ q a) : ct p = ct q := by
  rw [show p = q from funext fun i => propext (h i)]

lemma ct_total [Finite A] (p : A → Prop) : ct p + ct (fun x => ¬ p x) = sz A := by
  classical
  let := Fintype.ofFinite A
  rw [ct_eq,ct_eq,← sum_add_distrib]
  convert sum_congr (s₁ := univ) (s₂ := univ) (f := fun x => ind (p x) + ind (¬p x))
    (g := fun _ => (1 : ℤ)) rfl (by intro i _; by_cases h : p i <;> simp [ind,h]) using 1
  simp [sz,Nat.card_eq_fintype_card]

lemma ct_all (A : Type) : ct (fun _ : A => True) = sz A := by
  exact congrArg (fun n : ℕ => (n : ℤ)) (Nat.card_congr (Equiv.subtypeUnivEquiv (by simp)))

lemma ct_none {p : A → Prop} (h : ∀ a, ¬p a) : ct p = 0 := by
  have : IsEmpty {x // p x} := ⟨fun x => h x x.property⟩
  simp [ct,sz]

lemma ct_single (a : A) : ct (fun x => x = a) = 1 := by
  have : Unique {x // x = a} := ⟨⟨⟨a,rfl⟩⟩,fun y => Subtype.ext y.property⟩
  simp [ct,sz]

lemma ct_and [Finite A] (p q : A → Prop) :
    ct (fun a => p a ∧ q a) + ct (fun a => p a ∧ ¬q a) = ct p := by
  classical
  let := Fintype.ofFinite A
  rw [ct_eq,ct_eq,ct_eq,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  by_cases h : p a <;> by_cases g : q a <;> simp [ind,h,g]

lemma ct_fiber [Finite A] [Finite B] (p : A → B → Prop) (s : A → Prop) (w : ℤ)
    (h : ∀ a, s a → ct (p a) = w) (g : ∀ a, ¬s a → ∀ b, ¬ p a b) :
    ct (fun x : A × B => p x.1 x.2) = ct s * w := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  rw [ct_eq,Fintype.sum_prod_type,ct_eq,Finset.sum_mul]
  apply sum_congr rfl
  intro a _
  change (∑ b, ind (p a b)) = _
  rw [← ct_eq]
  by_cases hs : s a
  · simp [h a hs,ind,hs]
  · simp [ct_none (g a hs),ind,hs]

lemma ct_const [Finite A] [Finite B] (p : A → B → Prop) (w : ℤ) (h : ∀ a, ct (p a) = w) :
    ct (fun x : A × B => p x.1 x.2) = sz A * w := by
  rw [ct_fiber p (fun _ => True) w (fun a _ => h a) (by simp),ct_all]

lemma ct_linear {K V : Type} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    (f : V →ₗ[K] K) (hf : ∃ x, f x ≠ 0) (t : K) :
    sz K * ct (fun x => f x = t) = sz V := by
  obtain ⟨u,hu⟩ := hf
  let v := (f u)⁻¹ • u
  have hv : f v = 1 := by simp [v,hu]
  let e : (K × {x // f x = t}) ≃ V :=
    { toFun := fun p => p.2.val + (p.1 - t) • v
      invFun := fun x => (f x,⟨x - (f x-t) • v,by simp [hv]⟩)
      left_inv := by
        rintro ⟨a,⟨x,hx⟩⟩
        apply Prod.ext
        · simp [hx,hv]
        · apply Subtype.ext; simp [hx,hv]
      right_inv := by intro x; simp }
  simp only [ct,sz,← Nat.cast_mul,← Nat.card_prod,Nat.card_congr e]

lemma sz_pi (K I : Type) [Finite K] [Fintype I] : sz (I → K) = sz K ^ Fintype.card I := by
  classical
  let := Fintype.ofFinite K
  simp [sz,Nat.card_eq_fintype_card]

lemma sz_pos (A : Type) [Finite A] [Nonempty A] : 0 < sz A := by
  unfold sz; exact_mod_cast Nat.card_pos

lemma sz_two (K : Type) [Finite K] [Nontrivial K] : 1 < sz K := by
  let := Fintype.ofFinite K
  rw [sz,Nat.card_eq_fintype_card]
  exact_mod_cast Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial K)

end
end OMA.Obstruction

/- Counting isotropic vectors using translation by an isotropic subspace. -/
namespace OMA.Obstruction
open S_mo_287038 Matrix Finset
noncomputable section
open scoped Classical

variable {K V I : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
  [Fintype I] {m : ℕ}

def chi (t : K) := sz K * ind (t = 0) - 1

omit [Fintype K] in
lemma chi_zero : chi (0 : K) = sz K - 1 := by simp [chi,ind]

lemma sum_chi (f : V →ₗ[K] K) (hf : ∃ x, f x ≠ 0) (a : K) :
    ∑ v, chi (f v - a) = 0 := by
  simp only [chi,sub_eq_zero,Finset.sum_sub_distrib,← Finset.mul_sum,← ct_eq,ct_linear f hf]
  simp [sz,Nat.card_eq_fintype_card]

def pairLin (x : I → K) : (I → K) →ₗ[K] K where
  toFun y := x ⬝ᵥ y
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

lemma total_pair [DecidableEq I] (x : I → K) :
    ∑ y : I → K, chi (x ⬝ᵥ y) = if x = 0 then sz (I → K) * (sz K - 1) else 0 := by
  split
  · rename_i h
    simp [h,chi_zero,sz,Nat.card_eq_fintype_card]; ring
  · rename_i h
    rw [← dotProduct_eq_zero_iff] at h
    push Not at h
    simpa only [sub_zero,pairLin,LinearMap.coe_mk,AddHom.coe_mk] using sum_chi (pairLin x) h 0

lemma split_total (h₂ : (2 : K) ≠ 0) (u : K) (hu : u^2 = -1) :
    ∑ v : Rows m → K, chi (v ⬝ᵥ v) = sz K ^ m * (sz K - 1) := by
  have hn : u ≠ 0 := by intro e; simp [e] at hu
  let e : (Rows m → K) ≃ (Fin m → K) × (Fin m → K) :=
    { toFun := fun v => (fun i => v (i,false)+u*v (i,true),fun i => v (i,false)-u*v (i,true))
      invFun := fun p i => if i.2 then (p.1 i.1-p.2 i.1)/(2*u) else (p.1 i.1+p.2 i.1)/2
      left_inv := by
        intro v
        funext ⟨i,b⟩
        cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> field_simp <;> ring
      right_inv := by
        intro p
        apply Prod.ext <;> funext i <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
          field_simp <;> ring }
  have he (v : Rows m → K) : v ⬝ᵥ v = (e v).1 ⬝ᵥ (e v).2 := by
    unfold dotProduct
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    simp only [Fintype.sum_bool,e,Equiv.coe_fn_mk]
    linear_combination (v (i,true))^2 * hu
  calc
    _ = ∑ p : (Fin m → K) × (Fin m → K), chi (p.1 ⬝ᵥ p.2) :=
      Fintype.sum_equiv e _ _ (fun x => congrArg chi (he x))
    _ = _ := by simp [Fintype.sum_prod_type,total_pair,sz_pi]

def perp (W : Submodule K (I → K)) (x : I → K) := ∀ w : W, x ⬝ᵥ w.val = 0

lemma perp_sz (W : Submodule K (I → K)) :
    ct (perp W) * sz W = sz (I → K) := by
  let := Fintype.ofFinite W
  have h (x : I → K) : ∑ w : W, chi (x ⬝ᵥ w.val) =
      ind (perp W x) * (sz W * (sz K - 1)) := by
    by_cases hx : perp W x
    · simp [hx,ind,show ∀ w : W, x ⬝ᵥ w.val = 0 from hx,chi_zero,sz,Nat.card_eq_fintype_card]; ring
    rw [ind,if_neg hx,zero_mul]
    unfold perp at hx
    push Not at hx
    simpa only [sub_zero,pairLin,LinearMap.comp_apply,Submodule.subtype_apply,LinearMap.coe_mk,AddHom.coe_mk] using sum_chi ((pairLin x).comp W.subtype) hx 0
  have h' (w : W) : ∑ x, chi (x ⬝ᵥ w.val) =
      if w = 0 then sz (I → K) * (sz K-1) else 0 := by
    simp_rw [dotProduct_comm _ w.val,total_pair]
    simp
  apply mul_right_cancel₀ (sub_ne_zero.mpr (sz_two K).ne')
  rw [mul_assoc,ct_eq,Finset.sum_mul]
  simp_rw [← h]
  rw [sum_comm]
  simp [h']

lemma perp_chi [DecidableEq I] (h₂ : (2 : K) ≠ 0) (W : Submodule K (I → K))
    (hw : ∀ w : W, w.val ⬝ᵥ w.val = 0) :
    ∑ x : I → K, ind (perp W x) * chi (x ⬝ᵥ x) = ∑ x : I → K, chi (x ⬝ᵥ x) := by
  let := Fintype.ofFinite W
  have h (x : I → K) : ∑ w : W, chi ((x + w.val) ⬝ᵥ (x + w.val)) =
      sz W * (ind (perp W x) * chi (x ⬝ᵥ x)) := by
    have he (w : W) : (x + w.val) ⬝ᵥ (x+w.val) = 2*(x ⬝ᵥ w.val) - -(x ⬝ᵥ x) := by
      rw [add_dotProduct,dotProduct_add,dotProduct_add,hw,dotProduct_comm w.val x]; ring
    simp_rw [he]
    by_cases hx : perp W x
    · simp [ind,hx,show ∀ w : W, x ⬝ᵥ w.val = 0 from hx,sz,Nat.card_eq_fintype_card]
    rw [ind,if_neg hx,zero_mul,mul_zero]
    unfold perp at hx
    push Not at hx
    obtain ⟨w,hx⟩ := hx
    exact sum_chi ((2 : K) • (pairLin x).comp W.subtype) ⟨w,mul_ne_zero h₂ hx⟩ _
  apply mul_left_cancel₀ (sz_pos ↥W).ne'
  rw [Finset.mul_sum]
  simp_rw [← h]
  rw [sum_comm]
  have t (w : W) : (∑ x : I → K, chi ((x + w.val) ⬝ᵥ (x + w.val))) =
      ∑ x : I → K, chi (x ⬝ᵥ x) := Fintype.sum_equiv (Equiv.addRight w.val) _ _ (fun _ => rfl)
  simp_rw [t]
  simp [sz,Nat.card_eq_fintype_card]

end
end OMA.Obstruction

/- Adding one vector to an isotropic frame. -/
namespace OMA.Obstruction
open S_mo_287038 Matrix Module
noncomputable section
variable {K : Type} [Field K] {m k : ℕ}
abbrev Space (K : Type) (m : ℕ) := Rows m → K
def space (X : Frame K m k) := Submodule.span K (Set.range X.col)
def extend (X : Frame K m k) (v : Space K m) : Frame K m (k+1) := (Matrix.of (Fin.cons v X.col))ᵀ

omit [Field K] in
lemma extend_col (X : Frame K m k) (v : Space K m) :
    (extend X v).col = Fin.cons v X.col := rfl

lemma ext_full (X : Frame K m k) (v : Space K m) :
    pl (extend X v) ≠ 0 ↔ pl X ≠ 0 ∧ v ∉ space X := by
  rw [full,extend_col,linearIndependent_finCons,full]; rfl

def splitFrame (K : Type) (m k : ℕ) [Field K] :
    (Frame K m k × Space K m) ≃ Frame K m (k+1) where
  toFun p := extend p.1 p.2
  invFun Y := (Y.submatrix id Fin.succ,Y.col 0)
  left_inv p := by
    apply Prod.ext
    · ext i j; simp [extend]
    · funext i; simp [extend]
  right_inv Y := by
    ext i j
    cases j using Fin.cases <;> simp [extend]

lemma perp_iff (X : Frame K m k) (v : Space K m) :
    perp (space X) v ↔ ∀ j, v ⬝ᵥ X.col j = 0 := by
  constructor
  · exact fun h j => h ⟨_,Submodule.subset_span (Set.mem_range_self j)⟩
  intro h
  have sub : space X ≤ LinearMap.ker (pairLin v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact h j
  exact fun w => sub w.property

lemma gram (X : Frame K m k) : Xᵀ * X = 0 ↔ ∀ i j, X.col i ⬝ᵥ X.col j = 0 :=
  ⟨fun h i j => congrArg (fun A : Matrix (Fin k) (Fin k) K => A i j) h,fun h => Matrix.ext h⟩

lemma perp_in (X : Frame K m k) (h : Xᵀ * X = 0) {x : Space K m} (hx : x ∈ space X) :
    perp (space X) x := by
  rw [perp_iff]
  intro j
  rw [dotProduct_comm]
  exact (perp_iff X (X.col j)).mpr (gram X |>.mp h j) ⟨x,hx⟩

lemma ext_iso (X : Frame K m k) (v : Space K m) :
    extend X v ∈ isoFrames K m (k+1) ↔ X ∈ isoFrames K m k ∧
      (perp (space X) v ∧ v ⬝ᵥ v = 0) ∧ v ∉ space X := by
  simp only [isoFrames,Set.mem_ofPred_eq,ext_full,gram,perp_iff,extend_col]
  constructor
  · rintro ⟨⟨hx,hv⟩,h⟩
    exact ⟨⟨hx,fun i j => by simpa using h i.succ j.succ⟩,
      ⟨fun j => by simpa using h 0 j.succ,by simpa using h 0 0⟩,hv⟩
  rintro ⟨⟨hx,h⟩,⟨hv,he⟩,hn⟩
  refine ⟨⟨hx,hn⟩,?_⟩
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [h,hv,he,dotProduct_comm _ v]

variable [Fintype K]
lemma space_sz (X : Frame K m k) (hx : pl X ≠ 0) : sz (space X) = sz K ^ k := by
  classical
  let := Fintype.ofFinite (space X)
  have he : finrank K (space X) = k := by
    rw [space,finrank_span_eq_card ((full X).mp hx), Fintype.card_fin]
  unfold sz
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := K),he,
    Nat.cast_pow]

set_option maxHeartbeats 800000 in
lemma ext_count (h₂ : (2 : K) ≠ 0) (u : K) (hu : u^2 = -1)
    (X : Frame K m k) (hX : X ∈ isoFrames K m k) (r : ℕ) (hm : m = r+k+1) :
    ct (fun v => extend X v ∈ isoFrames K m (k+1)) =
      sz K^k * (sz K^(r+1)-1) * (1+sz K^r) := by
  classical
  let W := space X
  let good := fun x => perp W x ∧ x ⬝ᵥ x = 0
  let q := sz K
  have hq := sz_pos K
  have hw (x : W) := perp_in X hX.2 x.property
  have ht : q * ct good - ct (perp W) = q^m*(q-1) := by
    rw [ct_eq,ct_eq,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Eq.trans ?_ ((perp_chi h₂ W (fun w => hw w w)).trans (split_total (m := m) h₂ u hu))
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : perp W x <;> simp [q,good,chi,ind,hx]
  have hp : ct (perp W) = q^(m+r+1) := by
    apply mul_right_cancel₀ (pow_ne_zero k hq.ne')
    rw [← space_sz X hX.1,perp_sz (space X),sz_pi]
    change q ^ Fintype.card (Rows m) = (sz K)^(m+r+1) * sz (space X)
    rw [space_sz X hX.1,← pow_add]
    congr 1
    simp [Rows]; omega
  have hg := ct_and good (fun x => x ∈ W)
  have hc : ct (fun x => good x ∧ x ∈ W) = q^k := by
    rw [ct_congr (q := fun x => x ∈ W) (fun x => ⟨And.right,fun hx =>
      ⟨⟨hw ⟨x,hx⟩,hw ⟨x,hx⟩ ⟨x,hx⟩⟩,hx⟩⟩)]
    exact space_sz X hX.1
  rw [hc] at hg
  rw [ct_congr (q := fun x => good x ∧ x ∉ W) (fun v => (ext_iso X v).trans
    (and_iff_right hX))]
  rw [hp,← hg] at ht
  subst m
  change _ = q^k * (q^(r+1)-1)*(1+q^r)
  apply mul_left_cancel₀ (show q ≠ 0 from hq.ne')
  simp only [pow_add,pow_one] at ht ⊢
  linarith

end
end OMA.Obstruction

/- Passing from frames to projective points. -/
namespace OMA.Obstruction
open S_mo_287038 Matrix Finset
noncomputable section
variable {K : Type} [Field K] {m k : ℕ}

def fr (K : Type) [Field K] (m k : ℕ) : Set (Frame K m k) := {X | pl X ≠ 0}

lemma full_mul {X : Frame K m k} (hx : pl X ≠ 0) (A : GLk K k) :
    pl (X * A.val) ≠ 0 := by rw [pl_mul]; exact smul_ne_zero (GLdet A) hx

variable [Fintype K]
lemma sz_orbit (S : Set (Frame K m k)) (hn : ∀ X ∈ S, pl X ≠ 0)
    (hs : ∀ X ∈ S, ∀ A : GLk K k, X * A.val ∈ S) :
    sz S = sz (pts S) * sz (GLk K k) := by
  simp only [sz,orbit_count S hn hs,Nat.cast_mul]

lemma fr_orbit (K : Type) [Field K] [Fintype K] (m k : ℕ) :
    sz (fr K m k) = sz (pts (fr K m k)) * sz (GLk K k) :=
  sz_orbit _ (fun _ h => h) (fun _ h A => full_mul h A)

lemma iso_orbit (K : Type) [Field K] [Fintype K] (m k : ℕ) :
    sz (isoFrames K m k) = sz (pts (isoFrames K m k)) * sz (GLk K k) := by
  apply sz_orbit _ (fun _ h => h.1)
  intro X h A
  refine ⟨full_mul h.1 A,?_⟩
  rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc A.valᵀ,h.2,mul_zero,zero_mul]

lemma cut_orbit (L : Pl K m k →ₗ[K] K) :
    sz (cutFrames L) = sz (pts (cutFrames L)) * sz (GLk K k) := by
  apply sz_orbit _ (fun _ h => h.1)
  intro X h A
  refine ⟨full_mul h.1 A,?_⟩
  rw [pl_mul,map_smul,h.2,smul_zero]

lemma gl_product (K : Type) [Field K] [Fintype K] (k : ℕ) :
    sz (GLk K k) = ∏ i : Fin k, (sz K ^ k - sz K ^ (i : ℕ)) := by
  rw [sz,Matrix.card_GL_field,Nat.cast_prod]
  apply prod_congr rfl
  intro i _
  have h : 0 < Fintype.card K := Fintype.card_pos
  rw [Nat.cast_sub (Nat.pow_le_pow_right h i.isLt.le)]
  simp [sz,Nat.card_eq_fintype_card]

lemma gl_next (K : Type) [Field K] [Fintype K] (k : ℕ) :
    sz (GLk K (k+1)) = sz (GLk K k) * sz K^k * (sz K^(k+1)-1) := by
  rw [gl_product,gl_product,Fin.prod_univ_succ]
  simp only [Fin.val_zero,pow_zero,Fin.val_succ]
  rw [mul_comm]
  congr 1
  have h : sz K ^ k = ∏ _ : Fin k, sz K := by simp
  conv_rhs => rhs; rw [h]
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [pow_succ,pow_succ,sub_mul]

lemma ext_std (X : Frame K m k) (hx : X ∈ fr K m k) :
    ct (fun v => extend X v ∈ fr K m (k+1)) = sz K^(2*m) - sz K^k := by
  have h := ct_total (fun v => v ∈ space X)
  change sz (space X) + _ = sz (Rows m → K) at h
  rw [space_sz X hx,sz_pi,show Fintype.card (Rows m) = 2*m by simp [Rows,mul_comm]] at h
  change ct (fun v => pl (extend X v) ≠ 0) = _
  rw [ct_congr (q := fun v => v ∉ space X) (fun v => (ext_full X v).trans (and_iff_right hx))]
  linarith

lemma count_next (S : Set (Frame K m k)) (T : Set (Frame K m (k+1))) (w : ℤ)
    (h : ∀ X ∈ S, ct (fun v => extend X v ∈ T) = w)
    (g : ∀ X v, extend X v ∈ T → X ∈ S) :
    sz T = sz S * w := by
  have H := ct_fiber (fun X v => extend X v ∈ T) (fun X => X ∈ S) w h
    (fun X hx v hv => hx (g X v hv))
  rw [ct_eqv (fun x : Frame K m k × Space K m => extend x.1 x.2 ∈ T) (fun X => X ∈ T) (splitFrame K m k) (fun _ => Iff.rfl)] at H
  exact H

lemma fr_next (K : Type) [Field K] [Fintype K] (m k : ℕ) :
    sz (fr K m (k+1)) = sz (fr K m k) * (sz K^(2*m) - sz K^k) :=
  count_next _ _ _ ext_std (fun X v h => ((ext_full X v).mp h).1)

end
end OMA.Obstruction

/- The two Grassmannian point counts. -/
namespace OMA.Obstruction
open S_mo_287038 Matrix Finset
variable {K : Type} [Field K] [Fintype K] {m k r : ℕ}

omit [Fintype K] in
lemma count_base (S : Set (Frame K m 0)) (h : (0 : Frame K m 0) ∈ S) :
    sz S = 1 := by
  have : Nonempty S := ⟨⟨_,h⟩⟩
  simp [sz]

lemma base_pl (K : Type) [Field K] (m : ℕ) : pl (0 : Frame K m 0) ≠ 0 := by
  let i : Coordinates m 0 := ⟨Fin.elim0,fun x => Fin.elim0 x⟩
  intro h
  have H := congrFun h i
  simp [pl,det_isEmpty] at H

lemma formula_step {x y f g : ℤ} (h : y * sz (GLk K (k+1)) = x * sz (GLk K k) *
      (sz K ^ k * (-f))) (ih : x * den (sz K) k = g) :
    y * den (sz K) (k+1) = g*f := by
  rw [gl_next] at h
  rw [den_succ,← ih]
  have hq := sz_pos K
  have hg := sz_pos (GLk K k)
  apply mul_left_cancel₀ (mul_pos hg (pow_pos hq k)).ne'
  linear_combination -den (sz K) k * h

lemma shift_num (q : ℤ) (r k : ℕ) : num q r (k+1) =
    num q (r+1) k * ((1-q^(r+1))*(1+q^r)) := by
  unfold num
  rw [prod_range_succ']
  simp only [add_zero]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [show r+(i+1) = r+1+i by omega]

lemma shift_g (q : ℤ) (r k : ℕ) : gnum q r (k+1) = gnum q (r+1) k * (1-q^(r+1)) := by
  unfold gnum
  rw [prod_range_succ']
  simp only [add_zero]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [show r+(i+1) = r+1+i by omega]

lemma iso_formula (h₂ : (2 : K) ≠ 0) (u : K) (hu : u^2 = -1) (hm : m = r+k) :
    sz (pts (isoFrames K m k)) * den (sz K) k = num (sz K) r k := by
  induction k generalizing r with
  | zero =>
    have h := iso_orbit K m 0
    rw [count_base (isoFrames K m 0) ⟨base_pl K m,by simp⟩,gl_product] at h
    simpa [den,num] using h.symm
  | succ k ih =>
    rw [shift_num]
    apply formula_step _ (ih (r := r+1) (by omega))
    rw [← iso_orbit,← iso_orbit]
    convert count_next (isoFrames K m k) (isoFrames K m (k+1)) _
      (fun X hX => ext_count h₂ u hu X hX r (by omega))
      (fun X v h => ((ext_iso X v).mp h).1) using 1
    ring

lemma grass_formula (K : Type) [Field K] [Fintype K] (hm : 2*m = r+k) :
    sz (pts (fr K m k)) * den (sz K) k = gnum (sz K) r k := by
  induction k generalizing r with
  | zero =>
    have h := fr_orbit K m 0
    rw [count_base _ (base_pl K m),gl_product] at h
    simpa [den,gnum] using h.symm
  | succ k ih =>
    rw [shift_g]
    apply formula_step _ (ih (r := r+1) (by omega))
    rw [← fr_orbit,← fr_orbit,fr_next,hm,
      show r + (k+1) = k + (r+1) by omega, pow_add]
    ring

lemma den_ne (q : ℤ) (hq : 1 < q) (k : ℕ) : den q k ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact sub_ne_zero.mpr (ne_of_lt (one_lt_pow₀ hq (by omega : i+1 ≠ 0)))

lemma gdual {q x : ℤ} (hq : 1 < q) (h : x * den q k = gnum q r k) :
    x * den q r = gnum q k r := by
  have e (a b : ℕ) : den q (a+b) = den q a * gnum q a b :=
    prod_range_add (fun i => 1-q^(i+1)) a b
  apply mul_left_cancel₀ (den_ne q hq k)
  rw [← e,add_comm k r,e,h.symm]
  ring
end OMA.Obstruction

/- Counting extensions of a frame outside the hyperplane. -/
namespace OMA.Obstruction
open S_mo_287038 Matrix Finset
noncomputable section
variable {K : Type} [Field K] {m k : ℕ}

def colForm (X : Frame K m k) : Space K m →ₗ[K] Pl K m (k+1) where
  toFun v := pl (extend X v)
  map_add' u v := by
    funext j
    simp only [pl,det_succ_column_zero,Pi.add_apply]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [extend,transpose_apply,submatrix_apply,id_eq,of_apply,Fin.cons_zero,Pi.add_apply]
    have e (w : Space K m) :
        ((extend X w).submatrix j id).submatrix i.succAbove Fin.succ =
          X.submatrix (j ∘ i.succAbove) id := by ext; simp [extend]
    simp only [extend] at e
    rw [e,e,e]
    ring
  map_smul' a v := by
    funext j
    simp only [pl,det_succ_column_zero,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    have e (w : Space K m) :
        ((extend X w).submatrix j id).submatrix i.succAbove Fin.succ =
          X.submatrix (j ∘ i.succAbove) id := by ext; simp [extend]
    rw [e,e]
    simp [extend]
    ring

lemma ext_change (X : Frame K m k) (v : Space K m) (A : GLk K k) :
    pl (extend (X * A.val) v) = A.val.det • pl (extend X v) := by
  funext j
  simp only [pl,det_succ_column_zero,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  have e (Y : Frame K m k) :
      ((extend Y v).submatrix j id).submatrix i.succAbove Fin.succ =
        Y.submatrix (j ∘ i.succAbove) id := by ext; simp [extend]
  rw [e,e,submatrix_mul X A.val _ id id Function.bijective_id,submatrix_id_id,det_mul]
  simp [extend]
  ring

def outside (L : Pl K m k →ₗ[K] K) : Set (Frame K m k) := {X | L (pl X) ≠ 0}

def active (L : Pl K m (k+1) →ₗ[K] K) : Set (Frame K m k) :=
  {X | ∃ v, L (pl (extend X v)) ≠ 0}

lemma out_full {L : Pl K m k →ₗ[K] K} {X : Frame K m k} (h : X ∈ outside L) :
    pl X ≠ 0 := fun he => h (by rw [he,map_zero])

lemma active_full (L : Pl K m (k+1) →ₗ[K] K) (X : Frame K m k) (h : X ∈ active L) :
    pl X ≠ 0 := by
  obtain ⟨v,hv⟩ := h
  exact ((ext_full X v).mp (out_full (L := L) hv)).1

variable [Fintype K]

lemma active_orbit (L : Pl K m (k+1) →ₗ[K] K) :
    sz (active L) = sz (pts (active L)) * sz (GLk K k) := by
  apply sz_orbit _ (active_full L)
  rintro X ⟨v,hv⟩ A
  refine ⟨v,?_⟩
  rw [ext_change,map_smul,smul_eq_mul]
  exact mul_ne_zero (GLdet A) hv

lemma outside_sz (L : Pl K m k →ₗ[K] K) :
    sz (outside L) = (sz (pts (fr K m k)) - sz (pts (cutFrames L))) * sz (GLk K k) := by
  have h := ct_and (fun X : Frame K m k => pl X ≠ 0) (fun X => L (pl X) = 0)
  rw [ct_congr (p := fun X => pl X ≠ 0 ∧ ¬ L (pl X) = 0)
    (q := fun X => X ∈ outside L) (fun _ => ⟨And.right,fun hx => ⟨out_full hx,hx⟩⟩)] at h
  change sz (cutFrames L) + sz (outside L) = sz (fr K m k) at h
  rw [cut_orbit,fr_orbit] at h
  rw [sub_mul]; linarith

lemma ct_nonzero {V : Type} [AddCommGroup V] [Module K V] [Finite V]
    (f : V →ₗ[K] K) (h : ∃ x, f x ≠ 0) :
    sz K * ct (fun v => f v ≠ 0) = sz V * (sz K-1) := by
  have ht := ct_total (fun v => f v = 0)
  have he := ct_linear f h 0
  linear_combination sz K * ht - he

lemma lower_raw (L : Pl K m (k+1) →ₗ[K] K) {r : ℕ} (hr : 2*m = k+r+1) :
    sz (outside L) = sz (active L) * (sz K^(k+r)*(sz K-1)) := by
  apply count_next (active L) (outside L) (sz K^(k+r)*(sz K-1)) _ (fun _ v h => ⟨v,h⟩)
  rintro X ⟨v,hv⟩
  apply mul_left_cancel₀ (sz_pos K).ne'
  have hh := ct_nonzero (L.comp (colForm X)) ⟨v,hv⟩
  rw [show sz (Space K m) = sz K^(2*m) by simp [Space,sz_pi,Rows,mul_comm],
    hr,pow_succ] at hh
  exact hh.trans (by ring)
end
end OMA.Obstruction

/- The linear form on the dual of a space of dimension one higher. -/
namespace OMA.Obstruction
open S_mo_287038 Matrix Finset
noncomputable section
variable {K : Type} [Field K] {m k : ℕ}

abbrev rowK (K : Type) (k : ℕ) := Fin (k+1) → K

def border (Y : Frame K m (k+1)) (w : rowK K k) (j : Coordinates m k) :=
  Matrix.of (Fin.cons w (fun i => Y (j i)))

def dualForm (Y : Frame K m (k+1)) : rowK K k →ₗ[K] Pl K m k where
  toFun w j := (border Y w j).det
  map_add' w z := by
    funext j
    simp only [Pi.add_apply,det_succ_row_zero]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have e (u : rowK K k) : (border Y u j).submatrix Fin.succ i.succAbove =
        Y.submatrix j i.succAbove := by ext; simp [border]
    rw [e,e,e]
    simp [border]
    ring
  map_smul' a w := by
    funext j
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,det_succ_row_zero,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    have e (u : rowK K k) : (border Y u j).submatrix Fin.succ i.succAbove =
        Y.submatrix j i.succAbove := by ext; simp [border]
    rw [e,e]
    simp [border]
    ring

def first (K : Type) [Field K] (k : ℕ) : rowK K k := Pi.single 0 1

lemma dual_first (X : Frame K m k) (v : Space K m) :
    dualForm (extend X v) (first K k) = pl X := by
  funext j
  change (border (extend X v) (first K k) j).det = _
  rw [det_succ_row_zero, Finset.sum_eq_single 0]
  · have h : (border (extend X v) (first K k) j).submatrix Fin.succ (0 : Fin (k+1)).succAbove =
        X.submatrix j id := by ext; simp [border,extend]
    rw [h]
    simp [border,first,pl]
  · intro i _ hi
    simp [border,first,hi]
  · simp

lemma dual_mul (Y : Frame K m (k+1)) (w : rowK K k) (A : GLk K (k+1)) :
    dualForm (Y * A.val) (w ᵥ* A.val) = A.val.det • dualForm Y w := by
  funext j
  have he : border (Y*A.val) (w ᵥ* A.val) j = border Y w j * A.val := by
    ext i l
    cases i using Fin.cases <;> simp [border,Matrix.mul_apply,vecMul,dotProduct]
  change (border (Y*A.val) (w ᵥ* A.val) j).det = A.val.det * (border Y w j).det
  rw [he,det_mul,mul_comm]

lemma row_action (w : rowK K k) (hw : w ≠ 0) :
    ∃ A : GLk K (k+1), first K k ᵥ* A.val = w := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
  let B := (1 : Matrix (Fin (k+1)) (Fin (k+1)) K).updateRow j w
  have hb : B.det = w j := by
    have e : (∑ i, w i • (1 : Matrix (Fin (k+1)) (Fin (k+1)) K) i) = w := by
      funext i
      simp [Finset.sum_apply,one_apply]
    have H := det_updateRow_sum (1 : Matrix (Fin (k+1)) (Fin (k+1)) K) j w
    rw [e,det_one,smul_eq_mul,mul_one] at H
    exact H
  let C := B.submatrix (Equiv.swap 0 j) id
  have hc : IsUnit C := by
    rw [isUnit_iff_isUnit_det]
    unfold C
    rw [det_permute,hb]
    apply IsUnit.mul _ (isUnit_iff_ne_zero.mpr hj)
    exact (Equiv.Perm.sign (Equiv.swap 0 j)).isUnit.map (Int.castRingHom K)
  refine ⟨hc.unit,?_⟩
  change Pi.single 0 1 ᵥ* C = w
  rw [single_one_vecMul]
  funext i
  simp [C,B]

def rightAct (m : ℕ) (A : GLk K k) : Frame K m k ≃ Frame K m k where
  toFun X := X * A.val
  invFun X := X * (A⁻¹).val
  left_inv X := by dsimp only; rw [Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]
  right_inv X := by dsimp only; rw [Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]

end
end OMA.Obstruction

/- Counting flags in spaces of dimension one higher. -/
namespace OMA.Obstruction
open S_mo_287038 Matrix Finset
noncomputable section
variable {K : Type} [Field K] {m k : ℕ}

def avoid (L : Pl K m k →ₗ[K] K) (Y : Frame K m (k+1)) (w : rowK K k) :=
  pl Y ≠ 0 ∧ L (dualForm Y w) ≠ 0

def upper (L : Pl K m k →ₗ[K] K) : Set (Frame K m (k+1)) :=
  {Y | ∃ w, avoid L Y w}

lemma avoid_mul (L : Pl K m k →ₗ[K] K) (Y : Frame K m (k+1)) (w : rowK K k)
    (A : GLk K (k+1)) : avoid L Y w ↔ avoid L (Y*A.val) (w ᵥ* A.val) := by
  unfold avoid
  rw [pl_mul,dual_mul,map_smul,smul_eq_mul]
  simp only [ne_eq,smul_eq_zero,mul_eq_zero,GLdet,false_or]

variable [Fintype K]
lemma upper_orbit (L : Pl K m k →ₗ[K] K) :
    sz (upper L) = sz (pts (upper L)) * sz (GLk K (k+1)) := by
  apply sz_orbit
  · rintro _ ⟨w,hw⟩
    exact hw.1
  · rintro Y ⟨w,hw⟩ A
    exact ⟨_, (avoid_mul L Y w A).mp hw⟩

lemma avoid_count (L : Pl K m k →ₗ[K] K) (w : rowK K k) (hw : w ≠ 0) :
    ct (fun Y => avoid L Y w) = sz (outside L) * (sz K^(2*m)-sz K^k) := by
  obtain ⟨A,rfl⟩ := row_action w hw
  rw [← ct_eqv (fun Y => avoid L Y (first K k)) (fun Y => avoid L Y (first K k ᵥ* A.val))
    (rightAct m A) (fun Y => avoid_mul L Y _ A)]
  change sz {Y | avoid L Y (first K k)} = _
  apply count_next (outside L) {Y | avoid L Y (first K k)} _
  · intro X hx
    refine Eq.trans (ct_congr (q := fun v => extend X v ∈ fr K m (k+1)) ?_) (ext_std X (out_full hx))
    intro v
    change pl (extend X v) ≠ 0 ∧ L (dualForm (extend X v) (first K k)) ≠ 0 ↔ _
    rw [dual_first,and_iff_left (show L (pl X) ≠ 0 from hx)]
    rfl
  · intro X v hv
    change L (pl X) ≠ 0
    simpa only [dual_first] using hv.2

lemma upper_raw (L : Pl K m k →ₗ[K] K) :
    sz (upper L) * (sz K^k*(sz K-1)) =
      (sz K^(k+1)-1) * (sz (outside L) * (sz K^(2*m)-sz K^k)) := by
  have h1 := ct_fiber (avoid L) (fun Y => Y ∈ upper L) (sz K^k*(sz K-1)) (by
    rintro Y ⟨w,hY,hw⟩
    apply mul_left_cancel₀ (sz_pos K).ne'
    have h := ct_nonzero (L.comp (dualForm Y)) ⟨w,hw⟩
    rw [show sz (rowK K k) = sz K^(k+1) by simp [rowK,sz_pi],pow_succ] at h
    change sz K * ct (fun w => pl Y ≠ 0 ∧ L (dualForm Y w) ≠ 0) = _
    rw [ct_congr (p := fun w => pl Y ≠ 0 ∧ L (dualForm Y w) ≠ 0)
      (q := fun w => L (dualForm Y w) ≠ 0) (fun _ => and_iff_right hY)]
    exact h.trans (by ring)) (fun _ h w hw => h ⟨w,hw⟩)
  have h2 := ct_fiber (fun w Y => avoid L Y w) (fun w => w ≠ 0)
    _ (avoid_count L) (by
      intro w hw Y
      rw [not_ne_iff.mp hw]
      simp [avoid])
  have hn : ct (fun w : rowK K k => w ≠ 0) = sz K^(k+1)-1 := by
    have ht := ct_total (fun w : rowK K k => w = 0)
    rw [ct_single,show sz (rowK K k) = sz K^(k+1) by simp [rowK,sz_pi]] at ht
    linarith
  rw [hn] at h2
  refine h1.symm.trans (Eq.trans ?_ h2)
  exact ct_eqv _ _ (Equiv.prodComm _ _) (fun _ => Iff.rfl)

end
end OMA.Obstruction

/- Combining the two flag counts and specializing the purported isomorphism. -/
namespace OMA.Obstruction
open S_mo_287038
variable {K : Type} [Field K] [Fintype K] {m k n l r : ℕ}

lemma incidence (K : Type) [Field K] [Fintype K] (hr : 2*m = k+r) :
    sz (pts (fr K m (k+1))) * (sz K^(k+1)-1) = sz (pts (fr K m k)) * (sz K^r-1) := by
  have H := fr_next K m k
  rw [fr_orbit,fr_orbit,gl_next,hr,pow_add] at H
  apply mul_left_cancel₀ (mul_pos (sz_pos (GLk K k)) (pow_pos (sz_pos K) k)).ne'
  linear_combination H

lemma lower_eq (L : Pl K m (k+1) →ₗ[K] K) (hr : 2*m = k+r+1) :
    (sz (pts (fr K m (k+1))) - sz (pts (cutFrames L))) * (sz K^(k+1)-1) =
      sz (pts (active L)) * sz K^r * (sz K-1) := by
  have H := lower_raw L hr
  rw [outside_sz,active_orbit,gl_next,pow_add] at H
  apply mul_left_cancel₀ (mul_pos (sz_pos (GLk K k)) (pow_pos (sz_pos K) k)).ne'
  linear_combination H

lemma upper_eq (L : Pl K m k →ₗ[K] K) (hr : 2*m = k+r) :
    (sz (pts (fr K m k)) - sz (pts (cutFrames L))) * (sz K^r-1) =
      sz (pts (upper L)) * sz K^k * (sz K-1) := by
  have H := upper_raw L
  rw [outside_sz,upper_orbit,gl_next,hr,pow_add] at H
  have hp := sub_pos.mpr (one_lt_pow₀ (sz_two K) (show k+1 ≠ 0 by omega))
  apply mul_left_cancel₀ (mul_pos (mul_pos (sz_pos (GLk K k)) (pow_pos (sz_pos K) k)) hp).ne'
  linear_combination -H

lemma pts_le {S : Set (Frame K m k)} (hs : ∀ X ∈ S, pl X ≠ 0) :
    sz (pts S) ≤ sz (pts (fr K m k)) := by
  have h : pts S ⊆ pts (fr K m k) := Set.image_mono (show S ⊆ fr K m k from fun _ => hs _)
  unfold sz
  exact_mod_cast Nat.card_le_card_of_injective (Set.inclusion h) (Set.inclusion_injective h)

lemma finite_obstruction (hk : 2 ≤ k) (hm : k ≤ m) (hl : 2 ≤ l) (hn : l+2 ≤ 2*n)
    (h₂ : (2 : K) ≠ 0) (u : K) (hu : u^2 = -1)
    (hbig : 2^(6*k+4*l+2) < sz K) (hq : 2 < sz K) (L : Pl K n l →ₗ[K] K) :
    Nat.card (pts (isoFrames K m k)) ≠ Nat.card (pts (cutFrames L)) := by
  intro he
  have ho := iso_formula h₂ u hu (m := m) (r := m-k) (k := k) (by omega)
  have hsz : sz (pts (isoFrames K m k)) = sz (pts (cutFrames L)) := by
    simp only [sz,he]
  rw [hsz] at ho
  have hx : 0 ≤ sz (pts (cutFrames L)) := by unfold sz; positivity
  have hg := grass_formula K (m := n) (k := l) (r := 2*n-l) (by omega)
  rcases le_total l (2*n-l) with h|h
  · cases l with
    | zero => omega
    | succ l =>
      exact flag_obstruction hq hk hl h ⟨n,by omega⟩ hbig ho hg hx
        (by unfold sz; positivity) (pts_le (active_full L))
        (lower_eq L (r := 2*n-(l+1)) (by omega))
        (incidence K (r := 2*n-(l+1)+1) (by omega))
  · have hb : 2^(6*k+4*(2*n-l)+2) < sz K :=
      lt_of_le_of_lt (pow_le_pow_right₀ (by decide) (by omega)) hbig
    have hs : ∀ X ∈ upper L, pl X ≠ 0 := by rintro _ ⟨_,hX⟩; exact hX.1
    exact flag_obstruction hq hk (by omega) h ⟨n,by omega⟩ hb ho
      (gdual (sz_two K) hg) hx (by unfold sz; positivity) (pts_le hs)
      (upper_eq L (r := 2*n-l) (by omega))
      (incidence K (r := 2*n-l) (by omega)).symm
end OMA.Obstruction

open OMA.S_mo_287038 OMA.Obstruction in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287038.main) := by
  rintro ⟨m,k,n,l,L,hk,hm,hl,hn,_,_,he⟩
  apply specialize (2^(6*k+4*l+2)+2) L he
  intro F _ hf hN h₂ u hu T
  let := Fintype.ofFinite F
  apply finite_obstruction hk hm hl hn h₂ u hu _ _ T
  · unfold sz
    exact_mod_cast (show 2^(6*k+4*l+2) < Nat.card F by omega)
  · unfold sz
    exact_mod_cast (show 2 < Nat.card F from lt_of_le_of_lt (Nat.le_add_left 2 _) hN)
