import OMAStatements.S_oeis_a401365

noncomputable section
namespace SunFour

open OMA.S_oeis_a401365 ArithmeticFunction Complex EulerProduct DirichletCharacter
open Finset Filter Asymptotics

lemma factors_le {k : ℕ} (hk : k ≠ 0) : k.primeFactorsList.length ≤ k := by
  have h := List.pow_card_le_prod k.primeFactorsList 2 fun _ hp =>
    (Nat.prime_of_mem_primeFactorsList hp).two_le
  rw [Nat.prod_primeFactorsList hk] at h
  exact Nat.lt_two_pow_self.le.trans h

lemma sign_term {k : ℕ} (hk : k ≠ 0) :
    (-1 : ℤ) ^ (k - k.primeFactorsList.length) * chi k = -(lam k * chi k) := by
  by_cases h : Odd k
  · have he : Even (k.primeFactorsList.length + k.primeFactorsList.length) := ⟨_, rfl⟩
    have e := he.neg_one_pow (α := ℤ)
    rw [pow_add] at e
    unfold lam
    calc
      _ = ((-1 : ℤ) ^ (k - k.primeFactorsList.length) *
          ((-1) ^ k.primeFactorsList.length * (-1) ^ k.primeFactorsList.length)) * chi k := by
        rw [e, mul_one]
      _ = _ := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (factors_le hk),
        h.neg_one_pow, neg_one_mul, neg_mul]
  · rw [Nat.odd_iff] at h
    simp [chi, show k % 4 ≠ 1 by omega, show k % 4 ≠ 3 by omega]

lemma sign_sum (n : ℕ) : S n = -a n := by
  rw [S, a, ← Finset.sum_neg_distrib]
  exact sum_congr rfl fun k hk => sign_term (by have := (mem_Icc.mp hk).1; omega)

lemma pos_sum (H : ∀ n : ℕ, 1 ≤ n → S n < 0) (n : ℕ) (hn : 1 ≤ n) : 1 ≤ a n := by
  have h := H n hn
  rw [sign_sum] at h
  omega

def ch : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

lemma ch_nat (k : ℕ) : ch k = (chi k : ℂ) := by
  change (ZMod.χ₄ k : ℂ) = _
  rw [ZMod.χ₄_nat_eq_if_mod_four, chi]
  split_ifs <;> first | rfl | omega

lemma ch_sq : ch ^ 2 = 1 :=
  (ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℂ)).sq_eq_one

lemma ch_ne : ch ≠ 1 := by
  intro h
  have e := ch_nat 3
  rw [h, MulChar.one_apply ((ZMod.isUnit_iff_coprime 3 4).2 (by decide))] at e
  norm_num [chi] at e

def lhom : ℕ →*₀ ℂ where
  toFun k := liouville k
  map_zero' := by simp
  map_one' := by simp [liouville_apply_one]
  map_mul' m n := by simp [liouville_apply_mul]

lemma lhom_nat {k : ℕ} (hk : k ≠ 0) : lhom k = (lam k : ℂ) := by
  change (liouville k : ℂ) = _
  rw [liouville_apply hk, cardFactors_apply, lam]

def coeff (k : ℕ) : ℂ := lhom k * ch k

lemma norm_coeff (k : ℕ) : ‖coeff k‖ ≤ 1 := by
  by_cases hk : k = 0
  · simp [coeff, hk]
  · simpa [coeff, lhom_nat hk, lam, norm_mul] using ch.norm_le_one (k : ZMod 4)

lemma partial_sum (n : ℕ) : ∑ k ∈ Icc 1 n, coeff k = (a n : ℂ) := by
  rw [a, Int.cast_sum]
  exact sum_congr rfl fun k hk => by
    rw [coeff, lhom_nat (by have := (mem_Icc.mp hk).1; omega), ch_nat, Int.cast_mul]

lemma bigO : (fun n => ∑ k ∈ Icc 1 n, ‖coeff k‖) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
  apply isBigO_of_le
  intro n
  have h := sum_le_sum (s := Icc 1 n) (fun k _ => norm_coeff k)
  simpa [Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)),
    Nat.card_Icc] using h

def integrand (s : ℂ) (x : ℝ) := (a ⌊x⌋₊ : ℂ) * (x : ℂ) ^ (-(s + 1))

lemma abel {s : ℂ} (hs : 1 < s.re) :
    LSeries coeff s = s * ∫ x in Set.Ioi (1 : ℝ), integrand s x := by
  simpa only [partial_sum, integrand] using
    LSeries_eq_mul_integral' coeff (by norm_num : (0 : ℝ) ≤ 1) hs bigO


def betaL (s : ℂ) := ch.LFunction s

def numerator (s : ℂ) := (1 - (2 : ℂ) ^ (-(2 * s))) * riemannZeta (2 * s)

lemma lhom_prime (p : Nat.Primes) : lhom p = -1 := by
  change (liouville p : ℂ) = _
  rw [liouville_apply p.property.ne_zero, cardFactors_apply_prime p.property]
  norm_num

lemma signed_product {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => (1 + ch p * (p : ℂ) ^ (-s))⁻¹) (LSeries coeff s) := by
  let f := dirichletSummandHom ch (ne_zero_of_one_lt_re hs)
  have h : Summable (fun n => ‖(lhom * f) n‖) := by
    apply (summable_dirichletSummand ch hs).of_nonneg_of_le (fun n => norm_nonneg _)
    intro n
    change ‖lhom n * f n‖ ≤ ‖f n‖
    by_cases hn : n = 0
    · simp [hn]
    · simp [lhom_nat hn, lam]
  have e : LSeries coeff s = ∑' n, (lhom * f) n := by
    apply tsum_congr
    intro n
    rw [LSeries.term_of_ne_zero' (ne_zero_of_one_lt_re hs), coeff]
    change _ = lhom n * (ch n * (n : ℂ) ^ (-s))
    rw [cpow_neg, div_eq_mul_inv, mul_assoc]
  rw [e]
  have hp := eulerProduct_completely_multiplicative_hasProd h
  refine hp.congr_fun fun p => ?_
  change _ = (1 - lhom p * (ch p * (p : ℂ) ^ (-s)))⁻¹
  rw [lhom_prime, neg_one_mul, sub_neg_eq_add]

lemma factors_four : Nat.primeFactors 4 = {2} :=
  Nat.primeFactors_prime_pow (k := 2) (by decide) Nat.prime_two

lemma euler_identity {s : ℂ} (hs : 1 < s.re) :
    LSeries coeff s * betaL s = numerator s := by
  have h2 : 1 < (2 * s).re := by norm_num; linarith
  have hp := (signed_product hs).mul (ch.LSeries_eulerProduct_hasProd hs)
  have hq := (ch ^ 2).LSeries_eulerProduct_hasProd h2
  have he : LSeries coeff s * LSeries (fun n : ℕ => ch n) s =
      LSeries (fun n : ℕ => (ch ^ 2) n) (2 * s) := by
    apply hp.unique
    refine hq.congr_fun fun p => ?_
    rw [MulChar.pow_apply' ch (by decide : (2 : ℕ) ≠ 0), ← mul_inv,
      show -(2 * s) = -s + -s by ring, cpow_add _ _ (by exact_mod_cast p.property.ne_zero)]
    congr 1
    ring
  rw [betaL, ch.LFunction_eq_LSeries hs, he, ch_sq,
    ← LFunction_eq_LSeries _ h2]
  change LFunctionTrivChar 4 (2 * s) = _
  have hn : 2 * s ≠ 1 := fun h => by rw [h, one_re] at h2; exact lt_irrefl _ h2
  rw [LFunctionTrivChar_eq_mul_riemannZeta (N := 4) hn, numerator,
    factors_four]
  simp

lemma euler_quotient {s : ℂ} (hs : 1 < s.re) :
    LSeries coeff s = numerator s / betaL s := by
  have h : betaL s ≠ 0 := by
    rw [betaL, ch.LFunction_eq_LSeries hs]
    exact ch.LSeries_ne_zero_of_one_lt_re hs
  exact (eq_div_iff h).2 (euler_identity hs)

lemma abel_product {s : ℂ} (hs : 1 < s.re) :
    (s * ∫ x in Set.Ioi (1 : ℝ), integrand s x) * betaL s = numerator s := by
  rw [← abel hs, euler_identity hs]

end SunFour
end

noncomputable section
namespace SunFour
open Complex MeasureTheory ProbabilityTheory Set Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

/-- A Taylor expansion of a Laplace transform with nonnegative argument
extends exponential integrability to real points inside the Taylor disc. -/
lemma taylor_integrable (hX : ∀ x, 0 ≤ X x) {c t r : ℝ}
    (hc : c ∈ interior (integrableExpSet X μ)) (ht : c ≤ t)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball (c : ℂ) r))
    (he : F =ᶠ[𝓝 (c : ℂ)] complexMGF X μ)
    (hb : (t : ℂ) ∈ Metric.ball (c : ℂ) r) (hne : F t ≠ 0) :
    t ∈ integrableExpSet X μ := by
  let g (n : ℕ) (x : Ω) := ((t - c) ^ n / n.factorial) * (X x ^ n * Real.exp (c * X x))
  have hg (n : ℕ) : Integrable (g n) μ :=
    (integrable_pow_mul_exp_of_mem_interior_integrableExpSet hc n).const_mul _
  have hpos (n : ℕ) (x : Ω) : 0 ≤ g n x := by
    have := hX x
    have := sub_nonneg.mpr ht
    unfold g
    positivity
  have hs : HasSum (fun n => ((∫ x, g n x ∂μ : ℝ) : ℂ)) (F t) := by
    refine (Complex.hasSum_taylorSeries_on_ball hF hb).congr_fun fun n => ?_
    rw [he.iteratedDeriv_eq n,
      iteratedDeriv_complexMGF (z := (c : ℂ)) (by simpa using hc) n]
    unfold g
    rw [integral_const_mul, ofReal_mul, ← integral_complex_ofReal]
    simp only [ofReal_mul, ofReal_pow, ofReal_exp, ofReal_div, ofReal_sub,
      ofReal_natCast, smul_eq_mul]
    ring
  have hnorm : Summable (fun n => ∫ x, ‖g n x‖ ∂μ) := by
    have hw (n : ℕ) (x : Ω) : ‖g n x‖ = g n x := Real.norm_of_nonneg (hpos n x)
    simp_rw [hw]
    exact Complex.summable_ofReal.mp hs.summable
  have hsum (x : Ω) : ∑' n, g n x = Real.exp (t * X x) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp ((t - c) * X x)).mul_right
      (Real.exp (c * X x))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, sub_mul, sub_add_cancel] at h
    refine (h.congr_fun fun n => ?_).tsum_eq
    dsimp [g]
    rw [← sub_mul, mul_pow]
    ring
  have h := hs.unique (Complex.hasSum_ofReal.mpr
    (hasSum_integral_of_summable_integral_norm hg hnorm))
  simp_rw [hsum] at h
  by_contra hbad
  apply hne
  rw [h, integral_undef hbad, ofReal_zero]

lemma transform_identity {l b : ℝ} {N D : ℂ → ℂ}
    (hN : AnalyticOnNhd ℂ N {z | z.re < b}) (hD : AnalyticOnNhd ℂ D {z | z.re < b})
    (hi : Iio b ⊆ integrableExpSet X μ)
    (he : ∀ z : ℂ, z.re < l → complexMGF X μ z * D z = N z) :
    ∀ z : ℂ, z.re < b → complexMGF X μ z * D z = N z := by
  have hM : AnalyticOnNhd ℂ (complexMGF X μ) {z | z.re < b} := by
    intro z hz
    exact analyticAt_complexMGF (interior_maximal hi isOpen_Iio hz)
  let a : ℂ := ((min b l - 1 : ℝ) : ℂ)
  have ha : a.re < min b l := sub_lt_self _ zero_lt_one
  have he' : (fun z => complexMGF X μ z * D z) =ᶠ[𝓝 a] N := by
    filter_upwards [continuous_re.continuousAt.eventually
      (gt_mem_nhds (ha.trans_le (min_le_right _ _)))] with z hz using he z hz
  exact fun _ hz => (hM.mul hD).eqOn_of_preconnected_of_eventuallyEq hN
    (convex_halfSpace_re_lt b).isPreconnected (ha.trans_le (min_le_left _ _)) he' hz

/-- Landau's argument, with the exponent written as zX. It suffices
to know that the quotient is regular and nonzero on the real interval. -/
theorem landau {l b : ℝ} {N D : ℂ → ℂ} (hX : ∀ x, 0 ≤ X x)
    (hN : AnalyticOnNhd ℂ N {z | z.re < b}) (hD : AnalyticOnNhd ℂ D {z | z.re < b})
    (hn : ∀ t : ℝ, t < b → N t ≠ 0) (hd : ∀ t : ℝ, t < b → D t ≠ 0)
    (hi : Iio l ⊆ integrableExpSet X μ)
    (he : ∀ z : ℂ, z.re < l → complexMGF X μ z * D z = N z) :
    Iio b ⊆ integrableExpSet X μ := by
  intro y hy
  by_contra hbad
  let A := (integrableExpSet X μ)ᶜ
  have hb : BddBelow A := ⟨l, fun x hx => le_of_not_gt fun h => hx (hi h)⟩
  let a := sInf A
  have ha : a < b := (csInf_le hb (show y ∈ A from hbad)).trans_lt hy
  have hleft : Iio a ⊆ integrableExpSet X μ := by
    intro x hx
    by_contra h
    exact not_le.mpr hx (csInf_le hb (show x ∈ A from h))
  have hsub : {z : ℂ | z.re < a} ⊆ {z : ℂ | z.re < b} :=
    fun _ hz => lt_trans hz ha
  have hid := transform_identity (hN.mono hsub) (hD.mono hsub) hleft he
  let F := fun z => N z / D z
  have hF : AnalyticAt ℂ F (a : ℂ) := (hN _ ha).div (hD _ ha) (hd a ha)
  obtain ⟨r, hr, hrF⟩ := Metric.mem_nhds_iff.mp hF.eventually_analyticAt
  let c := a - r / 4
  have hc : c < a := by dsimp [c]; linarith
  obtain ⟨t, ht, ht'⟩ := exists_lt_of_csInf_lt (show A.Nonempty from ⟨y,hbad⟩)
    (show sInf A < min b (a + r / 4) from lt_min ha (by change a < _; linarith))
  have hta : a ≤ t := csInf_le hb ht
  have htb := (lt_min_iff.mp ht').1
  have htr := (lt_min_iff.mp ht').2
  have hct := hc.trans_le hta
  have dist_cast (x y : ℝ) : dist (x : ℂ) (y : ℂ) = |x-y| := by
    rw [dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs]
  apply ht
  refine taylor_integrable (r := r * 3 / 4) (F := F) hX
    (interior_maximal hleft isOpen_Iio hc) hct.le ?_ ?_ ?_ (div_ne_zero (hn t htb) (hd t htb))
  · intro z hz
    have hca : dist (c : ℂ) (a : ℂ) = r / 4 := by
      rw [dist_cast, abs_of_neg (sub_neg.mpr hc)]
      dsimp [c]
      ring
    refine (show AnalyticAt ℂ F z from hrF ?_).differentiableAt.differentiableWithinAt
    rw [Metric.mem_ball]
    have := Metric.mem_ball.mp hz
    linarith [dist_triangle z (c : ℂ) (a : ℂ)]
  · have hdc : D c ≠ 0 := hd c (hc.trans ha)
    filter_upwards [(hD (c : ℂ) (hc.trans ha)).continuousAt.eventually_ne hdc,
      continuous_re.continuousAt.eventually (gt_mem_nhds (show (c : ℂ).re < a from hc))]
      with z hz hz'
    exact (div_eq_iff hz).2 (hid z hz').symm
  · rw [Metric.mem_ball, dist_cast, abs_of_pos (sub_pos.mpr hct)]
    dsimp [c]
    linarith

end SunFour
end

noncomputable section
namespace SunFour

open OMA.S_oeis_a401365 Complex MeasureTheory ProbabilityTheory DirichletCharacter
open Filter Topology
open scoped ENNReal

def logArg (x : ℝ) : ℝ := max (Real.log x) 0

def density (b : ℕ → ℤ) (x : ℝ) := ENNReal.ofReal ((b ⌊x⌋₊ : ℝ) / x)

def weightMeasure (b : ℕ → ℤ) : Measure ℝ :=
  (volume.restrict (Set.Ioi 1)).withDensity (density b)

lemma density_meas (b : ℕ → ℤ) : Measurable (density b) := by
  have hb : Measurable b := measurable_of_countable _
  unfold density
  fun_prop

lemma density_val {b : ℕ → ℤ} (hb : ∀ n, 1 ≤ n → 0 ≤ b n)
    {x : ℝ} (hx : 1 < x) : (density b x).toReal = (b ⌊x⌋₊ : ℝ) / x := by
  have h : 1 ≤ ⌊x⌋₊ := by exact Nat.le_floor (by simpa using hx.le)
  exact ENNReal.toReal_ofReal (div_nonneg (by exact_mod_cast hb _ h) (by linarith))

lemma weighted_transform {b : ℕ → ℤ} (hb : ∀ n, 1 ≤ n → 0 ≤ b n) (z : ℂ) :
    complexMGF logArg (weightMeasure b) z =
      ∫ x in Set.Ioi (1 : ℝ), (b ⌊x⌋₊ : ℂ) * (x : ℂ) ^ (z - 1) := by
  rw [complexMGF, weightMeasure,
    integral_withDensity_eq_integral_toReal_smul (density_meas b)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change 1 < x at hx
  have hx0 := zero_lt_one.trans hx
  have hn : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
  dsimp only
  rw [density_val hb hx, logArg, max_eq_left (Real.log_nonneg hx.le),
    Complex.real_smul, ofReal_div, ofReal_intCast, ofReal_log hx0.le,
    cpow_sub _ _ hn, cpow_one, cpow_def_of_ne_zero hn, mul_comm z (log _)]
  ring

def block (n : ℕ) : ℤ := if n % 4 = 1 ∨ n % 4 = 2 then 1 else 0

lemma block_sum (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, ch k = (block n : ℂ) := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih, ch_nat, ← Int.cast_add]
    congr 1
    unfold block chi
    split_ifs <;> omega

lemma block_nonneg (n : ℕ) (_ : 1 ≤ n) : 0 ≤ block n := by
  unfold block
  split <;> decide

lemma block_converges : Set.Iio 0 ⊆ integrableExpSet logArg (weightMeasure block) := by
  intro t ht
  change t < 0 at ht
  change Integrable (fun x => Real.exp (t * logArg x)) _
  rw [weightMeasure, integrable_withDensity_iff_integrable_smul'
    (density_meas block) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hint := integrableOn_Ioi_rpow_of_lt (show t - 1 < -1 by linarith) zero_lt_one
  refine hint.integrable.mono' ?_ ?_
  · have hm := density_meas block
    unfold logArg
    fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 1 < x at hx
  have hx0 := zero_lt_one.trans hx
  rw [density_val block_nonneg hx, logArg, max_eq_left (Real.log_nonneg hx.le),
    smul_eq_mul, mul_comm t, ← Real.rpow_def_of_pos hx0, Real.rpow_sub_one hx0.ne']
  unfold block
  split
  · rw [Int.cast_one, Real.norm_of_nonneg (by positivity)]
    exact le_of_eq (by ring)
  · simp only [Int.cast_zero, zero_div, zero_mul, norm_zero]
    positivity

lemma beta_initial (z : ℂ) (hz : z.re < -1) :
    complexMGF logArg (weightMeasure block) z * (-z) = betaL (-z) := by
  have h : 1 < (-z).re := by rw [neg_re]; linarith
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖ch k‖) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    apply Asymptotics.isBigO_of_le
    intro n
    have hh := Finset.sum_le_sum (s := Finset.Icc 1 n)
      (fun k _ => ch.norm_le_one (k : ZMod 4))
    simpa [Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)),
      Nat.card_Icc] using hh
  rw [betaL, ch.LFunction_eq_LSeries h, weighted_transform block_nonneg,
    LSeries_eq_mul_integral' _ (by norm_num : (0 : ℝ) ≤ 1) h hO, mul_comm]
  simp only [block_sum, show -(-z + 1) = z - 1 by ring]

lemma beta_ne_real {x : ℝ} (hx : 0 < x) : betaL x ≠ 0 := by
  have hμ : weightMeasure block ≠ 0 := by
    intro he
    have h := beta_initial (-2) (by norm_num)
    rw [he, complexMGF, integral_zero_measure, zero_mul, neg_neg, betaL] at h
    exact (ch.LFunction_ne_zero_of_one_le_re (.inl ch_ne) (by norm_num : 1 ≤ (2 : ℂ).re)) h.symm
  have hβ : AnalyticOnNhd ℂ (fun z => betaL (-z)) {z | z.re < 0} := by
    intro z _
    exact ((differentiable_LFunction ch_ne).comp differentiable_id.neg).analyticAt z
  have hd : AnalyticOnNhd ℂ (fun z => -z) {z : ℂ | z.re < 0} :=
    fun _ _ => analyticAt_id.neg
  have h := transform_identity hβ hd block_converges beta_initial ((-x : ℝ) : ℂ)
    (by simpa using hx)
  rw [complexMGF_ofReal, ofReal_neg, neg_neg] at h
  rw [← h]
  exact mul_ne_zero (ofReal_ne_zero.mpr (mgf_pos' hμ
    (integrable_of_mem_integrableExpSet (block_converges (show -x < 0 by linarith)))).ne')
    (ofReal_ne_zero.mpr hx.ne')

def topL (z : ℂ) := LFunctionTrivChar 4 (2 * -z)
def botL (z : ℂ) := -z * betaL (-z)

lemma topL_re {z : ℂ} (hz : z.re < -(1 / 2)) : 1 < (2 * -z).re := by
  norm_num
  linarith

lemma topL_ne {z : ℂ} (hz : z.re < -(1 / 2)) : topL z ≠ 0 := by
  have ht := topL_re hz
  rw [topL, LFunctionTrivChar, LFunction_eq_LSeries _ ht]
  exact LSeries_ne_zero_of_one_lt_re _ ht

lemma topL_an : AnalyticOnNhd ℂ topL {z | z.re < -(1 / 2)} := by
  have ho : IsOpen {z : ℂ | z.re < -(1 / 2)} := continuous_re.isOpen_preimage _ isOpen_Iio
  apply DifferentiableOn.analyticOnNhd _ ho
  intro z hz
  have ht := topL_re hz
  have hn : 2 * -z ≠ 1 := by
    intro h
    rw [h, one_re] at ht
    exact lt_irrefl _ ht
  exact ((differentiableAt_LFunction (1 : DirichletCharacter ℂ 4) _ (.inl hn)).comp z
    (show DifferentiableAt ℂ (fun w : ℂ => 2 * -w) z by fun_prop)).differentiableWithinAt

lemma botL_an : AnalyticOnNhd ℂ botL {z | z.re < -(1 / 2)} := by
  have hd : Differentiable ℂ botL :=
    differentiable_id.neg.mul ((differentiable_LFunction ch_ne).comp differentiable_id.neg)
  exact fun z _ => hd.analyticAt z

lemma botL_real {t : ℝ} (ht : t < -(1 / 2)) : botL t ≠ 0 := by
  rw [botL, ← ofReal_neg]
  have h : 0 < -t := by linarith
  exact mul_ne_zero (ofReal_ne_zero.mpr h.ne') (beta_ne_real h)

variable (H : ∀ n : ℕ, 1 ≤ n → S n < 0)
include H

lemma mgf_initial (z : ℂ) (hz : z.re < -1) :
    complexMGF logArg (weightMeasure a) z * botL z = topL z := by
  have h : 1 < (-z).re := by rw [neg_re]; linarith
  have ht := topL_re (z := z) (by linarith)
  have hn : 2 * -z ≠ 1 := by intro he; rw [he, one_re] at ht; exact lt_irrefl _ ht
  have ha : ∀ n, 1 ≤ n → 0 ≤ a n := fun n hn => le_trans zero_le_one (pos_sum H n hn)
  rw [botL, weighted_transform ha, ← mul_assoc, mul_comm _ (-z), topL,
    LFunctionTrivChar_eq_mul_riemannZeta (N := 4) hn, factors_four]
  simpa only [integrand, show -(-z + 1) = z - 1 by ring, numerator, Finset.prod_singleton,
    Nat.cast_ofNat] using abel_product h

lemma mgf_initial_integrable : Set.Iio (-1) ⊆ integrableExpSet logArg (weightMeasure a) := by
  intro t ht
  change t < -1 at ht
  by_contra hb
  have h := mgf_initial H (t : ℂ) ht
  rw [complexMGF_ofReal, mgf, integral_undef hb, ofReal_zero, zero_mul] at h
  exact topL_ne (z := (t : ℂ)) (by rw [ofReal_re]; linarith) h.symm

theorem mgf_integrable : Set.Iio (-(1/2)) ⊆ integrableExpSet logArg (weightMeasure a) :=
  landau (fun _ => le_max_right _ _) topL_an botL_an
    (fun _ ht => topL_ne ht) (fun _ ht => botL_real ht)
    (mgf_initial_integrable H) (mgf_initial H)

theorem mgf_identity (z : ℂ) (hz : z.re < -(1 / 2)) :
    complexMGF logArg (weightMeasure a) z * botL z = topL z :=
  transform_identity topL_an botL_an (mgf_integrable H) (mgf_initial H) z hz

theorem beta_zero_free {s : ℂ} (hs : 1 / 2 < s.re) : betaL s ≠ 0 := by
  have hz : (-s).re < -(1/2) := by rw [neg_re]; linarith
  intro h
  apply topL_ne hz
  rw [← mgf_identity H _ hz, botL, neg_neg, h, mul_zero, mul_zero]

theorem mgf_bound {z : ℂ} (hz : z.re < -(1 / 2)) :
    ‖topL z / botL z‖ ≤ (topL z.re / botL z.re).re := by
  have hn : botL z ≠ 0 := right_ne_zero_of_mul
    ((mgf_identity H z hz).symm ▸ topL_ne hz)
  rw [← mgf_identity H _ hz, mul_div_cancel_right₀ _ hn, ← mgf_identity H (z.re : ℂ) hz,
    mul_div_cancel_right₀ _ (botL_real hz), re_complexMGF_ofReal]
  exact norm_complexMGF_le_mgf

end SunFour
end

noncomputable section
namespace SunFour
open OMA.S_oeis_a401365 Complex ProbabilityTheory DirichletCharacter Filter Topology

def line (t : ℝ) : ℂ := 1 / 2 + t * I
def moment (s : ℂ) := complexMGF logArg (weightMeasure a) (-s)
def poleNum (s : ℂ) := LFunctionTrivChar 4 (2 * s)
def mainTerm := 1 / (2 * betaL (1 / 2))

lemma line_re (t : ℝ) : (line t).re = 1 / 2 := by simp [line]
lemma line_ne (t : ℝ) : line t ≠ 0 :=
  ne_zero_of_re_pos (by rw [line_re]; norm_num)

lemma line_off {t : ℝ} (ht : t ≠ 0) : 2 * line t ≠ 1 := by
  intro h
  have hi := congrArg Complex.im h
  norm_num [line] at hi
  exact ht (by linarith)

lemma poleNum_cont {t : ℝ} (ht : t ≠ 0) : ContinuousAt poleNum (line t) :=
  ((differentiableAt_LFunction (1 : DirichletCharacter ℂ 4) _
    (.inl (line_off ht))).comp (line t)
      (show DifferentiableAt ℂ (fun s : ℂ => 2 * s) (line t) by fun_prop)).continuousAt

lemma poleNum_ne {t : ℝ} (ht : t ≠ 0) : poleNum (line t) ≠ 0 :=
  (1 : DirichletCharacter ℂ 4).LFunction_ne_zero_of_one_le_re (.inr (line_off ht))
    (by norm_num [line_re])

lemma beta_cont : Continuous betaL := (differentiable_LFunction ch_ne).continuous

lemma beta_center : betaL (1/2) ≠ 0 := by
  simpa using beta_ne_real (show (0 : ℝ) < 1/2 by norm_num)

lemma shift_lim (s : ℂ) : Tendsto (fun x : ℝ => s + (x : ℂ)) (𝓝[>] 0) (𝓝 s) := by
  simpa using (tendsto_const_nhds (x := s)).add
    (continuous_ofReal.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto

lemma slope_lim {s : ℂ} (h : betaL s = 0) :
    Tendsto (fun x : ℝ => (x : ℂ)⁻¹ * betaL (s + x)) (𝓝[>] 0) (𝓝 (deriv betaL s)) := by
  have hd : DifferentiableAt ℂ betaL s := differentiable_LFunction ch_ne s
  have hc : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (continuous_ofReal.continuousWithinAt
      (x := 0) (s := Set.Ioi 0)).tendsto, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx using ofReal_ne_zero.mpr (ne_of_gt hx)
  simpa only [Function.comp_def, h, sub_zero, smul_eq_mul] using
    hd.hasDerivAt.tendsto_slope_zero.comp hc

lemma line_shift (t : ℝ) {x : ℝ} (hx : 0 < x) : 1/2 < (line t + x).re := by
  rw [add_re, line_re, ofReal_re]
  linarith

lemma moment_norm (t x : ℝ) : ‖moment (line t + x)‖ ≤ ‖moment (1/2 + x)‖ := by
  have h := norm_complexMGF_le_mgf (X := logArg) (μ := weightMeasure a)
    (z := -(line t + x))
  rw [← re_complexMGF_ofReal, neg_re, add_re, line_re, ofReal_re] at h
  push_cast at h
  exact h.trans (re_le_norm _)

variable (H : ∀ n : ℕ, 1 ≤ n → S n < 0)
include H

lemma moment_eq {s : ℂ} (hs : 1/2 < s.re) :
    moment s * (s * betaL s) = poleNum s := by
  have h := mgf_identity H (-s) (by rw [neg_re]; linarith)
  simpa only [topL, botL, neg_neg, poleNum, moment] using h

theorem residue_center :
    Tendsto (fun x : ℝ => (x : ℂ) * moment (1/2 + x)) (𝓝[>] 0) (𝓝 mainTerm) := by
  let f (x : ℝ) : ℂ := 1/2 + x
  have hf : Tendsto f (𝓝[>] 0) (𝓝 (1/2 : ℂ)) := shift_lim _
  have h2 : Tendsto (fun x => 2 * f x) (𝓝[>] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using hf.const_mul 2
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 0 < x at hx
    change 2 * f x ≠ 1
    intro e
    have h := congrArg Complex.re e
    norm_num [f] at h
    linarith
  have hnum := (LFunctionTrivChar_residue_one (N := 4)).comp h2
  rw [factors_four, Finset.prod_singleton, Nat.cast_ofNat] at hnum
  have hden := (hf.mul (beta_cont.continuousAt.tendsto.comp hf)).const_mul 2
  have ht := hnum.div hden (by exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) beta_center))
  have hv : (1 - (2 : ℂ)⁻¹) / (2 * (1/2 * betaL (1/2))) = mainTerm := by
    unfold mainTerm
    ring
  rw [hv] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hs : 1/2 < (f x).re := by
    change 0 < x at hx
    norm_num [f]
    linarith
  change (2 * f x - 1) * poleNum (f x) / (2 * (f x * betaL (f x))) = x * moment (f x)
  rw [← moment_eq H hs]
  have hn := beta_zero_free H hs
  have hne := ne_zero_of_re_pos (lt_trans (by norm_num) hs)
  have he : 2 * f x - 1 = 2 * (x : ℂ) := by unfold f; ring
  rw [he]
  field_simp

theorem simple_zero {t : ℝ} (ht : t ≠ 0) (h : betaL (line t) = 0) :
    deriv betaL (line t) ≠ 0 := by
  intro he
  have hu := ((poleNum_cont ht).tendsto.comp (shift_lim (line t))).norm
  have hv := (residue_center H).norm.mul ((shift_lim (line t)).norm.mul (slope_lim h).norm)
  have hle : ‖poleNum (line t)‖ ≤ ‖mainTerm‖ *
      (‖line t‖ * ‖deriv betaL (line t)‖) := by
    refine le_of_tendsto_of_tendsto hu hv ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 0 < x at hx
    simp only [Function.comp_apply, ← moment_eq H (line_shift t hx), norm_mul, norm_inv]
    have hnx : ‖(x : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (ofReal_ne_zero.mpr hx.ne')
    calc
      _ ≤ ‖moment (1/2 + x)‖ * (‖line t + x‖ * ‖betaL (line t + x)‖) :=
        mul_le_mul_of_nonneg_right (moment_norm t x) (by positivity)
      _ = _ := by field_simp
  rw [he, norm_zero, mul_zero, mul_zero] at hle
  exact (poleNum_ne ht) (norm_le_zero_iff.mp hle)


def residue (t : ℝ) : ℂ :=
  if t = 0 then mainTerm else
    if betaL (line t) = 0 then poleNum (line t) / (line t * deriv betaL (line t)) else 0

theorem residue_limit (t : ℝ) :
    Tendsto (fun x : ℝ => (x : ℂ) * moment (line t + x)) (𝓝[>] 0) (𝓝 (residue t)) := by
  by_cases ht : t = 0
  · subst t
    simpa [line, residue] using residue_center H
  rw [residue, if_neg ht]
  have hu := (poleNum_cont ht).tendsto.comp (shift_lim (line t))
  by_cases he : betaL (line t) = 0
  · rw [if_pos he]
    have hd := (shift_lim (line t)).mul (slope_lim he)
    refine (hu.div hd (mul_ne_zero (line_ne t) (simple_zero H ht he))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hz := line_shift t hx
    have hn := beta_zero_free H hz
    have hs := ne_zero_of_re_pos (lt_trans (by norm_num) hz)
    have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hx)
    simp only [Pi.div_apply, Function.comp_apply, ← moment_eq H hz]
    field_simp
  · rw [if_neg he]
    have hd := (shift_lim (line t)).mul (beta_cont.continuousAt.tendsto.comp (shift_lim (line t)))
    have hx : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuous_ofReal.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
    have hlim := hx.mul (hu.div hd (mul_ne_zero (line_ne t) he))
    rw [zero_mul] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx'
    have hz := line_shift t hx'
    have hn := mul_ne_zero (ne_zero_of_re_pos (lt_trans (by norm_num) hz)) (beta_zero_free H hz)
    simp only [Pi.div_apply, Function.comp_apply, ← moment_eq H hz, mul_div_cancel_right₀ _ hn]

end SunFour
end

noncomputable section
namespace SunFour
open OMA.S_oeis_a401365 Complex DirichletCharacter Metric
open scoped NNReal

lemma primitive_four : ch.IsPrimitive := by
  rw [isPrimitive_def]
  by_contra hn
  have hd := ch.conductor_dvd_level
  have h2 : ch.conductor ∣ 2 := by
    have hu := Nat.le_of_dvd (by decide : 0 < 4) hd
    generalize ch.conductor = n at hd hn hu ⊢
    interval_cases n <;> norm_num at *
  obtain ⟨hd', ψ, he⟩ := ch.factorsThrough_conductor.mono ch h2 (by decide : 2 ∣ 4)
  have ha : IsCoprime (3 : ℤ) (4 : ℕ) := ⟨-1,1,by norm_num⟩
  have h := changeLevel_eq_cast_of_dvd' ψ hd' ha
  rw [← he, show ((3 : ℤ) : ZMod 2) = 1 by decide, map_one,
    show ((3 : ℤ) : ZMod 4) = ((3 : ℕ) : ZMod 4) by decide, ch_nat] at h
  norm_num [chi] at h

lemma on_line (H : ∀ n : ℕ, 1 ≤ n → S n < 0) {s : ℂ} (hs : 0 < s.re)
    (h : betaL s = 0) : s.re = 1/2 := by
  refine le_antisymm (le_of_not_gt fun e => beta_zero_free H e h) (le_of_not_gt fun e => ?_)
  have hg : ch.gammaFactor s ≠ 0 := by
    rcases ch.even_or_odd with he | ho
    · rw [he.gammaFactor_def]
      exact Gammaℝ_ne_zero_of_re_pos hs
    · rw [ho.gammaFactor_def]
      exact Gammaℝ_ne_zero_of_re_pos (by rw [add_re, one_re]; linarith)
  rw [betaL, LFunction_eq_completed_div_gammaFactor _ _ (.inr (by decide)),
    div_eq_zero_iff] at h
  have hi : ch⁻¹ = ch := inv_eq_of_mul_eq_one_right (by rw [← sq, ch_sq])
  apply beta_zero_free H (s := 1 - s) (by rw [sub_re, one_re]; linarith)
  rw [betaL, LFunction_eq_completed_div_gammaFactor _ _ (.inr (by decide)),
    primitive_four.completedLFunction_one_sub, hi, h.resolve_right hg, mul_zero, zero_div]

lemma deriv_disk {c d : ℂ} {r B : ℝ}
    (hb : ∀ z ∈ closedBall c r, ‖deriv betaL z - d‖ ≤ B)
    {x y : ℂ} (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
    ‖(betaL y - d*y) - (betaL x - d*x)‖ ≤ B * ‖y-x‖ := by
  have hd (z : ℂ) : HasDerivAt (fun v => betaL v - d*v) (deriv betaL z - d) z := by
    have h : DifferentiableAt ℂ betaL z := differentiable_LFunction ch_ne z
    simpa using! h.hasDerivAt.sub ((hasDerivAt_id' z).const_mul d)
  exact (convex_closedBall c r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hd z).hasDerivWithinAt) hb hx hy

lemma unique_disk {c d : ℂ} {r B : ℝ}
    (hb : ∀ z ∈ closedBall c r, ‖deriv betaL z - d‖ ≤ B) (hlt : B < ‖d‖)
    {x y : ℂ} (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r)
    (hz : betaL x = 0) (hw : betaL y = 0) : x = y := by
  have h := deriv_disk hb hx hy
  rw [hz, hw, show (0 - d*y) - (0 - d*x) = -(d*(y-x)) by ring, norm_neg, norm_mul] at h
  by_contra he
  exact (mul_lt_mul_of_pos_right hlt (norm_sub_pos_iff.mpr (Ne.symm he))).not_ge h

/-- A small value at the center and a derivative close to d on the disc
give a zero by the contraction principle. -/
lemma zero_disk {c d : ℂ} {r : ℝ} (hr : 0 < r) (hd : d ≠ 0)
    (hc : ‖betaL c‖ ≤ ‖d‖ * (r/2))
    (hb : ∀ z ∈ closedBall c r, ‖deriv betaL z - d‖ ≤ ‖d‖ / 2) :
    ∃ z ∈ closedBall c r, betaL z = 0 := by
  let f (z : ℂ) := z - betaL z / d
  have hd' := norm_pos_iff.mpr hd
  have hl (x y : ℂ) (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
      dist (f x) (f y) ≤ (1/2 : ℝ) * dist x y := by
    rw [dist_eq_norm, dist_eq_norm, show f x - f y =
      ((betaL y - d*y) - (betaL x - d*x))/d by unfold f; field_simp; ring,
      norm_div, div_le_iff₀ hd', norm_sub_rev x y]
    exact (deriv_disk hb hx hy).trans_eq (by ring)
  have h0 := mem_closedBall_self hr.le (x := c)
  have hfc : dist (f c) c ≤ r/2 := by
    rw [dist_eq_norm, show f c - c = -(betaL c / d) by unfold f; ring, norm_neg,
      norm_div, div_le_iff₀ hd', mul_comm]
    exact hc
  have hm : Set.MapsTo f (closedBall c r) (closedBall c r) := by
    intro x hx
    rw [mem_closedBall]
    linarith [dist_triangle (f x) (f c) c, hl x c hx h0, mem_closedBall.mp hx]
  have hcon : ContractingWith (1/2 : ℝ≥0) (hm.restrict f _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (f x) (f y) ≤ ((1/2 : ℝ≥0) : ℝ) * dist (x : ℂ) y
    simpa using hl x y x.property y.property
  obtain ⟨z,hz,he,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hm hcon h0 (edist_ne_top _ _)
  exact ⟨z,hz,(div_eq_zero_iff.mp (sub_eq_self.mp he)).resolve_right hd⟩

lemma line_dist (s t : ℝ) : dist (line s) (line t) = |s-t| := by
  rw [dist_eq_norm, line, line, add_sub_add_left_eq_sub, ← sub_mul, norm_mul, norm_I,
    mul_one, ← ofReal_sub, norm_real, Real.norm_eq_abs]

theorem localized (H : ∀ n : ℕ, 1 ≤ n → S n < 0) {t r : ℝ} {d : ℂ}
    (hr : 0 < r) (hs : r < 1/2) (hd : d ≠ 0)
    (hc : ‖betaL (line t)‖ ≤ ‖d‖ * (r/2))
    (hb : ∀ z ∈ closedBall (line t) r, ‖deriv betaL z - d‖ ≤ ‖d‖ / 2) :
    ∃ y : ℝ, |y-t| ≤ r ∧ betaL (line y) = 0 := by
  obtain ⟨z,hz,h⟩ := zero_disk hr hd hc hb
  have hp : 0 < z.re := by
    have h' := abs_re_le_norm (z - line t)
    rw [sub_re, line_re] at h'
    rw [mem_closedBall, dist_eq_norm] at hz
    linarith [(abs_le.mp (h'.trans hz)).1]
  have he : z = line z.im := by
    conv_lhs => rw [← re_add_im z]
    rw [on_line H hp h, line]
    push_cast
    rfl
  refine ⟨z.im, ?_, by rwa [← he]⟩
  rwa [← line_dist, ← he, ← mem_closedBall]


/-- Combine small discs and exclusion tests on the intervening cells.
A cell containing a zero must fit into a uniqueness disc which also
contains the corresponding small disc. -/
theorem localize_family (H : ∀ n : ℕ, 1 ≤ n → S n < 0) {ι : Type*}
    (c d : ι → ℝ) (v : ι → ℂ) (T : ℝ)
    (hr : ∀ i, 0 < d i ∧ d i < 1/2) (hp : ∀ i, d i < c i)
    (hsep : ∀ i j, i ≠ j → d i + d j < |c i - c j|)
    (hv : ∀ i, v i ≠ 0)
    (hsmall : ∀ i, ‖betaL (line (c i))‖ ≤ ‖v i‖ * (d i/2))
    (hder : ∀ i, ∀ z ∈ closedBall (line (c i)) (d i),
      ‖deriv betaL z - v i‖ ≤ ‖v i‖ / 2)
    (hcover : ∀ t : ℝ, 0 < t → t < T → betaL (line t) = 0 →
      ∃ (i : ι) (m R B : ℝ) (w : ℂ), |t-m| ≤ R ∧ |c i-m| + d i ≤ R ∧
      B < ‖w‖ ∧ ∀ z ∈ closedBall (line m) R, ‖deriv betaL z - w‖ ≤ B) :
    ∃ γ : ι → ℝ, Function.Injective γ ∧ (∀ i, 0 < γ i) ∧
      (∀ t : ℝ, 0 < t → t < T → betaL (line t) = 0 → ∃ i, γ i = t) ∧
      (∀ i, |γ i-c i| ≤ d i ∧ betaL (line (γ i)) = 0) := by
  choose γ hγ hz using fun i =>
    localized H (hr i).1 (hr i).2 (hv i) (hsmall i) (hder i)
  refine ⟨γ, ?_, ?_, ?_, fun i => ⟨hγ i, hz i⟩⟩
  · intro i j e
    by_contra hne
    have h := abs_sub_le (c i) (γ i) (c j)
    rw [abs_sub_comm (c i) (γ i), e] at h
    have h' := hγ i
    rw [e] at h'
    linarith [hγ j, hsep i j hne]
  · intro i
    linarith [hp i, (abs_le.mp (hγ i)).1]
  · intro t ht ht' he
    obtain ⟨i,m,R,B,w,hm,hi,hw,hb⟩ := hcover t ht ht' he
    have hy : line (γ i) ∈ closedBall (line m) R := by
      rw [mem_closedBall, line_dist]
      linarith [abs_sub_le (γ i) (c i) m, hγ i]
    have hx : line t ∈ closedBall (line m) R := by rwa [mem_closedBall, line_dist]
    have e := unique_disk hb hw hy hx (hz i) he
    exact ⟨i, by simpa [line] using congrArg Complex.im e⟩

end SunFour
end

noncomputable section
namespace SunFour
open OMA.S_oeis_a401365 Complex ProbabilityTheory MeasureTheory Filter Topology Finset
open scoped ComplexConjugate

def osc (u t : ℝ) := exp (t * u * I)

lemma osc_sub (u t r : ℝ) : osc u (t-r) = osc u t * conj (osc u r) := by
  unfold osc
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_mul, conj_ofReal, conj_I, ofReal_sub]
  congr 1
  ring

lemma kernel_factor (u x y t : ℝ) :
    osc u t * exp (-(line t + x) * y) =
      (Real.exp (-(1/2 + x) * y) : ℂ) * osc (u - y) t := by
  unfold osc line
  rw [ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  push_cast
  congr 1
  ring

lemma kernel_sum_nonneg (s : Finset ℝ) (u x y : ℝ) :
    0 ≤ (∑ p ∈ s ×ˢ s, osc u (p.1 - p.2) *
      exp (-(line (p.1 - p.2) + x) * y)).re := by
  let b := ∑ t ∈ s, osc (u-y) t
  have h : ∑ p ∈ s ×ˢ s, osc (u-y) (p.1 - p.2) = b * conj b := by
    unfold b
    rw [Finset.sum_product, map_sum, Finset.sum_mul]
    simp only [osc_sub, Finset.mul_sum]
  simp_rw [kernel_factor]
  rw [← Finset.mul_sum, h, mul_conj, ← ofReal_mul, ofReal_re]
  exact mul_nonneg (Real.exp_pos _).le (normSq_nonneg _)

variable (H : ∀ n : ℕ, 1 ≤ n → S n < 0)
include H

lemma moment_positive (s : Finset ℝ) (u : ℝ) {x : ℝ} (hx : 0 < x) :
    0 ≤ (∑ p ∈ s ×ˢ s, osc u (p.1 - p.2) * moment (line (p.1 - p.2) + x)).re := by
  let f (p : ℝ × ℝ) (v : ℝ) :=
    osc u (p.1 - p.2) * exp (-(line (p.1 - p.2) + x) * logArg v)
  have hf (p : ℝ × ℝ) (_ : p ∈ s ×ˢ s) : Integrable (f p) (weightMeasure a) := by
    apply Integrable.const_mul
    apply integrable_cexp_mul_of_re_mem_interior_integrableExpSet
    apply interior_maximal (mgf_integrable H) isOpen_Iio
    rw [Set.mem_Iio, neg_re]
    exact neg_lt_neg (line_shift _ hx)
  have h := integral_nonneg (μ := weightMeasure a) (f := fun v =>
    RCLike.re (∑ p ∈ s ×ˢ s, f p v)) (fun v => kernel_sum_nonneg s u x (logArg v))
  rw [integral_re (integrable_finsetSum _ hf), integral_finsetSum _ hf] at h
  simp only [f, integral_const_mul] at h
  exact h

lemma residue_positive (s : Finset ℝ) (u : ℝ) :
    0 ≤ ∑ p ∈ s ×ˢ s, (osc u (p.1 - p.2) * residue (p.1 - p.2)).re := by
  have hlim := tendsto_finsetSum (s ×ˢ s) (fun p _ =>
    (continuous_re.tendsto _).comp ((residue_limit H (p.1 - p.2)).const_mul (osc u (p.1 - p.2))))
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 0 < x at hx
  have h := mul_nonneg hx.le (moment_positive H s u hx)
  rw [← re_ofReal_mul, Finset.mul_sum, Complex.re_sum] at h
  simpa only [Function.comp_apply, mul_left_comm (x : ℂ)] using h

def tent (T t : ℝ) := max (T - |t|) 0
def segment (T i j : ℝ) := Set.Icc (max i j) (min (i + T) (j + T))

omit H in
lemma segment_measure (T i j : ℝ) :
    volume.real (segment T i j) = tent T (i - j) := by
  rw [segment, Real.volume_real_Icc, tent]
  congr 1
  rcases le_total i j with h | h
  · rw [max_eq_right h, min_eq_left (by linarith), abs_of_nonpos (by linarith)]
    ring
  · rw [max_eq_left h, min_eq_right (by linarith), abs_of_nonneg (by linarith)]
    ring

omit H in
lemma window_positive (K : ℝ → ℝ)
    (hp : ∀ s : Finset ℝ, 0 ≤ ∑ p ∈ s ×ˢ s, K (p.1 - p.2))
    (s : Finset ℝ) (T : ℝ) : 0 ≤ ∑ p ∈ s ×ˢ s, tent T (p.1 - p.2) * K (p.1 - p.2) := by
  classical
  let f (p : ℝ × ℝ) := (segment T p.1 p.2).indicator (fun _ => K (p.1 - p.2))
  have hi (p : ℝ × ℝ) (_ : p ∈ s ×ˢ s) : Integrable (f p) := by
    apply (integrable_indicator_iff measurableSet_Icc).mpr
    exact integrableOn_const (by exact measure_Icc_lt_top.ne)
  have hv (p : ℝ × ℝ) :
      (∫ x, f p x) = tent T (p.1 - p.2) * K (p.1 - p.2) := by
    rw [← segment_measure, ← smul_eq_mul]
    exact integral_indicator_const _ measurableSet_Icc
  simp_rw [← hv]
  rw [← integral_finsetSum _ hi]
  apply integral_nonneg
  intro x
  let A := s.filter (fun i => i ≤ x ∧ x ≤ i + T)
  have hA : A ×ˢ A = (s ×ˢ s).filter (fun p => x ∈ segment T p.1 p.2) := by
    ext p
    simp only [A, segment, mem_product, mem_filter, Set.mem_Icc, max_le_iff, le_min_iff]
    tauto
  have h := hp A
  rw [hA, Finset.sum_filter] at h
  simpa only [f, Set.indicator, Pi.zero_apply] using h

def score (T u t : ℝ) := tent T t * (osc u t * residue t).re

theorem score_positive (T u : ℝ) (s : Finset ℝ) :
    0 ≤ ∑ p ∈ s ×ˢ s, score T u (p.1 - p.2) :=
  window_positive (fun t => (osc u t * residue t).re) (fun a => residue_positive H a u) s T

end SunFour
end


noncomputable section
namespace SunFour
open Finset Filter
open scoped Pointwise

/-- Simultaneous finite progressions in all the specified directions.
Different choices of coefficients may represent the same real number. -/
def box (E : Finset ℝ) (n : ℕ) : Finset ℝ :=
  ∑ t ∈ E, (range (n+1)).image (fun k : ℕ => (k : ℝ) * t)

lemma box_props (E : Finset ℝ) (n : ℕ) :
    0 ∈ box E n ∧ box E n ⊆ box E (n+1) ∧
    (∀ y ∈ box E n, ∀ t ∈ E, t + y ∈ box E (n+1)) ∧
    (box E n).card ≤ (n+1)^E.card := by
  induction E using Finset.induction_on with
  | empty => simp [box]
  | @insert a E ha ih =>
    obtain ⟨h0, hm, hs, hc⟩ := ih
    have hbox (m : ℕ) : box (insert a E) m =
        (range (m+1)).image (fun k : ℕ => (k : ℝ) * a) + box E m := by
      simp only [box, sum_insert ha]
    rw [hbox, hbox]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact mem_add.mpr ⟨0, mem_image.mpr ⟨0, by simp, by simp⟩, 0, h0, zero_add _⟩
    · intro x hx
      obtain ⟨_, hu, y, hy, rfl⟩ := mem_add.mp hx
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hu
      exact add_mem_add (mem_image.mpr ⟨k, mem_range.mpr (by
        have := mem_range.mp hk
        omega), rfl⟩) (hm hy)
    · intro x hx t ht
      obtain ⟨_, hu, y, hy, rfl⟩ := mem_add.mp hx
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hu
      have hl := mem_range.mp hk
      rcases mem_insert.mp ht with rfl | ht
      · exact mem_add.mpr ⟨_, mem_image.mpr ⟨k+1, mem_range.mpr (by omega), rfl⟩, y,
          hm hy, by push_cast; ring⟩
      · exact mem_add.mpr ⟨_, mem_image.mpr ⟨k, mem_range.mpr (by omega), rfl⟩,
          _, hs y hy t ht, by ring⟩
    · rw [card_insert_of_notMem ha, pow_succ']
      exact card_add_le.trans (Nat.mul_le_mul (card_image_le.trans (by simp)) hc)

lemma full_row (E C : Finset ℝ) (K : ℝ → ℝ) (hk : ∀ t, t ∉ E → K t = 0) (y : ℝ)
    (h : ∀ t ∈ E, t + y ∈ C) :
    ∑ x ∈ C, K (x-y) = ∑ t ∈ E, K t := by
  have hb : E.image (· + y) ⊆ C := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact h t ht
  rw [← Finset.sum_subset hb, Finset.sum_image (by
    intro x _ z _ h'
    exact add_right_cancel h')]
  · simp
  · intro x _ hx
    exact hk _ (fun h' => hx (mem_image.mpr ⟨x-y,h',sub_add_cancel _ _⟩))

lemma row_lower (E B : Finset ℝ) (K : ℝ → ℝ) (hk : ∀ t, t ∉ E → K t = 0) (x : ℝ) :
    -(∑ t ∈ E, |K t|) ≤ ∑ y ∈ B, K (x-y) := by
  have h : (∑ y ∈ B, |K (x-y)|) ≤ ∑ t ∈ E, |K t| := by
    let A := B.image (x - ·)
    have he : ∑ t ∈ A, |K t| = ∑ y ∈ B, |K (x-y)| :=
      Finset.sum_image (by intro a _ b _ hab; exact sub_right_inj.mp hab)
    rw [← he]
    calc
      _ ≤ ∑ t ∈ A ∪ E, |K t| :=
        sum_le_sum_of_subset_of_nonneg subset_union_left (by intros; positivity)
      _ = _ := (sum_subset subset_union_right fun t _ ht => by rw [hk t ht, abs_zero]).symm
  exact (neg_le_neg h).trans (by rw [← sum_neg_distrib]; exact sum_le_sum fun _ _ => neg_abs_le _)

lemma box_boundary (E : Finset ℝ) (K : ℝ → ℝ) (hk : ∀ t, t ∉ E → K t = 0)
    (hp : ∀ s : Finset ℝ, 0 ≤ ∑ p ∈ s ×ˢ s, K (p.1 - p.2)) (n : ℕ) :
    -(((box E (n+1)).card : ℝ) - (box E n).card) * (∑ t ∈ E, |K t|) ≤
      (box E n).card * (∑ t ∈ E, K t) := by
  let B := box E n
  let C := box E (n+1)
  have hm : B ⊆ C := (box_props E n).2.1
  have hs : ∀ y ∈ B, ∀ t ∈ E, t + y ∈ C := (box_props E n).2.2.1
  have hf : ∑ x ∈ C, ∑ y ∈ B, K (x-y) = (B.card : ℝ) * (∑ t ∈ E, K t) := by
    rw [sum_comm]
    calc
      _ = ∑ _y ∈ B, ∑ t ∈ E, K t := sum_congr rfl fun y hy => full_row E C K hk y (hs y hy)
      _ = _ := by simp
  have hh := hp B
  rw [Finset.sum_product] at hh
  rw [← hf, ← Finset.sum_sdiff hm]
  apply le_add_of_le_of_nonneg _ hh
  have he := sum_le_sum (s := C \ B) fun x _ => row_lower E B K hk x
  rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hm, Nat.cast_sub (card_le_card hm),
    mul_neg, ← neg_mul] at he
  exact he

lemma finite_PD (E : Finset ℝ) (K : ℝ → ℝ) (hk : ∀ t, t ∉ E → K t = 0)
    (hp : ∀ s : Finset ℝ, 0 ≤ ∑ p ∈ s ×ˢ s, K (p.1 - p.2)) :
    0 ≤ ∑ t ∈ E, K t := by
  by_contra! h
  let M := ∑ t ∈ E, |K t|
  let S := ∑ t ∈ E, K t
  have hm : 0 < M := (abs_pos.mpr h.ne).trans_le (abs_sum_le_sum_abs _ _)
  let r := 1 + (-S) / M
  have hr : 1 < r := lt_add_of_pos_right _ (div_pos (neg_pos.mpr h) hm)
  have hg (n : ℕ) : r ^ n ≤ ((box E n).card : ℝ) := by
    induction n with
    | zero =>
      rw [pow_zero]
      exact_mod_cast (card_pos.mpr ⟨0,(box_props E 0).1⟩)
    | succ n ih =>
      rw [pow_succ]
      refine (mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ r)).trans ?_
      have hb : -(((box E (n+1)).card : ℝ) - (box E n).card) * M ≤ (box E n).card * S :=
        box_boundary E K hk hp n
      rw [show r = 1 + -S / M from rfl, mul_add, mul_one, ← mul_div_assoc,
        ← le_sub_iff_add_le', div_le_iff₀ hm]
      linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨m, hm'⟩ := ((isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) E.card hr).bound
    (show 0 < 1/(2*r) by positivity)).and
      (eventually_ge_atTop 1) |>.exists
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by have := hm'.2; omega)
  have hh : r ^ m ≤ ((m+1 : ℕ) : ℝ) ^ E.card :=
    (hg m).trans (by exact_mod_cast (box_props E m).2.2.2)
  have he := hm'.1
  simp only [Real.norm_of_nonneg (show 0 ≤ ((m+1 : ℕ) : ℝ)^E.card by positivity),
    Real.norm_of_nonneg (show 0 ≤ r^m * r by positivity), pow_succ r] at he
  have he' : 1/(2*r) * (r^m*r) = r^m / 2 := by field_simp
  rw [he'] at he
  linarith [pow_pos hr0 m]

open OMA.S_oeis_a401365

theorem ingham (H : ∀ n : ℕ, 1 ≤ n → S n < 0) (E : Finset ℝ) (T u : ℝ)
    (h0 : 0 ∈ E) (hzeros : ∀ t : ℝ, |t| < T → betaL (line t) = 0 → t ∈ E) :
    0 ≤ ∑ t ∈ E, score T u t := by
  refine finite_PD E (score T u) ?_ (score_positive H T u)
  intro t ht
  by_cases h : |t| < T
  · have hn : t ≠ 0 := fun e => ht (e.symm ▸ h0)
    have hb : betaL (line t) ≠ 0 := fun e => ht (hzeros t h e)
    simp [score, residue, hn, hb]
  · rw [score, tent, max_eq_right (sub_nonpos.mpr (le_of_not_gt h)), zero_mul]

end SunFour
end

noncomputable section
namespace SunFour
open OMA.S_oeis_a401365 Complex ProbabilityTheory MeasureTheory Filter Topology Finset
open scoped ComplexConjugate

lemma moment_conj (t x : ℝ) : moment (line (-t) + x) = conj (moment (line t + x)) := by
  rw [moment, moment, complexMGF, complexMGF, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with y
  rw [← Complex.exp_conj]
  have h2 : conj (2 : ℂ) = 2 := by rw [← one_add_one_eq_two, map_add, map_one]
  simp [line, neg_mul, h2]

lemma score_even (H : ∀ n : ℕ, 1 ≤ n → S n < 0) (T u t : ℝ) :
    score T u (-t) = score T u t := by
  have he : residue (-t) = conj (residue t) := by
    apply tendsto_nhds_unique (residue_limit H (-t))
    simpa only [Function.comp_def, map_mul, conj_ofReal, moment_conj] using
      (Complex.continuous_conj.tendsto _).comp (residue_limit H t)
  have ho : osc u (-t) = conj (osc u t) := by
    rw [osc, osc, ← Complex.exp_conj]
    simp [neg_mul]
  rw [score, score, tent, tent, abs_neg, he, ho, ← map_mul, conj_re]

lemma score_zero {T : ℝ} (hT : 0 < T) (u : ℝ) : score T u 0 = T * mainTerm.re := by
  simp [score, tent, residue, osc, max_eq_left hT.le]

theorem positive_ordinates (H : ∀ n : ℕ, 1 ≤ n → S n < 0) {T : ℝ} (hT : 0 < T)
    (u : ℝ) (E : Finset ℝ) (hE : ∀ t ∈ E, 0 < t)
    (hc : ∀ t : ℝ, 0 < t → t < T → betaL (line t) = 0 → t ∈ E) :
    0 ≤ T * mainTerm.re + 2 * ∑ t ∈ E, score T u t := by
  let A := E.image (fun t => -t)
  have ha (t : ℝ) (ht : t ∈ A) : t < 0 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact neg_neg_of_pos (hE x hx)
  have hdis : Disjoint E A :=
    disjoint_left.mpr fun _ h h' => (hE _ h).not_gt (ha _ h')
  have h0 : (0 : ℝ) ∉ E ∪ A := by
    intro h
    rcases mem_union.mp h with h | h
    · exact lt_irrefl _ (hE _ h)
    · exact lt_irrefl _ (ha _ h)
  have hz (t : ℝ) (ht : 0 < t) (he : t ∉ E) : score T u t = 0 := by
    by_cases hh : t < T
    · have hn : betaL (line t) ≠ 0 := fun h => he (hc t ht hh h)
      simp [score, residue, ht.ne', hn]
    · rw [score, tent, abs_of_pos ht, max_eq_right (by linarith), zero_mul]
  have hs : 0 ≤ ∑ t ∈ insert 0 (E ∪ A), score T u t := by
    refine finite_PD _ (score T u) ?_ (score_positive H T u)
    intro t ht
    rw [mem_insert, mem_union, not_or, not_or] at ht
    rcases lt_or_gt_of_ne ht.1 with h | h
    · rw [← score_even H T u t]
      exact hz _ (neg_pos.mpr h) (fun h' => ht.2.2 (mem_image.mpr ⟨-t,h',neg_neg t⟩))
    · exact hz t h ht.2.1
  have he : ∑ t ∈ A, score T u t = ∑ t ∈ E, score T u t := by
    rw [show A = E.image (fun t => -t) from rfl, sum_image (by
      intro x _ y _ h
      exact neg_injective h)]
    simp only [score_even H]
  rw [sum_insert h0, sum_union hdis, he, score_zero hT] at hs
  rwa [two_mul]

/-- Sufficient data for a disproof. The upper bounds are on the unnormalized
terms, so the constant term must also be multiplied by the height. -/
theorem false_of_bounds {T : ℝ} (hT : 0 < T) (u : ℝ) (E : Finset ℝ)
    (hE : ∀ t ∈ E, 0 < t)
    (hc : ∀ t : ℝ, 0 < t → t < T → betaL (line t) = 0 → t ∈ E)
    (b : ℝ → ℝ) (b₀ : ℝ)
    (hmain : T * mainTerm.re ≤ b₀) (hb : ∀ t ∈ E, score T u t ≤ b t)
    (hs : b₀ + 2 * ∑ t ∈ E, b t < 0) :
    ¬ ∀ n : ℕ, 1 ≤ n → S n < 0 := by
  intro H
  have h := positive_ordinates H hT u E hE hc
  linarith [sum_le_sum hb]



def mass (c : ℝ) := (Set.Ici c).indicator (fun x : ℝ => x ^ (-(3/2) : ℝ))
def signedMass (c x : ℝ) := (block ⌊x⌋₊ : ℝ) * mass c x

lemma mass_int {c : ℝ} (hc : 0 < c) : Integrable (mass c) := by
  rw [mass, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_Ioi_rpow_of_lt (by norm_num) hc

lemma mass_value {c : ℝ} (hc : 0 < c) : (∫ x, mass c x) = 2 / Real.sqrt c := by
  rw [mass, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_Ioi_rpow_of_lt (by norm_num) hc, show -(3/2 : ℝ) + 1 = -(1/2) by norm_num,
    Real.rpow_neg hc.le, ← Real.sqrt_eq_rpow]
  ring

lemma mass_nonneg {c : ℝ} (hc : 0 < c) (x : ℝ) : 0 ≤ mass c x := by
  rw [mass, Set.indicator]
  split
  · rename_i hx
    exact Real.rpow_nonneg (hc.le.trans hx) _
  · exact le_rfl

lemma signed_int {c : ℝ} (hc : 0 < c) : Integrable (signedMass c) := by
  have hm : Measurable block := measurable_of_countable _
  have hi := mass_int hc
  refine hi.mono' ?_ (ae_of_all _ fun x => ?_)
  · unfold signedMass
    have h := hi.aestronglyMeasurable
    fun_prop
  · unfold signedMass block
    split <;> simp [Real.norm_of_nonneg (mass_nonneg hc x), mass_nonneg hc x]

lemma first_block (x : ℝ) : signedMass 1 x = mass 1 x - mass 3 x + signedMass 3 x := by
  by_cases hl : 1 ≤ x
  · by_cases hu : 3 ≤ x
    · simp [signedMass, mass, hl, hu]
    have hl' : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hl)
    have hu' : ⌊x⌋₊ < 3 := Nat.floor_lt (by linarith) |>.mpr (by simpa using lt_of_not_ge hu)
    have he : block ⌊x⌋₊ = 1 := if_pos (by omega)
    simp [signedMass, he, mass, hl, hu]
  · simp [signedMass, mass, hl, show ¬3 ≤ x by linarith]

lemma tail_block (x : ℝ) : mass 5 x ≤ signedMass 3 x + signedMass 3 (x + -2) := by
  by_cases h : 5 ≤ x
  · have h1 : 3 ≤ x := by linarith
    have h2 : 3 ≤ x + -2 := by linarith
    have ha : 5 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using h)
    have hb : ⌊x + -2⌋₊ = ⌊x⌋₊ - 2 := by
      rw [← sub_eq_add_neg, Nat.floor_sub_ofNat]
    simp only [signedMass, mass, Set.indicator_of_mem (Set.mem_Ici.mpr h),
      Set.indicator_of_mem (Set.mem_Ici.mpr h1), Set.indicator_of_mem (Set.mem_Ici.mpr h2), hb]
    have hw := Real.rpow_le_rpow_of_nonpos (show 0 < x + -2 by linarith)
      (show x + -2 ≤ x by linarith) (show -(3/2 : ℝ) ≤ 0 by norm_num)
    unfold block
    split_ifs <;> simp <;> omega
  · have hn (y : ℝ) : 0 ≤ signedMass 3 y :=
      mul_nonneg (by unfold block; split <;> norm_num) (mass_nonneg (by norm_num) y)
    rw [mass, Set.indicator_of_notMem (show x ∉ Set.Ici (5 : ℝ) from h)]
    exact add_nonneg (hn _) (hn _)

lemma mass_lower : 50 / 39 ≤ ∫ x, signedMass 1 x := by
  have h1 := mass_int (show (0 : ℝ) < 1 by norm_num)
  have h3 := mass_int (show (0 : ℝ) < 3 by norm_num)
  have hs := signed_int (show (0 : ℝ) < 3 by norm_num)
  have ht : Integrable (fun x => signedMass 3 (x + -2)) :=
    (measurePreserving_add_right volume (-2 : ℝ)).integrable_comp_of_integrable hs
  have ha := integral_mono (mass_int (by norm_num : (0 : ℝ) < 5)) (hs.add ht) tail_block
  rw [integral_add' hs ht, integral_add_right_eq_self (signedMass 3) (-2 : ℝ),
    mass_value (by norm_num : (0 : ℝ) < 5)] at ha
  simp_rw [first_block]
  have hsplit : (∫ x, mass 1 x - mass 3 x + signedMass 3 x) =
      (∫ x, mass 1 x - mass 3 x) + (∫ x, signedMass 3 x) :=
    integral_add (f := fun x => mass 1 x - mass 3 x) (g := signedMass 3) (h1.sub h3) hs
  rw [hsplit, integral_sub h1 h3, mass_value (by norm_num : (0 : ℝ) < 1),
    mass_value (by norm_num : (0 : ℝ) < 3), Real.sqrt_one]
  have hc : 2 / Real.sqrt 3 ≤ 116 / 100 := by
    rw [div_le_iff₀ (by positivity : 0 < Real.sqrt 3)]
    have h : (173 : ℝ) / 100 ≤ Real.sqrt 3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have hd : 89 / 100 ≤ 2 / Real.sqrt 5 := by
    rw [le_div_iff₀ (by positivity : 0 < Real.sqrt 5)]
    have h : Real.sqrt 5 ≤ (224 : ℝ) / 100 := by rw [Real.sqrt_le_iff]; norm_num
    linarith
  linarith

lemma signedMass_def : signedMass 1 = (Set.Ici (1 : ℝ)).indicator
    (fun x : ℝ => (block ⌊x⌋₊ : ℝ) * x ^ (-(3/2) : ℝ)) := by
  funext x
  simp only [signedMass, mass, Set.indicator]
  split <;> simp

lemma center_value : betaL (1/2) = ((∫ x, signedMass 1 x : ℝ) : ℂ) * (1/2) := by
  have hβ : AnalyticOnNhd ℂ (fun z => betaL (-z)) {z | z.re < 0} := by
    intro z _
    exact ((DirichletCharacter.differentiable_LFunction ch_ne).comp differentiable_id.neg).analyticAt z
  have hd : AnalyticOnNhd ℂ (fun z => -z) {z : ℂ | z.re < 0} :=
    fun _ _ => analyticAt_id.neg
  have he := transform_identity hβ hd block_converges beta_initial ((-(1/2) : ℝ) : ℂ)
    (by norm_num)
  rw [complexMGF_ofReal, ofReal_neg, neg_neg, ofReal_div, ofReal_one, ofReal_ofNat] at he
  rw [← he]
  congr 2
  rw [mgf, weightMeasure, integral_withDensity_eq_integral_toReal_smul
    (density_meas block) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), signedMass_def]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change 1 < x at hx
  have hx0 := zero_lt_one.trans hx
  dsimp only
  rw [density_val block_nonneg hx, logArg, max_eq_left (Real.log_nonneg hx.le),
    smul_eq_mul, mul_comm _ (Real.log x), ← Real.rpow_def_of_pos hx0,
    show -(3/2 : ℝ) = -(1/2) - 1 by ring, Real.rpow_sub_one hx0.ne']
  ring

lemma center_upper : mainTerm.re ≤ 78 / 100 := by
  have h := mass_lower
  rw [mainTerm, center_value, show ∀ z : ℂ, 2 * (z * (1/2)) = z by intro z; ring,
    one_div, ← ofReal_inv, ofReal_re, inv_eq_one_div, div_le_iff₀ (by linarith)]
  linarith

def phase : ℝ := -20847664669730684256929917

/-- Each integer bounds two hundred times the unnormalized score from above. -/
def caps : List ℤ :=
  [-3409, -701, -542, -336, -283, -230, -403, -324, -196, -130,
    -85, -229, -50, -57, -164, -75, -83, -142, -37, -10,
    -80, -42, 3, -71, -29, -40, -24, -3, -1, -32,
    -72, 15, -23, 17, 0, -10, -4, -31, -9, -7,
    6, 4, -6, 3, -4, 1, 1, 0, 4, 1]

lemma caps_total : ∑ j : Fin caps.length, (caps.get j : ℝ) = -7919 := by
  rw [← Int.cast_sum, ← Fin.sum_ofFn, List.ofFn_get]
  have h : caps.sum = -7919 := by decide
  rw [h]
  norm_num

/-- Numerical hypotheses sufficient for a contradiction with the height 100 witness. -/
theorem false_of_fifty (γ : Fin caps.length → ℝ) (hi : Function.Injective γ)
    (hp : ∀ j, 0 < γ j)
    (hc : ∀ t : ℝ, 0 < t → t < 100 → betaL (line t) = 0 → ∃ j, γ j = t)
    (hterm : ∀ j, 200 * score 100 phase (γ j) ≤ (caps.get j : ℝ)) :
    ¬ ∀ n : ℕ, 1 ≤ n → S n < 0 := by
  intro H
  have h := positive_ordinates H (show (0 : ℝ) < 100 by norm_num) phase
    (univ.image γ) (by
      intro t ht
      obtain ⟨j,_,rfl⟩ := mem_image.mp ht
      exact hp j) (by
      intro t ht ht' he
      obtain ⟨j,rfl⟩ := hc t ht ht' he
      exact mem_image_of_mem γ (mem_univ j))
  rw [sum_image hi.injOn] at h
  have hs := sum_le_sum (s := univ) (fun j _ => hterm j)
  rw [← mul_sum, caps_total] at hs
  linarith [center_upper]

end SunFour
end

/-! Fixed point arithmetic for complex discs. -/
namespace SunFour
open Complex
def Q : ℤ := 1461501637330902918203684832716283019655932542976

structure Ball where
  x : ℤ
  y : ℤ
  r : ℤ

namespace Ball
def size (a : Ball) : ℤ := a.x.natAbs + (a.y.natAbs : ℤ)
def add (a b : Ball) : Ball := ⟨a.x + b.x, a.y + b.y, a.r + b.r⟩
def neg (a : Ball) : Ball := ⟨-a.x,-a.y,a.r⟩
def raw (a b : Ball) : Ball :=
  ⟨a.x*b.x-a.y*b.y, a.x*b.y+a.y*b.x, a.size*b.r+b.size*a.r+a.r*b.r⟩
def shrink (a : Ball) (n : ℤ) : Ball := ⟨a.x/n,a.y/n,a.r/n+3⟩
def mul (a b : Ball) : Ball := (a.raw b).shrink Q
def divN (a : Ball) (n : ℕ) : Ball := a.shrink n
def widen (a : Ball) (n : ℤ) : Ball := ⟨a.x,a.y,a.r+n⟩
def unit : Ball := ⟨Q,0,0⟩
def zero : Ball := ⟨0,0,0⟩

noncomputable section
def ctr (a : Ball) : ℂ := a.x + a.y * I
def Near (a : Ball) (z : ℂ) : Prop := ‖z - a.ctr‖ ≤ a.r
def Holds (a : Ball) (z : ℂ) : Prop := a.Near (z * Q)
variable {a b : Ball} {z w : ℂ}

lemma scale_pos : (0 : ℝ) < Q := by norm_num [Q]

lemma ctr_bound (a : Ball) : ‖a.ctr‖ ≤ a.size := by
  simpa [ctr, size, norm_mul] using norm_add_le (a.x : ℂ) (a.y * I)

lemma Near.nonneg (h : a.Near z) : (0 : ℝ) ≤ a.r :=
  (norm_nonneg _).trans h

lemma Near.bound (h : a.Near z) : ‖z‖ ≤ (a.size : ℝ) + a.r := by
  exact (norm_le_norm_sub_add z a.ctr).trans (by
    rw [add_comm]; exact add_le_add (ctr_bound _) h)

lemma Near.raw (h : a.Near z) (g : b.Near w) : (a.raw b).Near (z*w) := by
  have he : (a.raw b).ctr = a.ctr*b.ctr := by
    apply Complex.ext <;> simp [ctr, Ball.raw]
  unfold Near
  rw [he, show z*w-a.ctr*b.ctr = z*(w-b.ctr)+(z-a.ctr)*b.ctr by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul]
  apply (add_le_add (mul_le_mul h.bound g (norm_nonneg _) (le_trans (norm_nonneg _) h.bound))
    (mul_le_mul h (ctr_bound b) (norm_nonneg _) h.nonneg)).trans
  simp only [Ball.raw]
  push_cast
  exact le_of_eq (by ring)

lemma round_bound (x n : ℤ) (hn : 0 < n) :
    |(x : ℝ) - (x/n : ℤ) * (n : ℝ)| ≤ n := by
  have he : x - x/n*n = x%n := by
    have := Int.emod_add_mul_ediv x n
    rw [mul_comm n] at this
    omega
  have h : |x - x/n*n| ≤ n := by
    rw [he, abs_of_nonneg (Int.emod_nonneg _ hn.ne')]
    exact (Int.emod_lt_of_pos _ hn).le
  exact_mod_cast h

lemma Near.shrink (h : a.Near z) {n : ℤ} (hn : 0 < n) :
    (a.shrink n).Near (z/n) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hb : ‖a.ctr - (a.shrink n).ctr * n‖ ≤ (n : ℝ) + n := by
    apply (norm_le_abs_re_add_abs_im _).trans
    simpa [ctr, Ball.shrink] using add_le_add (round_bound a.x n hn) (round_bound a.y n hn)
  have ht := dist_triangle z a.ctr ((a.shrink n).ctr * n)
  simp only [dist_eq_norm] at ht
  have hr := (abs_le.mp (round_bound a.r n hn)).2
  unfold Near
  rw [div_sub' he, norm_div, Complex.norm_intCast, abs_of_pos hp, div_le_iff₀ hp,
    mul_comm (n : ℂ)]
  change _ ≤ ((↑(a.r/n+3 : ℤ) : ℝ))*n
  rw [Int.cast_add,Int.cast_ofNat]
  unfold Near at h
  linarith

lemma Holds.mul (h : a.Holds z) (g : b.Holds w) : (a.mul b).Holds (z*w) := by
  have hp : Q ≠ 0 := by decide
  have hq : (Q : ℂ) ≠ 0 := by exact_mod_cast hp
  unfold Holds Ball.mul
  rw [show z*w*Q = (z*Q)*(w*Q)/Q by field_simp]
  exact Near.shrink (Near.raw h g) (by decide)

lemma Holds.divN (h : a.Holds z) {n : ℕ} (hn : 0 < n) :
    (a.divN n).Holds (z/n) := by
  unfold Holds Ball.divN
  rw [div_mul_eq_mul_div]
  simpa only [Int.cast_natCast] using Near.shrink h (show 0 < (n : ℤ) by omega)

lemma Holds.add (h : a.Holds z) (g : b.Holds w) : (a.add b).Holds (z+w) := by
  have he : (a.add b).ctr = a.ctr+b.ctr := by simp [ctr,Ball.add]; ring
  unfold Holds Near
  rw [he, add_mul, add_sub_add_comm]
  apply (norm_add_le _ _).trans
  simp only [Ball.add,Int.cast_add]
  exact add_le_add h g

lemma Holds.neg (h : a.Holds z) : a.neg.Holds (-z) := by
  have he : a.neg.ctr = -a.ctr := by simp [ctr,Ball.neg]; ring
  unfold Holds Near
  rw [he, neg_mul, neg_sub_neg, norm_sub_rev]
  exact h

lemma unit_ok : unit.Holds 1 := by simp [Holds,Near,ctr,unit]
lemma zero_ok : zero.Holds 0 := by simp [Holds,Near,ctr,zero]

end
end Ball
end SunFour

/-! Exponential enclosures by scaling and squaring. -/
namespace SunFour.Ball
open Complex Finset

def series (a : Ball) : ℕ → Ball × Ball
  | 0 => (zero,unit)
  | n+1 =>
    let v := series a n
    (v.1.add v.2, (v.2.raw a).shrink (Q * (n+1 : ℕ)))

def square (b : Ball) : Ball :=
  (⟨b.x*b.x-b.y*b.y, 2*(b.x*b.y), (2*b.size+b.r)*b.r⟩ : Ball).shrink Q

lemma square_eq (b : Ball) : b.square = b.mul b := by
  unfold square mul raw
  congr 2 <;> ring

def squares (a : Ball) : ℕ → Ball
  | 0 => a
  | n+1 => let b := squares a n; b.square

def expBall (a : Ball) (k : ℕ) : Ball :=
  (((series (a.divN (2^k)) 12).1).widen 1).squares k

variable {a b : Ball} {z w : ℂ}
lemma Holds.step (h : a.Holds z) (g : b.Holds w) (n : ℕ) :
    ((a.raw b).shrink (Q * (n+1 : ℕ))).Holds (z*w/(n+1 : ℕ)) := by
  have hp : 0 < Q := by decide
  have hq : (Q : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hn : 0 < (↑(n+1 : ℕ) : ℤ) := by positivity
  have ht := Near.shrink (Near.raw h g) (mul_pos hp hn)
  rw [Int.cast_mul,Int.cast_natCast] at ht
  unfold Holds
  convert ht using 1
  field_simp

lemma Holds.series (h : a.Holds z) (n : ℕ) :
    (a.series n).1.Holds (∑ m ∈ range n, z ^ m / m.factorial) ∧
    (a.series n).2.Holds (z ^ n / n.factorial) := by
  induction n with
  | zero => simpa [Ball.series] using And.intro zero_ok unit_ok
  | succ n ih =>
    rw [Ball.series, sum_range_succ]
    refine ⟨ih.1.add ih.2, ?_⟩
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, mul_comm ((↑(n+1 : ℕ)) : ℂ),
      ← div_div, ← div_mul_eq_mul_div]
    exact ih.2.step h n

lemma Holds.squares (h : a.Holds (exp z)) (k : ℕ) :
    (a.squares k).Holds (exp ((2 : ℂ)^k * z)) := by
  induction k with
  | zero => simpa [Ball.squares]
  | succ k ih =>
    rw [Ball.squares, square_eq, show (2 : ℂ)^(k+1)*z = 2^k*z + 2^k*z by ring, exp_add]
    exact ih.mul ih

lemma Holds.widen (h : a.Holds z) {n : ℤ} (hg : ‖w-z‖ * (Q : ℝ) ≤ n) :
    (a.widen n).Holds w := by
  have ht := dist_triangle (w*Q) (z*Q) a.ctr
  simp only [dist_eq_norm, ← sub_mul, norm_mul, Complex.norm_intCast,
    abs_of_pos scale_pos] at ht
  unfold Holds Near
  simp only [Ball.widen, Int.cast_add]
  rw [add_comm (a.r : ℝ)]
  exact ht.trans (add_le_add hg h)

lemma Holds.norm (h : a.Holds z) : ‖z‖ * (Q : ℝ) ≤ ((a.size + a.r : ℤ) : ℝ) := by
  simpa only [norm_mul, Complex.norm_intCast, abs_of_pos scale_pos, Int.cast_add]
    using Near.bound h

set_option maxHeartbeats 800000 in
lemma exp_small (h : a.Holds z) (hz : ‖z‖ ≤ 1/2048) :
    ((a.series 12).1.widen 1).Holds (exp z) := by
  apply (h.series 12).1.widen
  have he := Complex.exp_bound (x := z) (by linarith) (n := 12) (by decide)
  apply (mul_le_mul_of_nonneg_right he scale_pos.le).trans
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz 12)
      (by positivity : (0 : ℝ) ≤ (↑(Nat.succ 12) : ℝ) *
        (↑(Nat.factorial 12) * (↑(12 : ℕ) : ℝ))⁻¹)) scale_pos.le).trans
  norm_num [Q, Nat.factorial]

lemma Holds.expBall (h : a.Holds z) (k : ℕ)
    (hb : (a.size + a.r)*2048 ≤ Q * (2:ℤ)^k) :
    (a.expBall k).Holds (exp z) := by
  have he : (((a.size+a.r : ℤ) : ℝ))*2048 ≤ (Q : ℝ)*2^k := by exact_mod_cast hb
  have ht := h.divN (show 0 < (2:ℕ)^k by positivity)
  have hs : ‖z/((↑((2:ℕ)^k)) : ℂ)‖ ≤ 1/2048 := by
    rw [norm_div, Complex.norm_natCast, Nat.cast_pow, Nat.cast_ofNat,
      div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ scale_pos
    linarith [h.norm]
  have hg := (exp_small ht hs).squares k
  rw [Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (pow_ne_zero k (by norm_num : (2:ℂ) ≠ 0) : (2:ℂ)^k ≠ 0)] at hg
  exact hg
def shortExp (a : Ball) (k : ℕ) : Ball :=
  (((series (a.divN (2^k)) 6).1).widen 77371252455336267181195264).squares k

set_option maxHeartbeats 800000 in
lemma short_small (h : a.Holds z) (hz : ‖z‖ ≤ 1/2048) :
    ((a.series 6).1.widen 77371252455336267181195264).Holds (exp z) := by
  apply (h.series 6).1.widen
  have he := Complex.exp_bound (x := z) (by linarith) (n := 6) (by decide)
  apply (mul_le_mul_of_nonneg_right he scale_pos.le).trans
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz 6)
      (by positivity : (0 : ℝ) ≤ (↑(Nat.succ 6) : ℝ) *
        (↑(Nat.factorial 6) * (↑(6 : ℕ) : ℝ))⁻¹)) scale_pos.le).trans
  norm_num [Q, Nat.factorial]

lemma Holds.shortExp (h : a.Holds z) (k : ℕ)
    (hb : (a.size + a.r)*2048 ≤ Q * (2:ℤ)^k) :
    (a.shortExp k).Holds (exp z) := by
  have he : (((a.size+a.r : ℤ) : ℝ))*2048 ≤ (Q : ℝ)*2^k := by exact_mod_cast hb
  have ht := h.divN (show 0 < (2:ℕ)^k by positivity)
  have hs : ‖z/((↑((2:ℕ)^k)) : ℂ)‖ ≤ 1/2048 := by
    rw [norm_div, Complex.norm_natCast, Nat.cast_pow, Nat.cast_ofNat,
      div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ scale_pos
    linarith [h.norm]
  have hg := (short_small ht hs).squares k
  rw [Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (pow_ne_zero k (by norm_num : (2:ℂ) ≠ 0) : (2:ℂ)^k ≠ 0)] at hg
  exact hg
end SunFour.Ball

/-! Integer certificates for the logarithms used in the Dirichlet sums. -/
namespace SunFour.Ball
open Complex

def exactReal (x : ℤ) : Ball := ⟨x,0,0⟩
def logRad : ℤ := 68719476736
def logBall (x : ℤ) : Ball := ⟨x,0,logRad⟩
def checkLog (n : ℕ) (x : ℤ) : Bool :=
  let a := exactReal (x-logRad)
  let b := exactReal (x+logRad)
  let l := a.expBall 15
  let u := b.expBall 15
  decide (0 < n ∧ (a.size+a.r)*2048 ≤ Q*2^15 ∧ (b.size+b.r)*2048 ≤ Q*2^15 ∧
    l.x+l.r ≤ (n:ℤ)*Q ∧ (n:ℤ)*Q ≤ u.x-u.r)

def checkLogs : ℕ → List ℤ → Bool
  | _, [] => true
  | n, x::xs => checkLog n x && checkLogs (n+1) xs

noncomputable def scaled (x : ℤ) : ℝ := (x:ℝ)/Q

lemma exactReal_ok (x : ℤ) : (exactReal x).Holds (scaled x) := by
  have hp : (Q : ℂ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by decide)
  simp [Holds,Near,ctr,exactReal,scaled,div_mul_cancel₀ _ hp]

lemma Holds.re {a : Ball} {z : ℂ} (h : a.Holds z) :
    ((a.x-a.r : ℤ) : ℝ) ≤ z.re * Q ∧ z.re * Q ≤ ((a.x+a.r : ℤ) : ℝ) := by
  have ht := abs_le.mp ((abs_re_le_norm _).trans (show ‖z*Q-a.ctr‖ ≤ (a.r:ℝ) from h))
  simp [ctr] at ht
  push_cast
  constructor <;> linarith

lemma logBall_ok (n : ℕ) (x : ℤ) (h : checkLog n x = true) :
    (logBall x).Holds (Real.log n) := by
  simp only [checkLog,decide_eq_true_eq] at h
  obtain ⟨hn,ha,hb,hl,hu⟩ := h
  have h1 := ((exactReal_ok (x-logRad)).expBall 15 ha).re.2
  have h2 := ((exactReal_ok (x+logRad)).expBall 15 hb).re.1
  rw [← ofReal_exp, ofReal_re] at h1 h2
  have h3 : scaled (x-logRad) ≤ Real.log n := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    apply le_of_mul_le_mul_right _ scale_pos
    exact h1.trans (by exact_mod_cast hl)
  have h4 : Real.log n ≤ scaled (x+logRad) := by
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    apply le_of_mul_le_mul_right _ scale_pos
    exact le_trans (by exact_mod_cast hu) h2
  rw [scaled,div_le_iff₀ scale_pos,Int.cast_sub] at h3
  rw [scaled,le_div_iff₀ scale_pos,Int.cast_add] at h4
  unfold Holds Near
  simp only [logBall,ctr,Int.cast_zero,zero_mul,add_zero]
  rw [← ofReal_intCast, ← ofReal_mul, ← ofReal_intCast, ← ofReal_sub,
    norm_real,Real.norm_eq_abs, abs_le]
  constructor <;> linarith

lemma logs_ok {n : ℕ} {l : List ℤ} (h : checkLogs n l = true)
    (i : ℕ) (hi : i < l.length) : (logBall l[i]).Holds (Real.log (n+i : ℕ)) := by
  induction l generalizing n i with
  | nil => simp at hi
  | cons a l ih =>
    rw [checkLogs,Bool.and_eq_true] at h
    cases i with
    | zero => simpa using logBall_ok n a h.1
    | succ i =>
      rw [show n+i.succ = n+1+i by omega]
      exact ih h.2 i (by simpa using hi)
end SunFour.Ball

namespace SunFour.Ball
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
def logs1 : List ℤ :=
  [0,
   1013035739299659071135698605846798551586536899366,
   1605623658680292875964422218442907053547872076505,
   2026071478599318142271397211693597103173073798732,
   2352196144204868053993413375574769568554842616000,
   2618659397979951947100120824289705605134408975872,
   2843950868943161745843923991259482558376684408420,
   3039107217898977213407095817540395654759610698099,
   3211247317360585751928844436885814107095744153011,
   3365231883504527125129111981421568120141379515367,
   3504527867342850664394912904784120244265818713651,
   3631695137279611018235819430136504156720945875238,
   3748677685600883331706497674931240509411749978293,
   3856986608242820816979622597106281109963221307786,
   3957819802885160929957835594017676622102714692506,
   4052142957198636284542794423387194206346147597465]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
lemma logs1_ok : checkLogs 1 logs1 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
def logs17 : List ℤ :=
  [4140745941245922584752240655536468243537923955149,
   4224283056660244823064543042732612658682281052377,
   4303302389072685078445080543287072996967318126575,
   4378267622804186196264810587268366671727916414733,
   4449574527623454621808346209702389611924556484926,
   4517563606642509735530611510630918795852355613017,
   4582529930422027935193843443146141430319609158248,
   4644730876579270089371518035983302708307482774605,
   4704392288409736107986826751149539137109685232001,
   4761713424900542402842196280778039060998286877660,
   4816870976040878627893266655328721160643616229517,
   4870022347542479888115321202953079661549758207153,
   4921308368902753495183957818276439173852605259725,
   4970855542184820001093534199864475173689251591873,
   5018777921928411367648126936090773819089871641604,
   5065178696498295355678493029233992757932684496832]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
lemma logs17_ok : checkLogs 17 logs17 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
def logs33 : List ℤ :=
  [5110151526023143540359335123227027297813690790157,
   5153781680545581655887939261383266795124460854515,
   5196147013148029799837337366834252126931527024421,
   5237318795959903894200241648579411210268817951744,
   5277362441597020298727319429262573750086355474127,
   5316338128372344149580779149133871548553855025942,
   5354301344281176207670919893374147562959622054799,
   5391303362103845267400509193115165223314453314100,
   5427391655834650884135294000242024878357721158677,
   5462610266923113692944044815549188163511093384292,
   5497000127415322966498283374417972673147675983730,
   5530599345942168806666310116477717347438892512384,
   5563443461565453805922257812460583675650586769012,
   5595565669721687006329542048992939981906146057614,
   5626997023864899700925502876285598759002316132724,
   5657766615878929160507216641830101259894019673971]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
lemma logs33_ok : checkLogs 33 logs33 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
def logs49 : List ℤ :=
  [5687901737886323491687847982518965116753368816840,
   5717428027709395179122525356996337688696222131368,
   5746369599926215460716662873979375297085796031654,
   5774749164200201473977894886624837612584823777026,
   5802588132338069725740473245443540533400233040908,
   5829906715340537699028965261175519712230153128883,
   5856724011547718718388326280358889812820661329652,
   5883058086842138959251019808799878213136295106519,
   5908926047752977954409502761729980050515190203081,
   5934344108202412566319656424123237725439142159091,
   5959327650546273690011294694920324546231214283175,
   5983891281484479072229232805711273725275788491239,
   6008048883350110199782876385956437635788996469144,
   6031813661228070438783825541937572370676408540970,
   6055198186303747497772768428145296665472428561431,
   6078214435797954426814191635080791309519221396198]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
lemma logs49_ok : checkLogs 49 logs49 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
def logs65 : List ℤ :=
  [6100873829805751385699911050506010077966592594294,
   6123187265322802611495033729073825849400227689523,
   6145165147713059897125216067381266578558530786457,
   6166817419845240727023637867230065346710997753882,
   6188153589102320811158265661589048483867481234754,
   6209182752447688870973035972681050678518063923787,
   6229913619713374415587438232739411203214058157333,
   6250354535259562965335940254426209761855354851110,
   6270513498140204344594948828096830284388035498099,
   6290398180896679369863018035109372301672892373494,
   6310015947090028983951248969592446190657557308507,
   6329373867672003220716477754980670100140391925308,
   6348478736286012410238836896043602802642503122071,
   6367337083580835278806618499220946114546158954166,
   6385955190612549447568107036069748504732812201100,
   6404339101403504338536207798961963774900990213466]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
lemma logs65_ok : checkLogs 65 logs65 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
def logs81 : List ℤ :=
  [6422494634721171503857688873771628214191488306022,
   6440427395134309955270992606088823429944258058044,
   6458142783399010080387041997038110337336288559780,
   6475646006222772764079743421395986715097630283658,
   6492942085450790638745654031111237812092766571150,
   6510035866714982037633981980264771224734212883096,
   6526932027583046371148380036719346227400477336231,
   6543635085241827877802008722324515899025429411750,
   6560149403746562498713961837929552885513935536766,
   6576479200865112877057956418307382227237123668378,
   6592628554544045077550421666190723067788434386714,
   6608601409021346077465240654839738533492682956981,
   6624401580608704243612549154533680872637743718109,
   6640032763164558772061201482132397310588853032090,
   6655498533277553132438493918861842565522160742576,
   6670802355178588231642915247676899811480556573337]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
lemma logs81_ok : checkLogs 81 logs81 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
def logs97 : List ℤ :=
  [6685947585398351017286472344284937830622666981645,
   6700937477185982562823546588365763668339905716207,
   6715775184703436416323757341669934351361562866662,
   6730463767009054250258223962843136240282759030734,
   6745006191842943603493447810056853037772191271126,
   6759405339225874531852361479826173848672332931021,
   6773664004882611758180467160929964125029767691660,
   6787784903499860545113593492471636164171360676393,
   6801770671828322675801759585277159180479399100926,
   6815623871637728796876171851290339084986769940274,
   6829346992533130584014552642428219192870695527671,
   6842942454640196770164663867022318263816690028250,
   6856412611166757431747985916272683941988002335863,
   6869759750847377789524024886205688364407198229018,
   6882986100277313174691741647705480803634227550633,
   6896093826141798030386718414646676764722832005886]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
lemma logs97_ok : checkLogs 97 logs97 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
def logs113 : List ℤ :=
  [6909085037346251397776761640662094323905966857990,
   6921961787052637025545201367576778602101727102447,
   6934726074626895989187256818720910998874451774249,
   6947379847502071637455355029970036277025679058458,
   6959925002961469083635342111817054616507494131305,
   6972363389845932761146993300767123097817751182541,
   6984696810189084330596164646795950801914608363569,
   6996927020784138143364931411558072276862325390606,
   7009055734685701328789825809568240488531637427302,
   7021084622649769270918574991803236187375533368511,
   7033015314514943760099716218684931931905593235183,
   7044849400527729509919524147784370922262945440336,
   7056588432614604161980240126724308705664527848002,
   7068233925603406568908467033992095217058965460798,
   7079787358396447321506502293910393074858634501579,
   7091250175097613497949890240927589861105758295565]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
lemma logs113_ok : checkLogs 113 logs113 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
def logs129 : List ℤ :=
  [7102623786095615842462705592860879726695548060236,
   7113909569105410456835609656352808629553129493661,
   7125108870169718083125514863085715925164014362785,
   7136223004622461682630732334920624400986764588890,
   7147253258015846824289004534546555555344002534996,
   7158200887012718968260914673228065130145067685823,
   7169067120245746681886680030903490729198458845518,
   7179853159144899798159336473076863898297534653248,
   7190560178734616190236630335799716952873746029491,
   7201189328401979882293964267435847035454018134120,
   7211741732637166362346775952402419917678458091176,
   7222218491747347942108734578527849230104600823154,
   7232620682545192576889925094728505812550188209229,
   7242949359013033486723136838586209754800595056699,
   7253205552943733996101410579715360753677568691945,
   7263390274559222036471638860273008313441891750477]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
lemma logs129_ok : checkLogs 129 logs129 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
def logs145 : List ℤ :=
  [7273504513107621549177371193851208742407447875726,
   7283549237439863415730647433943628835974572397466,
   7293525396566616367652270200961872170301240893346,
   7303433920196338440998716640956170853259429272860,
   7313275719255211802448948873521689587099236151476,
   7323051686389688055086947575439244742244094207874,
   7332762696452337312013391681735678002192496607381,
   7342409606971662291852176360827468651726928824675,
   7351993258606508336681085092422282350633668108160,
   7361514475585671481374535501890401354229040021438,
   7370974066133279421641540311665543387644714257605,
   7380372822880494349942317105067744666132695853532,
   7389711523264062073251012440419969403521154134307,
   7398990929912208518703805641916547056319349100466,
   7408211791018362601704895463886447586948105117414,
   7417374840703163409671906404808762326487527112833]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
lemma logs145_ok : checkLogs 145 logs145 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
def logs161 : List ℤ :=
  [7426480799365189681037767434405623988696293566668,
   7435530374020830574993387479618426765778025205389,
   7444524258633698677953402785404194631471875513488,
   7453463134433969026406691211935621981530794957410,
   7462347670228011594352748498801796866368533406158,
   7471178522698669151522740602884908888922825459147,
   7479956336696517603365342955033249430839818875390,
   7488681745522431835215442027242785266684167183025,
   7497355371201766663412995349862481018823499956587,
   7505977824750449709881352636958036363679303470516,
   7514549706433270830373924980172887104063062279587,
   7523071606014641108769680586111569776320749782463,
   7531544103002083350781282082269414834261108124803,
   7539967766882705442284078642566144778987014235597,
   7548343157352897853830750742409021695486369640422,
   7556670824541486948937707328171314450611966311117]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
lemma logs161_ok : checkLogs 161 logs161 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
def logs177 : List ℤ :=
  [7564951309226566565975716913363231599779086359680,
   7573185143046221569849660443776351437100472436133,
   7581372848703348689230868999197940726684033157414,
   7589514940164771948193655024154180778823660567745,
   7597611922854842349081127254045681582750681550166,
   7605664293843704148686120272037521619374971286080,
   7613672542030403075747298604399344689336868545650,
   7621637148321005148600939260686537085079219856347,
   7629558585801888352720732804837343318641198090128,
   7637437319908363314748247760380479424224280617476,
   7645273808588773249147153560320588487803742668800,
   7653068502464217843196900087979195862175389931457,
   7660821844984040373737190646588203719020300637937,
   7668534272577212203574192524708641117108697641943,
   7676206214799743876047605010075704920298459832583,
   7683838094478247302778613853523698363067093472704]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
lemma logs177_ok : checkLogs 177 logs177 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
def logs193 : List ℤ :=
  [7691430327849769012444158145371027267815488941795,
   7698983324698010088422170950131736382209203881011,
   7706497488486044261664333268948917131514464670800,
   7713973216485641633959245194212562219926442615573,
   7721410899903301678049848717137642910497329257517,
   7728810924003095487459455947516732902948099766029,
   7736173668226413723328922541884742895229842772878,
   7743499506308713321393922568689934791869295930101,
   7750788806393352773089638285824173632106402862963,
   7758041931142602674629146415903651589358728170492,
   7765259237845915241027881809535921732229289668145,
   7772441078525533602988060085672972400258869830387,
   7779587800039518938128707375816794446912563774678,
   7786699744182270829316165766776762676616304591027,
   7793777247782613687122687880031955537415353311259,
   7800820642799519616249292098318434715757897575759]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
lemma logs193_ok : checkLogs 193 logs193 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
def logs209 : List ℤ :=
  [7807830256415535742839993448071193241233136840227,
   7814806411127981746937458191123957732065936000293,
   7821749424837981158027078826785236129263338656947,
   7828659610937387868011870457137137636573306839641,
   7835537278393667291551860451182318256761930233839,
   7842382731832789655150251248275017744457232427038,
   7849196271620191020491696749992742241702518599731,
   7855978193939855841300362472869116815403226927616,
   7862728790871573113492050927350256377466556050024,
   7869448350466416502883684522119482493574539235229,
   7876137156820497220559371046539737337935907574605,
   7882795490147036860659723492052486915993735128385,
   7889423626846805916458738330467708752949673933443,
   7896021839576972245827440253552279355220764449999,
   7902590397318402364365816946911884388165273407424,
   7909129565441457101522417020493475316309368905252]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
lemma logs209_ok : checkLogs 209 logs209 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
def logs225 : List ℤ :=
  [7915639605770321859915671188035353244205429385013,
   7922120776645910468912460246508892875492503757356,
   7928573332987380418481963364147627007738728891584,
   7934997526352296096680899973423577153688264001814,
   7941393604995475532170841361711421216547838241699,
   7947761813926555060322955424567709550460988673615,
   7954102394966305286203259114486509856190375198577,
   7960415586801730708591053635816834828612215957824,
   7966701625039984394766418731388010450233243339376,
   7972960742261128154771040717663853168094031030671,
   7979193168069767754918916251860368327557158748725,
   7985399129145591832282691906613921649404288081908,
   7991578849292842323532529254512655558280684277606,
   7997732549488743401731863252642749353501145262936,
   8003860447930915122419879390010811858761432043736,
   8009962760083797214500630017404870828448862289972]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
lemma logs225_ok : checkLogs 225 logs225 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
def logs241 : List ℤ :=
  [8016039698724107711123067330423124348724542413067,
   8022091473985360399925524415415039040118174326669,
   8028118293401464379822111092214535267739360382528,
   8034120361949428342054273597650034738962070267877,
   8040097882091191545681261358093734685308211432841,
   8046051053814602831235414824531730483492130134550,
   8051980074673568410151578218218313506379068104869,
   8057885139827388581055222753631169473849482339703,
   8063766442079302956351464215481017390884160636286,
   8069624171914263233115938732571107257251064747369,
   8075458517535952010394518698718459952992679463106,
   8081269664903065640044165639838893768645502360164,
   8087057797764878599588756347930261674585427871899,
   8092823097696106392642200899757191626445171400946,
   8098565744131083514710076249554144865640638647655,
   8104285914397272569085588846774388412692295194931]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
lemma logs241_ok : checkLogs 241 logs241 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
def logs257 : List ℤ :=
  [8109983783748120178592063882518657992620031558417,
   8115659525395274913598404198707678278282084959602,
   8121313310540182044571243420522056308463039882548,
   8126945308405069527971308262199607181139666393027,
   8132555686263339247112802255162253280948349412736,
   8138144609469377154261213468932514476750551262152,
   8143712241487795596340702809381790316239455708592,
   8149258743922120753766430940767422952573301488256,
   8154784276542937779733886621018310101955075656909,
   8160288997315505895424703140393354106930539434362,
   8165773062426855374678384056372459939061807613272,
   8171236626312378039396613279074863681731604585190,
   8176679841681922583968690545221925562047008330787,
   8182102859545405753022378636750289280784995744884,
   8187505829237950111514828060263580553284810171935,
   8192888898444558869295035078923662449884071552615]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
lemma logs257_ok : checkLogs 257 logs257 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
def logs273 : List ℤ :=
  [8198252213224337953514843884633630121336306463219,
   8203595918034275261372328941646515504460282928857,
   8208920155752586772381739655933659381375503945653,
   8214225067701638953429662873282645587040555033487,
   8219510793670456651058249234035748826067164969678,
   8224777471936825433482474558249218469264994990543,
   8230025239288997119576971372976587926185615794615,
   8235254231047007013244433184374647781691137722520,
   8240464581083611148995078308268254783580291759983,
   8245656421844851648025623700575304364136725108596,
   8250829884370258083394188320439924379488566586779,
   8255985098312692557858835444433008306387131956066,
   8261122191957846008402916137304749619070032819082,
   8266241292243393067237109185562159305264105591311,
   8271342524777812629979217991501507436734405567098,
   8276426013858881107607337466119806865028428649843]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
lemma logs273_ok : checkLogs 273 logs273 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
def logs289 : List ℤ :=
  [8281491882491845169504481311072936487075847910298,
   8286540252407280620313069799698007293993984775092,
   8291571244078643893250894562727844884170539058150,
   8296584976739522486866346039790427387561109296832,
   8301581568400590520794642058624122432395606229104,
   8306561135866275438787968806808670721887777792712,
   8311523794751141744004708070495094114786056899176,
   8316469659495997512134415246802969404845966172227,
   8321398843383729292288179560112841404909434943168,
   8326311458554870873584647479368488138685773050842,
   8331207616022911266900341118077381939731359136542,
   8336087425689347126222646181286043293830631107240,
   8340950996358484712342207365677455231524360392150,
   8345798435751996383149090287582476553779033506748,
   8350629850523236479457870028499760091320063347632,
   8355445346271321362987874966674267203313465724041]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
lemma logs289_ok : checkLogs 289 logs289 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
def logs305 : List ℤ :=
  [8360245027554978253776289761531207204343839085145,
   8365028997906167407816783698269080902220205007527,
   8369797359843482072010696505792531033441033587155,
   8374550214885330552510234107737199905815576920804,
   8379287663562904634144889379372871178577639768166,
   8384009805432938492777238917512341939231251156971,
   8388716739090262149058660270878598534214727502525,
   8393408562180153421078015710914543217719232752899,
   8398085371410492244747892333803256765340945466352,
   8402747262563721144386711046266767955107691033673,
   8407394330508615551766181803720066234027271177432,
   8412026669211867589839504247763345607905885999833,
   8416644371749486857385687129025824550223832092945,
   8421247530318021672840594069733246138534642016780,
   8425836236245604159578870723060559418118423973376,
   8430410580002822480807605010655560878074064012199]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
lemma logs305_ok : checkLogs 305 logs305 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
def logs321 : List ℤ :=
  [8434970651213423459978974860871126246418567604177,
   8439516538664848752173466040252422540282830466035,
   8444048330318607663197321198823541240505242081725,
   8448566113320489646129086085465225317364562104755,
   8453069974010619439693324426080779646521435210295,
   8457559997933357749089101391250993183058412412855,
   8462036269847050307712408134715590995535874412368,
   8466498873733628097542389817782420533117331856777,
   8470947892808061446769426867545081317379000541144,
   8475383409527670665488447104648595417955070305524,
   8479805505601295823924179070286944145586052000122,
   8484214261998328222658439208731707440509362358513,
   8488609758957606050656163866148387857182099627139,
   8492992075996176674501041560880047982426355774756,
   8497361291917927951118629442956036147113373402458,
   8501717484822090906351140633089583818270704082391]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
lemma logs321_ok : checkLogs 321 logs321 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
def logs337 : List ℤ :=
  [8506060732111616073021055364979119699924895536145,
   8510391110501425734548693955709279570410036855954,
   8514708696026544273741183859105001377453838934495,
   8519013564050108781017051242804834915265840369883,
   8523305789271262032043039840874894063355690355255,
   8527585445732929901509623586019685655649599178953,
   8531852606829485237531771973778447675130053225260,
   8536107345314300179905379191958368327907286681829,
   8540349733307188865151679037163818052422323850755,
   8544579842301742421916980688116213385847645024169,
   8548797743172558121838938924953571199810392148092,
   8553003506182364513419777248412943330573551134963,
   8557197200989044329738549882683791960542525177430,
   8561378896652556924966449348255820247072906539788,
   8565548661641761959599764330259961670055366207811,
   8569706563841146020073405934018113002198503210483]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
lemma logs337_ok : checkLogs 337 logs337 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
def logs353 : List ℤ :=
  [8573852670557453824943581774567137484645079680485,
   8577987048526225637111415519210030151365623259047,
   8582109763918242469580851608314180771768900773334,
   8586220882345880640985359049623149988687009335499,
   8590320468869377206560586865238857855462480440075,
   8594408588003007760366567605044739278270570056780,
   8598485303721178075356147556443856754734833682687,
   8602550679464431019329353630000979330410197467111,
   8606604778145370156890161086574145993934636253151,
   8610647662154501420216825859892480134337218449532,
   8614679393365994204754248028011147542079509503808,
   8618700033143363219821818877884320170961508185447,
   8622709642345072398588362203671599852942878114100,
   8626708281330062146882997210246143240923405445017,
   8630696009963201185873296986355166331232538389559,
   8634672887620664219736637866533335636665756755714]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
lemma logs353_ok : checkLogs 353 logs353 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
def logs369 : List ℤ :=
  [8638638973195236636064138437127838985453465311689,
   8642594325101547423856431410684141870227734989495,
   8646539001281231471584397236703023091776917449328,
   8650473059208022385883946366227277975810817516842,
   8654396555892776950020320085056877027422099328959,
   8658309547888432320282852166167387039390279568167,
   8662212091294897037944662345167215759212399924508,
   8666104241763876914332598693825994413761926830823,
   8669986054503636826890455493207679683264355238019,
   8673857584283699444872889252435002270606837537303,
   8677718885439481884468630021517959063988398610853,
   8681570011876871274709891130555439668695234541309,
   8685411017076740197470924512353300128406506578085,
   8689241954099402947183303615922503471884996731949,
   8693062875589013538589833523654171297426394714526,
   8696873833777906373914312459370496914653630372070]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
lemma logs369_ok : checkLogs 369 logs369 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
def logs385 : List ℤ :=
  [8700674880490880464232250271618372371197345738072,
   8704466067149428083579856751217825819402025841162,
   8708247444775908718427127811303786780243420136741,
   8712019063997669159557869555978534933795740780378,
   8715780975051110568137399082569837878524128619155,
   8719533227785703332800031874795715683101001570167,
   8723275871667950519946084098682609673857533113397,
   8727008955785300705094943800059360771512979514939,
   8730732528850010959089937081528622978711886439291,
   8734446639202960749185547322984441462083866156883,
   8738151334817417501561520411644518073287654817101,
   8741846663302754558595154553363531454534636665395,
   8745532671908122251276437542909313450968417542113,
   8749209407526072794464621147731541446816379672244,
   8752876916696139700253426752989462608891874611501,
   8756535245608372392529621174536733343455832829467]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
lemma logs385_ok : checkLogs 385 logs385 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
def logs401 : List ℤ :=
  [8760184440106826693870592378518406192817796676566,
   8763824545693011844225336891670972183692939762329,
   8767455607529294699354624611022014328501621619898,
   8771077670442261745764845021750450140945265069859,
   8774690778926039557851102249346397782746330922023,
   8778294977145574312163580415382720283815826567512,
   8781890308939870963122232334046693994352174187779,
   8785476817825192674123758691519770951845406729754,
   8789054546998221087807061437791045010540008771040,
   8792623539339178009264405981663592998499100674045,
   8796183837414909066201052554242624006421618105997,
   8799735483481929900451864372623561228202841490393,
   8803278519489435435855218686179807104607898691595,
   8806812987082272758258386485878754089001890210626,
   8810338927603878134380455372612879905891131175781,
   8813856382099178687384990704165233267344434475126]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
lemma logs401_ok : checkLogs 401 logs401 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
def logs417 : List ℤ :=
  [8817365391317459238311198170845326971226330167682,
   8820865995715194813975692053917991792819673739593,
   8824358235458849313583501063739721484461449560819,
   8827842150427640818073156796970756283652472899659,
   8831317780216274018163190714694421660634431974903,
   8834785164137640229162777432632034680849875556314,
   8838244341225485452854347313171412866098060285735,
   8841695350237046939147569062983936188159843739007,
   8845138229655658692739067406686007380647609187151,
   8848573017693326362687559057029116808348467133205,
   8851999752293271945626800377215920194165680877565,
   8855418471132448726285949854121816296043769326404,
   8858829211624026872065832798158267807225440768451,
   8862232010919850091627395355839540793289055499097,
   8865626905912863760782654857648043444986217328451,
   8869013933239514912436061078715915366989763826982]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
lemma logs417_ok : checkLogs 417 logs417 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
def logs433 : List ℤ :=
  [8872393129282124480902806386104450691199852404512,
   8875764530171232184627749533197054929053092949390,
   8879128171787914425141793412294115795955319952231,
   8882484089766075574019383127966281045161076134596,
   8885832319494713013638923986433214427286927284824,
   8889172896120156291695069652386535889522444473971,
   8892505854548280743665761264684582588370006919166,
   8895831229446695931795422097899285467580272027751,
   8899149055246909243616692419404779223849112969852,
   8902459366146464987594436936314507304536210832809,
   8905762196111059318135431267739845909721874989719,
   8909057578876631316963138859399077906807301349366,
   8912345547951430552707375213504322454068778152767,
   8915626136618061435501515552758682939751810306790,
   8918899377935504678413371091964596640647108227982,
   8922165304741116172658115626340273867895905804618]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
lemma logs433_ok : checkLogs 433 logs433 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
def logs449 : List ℤ :=
  [8925423949652603578750906466127442143938801016462,
   8928675345069980931051369793882151795791966284379,
   8931919523177501548530206905026145122623539872329]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
lemma logs449_ok : checkLogs 449 logs449 = true := by decide +kernel
end SunFour.Ball

/-! The alternating series transform by repeated averaging of partial sums. -/
namespace SunFour.Accel
open Finset Filter Topology
noncomputable section

def diff (f : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0 => f
  | m+1 => fun n => diff f m n - diff f m (n+1)

def trunc (f : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0 => fun n => ∑ k ∈ range n, (-1 : ℂ)^k * f k
  | m+1 => fun n => (trunc f m n + trunc f m (n+1))/2

lemma step (f : ℕ → ℂ) (m n : ℕ) :
    trunc f m (n+1) - trunc f m n = (-1 : ℂ)^n * diff f m n / 2^m := by
  induction m generalizing n with
  | zero => simp [trunc, diff, sum_range_succ]
  | succ m ih =>
    simp only [trunc,diff]
    rw [pow_succ,
      show (trunc f m (n+1) + trunc f m (n+1+1))/2 -
        (trunc f m n + trunc f m (n+1))/2 =
        ((trunc f m (n+1) - trunc f m n) +
        (trunc f m (n+1+1) - trunc f m (n+1)))/2 by ring,
      ih, ih (n+1), pow_succ]
    ring

lemma limit {f : ℕ → ℂ} {L : ℂ} (h : Tendsto (trunc f 0) atTop (𝓝 L)) (m : ℕ) :
    Tendsto (trunc f m) atTop (𝓝 L) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    have ht := (ih.add (ih.comp (tendsto_add_atTop_nat 1))).div_const (2:ℂ)
    rw [show (L+L)/2=L by ring] at ht
    exact ht

lemma telescoping (f : ℕ → ℂ) (m n k : ℕ) :
    trunc f m (n+k) - trunc f m n =
    ∑ j ∈ range k, (-1 : ℂ)^(n+j)*diff f m (n+j)/2^m := by
  simp_rw [← step]
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,← ih,← Nat.add_assoc]; ring

lemma error {f : ℕ → ℂ} {L : ℂ} (h : Tendsto (trunc f 0) atTop (𝓝 L))
    (m n : ℕ) (g : ℕ → ℝ) (hg : ∀ k, ‖diff f m (n+k)‖ ≤ g k)
    (C : ℝ) (hc : ∀ k, ∑ j ∈ range k, g j ≤ C) :
    ‖L - trunc f m n‖ ≤ C / 2^m := by
  have hn : Tendsto (fun k : ℕ => n+k) atTop atTop := by simpa only [Nat.add_comm n] using tendsto_add_atTop_nat n
  have ht := (((limit h m).comp hn).sub_const (trunc f m n)).norm
  refine le_of_tendsto ht (Eventually.of_forall fun k => ?_)
  change ‖trunc f m (n+k) - trunc f m n‖ ≤ _
  rw [telescoping]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (div_le_div_of_nonneg_right (hc k) (by positivity : (0:ℝ) ≤ 2^m))
  rw [Finset.sum_div]
  refine sum_le_sum fun j _ => ?_
  simp only [norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right (hg j) (by positivity)

end
end SunFour.Accel

/-! The derivative bound for forward differences of the Dirichlet summand. -/
noncomputable section
namespace SunFour.Accel
open Complex

def delta (a : ℝ) (s : ℂ) : ℕ → ℝ → ℂ
  | 0 => fun x => (x : ℂ)^(-s)
  | m+1 => fun x => delta a s m x - delta a s m (x+a)

def rising (s : ℂ) : ℕ → ℝ
  | 0 => 1
  | m+1 => ‖s‖ * rising (s+1) m

lemma rising_nonneg (s : ℂ) (m : ℕ) : 0 ≤ rising s m := by
  induction m generalizing s with
  | zero => simp [rising]
  | succ m ih => exact mul_nonneg (norm_nonneg _) (ih _)

variable {s : ℂ} {a x : ℝ}
lemma delta_eq (s : ℂ) (a : ℝ) (m n : ℕ) :
    diff (fun k : ℕ => ((↑(a*k+1 : ℝ)) : ℂ)^(-s)) m n = delta a s m (a*n+1) := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    simp only [diff,delta,ih,Nat.cast_add,Nat.cast_one]
    ring_nf

lemma delta_deriv (ha : 0 ≤ a) (hs : 0 < s.re) (hx : 0 < x) (m : ℕ) :
    HasDerivAt (delta a s m) (-s * delta a (s+1) m x) x := by
  induction m generalizing x with
  | zero =>
    have hn : -s ≠ 0 := neg_ne_zero.mpr (fun h => by simp [h] at hs)
    simpa only [delta,neg_add_rev, sub_eq_add_neg, add_comm] using
      (hasDerivAt_ofReal_cpow_const hx.ne' hn)
  | succ m ih =>
    simp only [delta,mul_sub]
    exact (ih hx).sub ((ih (show 0 < x+a by linarith)).comp_add_const x a)

lemma delta_bound (ha : 0 ≤ a) (hs : 0 < s.re) (hx : 0 < x) (m : ℕ) :
    ‖delta a s m x‖ ≤ a^m * rising s m * x^(-s.re-(m:ℝ)) := by
  induction m generalizing x s with
  | zero => simp [delta,rising,norm_cpow_eq_rpow_re_of_pos hx]
  | succ m ih =>
    have hs' : 0 < (s+1).re := by simp; linarith
    have he : -(s+1).re-(m:ℝ) = -s.re-((m+1:ℕ):ℝ) := by simp; ring
    have hb (y : ℝ) (hy : y ∈ Set.Ici x) :
        ‖-s * delta a (s+1) m y‖ ≤ ‖s‖ * (a^m*rising (s+1) m*x^(-s.re-((m+1:ℕ):ℝ))) := by
      rw [norm_mul,norm_neg,← he]
      refine mul_le_mul_of_nonneg_left ((ih hs' (hx.trans_le hy)).trans ?_) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hy
        (by linarith [Nat.cast_nonneg (α := ℝ) m]))
        (mul_nonneg (pow_nonneg ha m) (rising_nonneg _ _))
    have ht := (convex_Ici x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy => (delta_deriv ha hs (hx.trans_le hy) m).hasDerivWithinAt) hb
      (show x ∈ Set.Ici x from Set.mem_Ici.mpr le_rfl) (show x+a ∈ Set.Ici x from Set.mem_Ici.mpr (le_add_of_nonneg_right ha))
    rw [add_sub_cancel_left,Real.norm_of_nonneg ha] at ht
    simp only [delta]
    rw [norm_sub_rev,rising,pow_succ]
    exact ht.trans_eq (by ring)
end SunFour.Accel
end

/-! A summable majorant for the Euler transformed tail. -/
namespace SunFour.Accel
open Finset Filter Topology
noncomputable section

lemma power_step {x : ℝ} (hx : 0 < x) {p : ℕ} (hp : 0 < p) :
    1/(x+1)^(p+1) ≤ 1/((p:ℝ)*x^p) - 1/((p:ℝ)*(x+1)^p) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have h := one_add_mul_le_pow (show -(2:ℝ) ≤ 1/x by
    linarith [show 0 < 1/x by positivity]) p
  rw [show 1+1/x=(x+1)/x by field_simp,div_pow] at h
  have hg : 1+(p:ℝ)/(x+1) ≤ (x+1)^p/x^p := by
    rw [mul_one_div] at h
    exact le_trans (add_le_add_right (div_le_div_of_nonneg_left hp'.le hx
      (le_add_of_nonneg_right zero_le_one)) _) h
  rw [pow_succ]
  field_simp at hg ⊢
  linarith

lemma power_sum {N p : ℕ} (hn : 0 < N) (hp : 0 < p) (k : ℕ) :
    ∑ j ∈ range k, 1/((N:ℝ)+j)^(p+1) ≤ (1+(N:ℝ)/p)/N^(p+1) := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  cases k with
  | zero => rw [sum_range_zero]; positivity
  | succ k =>
    have hb (l : ℕ) :
        (∑ j ∈ range l, 1/((N:ℝ)+j+1)^(p+1)) ≤
        1/((p:ℝ)*N^p) - 1/((p:ℝ)*(N+l)^p) := by
      induction l with
      | zero => simp
      | succ l ih =>
        rw [sum_range_succ,Nat.cast_succ,← add_assoc]
        linarith [power_step (show (0:ℝ) < N+l by positivity) hp]
    rw [sum_range_succ',Nat.cast_zero,add_zero]
    simp only [Nat.cast_succ,← add_assoc]
    have he : (1+(N:ℝ)/p)/N^(p+1) = 1/(p*N^p:ℝ) + 1/(N:ℝ)^(p+1) := by
      rw [pow_succ]; field_simp; ring
    rw [he]
    linarith [hb k,show (0:ℝ) ≤ 1/((p:ℝ)*(N+k)^p) by positivity]


def seqTerm (a : ℝ) (s : ℂ) (n : ℕ) := ((↑(a*n+1 : ℝ)) : ℂ)^(-s)

lemma majorant {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) (m n : ℕ) (hn : 0 < n) :
    ‖diff (seqTerm a s) m n‖ ≤ rising s m * (1/(n:ℝ)^m) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h : 0 < a*(n:ℝ) := by positivity
  unfold seqTerm
  rw [delta_eq]
  apply (delta_bound ha.le hs (show 0 < a*n+1 by positivity) m).trans
  have hx : (a*n+1)^(-s.re-(m:ℝ)) ≤ 1/(a*(n:ℝ))^m := by
    calc
      _ ≤ (a*n+1)^(-(m:ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ (a*n)^(-(m:ℝ)) := Real.rpow_le_rpow_of_nonpos h (by linarith) (by simp)
      _ = _ := by rw [Real.rpow_neg h.le,Real.rpow_natCast,one_div]
  apply (mul_le_mul_of_nonneg_left hx (mul_nonneg (pow_nonneg ha.le m)
    (rising_nonneg _ _))).trans_eq
  rw [mul_pow]
  field_simp

theorem euler_bound {a : ℝ} (ha : 0 < a) {s L : ℂ} (hs : 0 < s.re)
    (h : Tendsto (trunc (seqTerm a s) 0) atTop (𝓝 L))
    {N p : ℕ} (hn : 0 < N) (hp : 0 < p) :
    ‖L - trunc (seqTerm a s) (p+1) N‖ ≤
      (1+(N:ℝ)/p) * rising s (p+1) / (2*(N:ℝ))^(p+1) := by
  have he : (1+(N:ℝ)/p) * rising s (p+1) / (2*(N:ℝ))^(p+1) =
      (rising s (p+1) * ((1+(N:ℝ)/p)/N^(p+1))) / 2^(p+1) := by
    rw [mul_pow]; ring
  rw [he]
  apply error h (p+1) N (fun j => rising s (p+1)*(1/((N:ℝ)+j)^(p+1)))
  · intro j
    simpa only [Nat.cast_add] using majorant ha hs (p+1) (N+j) (by omega)
  intro k
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (power_sum hn hp k) (rising_nonneg _ _)

end
end SunFour.Accel

/-! Convergence and analyticity of alternating Dirichlet sums. -/
noncomputable section
namespace SunFour.Accel
open Complex Filter Topology Finset
def approx (a : ℝ) (n : ℕ) (s : ℂ) := trunc (seqTerm a s) 2 n
def increment (a : ℝ) (n : ℕ) (s : ℂ) := approx a (n+1+1) s - approx a (n+1) s
def value (a : ℝ) (s : ℂ) := (∑' n, increment a n s) + approx a 1 s

variable {a : ℝ} {s : ℂ}
lemma approx_diff (ha : 0 < a) (n : ℕ) : Differentiable ℂ (approx a n) := by
  have h (k : ℕ) : Differentiable ℂ (fun z => seqTerm a z k) :=
    fun z => differentiableAt_id.neg.const_cpow (.inl (ofReal_ne_zero.mpr (by positivity)))
  have g (m k : ℕ) : Differentiable ℂ (fun z => trunc (seqTerm a z) m k) := by
    induction m generalizing k with
    | zero =>
      simp only [trunc]
      exact Differentiable.fun_sum fun i _ => (h i).const_mul _
    | succ m ih =>
      exact ((ih k).add (ih (k+1))).div_const _
  exact g 2 n

lemma inc_bound (ha : 0 < a) (hs : 0 < s.re) (n : ℕ) :
    ‖increment a n s‖ ≤ rising s 2 * (1/((↑(n+1 : ℕ) : ℝ)^2)) := by
  unfold increment approx
  rw [step,norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    norm_pow,Complex.norm_ofNat]
  exact (div_le_self (norm_nonneg _) (by norm_num)).trans (majorant ha hs 2 (n+1) (by omega))

lemma major_sum (C : ℝ) : Summable (fun n : ℕ => C*(1/((↑(n+1 : ℕ) : ℝ)^2))) :=
  ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))).mul_left C

lemma value_analytic (ha : 0 < a) (hs : 0 < s.re) : AnalyticAt ℂ (value a) s := by
  let U := {w : ℂ | 0 < w.re ∧ rising w 2 < rising s 2+1}
  have hc : Continuous (fun w => rising w 2) := by simp only [rising]; fun_prop
  have ho : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt hc continuous_const)
  have hd : DifferentiableOn ℂ (fun z => ∑' n, increment a n z) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm (major_sum (rising s 2+1))
      (fun i => ((approx_diff ha (i+1+1)).sub (approx_diff ha (i+1))).differentiableOn)
      ho ?_
    intro i w hw
    exact (inc_bound ha hw.1 i).trans (mul_le_mul_of_nonneg_right hw.2.le (by positivity))
  exact ((hd.add (approx_diff ha 1).differentiableOn).analyticOnNhd ho) s
    ⟨hs,by linarith⟩

lemma approx_limit (ha : 0 < a) (hs : 0 < s.re) :
    Tendsto (trunc (seqTerm a s) 2) atTop (𝓝 (value a s)) := by
  have hu : Summable (fun n => increment a n s) :=
    Summable.of_norm_bounded (major_sum (rising s 2)) (inc_bound ha hs)
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply (hu.tendsto_sum_tsum_nat.add_const (approx a 1 s)).congr
  intro n
  change (∑ i ∈ range n, increment a i s) + approx a 1 s = approx a (n+1) s
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,increment,add_right_comm,ih]
    ring

lemma value_limit (ha : 0 < a) (hs : 0 < s.re) :
    Tendsto (trunc (seqTerm a s) 0) atTop (𝓝 (value a s)) := by
  let f := seqTerm a s
  have ht : Tendsto (fun n : ℕ => (-1:ℂ)^n*f n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hu : Tendsto (fun n : ℕ => a*n+1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
    apply ((tendsto_rpow_neg_atTop hs).comp hu).congr
    intro n
    simp only [f,seqTerm,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
      norm_cpow_eq_rpow_re_of_pos (show 0 < a*n+1 by positivity),neg_re,Function.comp_apply]
  have hd (n : ℕ) : trunc f 2 n - (3*((-1:ℂ)^n*f n)+(-1:ℂ)^(n+1)*f (n+1))/4 =
      trunc f 0 n := by
    simp only [trunc,sum_range_succ]
    ring
  have hu := (approx_limit ha hs).sub
    (((ht.const_mul 3).add (ht.comp (tendsto_add_atTop_nat 1))).div_const 4)
  rw [mul_zero,add_zero,zero_div,sub_zero] at hu
  exact hu.congr hd
end SunFour.Accel
end

/-! Identification of the two arithmetic progressions by analytic continuation. -/
noncomputable section
namespace SunFour.Accel
open Complex Filter Topology Finset OMA.S_oeis_a401365
variable {s : ℂ}

lemma beta_initial (hs : 1 < s.re) : value 2 s = betaL s := by
  let f := LSeries.term (fun n : ℕ => ch n) s
  have hf : Summable f := ch.LSeriesSummable_of_one_lt_re hs
  have he : HasSum (fun i => f (2*i)) 0 := by
    have h (i : ℕ) : f (2*i) = 0 := by
      rw [show f (2*i) = _ from LSeries.term_of_ne_zero' (ne_zero_of_one_lt_re hs) _ _,
        ch_nat,chi,if_neg (by omega),if_neg (by omega),Int.cast_zero,zero_div]
    simp only [h]
    exact hasSum_zero
  have ho := (hf.comp_injective (show Function.Injective (fun n : ℕ => 2*n+1) by
    intro i j h; dsimp at h; omega)).hasSum
  have hβ : HasSum f (betaL s) := by
    rw [betaL,ch.LFunction_eq_LSeries hs]
    exact hf.hasSum
  have hv := (HasSum.even_add_odd (f := f) he ho).unique hβ
  rw [zero_add] at hv
  rw [← hv]
  refine tendsto_nhds_unique (value_limit (by norm_num) (by linarith : 0 < s.re)) ?_
  apply ho.tendsto_sum_nat.congr
  intro n
  simp only [trunc, Function.comp_apply]
  apply sum_congr rfl
  intro i _
  have hc : (chi (2*i+1) : ℂ) = (-1:ℂ)^i := by
    rcases Nat.even_or_odd i with h|h
    · rw [h.neg_one_pow,chi,if_pos (by obtain ⟨j,hj⟩ := h; omega),Int.cast_one]
    · rw [h.neg_one_pow,chi,if_neg (by obtain ⟨j,hj⟩ := h; omega),
        if_pos (by obtain ⟨j,hj⟩ := h; omega),Int.cast_neg,Int.cast_one]
  unfold f
  rw [LSeries.term_of_ne_zero (by omega),ch_nat,hc,seqTerm,cpow_neg,div_eq_mul_inv]
  push_cast
  rfl

theorem beta_eq (hs : 0 < s.re) : value 2 s = betaL s := by
  have hf : AnalyticOnNhd ℂ (value 2) {z | 0 < z.re} :=
    fun _ h => value_analytic (by norm_num) h
  have hg : AnalyticOnNhd ℂ betaL {z | 0 < z.re} :=
    fun z _ => (DirichletCharacter.differentiable_LFunction ch_ne).analyticAt z
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_halfSpace_re_gt _).isPreconnected
    (z₀ := 2) (by change 0 < (2:ℂ).re; norm_num) ?_ hs
  filter_upwards [continuous_re.continuousAt.eventually (Ioi_mem_nhds
    (by norm_num : (1:ℝ) < (2:ℂ).re))] with z hz
  exact beta_initial hz

def eta (z : ℂ) := (1-2*(2:ℂ)^(-z))*riemannZeta z

lemma eta_initial (hs : 1 < s.re) : value 1 s = eta s := by
  let f (n : ℕ) := ((↑(n+1 : ℕ)) : ℂ)^(-s)
  have hf : HasSum f (riemannZeta s) := by
    have hz : HasSum (LSeries.term 1 s) (riemannZeta s) := LSeriesHasSum_one hs
    have hu := (hasSum_nat_add_iff (f := LSeries.term 1 s) (g := riemannZeta s) 1).mpr
      (by simpa using hz)
    refine hu.congr_fun fun n => ?_
    unfold f
    rw [LSeries.term_of_ne_zero (by omega),cpow_neg,Pi.one_apply,one_div]
  have ho : HasSum (fun n => f (2*n+1)) ((2:ℂ)^(-s)*riemannZeta s) := by
    refine (hf.mul_left _).congr_fun fun n => ?_
    have he := mul_cpow_ofReal_nonneg (show (0:ℝ) ≤ 2 by norm_num)
      (show (0:ℝ) ≤ (n:ℝ)+1 by positivity) (-s)
    push_cast at he
    unfold f
    push_cast
    rw [← he]
    ring_nf
  have hu := (hf.summable.comp_injective (show Function.Injective (fun n : ℕ => 2*n) by
    intro i j h; dsimp at h; omega)).hasSum
  have he := (HasSum.even_add_odd (f := f) hu ho).unique hf
  have ht : HasSum (fun n => (-1:ℂ)^n * f n) (eta s) := by
    have heq : eta s = (∑' n, f (2*n)) + -((2:ℂ)^(-s)*riemannZeta s) := by
      unfold eta
      simp only [Function.comp_def] at he
      linear_combination -he
    rw [heq]
    apply HasSum.even_add_odd
    · exact hu.congr_fun fun i => by simp [pow_mul]
    · exact ho.neg.congr_fun fun i => by simp [pow_succ,pow_mul]
  refine tendsto_nhds_unique (value_limit (by norm_num) (by linarith : 0 < s.re)) ?_
  apply ht.tendsto_sum_nat.congr
  intro n
  simp [trunc,seqTerm,f]

theorem eta_eq (hs : 0 < s.re) (hi : 0 < s.im) : value 1 s = eta s := by
  let U := {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im}
  have hf : AnalyticOnNhd ℂ (value 1) U := fun _ h => value_analytic one_pos h.1
  have hg : AnalyticOnNhd ℂ eta U := by
    apply DifferentiableOn.analyticOnNhd _
      ((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_im))
    intro z hz
    have hn : z ≠ 1 := fun e => by have := hz.2; simp [e] at this
    exact ((differentiableAt_const _).sub
      ((differentiableAt_id.neg.const_cpow (.inl (by norm_num : (2:ℂ) ≠ 0))).const_mul _)
      |>.mul (differentiableAt_riemannZeta hn)).differentiableWithinAt
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg
    ((convex_halfSpace_re_gt _).inter (convex_halfSpace_im_gt _)).isPreconnected
    (z₀ := 2+I) (by simp [U]) ?_ ⟨hs, hi⟩
  filter_upwards [continuous_re.continuousAt.eventually (Ioi_mem_nhds
    (by norm_num : (1:ℝ) < (2+I).re))] with z hz
  exact eta_initial hz
end SunFour.Accel
end

/-! Evaluate the averaged truncation in one pass over the partial sums. -/
namespace SunFour.Accel
open Finset

def binom (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => binom m k * (m-k) / (k+1)

lemma binom_eq (m k : ℕ) : binom m k = m.choose k := by
  induction k with
  | zero => simp [binom]
  | succ k ih =>
    rw [binom,ih,← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (by omega)]

lemma pascal (m : ℕ) (F : ℕ → ℂ) :
    (∑ i ∈ range (m+1+1), ((m+1).choose i : ℂ) * F i) =
    (∑ i ∈ range (m+1), (m.choose i : ℂ) * F i) +
    (∑ i ∈ range (m+1), (m.choose i : ℂ) * F (i+1)) := by
  rw [sum_range_succ']
  simp only [Nat.choose_succ_succ',Nat.cast_add,add_mul,sum_add_distrib,
    Nat.choose_zero_right,Nat.cast_one,one_mul]
  have h : (∑ i ∈ range (m+1), (m.choose (i+1) : ℂ) * F (i+1)) + F 0 =
      ∑ i ∈ range (m+1), (m.choose i : ℂ) * F i := by
    have he := sum_range_succ' (fun i => (m.choose i : ℂ)*F i) (m+1)
    rw [sum_range_succ _ (m+1)] at he
    simpa using he.symm
  rw [← h]
  ring

lemma weighted (f : ℕ → ℂ) (m N : ℕ) :
    trunc f m N =
      (∑ i ∈ range (m+1), (m.choose i : ℂ) * trunc f 0 (N+i)) / 2^m := by
  induction m generalizing N with
  | zero => simp
  | succ m ih =>
    rw [pascal m (fun i => trunc f 0 (N+i))]
    change (trunc f m N + trunc f m (N+1))/2 = _
    rw [ih,ih]
    simp_rw [show ∀ i, N+1+i = N+(i+1) by intro i; omega]
    rw [pow_succ,← add_div,div_div]

def partSum (f : ℕ → Ball) : ℕ → Ball
  | 0 => Ball.zero
  | n+1 => (partSum f n).add (if n % 2 = 0 then f n else (f n).neg)

def scaleTerm (b : Ball) (k : ℕ) : Ball :=
  ⟨b.x*k,b.y*k,b.r*k⟩

lemma scaleTerm_ok {b : Ball} {z : ℂ} (h : b.Holds z) (k : ℕ) :
    (scaleTerm b k).Holds (z*k) := by
  have he : (scaleTerm b k).ctr = b.ctr*k := by
    simp [scaleTerm,Ball.ctr]
    ring
  unfold Ball.Holds Ball.Near
  rw [he, mul_right_comm z, ← sub_mul, norm_mul, Complex.norm_natCast]
  simp only [scaleTerm,Int.cast_mul,Int.cast_natCast]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

def totals (f : ℕ → Ball) (m N : ℕ) : ℕ → Ball
  | 0 => Ball.zero
  | k+1 => (totals f m N k).add (scaleTerm (partSum f (N+k)) (binom m k))

def evaluate (f : ℕ → Ball) (m N : ℕ) : Ball :=
  (totals f m N (m+1)).divN (2^m)

variable {f : ℕ → Ball} {g : ℕ → ℂ}
lemma partSum_ok (n : ℕ) (h : ∀ i < n, (f i).Holds (g i)) :
    (partSum f n).Holds (trunc g 0 n) := by
  induction n with
  | zero => simpa [partSum,trunc] using Ball.zero_ok
  | succ n ih =>
    simp only [trunc,sum_range_succ,partSum]
    apply Ball.Holds.add (ih fun i hi => h i (by omega))
    have ht := h n (by omega)
    rcases Nat.even_or_odd n with he | he
    · rw [if_pos (Nat.even_iff.mp he),he.neg_one_pow,one_mul]
      exact ht
    · rw [if_neg (by have := Nat.odd_iff.mp he; omega),he.neg_one_pow,neg_one_mul]
      exact ht.neg

lemma evaluate_ok (m N : ℕ) (h : ∀ i < N+m, (f i).Holds (g i)) :
    (evaluate f m N).Holds (trunc g m N) := by
  have ht (k : ℕ) (hk : k ≤ m+1) : (totals f m N k).Holds
      (∑ i ∈ range k, (m.choose i : ℂ)*trunc g 0 (N+i)) := by
    induction k with
    | zero => simpa [totals] using Ball.zero_ok
    | succ k ih =>
      rw [totals,sum_range_succ,mul_comm ((m.choose k : ℕ) : ℂ)]
      apply Ball.Holds.add (ih (by omega))
      rw [binom_eq]
      exact scaleTerm_ok (partSum_ok (N+k) (fun i hi => h i (by omega))) _
  rw [weighted,evaluate]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using (ht _ le_rfl).divN (show 0 < (2:ℕ)^m by positivity)
end SunFour.Accel

/-! Certified evaluation of the finite sum for beta and eta. -/
namespace SunFour.Accel
open Complex Ball

def logBlocks : List (List ℤ) :=
  [logs1, logs17, logs33, logs49, logs65, logs81, logs97, logs113, logs129, logs145, logs161, logs177, logs193, logs209, logs225, logs241, logs257, logs273, logs289, logs305, logs321, logs337, logs353, logs369, logs385, logs401, logs417, logs433, logs449]

def readLog (i : ℕ) : ℤ := (((logBlocks[i/16]?).getD [])[i%16]?).getD 0
def agrees (l : List ℤ) : Bool := (List.range l.length).all fun i =>
  decide (readLog i = (l[i]?).getD 0)
def Aligned (l : List ℤ) := checkLogs 1 l = true ∧ agrees l = true

def ell (_l : List ℤ) (n : ℕ) := (logBall (readLog n)).neg
def fits (v : Ball) : Bool := decide ((v.size + v.r)*2048 ≤ Q * (2:ℤ)^22)

-- Entries store factors minus one. The test checks their product before use.
def factors : List (List (List ℕ)) :=
  [[[], [1], [2], [1, 1], [4], [1, 2], [6], [1, 1, 1], [2, 2], [1, 4], [10], [1, 1, 2], [12], [1, 6], [2, 4], [1, 1, 1, 1]],
   [[16], [1, 2, 2], [18], [1, 1, 4], [2, 6], [1, 10], [22], [1, 1, 1, 2], [4, 4], [1, 12], [2, 2, 2], [1, 1, 6], [28], [1, 2, 4], [30], [1, 1, 1, 1, 1]],
   [[2, 10], [1, 16], [4, 6], [1, 1, 2, 2], [36], [1, 18], [2, 12], [1, 1, 1, 4], [40], [1, 2, 6], [42], [1, 1, 10], [2, 2, 4], [1, 22], [46], [1, 1, 1, 1, 2]],
   [[6, 6], [1, 4, 4], [2, 16], [1, 1, 12], [52], [1, 2, 2, 2], [4, 10], [1, 1, 1, 6], [2, 18], [1, 28], [58], [1, 1, 2, 4], [60], [1, 30], [2, 2, 6], [1, 1, 1, 1, 1, 1]],
   [[4, 12], [1, 2, 10], [66], [1, 1, 16], [2, 22], [1, 4, 6], [70], [1, 1, 1, 2, 2], [72], [1, 36], [2, 4, 4], [1, 1, 18], [6, 10], [1, 2, 12], [78], [1, 1, 1, 1, 4]],
   [[2, 2, 2, 2], [1, 40], [82], [1, 1, 2, 6], [4, 16], [1, 42], [2, 28], [1, 1, 1, 10], [88], [1, 2, 2, 4], [6, 12], [1, 1, 22], [2, 30], [1, 46], [4, 18], [1, 1, 1, 1, 1, 2]],
   [[96], [1, 6, 6], [2, 2, 10], [1, 1, 4, 4], [100], [1, 2, 16], [102], [1, 1, 1, 12], [2, 4, 6], [1, 52], [106], [1, 1, 2, 2, 2], [108], [1, 4, 10], [2, 36], [1, 1, 1, 1, 6]],
   [[112], [1, 2, 18], [4, 22], [1, 1, 28], [2, 2, 12], [1, 58], [6, 16], [1, 1, 1, 2, 4], [10, 10], [1, 60], [2, 40], [1, 1, 30], [4, 4, 4], [1, 2, 2, 6], [126], [1, 1, 1, 1, 1, 1, 1]],
   [[2, 42], [1, 4, 12], [130], [1, 1, 2, 10], [6, 18], [1, 66], [2, 2, 2, 4], [1, 1, 1, 16], [136], [1, 2, 22], [138], [1, 1, 4, 6], [2, 46], [1, 70], [10, 12], [1, 1, 1, 1, 2, 2]],
   [[4, 28], [1, 72], [2, 6, 6], [1, 1, 36], [148], [1, 2, 4, 4], [150], [1, 1, 1, 18], [2, 2, 16], [1, 6, 10], [4, 30], [1, 1, 2, 12], [156], [1, 78], [2, 52], [1, 1, 1, 1, 1, 4]],
   [[6, 22], [1, 2, 2, 2, 2], [162], [1, 1, 40], [2, 4, 10], [1, 82], [166], [1, 1, 1, 2, 6], [12, 12], [1, 4, 16], [2, 2, 18], [1, 1, 42], [172], [1, 2, 28], [4, 4, 6], [1, 1, 1, 1, 10]],
   [[2, 58], [1, 88], [178], [1, 1, 2, 2, 4], [180], [1, 6, 12], [2, 60], [1, 1, 1, 22], [4, 36], [1, 2, 30], [10, 16], [1, 1, 46], [2, 2, 2, 6], [1, 4, 18], [190], [1, 1, 1, 1, 1, 1, 2]],
   [[192], [1, 96], [2, 4, 12], [1, 1, 6, 6], [196], [1, 2, 2, 10], [198], [1, 1, 1, 4, 4], [2, 66], [1, 100], [6, 28], [1, 1, 2, 16], [4, 40], [1, 102], [2, 2, 22], [1, 1, 1, 1, 12]],
   [[10, 18], [1, 2, 4, 6], [210], [1, 1, 52], [2, 70], [1, 106], [4, 42], [1, 1, 1, 2, 2, 2], [6, 30], [1, 108], [2, 72], [1, 1, 4, 10], [12, 16], [1, 2, 36], [222], [1, 1, 1, 1, 1, 6]],
   [[2, 2, 4, 4], [1, 112], [226], [1, 1, 2, 18], [228], [1, 4, 22], [2, 6, 10], [1, 1, 1, 28], [232], [1, 2, 2, 12], [4, 46], [1, 1, 58], [2, 78], [1, 6, 16], [238], [1, 1, 1, 1, 2, 4]],
   [[240], [1, 10, 10], [2, 2, 2, 2, 2], [1, 1, 60], [4, 6, 6], [1, 2, 40], [12, 18], [1, 1, 1, 30], [2, 82], [1, 4, 4, 4], [250], [1, 1, 2, 2, 6], [10, 22], [1, 126], [2, 4, 16], [1, 1, 1, 1, 1, 1, 1, 1]],
   [[256], [1, 2, 42], [6, 36], [1, 1, 4, 12], [2, 2, 28], [1, 130], [262], [1, 1, 1, 2, 10], [4, 52], [1, 6, 18], [2, 88], [1, 1, 66], [268], [1, 2, 2, 2, 4], [270], [1, 1, 1, 1, 16]],
   [[2, 6, 12], [1, 136], [4, 4, 10], [1, 1, 2, 22], [276], [1, 138], [2, 2, 30], [1, 1, 1, 4, 6], [280], [1, 2, 46], [282], [1, 1, 70], [2, 4, 18], [1, 10, 12], [6, 40], [1, 1, 1, 1, 1, 2, 2]],
   [[16, 16], [1, 4, 28], [2, 96], [1, 1, 72], [292], [1, 2, 6, 6], [4, 58], [1, 1, 1, 36], [2, 2, 2, 10], [1, 148], [12, 22], [1, 1, 2, 4, 4], [6, 42], [1, 150], [2, 100], [1, 1, 1, 1, 18]],
   [[4, 60], [1, 2, 2, 16], [306], [1, 1, 6, 10], [2, 102], [1, 4, 30], [310], [1, 1, 1, 2, 12], [312], [1, 156], [2, 2, 4, 6], [1, 1, 78], [316], [1, 2, 52], [10, 28], [1, 1, 1, 1, 1, 1, 4]],
   [[2, 106], [1, 6, 22], [16, 18], [1, 1, 2, 2, 2, 2], [4, 4, 12], [1, 162], [2, 108], [1, 1, 1, 40], [6, 46], [1, 2, 4, 10], [330], [1, 1, 82], [2, 2, 36], [1, 166], [4, 66], [1, 1, 1, 1, 2, 6]],
   [[336], [1, 12, 12], [2, 112], [1, 1, 4, 16], [10, 30], [1, 2, 2, 18], [6, 6, 6], [1, 1, 1, 42], [2, 4, 22], [1, 172], [346], [1, 1, 2, 28], [348], [1, 4, 4, 6], [2, 2, 2, 12], [1, 1, 1, 1, 1, 10]],
   [[352], [1, 2, 58], [4, 70], [1, 1, 88], [2, 6, 16], [1, 178], [358], [1, 1, 1, 2, 2, 4], [18, 18], [1, 180], [2, 10, 10], [1, 1, 6, 12], [4, 72], [1, 2, 60], [366], [1, 1, 1, 1, 22]],
   [[2, 2, 40], [1, 4, 36], [6, 52], [1, 1, 2, 30], [372], [1, 10, 16], [2, 4, 4, 4], [1, 1, 1, 46], [12, 28], [1, 2, 2, 2, 6], [378], [1, 1, 4, 18], [2, 126], [1, 190], [382], [1, 1, 1, 1, 1, 1, 1, 2]],
   [[4, 6, 10], [1, 192], [2, 2, 42], [1, 1, 96], [388], [1, 2, 4, 12], [16, 22], [1, 1, 1, 6, 6], [2, 130], [1, 196], [4, 78], [1, 1, 2, 2, 10], [396], [1, 198], [2, 6, 18], [1, 1, 1, 1, 4, 4]],
   [[400], [1, 2, 66], [12, 30], [1, 1, 100], [2, 2, 2, 2, 4], [1, 6, 28], [10, 36], [1, 1, 1, 2, 16], [408], [1, 4, 40], [2, 136], [1, 1, 102], [6, 58], [1, 2, 2, 22], [4, 82], [1, 1, 1, 1, 1, 12]],
   [[2, 138], [1, 10, 18], [418], [1, 1, 2, 4, 6], [420], [1, 210], [2, 2, 46], [1, 1, 1, 52], [4, 4, 16], [1, 2, 70], [6, 60], [1, 1, 106], [2, 10, 12], [1, 4, 42], [430], [1, 1, 1, 1, 2, 2, 2]],
   [[432], [1, 6, 30], [2, 4, 28], [1, 1, 108], [18, 22], [1, 2, 72], [438], [1, 1, 1, 4, 10], [2, 2, 6, 6], [1, 12, 16], [442], [1, 1, 2, 36], [4, 88], [1, 222], [2, 148], [1, 1, 1, 1, 1, 1, 6]],
   [[448], [1, 2, 2, 4, 4], [10, 40]]]

def plan (i : ℕ) := (((factors[i/16]?).getD [])[i%16]?).getD []
def base : List ℕ → ℕ
  | [] => 1
  | i::is => (i+1) * base is

def atom (l : List ℤ) (b : Ball) (i : ℕ) :=
  let v := (ell l i).mul b
  if b.r ≠ 0 ∨ b.y % 2^154 = 0 then v.shortExp 22 else v.expBall 22

def assemble (l : List ℤ) (b : Ball) : List ℕ → Ball
  | [] => unit
  | i::is => (atom l b i).mul (assemble l b is)

def ready (l : List ℤ) (b : Ball) (is : List ℕ) :=
  is.all fun i => decide (i < l.length) && fits ((ell l i).mul b)

def admissible (l : List ℤ) (a : ℕ) (b : Ball) (m N : ℕ) : Bool :=
  (List.range (N+m)).all fun i =>
    decide (a*i < l.length) && (decide (base (plan (a*i)) = a*i+1) && ready l b (plan (a*i)))
def term (l : List ℤ) (a : ℕ) (b : Ball) (n : ℕ) := assemble l b (plan (a*n))
def total (l : List ℤ) (a : ℕ) (b : Ball) (m N : ℕ) :=
  evaluate (term l a b) m N

variable {l : List ℤ} {a m N p : ℕ} {b : Ball} {s : ℂ}

lemma ell_ok (hl : Aligned l) {n : ℕ} (hn : n < l.length) :
    (ell l n).Holds (-((Real.log (n+1:ℝ)):ℂ)) := by
  have ht := (logs_ok hl.1 n hn).neg
  have ha : readLog n = (l[n]?).getD 0 :=
    of_decide_eq_true (List.all_eq_true.mp hl.2 n (List.mem_range.mpr hn))
  rw [Nat.add_comm, Nat.cast_add,Nat.cast_one] at ht
  simpa only [ell,ha,List.getElem?_eq_getElem hn,Option.getD_some] using ht

lemma assemble_ok (hl : Aligned l) (hb : b.Holds s)
    (is : List ℕ) (hc : ready l b is = true) :
    (assemble l b is).Holds ((base is : ℂ)^(-s)) := by
  induction is with
  | nil => simpa [assemble,base] using unit_ok
  | cons i is ih =>
    simp only [ready,List.all_cons,Bool.and_eq_true,decide_eq_true_eq,fits] at hc
    rw [assemble,base,Nat.cast_mul,natCast_mul_natCast_cpow]
    refine Holds.mul ?_ (ih hc.2)
    have hg := (ell_ok hl hc.1.1).mul hb
    have hx : 0 < (i:ℝ)+1 := by positivity
    rw [← ofReal_natCast, Nat.cast_add, Nat.cast_one,
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ← ofReal_log hx.le, mul_neg, ← neg_mul]
    unfold atom
    split
    · exact hg.shortExp 22 hc.1.2
    · exact hg.expBall 22 hc.1.2

lemma term_ok (hl : Aligned l) (hb : b.Holds s)
    (hc : admissible l a b m N = true) (i : ℕ) (hi : i < N+m) :
    (term l a b i).Holds (seqTerm a s i) := by
  have ht := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
  have hg := assemble_ok hl hb _ ht.2.2
  rw [ht.2.1] at hg
  simpa only [term,seqTerm,Nat.cast_add,Nat.cast_mul,Nat.cast_one,ofReal_add,
    ofReal_mul,ofReal_natCast,ofReal_one] using hg

lemma total_ok (hl : Aligned l) (hb : b.Holds s)
    (hc : admissible l a b m N = true) :
    (total l a b m N).Holds (trunc (seqTerm a s) m N) :=
  evaluate_ok _ _ (term_ok hl hb hc)

lemma value_ok (hl : Aligned l) (hb : b.Holds s)
    (hc : admissible l a b (p+1) N = true)
    (ha : 0 < a) (hs : 0 < s.re) (hn : 0 < N) (hp : 0 < p)
    (e : ℤ) (he : (1+(N:ℝ)/p) * rising s (p+1) / (2*(N:ℝ))^(p+1) * Q ≤ e) :
    ((total l a b (p+1) N).widen e).Holds (value a s) := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  exact (total_ok hl hb hc).widen ((mul_le_mul_of_nonneg_right
    (euler_bound ha' hs (value_limit ha' hs) hn hp) scale_pos.le).trans he)
end SunFour.Accel

/-! Squared integer test for the remainder on a rectangle. -/
namespace SunFour.Accel
open Complex Ball

def fac (Y : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m+1, k => (k*k + Y*Y) * fac Y m (k+1)

def enough (N p Y : ℕ) (e : ℤ) : Bool :=
  decide (0 ≤ e ∧ (((p:ℤ)+N)*Q)^2 * (fac Y (p+1) 2 : ℤ) ≤
    ((p:ℤ)*e*(2*N : ℤ)^(p+1))^2)

lemma rising_sq {s : ℂ} {Y k : ℕ} (hr : |s.re| ≤ k) (hi : |s.im| ≤ Y) (m : ℕ) :
    (rising s m)^2 ≤ (fac Y m k : ℝ) := by
  induction m generalizing s k with
  | zero => simp [rising,fac]
  | succ m ih =>
    have hr' : |(s+1).re| ≤ (↑(k+1:ℕ):ℝ) := by
      rw [add_re,one_re,Nat.cast_succ]
      exact (abs_add_le _ _).trans (add_le_add hr (by simp))
    have hi' : |(s+1).im| ≤ Y := by simpa using hi
    have hn : ‖s‖^2 ≤ (k:ℝ)*k+(Y:ℝ)*Y := by
      rw [Complex.sq_norm,normSq_apply]
      simpa only [← sq,sq_abs] using add_le_add
        (pow_le_pow_left₀ (abs_nonneg _) hr 2) (pow_le_pow_left₀ (abs_nonneg _) hi 2)
    rw [rising,fac,mul_pow]
    push_cast
    exact mul_le_mul hn (ih hr' hi') (sq_nonneg _) (by positivity)

lemma enough_ok {s : ℂ} {N p Y : ℕ} {e : ℤ}
    (hr : |s.re| ≤ 2) (hi : |s.im| ≤ Y) (hn : 0 < N) (hp : 0 < p)
    (hc : enough N p Y e = true) :
    (1+(N:ℝ)/p) * rising s (p+1) / (2*(N:ℝ))^(p+1) * Q ≤ e := by
  simp only [enough, decide_eq_true_eq] at hc
  have he : (0:ℝ) ≤ e := by exact_mod_cast hc.1
  have hb : (((p:ℝ)+N)*Q)^2 * (fac Y (p+1) 2 : ℝ) ≤
      ((p:ℝ)*e*(2*N:ℝ)^(p+1))^2 := by exact_mod_cast hc.2
  have hh := rising_sq (k := 2) (by simpa using hr) hi (p+1)
  have hg : ((p:ℝ)+N)*Q*rising s (p+1) ≤ (p:ℝ)*e*(2*N:ℝ)^(p+1) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans hb
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  field_simp
  rw [mul_comm (2:ℝ) (N:ℝ)] at hg
  linarith
end SunFour.Accel

/-! A kernel test for a small beta value at an exact dyadic center. -/
namespace SunFour.Accel
open Complex Ball

def centerBall (j : ℤ) : Ball := ⟨Q/2,j*2^56,0⟩
noncomputable def center (j : ℤ) : ℝ := j/2^104

def smallTest (l : List ℤ) (j : ℤ) (N p Y : ℕ) (e : ℤ) : Bool :=
  let b := centerBall j
  let v := total l 2 b (p+1) N
  enough N p Y e && admissible l 2 b (p+1) N &&
    decide (0 < N ∧ 0 < p ∧ 0 ≤ j ∧ j ≤ (Y:ℤ)*2^104 ∧ (v.size+v.r+e)*2^105 ≤ Q)

lemma center_ok (j : ℤ) : (centerBall j).Holds (line (center j)) := by
  have hc : line (center j)*Q = (centerBall j).ctr := by
    norm_num [line,center,ctr,centerBall,Q]
    ring
  simp only [Holds,Near,hc,sub_self,norm_zero,centerBall,Int.cast_zero,le_refl]

lemma small_ok {l : List ℤ} {j : ℤ} {N p Y : ℕ} {e : ℤ}
    (hl : Aligned l) (ht : smallTest l j N p Y e = true) :
    ‖betaL (line (center j))‖ ≤ 1/2^105 := by
  simp only [smallTest,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨he,hc⟩,hn,hp,hj,hy,hv⟩ := ht
  have hs : 0 < (line (center j)).re := by rw [line_re]; norm_num
  have hr : |(line (center j)).re| ≤ 2 := by rw [line_re]; norm_num
  have hi : |(line (center j)).im| ≤ Y := by
    have hh : (j:ℝ) ≤ (Y:ℝ)*2^104 := by exact_mod_cast hy
    rw [show (line (center j)).im = center j by simp [line]]
    rw [center,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    exact hh
  have h := value_ok hl (center_ok j) hc (by decide) hs hn hp e
      (enough_ok hr hi hn hp he)
  rw [Nat.cast_ofNat, beta_eq hs] at h
  have hb := h.norm
  have hh : (((total l 2 (centerBall j) (p+1) N).size +
      (total l 2 (centerBall j) (p+1) N).r + e : ℤ) : ℝ)*2^105 ≤ Q := by exact_mod_cast hv
  simp only [widen,size,Int.cast_add] at hb hh
  apply le_of_mul_le_mul_right _ scale_pos
  linarith
end SunFour.Accel

namespace SunFour.Ball
lemma check_join {n : ℕ} {l r : List ℤ} (hl : checkLogs n l = true)
    (hr : checkLogs (n+l.length) r = true) : checkLogs n (l++r) = true := by
  induction l generalizing n with
  | nil => simpa using hr
  | cons a l ih =>
    rw [checkLogs,Bool.and_eq_true] at hl
    rw [List.cons_append,checkLogs,hl.1,Bool.true_and]
    apply ih hl.2
    rw [List.length_cons,show n+(l.length+1) = n+1+l.length by omega] at hr
    exact hr

def table : List ℤ := logs1 ++ (logs17 ++ (logs33 ++ (logs49 ++ (logs65 ++ (logs81 ++ (logs97 ++ (logs113 ++ (logs129 ++ (logs145 ++ (logs161 ++ (logs177 ++ (logs193 ++ (logs209 ++ (logs225 ++ (logs241 ++ (logs257 ++ (logs273 ++ (logs289 ++ (logs305 ++ (logs321 ++ (logs337 ++ (logs353 ++ (logs369 ++ (logs385 ++ (logs401 ++ (logs417 ++ (logs433 ++ (logs449))))))))))))))))))))))))))))
set_option maxRecDepth 8192 in
lemma table_checked : checkLogs 1 table = true := by
  unfold table
  refine check_join logs1_ok ?_
  refine check_join logs17_ok ?_
  refine check_join logs33_ok ?_
  refine check_join logs49_ok ?_
  refine check_join logs65_ok ?_
  refine check_join logs81_ok ?_
  refine check_join logs97_ok ?_
  refine check_join logs113_ok ?_
  refine check_join logs129_ok ?_
  refine check_join logs145_ok ?_
  refine check_join logs161_ok ?_
  refine check_join logs177_ok ?_
  refine check_join logs193_ok ?_
  refine check_join logs209_ok ?_
  refine check_join logs225_ok ?_
  refine check_join logs241_ok ?_
  refine check_join logs257_ok ?_
  refine check_join logs273_ok ?_
  refine check_join logs289_ok ?_
  refine check_join logs305_ok ?_
  refine check_join logs321_ok ?_
  refine check_join logs337_ok ?_
  refine check_join logs353_ok ?_
  refine check_join logs369_ok ?_
  refine check_join logs385_ok ?_
  refine check_join logs401_ok ?_
  refine check_join logs417_ok ?_
  refine check_join logs433_ok ?_
  exact logs449_ok
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
lemma table_ok : Accel.Aligned table := ⟨table_checked, by decide +kernel⟩
end SunFour.Ball

namespace SunFour.Accel
open Ball

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 32768 in
lemma small_0 : ‖betaL (line (center 122119351887734540529704397806958))‖ ≤ 1/2^105 := by
  exact small_ok (N := 60) (p := 53) (Y := 10) (e := 281474976710656) table_ok (by decide +kernel)
end SunFour.Accel

/-! Enclosure of the derivative from the differentiated finite sum and Cauchy's estimate. -/
namespace SunFour.Accel
open Ball Complex Metric Finset

def dTotal (l : List ℤ) (b : Ball) (m N : ℕ) :=
  evaluate (fun i => (ell l (2*i)).mul (term l 2 b i)) m N

noncomputable def slope (s : ℂ) (i : ℕ) :=
  -((Real.log ((2:ℝ)*i+1)):ℂ) * seqTerm 2 s i

lemma slope_ok (s : ℂ) (i : ℕ) :
    HasDerivAt (fun z => seqTerm 2 z i) (slope s i) s := by
  have hx : 0 < (2:ℝ)*i+1 := by positivity
  have he (z : ℂ) : seqTerm 2 z i = exp (-((Real.log (2*i+1:ℝ)):ℂ)*z) := by
    rw [seqTerm,cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),← ofReal_log hx.le,
      mul_neg,neg_mul]
  simp only [slope,he]
  simpa only [mul_one,one_mul,mul_comm] using
    (((hasDerivAt_id' s).const_mul (-((Real.log (2*i+1:ℝ)):ℂ))).cexp)

lemma trunc_deriv (s : ℂ) (m N : ℕ) :
    HasDerivAt (fun z => trunc (seqTerm 2 z) m N) (trunc (slope s) m N) s := by
  induction m generalizing N with
  | zero =>
    simp only [trunc]
    exact HasDerivAt.fun_sum fun i _ => (slope_ok s i).const_mul _
  | succ m ih =>
    exact ((ih N).add (ih (N+1))).div_const _

variable {l : List ℤ} {b : Ball} {s : ℂ} {N p Y : ℕ} {e : ℤ}
lemma dTotal_ok (hl : Aligned l) (hb : b.Holds s)
    (hc : admissible l 2 b (p+1) N = true) :
    (dTotal l b (p+1) N).Holds (trunc (slope s) (p+1) N) := by
  apply evaluate_ok
  intro i hi
  have ht := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
  simpa only [slope,Nat.cast_mul,Nat.cast_ofNat] using
    (ell_ok hl ht.1).mul (term_ok hl hb hc i hi)

lemma deriv_error (hn : 0 < N) (hp : 0 < p) (he : enough N p Y e = true)
    (hs : 1/4 ≤ s.re) (hu : s.re ≤ 1) (hi : |s.im|+1/16 ≤ Y) :
    ‖deriv betaL s - trunc (slope s) (p+1) N‖ ≤ ((e:ℝ)/Q)/(1/16) := by
  let f := fun z => betaL z - trunc (seqTerm 2 z) (p+1) N
  have hd (z : ℂ) : HasDerivAt f (deriv betaL z - trunc (slope z) (p+1) N) z :=
    (show DifferentiableAt ℂ betaL z from DirichletCharacter.differentiable_LFunction ch_ne z
      ).hasDerivAt.sub (trunc_deriv z _ _)
  rw [← (hd s).deriv]
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
    (show Differentiable ℂ f from fun z => (hd z).differentiableAt).diffContOnCl ?_
  intro z hz
  rw [mem_sphere,dist_eq_norm] at hz
  have hr := abs_re_le_norm (z-s)
  have hj := abs_im_le_norm (z-s)
  rw [sub_re,hz,abs_le] at hr
  rw [sub_im,hz,abs_le] at hj
  have hz' : 0 < z.re := by linarith
  have hu' : |z.re| ≤ 2 := by rw [abs_of_pos hz']; linarith
  have hi' : |z.im| ≤ (Y:ℝ) := by
    rw [abs_le]; constructor <;> linarith [le_abs_self s.im,neg_le_abs s.im]
  unfold f
  rw [← beta_eq hz',le_div_iff₀ scale_pos]
  exact (mul_le_mul_of_nonneg_right (euler_bound (by norm_num : (0:ℝ) < 2) hz'
    (value_limit (by norm_num) hz') hn hp) scale_pos.le).trans (enough_ok hu' hi' hn hp he)

lemma deriv_ok (hl : Aligned l) (hb : b.Holds s)
    (hc : admissible l 2 b (p+1) N = true) (hn : 0 < N) (hp : 0 < p)
    (he : enough N p Y e = true) (hs : 1/4 ≤ s.re) (hu : s.re ≤ 1)
    (hi : |s.im|+1/16 ≤ Y) :
    ((dTotal l b (p+1) N).widen (16*e)).Holds (deriv betaL s) := by
  apply (dTotal_ok hl hb hc).widen
  apply (mul_le_mul_of_nonneg_right (deriv_error hn hp he hs hu hi) scale_pos.le).trans_eq
  push_cast
  have hq := scale_pos
  field_simp
end SunFour.Accel

/-! Contracting discs around candidate ordinates. -/
namespace SunFour.Accel
open Ball Complex Metric OMA.S_oeis_a401365

def radiusUnits : ℤ := 2^60
noncomputable def radius : ℝ := 1/2^100
def probe (j : ℤ) := (centerBall j).widen radiusUnits
def derivativeBall (j : ℤ) (l : List ℤ) (N p : ℕ) (e : ℤ) :=
  (dTotal l (probe j) (p+1) N).widen (16*e)
def slopeTest (l : List ℤ) (j : ℤ) (N p Y : ℕ) (e : ℤ) : Bool :=
  let d := derivativeBall j l N p e
  enough N p Y e && admissible l 2 (probe j) (p+1) N &&
    decide (0 < N ∧ 0 < p ∧ 0 ≤ j ∧ j+2^101 ≤ (Y:ℤ)*2^104 ∧
      (Q ≤ 2*|d.x| ∨ Q ≤ 2*|d.y|) ∧ 4*d.r ≤ Q)

noncomputable def direction (d : Ball) := d.ctr / (Q:ℂ)
lemma direction_bound (d : Ball) (hd : Q ≤ 2*|d.x| ∨ Q ≤ 2*|d.y|) :
    1/2 ≤ ‖direction d‖ := by
  rw [direction,norm_div,Complex.norm_intCast,abs_of_pos scale_pos,le_div_iff₀ scale_pos]
  rcases hd with hx|hy
  · have hh : (Q:ℝ) ≤ 2*|(d.x:ℝ)| := by exact_mod_cast hx
    have h := abs_re_le_norm d.ctr
    simp [ctr] at h
    change (1:ℝ)/2*Q ≤ ‖(d.x:ℂ)+d.y*I‖
    linarith
  · have hh : (Q:ℝ) ≤ 2*|(d.y:ℝ)| := by exact_mod_cast hy
    have h := abs_im_le_norm d.ctr
    simp [ctr] at h
    change (1:ℝ)/2*Q ≤ ‖(d.x:ℂ)+d.y*I‖
    linarith

lemma direction_close (d : Ball) {z : ℂ} (hd : d.Holds z) (hr : 4*d.r ≤ Q) :
    ‖z - direction d‖ ≤ 1/4 := by
  have hq : (Q:ℂ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by decide)
  have h : 4*(d.r:ℝ) ≤ Q := by exact_mod_cast hr
  apply le_of_mul_le_mul_right _ scale_pos
  rw [← abs_of_pos scale_pos,← Complex.norm_intCast,← norm_mul,sub_mul,
    direction,div_mul_cancel₀ _ hq,Complex.norm_intCast,abs_of_pos scale_pos]
  unfold Holds Near at hd
  linarith

lemma slope_ok_disk {j : ℤ} {l : List ℤ} {N p Y : ℕ} {e : ℤ}
    (hl : Aligned l) (ht : slopeTest l j N p Y e = true) :
    1/2 ≤ ‖direction (derivativeBall j l N p e)‖ ∧
    ∀ z ∈ closedBall (line (center j)) radius,
      (derivativeBall j l N p e).Holds (deriv betaL z) ∧
      ‖deriv betaL z - direction (derivativeBall j l N p e)‖ ≤ 1/4 := by
  simp only [slopeTest,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨he,hc⟩,hn,hp,hj,hy,hd,hr⟩ := ht
  refine ⟨direction_bound _ hd, ?_⟩
  intro z hz
  rw [mem_closedBall,dist_eq_norm] at hz
  have hb : (probe j).Holds z := (center_ok j).widen
    ((mul_le_mul_of_nonneg_right hz scale_pos.le).trans_eq (by norm_num [radius,Q,radiusUnits]))
  have hg := (abs_re_le_norm _).trans hz
  have hi := (abs_im_le_norm _).trans hz
  rw [sub_re,line_re,abs_le,radius] at hg
  rw [sub_im,show (line (center j)).im = center j by simp [line],abs_le,radius] at hi
  have hy' : (j:ℝ)+2^101 ≤ (Y:ℝ)*2^104 := by exact_mod_cast hy
  have hj' : 0 ≤ (j:ℝ) := by exact_mod_cast hj
  have hv : |z.im|+1/16 ≤ Y := by
    unfold center at hi
    rw [← le_sub_iff_add_le,abs_le]
    constructor <;> linarith
  have hh := deriv_ok hl hb hc hn hp he (by linarith) (by linarith) hv
  exact ⟨hh,direction_close _ hh hr⟩
end SunFour.Accel

/-! A certified zero near the first positive ordinate under the sign hypothesis. -/
namespace SunFour.Accel
open Ball Complex Metric OMA.S_oeis_a401365

def firstIndex : ℤ := 122119351887734540529704397806958

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 32768 in
lemma firstSlope : slopeTest table firstIndex 15 13 9 (2^144) = true := by decide +kernel

lemma firstRoot (H : ∀ n : ℕ, 1 ≤ n → S n < 0) :
    ∃ y : ℝ, |y-center firstIndex| ≤ radius ∧ betaL (line y) = 0 := by
  obtain ⟨hd,hv⟩ := slope_ok_disk table_ok firstSlope
  apply localized H (d := direction (derivativeBall firstIndex table 15 13 (2^144)))
    (by norm_num [radius]) (by norm_num [radius]) (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hd))
  · have hs : ‖betaL (line (center firstIndex))‖ ≤ 1/2^105 := small_0
    apply hs.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hd (by norm_num [radius] : 0 ≤ radius/2))
    norm_num [radius]

  intro z hz
  exact (hv z hz).2.trans (le_trans (by norm_num : (1:ℝ)/4 ≤ 1/2/2) (div_le_div_of_nonneg_right hd (by norm_num)))
end SunFour.Accel

/-! An integer test for an upper bound on the real part of a complex quotient. -/
namespace SunFour.Ball
open Complex
open scoped ComplexConjugate

def intBall (k : ℤ) : Ball := ⟨k*Q,0,0⟩
def reflected (a : Ball) : Ball := ⟨a.x,-a.y,a.r⟩
def ratioTest (a b : Ball) (k : ℤ) : Bool :=
  let u := (a.add ((intBall k).mul b).neg).mul b.reflected
  decide ((b.r < |b.x| ∨ b.r < |b.y|) ∧ u.x + u.r ≤ 0)

variable {a b : Ball} {z w : ℂ} {k : ℤ}

lemma intBall_ok (k : ℤ) : (intBall k).Holds k := by simp [Holds,Near,intBall,ctr]

lemma Holds.reflected (h : a.Holds z) : a.reflected.Holds (conj z) := by
  have hc : a.reflected.ctr = conj a.ctr := by simp [Ball.reflected,ctr]
  unfold Holds Near
  rw [hc,show conj z * Q = conj (z*Q) by simp,← map_sub,norm_conj]
  exact h

lemma Holds.ne (h : a.Holds z) (hn : a.r < |a.x| ∨ a.r < |a.y|) : z ≠ 0 := by
  intro he
  subst z
  simp only [Holds,Near,zero_mul,zero_sub,norm_neg] at h
  rcases hn with hx|hy
  · have hg := (abs_re_le_norm a.ctr).trans h
    exact hg.not_gt (by simpa [ctr] using (show (a.r:ℝ) < |(a.x:ℝ)| by exact_mod_cast hx))
  · have hg := (abs_im_le_norm a.ctr).trans h
    exact hg.not_gt (by simpa [ctr] using (show (a.r:ℝ) < |(a.y:ℝ)| by exact_mod_cast hy))

lemma Holds.ratio (h : a.Holds z) (g : b.Holds w) (ht : ratioTest a b k = true) :
    w ≠ 0 ∧ (z/w).re ≤ (k:ℝ) := by
  simp only [ratioTest,decide_eq_true_eq] at ht
  have hn := g.ne ht.1
  refine ⟨hn,?_⟩
  have hg := ((h.add ((intBall_ok k).mul g).neg).mul g.reflected).re.2
  have hu : ((z + -(k*w))*conj w).re ≤ 0 := by
    apply le_of_mul_le_mul_right _ scale_pos
    rw [zero_mul]
    exact hg.trans (by exact_mod_cast ht.2)
  rw [div_re,← add_div,div_le_iff₀ (normSq_pos.mpr hn),normSq_apply]
  simp [mul_re] at hu
  linarith
end SunFour.Ball

/-! Exponentiating the integer phase at a center and bounding the change on the interval. -/
namespace SunFour.Accel
open Complex Ball Metric

def phaseArg (j : ℤ) : Ball := ⟨0,-20847664669730684256929917*j*2^56,0⟩
def rotation (j : ℤ) : Ball := ((phaseArg j).expBall 104).widen (2^146)
def ordBall (j : ℤ) : Ball := ⟨j*2^56,0,radiusUnits⟩

lemma ord_ok {j : ℤ} {t : ℝ} (ht : |t-center j| ≤ radius) :
    (ordBall j).Holds t := by
  have h : (⟨j*2^56,0,0⟩ : Ball).Holds (center j) := by
    have he : (center j:ℂ)*Q = ((j*2^56:ℤ):ℂ) := by
      norm_num [center,Q]
      ring
    simp [Holds,Near,ctr,he]
  have hg : ‖(t:ℂ)-center j‖ * Q ≤ (radiusUnits : ℝ) := by
    rw [← ofReal_sub,norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right ht scale_pos.le).trans_eq (by norm_num [Q,radius,radiusUnits])
  simpa only [widen,zero_add,ordBall] using h.widen hg

lemma phase_ok {j : ℤ} {t : ℝ} (ht : |t-center j| ≤ radius)
    (hf : ((phaseArg j).size+(phaseArg j).r)*2048 ≤ Q*2^104) :
    (rotation j).Holds (osc phase t) := by
  have h : (phaseArg j).Holds (center j * (phase:ℂ) * I) := by
    have he : (center j:ℂ)*phase*I*Q = (phaseArg j).ctr := by
      norm_num [center,phase,ctr,phaseArg,Q]
      ring
    simp only [Holds,Near,he,sub_self,norm_zero,phaseArg,Int.cast_zero,le_refl]
  apply (h.expBall 104 hf).widen
  let z : ℂ := ((t-center j)*phase : ℝ)*I
  have hz : ‖z‖ ≤ (1:ℝ)/2^15 := by
    unfold z
    rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_mul]
    apply (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans
    norm_num [radius,phase]
  have he : osc phase t - exp (center j * (phase:ℂ)*I) =
      exp (center j * (phase:ℂ)*I)*(exp z-1) := by
    rw [mul_sub,mul_one,← exp_add,osc]
    unfold z
    push_cast
    ring_nf
  rw [he,norm_mul,← ofReal_mul,norm_exp_ofReal_mul_I,one_mul]
  have hu := Complex.norm_exp_sub_one_le (x := z) (by linarith)
  apply (mul_le_mul_of_nonneg_right (hu.trans (mul_le_mul_of_nonneg_left hz
    (by norm_num))) scale_pos.le).trans
  norm_num [Q]
end SunFour.Accel

/-! Direct cap test for the scaled residue, avoiding interval division. -/
namespace SunFour.Accel
open Ball Complex Metric DirichletCharacter

noncomputable def qVal (s : ℂ) := (2:ℂ)^(-(2*s))
def qBall (l : List ℤ) (j : ℤ) :=
  ((ell l 1).mul ((probe j).add (probe j))).expBall 22

def capTest (l : List ℤ) (j k : ℤ) (d : Ball) (Y A p : ℕ) : Bool :=
  let z := (probe j).add (probe j)
  let t := ordBall j
  let v := (total l 1 z (p+1) A).widen (2^134)
  let q := qBall l j
  let den := (((unit.add q.neg).add q.neg).mul (probe j)).mul d
  let num := ((((intBall 200).mul ((intBall 100).add t.neg)).mul
    (rotation j)).mul (unit.add q.neg)).mul v
  decide (0 < A ∧ 0 < p ∧ 1 < l.length ∧ j*2+2^5 ≤ (Y:ℤ)*2^104 ∧
    ((phaseArg j).size+(phaseArg j).r)*2048 ≤ Q*2^104) &&
    enough A p Y (2^134) && admissible l 1 z (p+1) A &&
    fits ((ell l 1).mul z) && ratioTest num den k

lemma score_frac {t : ℝ} (ht : 0 < t) (hu : t < 100) (hz : betaL (line t) = 0)
    {k : ℤ} (h :
      let s := line t
      let q := qVal s
      let den := (1 + -q + -q)*s*deriv betaL s
      let num := (200:ℂ)*(100 + -(t:ℂ))*osc phase t*(1 + -q)*eta (2*s)
      den ≠ 0 ∧ (num/den).re ≤ (k:ℝ)) :
    200*score 100 phase t ≤ k := by
  have he (s v q w r : ℂ) (hn : (1 + -q + -q)*s*v ≠ 0) :
      (200:ℂ)*(100 + -(t:ℂ))*w*(1 + -q)*((1-2*q)*r) /
        ((1 + -q + -q)*s*v) = 200*(100-t)*(w*((1-q)*r/(s*v))) := by
    have hq : 1 + -q + -q ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hn)
    have hs : s ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hn)
    have hv : v ≠ 0 := right_ne_zero_of_mul hn
    field_simp
    ring
  dsimp only [eta,qVal] at h
  have h' := h.2
  rw [he _ _ _ _ _ h.1] at h'
  have hp : poleNum (line t) = (1-(2:ℂ)^(-(2*line t)))*riemannZeta (2*line t) := by
    rw [poleNum,LFunctionTrivChar_eq_mul_riemannZeta (N := 4) (line_off ht.ne'),factors_four]
    simp
  rw [score,tent,abs_of_pos ht,max_eq_left (by linarith),residue,if_neg ht.ne',if_pos hz,hp]
  rw [show (200:ℂ)*(100-t) = ((↑(200*(100-t):ℝ)):ℂ) by simp,
    re_ofReal_mul] at h'
  rwa [← mul_assoc]

variable {l : List ℤ} {j k : ℤ} {t : ℝ} {d : Ball} {Y A p : ℕ}

lemma probe_ok (ht : |t-center j| ≤ radius) : (probe j).Holds (line t) := by
  rw [← line_dist,dist_eq_norm] at ht
  exact (center_ok j).widen ((mul_le_mul_of_nonneg_right ht scale_pos.le).trans_eq
    (by norm_num [Q,radius,radiusUnits]))

lemma cap_ok (hl : Aligned l) (hc : capTest l j k d Y A p = true)
    (ht : |t-center j| ≤ radius) (hp : 0 < t) (hu : t < 100)
    (hz : betaL (line t) = 0) (hd : d.Holds (deriv betaL (line t))) :
    200*score 100 phase t ≤ k := by
  simp only [capTest,Bool.and_eq_true,decide_eq_true_eq,fits] at hc
  obtain ⟨⟨⟨⟨⟨hA,hp',hL,hY,hF⟩,he⟩,ha⟩,hq⟩,hr⟩ := hc
  have hb := probe_ok ht
  have hv := hb.add hb
  rw [← two_mul] at hv
  have hs : (2*line t).re = 1 := by norm_num [line_re]
  have hi : (2*line t).im = 2*t := by norm_num [line]
  have hy : |(2*line t).im| ≤ Y := by
    rw [hi,abs_of_pos (by positivity)]
    have hy' : (j:ℝ)*2+2^5 ≤ (Y:ℝ)*2^104 := by exact_mod_cast hY
    have hg := (abs_le.mp ht).2
    unfold center radius at hg
    linarith
  have hq' : (qBall l j).Holds (qVal (line t)) := by
    have hg := ((ell_ok hl hL).mul hv).expBall 22 hq
    rw [Nat.cast_one,one_add_one_eq_two,ofReal_log (by norm_num),ofReal_ofNat] at hg
    rw [qVal,cpow_def_of_ne_zero (by norm_num),mul_neg,← neg_mul]
    exact hg
  have he' := value_ok hl hv ha (by decide) (by rw [hs]; norm_num) hA hp' (2^134)
    (enough_ok (by rw [hs]; norm_num) hy hA hp' he)
  rw [Nat.cast_one,eta_eq (by rw [hs]; norm_num) (by rw [hi]; positivity)] at he'
  have hn := ((((intBall_ok 200).mul ((intBall_ok 100).add (ord_ok ht).neg)).mul
    (phase_ok ht hF)).mul (unit_ok.add hq'.neg)).mul he'
  have hh := hn.ratio ((((unit_ok.add hq'.neg).add hq'.neg).mul hb).mul hd) hr
  push_cast at hh
  exact score_frac hp hu hz hh
end SunFour.Accel

/-! The first term of the height 100 inequality. -/
namespace SunFour.Accel
open Ball Complex Metric OMA.S_oeis_a401365

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 32768 in
lemma firstSlopeTight : slopeTest table firstIndex 19 15 7 (2^134) = true := by
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 32768 in
lemma firstCap : capTest table firstIndex (-3409)
    (derivativeBall firstIndex table 19 15 (2^134)) 21 28 23 = true := by
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 32768 in
theorem firstScore (H : ∀ n : ℕ, 1 ≤ n → S n < 0) :
    ∃ t : ℝ, 0 < t ∧ t < 100 ∧ |t-center firstIndex| ≤ radius ∧
      betaL (line t) = 0 ∧ 200*score 100 phase t ≤ -3409 := by
  obtain ⟨t,ht,hz⟩ := firstRoot H
  have hh : 0 < t ∧ t < 100 := by
    have h := abs_le.mp ht
    norm_num [firstIndex,center,radius] at h
    constructor <;> linarith
  have hm : line t ∈ closedBall (line (center firstIndex)) radius := by
    rwa [mem_closedBall,line_dist]
  have hd := ((slope_ok_disk table_ok firstSlopeTight).2 _ hm).1
  refine ⟨t,hh.1,hh.2,ht,hz,?_⟩
  simpa only [Int.cast_neg,Int.cast_ofNat] using
    cap_ok table_ok firstCap ht hh.1 hh.2 hz hd
end SunFour.Accel

/-! The integer conditions for an individual residue and its isolating disc. -/
namespace SunFour.Accel
open Ball Complex Metric

structure Row where
  j : ℤ
  Y : ℕ
  N : ℕ
  p : ℕ
  y : ℕ
  n : ℕ
  m : ℕ
  A : ℕ
  q : ℕ
  k : ℤ

namespace Row
def small (r : Row) : Bool :=
  let b := centerBall r.j
  let v := total table 2 b (r.p+1) r.N
  enough r.N r.p r.Y (2^48) && admissible table 2 b (r.p+1) r.N &&
    decide (0 < r.N ∧ 0 < r.p ∧ 16 < r.j ∧ r.j+16 < 100*2^104 ∧
      r.j ≤ (r.Y:ℤ)*2^104 ∧ (v.size+v.r+2^48)*2^102 ≤ Q)

def d (r : Row) := derivativeBall r.j table r.n r.m (2^134)
def slopeCheck (r : Row) := slopeTest table r.j r.n r.m r.y (2^134)
def capCheck (r : Row) := capTest table r.j r.k r.d (2*r.Y+1) r.A r.q

noncomputable def c (r : Row) := center r.j
noncomputable def v (r : Row) := direction r.d

lemma small_bound {r : Row} (ht : r.small = true) :
    radius < r.c ∧ r.c + radius < 100 ∧ ‖betaL (line r.c)‖ ≤ 1/2^102 := by
  simp only [small,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨he,hc⟩,hn,hp,hj,hu,hy,hv⟩ := ht
  have hj' : (16:ℝ) < r.j := by exact_mod_cast hj
  have hu' : (r.j:ℝ)+16 < 100*2^104 := by exact_mod_cast hu
  refine ⟨by unfold c radius center; linarith,by unfold c radius center; linarith,?_⟩
  have hs : 0 < (line r.c).re := by rw [line_re]; norm_num
  have hr : |(line r.c).re| ≤ 2 := by rw [line_re]; norm_num
  have hi : |(line r.c).im| ≤ r.Y := by
    have hh : (r.j:ℝ) ≤ (r.Y:ℝ)*2^104 := by exact_mod_cast hy
    rw [show (line r.c).im = r.c by simp [line],c,center,abs_of_nonneg
      (by apply div_nonneg (by linarith) (by positivity)),div_le_iff₀ (by positivity)]
    exact hh
  have h := value_ok table_ok (center_ok r.j) hc (by decide) hs hn hp (2^48)
      (enough_ok hr hi hn hp he)
  rw [Nat.cast_ofNat,beta_eq (by rw [line_re]; norm_num)] at h
  have hb := h.norm
  have hh : (((total table 2 (centerBall r.j) (r.p+1) r.N).size +
      (total table 2 (centerBall r.j) (r.p+1) r.N).r + 2^48 : ℤ) : ℝ)*2^102 ≤ Q := by
    exact_mod_cast hv
  simp only [widen,size,Int.cast_add] at hb hh
  unfold c
  apply le_of_mul_le_mul_right _ scale_pos
  linarith

structure Valid (r : Row) : Prop where
  near : r.small = true
  slope : r.slopeCheck = true
  cap : r.capCheck = true

variable {r : Row}

lemma Valid.large (h : r.Valid) : 1/2 ≤ ‖r.v‖ :=
  (slope_ok_disk table_ok h.slope).1

lemma Valid.tiny (h : r.Valid) : ‖betaL (line r.c)‖ ≤ ‖r.v‖ * (radius/2) := by
  apply (small_bound h.near).2.2.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right h.large (by norm_num [radius] : 0 ≤ radius/2))
  norm_num [radius]

lemma Valid.stable (h : r.Valid) (z : ℂ) (hz : z ∈ closedBall (line r.c) radius) :
    ‖deriv betaL z - r.v‖ ≤ ‖r.v‖/2 := by
  exact ((slope_ok_disk table_ok h.slope).2 z hz).2.trans
    (le_trans (by norm_num : (1:ℝ)/4 ≤ 1/2/2) (div_le_div_of_nonneg_right h.large (by norm_num)))

lemma Valid.score (h : r.Valid) {t : ℝ} (ht : |t-r.c| ≤ radius)
    (hz : betaL (line t) = 0) : 200*SunFour.score 100 phase t ≤ r.k := by
  have hm : line t ∈ closedBall (line r.c) radius := by rwa [mem_closedBall,line_dist]
  have hd := ((slope_ok_disk table_ok h.slope).2 _ hm).1
  have hh := small_bound h.near
  exact cap_ok table_ok h.cap ht (by linarith [(abs_le.mp ht).1])
    (by linarith [(abs_le.mp ht).2]) hz hd

end Row
end SunFour.Accel

/-! Apply the analytic reduction to verified rows and an exclusion cover. -/
namespace SunFour.Accel
open Complex Metric OMA.S_oeis_a401365

abbrev Family := Fin caps.length → Row
def Covers (r : Family) : Prop :=
  ∀ t : ℝ, 0 < t → t < 100 → betaL (line t) = 0 →
    ∃ (i : Fin caps.length) (m R B : ℝ) (w : ℂ), |t-m| ≤ R ∧ |(r i).c-m| + radius ≤ R ∧
      B < ‖w‖ ∧ ∀ z ∈ closedBall (line m) R, ‖deriv betaL z - w‖ ≤ B

theorem close (r : Family) (hv : ∀ i, (r i).Valid)
    (hs : ∀ i j, i ≠ j → 32 < |(r i).j - (r j).j|)
    (hk : ∀ i, (r i).k = caps.get i) (hc : Covers r) :
    ¬ ∀ n : ℕ, 1 ≤ n → S n < 0 := by
  intro H
  have hsep (i j : Fin caps.length) (h : i ≠ j) :
      radius + radius < |(r i).c - (r j).c| := by
    have hh : (32:ℝ) < |((r i).j:ℝ) - (r j).j| := by exact_mod_cast hs i j h
    unfold Row.c center radius
    rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^104)]
    linarith
  obtain ⟨γ,hi,hp,hcov,hg⟩ := localize_family H
    (fun i => (r i).c) (fun _ => radius) (fun i => (r i).v) 100
    (fun _ => by norm_num [radius]) (fun i => (Row.small_bound (hv i).near).1) hsep
    (fun i => norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (hv i).large))
    (fun i => (hv i).tiny) (fun i => (hv i).stable) hc
  refine false_of_fifty γ hi hp hcov ?_ H
  intro i
  rw [← hk i]
  exact (hv i).score (hg i).1 (hg i).2
end SunFour.Accel

/-! Integer upper and lower bounds for complex disc norms. -/
namespace SunFour.Ball
open Complex
def magnitude (a : Ball) : ℤ := Nat.sqrt (a.x*a.x + a.y*a.y).toNat
def upper (a : Ball) := a.magnitude + 1 + a.r
def lower (a : Ball) := a.magnitude - a.r

lemma magnitude_bounds (a : Ball) :
    (a.magnitude:ℝ) ≤ ‖a.ctr‖ ∧ ‖a.ctr‖ ≤ (a.magnitude:ℝ)+1 := by
  let n := (a.x*a.x + a.y*a.y).toNat
  have he : ‖a.ctr‖^2 = (n:ℝ) := by
    rw [Complex.sq_norm,normSq_apply]
    simp only [ctr,add_re,add_im,mul_I_re,mul_I_im,intCast_re,intCast_im,neg_zero,add_zero,zero_add]
    have hn : (0:ℤ) ≤ a.x*a.x+a.y*a.y :=
      add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    unfold n
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hn]
    push_cast
    rfl
  have hm : (a.magnitude:ℝ) = (n.sqrt:ℝ) := by simp [magnitude,n]
  rw [hm]
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [he]
    exact_mod_cast Nat.sqrt_le' n
  · apply le_of_sq_le_sq _ (by positivity)
    rw [he]
    exact_mod_cast (Nat.lt_succ_sqrt' n).le

lemma bounds {a : Ball} {z : ℂ} (h : a.Holds z) :
    (a.lower:ℝ) ≤ ‖z‖*Q ∧ ‖z‖*Q ≤ (a.upper:ℝ) := by
  have h1 := norm_le_norm_sub_add (z*Q) a.ctr
  have h2 := norm_le_norm_sub_add a.ctr (z*Q)
  rw [norm_sub_rev] at h2
  simp only [norm_mul,Complex.norm_intCast,abs_of_pos scale_pos] at h1 h2
  unfold Holds Near at h
  unfold lower upper
  push_cast
  constructor <;> linarith [magnitude_bounds a]
end SunFour.Ball

/-! Taylor coefficients of individual summands and the exponential remainder. -/
namespace SunFour.Accel
open Ball Complex Finset
noncomputable def coeffAt (x z : ℂ) (k : ℕ) := x * z^k / k.factorial
def coeffBall (b a : Ball) : ℕ → Ball
  | 0 => b
  | k+1 => (a.mul (coeffBall b a k)).divN (k+1)

lemma coeff_ok {b a : Ball} {x z : ℂ} (hb : b.Holds x) (ha : a.Holds z) (k : ℕ) :
    (coeffBall b a k).Holds (coeffAt x z k) := by
  induction k with
  | zero => simpa [coeffBall,coeffAt]
  | succ k ih =>
    rw [coeffBall]
    have ht := (ha.mul ih).divN (Nat.succ_pos k)
    rw [show coeffAt x z (k+1) = z * coeffAt x z k / (↑(k+1:ℕ):ℂ) by
      rw [coeffAt,coeffAt,Nat.factorial_succ,Nat.cast_mul,pow_succ]; ring]
    exact ht

def powerBall (a : Ball) : ℕ → Ball
  | 0 => unit
  | n+1 => (powerBall a n).mul a
lemma power_ok {a : Ball} {z : ℂ} (h : a.Holds z) (n : ℕ) :
    (powerBall a n).Holds (z^n) := by
  induction n with
  | zero => simpa [powerBall] using unit_ok
  | succ n ih => rw [powerBall,pow_succ]; exact ih.mul h

noncomputable def rest (x z w : ℂ) (d : ℕ) :=
  x*exp (z*w) - ∑ k ∈ range d, coeffAt x z k*w^k

lemma rest_bound (x z w : ℂ) {d : ℕ} (hd : 0 < d) (hw : ‖z*w‖ ≤ 1) :
    ‖rest x z w d‖ ≤ ‖coeffAt x z d‖ * ‖w^d‖ * (↑(d+1:ℕ):ℝ) / d := by
  have he : rest x z w d = x*(exp (z*w) - ∑ k ∈ range d, (z*w)^k/k.factorial) := by
    rw [rest,mul_sub,mul_sum]
    congr 1
    apply sum_congr rfl
    intro k _
    rw [coeffAt,mul_pow]
    ring
  rw [he,norm_mul]
  apply (mul_le_mul_of_nonneg_left (Complex.exp_bound hw hd) (norm_nonneg _)).trans_eq
  rw [coeffAt,norm_div,norm_mul,norm_mul,norm_pow,norm_pow,mul_pow,Complex.norm_natCast]
  ring

def errBall (b h : Ball) (d : ℕ) : Ball :=
  let u := (⟨0,0,b.size+b.r⟩ : Ball).mul (powerBall h d)
  (⟨0,0,u.r*(d+1:ℕ)⟩ : Ball).divN d

lemma err_ok {b h : Ball} {x z w : ℂ} {d : ℕ} (hd : 0 < d) (hw : ‖z*w‖ ≤ 1)
    (hb : b.Holds (coeffAt x z d)) (hh : h.Holds w) :
    (errBall b h d).Holds (rest x z w d) := by
  have hz : (⟨0,0,b.size+b.r⟩ : Ball).Holds (coeffAt x z d) := by
    simpa [Holds,Near,ctr,norm_mul,abs_of_pos scale_pos] using hb.norm
  let u := (⟨0,0,b.size+b.r⟩ : Ball).mul (powerBall h d)
  have hu : ‖coeffAt x z d‖ * ‖w^d‖ * Q ≤ (u.r:ℝ) := by
    have ht := hz.mul (power_ok hh d)
    simpa [Holds,Near,ctr,Ball.mul,raw,shrink,norm_mul,abs_of_pos scale_pos,u] using ht
  have he : (⟨0,0,u.r*(d+1:ℕ)⟩ : Ball).Holds (rest x z w d * d) := by
    simp only [Holds,Near,ctr,Int.cast_zero,zero_mul,add_zero,sub_zero,norm_mul,
      Complex.norm_natCast,Complex.norm_intCast,abs_of_pos scale_pos,Int.cast_mul,Int.cast_natCast]
    have hp : (0:ℝ) < d := by exact_mod_cast hd
    have hg := (le_div_iff₀ hp).mp (rest_bound x z w hd hw)
    linarith [mul_le_mul_of_nonneg_right hg scale_pos.le,
      mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) (d+1))]
  simpa only [mul_div_cancel_right₀ _ (show (d:ℂ) ≠ 0 by exact_mod_cast hd.ne')] using! he.divN hd
end SunFour.Accel

/-! Enclose a translated exponential sum while retaining cancellation in its coefficients. -/
namespace SunFour.Accel
open Complex Ball Finset

lemma trunc_sub (f g : ℕ → ℂ) (m N : ℕ) :
    trunc (fun i => f i - g i) m N = trunc f m N - trunc g m N := by
  induction m generalizing N with
  | zero => simp [trunc,mul_sub,sum_sub_distrib]
  | succ m ih => simp only [trunc,ih]; ring

lemma trunc_jet (F : ℕ → ℕ → ℂ) (w : ℂ) (d m N : ℕ) :
    trunc (fun i => ∑ k ∈ range d, F k i*w^k) m N =
    ∑ k ∈ range d, trunc (F k) m N * w^k := by
  induction m generalizing N with
  | zero =>
    simp only [trunc,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
  | succ m ih =>
    simp only [trunc,ih,← sum_add_distrib,Finset.sum_div]
    apply sum_congr rfl
    intro i _
    ring

def sumBall (f : ℕ → Ball) : ℕ → Ball
  | 0 => zero
  | n+1 => (sumBall f n).add (f n)

lemma sumBall_ok {f : ℕ → Ball} {g : ℕ → ℂ} (h : ∀ i, (f i).Holds (g i)) (d : ℕ) :
    (sumBall f d).Holds (∑ k ∈ range d, g k) := by
  induction d with
  | zero => simpa [sumBall] using zero_ok
  | succ d ih => rw [sumBall,sum_range_succ]; exact ih.add (h d)

def envelope (b : Ball) : Ball := ⟨0,0,b.upper⟩

lemma envelope_ok {b : Ball} {x : ℂ} (hb : b.Holds x) : (envelope b).Holds x := by
  simpa [envelope,Holds,Near,ctr,norm_mul,abs_of_pos scale_pos] using (bounds hb).2

def variation (B A : ℕ → Ball) (H : Ball) (k m N : ℕ) : Ball :=
  let C := fun n i => coeffBall (B i) (A i) n
  let v := sumBall (fun j => (envelope (evaluate (C (j+1)) m N)).mul (powerBall H (j+1))) k
  let r := evaluate (fun i => errBall (C (k+1) i) H (k+1)) m N
  v.add r

lemma variation_ok {B A : ℕ → Ball} {H : Ball} {x z : ℕ → ℂ} {w : ℂ}
    (k m N : ℕ) (hb : ∀ i < N+m, (B i).Holds (x i))
    (ha : ∀ i < N+m, (A i).Holds (z i)) (hh : H.Holds w)
    (hw : ∀ i < N+m, ‖z i*w‖ ≤ 1) :
    (variation B A H k m N).Holds
      (trunc (fun i => x i*exp (z i*w)) m N - trunc x m N) := by
  let F := fun n i => coeffAt (x i) (z i) n
  let C := fun n i => coeffBall (B i) (A i) n
  have hc (n i : ℕ) (h : i < N+m) : (C n i).Holds (F n i) :=
    coeff_ok (hb i h) (ha i h) n
  have ht (j : ℕ) := (envelope_ok (evaluate_ok m N (hc (j+1)))).mul (power_ok hh (j+1))
  have hr := evaluate_ok m N (fun i hi =>
    err_ok (Nat.succ_pos k) (hw i hi) (hc (k+1) i hi) hh)
  have hg := (sumBall_ok ht k).add hr
  have he : trunc (fun i => rest (x i) (z i) w (k+1)) m N =
      trunc (fun i => x i*exp (z i*w)) m N -
      ((∑ j ∈ range k, trunc (F (j+1)) m N*w^(j+1)) + trunc x m N) := by
    unfold rest
    rw [trunc_sub, trunc_jet F w, sum_range_succ']
    simp [F,coeffAt]
  rw [he] at hg
  convert hg using 1
  · rfl
  ring
end SunFour.Accel

/-! Uniform enclosure of beta or its derivative on a disc. -/
namespace SunFour.Accel
open Ball Complex Metric
noncomputable def logStep (i : ℕ) := -((Real.log (2*i+1:ℝ)):ℂ)
noncomputable def part (u : Bool) (s : ℂ) := if u then slope s else seqTerm 2 s
noncomputable def target (u : Bool) : ℂ → ℂ := if u then deriv betaL else betaL
def partBall (u : Bool) (l : List ℤ) (j : ℤ) (i : ℕ) :=
  let t := term l 2 (centerBall j) i
  if u then (ell l (2*i)).mul t else t
def widthBall (h : ℤ) : Ball := ⟨0,0,h⟩
def withinUnit (l : List ℤ) (m N : ℕ) (h : ℤ) :=
  (List.range (N+m)).all fun i =>
    decide (((ell l (2*i)).size+(ell l (2*i)).r)*h ≤ Q*Q)

lemma translate (u : Bool) (s w : ℂ) :
    part u (s+w) = fun i => part u s i * exp (logStep i*w) := by
  funext i
  have he (v : ℂ) : seqTerm 2 v i = exp (logStep i*v) := by
    have hp : 0 < (2:ℝ)*i+1 := by positivity
    rw [seqTerm,cpow_def_of_ne_zero (ofReal_ne_zero.mpr hp.ne'),← ofReal_log hp.le,
      mul_neg,logStep,neg_mul]
  cases u <;> simp [part,slope,he,mul_add,exp_add,mul_assoc]

variable {l : List ℤ} {j h : ℤ} {m N : ℕ} {w : ℂ}
lemma translation_ok (hl : Aligned l)
    (hc : admissible l 2 (centerBall j) m N = true)
    (hr : withinUnit l m N h = true) (hw : ‖w‖*Q ≤ h) (u : Bool) (k : ℕ) :
    (evaluate (partBall u l j) m N).Holds (trunc (part u (line (center j))) m N) ∧
    (variation (partBall u l j) (fun i => ell l (2*i)) (widthBall h) k m N).Holds
      (trunc (part u (line (center j)+w)) m N - trunc (part u (line (center j))) m N) := by
  have ha (i : ℕ) (hi : i < N+m) : (ell l (2*i)).Holds (logStep i) := by
    have ht := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
    simpa only [logStep,Nat.cast_mul,Nat.cast_ofNat] using ell_ok hl ht.1
  have hb (i : ℕ) (hi : i < N+m) :
      (partBall u l j i).Holds (part u (line (center j)) i) := by
    have ht := term_ok hl (center_ok j) hc i hi
    rw [Nat.cast_ofNat] at ht
    cases u
    · exact ht
    · exact (ha i hi).mul ht
  have hh : (widthBall h).Holds w := by
    simpa [widthBall,Holds,Near,ctr,norm_mul,abs_of_pos scale_pos] using hw
  rw [translate]
  refine ⟨evaluate_ok _ _ hb, variation_ok k m N hb ha hh ?_⟩
  intro i hi
  have he := of_decide_eq_true (List.all_eq_true.mp hr i (List.mem_range.mpr hi))
  have hu := (ha i hi).norm
  have hv := mul_le_mul hu hw (mul_nonneg (norm_nonneg w) scale_pos.le)
    ((mul_nonneg (norm_nonneg _) scale_pos.le).trans hu)
  have hx : ‖logStep i‖*Q*(‖w‖*Q) ≤ (Q:ℝ)*Q := hv.trans (by exact_mod_cast he)
  rw [norm_mul]
  apply le_of_mul_le_mul_right _ (mul_pos scale_pos scale_pos)
  linarith

lemma target_error {p Y : ℕ} {s : ℂ} {e : ℤ}
    (hn : 0 < N) (hp : 0 < p) (he : enough N p Y e = true)
    (hs : 1/4 ≤ s.re) (hu : s.re ≤ 1) (hi : |s.im|+1/16 ≤ Y) (u : Bool) :
    ‖target u s - trunc (part u s) (p+1) N‖ * Q ≤
      (↑(if u then 16*e else e : ℤ):ℝ) := by
  cases u
  · have hs' : 0 < s.re := by linarith
    simp only [target,part,Bool.false_eq_true,if_false]
    rw [← beta_eq hs']
    exact (mul_le_mul_of_nonneg_right (euler_bound (by norm_num : (0:ℝ) < 2) hs'
      (value_limit (by norm_num) hs') hn hp) scale_pos.le).trans
      (enough_ok (by rw [abs_of_pos hs']; linarith) (by linarith : |s.im| ≤ Y) hn hp he)
  · simp only [target,part,if_true,Int.cast_mul,Int.cast_ofNat]
    apply (mul_le_mul_of_nonneg_right (deriv_error hn hp he hs hu hi) scale_pos.le).trans_eq
    have hq := scale_pos
    field_simp
end SunFour.Accel

/-! A finite test controlling the oscillation of beta or its derivative. -/
namespace SunFour.Accel
open Ball Complex Metric

def diskTest (l : List ℤ) (j h : ℤ) (u : Bool) (k N p Y : ℕ) (e : ℤ) : Bool :=
  let b := partBall u l j
  let v := variation b (fun i => ell l (2*i)) (widthBall h) k (p+1) N
  decide (0 < N ∧ 0 < p ∧ 0 ≤ j ∧ j+2^102 ≤ (Y:ℤ)*2^104 ∧ 16*h ≤ 3*Q ∧
    v.upper + (if u then 16*e else e) < (evaluate b (p+1) N).lower) &&
    enough N p Y e && admissible l 2 (centerBall j) (p+1) N &&
    withinUnit l (p+1) N h

lemma disk_ok {l : List ℤ} {j h : ℤ} {u : Bool} {k N p Y : ℕ} {e : ℤ}
    (hl : Aligned l) (ht : diskTest l j h u k N p Y e = true) :
    ∃ (v : ℂ) (B : ℝ), B < ‖v‖ ∧
      ∀ z ∈ closedBall (line (center j)) (scaled h), ‖target u z - v‖ ≤ B := by
  simp only [diskTest,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨hn,hp,hj,hy,hh,hb⟩,he⟩,hc⟩,hr⟩ := ht
  let c := line (center j)
  let f := partBall u l j
  let v := trunc (part u c) (p+1) N
  let a := variation f (fun i => ell l (2*i)) (widthBall h) k (p+1) N
  let E := if u then 16*e else e
  have hv : (evaluate f (p+1) N).Holds v := by
    apply evaluate_ok
    intro i hi
    have h1 := term_ok hl (center_ok j) hc i hi
    rw [Nat.cast_ofNat] at h1
    have h2 := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h2
    have h3 := ell_ok hl h2.1
    rw [Nat.cast_mul,Nat.cast_ofNat] at h3
    cases u
    · exact h1
    · exact h3.mul h1
  refine ⟨v,scaled (a.upper+E),?_,?_⟩
  · rw [scaled,div_lt_iff₀ scale_pos]
    exact lt_of_lt_of_le (by exact_mod_cast hb) (bounds hv).1
  intro z hz
  rw [mem_closedBall,dist_eq_norm,scaled,le_div_iff₀ scale_pos] at hz
  have hw : ‖z-c‖ ≤ 3/16 := by
    have hh' : 16*(h:ℝ) ≤ 3*Q := by exact_mod_cast hh
    apply le_of_mul_le_mul_right _ scale_pos
    unfold c
    linarith
  have h1 := (abs_re_le_norm _).trans hw
  have h2 := (abs_im_le_norm _).trans hw
  rw [sub_re,line_re,abs_le] at h1
  rw [sub_im,show c.im = center j by simp [c,line],abs_le] at h2
  have hi : |z.im|+1/16 ≤ (Y:ℝ) := by
    have hy' : (j:ℝ)+2^102 ≤ (Y:ℝ)*2^104 := by exact_mod_cast hy
    have hj' : 0 ≤ (j:ℝ) := by exact_mod_cast hj
    rw [← le_sub_iff_add_le,abs_le]
    unfold center at h2
    constructor <;> linarith
  have hg := (translation_ok hl hc hr hz u k).2
  rw [add_sub_cancel] at hg
  have hg' : a.Holds (trunc (part u z) (p+1) N - v) := hg
  have hx := target_error hn hp he (by linarith) (by linarith) hi u
  have hu := dist_triangle (target u z) (trunc (part u z) (p+1) N) v
  simp only [dist_eq_norm] at hu
  rw [scaled,le_div_iff₀ scale_pos,Int.cast_add,add_comm (a.upper:ℝ)]
  exact (mul_le_mul_of_nonneg_right hu scale_pos.le).trans (by
    rw [add_mul]; exact add_le_add hx (bounds hg').2)
end SunFour.Accel

/-! Join consecutive exclusion and uniqueness intervals. -/
namespace SunFour.Accel
open Ball Complex Metric

def Span (r : Family) (a b : ℤ) : Prop :=
  ∀ t : ℝ, a ≤ 32*t → 32*t ≤ b → betaL (line t) = 0 →
    ∃ (i : Fin caps.length) (m R B : ℝ) (w : ℂ), |t-m| ≤ R ∧ |(r i).c-m| + radius ≤ R ∧
      B < ‖w‖ ∧ ∀ z ∈ closedBall (line m) R, ‖deriv betaL z - w‖ ≤ B

lemma Span.join {r : Family} {a b c : ℤ} (h : Span r a b) (g : Span r b c) :
    Span r a c := by
  intro t ha hc hz
  rcases le_total (32*t) (b:ℝ) with ht | ht
  · exact h t ha ht hz
  · exact g t ht hc hz

lemma Span.full {r : Family} (h : Span r 0 3200) : Covers r := by
  intro t ht hu
  exact h t (by push_cast; linarith) (by push_cast; linarith)

def midIndex (a b : ℤ) := (a+b)*2^98
def radIndex (h : ℤ) := h*2^152

lemma cell_subset {t : ℝ} {a b h : ℤ} (hw : 4*(b-a) ≤ h)
    (ha : a ≤ 32*t) (hb : 32*t ≤ b) :
    |t-center (midIndex a b)| ≤ scaled (radIndex h) := by
  have hh : 4*((b:ℝ)-a) ≤ h := by exact_mod_cast hw
  unfold center scaled midIndex radIndex
  push_cast
  norm_num [Q]
  rw [abs_le]
  constructor <;> linarith

lemma excluded (r : Family) {a b h : ℤ} {k N p Y : ℕ} {e : ℤ}
    (hw : 4*(b-a) ≤ h)
    (ht : diskTest table (midIndex a b) (radIndex h) false k N p Y e = true) :
    Span r a b := by
  obtain ⟨v,B,hv,hg⟩ := disk_ok table_ok ht
  intro t ha hb hz
  have hm : line t ∈ closedBall (line (center (midIndex a b))) (scaled (radIndex h)) := by
    rw [mem_closedBall,line_dist]
    exact cell_subset hw ha hb
  have hx := hg _ hm
  simp only [target,Bool.false_eq_true,if_false,hz,zero_sub,norm_neg] at hx
  exact (hv.not_ge hx).elim

lemma included (r : Family) (i : Fin caps.length) {a b h : ℤ} {k N p Y : ℕ} {e : ℤ}
    (hw : 4*(b-a) ≤ h) (hi : |(r i).j - midIndex a b| + 16 ≤ h*2^96)
    (ht : diskTest table (midIndex a b) (radIndex h) true k N p Y e = true) :
    Span r a b := by
  obtain ⟨v,B,hv,hg⟩ := disk_ok table_ok ht
  intro t ha hb _
  refine ⟨i,_,_,B,v,cell_subset hw ha hb,?_,hv,hg⟩
  have hh : |((r i).j:ℝ) - (midIndex a b:ℝ)| + 16 ≤ h*2^96 := by exact_mod_cast hi
  unfold Row.c center radius scaled radIndex
  rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^104)]
  norm_num [Q]
  linarith
end SunFour.Accel

namespace SunFour.Accel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row0 : Row := ⟨122119351887734540529704397806958,10,60,53,7,19,15,28,23,-3409⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row0_small : row0.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row0_checks : row0.slopeCheck = true ∧ row0.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row0_valid : row0.Valid := ⟨row0_small, row0_checks.1, row0_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row1 : Row := ⟨207768345194829519096636698334903,20,67,61,11,22,17,43,28,-701⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row1_small : row1.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row1_checks : row1.slopeCheck = true ∧ row1.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row1_valid : row1.Valid := ⟨row1_small, row1_checks.1, row1_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row2 : Row := ⟨263429923858094649839312381196697,20,67,61,14,23,20,43,28,-542⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row2_small : row2.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row2_checks : row2.slopeCheck = true ∧ row2.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row2_valid : row2.Valid := ⟨row2_small, row2_checks.1, row2_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row3 : Row := ⟨331467451286785894498743149639722,20,67,61,17,26,20,43,28,-336⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row3_small : row3.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row3_checks : row3.slopeCheck = true ∧ row3.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row3_valid : row3.Valid := ⟨row3_small, row3_checks.1, row3_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row4 : Row := ⟨371005698470986996344182943512326,20,67,61,19,26,23,43,28,-283⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row4_small : row4.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row4_checks : row4.slopeCheck = true ∧ row4.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row4_valid : row4.Valid := ⟨row4_small, row4_checks.1, row4_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row5 : Row := ⟨435070085527409604450061089559474,30,75,67,22,29,23,55,35,-230⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row5_small : row5.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row5_checks : row5.slopeCheck = true ∧ row5.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row5_valid : row5.Valid := ⟨row5_small, row5_checks.1, row5_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row6 : Row := ⟨472141567495987957809749924382729,30,75,67,24,31,23,55,35,-403⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row6_small : row6.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row6_checks : row6.slopeCheck = true ∧ row6.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row6_valid : row6.Valid := ⟨row6_small, row6_checks.1, row6_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row7 : Row := ⟨521841176406234227744521399491357,30,75,67,26,32,24,55,35,-324⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row7_small : row7.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row7_checks : row7.slopeCheck = true ∧ row7.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row7_valid : row7.Valid := ⟨row7_small, row7_checks.1, row7_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row8 : Row := ⟨575201719955026639287231241091043,30,75,67,29,35,24,55,35,-196⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row8_small : row8.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row8_checks : row8.slopeCheck = true ∧ row8.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row8_valid : row8.Valid := ⟨row8_small, row8_checks.1, row8_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row9 : Row := ⟨601502927947166041246415250536271,30,75,67,30,36,24,55,35,-130⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row9_small : row9.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row9_checks : row9.slopeCheck = true ∧ row9.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row9_valid : row9.Valid := ⟨row9_small, row9_checks.1, row9_checks.2⟩
end SunFour.Accel

namespace SunFour.Accel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row10 : Row := ⟨661048077021607571142781141053451,40,83,72,33,38,25,69,38,-85⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row10_small : row10.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row10_checks : row10.slopeCheck = true ∧ row10.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row10_valid : row10.Valid := ⟨row10_small, row10_checks.1, row10_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row11 : Row := ⟨693657546629343792731996477188237,40,83,72,35,39,26,69,38,-229⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row11_small : row11.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row11_checks : row11.slopeCheck = true ∧ row11.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row11_valid : row11.Valid := ⟨row11_small, row11_checks.1, row11_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row12 : Row := ⟨733064705711121850050637892018659,40,83,72,37,41,26,69,38,-50⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row12_small : row12.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row12_checks : row12.slopeCheck = true ∧ row12.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row12_valid : row12.Valid := ⟨row12_small, row12_checks.1, row12_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row13 : Row := ⟨781114599784690195502272850046364,40,83,72,39,42,27,69,38,-57⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row13_small : row13.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row13_checks : row13.slopeCheck = true ∧ row13.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row13_valid : row13.Valid := ⟨row13_small, row13_checks.1, row13_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row14 : Row := ⟨817840991735160449816439970062758,50,90,78,41,43,28,83,40,-164⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row14_small : row14.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row14_checks : row14.slopeCheck = true ∧ row14.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row14_valid : row14.Valid := ⟨row14_small, row14_checks.1, row14_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row15 : Row := ⟨847948414597458581609292827923430,50,90,78,42,43,29,83,40,-75⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row15_small : row15.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row15_checks : row15.slopeCheck = true ∧ row15.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row15_valid : row15.Valid := ⟨row15_small, row15_checks.1, row15_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row16 : Row := ⟨904958342102896298663890467573276,50,90,78,45,45,30,83,40,-83⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row16_small : row16.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row16_checks : row16.slopeCheck = true ∧ row16.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row16_valid : row16.Valid := ⟨row16_small, row16_checks.1, row16_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row17 : Row := ⟨924869448492010136252897939340321,50,90,78,46,46,30,83,40,-142⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row17_small : row17.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row17_checks : row17.slopeCheck = true ∧ row17.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row17_valid : row17.Valid := ⟨row17_small, row17_checks.1, row17_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row18 : Row := ⟨968313921300254386494944741886900,50,90,78,48,47,31,83,40,-37⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row18_small : row18.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row18_checks : row18.slopeCheck = true ∧ row18.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row18_valid : row18.Valid := ⟨row18_small, row18_checks.1, row18_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row19 : Row := ⟨1008504875720301912687178061722512,50,90,78,50,48,32,83,40,-10⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row19_small : row19.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row19_checks : row19.slopeCheck = true ∧ row19.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row19_valid : row19.Valid := ⟨row19_small, row19_checks.1, row19_checks.2⟩
end SunFour.Accel

namespace SunFour.Accel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row20 : Row := ⟨1048318518223738932370294561631928,60,98,82,52,49,33,95,44,-80⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row20_small : row20.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row20_checks : row20.slopeCheck = true ∧ row20.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row20_valid : row20.Valid := ⟨row20_small, row20_checks.1, row20_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row21 : Row := ⟨1070278837114296353874914395368616,60,98,82,53,52,30,95,44,-42⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row21_small : row21.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row21_checks : row21.slopeCheck = true ∧ row21.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row21_valid : row21.Valid := ⟨row21_small, row21_checks.1, row21_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row22 : Row := ⟨1120958956772540825456098764620054,60,98,82,56,53,32,95,44,3⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row22_small : row22.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row22_checks : row22.slopeCheck = true ∧ row22.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row22_valid : row22.Valid := ⟨row22_small, row22_checks.1, row22_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row23 : Row := ⟨1154766295115131566162249111842272,60,98,82,58,54,33,95,44,-71⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row23_small : row23.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row23_checks : row23.slopeCheck = true ∧ row23.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row23_valid : row23.Valid := ⟨row23_small, row23_checks.1, row23_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row24 : Row := ⟨1178746858434143996944891684678499,60,98,82,59,54,34,95,44,-29⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row24_small : row24.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row24_checks : row24.slopeCheck = true ∧ row24.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row24_valid : row24.Valid := ⟨row24_small, row24_checks.1, row24_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row25 : Row := ⟨1225497951268450602239038670943357,70,111,80,61,55,35,106,49,-40⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row25_small : row25.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row25_checks : row25.slopeCheck = true ∧ row25.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row25_valid : row25.Valid := ⟨row25_small, row25_checks.1, row25_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row26 : Row := ⟨1257684478982161239049783058641830,70,111,80,63,59,32,106,49,-24⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row26_small : row26.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row26_checks : row26.slopeCheck = true ∧ row26.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row26_valid : row26.Valid := ⟨row26_small, row26_checks.1, row26_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row27 : Row := ⟨1292286448920873279670487683812512,70,111,80,64,59,33,106,49,-3⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row27_small : row27.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row27_checks : row27.slopeCheck = true ∧ row27.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row27_valid : row27.Valid := ⟨row27_small, row27_checks.1, row27_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row28 : Row := ⟨1317873306040271359252884935972595,70,111,80,66,59,35,106,49,-1⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row28_small : row28.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row28_checks : row28.slopeCheck = true ∧ row28.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row28_valid : row28.Valid := ⟨row28_small, row28_checks.1, row28_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row29 : Row := ⟨1371839733284214811203239130977461,70,111,80,68,60,36,106,49,-32⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row29_small : row29.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row29_checks : row29.slopeCheck = true ∧ row29.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row29_valid : row29.Valid := ⟨row29_small, row29_checks.1, row29_checks.2⟩
end SunFour.Accel

namespace SunFour.Accel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row30 : Row := ⟨1386624872422712215529033462816619,70,111,80,69,60,37,106,49,-72⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row30_small : row30.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row30_checks : row30.slopeCheck = true ∧ row30.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row30_valid : row30.Valid := ⟨row30_small, row30_checks.1, row30_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row31 : Row := ⟨1423538764703030784015518956697979,80,114,89,71,64,34,118,52,15⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row31_small : row31.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row31_checks : row31.slopeCheck = true ∧ row31.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row31_valid : row31.Valid := ⟨row31_small, row31_checks.1, row31_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row32 : Row := ⟨1463487101400546872021440008938370,80,114,89,73,64,36,118,52,-23⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row32_small : row32.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row32_checks : row32.slopeCheck = true ∧ row32.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row32_valid : row32.Valid := ⟨row32_small, row32_checks.1, row32_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row33 : Row := ⟨1496185399139661582144129322084772,80,114,89,74,64,37,118,52,17⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row33_small : row33.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row33_checks : row33.slopeCheck = true ∧ row33.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row33_valid : row33.Valid := ⟨row33_small, row33_checks.1, row33_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row34 : Row := ⟨1524083572150263069017828804904627,80,114,89,76,65,38,118,52,0⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row34_small : row34.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row34_checks : row34.slopeCheck = true ∧ row34.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row34_valid : row34.Valid := ⟨row34_small, row34_checks.1, row34_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row35 : Row := ⟨1555585836657833044471134725888442,80,114,89,77,65,39,118,52,-10⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row35_small : row35.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row35_checks : row35.slopeCheck = true ∧ row35.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row35_valid : row35.Valid := ⟨row35_small, row35_checks.1, row35_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row36 : Row := ⟨1598456666674154443342581466673663,80,114,89,79,68,37,118,52,-4⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row36_small : row36.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row36_checks : row36.slopeCheck = true ∧ row36.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row36_valid : row36.Valid := ⟨row36_small, row36_checks.1, row36_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row37 : Row := ⟨1626854736139208369396403011340393,90,123,91,81,69,38,130,55,-31⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row37_small : row37.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row37_checks : row37.slopeCheck = true ∧ row37.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row37_valid : row37.Valid := ⟨row37_small, row37_checks.1, row37_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row38 : Row := ⟨1647214632427597028287664053100571,90,123,91,82,69,39,130,55,-9⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row38_small : row38.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row38_checks : row38.slopeCheck = true ∧ row38.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row38_valid : row38.Valid := ⟨row38_small, row38_checks.1, row38_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row39 : Row := ⟨1696961387453318714616087060390930,90,123,91,84,72,37,130,55,-7⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row39_small : row39.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row39_checks : row39.slopeCheck = true ∧ row39.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row39_valid : row39.Valid := ⟨row39_small, row39_checks.1, row39_checks.2⟩
end SunFour.Accel

namespace SunFour.Accel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row40 : Row := ⟨1718563864488484386642945718540627,90,123,91,85,72,38,130,55,6⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row40_small : row40.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row40_checks : row40.slopeCheck = true ∧ row40.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row40_valid : row40.Valid := ⟨row40_small, row40_checks.1, row40_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row41 : Row := ⟨1756003566061049396431659499584005,90,123,91,87,72,40,130,55,4⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row41_small : row41.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row41_checks : row41.slopeCheck = true ∧ row41.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row41_valid : row41.Valid := ⟨row41_small, row41_checks.1, row41_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row42 : Row := ⟨1777341836354018414612944071655506,90,123,91,88,73,40,130,55,-6⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row42_small : row42.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row42_checks : row42.slopeCheck = true ∧ row42.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row42_valid : row42.Valid := ⟨row42_small, row42_checks.1, row42_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row43 : Row := ⟨1821383334321258780279312755068921,90,123,91,90,76,38,130,55,3⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row43_small : row43.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row43_checks : row43.slopeCheck = true ∧ row43.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row43_valid : row43.Valid := ⟨row43_small, row43_checks.1, row43_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row44 : Row := ⟨1852792109941957696980836273716335,100,129,96,92,76,40,143,56,-4⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row44_small : row44.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row44_checks : row44.slopeCheck = true ∧ row44.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row44_valid : row44.Valid := ⟨row44_small, row44_checks.1, row44_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row45 : Row := ⟨1870798754000617534154995389451832,100,129,96,93,76,41,143,56,1⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row45_small : row45.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row45_checks : row45.slopeCheck = true ∧ row45.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row45_valid : row45.Valid := ⟨row45_small, row45_checks.1, row45_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row46 : Row := ⟨1909925949433689021039519718178871,100,129,96,95,80,38,143,56,1⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row46_small : row46.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row46_checks : row46.slopeCheck = true ∧ row46.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row46_valid : row46.Valid := ⟨row46_small, row46_checks.1, row46_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row47 : Row := ⟨1949869956044462175066106569578973,100,129,96,97,79,41,143,56,0⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row47_small : row47.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row47_checks : row47.slopeCheck = true ∧ row47.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row47_valid : row47.Valid := ⟨row47_small, row47_checks.1, row47_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row48 : Row := ⟨1966617758597168655302288903026747,100,129,96,98,79,42,143,56,4⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row48_small : row48.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row48_checks : row48.slopeCheck = true ∧ row48.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row48_valid : row48.Valid := ⟨row48_small, row48_checks.1, row48_checks.2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def row49 : Row := ⟨2002995453564005432965395349090597,100,129,96,99,80,42,143,56,1⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row49_small : row49.small = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row49_checks : row49.slopeCheck = true ∧ row49.capCheck = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma row49_valid : row49.Valid := ⟨row49_small, row49_checks.1, row49_checks.2⟩
end SunFour.Accel

namespace SunFour.Accel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
def allRows : List Row := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35, row36, row37, row38, row39, row40, row41, row42, row43, row44, row45, row46, row47, row48, row49]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
def witness : Family := fun i => allRows[i.val]'(by exact i.isLt)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
lemma witness_valid : ∀ i, (witness i).Valid := by
  intro i
  change Fin 50 at i
  fin_cases i
  · exact row0_valid
  · exact row1_valid
  · exact row2_valid
  · exact row3_valid
  · exact row4_valid
  · exact row5_valid
  · exact row6_valid
  · exact row7_valid
  · exact row8_valid
  · exact row9_valid
  · exact row10_valid
  · exact row11_valid
  · exact row12_valid
  · exact row13_valid
  · exact row14_valid
  · exact row15_valid
  · exact row16_valid
  · exact row17_valid
  · exact row18_valid
  · exact row19_valid
  · exact row20_valid
  · exact row21_valid
  · exact row22_valid
  · exact row23_valid
  · exact row24_valid
  · exact row25_valid
  · exact row26_valid
  · exact row27_valid
  · exact row28_valid
  · exact row29_valid
  · exact row30_valid
  · exact row31_valid
  · exact row32_valid
  · exact row33_valid
  · exact row34_valid
  · exact row35_valid
  · exact row36_valid
  · exact row37_valid
  · exact row38_valid
  · exact row39_valid
  · exact row40_valid
  · exact row41_valid
  · exact row42_valid
  · exact row43_valid
  · exact row44_valid
  · exact row45_valid
  · exact row46_valid
  · exact row47_valid
  · exact row48_valid
  · exact row49_valid

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
lemma witness_close (hc : Covers witness) :
    ¬ ∀ n : ℕ, 1 ≤ n → OMA.S_oeis_a401365.S n < 0 := by
  exact close witness witness_valid (by decide +kernel) (by decide +kernel) hc
end SunFour.Accel

namespace SunFour.Accel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box0 : diskTest Ball.table (midIndex 0 12) (radIndex 48) false 2 12 9 11 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell0 : Span witness 0 12 := excluded witness (h := 48) (by decide) box0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box1 : diskTest Ball.table (midIndex 12 24) (radIndex 48) false 2 12 9 11 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell1 : Span witness 12 24 := excluded witness (h := 48) (by decide) box1

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box2 : diskTest Ball.table (midIndex 24 35) (radIndex 44) false 2 12 9 11 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell2 : Span witness 24 35 := excluded witness (h := 44) (by decide) box2

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box3 : diskTest Ball.table (midIndex 35 47) (radIndex 48) false 2 12 9 11 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell3 : Span witness 35 47 := excluded witness (h := 48) (by decide) box3

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box4 : diskTest Ball.table (midIndex 47 59) (radIndex 48) false 2 12 9 11 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell4 : Span witness 47 59 := excluded witness (h := 48) (by decide) box4

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box5 : diskTest Ball.table (midIndex 59 71) (radIndex 48) false 1 12 9 11 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell5 : Span witness 59 71 := excluded witness (h := 48) (by decide) box5

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box6 : diskTest Ball.table (midIndex 71 83) (radIndex 48) false 1 12 9 11 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell6 : Span witness 71 83 := excluded witness (h := 48) (by decide) box6

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box7 : diskTest Ball.table (midIndex 83 95) (radIndex 48) false 1 12 9 11 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell7 : Span witness 83 95 := excluded witness (h := 48) (by decide) box7

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box8 : diskTest Ball.table (midIndex 95 107) (radIndex 48) false 1 12 9 11 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell8 : Span witness 95 107 := excluded witness (h := 48) (by decide) box8

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box9 : diskTest Ball.table (midIndex 107 119) (radIndex 48) false 1 12 9 11 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell9 : Span witness 107 119 := excluded witness (h := 48) (by decide) box9

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box10 : diskTest Ball.table (midIndex 119 131) (radIndex 48) false 1 12 9 11 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell10 : Span witness 119 131 := excluded witness (h := 48) (by decide) box10

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box11 : diskTest Ball.table (midIndex 131 143) (radIndex 48) false 1 12 9 11 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell11 : Span witness 131 143 := excluded witness (h := 48) (by decide) box11

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box12 : diskTest Ball.table (midIndex 143 155) (radIndex 48) false 1 12 9 11 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell12 : Span witness 143 155 := excluded witness (h := 48) (by decide) box12

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box13 : diskTest Ball.table (midIndex 155 167) (radIndex 48) false 2 12 9 11 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell13 : Span witness 155 167 := excluded witness (h := 48) (by decide) box13

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box14 : diskTest Ball.table (midIndex 167 179) (radIndex 48) false 2 12 9 11 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell14 : Span witness 167 179 := excluded witness (h := 48) (by decide) box14

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box15 : diskTest Ball.table (midIndex 179 191) (radIndex 48) false 4 12 9 11 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell15 : Span witness 179 191 := excluded witness (h := 48) (by decide) box15

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box16 : diskTest Ball.table (midIndex 191 203) (radIndex 48) true 2 12 9 11 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell16 : Span witness 191 203 := included witness ⟨0,by decide⟩ (h := 48) (by decide) (by decide +kernel) box16

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box17 : diskTest Ball.table (midIndex 203 215) (radIndex 48) false 2 12 9 11 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell17 : Span witness 203 215 := excluded witness (h := 48) (by decide) box17

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box18 : diskTest Ball.table (midIndex 215 227) (radIndex 48) false 2 12 9 11 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell18 : Span witness 215 227 := excluded witness (h := 48) (by decide) box18

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box19 : diskTest Ball.table (midIndex 227 239) (radIndex 48) false 1 12 9 11 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell19 : Span witness 227 239 := excluded witness (h := 48) (by decide) box19

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma group0 : Span witness 0 239 :=
  (Span.join (Span.join (Span.join (Span.join cell0 cell1) (Span.join cell2 (Span.join cell3 cell4))) (Span.join (Span.join cell5 cell6) (Span.join cell7 (Span.join cell8 cell9)))) (Span.join (Span.join (Span.join cell10 cell11) (Span.join cell12 (Span.join cell13 cell14))) (Span.join (Span.join cell15 cell16) (Span.join cell17 (Span.join cell18 cell19)))))
end SunFour.Accel

namespace SunFour.Accel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box20 : diskTest Ball.table (midIndex 239 251) (radIndex 48) false 1 12 9 11 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell20 : Span witness 239 251 := excluded witness (h := 48) (by decide) box20

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box21 : diskTest Ball.table (midIndex 251 263) (radIndex 48) false 1 12 9 11 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell21 : Span witness 251 263 := excluded witness (h := 48) (by decide) box21

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box22 : diskTest Ball.table (midIndex 263 275) (radIndex 48) false 1 12 9 11 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell22 : Span witness 263 275 := excluded witness (h := 48) (by decide) box22

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box23 : diskTest Ball.table (midIndex 275 287) (radIndex 48) false 1 12 9 11 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell23 : Span witness 275 287 := excluded witness (h := 48) (by decide) box23

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box24 : diskTest Ball.table (midIndex 287 299) (radIndex 48) false 1 12 9 11 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell24 : Span witness 287 299 := excluded witness (h := 48) (by decide) box24

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box25 : diskTest Ball.table (midIndex 299 311) (radIndex 48) false 2 12 9 11 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell25 : Span witness 299 311 := excluded witness (h := 48) (by decide) box25

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box26 : diskTest Ball.table (midIndex 311 323) (radIndex 48) false 2 12 9 11 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell26 : Span witness 311 323 := excluded witness (h := 48) (by decide) box26

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box27 : diskTest Ball.table (midIndex 323 335) (radIndex 48) true 2 18 12 21 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell27 : Span witness 323 335 := included witness ⟨1,by decide⟩ (h := 48) (by decide) (by decide +kernel) box27

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box28 : diskTest Ball.table (midIndex 335 347) (radIndex 48) false 2 18 12 21 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell28 : Span witness 335 347 := excluded witness (h := 48) (by decide) box28

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box29 : diskTest Ball.table (midIndex 347 359) (radIndex 48) false 2 18 12 21 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell29 : Span witness 347 359 := excluded witness (h := 48) (by decide) box29

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box30 : diskTest Ball.table (midIndex 359 370) (radIndex 44) false 2 18 12 21 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell30 : Span witness 359 370 := excluded witness (h := 44) (by decide) box30

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box31 : diskTest Ball.table (midIndex 370 381) (radIndex 44) false 1 18 12 21 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell31 : Span witness 370 381 := excluded witness (h := 44) (by decide) box31

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box32 : diskTest Ball.table (midIndex 381 392) (radIndex 44) false 2 18 12 21 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell32 : Span witness 381 392 := excluded witness (h := 44) (by decide) box32

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box33 : diskTest Ball.table (midIndex 392 404) (radIndex 48) false 2 18 12 21 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell33 : Span witness 392 404 := excluded witness (h := 48) (by decide) box33

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box34 : diskTest Ball.table (midIndex 404 416) (radIndex 48) true 2 18 12 21 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell34 : Span witness 404 416 := included witness ⟨2,by decide⟩ (h := 48) (by decide) (by decide +kernel) box34

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box35 : diskTest Ball.table (midIndex 416 427) (radIndex 48) true 2 18 12 21 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell35 : Span witness 416 427 := included witness ⟨2,by decide⟩ (h := 48) (by decide) (by decide +kernel) box35

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box36 : diskTest Ball.table (midIndex 427 439) (radIndex 48) false 2 18 12 21 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell36 : Span witness 427 439 := excluded witness (h := 48) (by decide) box36

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box37 : diskTest Ball.table (midIndex 439 451) (radIndex 48) false 2 18 12 21 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell37 : Span witness 439 451 := excluded witness (h := 48) (by decide) box37

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box38 : diskTest Ball.table (midIndex 451 463) (radIndex 48) false 1 18 12 21 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell38 : Span witness 451 463 := excluded witness (h := 48) (by decide) box38

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box39 : diskTest Ball.table (midIndex 463 475) (radIndex 48) false 1 18 12 21 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell39 : Span witness 463 475 := excluded witness (h := 48) (by decide) box39

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma group20 : Span witness 239 475 :=
  (Span.join (Span.join (Span.join (Span.join cell20 cell21) (Span.join cell22 (Span.join cell23 cell24))) (Span.join (Span.join cell25 cell26) (Span.join cell27 (Span.join cell28 cell29)))) (Span.join (Span.join (Span.join cell30 cell31) (Span.join cell32 (Span.join cell33 cell34))) (Span.join (Span.join cell35 cell36) (Span.join cell37 (Span.join cell38 cell39)))))
end SunFour.Accel

namespace SunFour.Accel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box40 : diskTest Ball.table (midIndex 475 487) (radIndex 48) false 1 18 12 21 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell40 : Span witness 475 487 := excluded witness (h := 48) (by decide) box40

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box41 : diskTest Ball.table (midIndex 487 499) (radIndex 48) false 2 18 12 21 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell41 : Span witness 487 499 := excluded witness (h := 48) (by decide) box41

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box42 : diskTest Ball.table (midIndex 499 511) (radIndex 48) false 2 18 12 21 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell42 : Span witness 499 511 := excluded witness (h := 48) (by decide) box42

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box43 : diskTest Ball.table (midIndex 511 523) (radIndex 48) true 2 18 12 21 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell43 : Span witness 511 523 := included witness ⟨3,by decide⟩ (h := 48) (by decide) (by decide +kernel) box43

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box44 : diskTest Ball.table (midIndex 523 534) (radIndex 45) true 2 18 12 21 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell44 : Span witness 523 534 := included witness ⟨3,by decide⟩ (h := 45) (by decide) (by decide +kernel) box44

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box45 : diskTest Ball.table (midIndex 534 546) (radIndex 48) false 2 18 12 21 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell45 : Span witness 534 546 := excluded witness (h := 48) (by decide) box45

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box46 : diskTest Ball.table (midIndex 546 558) (radIndex 48) false 2 18 12 21 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell46 : Span witness 546 558 := excluded witness (h := 48) (by decide) box46

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box47 : diskTest Ball.table (midIndex 558 570) (radIndex 48) false 2 18 12 21 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell47 : Span witness 558 570 := excluded witness (h := 48) (by decide) box47

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box48 : diskTest Ball.table (midIndex 570 582) (radIndex 48) false 3 18 12 21 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell48 : Span witness 570 582 := excluded witness (h := 48) (by decide) box48

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box49 : diskTest Ball.table (midIndex 582 594) (radIndex 48) true 3 18 12 21 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell49 : Span witness 582 594 := included witness ⟨4,by decide⟩ (h := 48) (by decide) (by decide +kernel) box49

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box50 : diskTest Ball.table (midIndex 594 606) (radIndex 48) false 2 18 12 21 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell50 : Span witness 594 606 := excluded witness (h := 48) (by decide) box50

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box51 : diskTest Ball.table (midIndex 606 618) (radIndex 48) false 2 18 12 21 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell51 : Span witness 606 618 := excluded witness (h := 48) (by decide) box51

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box52 : diskTest Ball.table (midIndex 618 630) (radIndex 48) false 1 18 12 21 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell52 : Span witness 618 630 := excluded witness (h := 48) (by decide) box52

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box53 : diskTest Ball.table (midIndex 630 642) (radIndex 48) false 1 18 12 21 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell53 : Span witness 630 642 := excluded witness (h := 48) (by decide) box53

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box54 : diskTest Ball.table (midIndex 642 654) (radIndex 48) false 2 25 13 31 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell54 : Span witness 642 654 := excluded witness (h := 48) (by decide) box54

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box55 : diskTest Ball.table (midIndex 654 666) (radIndex 48) false 2 25 13 31 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell55 : Span witness 654 666 := excluded witness (h := 48) (by decide) box55

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box56 : diskTest Ball.table (midIndex 666 678) (radIndex 48) false 2 25 13 31 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell56 : Span witness 666 678 := excluded witness (h := 48) (by decide) box56

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box57 : diskTest Ball.table (midIndex 678 690) (radIndex 48) true 3 25 13 31 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell57 : Span witness 678 690 := included witness ⟨5,by decide⟩ (h := 48) (by decide) (by decide +kernel) box57

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box58 : diskTest Ball.table (midIndex 690 701) (radIndex 44) false 3 25 13 31 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell58 : Span witness 690 701 := excluded witness (h := 44) (by decide) box58

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box59 : diskTest Ball.table (midIndex 701 713) (radIndex 48) false 2 25 13 31 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell59 : Span witness 701 713 := excluded witness (h := 48) (by decide) box59

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma group40 : Span witness 475 713 :=
  (Span.join (Span.join (Span.join (Span.join cell40 cell41) (Span.join cell42 (Span.join cell43 cell44))) (Span.join (Span.join cell45 cell46) (Span.join cell47 (Span.join cell48 cell49)))) (Span.join (Span.join (Span.join cell50 cell51) (Span.join cell52 (Span.join cell53 cell54))) (Span.join (Span.join cell55 cell56) (Span.join cell57 (Span.join cell58 cell59)))))
end SunFour.Accel

namespace SunFour.Accel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box60 : diskTest Ball.table (midIndex 713 725) (radIndex 48) false 2 25 13 31 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell60 : Span witness 713 725 := excluded witness (h := 48) (by decide) box60

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box61 : diskTest Ball.table (midIndex 725 737) (radIndex 48) false 2 25 13 31 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell61 : Span witness 725 737 := excluded witness (h := 48) (by decide) box61

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box62 : diskTest Ball.table (midIndex 737 749) (radIndex 48) true 3 25 13 31 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell62 : Span witness 737 749 := included witness ⟨6,by decide⟩ (h := 48) (by decide) (by decide +kernel) box62

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box63 : diskTest Ball.table (midIndex 749 761) (radIndex 48) false 3 25 13 31 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell63 : Span witness 749 761 := excluded witness (h := 48) (by decide) box63

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box64 : diskTest Ball.table (midIndex 761 773) (radIndex 48) false 2 25 13 31 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell64 : Span witness 761 773 := excluded witness (h := 48) (by decide) box64

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box65 : diskTest Ball.table (midIndex 773 784) (radIndex 44) false 2 25 13 31 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell65 : Span witness 773 784 := excluded witness (h := 44) (by decide) box65

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box66 : diskTest Ball.table (midIndex 784 795) (radIndex 44) false 2 25 13 31 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell66 : Span witness 784 795 := excluded witness (h := 44) (by decide) box66

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box67 : diskTest Ball.table (midIndex 795 807) (radIndex 48) false 2 25 13 31 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell67 : Span witness 795 807 := excluded witness (h := 48) (by decide) box67

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box68 : diskTest Ball.table (midIndex 807 819) (radIndex 48) false 3 25 13 31 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell68 : Span witness 807 819 := excluded witness (h := 48) (by decide) box68

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box69 : diskTest Ball.table (midIndex 819 831) (radIndex 48) true 3 25 13 31 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell69 : Span witness 819 831 := included witness ⟨7,by decide⟩ (h := 48) (by decide) (by decide +kernel) box69

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box70 : diskTest Ball.table (midIndex 831 843) (radIndex 48) false 2 25 13 31 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell70 : Span witness 831 843 := excluded witness (h := 48) (by decide) box70

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box71 : diskTest Ball.table (midIndex 843 855) (radIndex 48) false 2 25 13 31 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell71 : Span witness 843 855 := excluded witness (h := 48) (by decide) box71

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box72 : diskTest Ball.table (midIndex 855 867) (radIndex 48) false 2 25 13 31 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell72 : Span witness 855 867 := excluded witness (h := 48) (by decide) box72

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box73 : diskTest Ball.table (midIndex 867 879) (radIndex 48) false 2 25 13 31 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell73 : Span witness 867 879 := excluded witness (h := 48) (by decide) box73

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box74 : diskTest Ball.table (midIndex 879 891) (radIndex 48) false 2 25 13 31 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell74 : Span witness 879 891 := excluded witness (h := 48) (by decide) box74

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box75 : diskTest Ball.table (midIndex 891 903) (radIndex 48) false 4 25 13 31 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell75 : Span witness 891 903 := excluded witness (h := 48) (by decide) box75

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box76 : diskTest Ball.table (midIndex 903 915) (radIndex 48) true 4 25 13 31 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell76 : Span witness 903 915 := included witness ⟨8,by decide⟩ (h := 48) (by decide) (by decide +kernel) box76

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box77 : diskTest Ball.table (midIndex 915 927) (radIndex 48) false 3 25 13 31 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell77 : Span witness 915 927 := excluded witness (h := 48) (by decide) box77

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box78 : diskTest Ball.table (midIndex 927 939) (radIndex 48) false 2 25 13 31 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell78 : Span witness 927 939 := excluded witness (h := 48) (by decide) box78

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box79 : diskTest Ball.table (midIndex 939 949) (radIndex 41) true 3 25 13 31 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell79 : Span witness 939 949 := included witness ⟨9,by decide⟩ (h := 41) (by decide) (by decide +kernel) box79

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma group60 : Span witness 713 949 :=
  (Span.join (Span.join (Span.join (Span.join cell60 cell61) (Span.join cell62 (Span.join cell63 cell64))) (Span.join (Span.join cell65 cell66) (Span.join cell67 (Span.join cell68 cell69)))) (Span.join (Span.join (Span.join cell70 cell71) (Span.join cell72 (Span.join cell73 cell74))) (Span.join (Span.join cell75 cell76) (Span.join cell77 (Span.join cell78 cell79)))))
end SunFour.Accel

namespace SunFour.Accel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box80 : diskTest Ball.table (midIndex 949 961) (radIndex 48) true 3 25 13 31 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell80 : Span witness 949 961 := included witness ⟨9,by decide⟩ (h := 48) (by decide) (by decide +kernel) box80

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box81 : diskTest Ball.table (midIndex 961 973) (radIndex 48) false 2 31 15 41 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell81 : Span witness 961 973 := excluded witness (h := 48) (by decide) box81

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box82 : diskTest Ball.table (midIndex 973 985) (radIndex 48) false 2 31 15 41 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell82 : Span witness 973 985 := excluded witness (h := 48) (by decide) box82

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box83 : diskTest Ball.table (midIndex 985 997) (radIndex 48) false 2 31 15 41 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell83 : Span witness 985 997 := excluded witness (h := 48) (by decide) box83

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box84 : diskTest Ball.table (midIndex 997 1009) (radIndex 48) false 2 31 15 41 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell84 : Span witness 997 1009 := excluded witness (h := 48) (by decide) box84

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box85 : diskTest Ball.table (midIndex 1009 1021) (radIndex 48) false 2 31 15 41 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell85 : Span witness 1009 1021 := excluded witness (h := 48) (by decide) box85

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box86 : diskTest Ball.table (midIndex 1021 1033) (radIndex 48) false 2 31 15 41 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell86 : Span witness 1021 1033 := excluded witness (h := 48) (by decide) box86

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box87 : diskTest Ball.table (midIndex 1033 1045) (radIndex 48) true 3 31 15 41 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell87 : Span witness 1033 1045 := included witness ⟨10,by decide⟩ (h := 48) (by decide) (by decide +kernel) box87

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box88 : diskTest Ball.table (midIndex 1045 1055) (radIndex 40) false 4 31 15 41 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell88 : Span witness 1045 1055 := excluded witness (h := 40) (by decide) box88

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box89 : diskTest Ball.table (midIndex 1055 1067) (radIndex 48) false 2 31 15 41 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell89 : Span witness 1055 1067 := excluded witness (h := 48) (by decide) box89

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box90 : diskTest Ball.table (midIndex 1067 1079) (radIndex 48) false 2 31 15 41 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell90 : Span witness 1067 1079 := excluded witness (h := 48) (by decide) box90

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box91 : diskTest Ball.table (midIndex 1079 1091) (radIndex 48) false 4 31 15 41 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell91 : Span witness 1079 1091 := excluded witness (h := 48) (by decide) box91

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box92 : diskTest Ball.table (midIndex 1091 1103) (radIndex 48) true 4 31 15 41 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell92 : Span witness 1091 1103 := included witness ⟨11,by decide⟩ (h := 48) (by decide) (by decide +kernel) box92

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box93 : diskTest Ball.table (midIndex 1103 1115) (radIndex 48) false 3 31 15 41 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell93 : Span witness 1103 1115 := excluded witness (h := 48) (by decide) box93

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box94 : diskTest Ball.table (midIndex 1115 1127) (radIndex 48) false 2 31 15 41 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell94 : Span witness 1115 1127 := excluded witness (h := 48) (by decide) box94

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box95 : diskTest Ball.table (midIndex 1127 1139) (radIndex 48) false 2 31 15 41 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell95 : Span witness 1127 1139 := excluded witness (h := 48) (by decide) box95

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box96 : diskTest Ball.table (midIndex 1139 1151) (radIndex 48) false 3 31 15 41 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell96 : Span witness 1139 1151 := excluded witness (h := 48) (by decide) box96

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box97 : diskTest Ball.table (midIndex 1151 1163) (radIndex 48) true 3 31 15 41 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell97 : Span witness 1151 1163 := included witness ⟨12,by decide⟩ (h := 48) (by decide) (by decide +kernel) box97

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box98 : diskTest Ball.table (midIndex 1163 1175) (radIndex 48) false 3 31 15 41 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell98 : Span witness 1163 1175 := excluded witness (h := 48) (by decide) box98

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box99 : diskTest Ball.table (midIndex 1175 1187) (radIndex 48) false 2 31 15 41 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell99 : Span witness 1175 1187 := excluded witness (h := 48) (by decide) box99

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma group80 : Span witness 949 1187 :=
  (Span.join (Span.join (Span.join (Span.join cell80 cell81) (Span.join cell82 (Span.join cell83 cell84))) (Span.join (Span.join cell85 cell86) (Span.join cell87 (Span.join cell88 cell89)))) (Span.join (Span.join (Span.join cell90 cell91) (Span.join cell92 (Span.join cell93 cell94))) (Span.join (Span.join cell95 cell96) (Span.join cell97 (Span.join cell98 cell99)))))
end SunFour.Accel

namespace SunFour.Accel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box100 : diskTest Ball.table (midIndex 1187 1199) (radIndex 48) false 2 31 15 41 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell100 : Span witness 1187 1199 := excluded witness (h := 48) (by decide) box100

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box101 : diskTest Ball.table (midIndex 1199 1211) (radIndex 48) false 2 31 15 41 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell101 : Span witness 1199 1211 := excluded witness (h := 48) (by decide) box101

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box102 : diskTest Ball.table (midIndex 1211 1223) (radIndex 48) false 2 31 15 41 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell102 : Span witness 1211 1223 := excluded witness (h := 48) (by decide) box102

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box103 : diskTest Ball.table (midIndex 1223 1235) (radIndex 48) true 3 31 15 41 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell103 : Span witness 1223 1235 := included witness ⟨13,by decide⟩ (h := 48) (by decide) (by decide +kernel) box103

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box104 : diskTest Ball.table (midIndex 1235 1245) (radIndex 40) false 3 31 15 41 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell104 : Span witness 1235 1245 := excluded witness (h := 40) (by decide) box104

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box105 : diskTest Ball.table (midIndex 1245 1257) (radIndex 48) false 2 31 15 41 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell105 : Span witness 1245 1257 := excluded witness (h := 48) (by decide) box105

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box106 : diskTest Ball.table (midIndex 1257 1269) (radIndex 48) false 2 31 15 41 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell106 : Span witness 1257 1269 := excluded witness (h := 48) (by decide) box106

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box107 : diskTest Ball.table (midIndex 1269 1281) (radIndex 48) false 3 31 15 41 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell107 : Span witness 1269 1281 := excluded witness (h := 48) (by decide) box107

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box108 : diskTest Ball.table (midIndex 1281 1293) (radIndex 48) true 4 36 18 51 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell108 : Span witness 1281 1293 := included witness ⟨14,by decide⟩ (h := 48) (by decide) (by decide +kernel) box108

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box109 : diskTest Ball.table (midIndex 1293 1303) (radIndex 40) false 4 36 18 51 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell109 : Span witness 1293 1303 := excluded witness (h := 40) (by decide) box109

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box110 : diskTest Ball.table (midIndex 1303 1315) (radIndex 48) false 3 36 18 51 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell110 : Span witness 1303 1315 := excluded witness (h := 48) (by decide) box110

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box111 : diskTest Ball.table (midIndex 1315 1327) (radIndex 48) false 3 36 18 51 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell111 : Span witness 1315 1327 := excluded witness (h := 48) (by decide) box111

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box112 : diskTest Ball.table (midIndex 1327 1338) (radIndex 44) true 5 36 18 51 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell112 : Span witness 1327 1338 := included witness ⟨15,by decide⟩ (h := 44) (by decide) (by decide +kernel) box112

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box113 : diskTest Ball.table (midIndex 1338 1349) (radIndex 46) true 3 36 18 51 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell113 : Span witness 1338 1349 := included witness ⟨15,by decide⟩ (h := 46) (by decide) (by decide +kernel) box113

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box114 : diskTest Ball.table (midIndex 1349 1361) (radIndex 48) false 2 36 18 51 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell114 : Span witness 1349 1361 := excluded witness (h := 48) (by decide) box114

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box115 : diskTest Ball.table (midIndex 1361 1373) (radIndex 48) false 2 36 18 51 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell115 : Span witness 1361 1373 := excluded witness (h := 48) (by decide) box115

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box116 : diskTest Ball.table (midIndex 1373 1384) (radIndex 44) false 1 36 18 51 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell116 : Span witness 1373 1384 := excluded witness (h := 44) (by decide) box116

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box117 : diskTest Ball.table (midIndex 1384 1396) (radIndex 48) false 2 36 18 51 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell117 : Span witness 1384 1396 := excluded witness (h := 48) (by decide) box117

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box118 : diskTest Ball.table (midIndex 1396 1408) (radIndex 48) false 2 36 18 51 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell118 : Span witness 1396 1408 := excluded witness (h := 48) (by decide) box118

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box119 : diskTest Ball.table (midIndex 1408 1420) (radIndex 48) false 3 36 18 51 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell119 : Span witness 1408 1420 := excluded witness (h := 48) (by decide) box119

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma group100 : Span witness 1187 1420 :=
  (Span.join (Span.join (Span.join (Span.join cell100 cell101) (Span.join cell102 (Span.join cell103 cell104))) (Span.join (Span.join cell105 cell106) (Span.join cell107 (Span.join cell108 cell109)))) (Span.join (Span.join (Span.join cell110 cell111) (Span.join cell112 (Span.join cell113 cell114))) (Span.join (Span.join cell115 cell116) (Span.join cell117 (Span.join cell118 cell119)))))
end SunFour.Accel

namespace SunFour.Accel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box120 : diskTest Ball.table (midIndex 1420 1431) (radIndex 44) true 4 36 18 51 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell120 : Span witness 1420 1431 := included witness ⟨16,by decide⟩ (h := 44) (by decide) (by decide +kernel) box120

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box121 : diskTest Ball.table (midIndex 1431 1443) (radIndex 48) false 4 36 18 51 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell121 : Span witness 1431 1443 := excluded witness (h := 48) (by decide) box121

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box122 : diskTest Ball.table (midIndex 1443 1455) (radIndex 48) false 4 36 18 51 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell122 : Span witness 1443 1455 := excluded witness (h := 48) (by decide) box122

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box123 : diskTest Ball.table (midIndex 1455 1465) (radIndex 40) true 3 36 18 51 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell123 : Span witness 1455 1465 := included witness ⟨17,by decide⟩ (h := 40) (by decide) (by decide +kernel) box123

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box124 : diskTest Ball.table (midIndex 1465 1477) (radIndex 48) false 4 36 18 51 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell124 : Span witness 1465 1477 := excluded witness (h := 48) (by decide) box124

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box125 : diskTest Ball.table (midIndex 1477 1489) (radIndex 48) false 2 36 18 51 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell125 : Span witness 1477 1489 := excluded witness (h := 48) (by decide) box125

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box126 : diskTest Ball.table (midIndex 1489 1501) (radIndex 48) false 2 36 18 51 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell126 : Span witness 1489 1501 := excluded witness (h := 48) (by decide) box126

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box127 : diskTest Ball.table (midIndex 1501 1513) (radIndex 48) false 2 36 18 51 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell127 : Span witness 1501 1513 := excluded witness (h := 48) (by decide) box127

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box128 : diskTest Ball.table (midIndex 1513 1524) (radIndex 44) false 3 36 18 51 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell128 : Span witness 1513 1524 := excluded witness (h := 44) (by decide) box128

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box129 : diskTest Ball.table (midIndex 1524 1535) (radIndex 44) true 3 36 18 51 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell129 : Span witness 1524 1535 := included witness ⟨18,by decide⟩ (h := 44) (by decide) (by decide +kernel) box129

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box130 : diskTest Ball.table (midIndex 1535 1547) (radIndex 48) false 3 36 18 51 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell130 : Span witness 1535 1547 := excluded witness (h := 48) (by decide) box130

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box131 : diskTest Ball.table (midIndex 1547 1559) (radIndex 48) false 2 36 18 51 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell131 : Span witness 1547 1559 := excluded witness (h := 48) (by decide) box131

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box132 : diskTest Ball.table (midIndex 1559 1571) (radIndex 48) false 2 36 18 51 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell132 : Span witness 1559 1571 := excluded witness (h := 48) (by decide) box132

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box133 : diskTest Ball.table (midIndex 1571 1583) (radIndex 48) false 3 36 18 51 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell133 : Span witness 1571 1583 := excluded witness (h := 48) (by decide) box133

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box134 : diskTest Ball.table (midIndex 1583 1594) (radIndex 44) true 3 36 18 51 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell134 : Span witness 1583 1594 := included witness ⟨19,by decide⟩ (h := 44) (by decide) (by decide +kernel) box134

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box135 : diskTest Ball.table (midIndex 1594 1604) (radIndex 40) false 4 36 18 51 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell135 : Span witness 1594 1604 := excluded witness (h := 40) (by decide) box135

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box136 : diskTest Ball.table (midIndex 1604 1616) (radIndex 48) false 2 43 18 61 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell136 : Span witness 1604 1616 := excluded witness (h := 48) (by decide) box136

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box137 : diskTest Ball.table (midIndex 1616 1628) (radIndex 48) false 2 43 18 61 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell137 : Span witness 1616 1628 := excluded witness (h := 48) (by decide) box137

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box138 : diskTest Ball.table (midIndex 1628 1640) (radIndex 48) false 3 43 18 61 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell138 : Span witness 1628 1640 := excluded witness (h := 48) (by decide) box138

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box139 : diskTest Ball.table (midIndex 1640 1650) (radIndex 40) false 3 43 18 61 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell139 : Span witness 1640 1650 := excluded witness (h := 40) (by decide) box139

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma group120 : Span witness 1420 1650 :=
  (Span.join (Span.join (Span.join (Span.join cell120 cell121) (Span.join cell122 (Span.join cell123 cell124))) (Span.join (Span.join cell125 cell126) (Span.join cell127 (Span.join cell128 cell129)))) (Span.join (Span.join (Span.join cell130 cell131) (Span.join cell132 (Span.join cell133 cell134))) (Span.join (Span.join cell135 cell136) (Span.join cell137 (Span.join cell138 cell139)))))
end SunFour.Accel

namespace SunFour.Accel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box140 : diskTest Ball.table (midIndex 1650 1660) (radIndex 40) true 4 43 18 61 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell140 : Span witness 1650 1660 := included witness ⟨20,by decide⟩ (h := 40) (by decide) (by decide +kernel) box140

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box141 : diskTest Ball.table (midIndex 1660 1672) (radIndex 48) false 3 43 18 61 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell141 : Span witness 1660 1672 := excluded witness (h := 48) (by decide) box141

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box142 : diskTest Ball.table (midIndex 1672 1684) (radIndex 48) false 4 43 18 61 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell142 : Span witness 1672 1684 := excluded witness (h := 48) (by decide) box142

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box143 : diskTest Ball.table (midIndex 1684 1694) (radIndex 40) true 3 43 18 61 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell143 : Span witness 1684 1694 := included witness ⟨21,by decide⟩ (h := 40) (by decide) (by decide +kernel) box143

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box144 : diskTest Ball.table (midIndex 1694 1705) (radIndex 44) false 4 43 18 61 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell144 : Span witness 1694 1705 := excluded witness (h := 44) (by decide) box144

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box145 : diskTest Ball.table (midIndex 1705 1717) (radIndex 48) false 2 43 18 61 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell145 : Span witness 1705 1717 := excluded witness (h := 48) (by decide) box145

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box146 : diskTest Ball.table (midIndex 1717 1729) (radIndex 48) false 2 43 18 61 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell146 : Span witness 1717 1729 := excluded witness (h := 48) (by decide) box146

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box147 : diskTest Ball.table (midIndex 1729 1741) (radIndex 48) false 2 43 18 61 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell147 : Span witness 1729 1741 := excluded witness (h := 48) (by decide) box147

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box148 : diskTest Ball.table (midIndex 1741 1753) (radIndex 48) false 2 43 18 61 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell148 : Span witness 1741 1753 := excluded witness (h := 48) (by decide) box148

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box149 : diskTest Ball.table (midIndex 1753 1764) (radIndex 44) false 3 43 18 61 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell149 : Span witness 1753 1764 := excluded witness (h := 44) (by decide) box149

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box150 : diskTest Ball.table (midIndex 1764 1775) (radIndex 44) true 4 43 18 61 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell150 : Span witness 1764 1775 := included witness ⟨22,by decide⟩ (h := 44) (by decide) (by decide +kernel) box150

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box151 : diskTest Ball.table (midIndex 1775 1787) (radIndex 48) false 3 43 18 61 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell151 : Span witness 1775 1787 := excluded witness (h := 48) (by decide) box151

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box152 : diskTest Ball.table (midIndex 1787 1799) (radIndex 48) false 2 43 18 61 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell152 : Span witness 1787 1799 := excluded witness (h := 48) (by decide) box152

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box153 : diskTest Ball.table (midIndex 1799 1811) (radIndex 48) false 3 43 18 61 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell153 : Span witness 1799 1811 := excluded witness (h := 48) (by decide) box153

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box154 : diskTest Ball.table (midIndex 1811 1822) (radIndex 44) true 4 43 18 61 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell154 : Span witness 1811 1822 := included witness ⟨23,by decide⟩ (h := 44) (by decide) (by decide +kernel) box154

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box155 : diskTest Ball.table (midIndex 1822 1832) (radIndex 41) true 4 46 22 61 (2^149) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell155 : Span witness 1822 1832 := included witness ⟨23,by decide⟩ (h := 41) (by decide) (by decide +kernel) box155

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box156 : diskTest Ball.table (midIndex 1832 1844) (radIndex 48) false 3 43 18 61 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell156 : Span witness 1832 1844 := excluded witness (h := 48) (by decide) box156

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box157 : diskTest Ball.table (midIndex 1844 1856) (radIndex 48) false 4 43 18 61 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell157 : Span witness 1844 1856 := excluded witness (h := 48) (by decide) box157

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box158 : diskTest Ball.table (midIndex 1856 1867) (radIndex 44) true 4 46 22 61 (2^149) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell158 : Span witness 1856 1867 := included witness ⟨24,by decide⟩ (h := 44) (by decide) (by decide +kernel) box158

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box159 : diskTest Ball.table (midIndex 1867 1879) (radIndex 48) false 3 43 18 61 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell159 : Span witness 1867 1879 := excluded witness (h := 48) (by decide) box159

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma group140 : Span witness 1650 1879 :=
  (Span.join (Span.join (Span.join (Span.join cell140 cell141) (Span.join cell142 (Span.join cell143 cell144))) (Span.join (Span.join cell145 cell146) (Span.join cell147 (Span.join cell148 cell149)))) (Span.join (Span.join (Span.join cell150 cell151) (Span.join cell152 (Span.join cell153 cell154))) (Span.join (Span.join cell155 cell156) (Span.join cell157 (Span.join cell158 cell159)))))
end SunFour.Accel

namespace SunFour.Accel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box160 : diskTest Ball.table (midIndex 1879 1891) (radIndex 48) false 2 43 18 61 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell160 : Span witness 1879 1891 := excluded witness (h := 48) (by decide) box160

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box161 : diskTest Ball.table (midIndex 1891 1903) (radIndex 48) false 2 43 18 61 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell161 : Span witness 1891 1903 := excluded witness (h := 48) (by decide) box161

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box162 : diskTest Ball.table (midIndex 1903 1915) (radIndex 48) false 2 43 18 61 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell162 : Span witness 1903 1915 := excluded witness (h := 48) (by decide) box162

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box163 : diskTest Ball.table (midIndex 1915 1927) (radIndex 48) false 3 50 18 71 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell163 : Span witness 1915 1927 := excluded witness (h := 48) (by decide) box163

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box164 : diskTest Ball.table (midIndex 1927 1938) (radIndex 44) true 4 50 18 71 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell164 : Span witness 1927 1938 := included witness ⟨25,by decide⟩ (h := 44) (by decide) (by decide +kernel) box164

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box165 : diskTest Ball.table (midIndex 1938 1950) (radIndex 48) false 4 50 18 71 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell165 : Span witness 1938 1950 := excluded witness (h := 48) (by decide) box165

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box166 : diskTest Ball.table (midIndex 1950 1962) (radIndex 48) false 2 50 18 71 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell166 : Span witness 1950 1962 := excluded witness (h := 48) (by decide) box166

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box167 : diskTest Ball.table (midIndex 1962 1974) (radIndex 48) false 3 50 18 71 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell167 : Span witness 1962 1974 := excluded witness (h := 48) (by decide) box167

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box168 : diskTest Ball.table (midIndex 1974 1984) (radIndex 43) true 4 50 18 71 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell168 : Span witness 1974 1984 := included witness ⟨26,by decide⟩ (h := 43) (by decide) (by decide +kernel) box168

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box169 : diskTest Ball.table (midIndex 1984 1995) (radIndex 44) true 4 51 25 71 (2^149) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell169 : Span witness 1984 1995 := included witness ⟨26,by decide⟩ (h := 44) (by decide) (by decide +kernel) box169

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box170 : diskTest Ball.table (midIndex 1995 2007) (radIndex 48) false 3 50 18 71 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell170 : Span witness 1995 2007 := excluded witness (h := 48) (by decide) box170

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box171 : diskTest Ball.table (midIndex 2007 2019) (radIndex 48) false 2 50 18 71 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell171 : Span witness 2007 2019 := excluded witness (h := 48) (by decide) box171

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box172 : diskTest Ball.table (midIndex 2019 2031) (radIndex 48) false 3 50 18 71 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell172 : Span witness 2019 2031 := excluded witness (h := 48) (by decide) box172

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box173 : diskTest Ball.table (midIndex 2031 2042) (radIndex 44) true 5 51 25 71 (2^149) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell173 : Span witness 2031 2042 := included witness ⟨27,by decide⟩ (h := 44) (by decide) (by decide +kernel) box173

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box174 : diskTest Ball.table (midIndex 2042 2051) (radIndex 36) false 3 50 18 71 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell174 : Span witness 2042 2051 := excluded witness (h := 36) (by decide) box174

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box175 : diskTest Ball.table (midIndex 2051 2063) (radIndex 48) false 3 50 18 71 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell175 : Span witness 2051 2063 := excluded witness (h := 48) (by decide) box175

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box176 : diskTest Ball.table (midIndex 2063 2075) (radIndex 48) false 4 50 18 71 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell176 : Span witness 2063 2075 := excluded witness (h := 48) (by decide) box176

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box177 : diskTest Ball.table (midIndex 2075 2085) (radIndex 40) true 3 50 18 71 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell177 : Span witness 2075 2085 := included witness ⟨28,by decide⟩ (h := 40) (by decide) (by decide +kernel) box177

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box178 : diskTest Ball.table (midIndex 2085 2096) (radIndex 44) false 3 50 18 71 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell178 : Span witness 2085 2096 := excluded witness (h := 44) (by decide) box178

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box179 : diskTest Ball.table (midIndex 2096 2108) (radIndex 48) false 2 50 18 71 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell179 : Span witness 2096 2108 := excluded witness (h := 48) (by decide) box179

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma group160 : Span witness 1879 2108 :=
  (Span.join (Span.join (Span.join (Span.join cell160 cell161) (Span.join cell162 (Span.join cell163 cell164))) (Span.join (Span.join cell165 cell166) (Span.join cell167 (Span.join cell168 cell169)))) (Span.join (Span.join (Span.join cell170 cell171) (Span.join cell172 (Span.join cell173 cell174))) (Span.join (Span.join cell175 cell176) (Span.join cell177 (Span.join cell178 cell179)))))
end SunFour.Accel

namespace SunFour.Accel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box180 : diskTest Ball.table (midIndex 2108 2120) (radIndex 48) false 2 50 18 71 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell180 : Span witness 2108 2120 := excluded witness (h := 48) (by decide) box180

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box181 : diskTest Ball.table (midIndex 2120 2132) (radIndex 48) false 2 50 18 71 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell181 : Span witness 2120 2132 := excluded witness (h := 48) (by decide) box181

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box182 : diskTest Ball.table (midIndex 2132 2144) (radIndex 48) false 2 50 18 71 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell182 : Span witness 2132 2144 := excluded witness (h := 48) (by decide) box182

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box183 : diskTest Ball.table (midIndex 2144 2156) (radIndex 48) false 4 50 18 71 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell183 : Span witness 2144 2156 := excluded witness (h := 48) (by decide) box183

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box184 : diskTest Ball.table (midIndex 2156 2166) (radIndex 40) true 6 50 18 71 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell184 : Span witness 2156 2166 := included witness ⟨29,by decide⟩ (h := 40) (by decide) (by decide +kernel) box184

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box185 : diskTest Ball.table (midIndex 2166 2175) (radIndex 36) false 5 50 18 71 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell185 : Span witness 2166 2175 := excluded witness (h := 36) (by decide) box185

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box186 : diskTest Ball.table (midIndex 2175 2185) (radIndex 40) false 4 50 18 71 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell186 : Span witness 2175 2185 := excluded witness (h := 40) (by decide) box186

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box187 : diskTest Ball.table (midIndex 2185 2194) (radIndex 36) true 3 50 18 71 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell187 : Span witness 2185 2194 := included witness ⟨30,by decide⟩ (h := 36) (by decide) (by decide +kernel) box187

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box188 : diskTest Ball.table (midIndex 2194 2206) (radIndex 48) false 5 50 18 71 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell188 : Span witness 2194 2206 := excluded witness (h := 48) (by decide) box188

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box189 : diskTest Ball.table (midIndex 2206 2218) (radIndex 48) false 3 50 18 71 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell189 : Span witness 2206 2218 := excluded witness (h := 48) (by decide) box189

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box190 : diskTest Ball.table (midIndex 2218 2230) (radIndex 48) false 2 50 18 71 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell190 : Span witness 2218 2230 := excluded witness (h := 48) (by decide) box190

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box191 : diskTest Ball.table (midIndex 2230 2241) (radIndex 44) false 3 50 18 71 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell191 : Span witness 2230 2241 := excluded witness (h := 44) (by decide) box191

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box192 : diskTest Ball.table (midIndex 2241 2251) (radIndex 40) true 3 54 22 81 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell192 : Span witness 2241 2251 := included witness ⟨31,by decide⟩ (h := 40) (by decide) (by decide +kernel) box192

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box193 : diskTest Ball.table (midIndex 2251 2263) (radIndex 48) false 4 54 22 81 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell193 : Span witness 2251 2263 := excluded witness (h := 48) (by decide) box193

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box194 : diskTest Ball.table (midIndex 2263 2275) (radIndex 48) false 2 54 22 81 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell194 : Span witness 2263 2275 := excluded witness (h := 48) (by decide) box194

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box195 : diskTest Ball.table (midIndex 2275 2287) (radIndex 48) false 2 54 22 81 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell195 : Span witness 2275 2287 := excluded witness (h := 48) (by decide) box195

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box196 : diskTest Ball.table (midIndex 2287 2299) (radIndex 48) false 3 54 22 81 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell196 : Span witness 2287 2299 := excluded witness (h := 48) (by decide) box196

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box197 : diskTest Ball.table (midIndex 2299 2309) (radIndex 40) true 3 54 22 81 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell197 : Span witness 2299 2309 := included witness ⟨32,by decide⟩ (h := 40) (by decide) (by decide +kernel) box197

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box198 : diskTest Ball.table (midIndex 2309 2319) (radIndex 41) true 5 54 22 81 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell198 : Span witness 2309 2319 := included witness ⟨32,by decide⟩ (h := 41) (by decide) (by decide +kernel) box198

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box199 : diskTest Ball.table (midIndex 2319 2331) (radIndex 48) false 3 54 22 81 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell199 : Span witness 2319 2331 := excluded witness (h := 48) (by decide) box199

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma group180 : Span witness 2108 2331 :=
  (Span.join (Span.join (Span.join (Span.join cell180 cell181) (Span.join cell182 (Span.join cell183 cell184))) (Span.join (Span.join cell185 cell186) (Span.join cell187 (Span.join cell188 cell189)))) (Span.join (Span.join (Span.join cell190 cell191) (Span.join cell192 (Span.join cell193 cell194))) (Span.join (Span.join cell195 cell196) (Span.join cell197 (Span.join cell198 cell199)))))
end SunFour.Accel

namespace SunFour.Accel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box200 : diskTest Ball.table (midIndex 2331 2343) (radIndex 48) false 3 54 22 81 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell200 : Span witness 2331 2343 := excluded witness (h := 48) (by decide) box200

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box201 : diskTest Ball.table (midIndex 2343 2355) (radIndex 48) false 4 54 22 81 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell201 : Span witness 2343 2355 := excluded witness (h := 48) (by decide) box201

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box202 : diskTest Ball.table (midIndex 2355 2365) (radIndex 40) true 4 54 22 81 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell202 : Span witness 2355 2365 := included witness ⟨33,by decide⟩ (h := 40) (by decide) (by decide +kernel) box202

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box203 : diskTest Ball.table (midIndex 2365 2377) (radIndex 48) false 4 54 22 81 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell203 : Span witness 2365 2377 := excluded witness (h := 48) (by decide) box203

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box204 : diskTest Ball.table (midIndex 2377 2389) (radIndex 48) false 3 54 22 81 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell204 : Span witness 2377 2389 := excluded witness (h := 48) (by decide) box204

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box205 : diskTest Ball.table (midIndex 2389 2400) (radIndex 44) false 3 54 22 81 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell205 : Span witness 2389 2400 := excluded witness (h := 44) (by decide) box205

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box206 : diskTest Ball.table (midIndex 2400 2410) (radIndex 40) true 4 54 22 81 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell206 : Span witness 2400 2410 := included witness ⟨34,by decide⟩ (h := 40) (by decide) (by decide +kernel) box206

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box207 : diskTest Ball.table (midIndex 2410 2421) (radIndex 44) false 3 54 22 81 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell207 : Span witness 2410 2421 := excluded witness (h := 44) (by decide) box207

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box208 : diskTest Ball.table (midIndex 2421 2433) (radIndex 48) false 3 54 22 81 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell208 : Span witness 2421 2433 := excluded witness (h := 48) (by decide) box208

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box209 : diskTest Ball.table (midIndex 2433 2445) (radIndex 48) false 3 54 22 81 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell209 : Span witness 2433 2445 := excluded witness (h := 48) (by decide) box209

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box210 : diskTest Ball.table (midIndex 2445 2454) (radIndex 39) true 4 54 22 81 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell210 : Span witness 2445 2454 := included witness ⟨35,by decide⟩ (h := 39) (by decide) (by decide +kernel) box210

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box211 : diskTest Ball.table (midIndex 2454 2464) (radIndex 40) true 3 54 22 81 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell211 : Span witness 2454 2464 := included witness ⟨35,by decide⟩ (h := 40) (by decide) (by decide +kernel) box211

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box212 : diskTest Ball.table (midIndex 2464 2476) (radIndex 48) false 3 54 22 81 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell212 : Span witness 2464 2476 := excluded witness (h := 48) (by decide) box212

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box213 : diskTest Ball.table (midIndex 2476 2488) (radIndex 48) false 2 54 22 81 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell213 : Span witness 2476 2488 := excluded witness (h := 48) (by decide) box213

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box214 : diskTest Ball.table (midIndex 2488 2500) (radIndex 48) false 2 54 22 81 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell214 : Span witness 2488 2500 := excluded witness (h := 48) (by decide) box214

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box215 : diskTest Ball.table (midIndex 2500 2512) (radIndex 48) false 3 54 22 81 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell215 : Span witness 2500 2512 := excluded witness (h := 48) (by decide) box215

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box216 : diskTest Ball.table (midIndex 2512 2522) (radIndex 40) true 3 54 22 81 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell216 : Span witness 2512 2522 := included witness ⟨36,by decide⟩ (h := 40) (by decide) (by decide +kernel) box216

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box217 : diskTest Ball.table (midIndex 2522 2531) (radIndex 37) true 4 54 22 81 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell217 : Span witness 2522 2531 := included witness ⟨36,by decide⟩ (h := 37) (by decide) (by decide +kernel) box217

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box218 : diskTest Ball.table (midIndex 2531 2543) (radIndex 48) false 3 54 22 81 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell218 : Span witness 2531 2543 := excluded witness (h := 48) (by decide) box218

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box219 : diskTest Ball.table (midIndex 2543 2555) (radIndex 48) false 3 54 22 81 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell219 : Span witness 2543 2555 := excluded witness (h := 48) (by decide) box219

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma group200 : Span witness 2331 2555 :=
  (Span.join (Span.join (Span.join (Span.join cell200 cell201) (Span.join cell202 (Span.join cell203 cell204))) (Span.join (Span.join cell205 cell206) (Span.join cell207 (Span.join cell208 cell209)))) (Span.join (Span.join (Span.join cell210 cell211) (Span.join cell212 (Span.join cell213 cell214))) (Span.join (Span.join cell215 cell216) (Span.join cell217 (Span.join cell218 cell219)))))
end SunFour.Accel

namespace SunFour.Accel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box220 : diskTest Ball.table (midIndex 2555 2564) (radIndex 36) false 5 54 22 81 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell220 : Span witness 2555 2564 := excluded witness (h := 36) (by decide) box220

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box221 : diskTest Ball.table (midIndex 2564 2573) (radIndex 36) true 4 59 24 91 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell221 : Span witness 2564 2573 := included witness ⟨37,by decide⟩ (h := 36) (by decide) (by decide +kernel) box221

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box222 : diskTest Ball.table (midIndex 2573 2585) (radIndex 48) false 4 59 24 91 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell222 : Span witness 2573 2585 := excluded witness (h := 48) (by decide) box222

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box223 : diskTest Ball.table (midIndex 2585 2596) (radIndex 44) false 5 59 24 91 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell223 : Span witness 2585 2596 := excluded witness (h := 44) (by decide) box223

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box224 : diskTest Ball.table (midIndex 2596 2605) (radIndex 36) true 3 59 24 91 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell224 : Span witness 2596 2605 := included witness ⟨38,by decide⟩ (h := 36) (by decide) (by decide +kernel) box224

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box225 : diskTest Ball.table (midIndex 2605 2616) (radIndex 44) false 4 59 24 91 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell225 : Span witness 2605 2616 := excluded witness (h := 44) (by decide) box225

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box226 : diskTest Ball.table (midIndex 2616 2628) (radIndex 48) false 2 59 24 91 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell226 : Span witness 2616 2628 := excluded witness (h := 48) (by decide) box226

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box227 : diskTest Ball.table (midIndex 2628 2640) (radIndex 48) false 2 59 24 91 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell227 : Span witness 2628 2640 := excluded witness (h := 48) (by decide) box227

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box228 : diskTest Ball.table (midIndex 2640 2652) (radIndex 48) false 2 59 24 91 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell228 : Span witness 2640 2652 := excluded witness (h := 48) (by decide) box228

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box229 : diskTest Ball.table (midIndex 2652 2663) (radIndex 44) false 2 59 24 91 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell229 : Span witness 2652 2663 := excluded witness (h := 44) (by decide) box229

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box230 : diskTest Ball.table (midIndex 2663 2673) (radIndex 40) false 4 59 24 91 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell230 : Span witness 2663 2673 := excluded witness (h := 40) (by decide) box230

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box231 : diskTest Ball.table (midIndex 2673 2682) (radIndex 36) true 3 59 24 91 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell231 : Span witness 2673 2682 := included witness ⟨39,by decide⟩ (h := 36) (by decide) (by decide +kernel) box231

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box232 : diskTest Ball.table (midIndex 2682 2694) (radIndex 48) false 4 59 24 91 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell232 : Span witness 2682 2694 := excluded witness (h := 48) (by decide) box232

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box233 : diskTest Ball.table (midIndex 2694 2706) (radIndex 48) false 4 59 24 91 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell233 : Span witness 2694 2706 := excluded witness (h := 48) (by decide) box233

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box234 : diskTest Ball.table (midIndex 2706 2715) (radIndex 36) true 3 59 24 91 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell234 : Span witness 2706 2715 := included witness ⟨40,by decide⟩ (h := 36) (by decide) (by decide +kernel) box234

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box235 : diskTest Ball.table (midIndex 2715 2725) (radIndex 40) false 5 59 24 91 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell235 : Span witness 2715 2725 := excluded witness (h := 40) (by decide) box235

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box236 : diskTest Ball.table (midIndex 2725 2737) (radIndex 48) false 3 59 24 91 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell236 : Span witness 2725 2737 := excluded witness (h := 48) (by decide) box236

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box237 : diskTest Ball.table (midIndex 2737 2749) (radIndex 48) false 3 59 24 91 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell237 : Span witness 2737 2749 := excluded witness (h := 48) (by decide) box237

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box238 : diskTest Ball.table (midIndex 2749 2761) (radIndex 48) false 3 59 24 91 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell238 : Span witness 2749 2761 := excluded witness (h := 48) (by decide) box238

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box239 : diskTest Ball.table (midIndex 2761 2770) (radIndex 40) true 4 59 24 91 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell239 : Span witness 2761 2770 := included witness ⟨41,by decide⟩ (h := 40) (by decide) (by decide +kernel) box239

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma group220 : Span witness 2555 2770 :=
  (Span.join (Span.join (Span.join (Span.join cell220 cell221) (Span.join cell222 (Span.join cell223 cell224))) (Span.join (Span.join cell225 cell226) (Span.join cell227 (Span.join cell228 cell229)))) (Span.join (Span.join (Span.join cell230 cell231) (Span.join cell232 (Span.join cell233 cell234))) (Span.join (Span.join cell235 cell236) (Span.join cell237 (Span.join cell238 cell239)))))
end SunFour.Accel

namespace SunFour.Accel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box240 : diskTest Ball.table (midIndex 2770 2779) (radIndex 36) true 4 59 24 91 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell240 : Span witness 2770 2779 := included witness ⟨41,by decide⟩ (h := 36) (by decide) (by decide +kernel) box240

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box241 : diskTest Ball.table (midIndex 2779 2791) (radIndex 48) false 3 59 24 91 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell241 : Span witness 2779 2791 := excluded witness (h := 48) (by decide) box241

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box242 : diskTest Ball.table (midIndex 2791 2801) (radIndex 40) false 4 59 24 91 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell242 : Span witness 2791 2801 := excluded witness (h := 40) (by decide) box242

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box243 : diskTest Ball.table (midIndex 2801 2810) (radIndex 36) true 3 59 24 91 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell243 : Span witness 2801 2810 := included witness ⟨42,by decide⟩ (h := 36) (by decide) (by decide +kernel) box243

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box244 : diskTest Ball.table (midIndex 2810 2821) (radIndex 44) false 4 59 24 91 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell244 : Span witness 2810 2821 := excluded witness (h := 44) (by decide) box244

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box245 : diskTest Ball.table (midIndex 2821 2833) (radIndex 48) false 2 59 24 91 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell245 : Span witness 2821 2833 := excluded witness (h := 48) (by decide) box245

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box246 : diskTest Ball.table (midIndex 2833 2845) (radIndex 48) false 2 59 24 91 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell246 : Span witness 2833 2845 := excluded witness (h := 48) (by decide) box246

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box247 : diskTest Ball.table (midIndex 2845 2857) (radIndex 48) false 2 59 24 91 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell247 : Span witness 2845 2857 := excluded witness (h := 48) (by decide) box247

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box248 : diskTest Ball.table (midIndex 2857 2868) (radIndex 44) false 3 59 24 91 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell248 : Span witness 2857 2868 := excluded witness (h := 44) (by decide) box248

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box249 : diskTest Ball.table (midIndex 2868 2878) (radIndex 40) true 5 59 24 91 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell249 : Span witness 2868 2878 := included witness ⟨43,by decide⟩ (h := 40) (by decide) (by decide +kernel) box249

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box250 : diskTest Ball.table (midIndex 2878 2890) (radIndex 48) false 5 67 22 101 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell250 : Span witness 2878 2890 := excluded witness (h := 48) (by decide) box250

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box251 : diskTest Ball.table (midIndex 2890 2902) (radIndex 48) false 3 67 22 101 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell251 : Span witness 2890 2902 := excluded witness (h := 48) (by decide) box251

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box252 : diskTest Ball.table (midIndex 2902 2914) (radIndex 48) false 3 67 22 101 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell252 : Span witness 2902 2914 := excluded witness (h := 48) (by decide) box252

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box253 : diskTest Ball.table (midIndex 2914 2923) (radIndex 38) true 4 67 22 101 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell253 : Span witness 2914 2923 := included witness ⟨44,by decide⟩ (h := 38) (by decide) (by decide +kernel) box253

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box254 : diskTest Ball.table (midIndex 2923 2930) (radIndex 28) true 3 67 22 101 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell254 : Span witness 2923 2930 := included witness ⟨44,by decide⟩ (h := 28) (by decide) (by decide +kernel) box254

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box255 : diskTest Ball.table (midIndex 2930 2942) (radIndex 48) false 4 67 22 101 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell255 : Span witness 2930 2942 := excluded witness (h := 48) (by decide) box255

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box256 : diskTest Ball.table (midIndex 2942 2950) (radIndex 32) false 4 67 22 101 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell256 : Span witness 2942 2950 := excluded witness (h := 32) (by decide) box256

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box257 : diskTest Ball.table (midIndex 2950 2959) (radIndex 36) true 3 67 22 101 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell257 : Span witness 2950 2959 := included witness ⟨45,by decide⟩ (h := 36) (by decide) (by decide +kernel) box257

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box258 : diskTest Ball.table (midIndex 2959 2971) (radIndex 48) false 4 67 22 101 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell258 : Span witness 2959 2971 := excluded witness (h := 48) (by decide) box258

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box259 : diskTest Ball.table (midIndex 2971 2983) (radIndex 48) false 3 67 22 101 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell259 : Span witness 2971 2983 := excluded witness (h := 48) (by decide) box259

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma group240 : Span witness 2770 2983 :=
  (Span.join (Span.join (Span.join (Span.join cell240 cell241) (Span.join cell242 (Span.join cell243 cell244))) (Span.join (Span.join cell245 cell246) (Span.join cell247 (Span.join cell248 cell249)))) (Span.join (Span.join (Span.join cell250 cell251) (Span.join cell252 (Span.join cell253 cell254))) (Span.join (Span.join cell255 cell256) (Span.join cell257 (Span.join cell258 cell259)))))
end SunFour.Accel

namespace SunFour.Accel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box260 : diskTest Ball.table (midIndex 2983 2995) (radIndex 48) false 2 67 22 101 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell260 : Span witness 2983 2995 := excluded witness (h := 48) (by decide) box260

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box261 : diskTest Ball.table (midIndex 2995 3007) (radIndex 48) false 3 67 22 101 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell261 : Span witness 2995 3007 := excluded witness (h := 48) (by decide) box261

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box262 : diskTest Ball.table (midIndex 3007 3017) (radIndex 40) true 5 67 22 101 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell262 : Span witness 3007 3017 := included witness ⟨46,by decide⟩ (h := 40) (by decide) (by decide +kernel) box262

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box263 : diskTest Ball.table (midIndex 3017 3027) (radIndex 40) false 4 67 22 101 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell263 : Span witness 3017 3027 := excluded witness (h := 40) (by decide) box263

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box264 : diskTest Ball.table (midIndex 3027 3039) (radIndex 48) false 3 67 22 101 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell264 : Span witness 3027 3039 := excluded witness (h := 48) (by decide) box264

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box265 : diskTest Ball.table (midIndex 3039 3051) (radIndex 48) false 2 67 22 101 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell265 : Span witness 3039 3051 := excluded witness (h := 48) (by decide) box265

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box266 : diskTest Ball.table (midIndex 3051 3063) (radIndex 48) false 3 67 22 101 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell266 : Span witness 3051 3063 := excluded witness (h := 48) (by decide) box266

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box267 : diskTest Ball.table (midIndex 3063 3072) (radIndex 36) false 3 67 22 101 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell267 : Span witness 3063 3072 := excluded witness (h := 36) (by decide) box267

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box268 : diskTest Ball.table (midIndex 3072 3081) (radIndex 36) true 4 69 29 101 (2^149) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell268 : Span witness 3072 3081 := included witness ⟨47,by decide⟩ (h := 36) (by decide) (by decide +kernel) box268

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box269 : diskTest Ball.table (midIndex 3081 3093) (radIndex 48) false 5 67 22 101 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell269 : Span witness 3081 3093 := excluded witness (h := 48) (by decide) box269

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box270 : diskTest Ball.table (midIndex 3093 3101) (radIndex 32) false 4 67 22 101 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell270 : Span witness 3093 3101 := excluded witness (h := 32) (by decide) box270

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box271 : diskTest Ball.table (midIndex 3101 3110) (radIndex 36) true 4 67 22 101 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell271 : Span witness 3101 3110 := included witness ⟨48,by decide⟩ (h := 36) (by decide) (by decide +kernel) box271

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box272 : diskTest Ball.table (midIndex 3110 3122) (radIndex 48) false 4 67 22 101 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell272 : Span witness 3110 3122 := excluded witness (h := 48) (by decide) box272

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box273 : diskTest Ball.table (midIndex 3122 3134) (radIndex 48) false 3 67 22 101 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell273 : Span witness 3122 3134 := excluded witness (h := 48) (by decide) box273

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box274 : diskTest Ball.table (midIndex 3134 3146) (radIndex 48) false 3 67 22 101 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell274 : Span witness 3134 3146 := excluded witness (h := 48) (by decide) box274

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box275 : diskTest Ball.table (midIndex 3146 3156) (radIndex 40) false 3 67 22 101 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell275 : Span witness 3146 3156 := excluded witness (h := 40) (by decide) box275

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box276 : diskTest Ball.table (midIndex 3156 3165) (radIndex 36) true 3 67 22 101 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell276 : Span witness 3156 3165 := included witness ⟨49,by decide⟩ (h := 36) (by decide) (by decide +kernel) box276

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box277 : diskTest Ball.table (midIndex 3165 3177) (radIndex 48) false 6 67 22 101 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell277 : Span witness 3165 3177 := excluded witness (h := 48) (by decide) box277

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box278 : diskTest Ball.table (midIndex 3177 3189) (radIndex 48) false 3 67 22 101 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell278 : Span witness 3177 3189 := excluded witness (h := 48) (by decide) box278

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma box279 : diskTest Ball.table (midIndex 3189 3200) (radIndex 44) false 4 67 22 101 (2^153) = true := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma cell279 : Span witness 3189 3200 := excluded witness (h := 44) (by decide) box279

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
lemma group260 : Span witness 2983 3200 :=
  (Span.join (Span.join (Span.join (Span.join cell260 cell261) (Span.join cell262 (Span.join cell263 cell264))) (Span.join (Span.join cell265 cell266) (Span.join cell267 (Span.join cell268 cell269)))) (Span.join (Span.join (Span.join cell270 cell271) (Span.join cell272 (Span.join cell273 cell274))) (Span.join (Span.join cell275 cell276) (Span.join cell277 (Span.join cell278 cell279)))))
end SunFour.Accel

namespace SunFour.Accel
lemma covered : Covers witness :=
  Span.full (Span.join (Span.join (Span.join group0 (Span.join group20 group40)) (Span.join (Span.join group60 group80) (Span.join group100 group120))) (Span.join (Span.join group140 (Span.join group160 group180)) (Span.join (Span.join group200 group220) (Span.join group240 group260))))
end SunFour.Accel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a401365.main) :=
  SunFour.Accel.witness_close SunFour.Accel.covered
