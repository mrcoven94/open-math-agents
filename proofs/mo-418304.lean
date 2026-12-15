import OMAStatements.S_mo_418304

open MeasureTheory Set TopologicalSpace Real
open scoped ENNReal NNReal
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {d : ℕ} {t a : ℝ}

/-- The spatial Gaussian, used only at strictly positive lag. -/
def gaussian (t : ℝ) (x : Space d) : ℝ :=
  (4 * π * t) ^ (-(d : ℝ) / 2) * exp (-(4 * t)⁻¹ * ‖x‖ ^ 2)

theorem gaussian_pos (ht : 0 < t) (x : Space d) : 0 < gaussian t x := by
  unfold gaussian
  positivity

theorem gaussian_le (ht : 0 < t) (x : Space d) :
    gaussian t x ≤ (4 * π * t) ^ (-(d : ℝ) / 2) := by
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  exact mul_nonpos_of_nonpos_of_nonneg (by simp only [neg_nonpos]; positivity) (sq_nonneg _)

theorem gaussian_measurable : Measurable (fun z : Space d × ℝ => gaussian z.2 z.1) := by
  unfold gaussian
  fun_prop

theorem gaussian_pow_mass (ht : 0 < t) (ha : 0 < a) :
    ∫ x : Space d, gaussian t x ^ a =
      a ^ (-(d : ℝ) / 2) * (4 * π * t) ^ ((1 - a) * (d : ℝ) / 2) := by
  have h : 0 < 4 * π * t := by positivity
  have hb : 0 < a * (4 * t)⁻¹ := by positivity
  have he (x : Space d) : gaussian t x ^ a =
      (4 * π * t) ^ (-(d : ℝ) / 2 * a) * exp (-(a * (4 * t)⁻¹) * ‖x‖ ^ 2) := by
    unfold gaussian
    rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_mul h.le, ← Real.exp_mul]
    congr 2
    ring
  simp_rw [he]
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  rw [show π / (a * (4 * t)⁻¹) = 4 * π * t / a by field_simp]
  simp only [Space, finrank_euclideanSpace_fin]
  rw [Real.div_rpow h.le ha.le, neg_div, Real.rpow_neg ha.le, div_eq_mul_inv ((4 * π * t) ^ ((d : ℝ) / 2))]
  rw [← mul_assoc, ← Real.rpow_add h, mul_comm _ (a ^ _ : ℝ)⁻¹]
  congr 2
  ring

theorem gaussian_mass (ht : 0 < t) : ∫ x : Space d, gaussian t x = 1 := by
  simpa using gaussian_pow_mass (d := d) ht (a := 1) one_pos

theorem gaussian_pow_integrable (ht : 0 < t) (ha : 0 < a) :
    Integrable (fun x : Space d => gaussian t x ^ a) := by
  apply Integrable.of_integral_ne_zero
  rw [gaussian_pow_mass ht ha]
  positivity

theorem gaussian_integrable (ht : 0 < t) : Integrable (gaussian t : Space d → ℝ) := by
  simpa using gaussian_pow_integrable (d := d) ht (a := 1) one_pos

end Heat418304
end


open MeasureTheory Set Real
open scoped ENNReal
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {d : ℕ} {R a b : ℝ}

theorem time_near (hR : 0 ≤ R) (hb : -1 < b) :
    ∫⁻ t in Ioc 0 R, ENNReal.ofReal (t ^ b) = ENNReal.ofReal (R ^ (b + 1) / (b + 1)) := by
  have hi : IntegrableOn (fun t : ℝ => t ^ b) (Ioc 0 R) :=
    (intervalIntegral.intervalIntegrable_rpow' hb).1
  rw [← ofReal_integral_eq_lintegral_ofReal hi, ← intervalIntegral.integral_of_le hR,
    integral_rpow (Or.inl hb), Real.zero_rpow (by linarith : b + 1 ≠ 0), sub_zero]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact Real.rpow_nonneg ht.1.le _

theorem time_far (hR : 0 < R) (hb : b < -1) :
    ∫⁻ t in Ioi R, ENNReal.ofReal (t ^ b) = ENNReal.ofReal (-R ^ (b + 1) / (b + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hb hR),
    integral_Ioi_rpow_of_lt hb hR]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact Real.rpow_nonneg (hR.trans ht).le _

def decay (d : ℕ) (a : ℝ) := (1 - a) * (d : ℝ) / 2

def coeff (d : ℕ) (a : ℝ) : ℝ :=
  a ^ (-(d : ℝ) / 2) * (4 * π) ^ decay d a

theorem coeff_pos (d : ℕ) (ha : 0 < a) : 0 < coeff d a := by
  unfold coeff
  positivity

theorem gaussian_moment {t : ℝ} (ht : 0 < t) (ha : 0 < a) :
    (∫⁻ x : Space d, ENNReal.ofReal (gaussian t x) ^ a) =
      ENNReal.ofReal (coeff d a) * ENNReal.ofReal (t ^ decay d a) := by
  simp_rw [ENNReal.ofReal_rpow_of_pos (gaussian_pos ht _)]
  rw [← ofReal_integral_eq_lintegral_ofReal (gaussian_pow_integrable ht ha),
    gaussian_pow_mass ht ha, ← ENNReal.ofReal_mul (coeff_pos d ha).le]
  · unfold coeff decay
    rw [Real.mul_rpow (by positivity : 0 ≤ 4 * π) ht.le, mul_assoc]
  · exact Filter.Eventually.of_forall fun x => Real.rpow_nonneg (gaussian_pos ht x).le _

/-- Restrict the kernel to a set of time lags. -/
def kernel (s : Set ℝ) (z : Space d × ℝ) : ℝ≥0∞ :=
  s.indicator (fun t => ENNReal.ofReal (gaussian t z.1)) z.2

theorem kernel_measurable {s : Set ℝ} (hs : MeasurableSet s) :
    Measurable (kernel s : Space d × ℝ → ℝ≥0∞) := by
  have h : (kernel s : Space d × ℝ → ℝ≥0∞) =
      (Prod.snd ⁻¹' s).indicator (fun z => ENNReal.ofReal (gaussian z.2 z.1)) := by
    ext z
    simp [kernel, indicator, preimage]
  rw [h]
  exact gaussian_measurable.ennreal_ofReal.indicator (measurable_snd hs)

theorem kernel_moment {s : Set ℝ} (hs : MeasurableSet s) (hp : s ⊆ Ioi 0) (ha : 0 < a) :
    (∫⁻ z : Space d × ℝ, kernel s z ^ a) =
      ENNReal.ofReal (coeff d a) * ∫⁻ t in s, ENNReal.ofReal (t ^ decay d a) := by
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ ((kernel_measurable hs).pow_const a).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hs]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ s
  · simp only [kernel, indicator_of_mem ht]
    exact gaussian_moment (hp ht) ha
  · simp [kernel, indicator_of_notMem ht, ENNReal.zero_rpow_of_pos ha]

end Heat418304
end


open MeasureTheory Set Real
open scoped ENNReal
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {d : ℕ} {R a : ℝ}

theorem near_moment (hR : 0 ≤ R) (ha : 0 < a) (hb : -1 < decay d a) :
    (∫⁻ z : Space d × ℝ, kernel (Ioc 0 R) z ^ a) =
      ENNReal.ofReal (coeff d a) *
        ENNReal.ofReal (R ^ (decay d a + 1) / (decay d a + 1)) := by
  rw [kernel_moment measurableSet_Ioc (fun _ h => h.1) ha, time_near hR hb]

theorem far_moment (hR : 0 < R) (ha : 0 < a) (hb : decay d a < -1) :
    (∫⁻ z : Space d × ℝ, kernel (Ioi R) z ^ a) =
      ENNReal.ofReal (coeff d a) *
        ENNReal.ofReal (-R ^ (decay d a + 1) / (decay d a + 1)) := by
  rw [kernel_moment measurableSet_Ioi (fun _ h => hR.trans h) ha, time_far hR hb]

theorem near_mass (d : ℕ) (hR : 0 ≤ R) :
    (∫⁻ z : Space d × ℝ, kernel (Ioc 0 R) z) = ENNReal.ofReal R := by
  simpa [coeff, decay] using near_moment (d := d) hR one_pos (by simp [decay])

theorem kernel_split (hR : 0 < R) (z : Space d × ℝ) :
    kernel (Ioi 0) z = kernel (Ioc 0 R) z + kernel (Ioi R) z := by
  by_cases h : 0 < z.2
  · rcases le_or_gt z.2 R with hr | hr
    · simp [kernel, h, hr, not_lt.mpr hr]
    · simp [kernel, h, hr, not_le.mpr hr]
  · simp [kernel, h, not_lt.mpr ((not_lt.mp h).trans hR.le)]

theorem lag_integral (K : Space d × ℝ → ℝ≥0∞) (z : Space d × ℝ) :
    (∫⁻ w, K (z - w)) = ∫⁻ w, K w := by
  let _ : Measure.IsNegInvariant ((volume : Measure (Space d)).prod (volume : Measure ℝ)) :=
    ⟨((Measure.measurePreserving_neg (volume : Measure (Space d))).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))).map_eq⟩
  rw [Measure.volume_eq_prod, lintegral_sub_left_eq_self]

theorem forcing_row (hR : 0 ≤ R) (z : Space d × ℝ) :
    (∫⁻ w, kernel (Ioc 0 R) (z - w)) = ENNReal.ofReal R := by
  rw [lag_integral, near_mass d hR]

theorem forcing_column (hR : 0 ≤ R) (w : Space d × ℝ) :
    (∫⁻ z, kernel (Ioc 0 R) (z - w)) = ENNReal.ofReal R := by
  rw [Measure.volume_eq_prod, lintegral_sub_right_eq_self, ← Measure.volume_eq_prod, near_mass d hR]

theorem initial_column (hR : 0 ≤ R) (x : Space d) :
    (∫⁻ z : Space d × ℝ, kernel (Ioc 0 R) (z - (x, 0))) = ENNReal.ofReal R :=
  forcing_column hR (x, 0)

theorem initial_row (s : Set ℝ) (hp : s ⊆ Ioi 0) (z : Space d × ℝ) :
    (∫⁻ x, kernel s (z - (x, 0))) ≤ 1 := by
  by_cases ht : z.2 ∈ s
  · simp only [kernel, Prod.fst_sub, Prod.snd_sub, sub_zero, indicator_of_mem ht]
    rw [lintegral_sub_left_eq_self (fun y => ENNReal.ofReal (gaussian z.2 y)),
      ← ofReal_integral_eq_lintegral_ofReal (gaussian_integrable (hp ht))
        (Filter.Eventually.of_forall fun x => (gaussian_pos (hp ht) x).le),
      gaussian_mass (hp ht), ENNReal.ofReal_one]
  · simp [kernel, ht]

end Heat418304
end


open MeasureTheory Set Real
open scoped ENNReal

noncomputable section
namespace Heat418304

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {g : X → ℝ} {h : Y → ℝ}
  {p s k δ β : ℝ}

/-- Apply layer cake with the input itself as density. -/
theorem weighted_layer (μ : Measure X) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hδ : 0 < δ) (hk : 0 < k) (hs : s = 1 + δ * k) :
    ENNReal.ofReal k * (∫⁻ t in Ioi (0 : ℝ),
      (∫⁻ x in {x | t ≤ g x ^ δ}, ENNReal.ofReal (g x) ∂μ) *
        ENNReal.ofReal (t ^ (k - 1))) =
      ∫⁻ x, ENNReal.ofReal (g x ^ s) ∂μ := by
  have hm : Measurable (fun x => g x ^ δ) := hg.pow_const δ
  have hc := lintegral_rpow_eq_lintegral_meas_le_mul
    (μ.withDensity (fun x => ENNReal.ofReal (g x)))
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hg0 x) δ)
    hm.aemeasurable hk
  simp_rw [withDensity_apply _ (measurableSet_le measurable_const hm)] at hc
  rw [← hc, lintegral_withDensity_eq_lintegral_mul μ hg.ennreal_ofReal
    (hm.pow_const k).ennreal_ofReal]
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (hg0 x), hs, Real.rpow_add_of_nonneg (hg0 x) zero_le_one
    (mul_nonneg hδ.le hk.le), Real.rpow_one, Real.rpow_mul (hg0 x)]

/-- A time cutoff of size t^(-β) and a data cutoff of size t^(1/δ)
give a strong space-time estimate from the distribution function. -/
theorem strong_of_distribution (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hh : AEMeasurable h ν) (hh0 : 0 ≤ᵐ[ν] h)
    (hp : 0 < p) (hδ : 0 < δ) (hk : 0 < k)
    (hpk : k = p - 1 - β) (hs : s = 1 + δ * k)
    (hd : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal t * ν {y | t ≤ h y} ≤ ENNReal.ofReal (t ^ (-β)) *
        (∫⁻ x in {x | t ≤ g x ^ δ}, ENNReal.ofReal (g x) ∂μ)) :
    ENNReal.ofReal k * (∫⁻ y, ENNReal.ofReal (h y ^ p) ∂ν) ≤
      ENNReal.ofReal p * ∫⁻ x, ENNReal.ofReal (g x ^ s) ∂μ := by
  rw [lintegral_rpow_eq_lintegral_meas_le_mul ν hh0 hh hp, mul_left_comm,
    ← weighted_layer μ hg hg0 hδ hk hs]
  refine mul_le_mul_right (mul_le_mul_right (lintegral_mono_ae ?_) _) _
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  have hmul := mul_le_mul_left (hd t ht) (ENNReal.ofReal (t ^ (p - 2)))
  rw [mul_comm (ENNReal.ofReal t), mul_comm (ENNReal.ofReal (t ^ (-β))),
    mul_assoc, mul_assoc, ← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_mul
      (Real.rpow_nonneg ht.le (-β)), ← Real.rpow_add ht, show -β + (p - 2) = k - 1 by linarith,
      show t * t ^ (p - 2) = t ^ (p - 1) by
        rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add ht, Real.rpow_one]] at hmul
  exact hmul

end Heat418304
end


open MeasureTheory Set Real
open scoped ENNReal

noncomputable section
namespace Heat418304

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {g : X → ℝ} {h : Y → ℝ}
  {t δ β : ℝ}

/-- A positive integral operator. -/
def potential (μ : Measure X) (K : Y → X → ℝ≥0∞) (g : X → ℝ) (y : Y) :=
  ∫⁻ x, K y x * ENNReal.ofReal (g x) ∂μ

theorem potential_measurable [SFinite μ] {K : Y → X → ℝ≥0∞}
    (hK : Measurable (Function.uncurry K)) (hg : Measurable g) :
    Measurable (potential μ K g) :=
  Measurable.lintegral_prod_right (hK.mul (hg.ennreal_ofReal.comp measurable_snd))

theorem potential_column [SFinite μ] [SFinite ν] {K : Y → X → ℝ≥0∞}
    (hK : Measurable (Function.uncurry K)) (hg : Measurable g) {R : ℝ≥0∞}
    (hc : ∀ x, (∫⁻ y, K y x ∂ν) ≤ R) (hR : R ≠ ⊤) :
    (∫⁻ y, potential μ K g y ∂ν) ≤ R * ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
  unfold potential
  rw [lintegral_lintegral_swap, ← lintegral_const_mul' _ _ hR]
  · apply lintegral_mono
    intro x
    dsimp only
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_left (hc x) _
  · exact (hK.mul (hg.ennreal_ofReal.comp measurable_snd)).aemeasurable

theorem potential_row {K : Y → X → ℝ≥0∞}
    (hK : Measurable (Function.uncurry K)) (y : Y)
    (hrow : (∫⁻ x, K y x ∂μ) ≤ ENNReal.ofReal (t ^ (1 - δ⁻¹)))
    (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (ht : 0 < t) (hδ : 0 < δ) :
    potential μ K g y ≤ ENNReal.ofReal t +
      potential (μ.restrict {x | t ≤ g x ^ δ}) K g y := by
  let S := {x | t ≤ g x ^ δ}
  have hm : MeasurableSet S := measurableSet_le measurable_const (hg.pow_const δ)
  have hmK : Measurable (K y) := hK.comp (measurable_const.prodMk measurable_id)
  unfold potential
  rw [← lintegral_indicator hm]
  calc
    _ ≤ ∫⁻ x, K y x * ENNReal.ofReal (t ^ δ⁻¹) +
        S.indicator (fun w => K y w * ENNReal.ofReal (g w)) x ∂μ := by
      apply lintegral_mono
      intro x
      dsimp only
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        exact le_add_self
      · rw [indicator_of_notMem hx, add_zero]
        refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
        exact (Real.le_rpow_inv_iff_of_pos (hg0 x) ht.le hδ).mpr (le_of_not_ge hx)
    _ ≤ _ := by
      rw [lintegral_add_left (hmK.mul_const (ENNReal.ofReal (t ^ δ⁻¹))),
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      refine add_le_add_left ?_ _
      refine (mul_le_mul_left hrow _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add ht, sub_add_cancel,
        Real.rpow_one]

theorem distribution_of_split [SFinite μ] [SFinite ν]
    (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (ht : 0 < t) (hδ : 0 < δ)
    {K : Y → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
    (hrow : ∀ y, (∫⁻ x, K y x ∂μ) ≤ ENNReal.ofReal (t ^ (1 - δ⁻¹)))
    (hcol : ∀ x, (∫⁻ y, K y x ∂ν) ≤ ENNReal.ofReal (t ^ (-β)))
    (hlarge : ∀ y, t ≤ h y → ENNReal.ofReal t + ENNReal.ofReal t ≤ potential μ K g y) :
    ENNReal.ofReal t * ν {y | t ≤ h y} ≤ ENNReal.ofReal (t ^ (-β)) *
      (∫⁻ x in {x | t ≤ g x ^ δ}, ENNReal.ofReal (g x) ∂μ) := by
  let ρ := μ.restrict {x | t ≤ g x ^ δ}
  refine le_trans ?_ (potential_column (μ := ρ) hK hg hcol ENNReal.ofReal_ne_top)
  refine le_trans ?_ (mul_meas_ge_le_lintegral (potential_measurable hK hg) (ENNReal.ofReal t))
  apply mul_le_mul_right
  apply measure_mono
  intro y hy
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp
    ((hlarge y hy).trans (potential_row hK y (hrow y) hg hg0 ht hδ))

end Heat418304
end


open MeasureTheory Set Real
open scoped ENNReal

noncomputable section
namespace Heat418304

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {g : X → ℝ} {h : Y → ℝ}
  {t a s A p δ β k : ℝ}

omit [MeasurableSpace Y] in
theorem potential_holder (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hs : 0 < s) (ha : 0 < a) (has : a.HolderConjugate s)
    (hn : (∫⁻ x, ENNReal.ofReal (g x ^ s) ∂μ) ≤ 1)
    {K : Y → X → ℝ≥0∞} {y : Y} (hm : Measurable (K y))
    (hA : 0 < A) (ht : 0 < t)
    (hb : (∫⁻ x, K y x ^ a ∂μ) ≤ ENNReal.ofReal A * ENNReal.ofReal (t ^ a)) :
    potential μ K g y ≤ ENNReal.ofReal (A ^ (1 / a) * t) := by
  have h1 : (∫⁻ x, ENNReal.ofReal (g x) ^ s ∂μ) ≤ 1 := by
    simp_rw [ENNReal.ofReal_rpow_of_nonneg (hg0 _) hs.le]
    exact hn
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ has hm.aemeasurable
    hg.ennreal_ofReal.aemeasurable).trans ?_
  refine (mul_le_mul' (ENNReal.rpow_le_rpow hb (by positivity : 0 ≤ 1 / a))
    (ENNReal.rpow_le_rpow h1 (by positivity : 0 ≤ 1 / s))).trans ?_
  rw [ENNReal.one_rpow, mul_one, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_pos hA, ENNReal.ofReal_rpow_of_pos (by positivity : 0 < t ^ a),
    ← Real.rpow_mul ht.le, mul_one_div_cancel ha.ne', Real.rpow_one,
    ENNReal.ofReal_mul (by positivity)]

omit [MeasurableSpace Y] in
theorem potential_add {K L : Y → X → ℝ≥0∞} (g : X → ℝ) (hg : Measurable g)
    (y : Y) (hm : Measurable (K y)) :
    potential μ (fun z x => K z x + L z x) g y =
      potential μ K g y + potential μ L g y := by
  unfold potential
  simp only [add_mul]
  exact lintegral_add_left (hm.mul hg.ennreal_ofReal) _

/-- A short-lag mass estimate in both variables and a long-lag moment estimate
imply the normalized strong estimate. -/
theorem strong_kernel [SFinite μ] [SFinite ν]
    (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hh : AEMeasurable h ν) (hh0 : 0 ≤ᵐ[ν] h)
    (hp : 0 < p) (hδ : 0 < δ) (hk : 0 < k)
    (hpk : k = p - 1 - β) (hs : s = 1 + δ * k)
    (ha : 0 < a) (has : a.HolderConjugate s) (hA : 0 < A)
    (hn : (∫⁻ x, ENNReal.ofReal (g x ^ s) ∂μ) ≤ 1)
    (K : Y → X → ℝ≥0∞)
    (hdom : ∀ y, ENNReal.ofReal ((2 + A ^ (1 / a)) * h y) ≤ potential μ K g y)
    (hsplit : ∀ t : ℝ, 0 < t → ∃ N F : Y → X → ℝ≥0∞,
      Measurable (Function.uncurry N) ∧ (∀ y, Measurable (F y)) ∧
      (∀ y x, K y x = N y x + F y x) ∧
      (∀ y, (∫⁻ x, N y x ∂μ) ≤ ENNReal.ofReal (t ^ (1 - δ⁻¹))) ∧
      (∀ x, (∫⁻ y, N y x ∂ν) ≤ ENNReal.ofReal (t ^ (-β))) ∧
      (∀ y, (∫⁻ x, F y x ^ a ∂μ) ≤ ENNReal.ofReal A * ENNReal.ofReal (t ^ a))) :
    ENNReal.ofReal k * (∫⁻ y, ENNReal.ofReal (h y ^ p) ∂ν) ≤
      ENNReal.ofReal p * ∫⁻ x, ENNReal.ofReal (g x ^ s) ∂μ := by
  refine strong_of_distribution hg hg0 hh hh0 hp hδ hk hpk hs ?_
  intro t ht
  obtain ⟨N, F, hN, hF, he, hr, hc, hb⟩ := hsplit t ht
  refine distribution_of_split hg hg0 ht hδ hN hr hc ?_
  intro y hy
  have hs0 : 0 < s := by rw [hs]; positivity
  have hf := potential_holder hg hg0 hs0 ha has hn (hF y) hA ht (hb y)
  have hn' : Measurable (N y) := hN.comp (measurable_const.prodMk measurable_id)
  have hd := hdom y
  rw [show K = fun z x => N z x + F z x from funext fun z => funext (he z),
    potential_add g hg y hn'] at hd
  apply (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r := A ^ (1 / a) * t))).mp
  refine le_trans ?_ (hd.trans (add_le_add_right hf _))
  rw [← ENNReal.ofReal_add ht.le ht.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [show t + t + A ^ (1 / a) * t = (2 + A ^ (1 / a)) * t by ring]
  exact mul_le_mul_of_nonneg_left hy (by positivity)

end Heat418304
end

open MeasureTheory Set Real
open scoped ENNReal

noncomputable section
namespace Heat418304

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {g : X → ℝ} {K : Y → X → ℝ≥0∞}
  {p s k B : ℝ}

/-- The finite real representative of a potential wherever the integral is finite. -/
def value (μ : Measure X) (K : Y → X → ℝ≥0∞) (g : X → ℝ) (y : Y) : ℝ :=
  (potential μ K g y).toReal

omit [MeasurableSpace Y] in
theorem value_scale {c : ℝ} (hc : 0 ≤ c) :
    value μ K (c • g) = c • value μ K g := by
  funext y
  simp only [value, potential, Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul hc]
  simp_rw [mul_left_comm (K y _) (ENNReal.ofReal c)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]

theorem norm_power (μ : Measure X) (hg0 : ∀ x, 0 ≤ g x) (hs : 0 < s) :
    (eLpNorm g (ENNReal.ofReal s) μ) ^ s = ∫⁻ x, ENNReal.ofReal (g x ^ s) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hs) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hs.le, one_div, ENNReal.rpow_inv_rpow hs.ne']
  simp_rw [Real.enorm_eq_ofReal (hg0 _), ENNReal.ofReal_rpow_of_nonneg (hg0 _) hs.le]

/-- Rescale input data of finite norm to the unit sphere. -/
theorem unnormalize {C : ℝ≥0∞} (hs : 0 < s)
    (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hn : MemLp g (ENNReal.ofReal s) μ)
    (hu : ∀ f : X → ℝ, Measurable f → (∀ x, 0 ≤ f x) →
      (∫⁻ x, ENNReal.ofReal (f x ^ s) ∂μ) ≤ 1 →
        eLpNorm (value μ K f) (ENNReal.ofReal p) ν ≤ C) :
    eLpNorm (value μ K g) (ENNReal.ofReal p) ν ≤ C * eLpNorm g (ENNReal.ofReal s) μ := by
  let N := eLpNorm g (ENNReal.ofReal s) μ
  by_cases hN : N = 0
  · have hz := (eLpNorm_eq_zero_iff hn.1 (ENNReal.ofReal_ne_zero_iff.mpr hs)).mp hN
    have he : value μ K g = 0 := by
      funext y
      have hi : potential μ K g y = 0 := by
        unfold potential
        rw [← lintegral_zero (μ := μ)]
        apply lintegral_congr_ae
        filter_upwards [hz] with x hx
        simp [hx]
      simp [value, hi]
    simp [he]
  have ht : N ≠ ⊤ := hn.eLpNorm_ne_top
  have hpos := ENNReal.toReal_pos hN ht
  let c := N.toReal⁻¹
  have hc : 0 < c := inv_pos.mpr hpos
  have hcn : ‖c‖ₑ = N⁻¹ := by
    rw [Real.enorm_eq_ofReal hc.le, ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_toReal ht]
  have hf : ∀ x, 0 ≤ (c • g) x := fun x => mul_nonneg hc.le (hg0 x)
  have hu' := hu (c • g) (measurable_const.mul hg) hf (by
    rw [← norm_power μ hf hs, eLpNorm_const_smul, hcn,
      ENNReal.inv_mul_cancel hN ht, ENNReal.one_rpow])
  rw [value_scale hc.le, eLpNorm_const_smul, hcn] at hu'
  have he := mul_le_mul_right hu' N
  rwa [← mul_assoc, ENNReal.mul_inv_cancel hN ht, one_mul, mul_comm N] at he

def strongConst (B p k : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal B * (ENNReal.ofReal p / ENNReal.ofReal k) ^ (1 / p)

theorem norm_of_layer {h : Y → ℝ} (hh : ∀ y, 0 ≤ h y)
    (hp : 0 < p) (hk : 0 < k) (hB : 0 < B)
    (hl : ENNReal.ofReal k * (∫⁻ y, ENNReal.ofReal (((B⁻¹ • h) y) ^ p) ∂ν) ≤
      ENNReal.ofReal p) :
    eLpNorm h (ENNReal.ofReal p) ν ≤ strongConst B p k := by
  have hb := ENNReal.ofReal_ne_zero_iff.mpr hB
  have hi : ∀ y, 0 ≤ (B⁻¹ • h) y := fun y => mul_nonneg (by positivity) (hh y)
  rw [← norm_power ν hi hp, mul_comm] at hl
  have he := (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hk))
    (Or.inl ENNReal.ofReal_ne_top)).mpr hl
  have hm := ENNReal.rpow_le_rpow he (by positivity : 0 ≤ 1 / p)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one, eLpNorm_const_smul,
    Real.enorm_eq_ofReal (by positivity), ENNReal.ofReal_inv_of_pos hB] at hm
  have he' := mul_le_mul_right hm (ENNReal.ofReal B)
  rwa [← mul_assoc, ENNReal.mul_inv_cancel hb ENNReal.ofReal_ne_top, one_mul] at he'

end Heat418304
end


open MeasureTheory Set Real
open scoped ENNReal
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {d : ℕ} {t a β : ℝ}

/-- Moment coefficient for the long-time forcing kernel. -/
def tailCoeff (d : ℕ) (a : ℝ) := coeff d a / (-(decay d a + 1))

theorem tailCoeff_pos (ha : 0 < a) (hb : decay d a < -1) : 0 < tailCoeff d a :=
  div_pos (coeff_pos d ha) (by linarith)

theorem forcing_far (ht : 0 < t) (ha : 0 < a) (hb : decay d a < -1)
    (he : -β * (decay d a + 1) = a) (z : Space d × ℝ) :
    (∫⁻ w, kernel (Ioi (t ^ (-β))) (z - w) ^ a) ≤
      ENNReal.ofReal (tailCoeff d a) * ENNReal.ofReal (t ^ a) := by
  rw [lag_integral (fun w => kernel (Ioi (t ^ (-β))) w ^ a),
    far_moment (by positivity) ha hb, ← Real.rpow_mul ht.le, he,
    ← ENNReal.ofReal_mul (coeff_pos d ha).le, ← ENNReal.ofReal_mul (tailCoeff_pos ha hb).le]
  apply le_of_eq
  congr 1
  unfold tailCoeff
  rw [div_neg, neg_div]
  ring

theorem initial_far (ht : 0 < t) (ha : 0 < a) (hb : decay d a < 0)
    (he : -β * decay d a = a) (z : Space d × ℝ) :
    (∫⁻ x, kernel (Ioi (t ^ (-β))) (z - (x, 0)) ^ a) ≤
      ENNReal.ofReal (coeff d a) * ENNReal.ofReal (t ^ a) := by
  have hR : 0 < t ^ (-β) := by positivity
  by_cases hz : t ^ (-β) < z.2
  · have hz0 := hR.trans hz
    simp only [kernel, Prod.fst_sub, Prod.snd_sub, sub_zero, indicator_of_mem
      (show z.2 ∈ Ioi (t ^ (-β)) from hz)]
    rw [lintegral_sub_left_eq_self (fun y => ENNReal.ofReal (gaussian z.2 y) ^ a),
      gaussian_moment hz0 ha]
    apply mul_le_mul_right
    apply ENNReal.ofReal_le_ofReal
    have h := Real.rpow_le_rpow_of_nonpos hR hz.le hb.le
    rwa [← Real.rpow_mul ht.le, he] at h
  · simp [kernel, hz, ENNReal.zero_rpow_of_pos ha]

theorem initial_measurable {s : Set ℝ} (hs : MeasurableSet s) :
    Measurable (Function.uncurry (fun (z : Space d × ℝ) (x : Space d) =>
      kernel s (z - (x, 0)))) :=
  (kernel_measurable hs).comp (measurable_fst.sub (measurable_snd.prodMk measurable_const))

theorem forcing_measurable {s : Set ℝ} (hs : MeasurableSet s) :
    Measurable (Function.uncurry (fun (z w : Space d × ℝ) => kernel s (z - w))) :=
  (kernel_measurable hs).comp (measurable_fst.sub measurable_snd)

end Heat418304
end


open MeasureTheory Set Real
open scoped ENNReal
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {d : ℕ} {p s : ℝ} {h : Space d × ℝ → ℝ}

/-- The two positive whole-space heat potentials. -/
def initial (g : Space d → ℝ) : Space d × ℝ → ℝ≥0∞ :=
  potential volume (fun z x => kernel (Ioi 0) (z - (x, 0))) g

def forcing (g : Space d × ℝ → ℝ) : Space d × ℝ → ℝ≥0∞ :=
  potential volume (fun z w => kernel (Ioi 0) (z - w)) g

theorem initial_critical (hd : 1 ≤ d) (hs : 1 < s) (hp : 0 < p)
    (he : d * p = (d + 2 : ℝ) * s)
    {g : Space d → ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hh : AEMeasurable h volume) (hh0 : 0 ≤ᵐ[volume] h)
    (hn : (∫⁻ x, ENNReal.ofReal (g x ^ s)) ≤ 1)
    (hdom : ∀ y, ENNReal.ofReal ((2 + coeff d s.conjExponent ^ (1 / s.conjExponent)) *
      h y) ≤ initial g y) :
    ENNReal.ofReal (s - 1) * (∫⁻ y, ENNReal.ofReal (h y ^ p)) ≤
      ENNReal.ofReal p * ∫⁻ x, ENNReal.ofReal (g x ^ s) := by
  have hs0 : 0 < s := by linarith
  have h1 : 0 < s - 1 := by linarith
  have ha : 0 < s.conjExponent := div_pos hs0 h1
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast Nat.lt_of_succ_le hd
  have hb : decay d s.conjExponent < 0 := by
    have hl : 1 < s.conjExponent := (one_lt_div h1).mpr (by linarith)
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hd0) (by norm_num)
  have he' : -(p - s) * decay d s.conjExponent = s.conjExponent := by
    unfold decay Real.conjExponent
    field_simp
    nlinarith
  refine strong_kernel hg hg0 hh hh0 hp one_pos h1 (β := p - s) (by ring) (by ring)
    ha (Real.HolderConjugate.conjExponent hs).symm (coeff_pos d ha) hn _ hdom ?_
  intro t ht
  let R := t ^ (-(p - s))
  have hR : 0 < R := by unfold R; positivity
  refine ⟨fun z x => kernel (Ioc 0 R) (z - (x, 0)),
    fun z x => kernel (Ioi R) (z - (x, 0)), initial_measurable measurableSet_Ioc,
    fun z => (initial_measurable measurableSet_Ioi).comp (measurable_const.prodMk measurable_id),
    fun z x => kernel_split hR _, ?_, fun x => (initial_column hR.le x).le,
    initial_far ht ha hb he'⟩
  intro z
  simpa using initial_row (Ioc 0 R) (fun _ h => h.1) z

theorem forcing_critical (hs : 1 < s) (hp : 0 < p)
    (he : p * (d + 2 - 2 * s : ℝ) = s * (d + 2 : ℝ))
    {g : Space d × ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hh : AEMeasurable h volume) (hh0 : 0 ≤ᵐ[volume] h)
    (hn : (∫⁻ x, ENNReal.ofReal (g x ^ s)) ≤ 1)
    (hdom : ∀ y, ENNReal.ofReal ((2 + tailCoeff d s.conjExponent ^ (1 / s.conjExponent)) *
      h y) ≤ forcing g y) :
    ENNReal.ofReal (p - p / s) * (∫⁻ y, ENNReal.ofReal (h y ^ p)) ≤
      ENNReal.ofReal p * ∫⁻ x, ENNReal.ofReal (g x ^ s) := by
  have hs0 : 0 < s := by linarith
  have h1 : 0 < s - 1 := by linarith
  have ha : 0 < s.conjExponent := div_pos hs0 h1
  have hsub : 0 < (d : ℝ) + 2 - 2 * s := by
    apply pos_of_mul_pos_right _ hp.le
    rw [he]
    positivity
  have hb : decay d s.conjExponent < -1 := by
    unfold decay Real.conjExponent
    field_simp
    linarith
  have he' : -(p / s - 1) * (decay d s.conjExponent + 1) = s.conjExponent := by
    unfold decay Real.conjExponent
    field_simp
    linarith
  have hk : 0 < p - p / s := sub_pos.mpr (div_lt_self hp hs)
  refine strong_kernel hg hg0 hh hh0 hp (div_pos hs0 hp) hk (β := p / s - 1) (by ring)
    (by field_simp; ring) ha (Real.HolderConjugate.conjExponent hs).symm (tailCoeff_pos ha hb)
    hn _ hdom ?_
  intro t ht
  let R := t ^ (-(p / s - 1))
  have hR : 0 < R := by unfold R; positivity
  refine ⟨fun z w => kernel (Ioc 0 R) (z - w), fun z w => kernel (Ioi R) (z - w),
    forcing_measurable measurableSet_Ioc,
    fun z => (forcing_measurable measurableSet_Ioi).comp (measurable_const.prodMk measurable_id),
    fun z w => kernel_split hR _, ?_, fun w => (forcing_column hR.le w).le,
    forcing_far ht ha hb he'⟩
  intro z
  rw [forcing_row hR.le, inv_div, ← neg_sub]

end Heat418304
end


open MeasureTheory Set Real
open scoped ENNReal
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {g : X → ℝ} {K : Y → X → ℝ≥0∞}
  {p s k B : ℝ} {d : ℕ}

theorem strongConst_finite (hp : 0 < p) (hk : 0 < k) (B : ℝ) : strongConst B p k ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.div_ne_top ENNReal.ofReal_ne_top (ENNReal.ofReal_ne_zero_iff.mpr hk)))

theorem bound_of_normalized [SFinite μ] (hp : 0 < p) (hs : 0 < s) (hk : 0 < k) (hB : 0 < B)
    (hK : Measurable (Function.uncurry K))
    (hu : ∀ (f : X → ℝ) (h : Y → ℝ), Measurable f → (∀ x, 0 ≤ f x) →
      AEMeasurable h ν → 0 ≤ᵐ[ν] h → (∫⁻ x, ENNReal.ofReal (f x ^ s) ∂μ) ≤ 1 →
      (∀ y, ENNReal.ofReal (B * h y) ≤ potential μ K f y) →
      ENNReal.ofReal k * (∫⁻ y, ENNReal.ofReal (h y ^ p) ∂ν) ≤
        ENNReal.ofReal p * ∫⁻ x, ENNReal.ofReal (f x ^ s) ∂μ)
    (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hn : MemLp g (ENNReal.ofReal s) μ) :
    eLpNorm (value μ K g) (ENNReal.ofReal p) ν ≤
      strongConst B p k * eLpNorm g (ENNReal.ofReal s) μ := by
  apply unnormalize hs hg hg0 hn
  intro f hf hf0 hfn
  have hm : Measurable (value μ K f) := (potential_measurable hK hf).ennreal_toReal
  refine norm_of_layer (fun _ => ENNReal.toReal_nonneg) hp hk hB ?_
  have hle := hu f (B⁻¹ • value μ K f) hf hf0 (measurable_const.mul hm).aemeasurable
    (Filter.Eventually.of_forall fun y => mul_nonneg (inv_nonneg.mpr hB.le) ENNReal.toReal_nonneg)
    hfn (by
      intro y
      simp only [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hB.ne']
      exact ENNReal.ofReal_toReal_le)
  exact hle.trans (mul_le_of_le_one_right' hfn)

theorem initial_bound (hd : 1 ≤ d) (hs : 1 < s) (hp : 0 < p)
    (he : d * p = (d + 2 : ℝ) * s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : Space d → ℝ, Measurable g → (∀ x, 0 ≤ g x) →
      MemLp g (ENNReal.ofReal s) volume →
      eLpNorm (fun z => (initial g z).toReal) (ENNReal.ofReal p) volume ≤
        C * eLpNorm g (ENNReal.ofReal s) volume := by
  let B := 2 + coeff d s.conjExponent ^ (1 / s.conjExponent)
  have hs0 : 0 < s := by linarith
  have hk : 0 < s - 1 := by linarith
  have ha : 0 < s.conjExponent := div_pos hs0 hk
  have hB : 0 < B := add_pos (by norm_num) (Real.rpow_pos_of_pos (coeff_pos d ha) _)
  refine ⟨_, strongConst_finite hp hk B, fun _ => bound_of_normalized hp hs0 hk hB
    (initial_measurable measurableSet_Ioi) ?_⟩
  exact fun _ _ => initial_critical hd hs hp he

theorem forcing_bound (hs : 1 < s) (hp : 0 < p)
    (he : p * (d + 2 - 2 * s : ℝ) = s * (d + 2 : ℝ)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : Space d × ℝ → ℝ, Measurable g → (∀ x, 0 ≤ g x) →
      MemLp g (ENNReal.ofReal s) volume →
      eLpNorm (fun z => (forcing g z).toReal) (ENNReal.ofReal p) volume ≤
        C * eLpNorm g (ENNReal.ofReal s) volume := by
  let B := 2 + tailCoeff d s.conjExponent ^ (1 / s.conjExponent)
  have hs0 : 0 < s := by linarith
  have hk : 0 < p - p / s := sub_pos.mpr (div_lt_self hp hs)
  have h1 : 0 < s - 1 := by linarith
  have ha : 0 < s.conjExponent := div_pos hs0 h1
  have hsub : 0 < (d : ℝ) + 2 - 2 * s := by
    apply pos_of_mul_pos_right _ hp.le
    rw [he]
    positivity
  have hb : decay d s.conjExponent < -1 := by
    unfold decay Real.conjExponent
    field_simp
    linarith
  have hB : 0 < B := add_pos (by norm_num) (Real.rpow_pos_of_pos (tailCoeff_pos ha hb) _)
  refine ⟨_, strongConst_finite hp hk B, fun _ => bound_of_normalized hp hs0 hk hB
    (forcing_measurable measurableSet_Ioi) ?_⟩
  exact fun _ _ => forcing_critical hs hp he

end Heat418304
end


open MeasureTheory Set Real
open scoped ENNReal
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {g : X → ℝ} {K : Y → X → ℝ≥0∞}
  {p s T : ℝ} {d : ℕ}

omit [MeasurableSpace Y] in
theorem potential_jensen (hp : 1 ≤ p) (hg : Measurable g)
    (hn : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≤ 1) (y : Y) (hm : Measurable (K y)) :
    ENNReal.ofReal (value μ K g y ^ p) ≤
      potential μ (fun z x => K z x ^ p) g y := by
  let ρ := μ.withDensity (fun x => ENNReal.ofReal (g x))
  have hρ : ρ univ ≤ 1 := by
    simpa [ρ, withDensity_apply] using hn
  have hp0 : 0 < p := by linarith
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := ρ) (ENNReal.one_le_ofReal.mpr hp) hm.aestronglyMeasurable
  rw [ENNReal.toReal_one, ENNReal.toReal_ofReal hp0.le] at h
  have hle := h.trans (mul_le_of_le_one_right' (ENNReal.rpow_le_one hρ
    (sub_nonneg.mpr (one_div_le_one_div_of_le one_pos hp))))
  rw [eLpNorm_one_eq_lintegral_enorm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp0)
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le, one_div] at hle
  simp only [enorm_eq_self] at hle
  have hpow := ENNReal.rpow_le_rpow hle hp0.le
  rw [ENNReal.rpow_inv_rpow hp0.ne'] at hpow
  unfold ρ at hpow
  rw [lintegral_withDensity_eq_lintegral_mul μ hg.ennreal_ofReal hm,
    lintegral_withDensity_eq_lintegral_mul μ hg.ennreal_ofReal (hm.pow_const p)] at hpow
  simp only [Pi.mul_apply, mul_comm (ENNReal.ofReal _)] at hpow
  rw [← ENNReal.ofReal_rpow_of_nonneg (by exact ENNReal.toReal_nonneg) hp0.le]
  exact (ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp0.le).trans hpow

theorem bound_from_one [SFinite μ] [SFinite ν] (hp : 1 ≤ p)
    (hK : Measurable (Function.uncurry K)) {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hc : ∀ x, (∫⁻ y, K y x ^ p ∂ν) ≤ A)
    (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hn : MemLp g 1 μ) :
    eLpNorm (value μ K g) (ENNReal.ofReal p) ν ≤ A ^ p⁻¹ * eLpNorm g 1 μ := by
  have hp0 : 0 < p := by linarith
  rw [← ENNReal.ofReal_one]
  apply unnormalize one_pos hg hg0 (by simpa)
  intro f hf _ hfn
  simp only [Real.rpow_one] at hfn
  apply (ENNReal.rpow_le_rpow_iff hp0).mp
  rw [norm_power (g := value μ K f) ν (fun _ => ENNReal.toReal_nonneg) hp0, ENNReal.rpow_inv_rpow hp0.ne']
  refine le_trans ?_ ((potential_column (K := fun y x => K y x ^ p)
    (hK.pow_const p) hf hc hA).trans (mul_le_of_le_one_right' hfn))
  exact lintegral_mono fun y =>
    potential_jensen hp hf hfn y (hK.comp (measurable_const.prodMk measurable_id))

def shortMass (d : ℕ) (T p : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (coeff d p) * ENNReal.ofReal (T ^ (decay d p + 1) / (decay d p + 1))

theorem shortMass_finite (d : ℕ) (T p : ℝ) : shortMass d T p ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

theorem short_column (hT : 0 < T) (hp : 0 < p) (hb : -1 < decay d p)
    (w : Space d × ℝ) : (∫⁻ z, kernel (Ioc 0 T) (z - w) ^ p) = shortMass d T p := by
  rw [Measure.volume_eq_prod, lintegral_sub_right_eq_self (fun z => kernel (Ioc 0 T) z ^ p),
    ← Measure.volume_eq_prod, near_moment hT.le hp hb]
  rfl

theorem forcing_from_one (hT : 0 < T) (hp : 1 ≤ p) (hb : -1 < decay d p)
    {g : Space d × ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hn : MemLp g 1 volume) :
    eLpNorm (value volume (fun z w => kernel (Ioc 0 T) (z - w)) g) (ENNReal.ofReal p) volume ≤
      shortMass d T p ^ p⁻¹ * eLpNorm g 1 volume :=
  bound_from_one hp (forcing_measurable measurableSet_Ioc) (shortMass_finite d T p)
    (fun w => (short_column hT (by linarith) hb w).le) hg hg0 hn

theorem initial_from_one (hT : 0 < T) (hp : 1 ≤ p) (hb : -1 < decay d p)
    {g : Space d → ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hn : MemLp g 1 volume) :
    eLpNorm (value volume (fun z x => kernel (Ioc 0 T) (z - (x, 0))) g) (ENNReal.ofReal p) volume ≤
      shortMass d T p ^ p⁻¹ * eLpNorm g 1 volume :=
  bound_from_one hp (initial_measurable measurableSet_Ioc) (shortMass_finite d T p)
    (fun x => (short_column hT (by linarith) hb (x, 0)).le) hg hg0 hn

end Heat418304
end

open MeasureTheory Set Real
open scoped ENNReal
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {X Y : Type*} [MeasurableSpace X]
  {μ : Measure X} {g : X → ℝ} {K : Y → X → ℝ≥0∞}
  {s T : ℝ} {d : ℕ}

theorem potential_sup (y : Y) (hg0 : ∀ x, 0 ≤ g x) (hn : MemLp g ⊤ μ) :
    potential μ K g y ≤ (∫⁻ x, K y x ∂μ) * eLpNorm g ⊤ μ := by
  rw [← lintegral_mul_const' _ _ hn.eLpNorm_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μ)] with x hx
  rw [Real.enorm_eq_ofReal (hg0 x)] at hx
  exact mul_le_mul_right hx _

theorem initial_sup {g : Space d → ℝ} (hg0 : ∀ x, 0 ≤ g x) (hn : MemLp g ⊤ volume)
    (z : Space d × ℝ) : initial g z ≤ eLpNorm g ⊤ volume :=
  (potential_sup z hg0 hn).trans
    (mul_le_of_le_one_left' (initial_row (Ioi 0) (Subset.refl _) z))

theorem forcing_sup (hT : 0 < T) {g : Space d × ℝ → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (hn : MemLp g ⊤ volume) (z : Space d × ℝ) :
    potential volume (fun y w => kernel (Ioc 0 T) (y - w)) g z ≤
      ENNReal.ofReal T * eLpNorm g ⊤ volume := by
  refine (potential_sup z hg0 hn).trans ?_
  rw [forcing_row hT.le]

theorem forcing_to_sup (hT : 0 < T) (hs : 1 < s) (hd : (d : ℝ) + 2 < 2 * s)
    {g : Space d × ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (z : Space d × ℝ) :
    potential volume (fun y w => kernel (Ioc 0 T) (y - w)) g z ≤
      shortMass d T s.conjExponent ^ (1 / s.conjExponent) *
        eLpNorm g (ENNReal.ofReal s) volume := by
  have hs0 : 0 < s := by linarith
  have h1 : 0 < s - 1 := by linarith
  have ha : 0 < s.conjExponent := div_pos hs0 h1
  have hb : -1 < decay d s.conjExponent := by
    unfold decay Real.conjExponent
    field_simp
    linarith
  have hK : Measurable (fun w => kernel (Ioc 0 T) (z - w)) :=
    (kernel_measurable measurableSet_Ioc).comp (measurable_const.sub measurable_id)
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume
    (Real.HolderConjugate.conjExponent hs).symm hK.aemeasurable
    hg.ennreal_ofReal.aemeasurable).trans ?_
  rw [lag_integral (fun w => kernel (Ioc 0 T) w ^ s.conjExponent) z,
    near_moment hT.le ha hb,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hs0)
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hs0.le]
  simp only [Real.enorm_eq_ofReal (hg0 _), shortMass, le_refl]

theorem value_sup [MeasurableSpace Y] (ν : Measure Y) {A : ℝ≥0∞}
    (h : ∀ y, potential μ K g y ≤ A) :
    eLpNorm (value μ K g) ⊤ ν ≤ A := by
  rw [eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  refine Filter.Eventually.of_forall fun y => ?_
  unfold value
  rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le.trans (h y)

end Heat418304
end


open MeasureTheory Set Real
open scoped ENNReal
open OMA.S_mo_418304

namespace Heat418304

variable {d : ℕ} {p q r : ℝ≥0∞}

theorem toReal_one_le (hp : 1 ≤ p) (ht : p ≠ ⊤) : 1 ≤ p.toReal := by
  simpa using ENNReal.toReal_mono ht hp

theorem toReal_one_lt (hp : 1 < p) (ht : p ≠ ⊤) : 1 < p.toReal := by
  simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top ht).mpr hp

theorem initial_cases (hd : 1 ≤ d) (h : Admissible d p q r) :
    r = ⊤ ∨ p ≠ ⊤ ∧ r ≠ ⊤ ∧
      (p.toReal * d < (d : ℝ) + 2 ∨
        1 < r.toReal ∧ p.toReal ≤ ((d : ℝ) + 2) * r.toReal / d) := by
  by_cases hr : r = ⊤
  · exact Or.inl hr
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast Nat.lt_of_succ_le hd
  have hp0 : p ≠ 0 := (one_pos.trans_le h.1).ne'
  have hr0 : r ≠ 0 := (one_pos.trans_le h.2.2.1).ne'
  have hfr : (d : ℝ≥0∞) * r⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.inv_ne_top.mpr hr0)
  have hfp : ((d : ℝ≥0∞) + 2) * p⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.inv_ne_top.mpr hp0)
  have hle := h.2.2.2.2.elim (fun h => h.le) (fun h => h.1.le)
  have ht := ENNReal.toReal_mono hfp hle
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_add (a := (d : ℝ≥0∞)) (b := 2) (by simp) (by simp),
    ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at ht
  have hr' := ENNReal.toReal_pos hr0 hr
  have hp : p ≠ ⊤ := by
    intro he
    rw [he, ENNReal.toReal_top, inv_zero, mul_zero] at ht
    exact (not_lt.mpr ht) (by positivity)
  have hp' := ENNReal.toReal_pos hp0 hp
  refine Or.inr ⟨hp, hr, ?_⟩
  by_cases hr1 : 1 < r
  · right
    refine ⟨toReal_one_lt hr1 hr, ?_⟩
    field_simp at ht ⊢
    linarith
  left
  have he := h.2.2.1.antisymm (le_of_not_gt hr1)
  have hl := (ENNReal.toReal_lt_toReal hfr hfp).mpr
    (h.2.2.2.2.resolve_right (fun hh => hr1 hh.2))
  rw [← he] at hl
  simp only [inv_one, mul_one, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_add (a := (d : ℝ≥0∞)) (b := 2) (by simp) (by simp), ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at hl
  field_simp at hl
  linarith

theorem forcing_cases (hd : 1 ≤ d) (h : Admissible d p q r) :
    q = ⊤ ∨ q ≠ ⊤ ∧
      ((1 < q.toReal ∧ (d : ℝ) + 2 < 2 * q.toReal) ∨
        p ≠ ⊤ ∧ (p.toReal * d < (d : ℝ) + 2 ∨
          1 < q.toReal ∧ ∃ s P : ℝ, 1 < s ∧ s ≤ q.toReal ∧ p.toReal ≤ P ∧
            P * (d + 2 - 2 * s : ℝ) = s * (d + 2 : ℝ))) := by
  by_cases hq : q = ⊤
  · exact Or.inl hq
  refine Or.inr ⟨hq, ?_⟩
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast Nat.lt_of_succ_le hd
  have hp0 : p ≠ 0 := (one_pos.trans_le h.1).ne'
  have hq0 : q ≠ 0 := (one_pos.trans_le h.2.1).ne'
  have hq' := ENNReal.toReal_pos hq0 hq
  have hfp : p⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hp0
  have hfd : 2 / ((d : ℝ≥0∞) + 2) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by positivity)
  have hc := h.2.2.2.1
  have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfp, hfd⟩)
    (hc.elim (fun h => h.le) (fun h => h.1.le))
  have hl : q = 1 ∨ p = ⊤ → q.toReal⁻¹ < p.toReal⁻¹ + 2 / ((d : ℝ) + 2) := by
    intro he
    have hs := hc.resolve_right (by
      rintro ⟨_, hq1, hp1⟩
      rcases he with e | e
      · exact hq1.ne e.symm
      · exact hp1.ne e)
    have hh := (ENNReal.toReal_lt_toReal (ENNReal.inv_ne_top.mpr hq0)
      (ENNReal.add_ne_top.mpr ⟨hfp, hfd⟩)).mpr hs
    simpa [ENNReal.toReal_add hfp hfd, ENNReal.toReal_add (a := (d : ℝ≥0∞)) (by simp)
      (b := 2) (by simp)] using hh
  by_cases hlarge : (d : ℝ) + 2 < 2 * q.toReal
  · exact Or.inl ⟨by linarith, hlarge⟩
  have hp : p ≠ ⊤ := by
    intro e
    have hh := hl (Or.inr e)
    rw [e, ENNReal.toReal_top, inv_zero, zero_add] at hh
    field_simp at hh
    linarith
  have hp' := ENNReal.toReal_pos hp0 hp
  refine Or.inr ⟨hp, ?_⟩
  by_cases hq1 : q = 1
  · left
    have hh := hl (Or.inl hq1)
    rw [hq1, ENNReal.toReal_one, inv_one] at hh
    field_simp at hh
    linarith
  have hs := toReal_one_lt (lt_of_le_of_ne h.2.1 (Ne.symm hq1)) hq
  simp only [ENNReal.toReal_add hfp hfd, ENNReal.toReal_inv, ENNReal.toReal_div,
    ENNReal.toReal_add (a := (d : ℝ≥0∞)) (b := 2) (by simp) (by simp), ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at ht
  field_simp at ht
  right
  refine ⟨hs, ?_⟩
  let A := (d : ℝ) + 2
  have hA : 2 < A := by unfold A; linarith
  have he : p.toReal * A ≤ q.toReal * (A + 2 * p.toReal) := by unfold A; linarith
  by_cases hlt : 2 * q.toReal < A
  · refine ⟨q.toReal, q.toReal * A / (A - 2 * q.toReal), hs, le_rfl, ?_, ?_⟩
    · rw [le_div_iff₀ (by linarith : 0 < A - 2 * q.toReal)]
      linarith
    · exact div_mul_cancel₀ _ (by linarith : A - 2 * q.toReal ≠ 0)
  have hEq : A = 2 * q.toReal := by unfold A at *; linarith
  let P := p.toReal + A
  have hP : 0 < P := by unfold P; linarith
  have hden : 0 < A + 2 * P := by linarith
  refine ⟨P * A / (A + 2 * P), P, ?_, ?_, by unfold P; linarith, ?_⟩
  · rw [one_lt_div hden]
    unfold P A
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  · rw [div_le_iff₀ hden]
    rw [hEq]
    nlinarith
  · change P * (A - 2 * (P * A / (A + 2 * P))) = P * A / (A + 2 * P) * A
    field_simp
    ring

end Heat418304


open MeasureTheory Set Real
open scoped ENNReal

noncomputable section
namespace Heat418304

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {K L : Y → X → ℝ≥0∞} {S : Set X} {Q : Set Y}
  {p q P s : ℝ≥0∞}

def Estimate (μ : Measure X) (ν : Measure Y) (K : Y → X → ℝ≥0∞) (p q : ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : X → ℝ, Measurable g → (∀ x, 0 ≤ g x) → MemLp g q μ →
    eLpNorm (value μ K g) p ν ≤ C * eLpNorm g q μ

theorem Estimate.restrict (h : Estimate μ ν K p q) (hS : MeasurableSet S)
    (hQ : MeasurableSet Q) (he : ∀ y ∈ Q, ∀ x ∈ S, L y x = K y x) :
    Estimate (μ.restrict S) (ν.restrict Q) L p q := by
  obtain ⟨C, hC, hc⟩ := h
  refine ⟨C, hC, ?_⟩
  intro g hg hg0 hn
  have hi := hc (S.indicator g) (hg.indicator hS) (indicator_nonneg fun x _ => hg0 x)
    ((memLp_indicator_iff_restrict hS).mpr hn)
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hS] at hi
  refine le_trans ?_ ((eLpNorm_restrict_le _ _ _ Q).trans hi)
  apply le_of_eq
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem hQ] with y hy
  unfold value potential
  rw [← lintegral_indicator hS]
  congr 1
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ S
  · simp [hx, he y hy x hx]
  · simp [hx]

theorem factor_finite (μ : Measure X) [IsFiniteMeasure μ] (hp : 1 ≤ p) (hle : p ≤ P) :
    μ univ ^ (1 / p.toReal - 1 / P.toReal) ≠ ⊤ := by
  apply ENNReal.rpow_ne_top_of_nonneg _ (measure_ne_top _ _)
  rw [one_div, one_div, ← ENNReal.toReal_inv, ← ENNReal.toReal_inv]
  exact sub_nonneg.mpr (ENNReal.toReal_mono
    (ENNReal.inv_ne_top.mpr (one_pos.trans_le hp).ne') (ENNReal.inv_le_inv.mpr hle))

theorem Estimate.lower [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : Estimate μ ν K P s)
    (hm : Measurable (Function.uncurry K)) (hp : 1 ≤ p) (hs : 1 ≤ s)
    (hpP : p ≤ P) (hsq : s ≤ q) : Estimate μ ν K p q := by
  obtain ⟨C, hC, hc⟩ := h
  refine ⟨_, ENNReal.mul_ne_top (ENNReal.mul_ne_top hC (factor_finite μ hs hsq))
    (factor_finite ν hp hpP), ?_⟩
  intro g hg hg0 hn
  have hm' : Measurable (value μ K g) := (potential_measurable hm hg).ennreal_toReal
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpP hm'.aestronglyMeasurable).trans ?_
  refine (mul_le_mul_left ((hc g hg hg0 (hn.mono_exponent hsq)).trans
    (mul_le_mul_right (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hsq hn.1) C)) _).trans ?_
  exact le_of_eq (by ac_rfl)

theorem Estimate.of_ae [SFinite μ] (h : Estimate μ ν K p q)
    (hm : Measurable (Function.uncurry K)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : X → ℝ, MemLp g q μ →
      AEStronglyMeasurable (value μ K (fun x => |g x|)) ν ∧
      eLpNorm (value μ K (fun x => |g x|)) p ν ≤ C * eLpNorm g q μ := by
  obtain ⟨C, hC, hc⟩ := h
  refine ⟨C, hC, ?_⟩
  intro g hn
  let f := hn.1.mk g
  have hf : Measurable f := hn.1.stronglyMeasurable_mk.measurable
  have he : g =ᵐ[μ] f := hn.1.ae_eq_mk
  have hv : value μ K (fun x => |g x|) = value μ K (fun x => |f x|) := by
    funext y
    unfold value potential
    congr 1
    apply lintegral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  rw [hv]
  refine ⟨(potential_measurable hm hf.abs).ennreal_toReal.aestronglyMeasurable, ?_⟩
  have hne : eLpNorm (fun x => |f x|) q μ = eLpNorm g q μ := by
    rw [eLpNorm_congr_ae he]
    apply eLpNorm_congr_enorm_ae
    exact Filter.Eventually.of_forall fun x => by simp
  rw [← hne]
  exact hc _ hf.abs (fun x => abs_nonneg _) ⟨hf.abs.aestronglyMeasurable, hne ▸ hn.2⟩

end Heat418304
end


open MeasureTheory Set Real TopologicalSpace
open scoped ENNReal
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {d : ℕ} {p q r : ℝ≥0∞} {T : ℝ} {Ω : Opens (Space d)}

abbrev domainMeasure (Ω : Opens (Space d)) := volume.restrict (Ω : Set (Space d))

abbrev cylMeasure (Ω : Opens (Space d)) (T : ℝ) :=
  volume.restrict (cylinder Ω T : Set (Space d × ℝ))

abbrev sourceK (z w : Space d × ℝ) := kernel (Ioi 0) (z - w)

abbrev traceK (z : Space d × ℝ) (x : Space d) := kernel (Ioi 0) (z - (x, 0))

theorem cylFinite (hΩ : Bornology.IsBounded (Ω : Set (Space d))) (T : ℝ) :
    IsFiniteMeasure (cylMeasure Ω T) := by
  apply isFiniteMeasure_restrict.mpr
  change volume ((Ω : Set (Space d)) ×ˢ Ioo 0 T) ≠ ⊤
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  exact ENNReal.mul_ne_top hΩ.measure_lt_top.ne ENNReal.ofReal_ne_top

theorem lag_cut {z : Space d × ℝ} (ht : z.2 ≤ T) :
    kernel (Ioi 0) z = kernel (Ioc 0 T) z := by
  simp [kernel, indicator, ht]

theorem initial_estimate (hd : 1 ≤ d) (hΩ : Bornology.IsBounded (Ω : Set (Space d)))
    (hT : 0 < T) (h : Admissible d p q r) :
    Estimate (domainMeasure Ω) (cylMeasure Ω T) traceK p r := by
  let _ : IsFiniteMeasure (domainMeasure Ω) := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  let _ := cylFinite hΩ T
  have hm : Measurable (Function.uncurry (traceK (d := d))) :=
    initial_measurable measurableSet_Ioi
  have hS := Ω.isOpen.measurableSet
  have hQ := (cylinder Ω T).isOpen.measurableSet
  rcases initial_cases hd h with hr | ⟨hp, hr, hcase⟩
  · have he : Estimate volume volume (traceK (d := d)) ⊤ ⊤ := by
      refine ⟨1, ENNReal.one_ne_top, ?_⟩
      intro g _ hg hn
      rw [one_mul]
      exact value_sup volume (initial_sup hg hn)
    exact (he.restrict hS hQ (fun _ _ _ _ => rfl)).lower hm h.1 le_top le_top hr.ge
  have hp1 := toReal_one_le h.1 hp
  have hp0 : 0 < p.toReal := by linarith
  rcases hcase with hsmall | ⟨hs, hle⟩
  · have hb : -1 < decay d p.toReal := by unfold decay; linarith
    have he : Estimate volume volume
        (fun (z : Space d × ℝ) x => kernel (Ioc 0 T) (z - (x, 0))) (ENNReal.ofReal p.toReal) 1 :=
      ⟨_, ENNReal.rpow_ne_top_of_nonneg (by positivity) (shortMass_finite d T p.toReal),
        fun _ => initial_from_one hT hp1 hb⟩
    rw [ENNReal.ofReal_toReal hp] at he
    refine Estimate.lower (he.restrict hS hQ ?_) hm h.1 le_rfl le_rfl h.2.2.1
    intro z hz x _
    apply lag_cut
    simpa using hz.2.2.le
  · let P := ((d : ℝ) + 2) * r.toReal / d
    have hd0 : 0 < (d : ℝ) := by exact_mod_cast Nat.lt_of_succ_le hd
    have hP : 0 < P := hp0.trans_le hle
    have he : Estimate volume volume (traceK (d := d)) (ENNReal.ofReal P)
        (ENNReal.ofReal r.toReal) :=
      initial_bound hd hs hP (by unfold P; field_simp)
    rw [ENNReal.ofReal_toReal hr] at he
    exact (he.restrict hS hQ (fun _ _ _ _ => rfl)).lower hm h.1 h.2.2.1
      ((ENNReal.le_ofReal_iff_toReal_le hp hP.le).mpr hle) le_rfl

theorem forcing_estimate (hd : 1 ≤ d) (hΩ : Bornology.IsBounded (Ω : Set (Space d)))
    (hT : 0 < T) (h : Admissible d p q r) :
    Estimate (cylMeasure Ω T) (cylMeasure Ω T) sourceK p q := by
  let _ := cylFinite hΩ T
  have hm : Measurable (Function.uncurry (sourceK (d := d))) :=
    forcing_measurable measurableSet_Ioi
  have hQ := (cylinder Ω T).isOpen.measurableSet
  let K := fun (z w : Space d × ℝ) => kernel (Ioc 0 T) (z - w)
  have hcut : ∀ z ∈ (cylinder Ω T : Set (Space d × ℝ)),
      ∀ w ∈ (cylinder Ω T : Set (Space d × ℝ)), sourceK z w = K z w := by
    intro z hz w hw
    apply lag_cut
    exact (sub_le_self _ hw.2.1.le).trans hz.2.2.le
  rcases forcing_cases hd h with hq | ⟨hq, hcase⟩
  · have he : Estimate volume volume K ⊤ ⊤ :=
      ⟨_, ENNReal.ofReal_ne_top (r := T), fun _ _ hg hn =>
        value_sup volume (forcing_sup hT hg hn)⟩
    exact (he.restrict hQ hQ hcut).lower hm h.1 le_top le_top hq.ge
  rcases hcase with ⟨hs, hlarge⟩ | ⟨hp, hcase⟩
  · have ha : 0 < q.toReal.conjExponent := div_pos (by linarith) (by linarith)
    have he : Estimate volume volume K ⊤ (ENNReal.ofReal q.toReal) :=
      ⟨_, ENNReal.rpow_ne_top_of_nonneg (by positivity : 0 ≤ 1 / q.toReal.conjExponent)
        (shortMass_finite d T q.toReal.conjExponent), fun _ hg hg0 _ =>
          value_sup volume (forcing_to_sup hT hs hlarge hg hg0)⟩
    rw [ENNReal.ofReal_toReal hq] at he
    exact (he.restrict hQ hQ hcut).lower hm h.1 h.2.1 le_top le_rfl
  have hp1 := toReal_one_le h.1 hp
  have hp0 : 0 < p.toReal := by linarith
  rcases hcase with hsmall | ⟨_, s, P, hs, hsq, hpP, heq⟩
  · have hb : -1 < decay d p.toReal := by unfold decay; linarith
    have he : Estimate volume volume K (ENNReal.ofReal p.toReal) 1 :=
      ⟨_, ENNReal.rpow_ne_top_of_nonneg (by positivity) (shortMass_finite d T p.toReal),
        fun _ => forcing_from_one hT hp1 hb⟩
    rw [ENNReal.ofReal_toReal hp] at he
    exact (he.restrict hQ hQ hcut).lower hm h.1 le_rfl le_rfl h.2.1
  · have hP := hp0.trans_le hpP
    have he : Estimate volume volume (sourceK (d := d)) (ENNReal.ofReal P)
        (ENNReal.ofReal s) := forcing_bound hs hP heq
    exact (he.restrict hQ hQ (fun _ _ _ _ => rfl)).lower hm h.1
      (ENNReal.one_le_ofReal.mpr hs.le) ((ENNReal.le_ofReal_iff_toReal_le hp hP.le).mpr hpP)
      ((ENNReal.ofReal_le_iff_le_toReal hq).mpr hsq)

end Heat418304
end


open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {K L : Y → X → ℝ≥0∞} {S : Set X} {Q : Set Y}
  {g : X → ℝ} {T : ℝ} {d : ℕ} {Ω : Opens (Space d)}

theorem potential_finite_on [SFinite μ] [SFinite ν]
    (hK : Measurable (Function.uncurry K)) {R : ℝ≥0∞} (hR : R ≠ ⊤)
    (hc : ∀ x, (∫⁻ y, K y x ∂ν) ≤ R)
    (hS : MeasurableSet S) (hQ : MeasurableSet Q)
    (he : ∀ y ∈ Q, ∀ x ∈ S, L y x = K y x)
    (hg : Integrable g (μ.restrict S)) :
    ∀ᵐ y ∂ν.restrict Q, potential (μ.restrict S) L (fun x => |g x|) y ≠ ⊤ := by
  let f := hg.1.mk g
  have hf : Measurable f := hg.1.stronglyMeasurable_mk.measurable
  have heq : g =ᵐ[μ.restrict S] f := hg.1.ae_eq_mk
  have hn : (∫⁻ x in S, ENNReal.ofReal |f x| ∂μ) ≠ ⊤ :=
    (hg.congr heq).abs.lintegral_lt_top.ne
  have hm := potential_measurable (μ := μ.restrict S) hK hf.abs
  have hfin := (potential_column (μ := μ.restrict S) hK hf.abs hc hR).trans_lt
    (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hR hn))
  filter_upwards [ae_restrict_of_ae (s := Q) (ae_lt_top hm hfin.ne), ae_restrict_mem hQ]
    with y hy hyQ
  refine ne_of_eq_of_ne ?_ hy.ne
  unfold potential
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hS, heq] with x hx hx'
  rw [hx', he y hyQ x hx]

abbrev sourcePotential (Ω : Opens (Space d)) (T : ℝ) (f : Space d × ℝ → ℝ) :=
  potential (cylMeasure Ω T) sourceK (fun w => |f w|)

abbrev tracePotential (Ω : Opens (Space d)) (g : Space d → ℝ) :=
  potential (domainMeasure Ω) traceK (fun x => |g x|)

theorem source_finite (hT : 0 < T) {f : Space d × ℝ → ℝ}
    (hf : Integrable f (cylMeasure Ω T)) :
    ∀ᵐ y ∂cylMeasure Ω T, sourcePotential Ω T f y ≠ ⊤ := by
  refine potential_finite_on (forcing_measurable measurableSet_Ioc) ENNReal.ofReal_ne_top
    (fun w => (forcing_column hT.le w).le) (cylinder Ω T).isOpen.measurableSet
    (cylinder Ω T).isOpen.measurableSet ?_ hf
  intro z hz w hw
  apply lag_cut
  exact (sub_le_self _ hw.2.1.le).trans hz.2.2.le

theorem trace_finite (hT : 0 < T) {g : Space d → ℝ}
    (hg : Integrable g (domainMeasure Ω)) :
    ∀ᵐ y ∂cylMeasure Ω T, tracePotential Ω g y ≠ ⊤ := by
  refine potential_finite_on (initial_measurable measurableSet_Ioc) ENNReal.ofReal_ne_top
    (fun x => (initial_column hT.le x).le) Ω.isOpen.measurableSet
    (cylinder Ω T).isOpen.measurableSet ?_ hg
  intro z hz x _
  apply lag_cut
  simpa using hz.2.2.le

end Heat418304
end


open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {d : ℕ} {Ω : Opens (Space d)} {T : ℝ} {p q r : ℝ≥0∞}

/-- Domination by the whole-space heat potentials with absolute data. -/
def Dominated (Ω : Opens (Space d)) (T : ℝ) (u f : Space d × ℝ → ℝ) (g : Space d → ℝ) :=
  ∀ᵐ z ∂cylMeasure Ω T, ENNReal.ofReal |u z| ≤ sourcePotential Ω T f z + tracePotential Ω g z

theorem estimate_of_domination (hd : 1 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (Space d))) (hT : 0 < T) (h : Admissible d p q r) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (u f : Space d × ℝ → ℝ) (g : Space d → ℝ),
      Dominated Ω T u f g → MemLp f q (cylMeasure Ω T) → MemLp g r (domainMeasure Ω) →
      eLpNorm u p (cylMeasure Ω T) ≤ (C : ℝ≥0∞) *
        (eLpNorm f q (cylMeasure Ω T) + eLpNorm g r (domainMeasure Ω)) := by
  let _ : IsFiniteMeasure (domainMeasure Ω) := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  let _ := cylFinite hΩ T
  obtain ⟨A, ha, hA⟩ := (forcing_estimate hd hΩ hT h).of_ae
    (forcing_measurable measurableSet_Ioi)
  obtain ⟨B, hb, hB⟩ := (initial_estimate hd hΩ hT h).of_ae
    (initial_measurable measurableSet_Ioi)
  let C := A.toNNReal + B.toNNReal + 1
  have hC : (C : ℝ≥0∞) = A + B + 1 := by
    simp only [C, ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_toNNReal ha, ENNReal.coe_toNNReal hb]
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro u f g hu hf hg
  obtain ⟨hmf, hle⟩ := hA f hf
  obtain ⟨hmg, hle'⟩ := hB g hg
  refine le_trans ?_ ((eLpNorm_add_le hmf hmg h.1).trans ?_)
  · apply eLpNorm_mono_ae
    filter_upwards [hu, source_finite hT (hf.integrable h.2.1),
      trace_finite hT (hg.integrable h.2.2.1)] with z hz hz1 hz2
    have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hz1, hz2⟩) hz
    rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_add hz1 hz2] at ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact ht.trans (le_abs_self _)
  · rw [hC, mul_add]
    exact add_le_add (hle.trans (mul_le_mul_left (le_add_right (le_add_right le_rfl)) _))
      (hle'.trans (mul_le_mul_left (le_add_right le_add_self) _))

/-- Reduction to comparison on bounded open sets. -/
theorem reduce_to_comparison
    (comparison : ∀ d : ℕ, 1 ≤ d → ∀ Ω : Opens (Space d),
      IsConnected (Ω : Set (Space d)) → Bornology.IsBounded (Ω : Set (Space d)) →
      ∀ T : ℝ, 0 < T → ∀ (u f : Space d × ℝ → ℝ) (g : Space d → ℝ),
        IsWeakSolution Ω T u f g → Dominated Ω T u f g) :
    type_of% @OMA.S_mo_418304.main := by
  intro d hd Ω hc hΩ T hT p q r h
  obtain ⟨C, hC, hest⟩ := estimate_of_domination hd hΩ hT h
  exact ⟨C, hC, fun u f g hw => hest u f g (comparison d hd Ω hc hΩ T hT u f g hw)⟩

end Heat418304
end


open MeasureTheory Set Real InnerProductSpace
open scoped RealInnerProductSpace Laplacian ContDiff
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {d : ℕ} {t : ℝ}

theorem gaussian_time (ht : 0 < t) (x : Space d) :
    HasDerivAt (fun s => gaussian s x)
      (gaussian t x * (‖x‖ ^ 2 / (4 * t ^ 2) - d / (2 * t))) t := by
  have h : 0 < 4 * π * t := by positivity
  have ht' := (hasDerivAt_id' t).const_mul (4 * π)
  have hA := ht'.rpow_const (p := -(d : ℝ) / 2) (Or.inl h.ne')
  have hB := ((((hasDerivAt_id' t).const_mul 4).inv
    (by change 4 * t ≠ 0; positivity)).neg.mul_const (‖x‖ ^ 2)).exp
  apply (hA.mul hB).congr_deriv
  unfold gaussian
  simp only [Pi.neg_apply, Pi.inv_apply, Real.rpow_sub h, Real.rpow_one]
  field_simp
  ring

theorem gaussian_smooth (t : ℝ) (x : Space d) :
    ContDiff ℝ ∞ (fun y => gaussian t (x - y)) := by
  unfold gaussian
  exact contDiff_const.mul (contDiff_const.mul
    (ContDiff.norm_sq ℝ (contDiff_const.sub contDiff_id))).exp

theorem gaussian_space (t : ℝ) (x y v : Space d) :
    fderiv ℝ (fun w => gaussian t (x - w)) y v =
      gaussian t (x - y) * ⟪x - y, v⟫ / (2 * t) := by
  have h := (((((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x).norm_sq).const_mul
    (-(4 * t)⁻¹)).exp).const_mul ((4 * π * t) ^ (-(d : ℝ) / 2))
  unfold gaussian
  simp only [id_eq] at h
  rw [h.fderiv]
  simp [inner_sub_left, div_eq_mul_inv]
  ring

theorem gaussian_space_two (t : ℝ) (x y v : Space d) :
    iteratedFDeriv ℝ 2 (fun w => gaussian t (x - w)) y ![v, v] =
      gaussian t (x - y) * (⟪x - y, v⟫ ^ 2 / (4 * t ^ 2) - ‖v‖ ^ 2 / (2 * t)) := by
  let f := fun w => gaussian t (x - w)
  have hf := gaussian_smooth t x
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (((contDiff_infty.mp hf 2).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) y
  have hd : DifferentiableAt ℝ f y := hf.differentiable (by simp) y
  have hi := ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x).inner ℝ (hasFDerivAt_const v y (𝕜 := ℝ))
  simp only [id_eq] at hi
  have he : (fun w => fderiv ℝ f w v) = fun w => f w * ⟪x - w, v⟫ / (2 * t) :=
    funext fun w => gaussian_space t x w v
  have h := congrArg (fun k => fderiv ℝ k y v) he
  simp only [div_eq_mul_inv] at h
  rw [fderiv_clm_apply hdf (differentiableAt_const _), fderiv_const_apply,
    ((hd.hasFDerivAt.fun_mul hi).mul_const (2 * t)⁻¹).fderiv] at h
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply,
    smul_apply, smul_eq_mul, f, gaussian_space] at h
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h]
  simp [fderivInnerCLM_apply, div_eq_mul_inv]
  ring

theorem gaussian_heat (ht : 0 < t) (x y : Space d) :
    deriv (fun s => gaussian s (x - y)) t = Δ (fun w : Space d => gaussian t (x - w)) y := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [(gaussian_time ht _).deriv, laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [gaussian_space_two, b.norm_eq_one, one_pow, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.sum_div, b.sum_sq_inner_left, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end Heat418304
end

open MeasureTheory Set Real Filter Topology
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {d : ℕ} {t : ℝ}

theorem gaussian_scale (ht : 0 < t) (x : Space d) :
    gaussian t (√t • x) = (√t ^ d)⁻¹ * gaussian 1 x := by
  unfold gaussian
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), mul_pow, sq_sqrt ht.le,
    Real.mul_rpow (by positivity : 0 ≤ 4 * π) ht.le, mul_one, mul_one]
  rw [neg_div, Real.rpow_neg ht.le, Real.rpow_div_two_eq_sqrt _ ht.le, Real.rpow_natCast]
  rw [show -(4 * t)⁻¹ * (t * ‖x‖ ^ 2) = -(4 : ℝ)⁻¹ * ‖x‖ ^ 2 by field_simp]
  ring

theorem gaussian_rescale (ht : 0 < t) (g : Space d → ℝ) :
    (∫ y, gaussian t y * g y) = ∫ y, gaussian 1 y * g (√t • y) := by
  have he := Measure.integral_comp_smul_of_nonneg volume
    (fun y => gaussian t y * g y) (√t) (hR := sqrt_nonneg _)
  simp only [Space, finrank_euclideanSpace_fin, smul_eq_mul] at he
  simp_rw [gaussian_scale ht, mul_assoc] at he
  rw [integral_const_mul] at he
  exact mul_left_cancel₀ (by positivity : (√t ^ d)⁻¹ ≠ 0) he.symm

theorem gaussian_limit {g : Space d × ℝ → ℝ} (hg : Continuous g)
    {C : ℝ} (hC : ∀ z, ‖g z‖ ≤ C) (x : Space d) (s : ℝ) :
    Tendsto (fun t => ∫ y, gaussian t (x - y) * g (y, s + t)) (𝓝[>] 0) (𝓝 (g (x, s))) := by
  let F : ℝ → Space d → ℝ := fun t y => gaussian 1 y * g (x - √t • y, s + t)
  have hF : ∀ t, Continuous (F t) := by
    intro t
    unfold F gaussian
    fun_prop
  have he : (fun t => ∫ y, F t y) =ᶠ[𝓝[>] 0]
      (fun t => ∫ y, gaussian t (x - y) * g (y, s + t)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have he := integral_sub_left_eq_self (fun y => gaussian t y * g (x - y, s + t)) volume x
    simp only [sub_sub_cancel] at he
    rw [he, gaussian_rescale ht (fun y => g (x - y, s + t))]
  apply Tendsto.congr' he
  have hi : (∫ y, F 0 y) = g (x, s) := by
    simp only [F, sqrt_zero, zero_smul, sub_zero, add_zero, integral_mul_const,
      gaussian_mass one_pos, one_mul]
  rw [← hi]
  refine tendsto_integral_filter_of_dominated_convergence (f := F 0)
    (fun y => gaussian 1 y * C) (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun y => ?_)
    ((gaussian_integrable one_pos).mul_const C) ?_
  · unfold F
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (gaussian_pos one_pos y)]
    exact mul_le_mul_of_nonneg_left (hC _) (gaussian_pos one_pos y).le
  · refine Eventually.of_forall fun y => ?_
    have hc : Continuous (fun t => F t y) := by unfold F; fun_prop
    exact hc.continuousWithinAt

theorem gaussian_limit_spatial {g : Space d → ℝ} (hg : Continuous g)
    (hc : HasCompactSupport g) (x : Space d) :
    Tendsto (fun t => ∫ y, gaussian t (x - y) * g y) (𝓝[>] 0) (𝓝 (g x)) := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hg
  exact gaussian_limit (g := fun z => g z.1) (hg.comp continuous_fst) (fun z => hC z.1) x 0

end Heat418304
end


open MeasureTheory Set TopologicalSpace Real
open scoped ContDiff Distributions RealInnerProductSpace
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {d : ℕ} {ε : ℝ} {Q : Opens (Space d × ℝ)}

def smoothAbs (ε x : ℝ) := √(x ^ 2 + ε ^ 2) - ε

def smoothSign (ε x : ℝ) := x / √(x ^ 2 + ε ^ 2)

def curvature (ε x : ℝ) := ε ^ 2 / (√(x ^ 2 + ε ^ 2)) ^ 3

theorem smoothAbs_bounds (hε : 0 < ε) (x : ℝ) :
    0 ≤ smoothAbs ε x ∧ |x| - ε ≤ smoothAbs ε x ∧ smoothAbs ε x ≤ |x| := by
  unfold smoothAbs
  refine ⟨sub_nonneg.mpr (Real.le_sqrt_of_sq_le (by nlinarith)),
    sub_le_sub ?_ le_rfl, sub_le_iff_le_add.mpr ?_⟩
  · exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith)
  · exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_abs x, abs_nonneg x]⟩

theorem smoothSign_bound (hε : 0 < ε) (x : ℝ) : |smoothSign ε x| ≤ 1 := by
  unfold smoothSign
  rw [abs_div, abs_of_pos (by positivity : 0 < √(x ^ 2 + ε ^ 2)),
    div_le_iff₀ (by positivity), one_mul]
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith)

theorem smoothAbs_deriv (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (smoothAbs ε) (smoothSign ε x) x := by
  have h := ((hasDerivAt_id' x).fun_pow 2).add_const (ε ^ 2)
  apply ((h.sqrt (by positivity)).sub_const ε).congr_deriv
  unfold smoothSign
  norm_num
  ring

theorem smoothSign_deriv (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (smoothSign ε) (curvature ε x) x := by
  have h := ((hasDerivAt_id' x).fun_pow 2).add_const (ε ^ 2)
  apply ((hasDerivAt_id' x).fun_div (h.sqrt (by positivity)) (by positivity)).congr_deriv
  unfold curvature
  norm_num
  have hp : 0 < √(x ^ 2 + ε ^ 2) := by positivity
  field_simp
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + ε ^ 2)]

theorem smoothSign_smooth (hε : 0 < ε) : ContDiff ℝ ∞ (smoothSign ε) := by
  have h : ContDiff ℝ ∞ (fun x : ℝ => √(x ^ 2 + ε ^ 2)) := by
    apply ContDiff.sqrt (by fun_prop)
    intro x
    positivity
  exact contDiff_id.div h (fun x => by positivity)

theorem smoothSign_zero (ε : ℝ) : smoothSign ε 0 = 0 := by simp [smoothSign]

theorem curvature_bounds (hε : 0 < ε) (x : ℝ) :
    0 ≤ curvature ε x ∧ curvature ε x ≤ ε⁻¹ := by
  unfold curvature
  refine ⟨by positivity, ?_⟩
  have h : ε ≤ √(x ^ 2 + ε ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ hε]
  rw [← pow_succ]
  exact pow_le_pow_left₀ hε.le h _

/-- Backward differences satisfy the required one-sided chain inequality. -/
theorem smoothAbs_difference (hε : 0 < ε) (x y : ℝ) :
    smoothAbs ε x - smoothAbs ε y ≤ smoothSign ε x * (x - y) := by
  have hx : 0 < √(x ^ 2 + ε ^ 2) := by positivity
  have hc : x * y + ε ^ 2 ≤ √(x ^ 2 + ε ^ 2) * √(y ^ 2 + ε ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (ε * (x - y))]
  unfold smoothAbs smoothSign
  rw [div_mul_eq_mul_div, le_div_iff₀ hx]
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + ε ^ 2)]

/-- Multiplication by the regularized sign preserves interior test support. -/
def signTest (hε : 0 < ε) (φ : 𝓓(Q, ℝ)) {ψ : Space d × ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) : 𝓓(Q, ℝ) :=
  ⟨fun z => smoothSign ε (φ z) * ψ z,
    ((smoothSign_smooth hε).comp φ.contDiff).mul hψ,
    (φ.hasCompactSupport.comp_left (smoothSign_zero ε)).mul_right,
    tsupport_mul_subset_left.trans ((tsupport_comp_subset (smoothSign_zero ε) φ).trans
      φ.tsupport_subset)⟩

theorem signTest_gradient (hε : 0 < ε) (φ : 𝓓(Q, ℝ)) {ψ : Space d × ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (z : Space d × ℝ) :
    dx (signTest hε φ hψ) z = smoothSign ε (φ z) • dx ψ z +
      ψ z • curvature ε (φ z) • dx φ z := by
  have hφ : DifferentiableAt ℝ (fun x => φ (x, z.2)) z.1 :=
    (φ.contDiff.differentiable (by simp) _).comp z.1
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have hp : DifferentiableAt ℝ (fun x => ψ (x, z.2)) z.1 :=
    (hψ.differentiable (by simp) _).comp z.1
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have h := ((smoothSign_deriv hε _).comp_hasFDerivAt z.1 hφ.hasFDerivAt).fun_mul hp.hasFDerivAt
  apply ext_inner_right ℝ
  intro v
  unfold dx
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    inner_gradient_left, inner_gradient_left, inner_gradient_left]
  exact congrArg (fun L : Space d →L[ℝ] ℝ => L v) h.fderiv

theorem signTest_energy (hε : 0 < ε) (φ : 𝓓(Q, ℝ)) {ψ : Space d × ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (z : Space d × ℝ) (hp : 0 ≤ ψ z) :
    smoothSign ε (φ z) * ⟪dx φ z, dx ψ z⟫ ≤ ⟪dx φ z, dx (signTest hε φ hψ) z⟫ := by
  rw [signTest_gradient, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  exact le_add_of_nonneg_right (mul_nonneg hp (mul_nonneg (curvature_bounds hε _).1
    (sq_nonneg _)))

end Heat418304
end


open MeasureTheory Set TopologicalSpace
open scoped RealInnerProductSpace Distributions ContDiff
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {d : ℕ} {Ω : Opens (Space d)} {T s h : ℝ}
  {Q : Opens (Space d × ℝ)} {μ : Measure (Space d × ℝ)}

theorem dt_test (φ : 𝓓(Q, ℝ)) :
    dt φ = fun z => fderiv ℝ φ z (0, 1) := by
  funext z
  have hφ := φ.contDiff.differentiable (by simp)
  exact ((hφ z).hasFDerivAt.comp_hasDerivAt z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2))).deriv

theorem dx_test (φ : 𝓓(Q, ℝ)) :
    dx φ = fun z => (InnerProductSpace.toDual ℝ (Space d)).symm
      ((fderiv ℝ φ z).comp (ContinuousLinearMap.inl ℝ (Space d) ℝ)) := by
  funext z
  have hφ := φ.contDiff.differentiable (by simp)
  exact ((hφ z).hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left z.1 z.2)).hasGradientAt.gradient

theorem dt_test_regular (φ : 𝓓(Q, ℝ)) : Continuous (dt φ) ∧ HasCompactSupport (dt φ) := by
  rw [dt_test]
  refine ⟨(φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const, ?_⟩
  exact (φ.hasCompactSupport.fderiv ℝ).comp_left
    (g := fun L : Space d × ℝ →L[ℝ] ℝ => L (0, 1)) rfl

theorem dx_test_regular (φ : 𝓓(Q, ℝ)) : Continuous (dx φ) ∧ HasCompactSupport (dx φ) := by
  rw [dx_test]
  refine ⟨(InnerProductSpace.toDual ℝ (Space d)).symm.continuous.comp
    ((φ.contDiff.continuous_fderiv (by simp)).clm_comp continuous_const), ?_⟩
  exact (φ.hasCompactSupport.fderiv ℝ).comp_left
    (g := fun L : Space d × ℝ →L[ℝ] ℝ =>
      (InnerProductSpace.toDual ℝ (Space d)).symm
        (L.comp (ContinuousLinearMap.inl ℝ (Space d) ℝ))) (by simp)

def shift (s : ℝ) (z : Space d × ℝ) := (z.1, z.2 + s)

theorem shift_continuous : Continuous (fun w : ℝ × (Space d × ℝ) => shift w.1 w.2) := by
  unfold shift
  fun_prop

def shiftTest (φ : 𝓓(cylinder Ω T, ℝ)) (hs : 0 ≤ s) : 𝓓(beforeFinalTime Ω T, ℝ) := by
  refine ⟨fun z => φ (shift s z), φ.contDiff.comp (by unfold shift; fun_prop), ?_, ?_⟩
  · have he : shift (d := d) s = Homeomorph.addRight ((0 : Space d), s) := by
      funext z
      change (z.1, z.2 + s) = (z.1 + 0, z.2 + s)
      rw [add_zero]
    rw [he]
    exact φ.hasCompactSupport.comp_homeomorph _
  · have hc : Continuous (shift (d := d) s) := by unfold shift; fun_prop
    intro z hz
    have hz' := φ.tsupport_subset (tsupport_comp_subset_preimage φ hc hz)
    exact ⟨hz'.1, (le_add_of_nonneg_right hs).trans_lt hz'.2.2⟩

theorem shift_dt (φ : 𝓓(cylinder Ω T, ℝ)) (hs : 0 ≤ s) (z : Space d × ℝ) :
    dt (shiftTest φ hs) z = dt φ (shift s z) :=
  deriv_comp_add_const (fun t => φ (z.1, t)) s z.2

theorem shift_dx (φ : 𝓓(cylinder Ω T, ℝ)) (hs : 0 ≤ s) (z : Space d × ℝ) :
    dx (shiftTest φ hs) z = dx φ (shift s z) := rfl

theorem integral_shift_dt (φ : 𝓓(Q, ℝ)) (hh : 0 ≤ h) (z : Space d × ℝ) :
    (∫ s in Ioc 0 h, dt φ (shift s z)) = φ (shift h z) - φ z := by
  have hc : Continuous (fun s => dt φ (shift s z)) :=
    (dt_test_regular φ).1.comp (by unfold shift; fun_prop)
  have he : ∀ s, HasDerivAt (fun t => φ (shift t z)) (dt φ (shift s z)) s := by
    intro s
    rw [dt_test]
    exact ((φ.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s z.1).prodMk ((hasDerivAt_id' s).const_add z.2)))
  rw [← intervalIntegral.integral_of_le hh,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => he s) (hc.intervalIntegrable _ _)]
  simp [shift]

theorem integral_shift_difference [SFinite μ] {u : Space d × ℝ → ℝ}
    (hu : Integrable u μ) (φ : 𝓓(Q, ℝ)) (hh : 0 ≤ h) :
    (∫ s in Ioc 0 h, ∫ z, u z * dt φ (shift s z) ∂μ) =
      ∫ z, u z * (φ (shift h z) - φ z) ∂μ := by
  obtain ⟨C, hC⟩ := (dt_test_regular φ).2.exists_bound_of_continuous (dt_test_regular φ).1
  rw [integral_integral_swap]
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by dsimp only; rw [integral_const_mul, integral_shift_dt φ hh]
  · exact (hu.comp_snd (volume.restrict (Ioc 0 h))).mul_bdd
      ((dt_test_regular φ).1.comp shift_continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => hC (shift w.1 w.2))

end Heat418304
end

open MeasureTheory Set TopologicalSpace
open scoped RealInnerProductSpace Distributions
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {d : ℕ} {Ω : Opens (Space d)} {T s h : ℝ}
  {Q : Opens (Space d × ℝ)} {μ : Measure (Space d × ℝ)}
  {u f : Space d × ℝ → ℝ} {g : Space d → ℝ} {G : Space d × ℝ → Space d}

theorem test_flux_integrable (hG : Integrable G μ) (φ : 𝓓(Q, ℝ)) :
    Integrable (fun z => ⟪G z, dx φ z⟫) μ := by
  obtain ⟨C, hC⟩ := (dx_test_regular φ).2.exists_bound_of_continuous (dx_test_regular φ).1
  refine (hG.norm.mul_const C).mono'
    (hG.1.inner (dx_test_regular φ).1.aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun z => (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (hC z) (norm_nonneg _))

theorem test_time_integrable (hu : Integrable u μ) (φ : 𝓓(Q, ℝ)) :
    Integrable (fun z => u z * dt φ z) μ := by
  obtain ⟨C, hC⟩ := (dt_test_regular φ).2.exists_bound_of_continuous (dt_test_regular φ).1
  exact hu.mul_bdd (dt_test_regular φ).1.aestronglyMeasurable (Filter.Eventually.of_forall hC)

/-- The equation with the time derivative isolated on the left. -/
def shiftRhs (Ω : Opens (Space d)) (T : ℝ) (G : Space d × ℝ → Space d)
    (f : Space d × ℝ → ℝ) (g : Space d → ℝ) (φ : Space d × ℝ → ℝ) (s : ℝ) : ℝ :=
  (∫ z, ⟪G z, dx φ (shift s z)⟫ ∂cylMeasure Ω T) -
    ((∫ z, f z * φ (shift s z) ∂cylMeasure Ω T) +
      ∫ x, g x * φ (x, s) ∂domainMeasure Ω)

theorem weak_difference (hΩ : Bornology.IsBounded (Ω : Set (Space d)))
    (hw : IsWeakSolution Ω T u f g) :
    ∃ G : Space d × ℝ → Space d, HasZeroBoundaryGradient (cylinder Ω T) u G ∧
      ∀ φ : 𝓓(cylinder Ω T, ℝ), ∀ h : ℝ, 0 ≤ h →
        (∫ z, u z * (φ (shift h z) - φ z) ∂cylMeasure Ω T) =
          ∫ s in Ioc 0 h, shiftRhs Ω T G f g φ s := by
  let _ := cylFinite hΩ T
  obtain ⟨G, hG, he⟩ := hw.2.2.2
  have hu : Integrable u (cylMeasure Ω T) := hG.1.integrable (by norm_num)
  have hi : Integrable G (cylMeasure Ω T) := hG.2.1.integrable (by norm_num)
  refine ⟨G, hG, ?_⟩
  intro φ h hh
  rw [← integral_shift_difference hu φ hh]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hx := he (shiftTest φ hs.1.le)
  rw [integral_sub (test_flux_integrable hi _) (test_time_integrable hu _)] at hx
  simp_rw [shift_dx, shift_dt] at hx
  have halg {a b c : ℝ} (e : a - b = c) : b = a - c := by linarith
  have hx' := halg hx
  have he0 (x : Space d) : shiftTest φ hs.1.le (x, 0) = φ (x, s) := by
    change φ (x, 0 + s) = _
    rw [zero_add]
  simp_rw [he0] at hx'
  exact hx'

end Heat418304
end


open MeasureTheory Set TopologicalSpace Real
open scoped RealInnerProductSpace Distributions ContDiff
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {d : ℕ} {Ω : Opens (Space d)} {T h ε : ℝ}

def defect (ε x : ℝ) := x * smoothSign ε x - smoothAbs ε x

theorem smoothAbs_zero (hε : 0 < ε) : smoothAbs ε 0 = 0 := by
  simp [smoothAbs, Real.sqrt_sq hε.le]

theorem defect_zero (hε : 0 < ε) : defect ε 0 = 0 := by
  simp [defect, smoothAbs_zero hε]

theorem shift_chain_point (hε : 0 < ε) (x y a b : ℝ) (hb : 0 ≤ b) :
    x * (smoothSign ε y * b - smoothSign ε x * a) ≤
      smoothAbs ε x * (b - a) + (defect ε y * b - defect ε x * a) := by
  unfold defect
  linarith [mul_le_mul_of_nonneg_right (smoothAbs_difference hε y x) hb]

theorem integral_shift_eq (h : ℝ) (f : Space d × ℝ → ℝ) :
    (∫ z, f (shift h z)) = ∫ z, f z := by
  have he (z : Space d × ℝ) : shift h z = z + (0, h) := by
    simp [shift, Prod.ext_iff]
  simp_rw [he]
  rw [Measure.volume_eq_prod, integral_add_right_eq_self]

theorem shift_compact (h : ℝ) {f : Space d × ℝ → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun z => f (shift h z)) := by
  have he : shift (d := d) h = Homeomorph.addRight ((0 : Space d), h) := by
    funext z
    change (z.1, z.2 + h) = (z.1 + 0, z.2 + h)
    rw [add_zero]
  rw [he]
  exact hf.comp_homeomorph _

theorem discrete_chain (hε : 0 < ε) (φ : 𝓓(cylinder Ω T, ℝ)) (h : ℝ)
    {ψ : Space d × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hn : ∀ z, 0 ≤ ψ z) :
    (∫ z, φ z * (signTest hε φ hψ (shift h z) - signTest hε φ hψ z) ∂cylMeasure Ω T) ≤
      ∫ z, smoothAbs ε (φ z) * (ψ (shift h z) - ψ z) ∂cylMeasure Ω T := by
  let F := fun z => defect ε (φ z) * ψ z
  have hc : Continuous (smoothAbs ε) := by unfold smoothAbs; fun_prop
  have hd : Continuous (defect ε) :=
    (continuous_id.mul (smoothSign_smooth hε).continuous).sub hc
  have hs : Continuous (shift (d := d) h) := by unfold shift; fun_prop
  have hφ := φ.contDiff.continuous
  have hF : Continuous F := (hd.comp hφ).mul hψ.continuous
  have hsF : HasCompactSupport F := (φ.hasCompactSupport.comp_left (defect_zero hε)).mul_right
  have hiF : Integrable F := hF.integrable_of_hasCompactSupport hsF
  have hiS : Integrable (fun z => F (shift h z)) :=
    (hF.comp hs).integrable_of_hasCompactSupport (shift_compact h hsF)
  have hL : Integrable (fun z => φ z * (signTest hε φ hψ (shift h z) - signTest hε φ hψ z)) :=
    (hφ.mul (((signTest hε φ hψ).contDiff.continuous.comp hs).sub
      (signTest hε φ hψ).contDiff.continuous)).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_right
  have hR : Integrable (fun z => smoothAbs ε (φ z) * (ψ (shift h z) - ψ z)) :=
    ((hc.comp hφ).mul ((hψ.continuous.comp hs).sub hψ.continuous)).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.comp_left (smoothAbs_zero hε)).mul_right
  have hzero (z : Space d × ℝ) (hz : z ∉ (cylinder Ω T : Set (Space d × ℝ))) : φ z = 0 := by
    by_contra hne
    exact hz (φ.tsupport_subset (subset_tsupport φ hne))
  unfold cylMeasure
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by rw [hzero z hz, zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => by rw [hzero z hz, smoothAbs_zero hε, zero_mul])]
  have he := integral_mono hL (hR.add (hiS.sub hiF))
    (fun z => shift_chain_point hε (φ z) (φ (shift h z)) (ψ z) _ (hn (shift h z)))
  rw [integral_add' hR (hiS.sub hiF), integral_sub' hiS hiF, integral_shift_eq, sub_self,
    add_zero] at he
  exact he

end Heat418304
end

open MeasureTheory Set TopologicalSpace Real
open scoped RealInnerProductSpace Distributions ContDiff
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {d : ℕ} {Ω : Opens (Space d)} {T h ε C : ℝ} {ψ u f : Space d × ℝ → ℝ}
  {g : Space d → ℝ}

theorem smoothAbs_lipschitz (hε : 0 < ε) (x y : ℝ) :
    |smoothAbs ε x - smoothAbs ε y| ≤ |x - y| := by
  have he (a b : ℝ) : smoothAbs ε a - smoothAbs ε b ≤ |a - b| := by
    refine (smoothAbs_difference hε a b).trans ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (smoothSign_bound hε _)
  exact abs_sub_le_iff.mpr ⟨he x y, (he y x).trans_eq (abs_sub_comm y x)⟩

theorem signTest_bounded (hε : 0 < ε) (φ : 𝓓(cylinder Ω T, ℝ))
    (hψ : ContDiff ℝ ∞ ψ) (hc : ∀ z, |ψ z| ≤ C) (z : Space d × ℝ) :
    |signTest hε φ hψ z| ≤ C := by
  change |smoothSign ε (φ z) * ψ z| ≤ C
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (smoothSign_bound hε _)).trans (hc z)

theorem bounded_shift_difference (h : ℝ) (hc : ∀ z, |ψ z| ≤ C) (z : Space d × ℝ) :
    |ψ (shift h z) - ψ z| ≤ 2 * C := by
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (hc _) (hc _))

theorem shift_product_error {μ : Measure (Space d × ℝ)} {v : Space d × ℝ → ℝ}
    (hu : Integrable u μ) (hv : Integrable v μ) (hψ : Continuous ψ)
    (hc : ∀ z, |ψ z| ≤ C) (h : ℝ) :
    (∫ z, u z * (ψ (shift h z) - ψ z) ∂μ) ≤
      (∫ z, v z * (ψ (shift h z) - ψ z) ∂μ) +
        (∫ z, |u z - v z| ∂μ) * (2 * C) := by
  let D := fun z => ψ (shift h z) - ψ z
  have hm : Continuous D := (hψ.comp (show Continuous (shift h) by unfold shift; fun_prop)).sub hψ
  have he : ∀ᵐ z ∂μ, ‖D z‖ ≤ 2 * C := Filter.Eventually.of_forall (bounded_shift_difference h hc)
  rw [← sub_le_iff_le_add', ← integral_sub (hu.mul_bdd hm.aestronglyMeasurable he)
    (hv.mul_bdd hm.aestronglyMeasurable he)]
  simp_rw [← sub_mul]
  refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans ?_)
  rw [← integral_mul_const]
  refine integral_mono (((hu.sub hv).mul_bdd hm.aestronglyMeasurable he).abs)
    ((hu.sub hv).abs.mul_const _) ?_
  intro z
  simp only [abs_mul]
  exact mul_le_mul_of_nonneg_left (bounded_shift_difference h hc z) (abs_nonneg _)

theorem smoothAbs_integrable {μ : Measure (Space d × ℝ)} (hε : 0 < ε)
    (hu : Integrable u μ) : Integrable (fun z => smoothAbs ε (u z)) μ := by
  have hc : Continuous (smoothAbs ε) := by unfold smoothAbs; fun_prop
  refine hu.abs.mono' (hc.comp_aestronglyMeasurable hu.1) (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (smoothAbs_bounds hε _).1]
  exact (smoothAbs_bounds hε _).2.2

theorem weak_chain (hΩ : Bornology.IsBounded (Ω : Set (Space d))) (hw : IsWeakSolution Ω T u f g) :
    ∃ G : Space d × ℝ → Space d, HasZeroBoundaryGradient (cylinder Ω T) u G ∧
      ∀ (ε h C : ℝ) (hε : 0 < ε), 0 ≤ h → ∀ ψ : Space d × ℝ → ℝ,
      ∀ hψ : ContDiff ℝ ∞ ψ, (∀ z, 0 ≤ ψ z) → (∀ z, |ψ z| ≤ C) →
      ∀ φ : 𝓓(cylinder Ω T, ℝ),
        (∫ s in Ioc 0 h, shiftRhs Ω T G f g (signTest hε φ hψ) s) ≤
          (∫ z, smoothAbs ε (u z) * (ψ (shift h z) - ψ z) ∂cylMeasure Ω T) +
            (∫ z, |u z - φ z| ∂cylMeasure Ω T) * (4 * C) := by
  let _ := cylFinite hΩ T
  obtain ⟨G, hG, he⟩ := weak_difference hΩ hw
  refine ⟨G, hG, ?_⟩
  intro ε h C hε hh ψ hψ hn hc φ
  have hc0 : 0 ≤ C := (abs_nonneg _).trans (hc 0)
  have hu : Integrable u (cylMeasure Ω T) := hG.1.integrable (by norm_num)
  have hφ : Integrable φ (cylMeasure Ω T) :=
    (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).integrableOn
  rw [← he _ _ hh]
  have h1 := shift_product_error hu hφ (signTest hε φ hψ).contDiff.continuous
    (signTest_bounded hε φ hψ hc) h
  have h2 := discrete_chain hε φ h hψ hn
  have h3 := shift_product_error (smoothAbs_integrable hε hφ)
    (smoothAbs_integrable hε hu) hψ.continuous hc h
  have h4 := integral_mono ((smoothAbs_integrable hε hφ).sub (smoothAbs_integrable hε hu)).abs
    (hu.sub hφ).abs (fun z => (smoothAbs_lipschitz hε (φ z) (u z)).trans_eq (abs_sub_comm _ _))
  simp only [Pi.sub_apply] at h4
  linarith only [h1, h2, h3, mul_le_mul_of_nonneg_right h4 hc0]

end Heat418304
end


open MeasureTheory Set TopologicalSpace InnerProductSpace
open scoped RealInnerProductSpace Distributions ContDiff Laplacian
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {d : ℕ} {ψ F : Space d × ℝ → ℝ} {ε : ℝ}
  {Q : Opens (Space d × ℝ)}

def dir (v : Space d) (ψ : Space d × ℝ → ℝ) (z : Space d × ℝ) :=
  fderiv ℝ ψ z (v, 0)

theorem dir_inner (hψ : ContDiff ℝ ∞ ψ) (z : Space d × ℝ) (v : Space d) :
    dir v ψ z = ⟪dx ψ z, v⟫ := by
  unfold dx
  rw [inner_gradient_left]
  have h := ((hψ.differentiable (by simp) z).hasFDerivAt.comp (f := fun x => (x, z.2)) z.1
    (hasFDerivAt_prodMk_left z.1 z.2)).fderiv
  exact (congrArg (fun L : Space d →L[ℝ] ℝ => L v) h).symm

theorem dir_smooth (hψ : ContDiff ℝ ∞ ψ) (v : Space d) :
    ContDiff ℝ ∞ (dir v ψ) := by
  apply contDiff_infty.mpr
  intro n
  exact ((contDiff_infty.mp hψ (n + 1)).fderiv_right
    (m := n) (by simp)).clm_apply contDiff_const

theorem dir_support (hF : HasCompactSupport F) (v : Space d) :
    HasCompactSupport (dir v F) :=
  (hF.fderiv ℝ).comp_left (g := fun L : Space d × ℝ →L[ℝ] ℝ => L (v, 0)) rfl

theorem dir_twice (hψ : ContDiff ℝ ∞ ψ) (v : Space d) (z : Space d × ℝ) :
    dir v (dir v ψ) z =
      iteratedFDeriv ℝ 2 (fun x => ψ (x, z.2)) z.1 ![v, v] := by
  let f := fun x => ψ (x, z.2)
  have hf : ContDiff ℝ ∞ f := hψ.comp (by fun_prop)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z.1 :=
    (((contDiff_infty.mp hf 2).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) _
  have he : (fun x => dir v ψ (x, z.2)) = fun x => fderiv ℝ f x v := by
    funext x
    rw [dir_inner hψ]
    exact inner_gradient_left
  rw [dir_inner (dir_smooth hψ v), dx, inner_gradient_left, he, fderiv_clm_apply hd
    (differentiableAt_const _), fderiv_const_apply, iteratedFDeriv_two_apply]
  simp [f]

def spaceLap (ψ : Space d × ℝ → ℝ) (z : Space d × ℝ) :=
  Δ (fun x : Space d => ψ (x, z.2)) z.1

theorem spaceLap_sum (hψ : ContDiff ℝ ∞ ψ) (z : Space d × ℝ)
    (b : OrthonormalBasis (Fin d) ℝ (Space d)) :
    spaceLap ψ z = ∑ i, dir (b i) (dir (b i) ψ) z := by
  rw [spaceLap, laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [dir_twice hψ]

theorem dir_mul_integrable (hc : ContDiff ℝ ∞ F) (hF : HasCompactSupport F)
    (hψ : ContDiff ℝ ∞ ψ) (v : Space d) :
    Integrable (fun z => dir v F z * dir v ψ z) :=
  ((dir_smooth hc v).continuous.mul (dir_smooth hψ v).continuous).integrable_of_hasCompactSupport
    (dir_support hF v).mul_right

theorem mul_dir_twice_integrable (hc : ContDiff ℝ ∞ F) (hF : HasCompactSupport F)
    (hψ : ContDiff ℝ ∞ ψ) (v : Space d) :
    Integrable (fun z => F z * dir v (dir v ψ) z) :=
  (hc.continuous.mul (dir_smooth (dir_smooth hψ v) v).continuous).integrable_of_hasCompactSupport
    hF.mul_right

theorem dir_ibp (hc : ContDiff ℝ ∞ F) (hF : HasCompactSupport F)
    (hψ : ContDiff ℝ ∞ ψ) (v : Space d) :
    (∫ z, F z * dir v (dir v ψ) z) = - ∫ z, dir v F z * dir v ψ z := by
  have h := dir_smooth hψ v
  rw [Measure.volume_eq_prod]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := F) (g := dir v ψ) (v := (v, 0))
    (dir_mul_integrable hc hF hψ v) (mul_dir_twice_integrable hc hF hψ v)
    ((hc.continuous.mul h.continuous).integrable_of_hasCompactSupport hF.mul_right)
    (fun z _ => hc.differentiable (by simp) z) (fun z _ => h.differentiable (by simp) z)

theorem spatial_ibp (hc : ContDiff ℝ ∞ F) (hF : HasCompactSupport F)
    (hψ : ContDiff ℝ ∞ ψ) :
    (∫ z, F z * spaceLap ψ z) = - ∫ z, ⟪dx F z, dx ψ z⟫ := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have he (z) : ⟪dx F z, dx ψ z⟫ = ∑ i, dir (b i) F z * dir (b i) ψ z := by
    simp_rw [dir_inner hc, dir_inner hψ, real_inner_comm _ (dx ψ z)]
    exact (b.sum_inner_mul_inner _ _).symm
  simp_rw [spaceLap_sum hψ _ b, Finset.mul_sum, he]
  rw [integral_finsetSum _ (fun i _ => mul_dir_twice_integrable hc hF hψ (b i)),
    integral_finsetSum _ (fun i _ => dir_mul_integrable hc hF hψ (b i))]
  simp_rw [dir_ibp hc hF hψ, Finset.sum_neg_distrib]

end Heat418304
end

open MeasureTheory Set TopologicalSpace InnerProductSpace
open scoped RealInnerProductSpace Distributions ContDiff
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {d : ℕ} {ψ : Space d × ℝ → ℝ} {ε : ℝ} {Q : Opens (Space d × ℝ)}

theorem smoothAbs_smooth (hε : 0 < ε) : ContDiff ℝ ∞ (smoothAbs ε) := by
  have h : ContDiff ℝ ∞ (fun x : ℝ => Real.sqrt (x ^ 2 + ε ^ 2)) := by
    apply ContDiff.sqrt (by fun_prop)
    intro x
    positivity
  exact h.sub contDiff_const

def absTest (hε : 0 < ε) (φ : 𝓓(Q, ℝ)) : 𝓓(Q, ℝ) :=
  ⟨fun z => smoothAbs ε (φ z), (smoothAbs_smooth hε).comp φ.contDiff,
    φ.hasCompactSupport.comp_left (smoothAbs_zero hε),
    (tsupport_comp_subset (smoothAbs_zero hε) φ).trans φ.tsupport_subset⟩

theorem absTest_dx (hε : 0 < ε) (φ : 𝓓(Q, ℝ)) (z : Space d × ℝ) :
    dx (absTest hε φ) z = smoothSign ε (φ z) • dx φ z := by
  have hφ : DifferentiableAt ℝ (fun x => φ (x, z.2)) z.1 :=
    (φ.contDiff.differentiable (by simp) _).comp z.1
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have h := (smoothAbs_deriv hε _).comp_hasFDerivAt z.1 hφ.hasFDerivAt
  apply ext_inner_right ℝ
  intro v
  unfold dx
  rw [real_inner_smul_left, inner_gradient_left, inner_gradient_left]
  exact congrArg (fun L : Space d →L[ℝ] ℝ => L v) h.fderiv

theorem test_flux_integrable_left (φ : 𝓓(Q, ℝ)) (hψ : ContDiff ℝ ∞ ψ) :
    Integrable (fun z => ⟪dx φ z, dx ψ z⟫) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have he (z) : ⟪dx φ z, dx ψ z⟫ = ∑ i, dir (b i) φ z * dir (b i) ψ z := by
    simp_rw [dir_inner φ.contDiff, dir_inner hψ, real_inner_comm _ (dx ψ z)]
    exact (b.sum_inner_mul_inner _ _).symm
  simp_rw [he]
  exact integrable_finsetSum _ (fun i _ =>
    dir_mul_integrable φ.contDiff φ.hasCompactSupport hψ (b i))

theorem spatial_energy (hε : 0 < ε) (φ : 𝓓(Q, ℝ))
    (hψ : ContDiff ℝ ∞ ψ) (hn : ∀ z, 0 ≤ ψ z) :
    -(∫ z, smoothAbs ε (φ z) * spaceLap ψ z) ≤
      ∫ z, ⟪dx φ z, dx (signTest hε φ hψ) z⟫ := by
  have h := spatial_ibp (absTest hε φ).contDiff (absTest hε φ).hasCompactSupport hψ
  change -(∫ z, absTest hε φ z * spaceLap ψ z) ≤ _
  rw [h, neg_neg]
  refine integral_mono (test_flux_integrable_left _ hψ)
    (test_flux_integrable_left _ (signTest hε φ hψ).contDiff) ?_
  intro z
  dsimp only
  rw [absTest_dx, real_inner_smul_left]
  exact signTest_energy hε φ hψ z (hn z)

theorem signTest_dx_bound (hε : 0 < ε) (φ : 𝓓(Q, ℝ))
    (hψ : ContDiff ℝ ∞ ψ) (z : Space d × ℝ) :
    ‖dx (signTest hε φ hψ) z‖ ≤ ‖dx ψ z‖ + |ψ z| * (ε⁻¹ * ‖dx φ z‖) := by
  rw [signTest_gradient]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (curvature_bounds hε _).1]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (smoothSign_bound hε _))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (curvature_bounds hε _).2
      (norm_nonneg _)) (abs_nonneg _))

end Heat418304
end


open MeasureTheory Set TopologicalSpace Filter Topology
open scoped RealInnerProductSpace Distributions ENNReal
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {d : ℕ} {Ω : Opens (Space d)} {T : ℝ}
  {G : Space d × ℝ → Space d}

theorem shift_preserving (d : ℕ) (s : ℝ) :
    MeasurePreserving (shift (d := d) s) volume volume := by
  have he : shift (d := d) s = fun z => z + (0, s) := by
    funext z
    simp [shift, Prod.ext_iff]
  rw [he, Measure.volume_eq_prod]
  exact measurePreserving_add_right _ _

theorem shift_L2 (hG : MemLp G 2 volume) :
    Tendsto (fun s => eLpNorm (G ∘ shift s - G) 2 volume) (𝓝 0) (𝓝 0) := by
  let A : C(ℝ × (Space d × ℝ), Space d × ℝ) := ⟨_, shift_continuous⟩
  let v := hG.toLp G
  have hc : Continuous (fun s : ℝ => Lp.compMeasurePreserving (shift s)
      (shift_preserving d s) v) :=
    (continuous_const (y := v)).compMeasurePreservingLp A.curry.continuous
      (shift_preserving d) (by norm_num)
  have he (s : ℝ) : Lp.compMeasurePreserving (shift s) (shift_preserving d s) v =
      (hG.comp_measurePreserving (shift_preserving d s)).toLp (G ∘ shift s) := by
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving v (shift_preserving d s)).trans ?_
    exact (hG.coeFn_toLp.comp_tendsto
      (shift_preserving d s).quasiMeasurePreserving.tendsto_ae).trans
        (MemLp.coeFn_toLp _).symm
  have ht := hc.tendsto 0
  simp_rw [he] at ht
  have h0 : G ∘ shift 0 = G := by ext z; simp [shift]
  rw [MemLp.toLp_congr _ hG (Filter.Eventually.of_forall (congrFun h0))] at ht
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).mp ht

def extendedGradient (Ω : Opens (Space d)) (T : ℝ) (G : Space d × ℝ → Space d) :=
  (cylinder Ω T : Set (Space d × ℝ)).indicator G

theorem extendedGradient_mem (hG : MemLp G 2 (cylMeasure Ω T)) :
    MemLp (extendedGradient Ω T G) 2 volume :=
  (memLp_indicator_iff_restrict (cylinder Ω T).isOpen.measurableSet).mpr hG

theorem extendedGradient_shift (hG : MemLp G 2 (cylMeasure Ω T)) :
    Tendsto (fun s => eLpNorm
      (extendedGradient Ω T G ∘ shift (-s) - extendedGradient Ω T G) 2 volume)
      (𝓝 0) (𝓝 0) := by
  have hn : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  exact (shift_L2 (extendedGradient_mem hG)).comp hn

theorem flux_translate (Ω : Opens (Space d)) (T s : ℝ) (G H : Space d × ℝ → Space d) :
    (∫ z, ⟪G z, H (shift s z)⟫ ∂cylMeasure Ω T) =
      ∫ z, ⟪extendedGradient Ω T G (shift (-s) z), H z⟫ := by
  unfold cylMeasure
  rw [← integral_indicator (cylinder Ω T).isOpen.measurableSet,
    ← integral_shift_eq s (fun z => ⟪extendedGradient Ω T G (shift (-s) z), H z⟫)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  have he : shift (-s) (shift s z) = z := by simp [shift]
  dsimp only
  rw [he]
  by_cases hz : z ∈ (cylinder Ω T : Set (Space d × ℝ)) <;>
    simp [extendedGradient, hz]

end Heat418304
end

open MeasureTheory Set TopologicalSpace
open scoped RealInnerProductSpace Distributions ENNReal ContDiff
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {d : ℕ} {Ω : Opens (Space d)} {T : ℝ} {G H J : Space d × ℝ → Space d}
  {ε : ℝ} {ψ : Space d × ℝ → ℝ}

theorem gradient_test_L2 {Q : Opens (Space d × ℝ)} (φ : 𝓓(Q, ℝ)) :
    MemLp (dx φ) 2 volume :=
  (dx_test_regular φ).1.memLp_of_hasCompactSupport (dx_test_regular φ).2

theorem gradient_zero_off {Q : Opens (Space d × ℝ)} (φ : 𝓓(Q, ℝ))
    {z : Space d × ℝ} (hz : z ∉ (Q : Set (Space d × ℝ))) : dx φ z = 0 := by
  have h : z ∉ tsupport φ := fun hx => hz (φ.tsupport_subset hx)
  rw [dx_test]
  dsimp only
  rw [fderiv_of_notMem_tsupport ℝ h]
  simp

theorem gradient_norm_error (G : Space d × ℝ → Space d) (φ : 𝓓(cylinder Ω T, ℝ)) :
    eLpNorm (extendedGradient Ω T G - dx φ) 2 volume =
      eLpNorm (fun z => G z - dx φ z) 2 (cylMeasure Ω T) := by
  unfold cylMeasure
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict (cylinder Ω T).isOpen.measurableSet]
  apply eLpNorm_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  by_cases hz : z ∈ (cylinder Ω T : Set (Space d × ℝ))
  · simp [extendedGradient, hz]
  · simp [extendedGradient, hz, gradient_zero_off φ hz]

theorem flux_pairing (hG : MemLp G 2 volume) (hH : MemLp H 2 volume) :
    (∫ z, ⟪G z, H z⟫) = ⟪hG.toLp G, hH.toLp H⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hG.coeFn_toLp, hH.coeFn_toLp] with z hz hz'
  rw [hz, hz']

theorem flux_error (hG : MemLp G 2 volume) (hH : MemLp H 2 volume) (hJ : MemLp J 2 volume) :
    (∫ z, ⟪G z, J z⟫) - (∫ z, ⟪H z, J z⟫) ≤
      (eLpNorm (H - G) 2 volume).toReal * (eLpNorm J 2 volume).toReal := by
  rw [flux_pairing hG hJ, flux_pairing hH hJ, ← inner_sub_left,
    ← Lp.norm_toLp _ (hH.sub hG), ← Lp.norm_toLp _ hJ, MemLp.toLp_sub hH hG, norm_sub_rev]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact norm_inner_le_norm _ _

theorem shifted_flux_lower (hG : MemLp G 2 (cylMeasure Ω T))
    (hε : 0 < ε) (φ : 𝓓(cylinder Ω T, ℝ))
    (hψ : ContDiff ℝ ∞ ψ) (hn : ∀ z, 0 ≤ ψ z) (s : ℝ) :
    -(∫ z, smoothAbs ε (φ z) * spaceLap ψ z) ≤
      (∫ z, ⟪G z, dx (signTest hε φ hψ) (shift s z)⟫ ∂cylMeasure Ω T) +
      ((eLpNorm (extendedGradient Ω T G ∘ shift (-s) - extendedGradient Ω T G) 2 volume).toReal +
        (eLpNorm (fun z => G z - dx φ z) 2 (cylMeasure Ω T)).toReal) *
          (eLpNorm (dx (signTest hε φ hψ)) 2 volume).toReal := by
  have he := extendedGradient_mem hG
  have hs := he.comp_measurePreserving (shift_preserving d (-s))
  have hj := gradient_test_L2 (signTest hε φ hψ)
  have h1 := flux_error (gradient_test_L2 φ) he hj
  have h2 := flux_error he hs hj
  rw [gradient_norm_error] at h1
  simp only [Function.comp_apply] at h2
  rw [flux_translate]
  linarith only [h1, h2, spatial_energy hε φ hψ hn]

end Heat418304
end

open MeasureTheory Set TopologicalSpace
open scoped RealInnerProductSpace Distributions ENNReal ContDiff
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {d : ℕ} {Ω : Opens (Space d)} {T ε C : ℝ} {G : Space d × ℝ → Space d}

theorem signTest_norm (hε : 0 < ε) (φ : 𝓓(cylinder Ω T, ℝ))
    (ψ : 𝓓((⊤ : Opens (Space d × ℝ)), ℝ)) (hc : ∀ z, |ψ z| ≤ C) :
    (eLpNorm (dx (signTest hε φ ψ.contDiff)) 2 volume).toReal ≤
      (eLpNorm (dx ψ) 2 volume).toReal + C * ε⁻¹ * (eLpNorm (dx φ) 2 volume).toReal := by
  have hc0 : 0 ≤ C := (abs_nonneg _).trans (hc 0)
  let A := fun z => ‖dx ψ z‖
  let B := fun z => ‖dx φ z‖
  let c := C * ε⁻¹
  have hc' : 0 ≤ c := by unfold c; positivity
  have hA : MemLp A 2 volume := (gradient_test_L2 ψ).norm
  have hB : MemLp (c • B) 2 volume := (gradient_test_L2 φ).norm.const_mul c
  have hm : eLpNorm (dx (signTest hε φ ψ.contDiff)) 2 volume ≤
      eLpNorm (A + c • B) 2 volume := by
    apply eLpNorm_mono
    intro z
    refine (signTest_dx_bound hε φ ψ.contDiff z).trans ?_
    rw [Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    simp only [A, B, c, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (hc z) (by positivity)) _
  have he := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨hA.eLpNorm_ne_top, hB.eLpNorm_ne_top⟩)
    (hm.trans (eLpNorm_add_le hA.1 hB.1 (by norm_num)))
  rw [ENNReal.toReal_add hA.eLpNorm_ne_top hB.eLpNorm_ne_top, eLpNorm_const_smul,
    Real.enorm_eq_ofReal hc', ENNReal.toReal_mul, ENNReal.toReal_ofReal hc'] at he
  simpa only [A, B, c, eLpNorm_norm] using he

theorem gradient_norm_bound (hG : MemLp G 2 (cylMeasure Ω T)) (φ : 𝓓(cylinder Ω T, ℝ)) :
    (eLpNorm (dx φ) 2 volume).toReal ≤
      (eLpNorm G 2 (cylMeasure Ω T)).toReal +
        (eLpNorm (fun z => G z - dx φ z) 2 (cylMeasure Ω T)).toReal := by
  have he := extendedGradient_mem hG
  have hi := he.sub (gradient_test_L2 φ)
  have hm := norm_sub_le (he.toLp _) (hi.toLp _)
  rw [MemLp.toLp_sub he (gradient_test_L2 φ), sub_sub_cancel, Lp.norm_toLp, Lp.norm_toLp,
    ← MemLp.toLp_sub he (gradient_test_L2 φ), Lp.norm_toLp, gradient_norm_error] at hm
  simpa only [extendedGradient, eLpNorm_indicator_eq_eLpNorm_restrict
    (cylinder Ω T).isOpen.measurableSet] using hm

end Heat418304
end


open MeasureTheory Set TopologicalSpace Filter Topology
open scoped RealInnerProductSpace Distributions ENNReal ContDiff
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {d : ℕ} {Ω : Opens (Space d)} {T : ℝ} {Q : Opens (Space d × ℝ)}
  {u f : Space d × ℝ → ℝ} {g : Space d → ℝ} {μ : Measure (Space d × ℝ)}

theorem shift_deriv (φ : 𝓓(Q, ℝ)) (z : Space d × ℝ) (s : ℝ) :
    HasDerivAt (fun t => φ (shift t z)) (dt φ (shift s z)) s := by
  rw [dt_test]
  exact ((φ.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s z.1).prodMk ((hasDerivAt_id' s).const_add z.2)))

theorem time_quotient_limit (hu : Integrable u μ) (φ : 𝓓(Q, ℝ)) :
    Tendsto (fun h : ℝ => (∫ z, u z * (φ (shift h z) - φ z) ∂μ) / h)
      (𝓝[>] 0) (𝓝 (∫ z, u z * dt φ z ∂μ)) := by
  obtain ⟨C, hC⟩ := (dt_test_regular φ).2.exists_bound_of_continuous (dt_test_regular φ).1
  let F := fun (h : ℝ) z => u z * (h⁻¹ * (φ (shift h z) - φ z))
  have he (h : ℝ) : (∫ z, u z * (φ (shift h z) - φ z) ∂μ) / h = ∫ z, F h z ∂μ := by
    rw [div_eq_mul_inv, ← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => by dsimp [F]; ring)
  simp_rw [he]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖u z‖ * C) ?_ ?_
    (hu.norm.mul_const _) ?_
  · refine Filter.Eventually.of_forall fun h => hu.1.mul ?_
    have hc : Continuous (shift (d := d) h) := by unfold shift; fun_prop
    exact (continuous_const.mul
      ((φ.contDiff.continuous.comp hc).sub φ.contDiff.continuous)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with h hh
    change 0 < h at hh
    refine Filter.Eventually.of_forall fun z => ?_
    have hb := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := fun t => φ (shift t z)) (fun t _ => (shift_deriv φ z t).differentiableAt)
      (fun t _ => by rw [(shift_deriv φ z t).deriv]; exact hC _) convex_univ
      (mem_univ (0 : ℝ)) (mem_univ h)
    have hz : shift 0 z = z := by simp [shift]
    rw [hz, sub_zero] at hb
    unfold F
    rw [norm_mul, norm_mul, norm_inv]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hh.ne'), mul_comm]
    exact hb
  · refine Filter.Eventually.of_forall fun z => tendsto_const_nhds.mul ?_
    have hd := (shift_deriv φ z 0).tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
    simpa [show shift 0 z = z by simp [shift]] using hd

theorem shifted_pairing_continuous {X : Type*} [MeasurableSpace X]
    {ρ : Measure X} {v : X → ℝ} (hv : Integrable v ρ) (φ : 𝓓(Q, ℝ))
    {κ : ℝ → X → Space d × ℝ} (hm : ∀ s, Measurable (κ s))
    (hc : ∀ x, Continuous fun s => κ s x) :
    Continuous (fun s => ∫ x, v x * φ (κ s x) ∂ρ) := by
  obtain ⟨C, hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.contDiff.continuous
  apply continuous_iff_continuousAt.mpr
  intro t
  refine continuousAt_of_dominated
    (Filter.Eventually.of_forall fun s => hv.1.mul
      (φ.contDiff.continuous.measurable.comp (hm s)).aestronglyMeasurable)
    ?_ (hv.norm.mul_const C) ?_
  · refine Filter.Eventually.of_forall fun s => Filter.Eventually.of_forall fun x => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  · exact Filter.Eventually.of_forall fun x =>
      (continuous_const.mul (φ.contDiff.continuous.comp (hc x))).continuousAt

theorem flux_continuous {G : Space d × ℝ → Space d}
    (hG : Integrable G μ) (φ : 𝓓(Q, ℝ)) :
    Continuous (fun s => ∫ z, ⟪G z, dx φ (shift s z)⟫ ∂μ) := by
  obtain ⟨C, hC⟩ := (dx_test_regular φ).2.exists_bound_of_continuous (dx_test_regular φ).1
  apply continuous_iff_continuousAt.mpr
  intro t
  refine continuousAt_of_dominated ?_ ?_ (hG.norm.mul_const C) ?_
  · refine Filter.Eventually.of_forall fun s => hG.1.inner ?_
    exact ((dx_test_regular φ).1.comp (by unfold shift; fun_prop)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun s => Filter.Eventually.of_forall fun z =>
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
  · refine Filter.Eventually.of_forall fun z => ?_
    have hc : Continuous (fun s => shift s z) := by unfold shift; fun_prop
    exact (continuous_const.inner ((dx_test_regular φ).1.comp hc)).continuousAt

theorem shiftRhs_continuous {G : Space d × ℝ → Space d}
    (hG : Integrable G (cylMeasure Ω T)) (hf : Integrable f (cylMeasure Ω T))
    (hg : Integrable g (domainMeasure Ω)) (φ : 𝓓(Q, ℝ)) :
    Continuous (shiftRhs Ω T G f g φ) :=
  (flux_continuous hG φ).sub ((shifted_pairing_continuous hf φ
    (κ := shift) (by intro s; unfold shift; fun_prop) (by intro z; unfold shift; fun_prop)).add
    (shifted_pairing_continuous hg φ (κ := fun s x => (x, s)) (by intro s; fun_prop)
      (by intro x; fun_prop)))

end Heat418304
end

open MeasureTheory Set TopologicalSpace Filter Topology
open scoped ENNReal

noncomputable section
namespace Heat418304

/-- Passing from integrated difference inequalities to a differential inequality
when the approximation and translation errors can be made small. -/
theorem integral_squeeze {A B L M C : ℝ} {E R D : ℝ → ℝ}
    (hE : Tendsto E (𝓝[>] 0) (𝓝 0)) (hR : Tendsto R (𝓝[>] 0) (𝓝 B))
    (hD : Tendsto (fun h => D h / h) (𝓝[>] 0) (𝓝 L))
    (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hi : ∀ h δ : ℝ, 0 < h → 0 < δ → δ ≤ 1 → ∃ F : ℝ → ℝ, Continuous F ∧
      (∫ s in Ioc 0 h, F s) ≤ D h + δ * C ∧
      ∀ s, A ≤ F s + R s + (E s + δ) * M) :
    A ≤ L + B := by
  have he : ∀ κ : ℝ, 0 < κ → A ≤ L + B + κ * (2 * M + C + 1) := by
    intro κ hk
    have ht : ∀ᶠ s in 𝓝[>] (0 : ℝ), E s < κ ∧ R s < B + κ :=
      ((tendsto_order.mp hE).2 κ hk).and
        ((tendsto_order.mp hR).2 _ (by linarith))
    obtain ⟨b, hb, hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ht
    suffices he' : A - B - κ * (2 * M + C + 1) ≤ L by linarith
    apply ge_of_tendsto hD
    filter_upwards [Ioc_mem_nhdsGT hb] with h hh
    have hh0 : 0 < h := hh.1
    let δ := min (min κ (h * κ)) 1
    have hd : 0 < δ := by unfold δ; positivity
    obtain ⟨F, hf, hF, hA⟩ := hi h δ hh0 hd (min_le_right _ _)
    have hd1 : δ ≤ κ := (min_le_left _ _).trans (min_le_left _ _)
    have hd2 : δ ≤ h * κ := (min_le_left _ _).trans (min_le_right _ _)
    have hlow : ∀ s ∈ Ioc 0 h, A - B - κ - 2 * κ * M ≤ F s := by
      intro s hsh
      have he := hs (show s ∈ Ioc 0 b from ⟨hsh.1, hsh.2.trans hh.2⟩)
      have hle := mul_le_mul_of_nonneg_right (add_le_add he.1.le hd1) hM
      linarith [he.2, hA s]
    have hle : (∫ _ in Ioc 0 h, A - B - κ - 2 * κ * M) ≤ ∫ s in Ioc 0 h, F s :=
      integral_mono_ae (integrable_const _) (hf.intervalIntegrable 0 h).1
        ((ae_restrict_mem measurableSet_Ioc).mono hlow)
    rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hh0.le, smul_eq_mul] at hle
    rw [le_div_iff₀ hh0]
    linarith [mul_le_mul_of_nonneg_right hd2 hC]
  have ht : Tendsto (fun κ => L + B + κ * (2 * M + C + 1)) (𝓝[>] 0) (𝓝 (L + B)) := by
    simpa using (show Continuous (fun κ => L + B + κ * (2 * M + C + 1)) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  exact ge_of_tendsto ht (Eventually.mono (eventually_mem_nhdsWithin) he)

theorem l1_control {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {w : X → ℝ} (hw : MemLp w 2 μ) :
    (∫ x, |w x| ∂μ) ≤ (eLpNorm w 2 μ).toReal *
      (μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)).toReal := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2) hw.1
  have ht : μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top hw.eLpNorm_ne_top ht) h
  rw [ENNReal.toReal_mul, eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm hw.1] at he
  exact he

end Heat418304
end


open MeasureTheory Set TopologicalSpace Filter Topology
open scoped RealInnerProductSpace Distributions ENNReal ContDiff
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {d : ℕ} {Ω : Opens (Space d)} {T ε C : ℝ}
  {u f : Space d × ℝ → ℝ} {g : Space d → ℝ} {G : Space d × ℝ → Space d}

abbrev Probe (d : ℕ) := 𝓓((⊤ : Opens (Space d × ℝ)), ℝ)

theorem spaceLap_regular (ψ : Probe d) :
    Continuous (spaceLap ψ) ∧ HasCompactSupport (spaceLap ψ) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have he : spaceLap ψ = ∑ i, dir (b i) (dir (b i) ψ) := by
    ext z
    rw [spaceLap_sum ψ.contDiff _ b, Finset.sum_apply]
  rw [he]
  generalize (Finset.univ : Finset (Fin d)) = S
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ⟨continuous_const, HasCompactSupport.zero⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ⟨(dir_smooth (dir_smooth ψ.contDiff _) _).continuous.add ih.1,
      (dir_support (dir_support ψ.hasCompactSupport _) _).add ih.2⟩

def dataTerm (Ω : Opens (Space d)) (T : ℝ) (f : Space d × ℝ → ℝ)
    (g : Space d → ℝ) (ψ : Probe d) (s : ℝ) :=
  (∫ z, |f z| * ψ (shift s z) ∂cylMeasure Ω T) +
    ∫ x, |g x| * ψ (x, s) ∂domainMeasure Ω

theorem dataTerm_continuous (hf : Integrable f (cylMeasure Ω T))
    (hg : Integrable g (domainMeasure Ω)) (ψ : Probe d) :
    Continuous (dataTerm Ω T f g ψ) :=
  (shifted_pairing_continuous hf.abs ψ (κ := shift) (by intro s; unfold shift; fun_prop)
    (by intro z; unfold shift; fun_prop)).add
    (shifted_pairing_continuous hg.abs ψ (κ := fun s x => (x, s)) (by intro s; fun_prop)
      (by intro x; fun_prop))

theorem data_comparison {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v : X → ℝ} (hv : Integrable v μ) {κ : X → Space d × ℝ} (hm : Measurable κ)
    (ψ : Probe d) (hn : ∀ z, 0 ≤ ψ z) (hε : 0 < ε) (φ : 𝓓(cylinder Ω T, ℝ)) :
    (∫ x, v x * signTest hε φ ψ.contDiff (κ x) ∂μ) ≤
      ∫ x, |v x| * ψ (κ x) ∂μ := by
  obtain ⟨B, hB⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.contDiff.continuous
  have hC : ∀ z, |ψ z| ≤ B := hB
  refine integral_mono (hv.mul_bdd
    ((signTest hε φ ψ.contDiff).contDiff.continuous.measurable.comp hm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => signTest_bounded hε φ ψ.contDiff hC (κ x)))
    (hv.abs.mul_bdd (ψ.contDiff.continuous.measurable.comp hm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hB (κ x))) ?_
  intro x
  dsimp only
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  change |smoothSign ε (φ (κ x)) * ψ (κ x)| ≤ _
  rw [abs_mul, abs_of_nonneg (hn _)]
  exact mul_le_of_le_one_left (hn _) (smoothSign_bound hε _)

theorem lap_error (hε : 0 < ε) (hu : Integrable u (cylMeasure Ω T)) (ψ : Probe d)
    (hc : ∀ z, ‖spaceLap ψ z‖ ≤ C) (φ : 𝓓(cylinder Ω T, ℝ)) :
    -(∫ z, smoothAbs ε (u z) * spaceLap ψ z ∂cylMeasure Ω T) ≤
      -(∫ z, smoothAbs ε (φ z) * spaceLap ψ z) +
        (∫ z, |u z - φ z| ∂cylMeasure Ω T) * C := by
  have hφ : Integrable φ (cylMeasure Ω T) :=
    (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).integrableOn
  have he : (∫ z, smoothAbs ε (φ z) * spaceLap ψ z ∂cylMeasure Ω T) =
      ∫ z, smoothAbs ε (φ z) * spaceLap ψ z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hz' : φ z = 0 := by
      by_contra hne
      exact hz (φ.tsupport_subset (subset_tsupport φ hne))
    rw [hz', smoothAbs_zero hε, zero_mul]
  rw [← he]
  have halg {a b c : ℝ} (e : b - a ≤ c) : -a ≤ -b + c := by linarith
  apply halg
  have hm := (spaceLap_regular ψ).1.aestronglyMeasurable (μ := cylMeasure Ω T)
  have hb := Filter.Eventually.of_forall (f := ae (cylMeasure Ω T)) hc
  rw [← integral_sub ((smoothAbs_integrable hε hφ).mul_bdd hm hb)
    ((smoothAbs_integrable hε hu).mul_bdd hm hb), ← integral_mul_const]
  simp_rw [← sub_mul]
  refine integral_mono (((smoothAbs_integrable hε hφ).sub
    (smoothAbs_integrable hε hu)).mul_bdd hm hb) ((hu.sub hφ).abs.mul_const _) ?_
  intro z
  dsimp only
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul ((smoothAbs_lipschitz hε _ _).trans_eq (abs_sub_comm _ _))
    (hc z) (abs_nonneg _) (abs_nonneg _)

end Heat418304
end

open MeasureTheory Set TopologicalSpace Filter Topology
open scoped RealInnerProductSpace Distributions ENNReal ContDiff
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {d : ℕ} {Ω : Opens (Space d)} {T ε C : ℝ}
  {u f : Space d × ℝ → ℝ} {g : Space d → ℝ} {G : Space d × ℝ → Space d}

theorem energy_approximation (hΩ : Bornology.IsBounded (Ω : Set (Space d)))
    (hG : HasZeroBoundaryGradient (cylinder Ω T) u G) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ δ : ℝ, 0 < δ → ∃ φ : 𝓓(cylinder Ω T, ℝ),
      (∫ z, |u z - φ z| ∂cylMeasure Ω T) ≤ δ * V ∧
      (eLpNorm (fun z => G z - dx φ z) 2 (cylMeasure Ω T)).toReal ≤ δ := by
  let _ := cylFinite hΩ T
  let μ := cylMeasure Ω T
  let V := (μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨V, hV, ?_⟩
  intro δ hd
  obtain ⟨φ, hφ⟩ := hG.2.2 (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hd)
  have h1 : (eLpNorm (u - ⇑φ) 2 μ).toReal ≤ δ :=
    ENNReal.toReal_le_of_le_ofReal hd.le (le_trans (le_add_right le_rfl) hφ.le)
  have hm : MemLp φ 2 μ :=
    (φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).restrict _
  refine ⟨φ, (l1_control (hG.1.sub hm)).trans (mul_le_mul_of_nonneg_right h1 hV), ?_⟩
  exact ENNReal.toReal_le_of_le_ofReal hd.le (le_trans le_add_self hφ.le)

theorem dataTerm_limit (hf : Integrable f (cylMeasure Ω T)) (hg : Integrable g (domainMeasure Ω))
    (ψ : Probe d) :
    Tendsto (dataTerm Ω T f g ψ) (𝓝[>] 0)
      (𝓝 ((∫ z, |f z| * ψ z ∂cylMeasure Ω T) + ∫ x, |g x| * ψ (x, 0) ∂domainMeasure Ω)) := by
  have he : shift (d := d) 0 = id := by funext z; simp [shift]
  have ht := (dataTerm_continuous hf hg ψ).tendsto 0
  apply tendsto_nhdsWithin_of_tendsto_nhds
  simpa only [dataTerm, he, id_eq] using ht

theorem shiftRhs_lower (hG : MemLp G 2 (cylMeasure Ω T))
    (hf : Integrable f (cylMeasure Ω T)) (hg : Integrable g (domainMeasure Ω))
    (hε : 0 < ε) (ψ : Probe d) (hn : ∀ z, 0 ≤ ψ z)
    (φ : 𝓓(cylinder Ω T, ℝ)) (s : ℝ) :
    -(∫ z, smoothAbs ε (φ z) * spaceLap ψ z) ≤
      shiftRhs Ω T G f g (signTest hε φ ψ.contDiff) s + dataTerm Ω T f g ψ s +
      ((eLpNorm (extendedGradient Ω T G ∘ shift (-s) - extendedGradient Ω T G) 2 volume).toReal +
        (eLpNorm (fun z => G z - dx φ z) 2 (cylMeasure Ω T)).toReal) *
          (eLpNorm (dx (signTest hε φ ψ.contDiff)) 2 volume).toReal := by
  refine (shifted_flux_lower hG hε φ ψ.contDiff hn s).trans (add_le_add_left ?_ _)
  unfold shiftRhs dataTerm
  have halg {a b c d e : ℝ} (h1 : b ≤ d) (h2 : c ≤ e) :
      a ≤ a - (b + c) + (d + e) := by linarith
  exact halg (data_comparison hf (κ := shift s) (by unfold shift; fun_prop) ψ hn hε φ)
    (data_comparison hg (κ := fun x => (x, s)) (by fun_prop) ψ hn hε φ)

end Heat418304
end


open MeasureTheory Set TopologicalSpace Filter Topology
open scoped RealInnerProductSpace Distributions ENNReal ContDiff
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {d : ℕ} {Ω : Opens (Space d)} {T ε : ℝ}
  {u f : Space d × ℝ → ℝ} {g : Space d → ℝ}

set_option maxHeartbeats 1200000 in
theorem regularized_kato (hΩ : Bornology.IsBounded (Ω : Set (Space d)))
    (hw : IsWeakSolution Ω T u f g) (hε : 0 < ε) (ψ : Probe d) (hn : ∀ z, 0 ≤ ψ z) :
    -(∫ z, smoothAbs ε (u z) * spaceLap ψ z ∂cylMeasure Ω T) ≤
      (∫ z, smoothAbs ε (u z) * dt ψ z ∂cylMeasure Ω T) +
        ((∫ z, |f z| * ψ z ∂cylMeasure Ω T) + ∫ x, |g x| * ψ (x, 0) ∂domainMeasure Ω) := by
  let _ := cylFinite hΩ T
  let _ : IsFiniteMeasure (domainMeasure Ω) := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  obtain ⟨G, hG, hc⟩ := weak_chain hΩ hw
  obtain ⟨V, hV, hv⟩ := energy_approximation hΩ hG
  have hu : Integrable u (cylMeasure Ω T) := hG.1.integrable (by norm_num)
  have hi : Integrable G (cylMeasure Ω T) := hG.2.1.integrable (by norm_num)
  have hf : Integrable f (cylMeasure Ω T) := hw.2.1
  have hg : Integrable g (domainMeasure Ω) := hw.1.integrable (by norm_num)
  obtain ⟨C, hC⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.contDiff.continuous
  obtain ⟨D, hD⟩ := (spaceLap_regular ψ).2.exists_bound_of_continuous (spaceLap_regular ψ).1
  have hc0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hd0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  let B := (eLpNorm (dx ψ) 2 volume).toReal +
    C * ε⁻¹ * ((eLpNorm G 2 (cylMeasure Ω T)).toReal + 1)
  have hb : 0 ≤ B := by unfold B; positivity
  let E := fun s => (eLpNorm
    (extendedGradient Ω T G ∘ shift (-s) - extendedGradient Ω T G) 2 volume).toReal
  have he : Tendsto E (𝓝[>] 0) (𝓝 0) := by
    have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (extendedGradient_shift hG.2.1)
    rw [ENNReal.toReal_zero] at ht
    exact tendsto_nhdsWithin_of_tendsto_nhds ht
  refine integral_squeeze he (dataTerm_limit hf hg ψ)
    (time_quotient_limit (smoothAbs_integrable hε hu) ψ)
    (M := B + V * D) (C := V * (4 * C)) (by positivity) (by positivity) ?_
  intro h δ hh hδ hδ1
  obtain ⟨φ, hφ, herr⟩ := hv δ hδ
  let χ := signTest hε φ ψ.contDiff
  refine ⟨shiftRhs Ω T G f g χ, shiftRhs_continuous hi hf hg χ, ?_, ?_⟩
  · refine (hc ε h C hε hh.le ψ ψ.contDiff hn hC φ).trans (add_le_add_right ?_ _)
    rw [← mul_assoc δ V]
    exact mul_le_mul_of_nonneg_right hφ (by positivity)
  intro s
  have h1 := lap_error hε hu ψ hD φ
  have h2 := shiftRhs_lower hG.2.1 hf hg hε ψ hn φ s
  have h3 : (eLpNorm (dx χ) 2 volume).toReal ≤ B := by
    refine (signTest_norm hε φ ψ hC).trans (add_le_add_right ?_ _)
    exact mul_le_mul_of_nonneg_left ((gradient_norm_bound hG.2.1 φ).trans
      (add_le_add_right (herr.trans hδ1) _)) (by positivity)
  have h4 := mul_le_mul (add_le_add_right herr (E s)) h3 ENNReal.toReal_nonneg
    (add_nonneg ENNReal.toReal_nonneg hδ.le)
  have h5 := mul_le_mul_of_nonneg_right hφ hd0
  have h6 := mul_nonneg (show 0 ≤ E s from ENNReal.toReal_nonneg) (mul_nonneg hV hd0)
  dsimp only [E, χ] at h4 h6 ⊢
  linarith only [h1, h2, h4, h5, h6]

end Heat418304
end

open MeasureTheory Set TopologicalSpace Filter Topology
open scoped RealInnerProductSpace Distributions ENNReal ContDiff
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {d : ℕ} {Ω : Opens (Space d)} {T : ℝ}
  {u f : Space d × ℝ → ℝ} {g : Space d → ℝ}

theorem smoothAbs_limit {X : Type*} [MeasurableSpace X] {μ : Measure X} {v w : X → ℝ}
    (hv : Integrable v μ) (hw : AEStronglyMeasurable w μ) {D : ℝ} (hd : ∀ z, ‖w z‖ ≤ D) :
    Tendsto (fun ε : ℝ => ∫ z, smoothAbs ε (v z) * w z ∂μ) (𝓝[>] 0)
      (𝓝 (∫ z, |v z| * w z ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun z => |v z| * D) ?_ ?_
    (hv.abs.mul_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ((smoothAbs_smooth hε).continuous.comp_aestronglyMeasurable hv.1).mul hw
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine Filter.Eventually.of_forall fun z => ?_
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (smoothAbs_bounds hε _).1]
    exact mul_le_mul (smoothAbs_bounds hε _).2.2 (hd _) (norm_nonneg _) (abs_nonneg _)
  · refine Filter.Eventually.of_forall fun z => ?_
    have hc : Continuous (fun ε => smoothAbs ε (v z) * w z) := by unfold smoothAbs; fun_prop
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa [smoothAbs, Real.sqrt_sq_eq_abs] using hc.tendsto 0

/-- Distributional Kato inequality on the ambient space, including time zero. -/
theorem kato (hΩ : Bornology.IsBounded (Ω : Set (Space d)))
    (hw : IsWeakSolution Ω T u f g) (ψ : Probe d) (hn : ∀ z, 0 ≤ ψ z) :
    (∫ z, |u z| * (-dt ψ z - spaceLap ψ z) ∂cylMeasure Ω T) ≤
      (∫ z, |f z| * ψ z ∂cylMeasure Ω T) + ∫ x, |g x| * ψ (x, 0) ∂domainMeasure Ω := by
  let _ := cylFinite hΩ T
  have hu : Integrable u (cylMeasure Ω T) := hw.2.2.2.choose_spec.1.1.integrable (by norm_num)
  obtain ⟨C, hC⟩ := (dt_test_regular ψ).2.exists_bound_of_continuous (dt_test_regular ψ).1
  obtain ⟨D, hD⟩ := (spaceLap_regular ψ).2.exists_bound_of_continuous (spaceLap_regular ψ).1
  have ht := smoothAbs_limit hu (dt_test_regular ψ).1.aestronglyMeasurable hC
  have hl := smoothAbs_limit hu (spaceLap_regular ψ).1.aestronglyMeasurable hD
  have hle := le_of_tendsto_of_tendsto hl.neg
    (ht.add (tendsto_const_nhds (x := (∫ z, |f z| * ψ z ∂cylMeasure Ω T) +
      ∫ x, |g x| * ψ (x, 0) ∂domainMeasure Ω)))
    (eventually_mem_nhdsWithin.mono (fun _ hε => regularized_kato hΩ hw hε ψ hn))
  have hi := test_time_integrable hu.abs ψ
  have hj := hu.abs.mul_bdd (spaceLap_regular ψ).1.aestronglyMeasurable
    (Filter.Eventually.of_forall hD)
  simp_rw [mul_sub, mul_neg]
  have hin : Integrable (fun z => -(|u z| * dt ψ z)) (cylMeasure Ω T) := hi.neg
  rw [integral_sub hin hj, integral_neg]
  linarith only [hle]

end Heat418304
end


open MeasureTheory Set TopologicalSpace Filter Topology Real InnerProductSpace
open scoped RealInnerProductSpace Distributions ContDiff Laplacian ENNReal
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {d : ℕ} {h t : ℝ}

def ramp (h t : ℝ) := smoothTransition (t / h - 1)

theorem ramp_smooth (h : ℝ) : ContDiff ℝ ∞ (ramp h) :=
  smoothTransition.contDiff.comp (by fun_prop)

theorem ramp_deriv_continuous (h : ℝ) : Continuous (deriv (ramp h)) :=
  (contDiff_infty.mp (ramp_smooth h) 1).continuous_deriv (by norm_num)

theorem ramp_zero (hh : 0 < h) (ht : t ≤ h) : ramp h t = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one hh).mpr ht))

theorem ramp_one (hh : 0 < h) (ht : 2 * h ≤ t) : ramp h t = 1 :=
  smoothTransition.one_of_one_le (by
    have hw := (le_div_iff₀ hh).mpr ht
    linarith)

theorem ramp_deriv_nonneg (hh : 0 < h) (t : ℝ) : 0 ≤ deriv (ramp h) t := by
  apply Monotone.deriv_nonneg
  intro x y hxy
  exact smoothTransition.monotone (sub_le_sub (div_le_div_of_nonneg_right hxy hh.le) le_rfl)

theorem ramp_deriv_zero (hh : 0 < h) (ht : t < h) : deriv (ramp h) t = 0 := by
  have he : ramp h =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
    (gt_mem_nhds ht).mono fun _ hx => ramp_zero hh (le_of_lt hx)
  rw [he.deriv_eq, deriv_const]

theorem ramp_deriv_late (hh : 0 < h) (ht : 2 * h < t) : deriv (ramp h) t = 0 := by
  have he : ramp h =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
    (lt_mem_nhds ht).mono fun _ hx => ramp_one hh (le_of_lt hx)
  rw [he.deriv_eq, deriv_const]

def backward (h : ℝ) (z w : Space d × ℝ) :=
  ramp h (z.2 - w.2) * gaussian (z.2 - w.2) (z.1 - w.1)

def averageKernel (h : ℝ) (z : Space d × ℝ) :=
  deriv (ramp h) z.2 * gaussian z.2 z.1

theorem averageKernel_nonneg (hh : 0 < h) (z : Space d × ℝ) : 0 ≤ averageKernel h z := by
  unfold averageKernel
  rcases lt_or_ge z.2 h with ht | ht
  · rw [ramp_deriv_zero hh ht, zero_mul]
  exact mul_nonneg (ramp_deriv_nonneg hh _) (gaussian_pos (hh.trans_le ht) _).le

theorem backward_smooth (hh : 0 < h) (z : Space d × ℝ) : ContDiff ℝ ∞ (backward h z) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases ht : 0 < z.2 - w.2
  · unfold backward gaussian
    apply ContDiffAt.mul ((ramp_smooth h).contDiffAt.comp w (by fun_prop))
    apply ContDiffAt.mul
    · exact ContDiffAt.rpow (by fun_prop) contDiffAt_const (by dsimp; positivity)
    · apply ContDiffAt.exp
      apply ContDiffAt.mul
      · exact (ContDiffAt.inv (by fun_prop) (by dsimp; positivity)).neg
      · exact ContDiffAt.norm_sq ℝ (by fun_prop)
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have hc : Continuous (fun w : Space d × ℝ => z.2 - w.2) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (show z.2 - w.2 < h by linarith))]
      with y hy
    exact (mul_eq_zero_of_left (ramp_zero hh (le_of_lt hy)) _)

theorem backward_nonneg (hh : 0 < h) (z w : Space d × ℝ) : 0 ≤ backward h z w := by
  unfold backward
  by_cases ht : 0 < z.2 - w.2
  · exact mul_nonneg (smoothTransition.nonneg _) (gaussian_pos ht _).le
  rw [ramp_zero hh (by linarith), zero_mul]

theorem backward_le (hh : 0 < h) (z w : Space d × ℝ) :
    ENNReal.ofReal (backward h z w) ≤ kernel (Ioi 0) (z - w) := by
  unfold backward
  by_cases ht : 0 < z.2 - w.2
  · simp only [kernel, Prod.fst_sub, Prod.snd_sub, indicator_of_mem
      (show z.2 - w.2 ∈ Ioi 0 from ht)]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_left (gaussian_pos ht _).le (smoothTransition.le_one _))
  rw [ramp_zero hh (by linarith), zero_mul, ENNReal.ofReal_zero]
  exact bot_le

theorem backward_pde (hh : 0 < h) (z w : Space d × ℝ) :
    -dt (backward h z) w - spaceLap (backward h z) w = averageKernel h (z - w) := by
  have hL : spaceLap (backward h z) w =
      ramp h (z.2 - w.2) * deriv (fun s => gaussian s (z.1 - w.1)) (z.2 - w.2) ∨
      spaceLap (backward h z) w = 0 ∧ z.2 - w.2 ≤ 0 := by
    unfold spaceLap
    let F := fun x => gaussian (z.2 - w.2) (z.1 - x)
    change Δ (ramp h (z.2 - w.2) • F) w.1 = _ ∨ Δ (ramp h (z.2 - w.2) • F) w.1 = _ ∧ _
    have hc : ContDiffAt ℝ 2 F w.1 :=
      (show ContDiff ℝ 2 F by simpa using contDiff_infty.mp (gaussian_smooth (z.2 - w.2) z.1) 2).contDiffAt
    rw [laplacian_smul _ hc, smul_eq_mul]
    by_cases ht : 0 < z.2 - w.2
    · left
      rw [gaussian_heat ht]
    · right
      rw [ramp_zero hh (by linarith), zero_mul]
      exact ⟨rfl, le_of_not_gt ht⟩
  simp only [averageKernel, Prod.fst_sub, Prod.snd_sub]
  by_cases ht : 0 < z.2 - w.2
  · rw [hL.resolve_right (fun hh' => ht.not_ge hh'.2)]
    have ha := ((ramp_smooth h).differentiable (by simp) (z.2 - w.2)).hasDerivAt
    have hb := (gaussian_time ht (z.1 - w.1)).differentiableAt.hasDerivAt
    have hd := (ha.mul hb).comp w.2 ((hasDerivAt_id' w.2).const_sub z.2)
    have he : dt (backward h z) w = _ := hd.deriv
    rw [he]
    ring
  · have hr : z.2 - w.2 < h := by linarith
    have he : (fun s => backward h z (w.1, s)) =ᶠ[𝓝 w.2] fun _ => (0 : ℝ) := by
      filter_upwards [(continuous_const.sub continuous_id).continuousAt.eventually
        (gt_mem_nhds hr)] with s hs
      exact mul_eq_zero_of_left (ramp_zero hh (le_of_lt hs)) _
    have hz : spaceLap (backward h z) w = 0 := by
      rcases hL with hl | hl
      · rw [hl, ramp_zero hh hr.le, zero_mul]
      exact hl.1
    rw [dt, he.deriv_eq, deriv_const, hz, ramp_deriv_zero hh hr]
    ring

end Heat418304
end


open MeasureTheory Set TopologicalSpace Filter Topology Real InnerProductSpace
open scoped RealInnerProductSpace Distributions ContDiff Laplacian ENNReal
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {d : ℕ} {Ω : Opens (Space d)} {T h : ℝ}
  {u f : Space d × ℝ → ℝ} {g : Space d → ℝ}

theorem cutoff_probe (hΩ : Bornology.IsBounded (Ω : Set (Space d)))
    (hh : 0 < h) (z : Space d × ℝ) (T : ℝ) :
    ∃ ψ : Probe d, (∀ w, 0 ≤ ψ w) ∧ (∀ w, ENNReal.ofReal (ψ w) ≤ kernel (Ioi 0) (z - w)) ∧
      ∀ w ∈ (cylinder Ω T : Set (Space d × ℝ)),
        -dt ψ w - spaceLap ψ w = averageKernel h (z - w) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball 0).mp
    (hΩ.prod (Metric.isBounded_Ioo 0 T))
  let b : ContDiffBump (0 : Space d × ℝ) :=
    ⟨max R 1, max R 1 + 1, by positivity, by linarith⟩
  let ψ : Probe d := ⟨fun w => b w * backward h z w, b.contDiff.mul (backward_smooth hh z),
    b.hasCompactSupport.mul_right, subset_univ _⟩
  refine ⟨ψ, fun w => mul_nonneg b.nonneg (backward_nonneg hh z w), fun w =>
    (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (backward_nonneg hh z w)
      b.le_one)).trans (backward_le hh z w), ?_⟩
  intro w hw
  have hb : w ∈ Metric.ball 0 b.rIn :=
    Metric.ball_subset_ball (le_max_left R 1) (hR hw)
  have he : ⇑ψ =ᶠ[𝓝 w] backward h z := by
    filter_upwards [b.eventuallyEq_one_of_mem_ball hb] with y hy
    change b y * backward h z y = _
    rw [hy, Pi.one_apply, one_mul]
  have ht : dt ψ w = dt (backward h z) w :=
    (he.comp_tendsto ((continuous_const (y := w.1)).prodMk continuous_id).continuousAt).deriv_eq
  have hl : spaceLap ψ w = spaceLap (backward h z) w :=
    (laplacian_congr_nhds (he.comp_tendsto
      (continuous_id.prodMk (continuous_const (y := w.2))).continuousAt)).eq_of_nhds
  rw [ht, hl, backward_pde hh]

theorem data_upper {X : Type*} [MeasurableSpace X] {μ : Measure X} (v φ : X → ℝ)
    (K : X → ℝ≥0∞) (hn : ∀ x, 0 ≤ φ x) (hle : ∀ x, ENNReal.ofReal (φ x) ≤ K x) :
    ENNReal.ofReal (∫ x, |v x| * φ x ∂μ) ≤ ∫⁻ x, K x * ENNReal.ofReal |v x| ∂μ := by
  by_cases hi : Integrable (fun x => |v x| * φ x) μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun x => mul_nonneg (abs_nonneg _) (hn x))]
    apply lintegral_mono
    intro x
    dsimp only
    rw [ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
    exact mul_le_mul_left (hle x) _
  rw [integral_undef hi, ENNReal.ofReal_zero]
  exact bot_le

theorem averaged_comparison (hΩ : Bornology.IsBounded (Ω : Set (Space d)))
    (hw : IsWeakSolution Ω T u f g) (hh : 0 < h) (z : Space d × ℝ) :
    (∫⁻ w, ENNReal.ofReal (averageKernel h (z - w)) * ENNReal.ofReal |u w| ∂cylMeasure Ω T) ≤
      sourcePotential Ω T f z + tracePotential Ω g z := by
  let _ := cylFinite hΩ T
  obtain ⟨ψ, hn, hle, he⟩ := cutoff_probe hΩ hh z T
  have hu : Integrable u (cylMeasure Ω T) := hw.2.2.2.choose_spec.1.1.integrable (by norm_num)
  obtain ⟨D, hD⟩ := (spaceLap_regular ψ).2.exists_bound_of_continuous (spaceLap_regular ψ).1
  have hi := test_time_integrable hu.abs ψ
  have hj := hu.abs.mul_bdd (spaceLap_regular ψ).1.aestronglyMeasurable
    (Eventually.of_forall hD)
  have hk : Integrable (fun w => |u w| * (-dt ψ w - spaceLap ψ w)) (cylMeasure Ω T) := by
    simp_rw [mul_sub, mul_neg]
    exact hi.neg.sub hj
  refine le_trans ?_ ((ENNReal.ofReal_le_ofReal (kato hΩ hw ψ hn)).trans
    (ENNReal.ofReal_add_le.trans (add_le_add (data_upper f ψ (sourceK z) hn hle)
      (data_upper g (fun x => ψ (x, 0)) (traceK z) (fun x => hn _) (fun x => hle _)))))
  have hm := ae_restrict_mem (μ := volume) (cylinder Ω T).isOpen.measurableSet
  rw [ofReal_integral_eq_lintegral_ofReal hk (by
    filter_upwards [hm] with w hw'
    simp only [Pi.zero_apply, he w hw']
    exact mul_nonneg (abs_nonneg _) (averageKernel_nonneg hh _))]
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [hm] with w hw'
  rw [he w hw', ENNReal.ofReal_mul (abs_nonneg _), mul_comm]

end Heat418304
end


open MeasureTheory Set TopologicalSpace Filter Topology Real InnerProductSpace
open scoped RealInnerProductSpace Distributions ContDiff Laplacian ENNReal
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {d : ℕ} {h : ℝ} {ρ : Space d × ℝ → ℝ} {C : ℝ}

def weight (h : ℝ) (z : Space d × ℝ) := ENNReal.ofReal (averageKernel h z)

theorem weight_measurable (h : ℝ) : Measurable (weight (d := d) h) :=
  (((ramp_deriv_continuous h).measurable.comp measurable_snd).mul
    gaussian_measurable).ennreal_ofReal

theorem ramp_mass (hh : 0 < h) :
    (∫⁻ t in Ioc 0 (2 * h), ENNReal.ofReal (deriv (ramp h) t)) = 1 := by
  have hi := (ramp_deriv_continuous h).intervalIntegrable (μ := volume) 0 (2 * h)
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1
    (Eventually.of_forall (ramp_deriv_nonneg hh)),
    ← intervalIntegral.integral_of_le (by positivity : 0 ≤ 2 * h),
    intervalIntegral.integral_deriv_eq_sub
      (fun t _ => (ramp_smooth h).differentiable (by simp) t) hi,
    ramp_one hh le_rfl, ramp_zero hh hh.le, sub_zero, ENNReal.ofReal_one]

theorem average_formula (hh : 0 < h) (hc : Continuous ρ) (hn : ∀ z, 0 ≤ ρ z)
    (hb : ∀ z, ‖ρ z‖ ≤ C) :
    (∫⁻ w, weight h w * ENNReal.ofReal (ρ w)) =
      ∫⁻ t in Ioc 0 (2 * h), ENNReal.ofReal (deriv (ramp h) t) *
        ENNReal.ofReal (∫ x, gaussian t x * ρ (x, t)) := by
  rw [Measure.volume_eq_prod, lintegral_prod_symm (fun w => weight h w * ENNReal.ofReal (ρ w))
    ((weight_measurable h).mul hc.measurable.ennreal_ofReal).aemeasurable,
    ← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ Ioc 0 (2 * h)
  · rw [indicator_of_mem ht]
    have hi : Integrable (fun x => gaussian t x * ρ (x,t)) := (gaussian_integrable (d := d) ht.1).mul_bdd
      (hc.comp (continuous_id.prodMk (continuous_const (y := t)))).aestronglyMeasurable
      (Eventually.of_forall fun x => hb (x, t))
    rw [ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun x => mul_nonneg (gaussian_pos ht.1 _).le (hn _)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro x
    simp only [weight, averageKernel,
      ENNReal.ofReal_mul (ramp_deriv_nonneg hh _), ENNReal.ofReal_mul (gaussian_pos ht.1 _).le,
      mul_assoc]
  · have he : deriv (ramp h) t = 0 := by
      rcases le_or_gt t 0 with ht' | ht'
      · exact ramp_deriv_zero hh (ht'.trans_lt hh)
      exact ramp_deriv_late hh (lt_of_not_ge fun hle => ht ⟨ht', hle⟩)
    simp [indicator_of_notMem ht, weight, averageKernel, he]

theorem average_mass (d : ℕ) (hh : 0 < h) : (∫⁻ w : Space d × ℝ, weight h w) = 1 := by
  have he := average_formula (d := d) hh (continuous_const (y := (1 : ℝ)))
    (fun _ => zero_le_one) (C := 1) (fun _ => by simp)
  simp only [ENNReal.ofReal_one, mul_one] at he
  rw [he, ← ramp_mass hh]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [gaussian_mass ht.1, ENNReal.ofReal_one, mul_one]

theorem average_small (hc : Continuous ρ) (hn : ∀ z, 0 ≤ ρ z)
    (hb : ∀ z, ‖ρ z‖ ≤ C) (hz : ρ 0 = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : ℝ, 0 < h ∧ (∫⁻ w, weight h w * ENNReal.ofReal (ρ w)) ≤ ENNReal.ofReal δ := by
  have ht : Tendsto (fun t => ∫ x, gaussian t x * ρ (x, t)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : ρ (0, 0) = 0 := hz
    simpa [h0, gaussian] using gaussian_limit hc hb 0 0
  obtain ⟨b, hb', hsub⟩ :=
    mem_nhdsGT_iff_exists_Ioc_subset.mp ((tendsto_order.mp ht).2 δ hδ)
  have hh : 0 < b / 2 := half_pos hb'
  refine ⟨b/2, hh, ?_⟩
  rw [average_formula hh hc hn hb]
  refine le_trans ?_ (le_of_eq (show
    (∫⁻ t in Ioc 0 (2 * (b/2)), ENNReal.ofReal (deriv (ramp (b/2)) t) *
      ENNReal.ofReal δ) = ENNReal.ofReal δ by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ramp_mass hh, one_mul]))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
  rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at ht'
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_of_lt (hsub ht'))) _

end Heat418304
end


open MeasureTheory Set TopologicalSpace Filter Topology Real InnerProductSpace
open scoped RealInnerProductSpace Distributions ContDiff Laplacian ENNReal
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {d : ℕ} {U : Space d × ℝ → ℝ}

theorem subtract_preserving (w : Space d × ℝ) :
    MeasurePreserving (fun z => z - w) volume volume := by
  simp only [sub_eq_add_neg]
  rw [Measure.volume_eq_prod]
  exact measurePreserving_add_right _ _

def modulus (U : Space d × ℝ → ℝ) (w : Space d × ℝ) :=
  ∫ z, |U z - U (z - w)|

theorem modulus_nonneg (U : Space d × ℝ → ℝ) (w : Space d × ℝ) : 0 ≤ modulus U w :=
  integral_nonneg fun _ => abs_nonneg _

theorem modulus_zero (U : Space d × ℝ → ℝ) : modulus U 0 = 0 := by simp [modulus]

theorem modulus_lintegral (hu : Integrable U) (w : Space d × ℝ) :
    (∫⁻ z, ENNReal.ofReal |U z - U (z - w)|) = ENNReal.ofReal (modulus U w) := by
  have hi : Integrable (fun z => |U z - U (z - w)|) :=
    (hu.sub ((subtract_preserving w).integrable_comp_of_integrable hu)).abs
  exact (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => abs_nonneg _)).symm

theorem modulus_regular (hu : Integrable U) :
    Continuous (modulus U) ∧ ∃ C : ℝ, ∀ w, ‖modulus U w‖ ≤ C := by
  let A : C((Space d × ℝ) × (Space d × ℝ), Space d × ℝ) :=
    ⟨fun p => p.2 - p.1, by fun_prop⟩
  let v := (memLp_one_iff_integrable.mpr hu).toLp U
  let F := fun w => Lp.compMeasurePreserving (fun z => z - w) (subtract_preserving w) v
  have hc : Continuous F :=
    (continuous_const (y := v)).compMeasurePreservingLp A.curry.continuous
      subtract_preserving (by norm_num)
  have he : modulus U = fun w => ‖v - F w‖ := by
    funext w
    have hp := subtract_preserving w
    have hv : F w = ((memLp_one_iff_integrable.mpr hu).comp_measurePreserving hp).toLp (U ∘ fun z => z - w) := by
      apply Lp.ext
      refine (Lp.coeFn_compMeasurePreserving v hp).trans ?_
      exact ((memLp_one_iff_integrable.mpr hu).coeFn_toLp.comp_tendsto hp.quasiMeasurePreserving.tendsto_ae).trans
        (MemLp.coeFn_toLp _).symm
    unfold v
    rw [hv, ← MemLp.toLp_sub, Lp.norm_toLp, eLpNorm_one_eq_lintegral_enorm,
      ← integral_norm_eq_lintegral_enorm (hu.sub (hp.integrable_comp_of_integrable hu)).1]
    rfl
  rw [he]
  refine ⟨(continuous_const.sub hc).norm, ‖v‖ + ‖v‖, fun w => ?_⟩
  rw [norm_norm]
  exact (norm_sub_le v (F w)).trans (add_le_add le_rfl (Lp.norm_compMeasurePreserving v
    (subtract_preserving w)).le)

end Heat418304
end


open MeasureTheory Set TopologicalSpace Filter Topology Real InnerProductSpace
open scoped RealInnerProductSpace Distributions ContDiff Laplacian ENNReal
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {d : ℕ} {U : Space d × ℝ → ℝ}

theorem null_of_small_majorants {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (F : X → ℝ≥0∞) (h : ∀ δ : ℝ, 0 < δ → ∃ E : X → ℝ≥0∞,
      Measurable E ∧ F ≤ E ∧ (∫⁻ z, E z ∂μ) ≤ ENNReal.ofReal δ) :
    ∀ᵐ z ∂μ, F z = 0 := by
  have hn : ∀ᵐ z ∂μ, ∀ n : ℕ, F z < (n : ℝ≥0∞)⁻¹ := by
    rw [ae_all_iff]
    intro n
    rw [ae_iff]
    let c := (n : ℝ≥0∞)⁻¹
    have hc : c ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    apply (mul_eq_zero.mp (show c * μ {z | ¬ F z < c} = 0 from ?_)).resolve_left hc
    by_contra hpos
    obtain ⟨δ, _, hd, he⟩ := ENNReal.lt_iff_exists_real_btwn.mp (pos_iff_ne_zero.mpr hpos)
    obtain ⟨E, hm, hf, hi⟩ := h δ (ENNReal.ofReal_pos.mp hd)
    exact he.not_ge ((mul_le_mul_right (measure_mono (show
      {z | ¬ F z < c} ⊆ {z | c ≤ E z} from fun z hz => (not_lt.mp hz).trans (hf z))) c).trans
        ((mul_meas_ge_le_lintegral hm c).trans hi))
  filter_upwards [hn] with z hz
  by_contra he
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt he
  exact hn.not_ge (hz n).le

def discrepancy (U : Space d × ℝ → ℝ) (h : ℝ) (z w : Space d × ℝ) :=
  weight h w * ENNReal.ofReal |U z - U (z - w)|

theorem discrepancy_measurable (hm : Measurable U) (h : ℝ) :
    Measurable (Function.uncurry (discrepancy U h)) := by
  unfold Function.uncurry discrepancy
  exact ((weight_measurable h).comp measurable_snd).mul
    ((hm.comp measurable_fst).sub (hm.comp (measurable_fst.sub measurable_snd))).abs.ennreal_ofReal

theorem discrepancy_integral (hm : Measurable U) (hu : Integrable U) (h : ℝ) :
    (∫⁻ z, ∫⁻ w, discrepancy U h z w) =
      ∫⁻ w, weight h w * ENNReal.ofReal (modulus U w) := by
  rw [lintegral_lintegral_swap (discrepancy_measurable hm h).aemeasurable]
  apply lintegral_congr
  intro w
  unfold discrepancy
  rw [lintegral_const_mul' _ _ (show weight h w ≠ ⊤ from ENNReal.ofReal_ne_top),
    modulus_lintegral hu]

theorem ae_of_average_bound (hm : Measurable U) (hu : Integrable U)
    (V : Space d × ℝ → ℝ≥0∞)
    (hle : ∀ h : ℝ, 0 < h → ∀ z, (∫⁻ w, weight h w * ENNReal.ofReal (U (z - w))) ≤ V z) :
    ∀ᵐ z, ENNReal.ofReal (U z) ≤ V z := by
  obtain ⟨hc, C, hb⟩ := modulus_regular hu
  simp_rw [← tsub_eq_zero_iff_le]
  apply null_of_small_majorants
  intro δ hδ
  obtain ⟨h, hh, hδ'⟩ := average_small hc (modulus_nonneg U) hb (modulus_zero U) hδ
  refine ⟨fun z => ∫⁻ w, discrepancy U h z w,
    (discrepancy_measurable hm h).lintegral_prod_right, ?_, (discrepancy_integral hm hu h).le.trans hδ'⟩
  intro z
  apply tsub_le_iff_left.mpr
  refine le_trans ?_ (add_le_add (hle h hh z) le_rfl)
  have ha : Measurable (fun w => weight h w * ENNReal.ofReal (U (z - w))) :=
    (weight_measurable h).mul (hm.comp (measurable_const.sub measurable_id)).ennreal_ofReal
  have he : ENNReal.ofReal (U z) = ∫⁻ w : Space d × ℝ, weight h w * ENNReal.ofReal (U z) := by
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, average_mass d hh, one_mul]
  rw [he, ← lintegral_add_left ha]
  apply lintegral_mono
  intro w
  dsimp only [discrepancy]
  rw [← mul_add]
  apply mul_le_mul_right
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  linarith only [le_abs_self (U z - U (z - w))]

end Heat418304
end


open MeasureTheory Set TopologicalSpace Filter Topology Real InnerProductSpace
open scoped RealInnerProductSpace Distributions ContDiff Laplacian ENNReal
open OMA.S_mo_418304

noncomputable section
namespace Heat418304

variable {d : ℕ} {Ω : Opens (Space d)} {T h : ℝ}
  {u f : Space d × ℝ → ℝ} {g : Space d → ℝ}

/-- Convolve the zero extension, using a measurable representative on the cylinder. -/
theorem restrict_average {Q : Set (Space d × ℝ)} (hQ : MeasurableSet Q)
    (v : Space d × ℝ → ℝ) (he : u =ᵐ[volume.restrict Q] v)
    (h : ℝ) (z : Space d × ℝ) :
    (∫⁻ w, weight h w * ENNReal.ofReal (Q.indicator (fun a => |v a|) (z - w))) =
      ∫⁻ w in Q, ENNReal.ofReal (averageKernel h (z - w)) * ENNReal.ofReal |u w| := by
  rw [← lag_integral (fun w => weight h w *
    ENNReal.ofReal (Q.indicator (fun a => |v a|) (z - w))) z]
  simp only [sub_sub_cancel]
  refine Eq.trans (b := ∫⁻ w in Q, weight h (z - w) * ENNReal.ofReal |v w|) ?_ ?_
  · rw [← lintegral_indicator hQ]
    apply lintegral_congr
    intro w
    by_cases hw : w ∈ Q
    · simp [hw]
    · simp [hw]
  · apply lintegral_congr_ae
    filter_upwards [he] with w hw
    rw [hw]
    rfl

/-- Comparison with the positive heat potentials on every bounded open set. -/
theorem comparison (hΩ : Bornology.IsBounded (Ω : Set (Space d)))
    (hw : IsWeakSolution Ω T u f g) : Dominated Ω T u f g := by
  let _ := cylFinite hΩ T
  have hu : Integrable u (cylMeasure Ω T) := hw.2.2.2.choose_spec.1.1.integrable (by norm_num)
  let Q := (cylinder Ω T : Set (Space d × ℝ))
  have hQ : MeasurableSet Q := (cylinder Ω T).isOpen.measurableSet
  let v := hu.1.mk u
  have he : u =ᵐ[volume.restrict Q] v := hu.1.ae_eq_mk
  let U := Q.indicator (fun w => |v w|)
  have hm : Measurable U := hu.1.stronglyMeasurable_mk.measurable.abs.indicator hQ
  have hi : Integrable U := (integrable_indicator_iff hQ).mpr (hu.congr he).abs
  have hb := ae_of_average_bound hm hi (fun z => sourcePotential Ω T f z + tracePotential Ω g z)
    (fun h hh z => (restrict_average hQ v he h z).le.trans (averaged_comparison hΩ hw hh z))
  filter_upwards [ae_restrict_of_ae (s := Q) hb, ae_restrict_mem hQ, he] with z hz hzQ hez
  rw [hez, ← indicator_of_mem hzQ (fun w => |v w|)]
  exact hz

end Heat418304
end

theorem OMA.solution : type_of% @OMA.S_mo_418304.main :=
  Heat418304.reduce_to_comparison fun _ _ _ _ hΩ _ _ _ _ _ hw => Heat418304.comparison hΩ hw
