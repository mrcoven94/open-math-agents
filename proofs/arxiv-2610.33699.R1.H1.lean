import OMAReductions.R_arxiv_2610_33699_R1

namespace StirlingFractionalThreshold

open Filter Set MeasureTheory OMA.S_arxiv_2610_33699
open scoped ContDiff Nat Topology

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b56f7b7c224a079c0d7aa4a41e2985628bc5e8bb/proofs/arxiv-2610.33699.lean#L49-L256 (via LTS Wiki)
/-! ### Section 1: Parametric Laplace transforms, CM closure, and Post-Widder concentration -/

private noncomputable def laplace (phi : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), phi t * Real.exp (-x * t)

private noncomputable def laplacePow (phi : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), (-t) ^ k * phi t * Real.exp (-x * t)

private def LaplaceBound (phi : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable phi (volume.restrict (Ioi (0 : ℝ))) ∧
    ∀ (k : ℕ) (a : ℝ), 0 < a →
      IntegrableOn (fun t : ℝ => t ^ k * ‖phi t‖ * Real.exp (-a * t)) (Ioi 0)

private lemma integral_pow_mul_exp_neg (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-a * t) = (k ! : ℝ) / a ^ (k + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (r := a) (by positivity) ha
  have hcongr : ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-a * t) =
      ∫ t in Ioi (0 : ℝ), t ^ ((k : ℝ) + 1 - 1) * Real.exp (-(a * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [add_sub_cancel_right, Real.rpow_natCast (x := t), neg_mul]
  rw [hcongr, h, Real.Gamma_nat_eq_factorial, one_div, Real.inv_rpow ha.le,
    show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast, inv_mul_eq_div]

private lemma integrableOn_pow_mul_exp_neg (k : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-a * t)) (Ioi 0) := by
  by_contra h
  have h0 : ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-a * t) = 0 := integral_undef h
  rw [integral_pow_mul_exp_neg k ha] at h0
  have hpos : (0 : ℝ) < (k ! : ℝ) / a ^ (k + 1) := by positivity
  exact hpos.ne' h0

private lemma integrableOn_rpow_mul_exp_neg {s a : ℝ} (hs : -1 < s) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ s * Real.exp (-a * t)) (Ioi 0) := by
  by_contra h
  have h0 : ∫ t in Ioi (0 : ℝ), t ^ s * Real.exp (-a * t) = 0 := integral_undef h
  have heq : ∫ t in Ioi (0 : ℝ), t ^ s * Real.exp (-a * t) =
      (1 / a) ^ (s + 1) * Real.Gamma (s + 1) := by
    rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) ha]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [add_sub_cancel_right, neg_mul]
  rw [heq] at h0
  have hpos : 0 < (1 / a) ^ (s + 1) * Real.Gamma (s + 1) :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos (by linarith))
  exact hpos.ne' h0

private lemma laplaceBound_of_le_pow {phi : ℝ → ℝ}
    (hm : AEStronglyMeasurable phi (volume.restrict (Ioi (0 : ℝ))))
    {C : ℝ} {p : ℕ} (_hC : 0 ≤ C) (hb : ∀ t : ℝ, 0 < t → |phi t| ≤ C * (1 + t ^ p)) :
    LaplaceBound phi := by
  refine ⟨hm, fun k a ha => ?_⟩
  have hdom : IntegrableOn
      (fun t : ℝ => C * (t ^ k * Real.exp (-a * t)) + C * (t ^ (k + p) * Real.exp (-a * t)))
      (Ioi 0) :=
    ((integrableOn_pow_mul_exp_neg k ha).const_mul C).add
      ((integrableOn_pow_mul_exp_neg (k + p) ha).const_mul C)
  refine hdom.mono' ?_ ?_
  · exact (((measurable_id.pow_const k).aestronglyMeasurable.mul hm.norm).mul
      ((measurable_id.const_mul (-a)).exp.aestronglyMeasurable))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hnn : 0 ≤ t ^ k * ‖phi t‖ * Real.exp (-a * t) := by positivity
    rw [Real.norm_of_nonneg hnn, Real.norm_eq_abs]
    have h1 := mul_le_mul_of_nonneg_left (hb t ht0) (show 0 ≤ t ^ k from by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-a * t)).le
    calc t ^ k * |phi t| * Real.exp (-a * t)
        ≤ t ^ k * (C * (1 + t ^ p)) * Real.exp (-a * t) := h2
      _ = C * (t ^ k * Real.exp (-a * t)) + C * (t ^ (k + p) * Real.exp (-a * t)) := by
          rw [pow_add]; ring

private lemma integrableOn_laplacePow {phi : ℝ → ℝ} (hphi : LaplaceBound phi) (k : ℕ)
    {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => (-t) ^ k * phi t * Real.exp (-x * t)) (Ioi 0) := by
  refine (hphi.2 k x hx).mono' ?_ ?_
  · exact (((measurable_id.neg.pow_const k).aestronglyMeasurable.mul hphi.1).mul
      ((measurable_id.const_mul (-x)).exp.aestronglyMeasurable))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [norm_mul, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg ht.le,
      Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma hasDerivAt_laplacePow {phi : ℝ → ℝ} (hphi : LaplaceBound phi) (k : ℕ)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (laplacePow phi k) (laplacePow phi (k + 1) x) x := by
  have hx2 : 0 < x / 2 := half_pos hx
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun y t => (-t) ^ k * phi t * Real.exp (-y * t))
    (F' := fun y t => (-t) ^ (k + 1) * phi t * Real.exp (-y * t))
    (x₀ := x) (s := Ioi (x / 2))
    (bound := fun t => t ^ (k + 1) * ‖phi t‖ * Real.exp (-(x / 2) * t))
    (Ioi_mem_nhds (by linarith)) ?_ (integrableOn_laplacePow hphi k hx)
    (integrableOn_laplacePow hphi (k + 1) hx).aestronglyMeasurable ?_ (hphi.2 (k + 1) _ hx2) ?_).2
  · exact Filter.Eventually.of_forall fun y =>
      (((measurable_id.neg.pow_const k).aestronglyMeasurable.mul hphi.1).mul
        ((measurable_id.const_mul (-y)).exp.aestronglyMeasurable))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) y (hy : x / 2 < y)
    rw [norm_mul, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg ht.le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ y _
    have hd : HasDerivAt (fun z : ℝ => Real.exp (-z * t)) ((-t) * Real.exp (-y * t)) y :=
      (((hasDerivAt_neg y).mul_const t).exp).congr_deriv (by ring)
    refine (hd.const_mul ((-t) ^ k * phi t)).congr_deriv ?_
    rw [pow_succ]; ring

private lemma contDiffOn_laplacePow {phi : ℝ → ℝ} (hphi : LaplaceBound phi) :
    ∀ (n k : ℕ), ContDiffOn ℝ n (laplacePow phi k) (Ioi 0)
  | 0, k => contDiffOn_zero.mpr fun x (hx : 0 < x) =>
      (hasDerivAt_laplacePow hphi k hx).continuousAt.continuousWithinAt
  | n + 1, k => by
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 from rfl,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun x (hx : 0 < x) =>
        (hasDerivAt_laplacePow hphi k hx).differentiableAt.differentiableWithinAt,
        fun h => by simp at h, ?_⟩
      exact (contDiffOn_laplacePow hphi n (k + 1)).congr fun x (hx : 0 < x) =>
        (hasDerivAt_laplacePow hphi k hx).deriv

private lemma contDiffOn_laplace {phi : ℝ → ℝ} (hphi : LaplaceBound phi) :
    ContDiffOn ℝ ∞ (laplace phi) (Ioi 0) := by
  have heq : laplace phi = laplacePow phi 0 := by ext x; simp [laplace, laplacePow]
  rw [heq, contDiffOn_infty]
  exact fun n => contDiffOn_laplacePow hphi n 0

private lemma iteratedDeriv_laplacePow {phi : ℝ → ℝ} (hphi : LaplaceBound phi) :
    ∀ (j k : ℕ) {x : ℝ}, 0 < x → iteratedDeriv j (laplacePow phi k) x = laplacePow phi (k + j) x
  | 0, k, _, _ => by simp
  | j + 1, k, x, hx => by
      rw [iteratedDeriv_succ']
      have hev : deriv (laplacePow phi k) =ᶠ[𝓝 x] laplacePow phi (k + 1) := by
        filter_upwards [Ioi_mem_nhds hx] with y hy using (hasDerivAt_laplacePow hphi k hy).deriv
      rw [hev.iteratedDeriv_eq, iteratedDeriv_laplacePow hphi j (k + 1) hx, add_right_comm,
        add_assoc]

private lemma neg_one_pow_iteratedDeriv_laplace {phi : ℝ → ℝ} (hphi : LaplaceBound phi) (j : ℕ)
    {x : ℝ} (hx : 0 < x) :
    (-1 : ℝ) ^ j * iteratedDeriv j (laplace phi) x =
      ∫ t in Ioi (0 : ℝ), t ^ j * phi t * Real.exp (-x * t) := by
  have heq : laplace phi = laplacePow phi 0 := by ext y; simp [laplace, laplacePow]
  rw [heq, iteratedDeriv_laplacePow hphi j 0 hx, zero_add, laplacePow, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have : (-1 : ℝ) ^ j * (-t) ^ j = t ^ j := by rw [← mul_pow]; ring_nf
  rw [← mul_assoc, ← mul_assoc, this]

private lemma completelyMonotone_of_eqOn_laplace {f phi : ℝ → ℝ} (hphi : LaplaceBound phi)
    (hnn : ∀ t : ℝ, 0 < t → 0 ≤ phi t) (heq : EqOn f (laplace phi) (Ioi 0)) :
    CompletelyMonotone f := by
  refine ⟨(contDiffOn_laplace hphi).congr heq, fun j x hx => ?_⟩
  have hev : f =ᶠ[𝓝 x] laplace phi := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using heq hy
  rw [hev.iteratedDeriv_eq, neg_one_pow_iteratedDeriv_laplace hphi j hx]
  refine setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) => ?_
  exact mul_nonneg (mul_nonneg (pow_nonneg ht.le j) (hnn t ht)) (Real.exp_pos _).le

private lemma completelyMonotone_rpow_neg {α : ℝ} (hα : 0 < α) :
    CompletelyMonotone (fun x : ℝ => x ^ (-α)) := by
  refine ⟨contDiffOn_id.rpow_const_of_ne fun x (hx : 0 < x) => hx.ne', fun j => ?_⟩
  suffices h : ∀ (β : ℝ), 0 < β → ∀ x : ℝ, 0 < x →
      iteratedDeriv j (fun y : ℝ => y ^ (-β)) x =
        (-1 : ℝ) ^ j * (∏ i ∈ Finset.range j, (β + (i : ℝ))) * x ^ (-β - (j : ℝ)) by
    intro x hx
    rw [h α hα x hx, ← mul_assoc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    exact mul_nonneg (Finset.prod_nonneg fun i _ => by positivity) (Real.rpow_pos_of_pos hx _).le
  induction j with
  | zero => intro β _ x _; simp
  | succ j ih =>
      intro β hβ x hx
      rw [iteratedDeriv_succ']
      have hev : deriv (fun y : ℝ => y ^ (-β)) =ᶠ[𝓝 x] fun y : ℝ => (-β) * y ^ (-(β + 1)) := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        simpa [neg_add_rev, sub_eq_add_neg, add_comm] using (Real.hasDerivAt_rpow_const
          (p := -β) (Or.inl hy.ne')).deriv
      rw [hev.iteratedDeriv_eq, iteratedDeriv_const_mul_field, ih (β + 1) (by linarith) x hx,
        Finset.prod_range_succ']
      push_cast
      have hsub : -(β + 1) - (j : ℝ) = -β - ((j : ℝ) + 1) := by ring
      have hprod : ∏ k ∈ Finset.range j, (β + 1 + (k : ℝ)) =
          ∏ k ∈ Finset.range j, (β + ((k : ℝ) + 1)) :=
        Finset.prod_congr rfl fun k _ => by ring
      rw [hsub, hprod, pow_succ]
      ring

private lemma completelyMonotone_mul {f g : ℝ → ℝ}
    (hf : CompletelyMonotone f) (hg : CompletelyMonotone g) :
    CompletelyMonotone (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1, fun j x hx => ?_⟩
  have hfx : ContDiffAt ℝ j f x :=
    (hf.1.contDiffAt (Ioi_mem_nhds hx)).of_le (by exact_mod_cast le_top)
  have hgx : ContDiffAt ℝ j g x :=
    (hg.1.contDiffAt (Ioi_mem_nhds hx)).of_le (by exact_mod_cast le_top)
  rw [show (fun x => f x * g x) = f * g from rfl, iteratedDeriv_mul hfx hgx, Finset.mul_sum]
  refine Finset.sum_nonneg fun i hi => ?_
  have hij : i ≤ j := Finset.mem_range_succ_iff.mp hi
  have hsign : (-1 : ℝ) ^ j = (-1 : ℝ) ^ i * (-1 : ℝ) ^ (j - i) := by
    rw [← pow_add, Nat.add_sub_of_le hij]
  have hrew : (-1 : ℝ) ^ j * ((j.choose i : ℝ) * iteratedDeriv i f x * iteratedDeriv (j - i) g x) =
      (j.choose i : ℝ) * ((-1 : ℝ) ^ i * iteratedDeriv i f x) *
        ((-1 : ℝ) ^ (j - i) * iteratedDeriv (j - i) g x) := by
    rw [hsign]; ring
  rw [hrew]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hf.2 i x hx)) (hg.2 (j - i) x hx)

private lemma completelyMonotone_congr {f g : ℝ → ℝ} (h : EqOn f g (Ioi 0))
    (hf : CompletelyMonotone f) : CompletelyMonotone g := by
  refine ⟨hf.1.congr h.symm, fun j x hx => ?_⟩
  have hev : g =ᶠ[𝓝 x] f := by filter_upwards [Ioi_mem_nhds hx] with y hy using (h hy).symm
  rw [hev.iteratedDeriv_eq]
  exact hf.2 j x hx

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b56f7b7c224a079c0d7aa4a41e2985628bc5e8bb/proofs/arxiv-2610.33699.lean#L284-L1688 (via LTS Wiki)
private lemma integrable_laplace_moment {g : ℝ → ℝ} (hg : LaplaceBound g)
    (k : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => t ^ k * g t * Real.exp (-x * t)) (Ioi 0) := by
  refine IntegrableOn.congr_fun ((integrableOn_laplacePow hg k hx).const_mul ((-1 : ℝ) ^ k))
    (fun t _ => ?_) measurableSet_Ioi
  have hsign : (-1 : ℝ) ^ k * (-t) ^ k = t ^ k := by rw [← mul_pow]; ring_nf
  rw [← mul_assoc, ← mul_assoc, hsign]

/-- Gamma moments of a density that is negative at the center are eventually negative. -/
private lemma eventually_negative_laplace_moment {Ψ : ℝ → ℝ}
    (hcont : ContinuousOn Ψ (Ioi 0)) {M : ℝ} (hM : 0 ≤ M)
    (hlin : ∀ t : ℝ, 0 < t → |Ψ t| ≤ M * (1 + t))
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hneg : Ψ t₀ < 0) :
    ∀ᶠ k : ℕ in atTop,
      (∫ t in Ioi (0 : ℝ), t ^ k * Ψ t * Real.exp (-((k : ℝ) / t₀) * t)) < 0 := by
  have hΨ : LaplaceBound Ψ :=
    laplaceBound_of_le_pow (hcont.aestronglyMeasurable measurableSet_Ioi) (p := 1) hM fun t ht => by
      simpa using hlin t ht
  set η : ℝ := -Ψ t₀ / 2
  have hη : 0 < η := by simp only [η]; linarith
  have hnhds : Ψ ⁻¹' Iio (-η) ∈ 𝓝 t₀ :=
    (hcont.continuousAt (Ioi_mem_nhds ht₀)).preimage_mem_nhds
      (Iio_mem_nhds (by simp only [η]; linarith))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  set K : ℝ := (M + η) / δ ^ 2
  have hK : 0 ≤ K := by positivity
  have hpwise : ∀ t : ℝ, 0 < t → Ψ t ≤ -η + K * (t - t₀) ^ 2 * (1 + t) := by
    intro t ht
    by_cases hd : |t - t₀| < δ
    · have ht' : Ψ t < -η := hball (by simpa [Real.dist_eq] using hd)
      have hterm : 0 ≤ K * (t - t₀) ^ 2 * (1 + t) := by positivity
      linarith
    · push Not at hd
      have hsq : δ ^ 2 ≤ (t - t₀) ^ 2 := by
        rw [← sq_abs (t - t₀)]
        exact pow_le_pow_left₀ hδ.le hd 2
      have h1 : 1 ≤ (t - t₀) ^ 2 / δ ^ 2 := (one_le_div (sq_pos_of_pos hδ)).mpr hsq
      have h2 : M + η ≤ K * (t - t₀) ^ 2 := by
        have : K * (t - t₀) ^ 2 = (M + η) * ((t - t₀) ^ 2 / δ ^ 2) := by simp [K]; ring
        rw [this]
        exact le_mul_of_one_le_right (by positivity) h1
      have h3 : (M + η) * (1 + t) ≤ K * (t - t₀) ^ 2 * (1 + t) :=
        mul_le_mul_of_nonneg_right h2 (by linarith)
      have h4 : Ψ t ≤ M * (1 + t) := (le_abs_self _).trans (hlin t ht)
      nlinarith
  have hrat : ∀ c : ℕ, Tendsto (fun k : ℕ => ((k : ℝ) + (c : ℝ)) / (k : ℝ)) atTop (𝓝 1) := by
    intro c
    have h1 : Tendsto (fun k : ℕ => 1 + (c : ℝ) / (k : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hμ1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / (k : ℝ) * t₀) atTop (𝓝 t₀) := by
    simpa using (hrat 1).mul_const t₀
  have hμ2 : Tendsto (fun k : ℕ =>
      (((k : ℝ) + 1) / (k : ℝ)) * (((k : ℝ) + 2) / (k : ℝ)) * t₀ ^ 2) atTop (𝓝 (t₀ ^ 2)) := by
    simpa using ((hrat 1).mul (hrat 2)).mul_const (t₀ ^ 2)
  have hμ3 : Tendsto (fun k : ℕ =>
      (((k : ℝ) + 1) / (k : ℝ)) * (((k : ℝ) + 2) / (k : ℝ)) *
        (((k : ℝ) + 3) / (k : ℝ)) * t₀ ^ 3) atTop (𝓝 (t₀ ^ 3)) := by
    simpa using (((hrat 1).mul (hrat 2)).mul (hrat 3)).mul_const (t₀ ^ 3)
  have herr : Tendsto (fun k : ℕ =>
      -η + K * ((((k : ℝ) + 1) / (k : ℝ)) * (((k : ℝ) + 2) / (k : ℝ)) * t₀ ^ 2 -
        2 * t₀ * (((k : ℝ) + 1) / (k : ℝ) * t₀) + t₀ ^ 2 +
        ((((k : ℝ) + 1) / (k : ℝ)) * (((k : ℝ) + 2) / (k : ℝ)) *
          (((k : ℝ) + 3) / (k : ℝ)) * t₀ ^ 3 -
          2 * t₀ * ((((k : ℝ) + 1) / (k : ℝ)) * (((k : ℝ) + 2) / (k : ℝ)) * t₀ ^ 2) +
          t₀ ^ 2 * (((k : ℝ) + 1) / (k : ℝ) * t₀)))) atTop (𝓝 (-η)) := by
    have hlim : -η + K * ((t₀ ^ 2 - 2 * t₀ * t₀ + t₀ ^ 2) +
        (t₀ ^ 3 - 2 * t₀ * t₀ ^ 2 + t₀ ^ 2 * t₀)) = -η := by ring
    nth_rw 2 [← hlim]
    exact (tendsto_const_nhds (x := -η)).add ((tendsto_const_nhds (x := K)).mul
      (((hμ2.sub (hμ1.const_mul (2 * t₀))).add (tendsto_const_nhds (x := t₀ ^ 2))).add
        ((hμ3.sub (hμ2.const_mul (2 * t₀))).add (hμ1.const_mul (t₀ ^ 2)))))
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    herr.eventually (gt_mem_nhds (show -η < 0 by linarith))] with k hk1 hklt
  set x : ℝ := (k : ℝ) / t₀
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx : 0 < x := div_pos hk0 ht₀
  have hint := fun r : ℕ => integrableOn_pow_mul_exp_neg r hx
  set g : ℝ → ℝ := fun t =>
    (-η + K * t₀ ^ 2) * (t ^ k * Real.exp (-x * t)) +
    (K * (t₀ ^ 2 - 2 * t₀)) * (t ^ (k + 1) * Real.exp (-x * t)) +
    (K * (1 - 2 * t₀)) * (t ^ (k + 2) * Real.exp (-x * t)) +
    K * (t ^ (k + 3) * Real.exp (-x * t))
  have hg_int : IntegrableOn g (Ioi 0) :=
    ((((hint k).const_mul _).add ((hint (k + 1)).const_mul _)).add
      ((hint (k + 2)).const_mul _)).add ((hint (k + 3)).const_mul _)
  have hΨ_int := integrable_laplace_moment hΨ k hx
  have hle : ∫ t in Ioi (0 : ℝ), t ^ k * Ψ t * Real.exp (-x * t) ≤ ∫ t in Ioi (0 : ℝ), g t := by
    refine setIntegral_mono_on hΨ_int hg_int measurableSet_Ioi fun t (ht : 0 < t) => ?_
    have h1 := mul_le_mul_of_nonneg_left (hpwise t ht) (pow_nonneg ht.le k)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-x * t)).le
    refine h2.trans_eq ?_
    simp only [g, pow_add, pow_one]
    ring
  have hg_val : ∫ t in Ioi (0 : ℝ), g t = ((k ! : ℝ) / x ^ (k + 1)) *
      (-η + K * ((((k : ℝ) + 1) / (k : ℝ)) * (((k : ℝ) + 2) / (k : ℝ)) * t₀ ^ 2 -
        2 * t₀ * (((k : ℝ) + 1) / (k : ℝ) * t₀) + t₀ ^ 2 +
        ((((k : ℝ) + 1) / (k : ℝ)) * (((k : ℝ) + 2) / (k : ℝ)) *
          (((k : ℝ) + 3) / (k : ℝ)) * t₀ ^ 3 -
          2 * t₀ * ((((k : ℝ) + 1) / (k : ℝ)) * (((k : ℝ) + 2) / (k : ℝ)) * t₀ ^ 2) +
          t₀ ^ 2 * (((k : ℝ) + 1) / (k : ℝ) * t₀)))) := by
    have hsplit : ∫ t in Ioi (0 : ℝ), g t =
        (-η + K * t₀ ^ 2) * (∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-x * t)) +
        (K * (t₀ ^ 2 - 2 * t₀)) * (∫ t in Ioi (0 : ℝ), t ^ (k + 1) * Real.exp (-x * t)) +
        (K * (1 - 2 * t₀)) * (∫ t in Ioi (0 : ℝ), t ^ (k + 2) * Real.exp (-x * t)) +
        K * (∫ t in Ioi (0 : ℝ), t ^ (k + 3) * Real.exp (-x * t)) := by
      have hi0 := (hint k).const_mul (-η + K * t₀ ^ 2)
      have hi1 := (hint (k + 1)).const_mul (K * (t₀ ^ 2 - 2 * t₀))
      have hi2 := (hint (k + 2)).const_mul (K * (1 - 2 * t₀))
      have hi3 := (hint (k + 3)).const_mul K
      calc ∫ t in Ioi (0 : ℝ), g t
          = (∫ t in Ioi (0 : ℝ),
              ((-η + K * t₀ ^ 2) * (t ^ k * Real.exp (-x * t)) +
                (K * (t₀ ^ 2 - 2 * t₀)) * (t ^ (k + 1) * Real.exp (-x * t)) +
                (K * (1 - 2 * t₀)) * (t ^ (k + 2) * Real.exp (-x * t)))) +
              ∫ t in Ioi (0 : ℝ), K * (t ^ (k + 3) * Real.exp (-x * t)) :=
            integral_add ((hi0.add hi1).add hi2) hi3
        _ = (∫ t in Ioi (0 : ℝ),
              ((-η + K * t₀ ^ 2) * (t ^ k * Real.exp (-x * t)) +
                (K * (t₀ ^ 2 - 2 * t₀)) * (t ^ (k + 1) * Real.exp (-x * t)))) +
              (∫ t in Ioi (0 : ℝ), (K * (1 - 2 * t₀)) * (t ^ (k + 2) * Real.exp (-x * t))) +
              ∫ t in Ioi (0 : ℝ), K * (t ^ (k + 3) * Real.exp (-x * t)) := by
            exact congr_arg (· + ∫ t in Ioi (0 : ℝ), K * (t ^ (k + 3) * Real.exp (-x * t)))
              (integral_add (hi0.add hi1) hi2)
        _ = _ := by
            rw [integral_add hi0 hi1, integral_const_mul, integral_const_mul,
              integral_const_mul, integral_const_mul]
    rw [hsplit, integral_pow_mul_exp_neg k hx, integral_pow_mul_exp_neg (k + 1) hx,
      integral_pow_mul_exp_neg (k + 2) hx, integral_pow_mul_exp_neg (k + 3) hx]
    have hf1 : ((k + 1)! : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hf2 : ((k + 2)! : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hf3 : ((k + 3)! : ℝ) = ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    rw [hf1, hf2, hf3]
    have hxne : x ≠ 0 := hx.ne'
    have hkne : (k : ℝ) ≠ 0 := hk0.ne'
    have ht0ne : t₀ ≠ 0 := ht₀.ne'
    have hxt : 1 / x = t₀ / (k : ℝ) := by simp [x]
    simp only [pow_succ _ (k + 1), pow_succ _ (k + 2), pow_succ _ (k + 3)]
    have hx1 : (k ! : ℝ) / x ^ (k + 1) ≠ 0 := by positivity
    rw [show x ^ (k + 1) * x * x * x = x ^ (k + 1) * x ^ 3 by ring,
      show x ^ (k + 1) * x * x = x ^ (k + 1) * x ^ 2 by ring]
    simp only [x]
    field_simp
    ring
  have hpos : (0 : ℝ) < (k ! : ℝ) / x ^ (k + 1) := by positivity
  refine hle.trans_lt ?_
  rw [hg_val]
  exact mul_neg_of_pos_of_neg hpos hklt


private noncomputable def normalizedMoment (g : ℝ → ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) / t) ^ (k + 1) / (k ! : ℝ) *
    ∫ u in Ioi (0 : ℝ), u ^ k * g u * Real.exp (-((k : ℝ) / t) * u)

private lemma eventually_normalizedMoment_lt {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ioi 0)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ u > 0, |g u| ≤ M * (1 + u))
    {t c : ℝ} (ht : 0 < t) (hc : g t < c) :
    ∀ᶠ k : ℕ in atTop, normalizedMoment g t k < c := by
  have hL := laplaceBound_of_le_pow (hg.aestronglyMeasurable measurableSet_Ioi) (p := 1) hM
    (fun u hu => by simpa using hbound u hu)
  have hg' : ContinuousOn (fun u => g u - c) (Ioi 0) := hg.sub continuousOn_const
  have hM' : 0 ≤ M + |c| := add_nonneg hM (abs_nonneg c)
  have hbound' : ∀ u > 0, |g u - c| ≤ (M + |c|) * (1 + u) := by
    intro u hu
    calc |g u - c| ≤ |g u| + |c| := abs_sub _ _
      _ ≤ M * (1 + u) + |c| := add_le_add (hbound u hu) le_rfl
      _ ≤ _ := by nlinarith [mul_nonneg hu.le (abs_nonneg c)]
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_negative_laplace_moment
    hg' hM' hbound' ht (sub_neg.mpr hc)] with k hk hneg
  set x : ℝ := (k : ℝ) / t
  have hx : 0 < x := div_pos (Nat.cast_pos.mpr (by omega)) ht
  have heq : (∫ u in Ioi (0 : ℝ), u ^ k * (g u - c) * Real.exp (-x * u)) =
      (∫ u in Ioi (0 : ℝ), u ^ k * g u * Real.exp (-x * u)) -
        c * ((k ! : ℝ) / x ^ (k + 1)) := by
    rw [← integral_pow_mul_exp_neg k hx, ← integral_const_mul,
      ← integral_sub (integrable_laplace_moment hL k hx)
        ((integrableOn_pow_mul_exp_neg k hx).const_mul c)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _
    ring
  change (∫ u in Ioi (0 : ℝ), u ^ k * (g u - c) * Real.exp (-x * u)) < 0 at hneg
  rw [heq, sub_neg] at hneg
  unfold normalizedMoment
  change x ^ (k + 1) / (k ! : ℝ) * _ < c
  refine (mul_lt_mul_of_pos_left hneg (by positivity : 0 < x ^ (k + 1) / (k ! : ℝ))).trans_eq ?_
  field_simp

private lemma normalizedMoment_neg (g : ℝ → ℝ) (t : ℝ) (k : ℕ) :
    normalizedMoment (fun u => -g u) t k = -normalizedMoment g t k := by
  unfold normalizedMoment
  simp only [mul_neg, neg_mul, integral_neg]

/-- Post-Widder inversion on the positive axis, also valid for densities of linear growth. -/
private lemma postWidder {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ioi 0)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ u > 0, |g u| ≤ M * (1 + u)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k : ℕ => (((-1 : ℝ) ^ k) / (k ! : ℝ)) * ((k : ℝ) / t) ^ (k + 1) *
      iteratedDeriv k (laplace g) ((k : ℝ) / t)) atTop (𝓝 (g t)) := by
  have hL := laplaceBound_of_le_pow (hg.aestronglyMeasurable measurableSet_Ioi) (p := 1) hM
    (fun u hu => by simpa using hbound u hu)
  have hnorm : Tendsto (normalizedMoment g t) atTop (𝓝 (g t)) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hup := eventually_normalizedMoment_lt hg hM hbound ht (lt_add_of_pos_right (g t) hε)
    have hdown := eventually_normalizedMoment_lt (g := fun u => -g u) hg.neg hM
      (fun u hu => by simpa using hbound u hu) ht (lt_add_of_pos_right (-g t) hε)
    filter_upwards [hup, hdown] with k hk hk'
    rw [normalizedMoment_neg] at hk'
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  refine hnorm.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hx : 0 < (k : ℝ) / t := div_pos (Nat.cast_pos.mpr (by omega)) ht
  rw [normalizedMoment, ← neg_one_pow_iteratedDeriv_laplace hL k hx]
  ring

private lemma not_cm_at_negative_density {f Ψ : ℝ → ℝ}
    (hcont : ContinuousOn Ψ (Ioi 0)) {M : ℝ} (hM : 0 ≤ M)
    (hlin : ∀ t : ℝ, 0 < t → |Ψ t| ≤ M * (1 + t))
    (heq : EqOn f (laplace Ψ) (Ioi 0)) {t₀ : ℝ} (ht₀ : 0 < t₀) (hneg : Ψ t₀ < 0) :
    ¬ CompletelyMonotone f := by
  intro hcm
  have hl := postWidder hcont hM hlin ht₀
  apply (not_le_of_gt hneg) (ge_of_tendsto hl ?_)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  set x : ℝ := (k : ℝ) / t₀
  have hx : 0 < x := div_pos (Nat.cast_pos.mpr (by omega)) ht₀
  have hev : f =ᶠ[𝓝 x] laplace Ψ := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using heq hy
  change 0 ≤ (((-1 : ℝ) ^ k) / (k ! : ℝ)) * x ^ (k + 1) * iteratedDeriv k (laplace Ψ) x
  rw [← hev.iteratedDeriv_eq]
  calc
    0 ≤ (x ^ (k + 1) / (k ! : ℝ)) * ((-1 : ℝ) ^ k * iteratedDeriv k f x) :=
      mul_nonneg (by positivity) (hcm.2 k x hx)
    _ = _ := by ring

/-! ### Section 2: Binet's second log-Gamma integral and Stirling remainder representation -/

private noncomputable def twoPiMul (j : ℕ) : ℝ :=
  2 * Real.pi * ((j : ℝ) + 1)

private lemma twoPiMul_pos (j : ℕ) : 0 < twoPiMul j := by
  unfold twoPiMul; positivity

private lemma two_pi_le_twoPiMul (j : ℕ) : 2 * Real.pi ≤ twoPiMul j := by
  unfold twoPiMul
  have : (1 : ℝ) ≤ (j : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg j)
  nlinarith [Real.pi_pos]

private noncomputable def binetKernel (n : ℕ) (t : ℝ) : ℝ :=
  2 * ∑' j : ℕ, t ^ (2 * n) / (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2))

private lemma summable_inv_twoPiMul_pow {p : ℕ} (hp : 2 ≤ p) :
    Summable (fun j : ℕ => 1 / twoPiMul j ^ p) := by
  have hs : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ p) := by
    have h0 : Summable (fun j : ℕ => 1 / (j : ℝ) ^ p) :=
      Real.summable_one_div_nat_pow.mpr (by omega : 1 < p)
    exact ((summable_nat_add_iff 1).mpr h0).congr fun j => by push_cast; rfl
  refine (hs.mul_left (1 / (2 * Real.pi) ^ p)).congr fun j => ?_
  unfold twoPiMul; field_simp; rw [mul_pow]

private lemma summable_binetKernel (n : ℕ) (t : ℝ) :
    Summable (fun j : ℕ => t ^ (2 * n) / (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2))) := by
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_)
    ((summable_inv_twoPiMul_pow (show 2 ≤ 2 * n + 2 by omega)).mul_left (t ^ (2 * n)))
  · have : 0 ≤ t ^ (2 * n) := Even.pow_nonneg (even_two_mul n) t
    have hc := twoPiMul_pos j
    positivity
  · have ht : 0 ≤ t ^ (2 * n) := Even.pow_nonneg (even_two_mul n) t
    have hc := twoPiMul_pos j
    rw [mul_one_div, pow_add]
    exact div_le_div_of_nonneg_left ht (by positivity)
      (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg t]) (by positivity))

private lemma binetKernel_nonneg (n : ℕ) (t : ℝ) : 0 ≤ binetKernel n t := by
  unfold binetKernel
  refine mul_nonneg zero_le_two (tsum_nonneg fun j => ?_)
  have ht : 0 ≤ t ^ (2 * n) := Even.pow_nonneg (even_two_mul n) t
  have hc := twoPiMul_pos j
  positivity

private lemma binetKernel_le (n : ℕ) (t : ℝ) :
    binetKernel n t ≤ (2 * ∑' j : ℕ, 1 / twoPiMul j ^ (2 * n + 2)) * t ^ (2 * n) := by
  unfold binetKernel
  rw [mul_assoc, ← tsum_mul_right]
  refine mul_le_mul_of_nonneg_left
    ((summable_binetKernel n t).tsum_le_tsum (fun j => ?_)
      ((summable_inv_twoPiMul_pow (by omega)).mul_right _)) zero_le_two
  have ht : 0 ≤ t ^ (2 * n) := Even.pow_nonneg (even_two_mul n) t
  have hc := twoPiMul_pos j
  rw [one_div_mul_eq_div, pow_add]
  exact div_le_div_of_nonneg_left ht (by positivity)
    (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg t]) (by positivity))

private lemma continuous_binetKernel (n : ℕ) : Continuous (binetKernel n) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  set R : ℝ := |t₀| + 1
  have hR : 0 < R := by positivity
  have hcont : ContinuousOn (binetKernel n) (Metric.closedBall 0 R) := by
    unfold binetKernel
    refine continuousOn_const.mul (continuousOn_tsum (fun j => ?_)
      ((summable_inv_twoPiMul_pow (show 2 ≤ 2 * n + 2 by omega)).mul_left (R ^ (2 * n))) ?_)
    · refine (continuousOn_pow (2 * n)).div ?_ fun t _ => ?_
      · exact continuousOn_const.mul ((continuousOn_pow 2).add continuousOn_const)
      · have hc := twoPiMul_pos j
        positivity
    · intro j t ht
      have htabs : |t| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using ht
      have hc := twoPiMul_pos j
      have hnn : 0 ≤ t ^ (2 * n) := Even.pow_nonneg (even_two_mul n) t
      have hpow : t ^ (2 * n) ≤ R ^ (2 * n) :=
        calc t ^ (2 * n) = |t ^ (2 * n)| := (abs_of_nonneg hnn).symm
          _ = |t| ^ (2 * n) := abs_pow t (2 * n)
          _ ≤ R ^ (2 * n) := pow_le_pow_left₀ (abs_nonneg t) htabs (2 * n)
      rw [Real.norm_of_nonneg (by positivity), mul_one_div, pow_add]
      refine div_le_div₀ (by positivity) hpow (by positivity)
        (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg t]) (by positivity))
  exact hcont.continuousAt (Metric.closedBall_mem_nhds_of_mem
    (by simp [Metric.mem_ball, R]))

private lemma laplaceBound_mul_binetKernel (n m : ℕ) :
    LaplaceBound (fun t : ℝ => t ^ m * binetKernel n t) := by
  set C : ℝ := 2 * ∑' j : ℕ, 1 / twoPiMul j ^ (2 * n + 2)
  have hC : 0 ≤ C := mul_nonneg zero_le_two (tsum_nonneg fun j => by
    have := twoPiMul_pos j; positivity)
  refine laplaceBound_of_le_pow (p := 2 * n + m)
    (((continuous_pow m).mul (continuous_binetKernel n)).aestronglyMeasurable) hC
    fun t (ht : 0 < t) => ?_
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg ht.le m) (binetKernel_nonneg n t))]
  calc t ^ m * binetKernel n t
      ≤ t ^ m * (C * t ^ (2 * n)) :=
        mul_le_mul_of_nonneg_left (binetKernel_le n t) (pow_nonneg ht.le m)
    _ = C * t ^ (2 * n + m) := by rw [pow_add]; ring
    _ ≤ C * (1 + t ^ (2 * n + m)) := by linarith

private lemma laplaceBound_binetKernel (n : ℕ) : LaplaceBound (binetKernel n) := by
  simpa using laplaceBound_mul_binetKernel n 0

private lemma hasSum_inv_twoPiMul_pow {k : ℕ} (hk : k ≠ 0) :
    HasSum (fun j : ℕ => 2 / twoPiMul j ^ (2 * k))
      ((-1 : ℝ) ^ (k + 1) * (bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) := by
  have hz : HasSum (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ (2 * k))
      ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
        (bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) := by
    have h0 := (hasSum_nat_add_iff' 1).mpr (hasSum_zeta_nat hk)
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by omega : 2 * k ≠ 0),
      div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h0
    exact h0
  have hval : 2 / (2 * Real.pi) ^ (2 * k) *
      ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
        (bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) =
      (-1 : ℝ) ^ (k + 1) * (bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) := by
    have h2 : (2 : ℝ) * (2 : ℝ) ^ (2 * k - 1) = (2 : ℝ) ^ (2 * k) := by
      cases k with
      | zero => contradiction
      | succ r =>
          have : 2 * (r + 1) - 1 + 1 = 2 * (r + 1) := by omega
          rw [← pow_succ', this]
    have hpi : Real.pi ^ (2 * k) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
    have h2p : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
    rw [mul_pow]
    calc 2 / (2 ^ (2 * k) * Real.pi ^ (2 * k)) *
          ((-1 : ℝ) ^ (k + 1) * 2 ^ (2 * k - 1) * Real.pi ^ (2 * k) *
            (bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ))
        = (2 * 2 ^ (2 * k - 1)) * Real.pi ^ (2 * k) * (-1 : ℝ) ^ (k + 1) *
            (bernoulli (2 * k) : ℝ) /
            ((2 ^ (2 * k) * Real.pi ^ (2 * k)) * ((2 * k)! : ℝ)) := by ring
      _ = (-1 : ℝ) ^ (k + 1) * (bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) := by
          rw [h2]; field_simp
  rw [← hval]
  refine (hz.mul_left (2 / (2 * Real.pi) ^ (2 * k))).congr_fun fun j => ?_
  unfold twoPiMul; field_simp; rw [← mul_pow]

private lemma hasSum_cos_div_twoPiMul_sq {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    HasSum (fun j : ℕ => Real.cos (twoPiMul j * u) / twoPiMul j ^ 2)
      ((u ^ 2 - u + 1 / 6) / 4) := by
  have hc := (hasSum_nat_add_iff' 1).mpr (hasSum_one_div_nat_pow_mul_cos one_ne_zero hu)
  simp only [Nat.mul_one, Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, div_zero, zero_mul, sub_zero, Nat.cast_add, Nat.cast_one] at hc
  have hpoly : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval u =
      u ^ 2 - u + 1 / 6 := by
    rw [Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp [Nat.choose, bernoulli_one, bernoulli_two]
    ring
  rw [hpoly] at hc
  have hval : 1 / (2 * Real.pi) ^ 2 *
      ((-1 : ℝ) ^ (1 + 1) * (2 * Real.pi) ^ 2 / 2 / ((2 * 1)! : ℝ) *
        (u ^ 2 - u + 1 / 6)) = (u ^ 2 - u + 1 / 6) / 4 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    norm_num [Nat.factorial]
    field_simp
    ring
  rw [← hval]
  refine (hc.mul_left (1 / (2 * Real.pi) ^ 2)).congr_fun fun j => ?_
  unfold twoPiMul; field_simp

private lemma binetKernel_zero_identity {t : ℝ} (ht : 0 < t) :
    t ^ 2 * (1 - Real.exp (-t)) * binetKernel 0 t =
      t / 2 * (1 + Real.exp (-t)) - (1 - Real.exp (-t)) := by
  have hterm : ∀ j : ℕ,
      ∫ u in (0 : ℝ)..1, (Real.cos (twoPiMul j * u) / twoPiMul j ^ 2) *
          (t * Real.exp (-t * u)) =
        (1 - Real.exp (-t)) * (1 / twoPiMul j ^ 2 - 1 / (t ^ 2 + twoPiMul j ^ 2)) := by
    intro j
    set c : ℝ := twoPiMul j
    have hc : 0 < c := twoPiMul_pos j
    have hpos : 0 < t ^ 2 + c ^ 2 := by positivity
    set F : ℝ → ℝ := fun u =>
      t / (c ^ 2 * (t ^ 2 + c ^ 2)) *
        (Real.exp (-t * u) * (-t * Real.cos (c * u) + c * Real.sin (c * u)))
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt F ((Real.cos (c * u) / c ^ 2) * (t * Real.exp (-t * u))) u := by
      intro u _
      have he : HasDerivAt (fun v : ℝ => Real.exp (-t * v)) (-t * Real.exp (-t * u)) u :=
        (((hasDerivAt_id' u).const_mul (-t)).exp).congr_deriv (by ring)
      have hc1 : HasDerivAt (fun v : ℝ => c * v) c u := by
        simpa using (hasDerivAt_id' u).const_mul c
      have hcs : HasDerivAt (fun v : ℝ => -t * Real.cos (c * v) + c * Real.sin (c * v))
          ((-t) * (-Real.sin (c * u) * c) + c * (Real.cos (c * u) * c)) u :=
        (hc1.cos.const_mul (-t)).add (hc1.sin.const_mul c)
      refine ((he.mul hcs).const_mul (t / (c ^ 2 * (t ^ 2 + c ^ 2)))).congr_deriv ?_
      have hne : t ^ 2 + c ^ 2 ≠ 0 := hpos.ne'
      have hcne : c ≠ 0 := hc.ne'
      field_simp
      ring
    have hint : IntervalIntegrable
        (fun u : ℝ => (Real.cos (c * u) / c ^ 2) * (t * Real.exp (-t * u))) volume 0 1 :=
      ((((Real.continuous_cos.comp (continuous_const.mul continuous_id')).div_const _).mul
        (continuous_const.mul (continuous_const.mul continuous_id').rexp))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hcos : Real.cos (c * 1) = 1 := by
      rw [mul_one]; simp only [c, twoPiMul]
      have : 2 * Real.pi * ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [this, Real.cos_nat_mul_two_pi]
    have hsin : Real.sin (c * 1) = 0 := by
      rw [mul_one]; simp only [c, twoPiMul]
      have : 2 * Real.pi * ((j : ℝ) + 1) = ((2 * (j + 1) : ℤ) : ℝ) * Real.pi := by
        push_cast; ring
      rw [this, Real.sin_int_mul_pi]
    simp only [F]
    rw [hcos, hsin]
    simp only [mul_zero, Real.cos_zero, Real.sin_zero, Real.exp_zero, mul_one]
    have hne : t ^ 2 + c ^ 2 ≠ 0 := hpos.ne'
    have hcne : c ≠ 0 := hc.ne'
    field_simp
    ring
  have hlhs : ∫ u in (0 : ℝ)..1, ((u ^ 2 - u + 1 / 6) / 4) * (t * Real.exp (-t * u)) =
      (1 - Real.exp (-t)) / 24 - (1 + Real.exp (-t)) / (4 * t) +
        (1 - Real.exp (-t)) / (2 * t ^ 2) := by
    set H : ℝ → ℝ := fun u => Real.exp (-t * u) *
      (-(u ^ 2 - u + 1 / 6) / 4 - (2 * u - 1) / (4 * t) - 1 / (2 * t ^ 2))
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt H (((u ^ 2 - u + 1 / 6) / 4) * (t * Real.exp (-t * u))) u := by
      intro u _
      have he : HasDerivAt (fun v : ℝ => Real.exp (-t * v)) (-t * Real.exp (-t * u)) u :=
        (((hasDerivAt_id' u).const_mul (-t)).exp).congr_deriv (by ring)
      have hp : HasDerivAt
          (fun v : ℝ => -(v ^ 2 - v + 1 / 6) / 4 - (2 * v - 1) / (4 * t) - 1 / (2 * t ^ 2))
          (-(2 * u - 1) / 4 - 2 / (4 * t)) u := by
        have h1 : HasDerivAt (fun v : ℝ => v ^ 2 - v + 1 / 6) (2 * u - 1) u := by
          simpa using (((hasDerivAt_pow 2 u).sub (hasDerivAt_id' u)).add_const (1 / 6 : ℝ))
        have h2 : HasDerivAt (fun v : ℝ => 2 * v - 1) 2 u := by
          simpa using ((hasDerivAt_id' u).const_mul 2).sub_const (1 : ℝ)
        simpa using ((h1.neg.div_const 4).sub (h2.div_const (4 * t))).sub_const (1 / (2 * t ^ 2))
      refine (he.mul hp).congr_deriv ?_
      have htne : t ≠ 0 := ht.ne'
      field_simp
      ring
    have hint : IntervalIntegrable
        (fun u : ℝ => ((u ^ 2 - u + 1 / 6) / 4) * (t * Real.exp (-t * u))) volume 0 1 := by
      exact (((((continuous_pow 2).sub continuous_id').add continuous_const).div_const 4).mul
        (continuous_const.mul (continuous_const.mul continuous_id').rexp)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [H, mul_one, mul_zero, Real.exp_zero]
    have htne : t ≠ 0 := ht.ne'
    field_simp
    ring
  have hsum_int : HasSum (fun j : ℕ =>
      ∫ u in (0 : ℝ)..1, (Real.cos (twoPiMul j * u) / twoPiMul j ^ 2) *
        (t * Real.exp (-t * u)))
      (∫ u in (0 : ℝ)..1, ((u ^ 2 - u + 1 / 6) / 4) * (t * Real.exp (-t * u))) := by
    have hbound_sum : Summable (fun j : ℕ => t / twoPiMul j ^ 2) :=
      ((summable_inv_twoPiMul_pow (show 2 ≤ 2 from le_rfl)).mul_left t).congr fun j => by ring
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun j _ => t / twoPiMul j ^ 2) (fun j => ?_) (fun j => ?_)
      (Filter.Eventually.of_forall fun _ _ => hbound_sum)
      intervalIntegrable_const ?_
    · exact (((Real.continuous_cos.comp (continuous_const.mul continuous_id')).div_const _).mul
        (continuous_const.mul (continuous_const.mul continuous_id').rexp)).aestronglyMeasurable
    · filter_upwards with u hu
      have hu' : u ∈ Ioc (0 : ℝ) 1 := by simpa using hu
      have hc := twoPiMul_pos j
      have hexp : Real.exp (-t * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu'.1])
      rw [norm_mul, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg (by positivity)]
      calc |Real.cos (twoPiMul j * u)| / twoPiMul j ^ 2 * (t * Real.exp (-t * u))
          ≤ 1 / twoPiMul j ^ 2 * (t * 1) := by
            gcongr
            exact Real.abs_cos_le_one _
        _ = t / twoPiMul j ^ 2 := by ring
    · filter_upwards with u hu
      have hu' : u ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (by simpa using hu)
      exact (hasSum_cos_div_twoPiMul_sq hu').mul_right (t * Real.exp (-t * u))
  have hz1 : HasSum (fun j : ℕ => 1 / twoPiMul j ^ 2) (1 / 24 : ℝ) := by
    have h := (hasSum_inv_twoPiMul_pow one_ne_zero).div_const 2
    have hv : (-1 : ℝ) ^ (1 + 1) * (bernoulli (2 * 1) : ℝ) / ((2 * 1)! : ℝ) / 2 = 1 / 24 := by
      norm_num [bernoulli_two, Nat.factorial]
    rw [hv] at h
    exact h.congr_fun fun j => by ring
  have hb0 : HasSum (fun j : ℕ => 1 / (t ^ 2 + twoPiMul j ^ 2)) (binetKernel 0 t / 2) := by
    have h := (summable_binetKernel 0 t).hasSum
    simp only [mul_zero, pow_zero, one_mul] at h
    have hv : binetKernel 0 t / 2 = ∑' j : ℕ, 1 / (t ^ 2 + twoPiMul j ^ 2) := by
      unfold binetKernel; simp
    rw [hv]; exact h
  have hrhs : HasSum (fun j : ℕ =>
      (1 - Real.exp (-t)) * (1 / twoPiMul j ^ 2 - 1 / (t ^ 2 + twoPiMul j ^ 2)))
      ((1 - Real.exp (-t)) * (1 / 24 - binetKernel 0 t / 2)) :=
    (hz1.sub hb0).mul_left (1 - Real.exp (-t))
  have heq : (1 - Real.exp (-t)) / 24 - (1 + Real.exp (-t)) / (4 * t) +
      (1 - Real.exp (-t)) / (2 * t ^ 2) =
      (1 - Real.exp (-t)) * (1 / 24 - binetKernel 0 t / 2) := by
    rw [← hlhs]
    exact hsum_int.unique (hrhs.congr_fun fun j => hterm j)
  have htne : t ≠ 0 := ht.ne'
  have h1 : (1 - Real.exp (-t)) * (binetKernel 0 t / 2) =
      (1 + Real.exp (-t)) / (4 * t) - (1 - Real.exp (-t)) / (2 * t ^ 2) := by linarith
  have h2 := congr_arg (fun z : ℝ => 2 * t ^ 2 * z) h1
  field_simp at h2 ⊢
  linarith

private lemma eq_zero_of_hasDerivAt_zero_tendsto {g : ℝ → ℝ}
    (hd : ∀ x : ℝ, 0 < x → HasDerivAt g 0 x) (ht : Tendsto g atTop (𝓝 0)) :
    ∀ x : ℝ, 0 < x → g x = 0 := by
  intro x hx
  have hconst : ∀ y : ℝ, 0 < y → g y = g x := fun y hy =>
    (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun z (hz : 0 < z) => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z (hz : 0 < z) => by
        rw [(hd z hz).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (isOpen_Ioi.uniqueDiffWithinAt hz)]
        ext; simp)
      hy hx
  have hev : g =ᶠ[atTop] fun _ => g x := by
    filter_upwards [eventually_gt_atTop 0] with y hy using hconst y hy
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) ht

private lemma laplace_binetKernel_zero_le {x : ℝ} (hx : 0 < x) :
    laplace (binetKernel 0) x ≤ (2 * ∑' j : ℕ, 1 / twoPiMul j ^ 2) / x := by
  set C : ℝ := 2 * ∑' j : ℕ, 1 / twoPiMul j ^ 2
  have h1 : ∫ t in Ioi (0 : ℝ), binetKernel 0 t * Real.exp (-x * t) ≤
      ∫ t in Ioi (0 : ℝ), C * (t ^ 0 * Real.exp (-x * t)) := by
    refine setIntegral_mono_on
      ((integrableOn_laplacePow (laplaceBound_binetKernel 0) 0 hx).congr_fun
        (fun t _ => by simp) measurableSet_Ioi)
      ((integrableOn_pow_mul_exp_neg 0 hx).const_mul C) measurableSet_Ioi fun t _ => ?_
    simp only [pow_zero, one_mul]
    have hb := binetKernel_le 0 t
    simp only [mul_zero, pow_zero, mul_one] at hb
    exact mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
  rw [integral_const_mul, integral_pow_mul_exp_neg 0 hx] at h1
  simp only [Nat.factorial_zero, Nat.cast_one, zero_add, pow_one, mul_one_div] at h1
  exact h1

private lemma laplace_binetKernel_zero_diff {x : ℝ} (hx : 0 < x) :
    laplace (binetKernel 0) x - laplace (binetKernel 0) (x + 1) =
      (x + 1 / 2) * Real.log (1 + 1 / x) - 1 := by
  have hb0 := laplaceBound_binetKernel 0
  set B : ℝ → ℝ := laplace (binetKernel 0)
  set B1 : ℝ → ℝ := laplacePow (binetKernel 0) 1
  set B2 : ℝ → ℝ := laplacePow (binetKernel 0) 2
  have hB : B = laplacePow (binetKernel 0) 0 := by ext y; simp [B, laplace, laplacePow]
  set R : ℝ → ℝ := fun y => (y + 1 / 2) * Real.log (1 + 1 / y) - 1
  set R1 : ℝ → ℝ := fun y => Real.log (1 + 1 / y) - (2 * y + 1) / (2 * y * (y + 1))
  set R2 : ℝ → ℝ := fun y => 1 / (2 * y ^ 2 * (y + 1) ^ 2)
  have hR_d : ∀ y : ℝ, 0 < y → HasDerivAt R (R1 y) y := by
    intro y hy
    have h1y : 0 < 1 + 1 / y := by positivity
    have hlog : HasDerivAt (fun z : ℝ => Real.log (1 + 1 / z))
        ((-1 / y ^ 2) / (1 + 1 / y)) y := by
      have hi : HasDerivAt (fun z : ℝ => 1 + 1 / z) (-1 / y ^ 2) y :=
        (((hasDerivAt_inv hy.ne').const_add (1 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z => by simp [one_div])).congr_deriv (by ring)
      exact hi.log h1y.ne'
    have hlin : HasDerivAt (fun z : ℝ => z + 1 / 2) 1 y := by
      simpa using (hasDerivAt_id' y).add_const (1 / 2 : ℝ)
    refine ((hlin.mul hlog).sub_const (1 : ℝ)).congr_deriv ?_
    simp only [R1]
    have hyne : y ≠ 0 := hy.ne'
    have hy1 : y + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hR1_d : ∀ y : ℝ, 0 < y → HasDerivAt R1 (R2 y) y := by
    intro y hy
    have h1y : 0 < 1 + 1 / y := by positivity
    have hlog : HasDerivAt (fun z : ℝ => Real.log (1 + 1 / z))
        ((-1 / y ^ 2) / (1 + 1 / y)) y := by
      have hi : HasDerivAt (fun z : ℝ => 1 + 1 / z) (-1 / y ^ 2) y :=
        (((hasDerivAt_inv hy.ne').const_add (1 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z => by simp [one_div])).congr_deriv (by ring)
      exact hi.log h1y.ne'
    have hfrac : HasDerivAt (fun z : ℝ => 1 / (2 * z) + 1 / (2 * (z + 1)))
        (-1 / (2 * y ^ 2) - 1 / (2 * (y + 1) ^ 2)) y := by
      have h1 : HasDerivAt (fun z : ℝ => (1 / 2 : ℝ) * z⁻¹) ((1 / 2 : ℝ) * (-(y ^ 2)⁻¹)) y :=
        (hasDerivAt_inv hy.ne').const_mul (1 / 2 : ℝ)
      have h2 : HasDerivAt (fun z : ℝ => (1 / 2 : ℝ) * (z + 1)⁻¹)
          ((1 / 2 : ℝ) * (-((y + 1) ^ 2)⁻¹)) y := by
        have h2a : HasDerivAt (fun z : ℝ => z + 1) 1 y := (hasDerivAt_id' y).add_const 1
        exact ((h2a.inv (by positivity)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
      refine (h1.add h2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z => by simp only [Pi.add_apply]; field_simp)
        |>.congr_deriv ?_
      have hyne : y ≠ 0 := hy.ne'
      have hy1 : y + 1 ≠ 0 := by positivity
      field_simp; ring
    have heqR1 : R1 =ᶠ[𝓝 y] fun z => Real.log (1 + 1 / z) - (1 / (2 * z) + 1 / (2 * (z + 1))) := by
      filter_upwards [Ioi_mem_nhds hy] with z (hz : 0 < z)
      simp only [R1]
      have hzne : z ≠ 0 := hz.ne'
      have hz1 : z + 1 ≠ 0 := by positivity
      field_simp; ring
    refine (hlog.sub hfrac).congr_of_eventuallyEq heqR1 |>.congr_deriv ?_
    simp only [R2]
    have hyne : y ≠ 0 := hy.ne'
    have hy1 : y + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hB2_eq : ∀ y : ℝ, 0 < y → B2 y - B2 (y + 1) = R2 y := by
    intro y hy
    have hy1 : 0 < y + 1 := by linarith
    simp only [B2, laplacePow]
    rw [← integral_sub (integrableOn_laplacePow hb0 2 hy) (integrableOn_laplacePow hb0 2 hy1)]
    have hcongr : ∫ t in Ioi (0 : ℝ),
        ((-t) ^ 2 * binetKernel 0 t * Real.exp (-y * t) -
          (-t) ^ 2 * binetKernel 0 t * Real.exp (-(y + 1) * t)) =
        ∫ t in Ioi (0 : ℝ),
          ((1 / 2 : ℝ) * (t ^ 1 * Real.exp (-y * t)) +
            (1 / 2 : ℝ) * (t ^ 1 * Real.exp (-(y + 1) * t)) -
            (t ^ 0 * Real.exp (-y * t) - t ^ 0 * Real.exp (-(y + 1) * t))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
      have hexp : Real.exp (-(y + 1) * t) = Real.exp (-t) * Real.exp (-y * t) := by
        rw [← Real.exp_add]; ring_nf
      have hlhs : (-t) ^ 2 * binetKernel 0 t * Real.exp (-y * t) -
          (-t) ^ 2 * binetKernel 0 t * Real.exp (-(y + 1) * t) =
          (t ^ 2 * (1 - Real.exp (-t)) * binetKernel 0 t) * Real.exp (-y * t) := by
        rw [hexp]; ring
      rw [hlhs, binetKernel_zero_identity ht, hexp]
      ring
    rw [hcongr]
    have hi10 := integrableOn_pow_mul_exp_neg 1 hy
    have hi11 := integrableOn_pow_mul_exp_neg 1 hy1
    have hi00 := integrableOn_pow_mul_exp_neg 0 hy
    have hi01 := integrableOn_pow_mul_exp_neg 0 hy1
    have hsub_i : ∫ t in Ioi (0 : ℝ),
        ((1 / 2 : ℝ) * (t ^ 1 * Real.exp (-y * t)) +
          (1 / 2 : ℝ) * (t ^ 1 * Real.exp (-(y + 1) * t)) -
          (t ^ 0 * Real.exp (-y * t) - t ^ 0 * Real.exp (-(y + 1) * t))) =
        (1 / 2 : ℝ) * (∫ t in Ioi (0 : ℝ), t ^ 1 * Real.exp (-y * t)) +
        (1 / 2 : ℝ) * (∫ t in Ioi (0 : ℝ), t ^ 1 * Real.exp (-(y + 1) * t)) -
        ((∫ t in Ioi (0 : ℝ), t ^ 0 * Real.exp (-y * t)) -
          (∫ t in Ioi (0 : ℝ), t ^ 0 * Real.exp (-(y + 1) * t))) := by
      have h1 := integral_sub ((hi10.const_mul (1 / 2 : ℝ)).add (hi11.const_mul (1 / 2 : ℝ)))
        (hi00.sub hi01)
      have h2 := integral_add (hi10.const_mul (1 / 2 : ℝ)) (hi11.const_mul (1 / 2 : ℝ))
      have h3 := integral_sub hi00 hi01
      simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3
      rw [h1, h2, h3, integral_const_mul, integral_const_mul]
    rw [hsub_i, integral_pow_mul_exp_neg 1 hy, integral_pow_mul_exp_neg 1 hy1,
      integral_pow_mul_exp_neg 0 hy, integral_pow_mul_exp_neg 0 hy1]
    simp only [R2, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one]
    have hyne : y ≠ 0 := hy.ne'
    have hy1ne : y + 1 ≠ 0 := hy1.ne'
    field_simp
    ring
  set C0 : ℝ := 2 * ∑' j : ℕ, 1 / twoPiMul j ^ 2
  have hB1_t : Tendsto B1 atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun y => C0 / y ^ 2) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with y (hy : 0 < y)
      calc ‖B1 y‖
          ≤ ∫ t in Ioi (0 : ℝ), ‖(-t) ^ 1 * binetKernel 0 t * Real.exp (-y * t)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioi (0 : ℝ), C0 * (t ^ 1 * Real.exp (-y * t)) := by
            refine setIntegral_mono_on (integrableOn_laplacePow hb0 1 hy).norm
              ((integrableOn_pow_mul_exp_neg 1 hy).const_mul C0) measurableSet_Ioi
              fun t (ht : 0 < t) => ?_
            rw [norm_mul, norm_mul, pow_one, norm_neg, Real.norm_of_nonneg ht.le,
              Real.norm_of_nonneg (binetKernel_nonneg 0 t),
              Real.norm_of_nonneg (Real.exp_pos _).le]
            have hle := binetKernel_le 0 t
            simp only [mul_zero, pow_zero, mul_one] at hle
            have := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hle ht.le) (Real.exp_pos (-y * t)).le
            linarith
        _ = C0 / y ^ 2 := by
            rw [integral_const_mul, integral_pow_mul_exp_neg 1 hy]
            simp [Nat.factorial]; ring
    · simpa using tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega : 2 ≠ 0))
  have hB_t : Tendsto B atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (show Tendsto (fun y : ℝ => C0 / y) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop tendsto_id)
    · filter_upwards [eventually_gt_atTop 0] with y _
      exact setIntegral_nonneg measurableSet_Ioi fun t _ =>
        mul_nonneg (binetKernel_nonneg 0 t) (Real.exp_pos _).le
    · filter_upwards [eventually_gt_atTop 0] with y hy using laplace_binetKernel_zero_le hy
  have hlog_t : Tendsto (fun y : ℝ => Real.log (1 + 1 / y)) atTop (𝓝 0) := by
    rw [← Real.log_one]
    refine (Real.continuousAt_log one_ne_zero).tendsto.comp ?_
    simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
  have hR1_t : Tendsto R1 atTop (𝓝 0) := by
    have h2 : Tendsto (fun y : ℝ => (1 / 2 : ℝ) * y⁻¹ + (1 / 2 : ℝ) * (y + 1)⁻¹)
        atTop (𝓝 0) := by
      have ha : Tendsto (fun y : ℝ => (1 / 2 : ℝ) * y⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.const_mul (1 / 2 : ℝ)
      have hb : Tendsto (fun y : ℝ => (1 / 2 : ℝ) * (y + 1)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_id))
          |>.const_mul (1 / 2 : ℝ)
      simpa using ha.add hb
    have h12 : Tendsto (fun y : ℝ => Real.log (1 + 1 / y) -
        ((1 / 2 : ℝ) * y⁻¹ + (1 / 2 : ℝ) * (y + 1)⁻¹)) atTop (𝓝 0) := by
      simpa using hlog_t.sub h2
    refine h12.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y (hy : 0 < y)
    simp only [R1]
    have hyne : y ≠ 0 := hy.ne'
    have hy1 : y + 1 ≠ 0 := by positivity
    field_simp; ring
  have hR_t : Tendsto R atTop (𝓝 0) := by
    have hsub : Tendsto (fun y : ℝ => y * Real.log (1 + 1 / y) - 1) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun y => 1 / y) ?_
        (tendsto_const_nhds.div_atTop tendsto_id)
      filter_upwards [eventually_gt_atTop 1] with y (hy : 1 < y)
      have hy0 : 0 < y := by linarith
      have hu : 0 < 1 / y := by positivity
      have hup : Real.log (1 + 1 / y) ≤ 1 / y := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / y by positivity)]
      have hlo : 1 / y - (1 / y) ^ 2 ≤ Real.log (1 + 1 / y) := by
        have h1 : 1 - 1 / (1 + 1 / y) ≤ Real.log (1 + 1 / y) := by
          have := Real.log_le_sub_one_of_pos (show 0 < (1 + 1 / y)⁻¹ by positivity)
          rw [Real.log_inv] at this; simp only [one_div] at this ⊢; linarith
        have h2 : 1 / y - (1 / y) ^ 2 ≤ 1 - 1 / (1 + 1 / y) := by
          have : 1 - 1 / (1 + 1 / y) - (1 / y - (1 / y) ^ 2) = 1 / (y ^ 2 * (y + 1)) := by
            field_simp; ring
          have hpos : 0 ≤ 1 / (y ^ 2 * (y + 1)) := by positivity
          linarith
        linarith
      rw [Real.norm_eq_abs, abs_le]
      have hm1 := mul_le_mul_of_nonneg_left hup hy0.le
      have hm2 := mul_le_mul_of_nonneg_left hlo hy0.le
      have hc1 : y * (1 / y) = 1 := mul_one_div_cancel hy0.ne'
      have hc2 : y * (1 / y - (1 / y) ^ 2) = 1 - 1 / y := by field_simp
      rw [hc1] at hm1; rw [hc2] at hm2
      constructor <;> linarith
    have hsum : Tendsto (fun y : ℝ => (y * Real.log (1 + 1 / y) - 1) +
        (1 / 2 : ℝ) * Real.log (1 + 1 / y)) atTop (𝓝 0) := by
      simpa using hsub.add (hlog_t.const_mul (1 / 2 : ℝ))
    exact hsum.congr fun y => by simp only [R]; ring
  have hd1_zero : ∀ y : ℝ, 0 < y → B1 y - B1 (y + 1) - R1 y = 0 := by
    refine eq_zero_of_hasDerivAt_zero_tendsto (fun y hy => ?_) ?_
    · have hsh : HasDerivAt (fun z : ℝ => B1 (z + 1)) (B2 (y + 1)) y :=
        (hasDerivAt_laplacePow hb0 1 (show 0 < y + 1 by linarith)).comp_add_const y 1
      exact (((hasDerivAt_laplacePow hb0 1 hy).sub hsh).sub (hR1_d y hy)).congr_deriv
        (by linarith [hB2_eq y hy])
    · simpa using (hB1_t.sub (hB1_t.comp (tendsto_atTop_add_const_right _ 1 tendsto_id))).sub hR1_t
  have hd0_zero : ∀ y : ℝ, 0 < y → B y - B (y + 1) - R y = 0 := by
    refine eq_zero_of_hasDerivAt_zero_tendsto (fun y hy => ?_) ?_
    · have h0 : HasDerivAt B (B1 y) y := by rw [hB]; exact hasDerivAt_laplacePow hb0 0 hy
      have hsh : HasDerivAt (fun z : ℝ => B (z + 1)) (B1 (y + 1)) y := by
        have h1 : HasDerivAt B (B1 (y + 1)) (y + 1) := by
          rw [hB]; exact hasDerivAt_laplacePow hb0 0 (by linarith)
        exact h1.comp_add_const y 1
      exact ((h0.sub hsh).sub (hR_d y hy)).congr_deriv (by linarith [hd1_zero y hy])
    · simpa using (hB_t.sub (hB_t.comp (tendsto_atTop_add_const_right _ 1 tendsto_id))).sub hR_t
  have h0x := hd0_zero x hx; simp only [B, R] at h0x; linarith

/-- Binet's second log-Gamma formula (`n = 0`), proved via the Bohr-Mollerup characterization
and Stirling's asymptotic formula. -/
private lemma remainder_zero_eq_laplace {x : ℝ} (hx : 0 < x) :
    remainder 0 x = laplace (binetKernel 0) x := by
  set B : ℝ → ℝ := laplace (binetKernel 0)
  have hb0 := laplaceBound_binetKernel 0
  have hB : B = laplacePow (binetKernel 0) 0 := by ext y; simp [B, laplace, laplacePow]
  set g : ℝ → ℝ := fun y =>
    (y - 1 / 2) * Real.log y - y + (1 / 2) * Real.log (2 * Real.pi) + B y
  set f : ℝ → ℝ := fun y => Real.exp (g y)
  have hfeq : ∀ {y : ℝ}, 0 < y → f (y + 1) = y * f y := by
    intro y hy
    have hdiff := laplace_binetKernel_zero_diff hy
    have hlog : Real.log (1 + 1 / y) = Real.log (y + 1) - Real.log y := by
      have : 1 + 1 / y = (y + 1) / y := by field_simp
      rw [this, Real.log_div (by positivity) hy.ne']
    rw [hlog] at hdiff
    have hgeq : g (y + 1) = Real.log y + g y := by simp only [g, B] at hdiff ⊢; linarith
    simp only [f, hgeq, Real.exp_add, Real.exp_log hy]
  have hf_conv : ConvexOn ℝ (Ioi 0) (Real.log ∘ f) := by
    have hlg : EqOn (Real.log ∘ f) g (Ioi 0) := fun y _ => Real.log_exp (g y)
    refine (convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0) ?_
      (f' := fun y => Real.log y - 1 / (2 * y) + laplacePow (binetKernel 0) 1 y)
      (f'' := fun y => 1 / y + 1 / (2 * y ^ 2) + laplacePow (binetKernel 0) 2 y)
      ?_ ?_ ?_).congr hlg.symm
    · intro y (hy : 0 < y)
      have hc1 : ContinuousAt (fun z : ℝ =>
          (z - 1 / 2) * Real.log z - z + (1 / 2) * Real.log (2 * Real.pi)) y :=
        ((((continuousAt_id.sub continuousAt_const).mul (Real.continuousAt_log hy.ne')).sub
          continuousAt_id).add continuousAt_const)
      rw [show g = fun z => ((z - 1 / 2) * Real.log z - z + (1 / 2) * Real.log (2 * Real.pi)) +
        laplacePow (binetKernel 0) 0 z by ext z; simp [g, hB]]
      exact (hc1.add (hasDerivAt_laplacePow hb0 0 hy).continuousAt).continuousWithinAt
    · intro y hy
      rw [interior_Ioi] at hy
      have hy0 : 0 < y := hy
      have h1 : HasDerivAt (fun z : ℝ => (z - 1 / 2) * Real.log z)
          (1 * Real.log y + (y - 1 / 2) * y⁻¹) y :=
        ((hasDerivAt_id' y).sub_const (1 / 2 : ℝ)).mul (Real.hasDerivAt_log hy0.ne')
      have hd := (((h1.sub (hasDerivAt_id' y)).add_const
        ((1 / 2 : ℝ) * Real.log (2 * Real.pi))).add (hasDerivAt_laplacePow hb0 0 hy0))
      refine (hd.congr_of_eventuallyEq ?_ |>.congr_deriv ?_).hasDerivWithinAt
      · exact Filter.Eventually.of_forall fun z => by simp [g, hB]
      · have hyne : y ≠ 0 := hy0.ne'
        field_simp; ring
    · intro y hy
      rw [interior_Ioi] at hy
      have hy0 : 0 < y := hy
      have h1 := Real.hasDerivAt_log hy0.ne'
      have h2 : HasDerivAt (fun z : ℝ => (1 / 2 : ℝ) * z⁻¹) ((1 / 2 : ℝ) * (-(y ^ 2)⁻¹)) y :=
        (hasDerivAt_inv hy0.ne').const_mul (1 / 2 : ℝ)
      have hd := (h1.sub h2).add (hasDerivAt_laplacePow hb0 1 hy0)
      refine (hd.congr_of_eventuallyEq ?_ |>.congr_deriv ?_).hasDerivWithinAt
      · exact Filter.Eventually.of_forall fun z => by simp only [Pi.add_apply, Pi.sub_apply]; ring
      · have hyne : y ≠ 0 := hy0.ne'
        field_simp; ring
    · intro y hy
      rw [interior_Ioi] at hy
      have hy0 : 0 < y := hy
      have hB2 : 0 ≤ laplacePow (binetKernel 0) 2 y :=
        setIntegral_nonneg measurableSet_Ioi fun t _ =>
          mul_nonneg (mul_nonneg (sq_nonneg _) (binetKernel_nonneg 0 t)) (Real.exp_pos _).le
      have hrat : 0 ≤ 1 / y + 1 / (2 * y ^ 2) := by positivity
      linarith
  have hfact : ∀ k : ℕ, f ((k : ℝ) + 1) = (k ! : ℝ) * f 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have h1 : f (((k : ℝ) + 1) + 1) = ((k : ℝ) + 1) * f ((k : ℝ) + 1) :=
          hfeq (by positivity)
        push_cast [Nat.factorial_succ] at ih ⊢
        rw [show (k : ℝ) + 1 + 1 = ((k : ℝ) + 1) + 1 from rfl, h1, ih]; ring
  have hf1 : f 1 = 1 := by
    have hlogf1 : ∀ k : ℕ, 1 ≤ k →
        g 1 = Real.log (Real.sqrt Real.pi) - Real.log (Stirling.stirlingSeq k) + B (k : ℝ) := by
      intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hfk := congr_arg Real.log (hfact m)
      simp only [f, Real.log_exp] at hfk
      rw [Real.log_mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) (Real.exp_pos _).ne',
        Real.log_exp] at hfk
      have hfk2 : ((m + 1 : ℕ) : ℝ) * f ((m : ℝ) + 1) = ((m + 1)! : ℝ) * f 1 := by
        rw [hfact m, Nat.factorial_succ]; push_cast; ring
      have hst : Real.log (Stirling.stirlingSeq (m + 1)) =
          Real.log ((m + 1)! : ℝ) - (1 / 2) * Real.log (2 * ((m : ℝ) + 1)) -
            ((m : ℝ) + 1) * (Real.log ((m : ℝ) + 1) - 1) := by
        unfold Stirling.stirlingSeq
        have hn : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        have hpos1 : (0 : ℝ) < ((m + 1)! : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) := by positivity
        have hpos3 : (0 : ℝ) < (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by positivity
        rw [Real.log_div hpos1.ne' (mul_pos hpos2 hpos3).ne',
          Real.log_mul hpos2.ne' hpos3.ne', Real.log_sqrt (by positivity),
          Real.log_pow, Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp, hn]
        ring
      have hlogpi : (1 / 2 : ℝ) * Real.log (2 * Real.pi) =
          (1 / 2) * Real.log 2 + Real.log (Real.sqrt Real.pi) := by
        rw [Real.log_mul two_ne_zero Real.pi_pos.ne', Real.log_sqrt Real.pi_pos.le]; ring
      have hlog2m : (1 / 2 : ℝ) * Real.log (2 * ((m : ℝ) + 1)) =
          (1 / 2) * Real.log 2 + (1 / 2) * Real.log ((m : ℝ) + 1) := by
        rw [Real.log_mul two_ne_zero hm1.ne']; ring
      have hfac_succ : Real.log ((m + 1)! : ℝ) =
          Real.log ((m : ℝ) + 1) + Real.log (m ! : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul,
          Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
        push_cast; ring
      have hn : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hn, hst, hfac_succ, hlog2m]
      simp only [g, B, Real.log_one, mul_zero, zero_sub] at hfk ⊢
      linarith
    have hst_lim : Tendsto (fun k : ℕ =>
        Real.log (Real.sqrt Real.pi) - Real.log (Stirling.stirlingSeq k) + B (k : ℝ))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => Real.log (Stirling.stirlingSeq k)) atTop
          (𝓝 (Real.log (Real.sqrt Real.pi))) :=
        (Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp
          Stirling.tendsto_stirlingSeq_sqrt_pi
      have h2 : Tendsto (fun k : ℕ => B (k : ℝ)) atTop (𝓝 0) := by
        set C0 : ℝ := 2 * ∑' j : ℕ, 1 / twoPiMul j ^ 2
        refine squeeze_zero' ?_ ?_
          (show Tendsto (fun k : ℕ => C0 / (k : ℝ)) atTop (𝓝 0) from
            tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        · filter_upwards [eventually_ge_atTop 1] with k _
          exact setIntegral_nonneg measurableSet_Ioi fun t _ =>
            mul_nonneg (binetKernel_nonneg 0 t) (Real.exp_pos _).le
        · filter_upwards [eventually_ge_atTop 1] with k hk
          exact laplace_binetKernel_zero_le (Nat.cast_pos.mpr (by omega))
      simpa using ((tendsto_const_nhds (x := Real.log (Real.sqrt Real.pi))).sub h1).add h2
    have hg1 : g 1 = 0 := by
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hst_lim
      filter_upwards [eventually_ge_atTop 1] with k hk using hlogf1 k hk
    simp [f, hg1]
  have heq := Real.eq_Gamma_of_log_convex hf_conv hfeq
    (fun {_} _ => Real.exp_pos _) hf1 hx
  have hlog := congr_arg Real.log heq
  simp only [f, Real.log_exp, g] at hlog
  simp only [remainder, pow_zero, one_mul, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0),
    Finset.sum_empty, sub_zero]
  linarith

/-- Truncated Binet-Stirling integral representation for all `n : ℕ` and `x > 0`. -/
private lemma remainder_eq_laplace (n : ℕ) {x : ℝ} (hx : 0 < x) :
    remainder n x = laplace (binetKernel n) x := by
  induction n with
  | zero => exact remainder_zero_eq_laplace hx
  | succ n ih =>
      have hrec : remainder (n + 1) x =
          -(remainder n x - (-1 : ℝ) ^ n * (bernoulli (2 * (n + 1)) : ℝ) /
            (2 * ((n + 1 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) - 1) * x ^ (2 * (n + 1) - 1))) := by
        unfold remainder
        rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), pow_succ]
        ring
      rw [hrec, ih]
      have hker : ∀ t : ℝ, binetKernel n t + binetKernel (n + 1) t =
          (2 * ∑' j : ℕ, 1 / twoPiMul j ^ (2 * (n + 1))) * t ^ (2 * n) := by
        intro t
        unfold binetKernel
        have hts : (∑' j : ℕ, 1 / twoPiMul j ^ (2 * (n + 1))) * t ^ (2 * n) =
            ∑' j : ℕ, 1 / twoPiMul j ^ (2 * (n + 1)) * t ^ (2 * n) := tsum_mul_right.symm
        rw [← mul_add, ← (summable_binetKernel n t).tsum_add (summable_binetKernel (n + 1) t),
          mul_assoc, hts]
        congr 1; exact tsum_congr fun j => by
          have hc : 0 < twoPiMul j := twoPiMul_pos j
          have hpos : t ^ 2 + twoPiMul j ^ 2 ≠ 0 := by positivity
          have hcne : twoPiMul j ≠ 0 := hc.ne'
          rw [show 2 * (n + 1) = 2 * n + 2 from rfl, pow_add, pow_add]
          field_simp; ring
      have hadd : laplace (binetKernel n) x + laplace (binetKernel (n + 1)) x =
          (2 * ∑' j : ℕ, 1 / twoPiMul j ^ (2 * (n + 1))) *
            ((2 * n)! : ℝ) / x ^ (2 * n + 1) := by
        simp only [laplace]
        have hi1 : IntegrableOn (fun t => binetKernel n t * Real.exp (-x * t)) (Ioi 0) := by
          simpa using integrableOn_laplacePow (laplaceBound_binetKernel n) 0 hx
        have hi2 : IntegrableOn (fun t => binetKernel (n + 1) t * Real.exp (-x * t)) (Ioi 0) := by
          simpa using integrableOn_laplacePow (laplaceBound_binetKernel (n + 1)) 0 hx
        rw [← integral_add hi1 hi2]
        have hc : ∫ t in Ioi (0 : ℝ),
            (binetKernel n t * Real.exp (-x * t) + binetKernel (n + 1) t * Real.exp (-x * t)) =
            ∫ t in Ioi (0 : ℝ), (2 * ∑' j : ℕ, 1 / twoPiMul j ^ (2 * (n + 1))) *
              (t ^ (2 * n) * Real.exp (-x * t)) :=
          setIntegral_congr_fun measurableSet_Ioi fun t _ => by
            rw [← add_mul, hker t, mul_assoc]
        rw [hc, integral_const_mul, integral_pow_mul_exp_neg (2 * n) hx, mul_div_assoc]
      have hzeta : 2 * ∑' j : ℕ, 1 / twoPiMul j ^ (2 * (n + 1)) =
          (-1 : ℝ) ^ n * (bernoulli (2 * (n + 1)) : ℝ) / ((2 * (n + 1))! : ℝ) := by
        have h := (hasSum_inv_twoPiMul_pow (Nat.succ_ne_zero n)).tsum_eq
        have h1 : 2 * ∑' j : ℕ, 1 / twoPiMul j ^ (2 * (n + 1)) =
            ∑' j : ℕ, 2 / twoPiMul j ^ (2 * (n + 1)) := by
          rw [← tsum_mul_left]; exact tsum_congr fun j => by ring
        have h2 : (-1 : ℝ) ^ (n + 1 + 1) = (-1 : ℝ) ^ n := by rw [pow_succ, pow_succ]; ring
        rw [h1, h, h2]
      have hfac : ((2 * (n + 1))! : ℝ) =
          2 * ((n + 1 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) - 1) * ((2 * n)! : ℝ) := by
        rw [show 2 * (n + 1) = 2 * n + 2 from rfl, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      have hterm : (2 * ∑' j : ℕ, 1 / twoPiMul j ^ (2 * (n + 1))) *
          ((2 * n)! : ℝ) / x ^ (2 * n + 1) =
          (-1 : ℝ) ^ n * (bernoulli (2 * (n + 1)) : ℝ) /
            (2 * ((n + 1 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) - 1) *
              x ^ (2 * (n + 1) - 1)) := by
        rw [hzeta, hfac, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
        have hfne : ((2 * n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h1ne : (2 * ((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        have h2ne : (2 * ((n + 1 : ℕ) : ℝ) - 1) ≠ 0 := by
          have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
          linarith
        have hxne : x ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ hx.ne'
        field_simp
      linarith

private lemma deriv_remainder_eq_laplace (n m : ℕ) {x : ℝ} (hx : 0 < x) :
    (-1 : ℝ) ^ m * iteratedDeriv m (remainder n) x =
      laplace (fun t => t ^ m * binetKernel n t) x := by
  have hev : remainder n =ᶠ[𝓝 x] laplace (binetKernel n) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using remainder_eq_laplace n hy
  rw [hev.iteratedDeriv_eq, neg_one_pow_iteratedDeriv_laplace (laplaceBound_binetKernel n) m hx]
  rfl

/-! ### Section 3: Exact Riemann-Liouville fractional Laplace kernel via Fubini -/

private noncomputable def hSin (k : ℕ) (s : ℝ) : ℝ :=
  (1 + s ^ 2) ^ (-(k : ℝ) / 2) * Real.sin ((k : ℝ) * Real.arctan s)

private noncomputable def hCos (k : ℕ) (s : ℝ) : ℝ :=
  (1 + s ^ 2) ^ (-(k : ℝ) / 2) * Real.cos ((k : ℝ) * Real.arctan s)

private lemma abs_hSin_le (k : ℕ) (s : ℝ) : |hSin k s| ≤ (1 + s ^ 2) ^ (-(k : ℝ) / 2) := by
  have hp : 0 < (1 + s ^ 2) ^ (-(k : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  unfold hSin
  rw [abs_mul, abs_of_pos hp]
  exact mul_le_of_le_one_right hp.le (Real.abs_sin_le_one _)

private lemma abs_hSin_le_one (k : ℕ) (s : ℝ) : |hSin k s| ≤ 1 :=
  (abs_hSin_le k s).trans <| Real.rpow_le_one_of_one_le_of_nonpos
    (by nlinarith [sq_nonneg s]) (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)

private lemma abs_hCos_le_one (k : ℕ) (s : ℝ) : |hCos k s| ≤ 1 := by
  have hp : 0 < (1 + s ^ 2) ^ (-(k : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  unfold hCos
  rw [abs_mul, abs_of_pos hp]
  exact (mul_le_of_le_one_right hp.le (Real.abs_cos_le_one _)).trans <|
    Real.rpow_le_one_of_one_le_of_nonpos
      (by nlinarith [sq_nonneg s]) (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)

private lemma hasDerivAt_hCos (k : ℕ) (s : ℝ) :
    HasDerivAt (hCos k) (-(k : ℝ) * hSin (k + 1) s) s := by
  have h1s : 0 < 1 + s ^ 2 := by positivity
  have hr : HasDerivAt (fun u : ℝ => (1 + u ^ 2) ^ (-(k : ℝ) / 2))
      ((1 + s ^ 2) ^ (-(k : ℝ) / 2 - 1) * ((-(k : ℝ) / 2) * (2 * s))) s := by
    have hq : HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).const_add (1 : ℝ)
    exact (hq.rpow_const (Or.inl h1s.ne')).congr_deriv (by ring)
  have hc : HasDerivAt (fun u : ℝ => Real.cos ((k : ℝ) * Real.arctan u))
      (-Real.sin ((k : ℝ) * Real.arctan s) * ((k : ℝ) * (1 + s ^ 2)⁻¹)) s := by
    simpa [one_div] using ((Real.hasDerivAt_arctan s).const_mul (k : ℝ)).cos
  refine (hr.mul hc).congr_deriv ?_
  unfold hSin
  push_cast
  have hsin_add : Real.sin (((k : ℝ) + 1) * Real.arctan s) =
      Real.sin ((k : ℝ) * Real.arctan s) * Real.cos (Real.arctan s) +
        Real.cos ((k : ℝ) * Real.arctan s) * Real.sin (Real.arctan s) := by
    rw [add_mul, one_mul, Real.sin_add]
  rw [hsin_add, Real.cos_arctan, Real.sin_arctan, Real.sqrt_eq_rpow]
  have hp1 : (1 + s ^ 2) ^ (-((k : ℝ) + 1) / 2) * (1 / (1 + s ^ 2) ^ (1 / 2 : ℝ)) =
      (1 + s ^ 2) ^ (-(k : ℝ) / 2 - 1) := by
    rw [one_div, ← Real.rpow_neg h1s.le, ← Real.rpow_add h1s]; congr 1; ring
  have hp2 : (1 + s ^ 2) ^ (-(k : ℝ) / 2) * (1 + s ^ 2)⁻¹ =
      (1 + s ^ 2) ^ (-(k : ℝ) / 2 - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add h1s]; ring_nf
  have hrew : -(k : ℝ) * ((1 + s ^ 2) ^ (-((k : ℝ) + 1) / 2) *
      (Real.sin ((k : ℝ) * Real.arctan s) * (1 / (1 + s ^ 2) ^ (1 / 2 : ℝ)) +
        Real.cos ((k : ℝ) * Real.arctan s) * (s / (1 + s ^ 2) ^ (1 / 2 : ℝ)))) =
      -(k : ℝ) * ((1 + s ^ 2) ^ (-((k : ℝ) + 1) / 2) * (1 / (1 + s ^ 2) ^ (1 / 2 : ℝ))) *
        (Real.sin ((k : ℝ) * Real.arctan s) + s * Real.cos ((k : ℝ) * Real.arctan s)) := by ring
  have hrew2 : (1 + s ^ 2) ^ (-(k : ℝ) / 2 - 1) * (-(k : ℝ) / 2 * (2 * s)) *
        Real.cos ((k : ℝ) * Real.arctan s) +
      (1 + s ^ 2) ^ (-(k : ℝ) / 2) *
        (-Real.sin ((k : ℝ) * Real.arctan s) * ((k : ℝ) * (1 + s ^ 2)⁻¹)) =
      -(k : ℝ) * (1 + s ^ 2) ^ (-(k : ℝ) / 2 - 1) * s * Real.cos ((k : ℝ) * Real.arctan s) -
        (k : ℝ) * ((1 + s ^ 2) ^ (-(k : ℝ) / 2) * (1 + s ^ 2)⁻¹) *
          Real.sin ((k : ℝ) * Real.arctan s) := by ring
  rw [hrew, hp1, hrew2, hp2]
  ring

private lemma hasDerivAt_hSin (k : ℕ) (s : ℝ) :
    HasDerivAt (hSin k) ((k : ℝ) * hCos (k + 1) s) s := by
  have h1s : 0 < 1 + s ^ 2 := by positivity
  have hr : HasDerivAt (fun u : ℝ => (1 + u ^ 2) ^ (-(k : ℝ) / 2))
      ((1 + s ^ 2) ^ (-(k : ℝ) / 2 - 1) * ((-(k : ℝ) / 2) * (2 * s))) s := by
    have hq : HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).const_add (1 : ℝ)
    exact (hq.rpow_const (Or.inl h1s.ne')).congr_deriv (by ring)
  have hs : HasDerivAt (fun u : ℝ => Real.sin ((k : ℝ) * Real.arctan u))
      (Real.cos ((k : ℝ) * Real.arctan s) * ((k : ℝ) * (1 + s ^ 2)⁻¹)) s := by
    simpa [one_div] using ((Real.hasDerivAt_arctan s).const_mul (k : ℝ)).sin
  refine (hr.mul hs).congr_deriv ?_
  unfold hCos
  push_cast
  have hcos_add : Real.cos (((k : ℝ) + 1) * Real.arctan s) =
      Real.cos ((k : ℝ) * Real.arctan s) * Real.cos (Real.arctan s) -
        Real.sin ((k : ℝ) * Real.arctan s) * Real.sin (Real.arctan s) := by
    rw [add_mul, one_mul, Real.cos_add]
  rw [hcos_add, Real.cos_arctan, Real.sin_arctan, Real.sqrt_eq_rpow]
  have hp1 : (1 + s ^ 2) ^ (-((k : ℝ) + 1) / 2) * (1 / (1 + s ^ 2) ^ (1 / 2 : ℝ)) =
      (1 + s ^ 2) ^ (-(k : ℝ) / 2 - 1) := by
    rw [one_div, ← Real.rpow_neg h1s.le, ← Real.rpow_add h1s]; congr 1; ring
  have hp2 : (1 + s ^ 2) ^ (-(k : ℝ) / 2) * (1 + s ^ 2)⁻¹ =
      (1 + s ^ 2) ^ (-(k : ℝ) / 2 - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add h1s]; ring_nf
  have hrew : (k : ℝ) * ((1 + s ^ 2) ^ (-((k : ℝ) + 1) / 2) *
      (Real.cos ((k : ℝ) * Real.arctan s) * (1 / (1 + s ^ 2) ^ (1 / 2 : ℝ)) -
        Real.sin ((k : ℝ) * Real.arctan s) * (s / (1 + s ^ 2) ^ (1 / 2 : ℝ)))) =
      (k : ℝ) * ((1 + s ^ 2) ^ (-((k : ℝ) + 1) / 2) * (1 / (1 + s ^ 2) ^ (1 / 2 : ℝ))) *
        (Real.cos ((k : ℝ) * Real.arctan s) - s * Real.sin ((k : ℝ) * Real.arctan s)) := by ring
  have hrew2 : (1 + s ^ 2) ^ (-(k : ℝ) / 2 - 1) * (-(k : ℝ) / 2 * (2 * s)) *
        Real.sin ((k : ℝ) * Real.arctan s) +
      (1 + s ^ 2) ^ (-(k : ℝ) / 2) *
        (Real.cos ((k : ℝ) * Real.arctan s) * ((k : ℝ) * (1 + s ^ 2)⁻¹)) =
      -(k : ℝ) * (1 + s ^ 2) ^ (-(k : ℝ) / 2 - 1) * s * Real.sin ((k : ℝ) * Real.arctan s) +
        (k : ℝ) * ((1 + s ^ 2) ^ (-(k : ℝ) / 2) * (1 + s ^ 2)⁻¹) *
          Real.cos ((k : ℝ) * Real.arctan s) := by ring
  rw [hrew, hp1, hrew2, hp2]
  ring

private lemma continuous_hSin (k : ℕ) : Continuous (hSin k) :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_hSin k s).continuousAt

private lemma continuous_hCos (k : ℕ) : Continuous (hCos k) :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_hCos k s).continuousAt

private lemma ibp_hCos (k : ℕ) {y : ℝ} (hy : 0 < y) :
    (k : ℝ) * ∫ s in Ioi (0 : ℝ), hSin (k + 1) s * Real.exp (-y * s) =
      1 - y * ∫ s in Ioi (0 : ℝ), hCos k s * Real.exp (-y * s) := by
  have hint1 : IntegrableOn (fun s : ℝ => hSin (k + 1) s * Real.exp (-y * s)) (Ioi 0) :=
    (show IntegrableOn (fun s : ℝ => Real.exp (-y * s)) (Ioi 0) volume from
      by simpa using integrableOn_pow_mul_exp_neg 0 hy).mono'
      ((show Continuous fun s : ℝ => hSin (k + 1) s * Real.exp (-y * s) from
        (continuous_hSin (k + 1)).mul
          (continuous_const.mul continuous_id').rexp).aestronglyMeasurable)
      (by filter_upwards with s
          rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_left (Real.exp_pos _).le (abs_hSin_le_one _ s))
  have hint2 : IntegrableOn (fun s : ℝ => hCos k s * Real.exp (-y * s)) (Ioi 0) :=
    (show IntegrableOn (fun s : ℝ => Real.exp (-y * s)) (Ioi 0) volume from
      by simpa using integrableOn_pow_mul_exp_neg 0 hy).mono'
      ((show Continuous fun s : ℝ => hCos k s * Real.exp (-y * s) from
        (continuous_hCos k).mul
          (continuous_const.mul continuous_id').rexp).aestronglyMeasurable)
      (by filter_upwards with s
          rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_left (Real.exp_pos _).le (abs_hCos_le_one _ s))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun s => hCos k s * Real.exp (-y * s))
    (f' := fun s => (-(k : ℝ) * hSin (k + 1) s - y * hCos k s) * Real.exp (-y * s))
    (fun s _ => by
      exact ((hasDerivAt_hCos k s).mul
        (show HasDerivAt (fun u => Real.exp (-y * u)) (-y * Real.exp (-y * s)) s from
          ((hasDerivAt_id' s).const_mul (-y)).exp.congr_deriv (by ring))).congr_deriv (by ring))
    (MeasureTheory.IntegrableOn.congr_fun ((hint1.const_mul (-(k : ℝ))).sub (hint2.const_mul y))
      (fun s _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi)
    (squeeze_zero_norm (fun s => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (abs_hCos_le_one k s))
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hy))))
  have hf0 : hCos k 0 * Real.exp (-y * 0) = 1 := by simp [hCos]
  rw [hf0] at hftc
  have hsplit : ∫ s in Ioi (0 : ℝ),
      (-(k : ℝ) * hSin (k + 1) s - y * hCos k s) * Real.exp (-y * s) =
      -(k : ℝ) * (∫ s in Ioi (0 : ℝ), hSin (k + 1) s * Real.exp (-y * s)) -
        y * (∫ s in Ioi (0 : ℝ), hCos k s * Real.exp (-y * s)) := by
    have heq : (fun s : ℝ => (-(k : ℝ) * hSin (k + 1) s - y * hCos k s) * Real.exp (-y * s)) =
        fun s => -(k : ℝ) * (hSin (k + 1) s * Real.exp (-y * s)) -
          y * (hCos k s * Real.exp (-y * s)) := by ext s; ring
    rw [heq, integral_sub (hint1.const_mul _) (hint2.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hsplit] at hftc
  linarith

private lemma ibp_hSin (k : ℕ) {y : ℝ} (hy : 0 < y) :
    (k : ℝ) * ∫ s in Ioi (0 : ℝ), hCos (k + 1) s * Real.exp (-y * s) =
      y * ∫ s in Ioi (0 : ℝ), hSin k s * Real.exp (-y * s) := by
  have hint1 : IntegrableOn (fun s : ℝ => hCos (k + 1) s * Real.exp (-y * s)) (Ioi 0) :=
    (show IntegrableOn (fun s : ℝ => Real.exp (-y * s)) (Ioi 0) volume from
      by simpa using integrableOn_pow_mul_exp_neg 0 hy).mono'
      ((show Continuous fun s : ℝ => hCos (k + 1) s * Real.exp (-y * s) from
        (continuous_hCos (k + 1)).mul
          (continuous_const.mul continuous_id').rexp).aestronglyMeasurable)
      (by filter_upwards with s
          rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_left (Real.exp_pos _).le (abs_hCos_le_one _ s))
  have hint2 : IntegrableOn (fun s : ℝ => hSin k s * Real.exp (-y * s)) (Ioi 0) :=
    (show IntegrableOn (fun s : ℝ => Real.exp (-y * s)) (Ioi 0) volume from
      by simpa using integrableOn_pow_mul_exp_neg 0 hy).mono'
      ((show Continuous fun s : ℝ => hSin k s * Real.exp (-y * s) from
        (continuous_hSin k).mul
          (continuous_const.mul continuous_id').rexp).aestronglyMeasurable)
      (by filter_upwards with s
          rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_left (Real.exp_pos _).le (abs_hSin_le_one _ s))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun s => hSin k s * Real.exp (-y * s))
    (f' := fun s => ((k : ℝ) * hCos (k + 1) s - y * hSin k s) * Real.exp (-y * s))
    (fun s _ => by
      exact ((hasDerivAt_hSin k s).mul
        (show HasDerivAt (fun u => Real.exp (-y * u)) (-y * Real.exp (-y * s)) s from
          ((hasDerivAt_id' s).const_mul (-y)).exp.congr_deriv (by ring))).congr_deriv (by ring))
    (MeasureTheory.IntegrableOn.congr_fun ((hint1.const_mul (k : ℝ)).sub (hint2.const_mul y))
      (fun s _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi)
    (squeeze_zero_norm (fun s => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (abs_hSin_le_one k s))
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hy))))
  have hf0 : hSin k 0 * Real.exp (-y * 0) = 0 := by simp [hSin]
  rw [hf0] at hftc
  have hsplit : ∫ s in Ioi (0 : ℝ),
      ((k : ℝ) * hCos (k + 1) s - y * hSin k s) * Real.exp (-y * s) =
      (k : ℝ) * (∫ s in Ioi (0 : ℝ), hCos (k + 1) s * Real.exp (-y * s)) -
        y * (∫ s in Ioi (0 : ℝ), hSin k s * Real.exp (-y * s)) := by
    have heq : (fun s : ℝ => ((k : ℝ) * hCos (k + 1) s - y * hSin k s) * Real.exp (-y * s)) =
        fun s => (k : ℝ) * (hCos (k + 1) s * Real.exp (-y * s)) -
          y * (hSin k s * Real.exp (-y * s)) := by ext s; ring
    rw [heq, integral_sub (hint1.const_mul _) (hint2.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hsplit] at hftc
  linarith

private lemma laplace_rat_eq_hSin :
    ∀ (N : ℕ), 1 ≤ N → ∀ {y : ℝ}, 0 < y →
      y ^ (N - 1) * (∫ s in Ioi (0 : ℝ), s ^ N / (1 + s ^ 2) * Real.exp (-y * s)) =
        ((N - 1)! : ℝ) * ∫ s in Ioi (0 : ℝ), hSin N s * Real.exp (-y * s)
  | 0, h, _, _ => by omega
  | 1, _, y, _ => by
      simp only [Nat.sub_self, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      have h1s : 0 < 1 + s ^ 2 := by positivity
      simp only [hSin, Nat.cast_one, one_mul, Real.sin_arctan, Real.sqrt_eq_rpow, pow_one]
      have hrew : (1 + s ^ 2) ^ (-(1 : ℝ) / 2) * (s / (1 + s ^ 2) ^ (1 / 2 : ℝ)) =
          s * ((1 + s ^ 2) ^ (-(1 : ℝ) / 2) * ((1 + s ^ 2) ^ (1 / 2 : ℝ))⁻¹) := by ring
      rw [hrew, ← Real.rpow_neg h1s.le, ← Real.rpow_add h1s]
      norm_num
      rw [Real.rpow_neg_one, ← div_eq_mul_inv]
  | 2, _, y, hy => by
      have hibp := ibp_hCos 1 hy
      simp only [Nat.cast_one, one_mul, show 2 - 1 = 1 from rfl, pow_one, Nat.factorial_one]
        at hibp ⊢
      have hc1 : ∀ s : ℝ, hCos 1 s = 1 / (1 + s ^ 2) := fun s => by
        have h1s : 0 < 1 + s ^ 2 := by positivity
        simp only [hCos, Nat.cast_one, one_mul, Real.cos_arctan, Real.sqrt_eq_rpow, one_div,
          ← Real.rpow_neg h1s.le, ← Real.rpow_add h1s]
        norm_num
        rw [Real.rpow_neg_one]
      have hint0 := integrableOn_pow_mul_exp_neg 0 hy
      have hintc : IntegrableOn (fun s : ℝ => 1 / (1 + s ^ 2) * Real.exp (-y * s)) (Ioi 0) :=
        hint0.mono'
          (((continuous_const.div (continuous_const.add (continuous_pow 2))
            fun s : ℝ => ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg s))).mul
            (Real.continuous_exp.comp
              (continuous_const.mul continuous_id'))).aestronglyMeasurable)
          (by filter_upwards with s
              simp only [pow_zero, one_mul, norm_mul,
                Real.norm_of_nonneg (Real.exp_pos _).le]
              refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
              rw [Real.norm_of_nonneg (by positivity)]
              exact div_le_one_of_le₀ (by nlinarith [sq_nonneg s]) (by positivity))
      have hdecomp : ∫ s in Ioi (0 : ℝ), s ^ 2 / (1 + s ^ 2) * Real.exp (-y * s) =
          (∫ s in Ioi (0 : ℝ), s ^ 0 * Real.exp (-y * s)) -
            ∫ s in Ioi (0 : ℝ), 1 / (1 + s ^ 2) * Real.exp (-y * s) := by
        rw [← integral_sub hint0 hintc]
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
        have : 1 + s ^ 2 ≠ 0 := by positivity
        field_simp; ring
      rw [hdecomp, integral_pow_mul_exp_neg 0 hy, hibp]
      simp_rw [hc1]
      have hyne : y ≠ 0 := hy.ne'
      simp only [Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
      field_simp
  | N + 3, _, y, hy => by
      have ih := laplace_rat_eq_hSin (N + 1) (by omega) hy
      set m : ℕ := N + 1
      have hm1 : 1 ≤ m := by omega
      have hintm := integrableOn_pow_mul_exp_neg m hy
      have hintr : IntegrableOn (fun s : ℝ => s ^ m / (1 + s ^ 2) * Real.exp (-y * s)) (Ioi 0) :=
        hintm.mono'
          ((((continuous_pow m).div (continuous_const.add (continuous_pow 2))
            fun s : ℝ => ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg s))).mul
            (Real.continuous_exp.comp
              (continuous_const.mul continuous_id'))).aestronglyMeasurable)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
              rw [norm_mul, norm_div, Real.norm_of_nonneg (pow_nonneg hs.le m),
                Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le]
              gcongr
              exact div_le_self (pow_nonneg hs.le m) (by nlinarith [sq_nonneg s]))
      have hdecomp : ∫ s in Ioi (0 : ℝ), s ^ (m + 2) / (1 + s ^ 2) * Real.exp (-y * s) =
          (∫ s in Ioi (0 : ℝ), s ^ m * Real.exp (-y * s)) -
            ∫ s in Ioi (0 : ℝ), s ^ m / (1 + s ^ 2) * Real.exp (-y * s) := by
        rw [← integral_sub hintm hintr]
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
        have : 1 + s ^ 2 ≠ 0 := by positivity
        rw [pow_add]; field_simp; ring
      have hlhs : y ^ (m + 1) *
          (∫ s in Ioi (0 : ℝ), s ^ (m + 2) / (1 + s ^ 2) * Real.exp (-y * s)) =
          (m ! : ℝ) - y ^ 2 *
            (y ^ (m - 1) * ∫ s in Ioi (0 : ℝ), s ^ m / (1 + s ^ 2) * Real.exp (-y * s)) := by
        rw [hdecomp, integral_pow_mul_exp_neg m hy, mul_sub,
          mul_div_cancel₀ _ (pow_ne_zero _ hy.ne')]
        have hpow : y ^ (m + 1) = y ^ 2 * y ^ (m - 1) := by
          rw [← pow_add, show 2 + (m - 1) = m + 1 by omega]
        rw [hpow, mul_assoc]
      have h1 := ibp_hCos (m + 1) hy
      have h2 := ibp_hSin m hy
      have hrhs : ((m + 1)! : ℝ) *
          (∫ s in Ioi (0 : ℝ), hSin (m + 2) s * Real.exp (-y * s)) =
          (m ! : ℝ) - y ^ 2 *
            (((m - 1)! : ℝ) * ∫ s in Ioi (0 : ℝ), hSin m s * Real.exp (-y * s)) := by
        have hfac1 : ((m + 1)! : ℝ) = (m ! : ℝ) * ((m + 1 : ℕ) : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hfac2 : (m ! : ℝ) = ((m - 1)! : ℝ) * (m : ℝ) := by
          simp only [m, Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; ring
        rw [hfac1, mul_assoc, h1, mul_sub, mul_one]
        have : (m ! : ℝ) * (y * ∫ s in Ioi (0 : ℝ), hCos (m + 1) s * Real.exp (-y * s)) =
            y * ((m - 1)! : ℝ) *
              ((m : ℝ) * ∫ s in Ioi (0 : ℝ), hCos (m + 1) s * Real.exp (-y * s)) := by
          rw [hfac2]; ring
        rw [this, h2]; ring
      change y ^ (m + 1) * (∫ s in Ioi (0 : ℝ), s ^ (m + 2) / (1 + s ^ 2) * Real.exp (-y * s)) =
        ((m + 1)! : ℝ) * ∫ s in Ioi (0 : ℝ), hSin (m + 2) s * Real.exp (-y * s)
      rw [hlhs, ih, hrhs]

private noncomputable def gKernel (N : ℕ) (x : ℝ) : ℝ :=
  hSin N (x / (N : ℝ))

private noncomputable def gPrim (N : ℕ) (x : ℝ) : ℝ :=
  ((N : ℝ) / ((N : ℝ) - 1)) * (1 - hCos (N - 1) (x / (N : ℝ)))

private noncomputable def fracKernel (N : ℕ) (θ y : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..y, (y - x) ^ (-θ) * gKernel N x

private lemma abs_gKernel_le (N : ℕ) (x : ℝ) :
    |gKernel N x| ≤ (1 + (x / (N : ℝ)) ^ 2) ^ (-(N : ℝ) / 2) :=
  abs_hSin_le N (x / (N : ℝ))

private lemma abs_gKernel_le_one (N : ℕ) (x : ℝ) : |gKernel N x| ≤ 1 :=
  abs_hSin_le_one N (x / (N : ℝ))

private lemma hasDerivAt_gPrim {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    HasDerivAt (gPrim N) (gKernel N x) x := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hc : HasDerivAt (fun u : ℝ => hCos (N - 1) (u / (N : ℝ)))
      (-((N - 1 : ℕ) : ℝ) * hSin (N - 1 + 1) (x / (N : ℝ)) * ((1 : ℝ) / (N : ℝ))) x := by
    have h1 := hasDerivAt_hCos (N - 1) (x / (N : ℝ))
    have h2 : HasDerivAt (fun u : ℝ => u / (N : ℝ)) ((1 : ℝ) / (N : ℝ)) x := by
      simpa [one_div] using (hasDerivAt_id' x).div_const (N : ℝ)
    exact h1.comp x h2
  refine ((hc.const_sub (1 : ℝ)).const_mul ((N : ℝ) / ((N : ℝ) - 1))).congr_deriv ?_
  unfold gKernel
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  field_simp

private lemma gPrim_zero (N : ℕ) : gPrim N 0 = 0 := by
  simp [gPrim, hCos]

private lemma gPrim_bounds {N : ℕ} (hN : 4 ≤ N) (x : ℝ) :
    0 ≤ gPrim N x ∧ gPrim N x ≤ 3 := by
  have hNr : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hrat0 : 0 ≤ (N : ℝ) / ((N : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
  have hrat : (N : ℝ) / ((N : ℝ) - 1) ≤ 4 / 3 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hc := abs_le.mp (abs_hCos_le_one (N - 1) (x / (N : ℝ)))
  unfold gPrim
  exact ⟨mul_nonneg hrat0 (by linarith), by nlinarith⟩

private lemma gPrim_ge {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    1 - (1 + (x / (N : ℝ)) ^ 2) ^ (-((N : ℝ) - 1) / 2) ≤ gPrim N x := by
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h1 : 1 ≤ (N : ℝ) / ((N : ℝ) - 1) :=
    (one_le_div (by linarith)).mpr (by linarith)
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hc : hCos (N - 1) (x / (N : ℝ)) ≤ (1 + (x / (N : ℝ)) ^ 2) ^ (-((N : ℝ) - 1) / 2) := by
    unfold hCos
    rw [hcast]
    exact mul_le_of_le_one_right (Real.rpow_pos_of_pos (by positivity) _).le (Real.cos_le_one _)
  have hnn : 0 ≤ 1 - hCos (N - 1) (x / (N : ℝ)) := by
    linarith [(abs_le.mp (abs_hCos_le_one (N - 1) (x / (N : ℝ)))).2]
  unfold gPrim
  calc 1 - (1 + (x / (N : ℝ)) ^ 2) ^ (-((N : ℝ) - 1) / 2)
      ≤ 1 - hCos (N - 1) (x / (N : ℝ)) := by linarith
    _ ≤ ((N : ℝ) / ((N : ℝ) - 1)) * (1 - hCos (N - 1) (x / (N : ℝ))) :=
        le_mul_of_one_le_left hnn h1

private lemma intervalIntegrable_rpow_sub {θ y : ℝ} (hθ : θ < 1) (_hy : 0 ≤ y) :
    IntervalIntegrable (fun x : ℝ => (y - x) ^ (-θ)) volume 0 y := by
  have h : IntervalIntegrable (fun w : ℝ => w ^ (-θ)) volume 0 y :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 := h.comp_sub_left y
  simpa using h2.symm

private lemma integral_rpow_sub {θ y : ℝ} (hθ : θ < 1) (_hy : 0 ≤ y) :
    ∫ x in (0 : ℝ)..y, (y - x) ^ (-θ) = y ^ (1 - θ) / (1 - θ) := by
  rw [intervalIntegral.integral_comp_sub_left (fun w : ℝ => w ^ (-θ)) y, sub_self, sub_zero,
    integral_rpow (Or.inl (by linarith))]
  rw [show -θ + 1 = 1 - θ by ring, Real.zero_rpow (by linarith), sub_zero]

private lemma intervalIntegrable_fracKernel (N : ℕ) {θ y : ℝ} (hθ : θ < 1) (hy : 0 ≤ y) :
    IntervalIntegrable (fun x : ℝ => (y - x) ^ (-θ) * gKernel N x) volume 0 y := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy]
  have hdom := (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mp
    (intervalIntegrable_rpow_sub hθ hy)
  refine hdom.mono' ?_ ?_
  · exact (((continuous_const.sub continuous_id').measurable.pow_const (-θ)).mul
      ((continuous_hSin N).comp (continuous_id'.div_const _)).measurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hsub : 0 ≤ y - x := sub_nonneg.mpr hx.2
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hsub _), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hsub _) (abs_gKernel_le_one N x)

private lemma abs_fracKernel_le (N : ℕ) {θ y : ℝ} (hθ : θ < 1) (hy : 0 ≤ y) :
    |fracKernel N θ y| ≤ y ^ (1 - θ) / (1 - θ) := by
  unfold fracKernel
  rw [intervalIntegral.integral_of_le hy]
  have hdom := (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mp
    (intervalIntegrable_rpow_sub hθ hy)
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mp
    (intervalIntegrable_fracKernel N hθ hy)
  calc |∫ x in Ioc (0 : ℝ) y, (y - x) ^ (-θ) * gKernel N x|
      ≤ ∫ x in Ioc (0 : ℝ) y, ‖(y - x) ^ (-θ) * gKernel N x‖ :=
        Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ioc (0 : ℝ) y, (y - x) ^ (-θ) := by
        refine setIntegral_mono_on hint.norm hdom measurableSet_Ioc fun x hx => ?_
        have hsub : 0 ≤ y - x := sub_nonneg.mpr hx.2
        rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hsub _), Real.norm_eq_abs]
        exact mul_le_of_le_one_right (Real.rpow_nonneg hsub _) (abs_gKernel_le_one N x)
    _ = y ^ (1 - θ) / (1 - θ) := by
        rw [← intervalIntegral.integral_of_le hy, integral_rpow_sub hθ hy]

private lemma continuousOn_fracKernel (N : ℕ) {θ : ℝ} (_hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ContinuousOn (fracKernel N θ) (Ici 0) := by
  have hsub : ∀ y : ℝ, 0 ≤ y →
      fracKernel N θ y = y ^ (1 - θ) * ∫ u in (0 : ℝ)..1, u ^ (-θ) * gKernel N (y * (1 - u)) := by
    intro y hy
    rcases eq_or_lt_of_le hy with rfl | hypos
    · simp [fracKernel, Real.zero_rpow (by linarith : 1 - θ ≠ 0)]
    unfold fracKernel
    have hcv := intervalIntegral.integral_comp_sub_left
      (fun w => w ^ (-θ) * gKernel N (y - w)) y (a := 0) (b := y)
    simp only [sub_sub_cancel, sub_self, sub_zero] at hcv
    rw [hcv]
    have hmul := intervalIntegral.integral_comp_mul_left
      (fun w => w ^ (-θ) * gKernel N (y - w)) hypos.ne' (a := 0) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul] at hmul
    have hmul' : ∫ w in (0 : ℝ)..y, w ^ (-θ) * gKernel N (y - w) =
        y * ∫ u in (0 : ℝ)..1, (y * u) ^ (-θ) * gKernel N (y - y * u) := by
      rw [← inv_mul_eq_iff_eq_mul₀ hypos.ne', ← hmul]
    have hcm : y * ∫ u in (0 : ℝ)..1, (y * u) ^ (-θ) * gKernel N (y - y * u) =
        ∫ u in (0 : ℝ)..1, y * ((y * u) ^ (-θ) * gKernel N (y - y * u)) :=
      (intervalIntegral.integral_const_mul y _).symm
    have hcm2 : y ^ (1 - θ) * ∫ u in (0 : ℝ)..1, u ^ (-θ) * gKernel N (y * (1 - u)) =
        ∫ u in (0 : ℝ)..1, y ^ (1 - θ) * (u ^ (-θ) * gKernel N (y * (1 - u))) :=
      (intervalIntegral.integral_const_mul (y ^ (1 - θ)) _).symm
    rw [hmul', hcm, hcm2]
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hu0 : 0 ≤ u := (by simpa using hu : u ∈ Icc (0 : ℝ) 1).1
    rw [Real.mul_rpow hypos.le hu0, show y - y * u = y * (1 - u) by ring]
    have hyp : y * y ^ (-θ) = y ^ (1 - θ) := by
      have h := Real.rpow_add hypos 1 (-θ); rw [Real.rpow_one] at h; rw [← h]; ring_nf
    calc y * ((y ^ (-θ) * u ^ (-θ)) * gKernel N (y * (1 - u)))
        = (y * y ^ (-θ)) * (u ^ (-θ) * gKernel N (y * (1 - u))) := by ring
      _ = y ^ (1 - θ) * (u ^ (-θ) * gKernel N (y * (1 - u))) := by rw [hyp]
  refine ContinuousOn.congr ?_ fun y (hy : 0 ≤ y) => hsub y hy
  refine (continuousOn_id.rpow_const fun _ _ => Or.inr (by linarith)).mul ?_
  have hcont_int : Continuous fun y : ℝ =>
      ∫ u in (0 : ℝ)..1, u ^ (-θ) * gKernel N (y * (1 - u)) := by
    refine intervalIntegral.continuous_of_dominated_interval
      (bound := fun u : ℝ => u ^ (-θ)) (fun y => ?_) (fun y => ?_)
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)) ?_
    · refine Measurable.aestronglyMeasurable ((measurable_id.pow_const (-θ)).mul ?_)
      exact ((continuous_hSin N).comp
        ((continuous_const.mul (continuous_const.sub continuous_id')).div_const _)).measurable
    · filter_upwards with u hu
      have hu0 : 0 ≤ u := (by simpa using hu : u ∈ Ioc (0 : ℝ) 1).1.le
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hu0 _), Real.norm_eq_abs]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hu0 _) (abs_gKernel_le_one N _)
    · filter_upwards with u _
      exact continuous_const.mul ((continuous_hSin N).comp
        ((continuous_id'.mul continuous_const).div_const _))
  exact hcont_int.continuousOn

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b56f7b7c224a079c0d7aa4a41e2985628bc5e8bb/proofs/arxiv-2610.33699.lean#L1862-L1899 (via LTS Wiki)
private lemma scaled_fracKernel {N : ℕ} (hNpos : (0 : ℝ) < (N : ℝ))
    {θ u : ℝ} (hu : 0 < u) :
    ∫ s in (0 : ℝ)..u, (u - s) ^ (-θ) * hSin N s =
    (N : ℝ) ^ (θ - 1) * fracKernel N θ ((N : ℝ) * u) := by
  unfold fracKernel gKernel
  have hm := intervalIntegral.integral_comp_mul_left
    (fun x : ℝ => ((N : ℝ) * u - x) ^ (-θ) * hSin N (x / (N : ℝ)))
    hNpos.ne' (a := 0) (b := u)
  simp only [mul_zero, smul_eq_mul] at hm
  have hcm1 : (N : ℝ)⁻¹ * ∫ x in (0 : ℝ)..((N : ℝ) * u),
      ((N : ℝ) * u - x) ^ (-θ) * hSin N (x / (N : ℝ)) =
      ∫ s in (0 : ℝ)..u, ((N : ℝ) * u - (N : ℝ) * s) ^ (-θ) *
        hSin N ((N : ℝ) * s / (N : ℝ)) := hm.symm
  have hcm2 : (N : ℝ) ^ (θ - 1) *
      (∫ x in (0 : ℝ)..((N : ℝ) * u),
        ((N : ℝ) * u - x) ^ (-θ) * hSin N (x / (N : ℝ))) =
      ∫ s in (0 : ℝ)..u, (N : ℝ) ^ (θ - 1) * ((N : ℝ) *
        (((N : ℝ) * u - (N : ℝ) * s) ^ (-θ) * hSin N ((N : ℝ) * s / (N : ℝ)))) := by
    have hinv : ∫ x in (0 : ℝ)..((N : ℝ) * u),
        ((N : ℝ) * u - x) ^ (-θ) * hSin N (x / (N : ℝ)) =
        (N : ℝ) * ∫ s in (0 : ℝ)..u, ((N : ℝ) * u - (N : ℝ) * s) ^ (-θ) *
          hSin N ((N : ℝ) * s / (N : ℝ)) := by
      rw [← hcm1, ← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
    rw [hinv, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
  rw [hcm2]
  refine intervalIntegral.integral_congr fun s hs' => ?_
  have hsu : 0 ≤ u - s := sub_nonneg.mpr (by simpa [hu.le] using hs' : s ∈ Icc 0 u).2
  rw [show (N : ℝ) * u - (N : ℝ) * s = (N : ℝ) * (u - s) by ring,
    Real.mul_rpow hNpos.le hsu, mul_div_cancel_left₀ s hNpos.ne']
  have hNp : (N : ℝ) ^ (θ - 1) * ((N : ℝ) * (N : ℝ) ^ (-θ)) = 1 := by
    have h1 := Real.rpow_add hNpos 1 (-θ)
    rw [Real.rpow_one] at h1
    rw [← h1, ← Real.rpow_add hNpos,
      show θ - 1 + (1 + -θ) = 0 by ring, Real.rpow_zero]
  calc (u - s) ^ (-θ) * hSin N s
      = ((N : ℝ) ^ (θ - 1) * ((N : ℝ) * (N : ℝ) ^ (-θ))) *
          ((u - s) ^ (-θ) * hSin N s) := by rw [hNp, one_mul]
    _ = (N : ℝ) ^ (θ - 1) * ((N : ℝ) *
          ((N : ℝ) ^ (-θ) * (u - s) ^ (-θ) * hSin N s)) := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b56f7b7c224a079c0d7aa4a41e2985628bc5e8bb/proofs/arxiv-2610.33699.lean#L1689-L2259 (via LTS Wiki)
private lemma laplace_rat_eq_fracKernel {N : ℕ} (hN : 2 ≤ N) {θ y : ℝ}
    (_hθ0 : 0 < θ) (hθ1 : θ < 1) (hy : 0 < y) :
    y ^ ((N : ℝ) - 2 + θ) * (∫ u in Ioi (0 : ℝ), u ^ N / (1 + u ^ 2) * Real.exp (-y * u)) =
      (((N - 1)! : ℝ) * (N : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ)) *
        ∫ u in Ioi (0 : ℝ), fracKernel N θ ((N : ℝ) * u) * Real.exp (-y * u) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : y ^ ((N : ℝ) - 2 + θ) = y ^ (θ - 1) * y ^ (N - 1) := by
    rw [← Real.rpow_natCast y (N - 1), ← Real.rpow_add hy,
      Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    congr 1; ring
  rw [hpow, mul_assoc, laplace_rat_eq_hSin N (by omega) hy]
  have hgam : y ^ (θ - 1) =
      (1 / Real.Gamma (1 - θ)) * ∫ v in Ioi (0 : ℝ), v ^ (-θ) * Real.exp (-y * v) := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 - θ) (r := y) (by linarith) hy
    have hc : ∫ v in Ioi (0 : ℝ), v ^ (-θ) * Real.exp (-y * v) =
        (1 / y) ^ (1 - θ) * Real.Gamma (1 - θ) := by
      rw [← h]; refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
      rw [show 1 - θ - 1 = -θ by ring, neg_mul]
    rw [hc, one_div y, Real.inv_rpow hy.le, ← Real.rpow_neg hy.le, show -(1 - θ) = θ - 1 by ring]
    have hgne : Real.Gamma (1 - θ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp
  rw [hgam]
  have hprod_eq : (∫ v in Ioi (0 : ℝ), v ^ (-θ) * Real.exp (-y * v)) *
      (∫ s in Ioi (0 : ℝ), hSin N s * Real.exp (-y * s)) =
      (N : ℝ) ^ (θ - 1) *
        ∫ u in Ioi (0 : ℝ), fracKernel N θ ((N : ℝ) * u) * Real.exp (-y * u) := by
    have hv_int : IntegrableOn (fun v : ℝ => v ^ (-θ) * Real.exp (-y * v)) (Ioi 0) :=
      integrableOn_rpow_mul_exp_neg (by linarith) hy
    have hs_int : IntegrableOn (fun s : ℝ => hSin N s * Real.exp (-y * s)) (Ioi 0) :=
      (show IntegrableOn (fun s : ℝ => Real.exp (-y * s)) (Ioi 0) volume from
        by simpa using integrableOn_pow_mul_exp_neg 0 hy).mono'
        ((show Continuous fun s : ℝ => hSin N s * Real.exp (-y * s) from
        (continuous_hSin N).mul
          (continuous_const.mul continuous_id').rexp).aestronglyMeasurable)
        (by filter_upwards with s
            rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact mul_le_of_le_one_left (Real.exp_pos _).le (abs_hSin_le_one N s))
    set G : ℝ × ℝ → ℝ := fun p =>
      if 0 < p.2 ∧ p.2 < p.1 then (p.1 - p.2) ^ (-θ) * hSin N p.2 * Real.exp (-y * p.1) else 0
    set Gdom : ℝ × ℝ → ℝ := fun p =>
      if 0 < p.2 ∧ p.2 < p.1 then (p.1 - p.2) ^ (-θ) * Real.exp (-y * p.1) else 0
    have hS : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} :=
      (isOpen_lt continuous_const continuous_snd).measurableSet.inter
        (isOpen_lt continuous_snd continuous_fst).measurableSet
    have hG_meas : AEStronglyMeasurable G (volume.prod volume) :=
      (Measurable.piecewise hS
        ((((continuous_fst.sub continuous_snd).measurable.pow_const (-θ)).mul
          ((continuous_hSin N).comp continuous_snd).measurable).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).measurable)
        measurable_const).aestronglyMeasurable
    have hGdom_int : Integrable Gdom (volume.prod volume) := by
      have hGd_m : AEStronglyMeasurable Gdom (volume.prod volume) :=
        (Measurable.piecewise hS
          (((continuous_fst.sub continuous_snd).measurable.pow_const (-θ)).mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).measurable)
          measurable_const).aestronglyMeasurable
      refine (integrable_prod_iff' hGd_m).mpr ⟨?_, ?_⟩
      · refine Filter.Eventually.of_forall fun s => ?_
        by_cases hs : 0 < s
        · have heq : (fun u : ℝ => Gdom (u, s)) =
              (Ioi s).indicator fun u => (u - s) ^ (-θ) * Real.exp (-y * u) := by
            ext u; simp [Gdom, Set.indicator_apply, hs]
          rw [heq, integrable_indicator_iff measurableSet_Ioi]
          have hsh : IntegrableOn (fun v : ℝ => (v ^ (-θ) * Real.exp (-y * v)) * Real.exp (-y * s))
              (Ioi 0) := hv_int.mul_const _
          have hcomp : (fun u : ℝ => (u - s) ^ (-θ) * Real.exp (-y * u)) =
              fun u => ((u - s) ^ (-θ) * Real.exp (-y * (u - s))) * Real.exp (-y * s) := by
            ext u; rw [mul_assoc, ← Real.exp_add]; ring_nf
          rw [hcomp, IntegrableOn]
          have hpre : (fun u : ℝ => u - s) ⁻¹' Ioi (0 : ℝ) = Ioi s := by
            ext u; simp
          have hmp : Measure.map (fun u : ℝ => u - s) (volume.restrict (Ioi s)) =
              volume.restrict (Ioi 0) := by
            rw [← hpre, ← Measure.restrict_map (measurable_sub_const s) measurableSet_Ioi,
              show (fun u : ℝ => u - s) = fun u : ℝ => u + (-s) by ext u; ring,
              map_add_right_eq_self]
          rw [IntegrableOn, ← hmp] at hsh
          exact hsh.comp_measurable (measurable_sub_const s)
        · have : (fun u : ℝ => Gdom (u, s)) = 0 := by ext u; exact if_neg fun h => hs h.1
          rw [this]; exact integrable_zero _ _ _
      · have hnorm : (fun s : ℝ => ∫ u : ℝ, ‖Gdom (u, s)‖) =
            (Ioi (0 : ℝ)).indicator fun s =>
              (∫ v in Ioi (0 : ℝ), v ^ (-θ) * Real.exp (-y * v)) * Real.exp (-y * s) := by
          ext s
          by_cases hs : 0 < s
          · have hsm : s ∈ Ioi (0 : ℝ) := hs
            rw [Set.indicator_of_mem hsm]; simp only [Gdom]
            have heq : (fun u : ℝ => ‖if 0 < s ∧ s < u then
                (u - s) ^ (-θ) * Real.exp (-y * u) else 0‖) = fun u =>
                ((Ioi (0 : ℝ)).indicator (fun v => v ^ (-θ) * Real.exp (-y * v)) (u - s)) *
                  Real.exp (-y * s) := by
              ext u
              by_cases hsu : s < u
              · have hp : 0 < u - s := sub_pos.mpr hsu
                have hpm : u - s ∈ Ioi (0 : ℝ) := hp
                rw [if_pos ⟨hs, hsu⟩, Set.indicator_of_mem hpm,
                  Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hp.le _) (Real.exp_pos _).le),
                  mul_assoc, ← Real.exp_add]
                congr 2; ring
              · have hn : ¬ 0 < u - s := by linarith
                have hnm : u - s ∉ Ioi (0 : ℝ) := hn
                rw [if_neg (fun h => hsu h.2), Set.indicator_of_notMem hnm, norm_zero, zero_mul]
            rw [heq, integral_mul_const, integral_sub_right_eq_self,
              integral_indicator measurableSet_Ioi]
          · have hsm : s ∉ Ioi (0 : ℝ) := hs
            rw [Set.indicator_of_notMem hsm]; simp [Gdom, hs]
        rw [hnorm, integrable_indicator_iff measurableSet_Ioi]
        exact (by simpa using integrableOn_pow_mul_exp_neg 0 hy :
          IntegrableOn (fun s => Real.exp (-y * s)) (Ioi 0)).const_mul _
    have hG_int : Integrable G (volume.prod volume) := hGdom_int.mono' hG_meas (by
      filter_upwards with p
      simp only [G, Gdom]
      split_ifs with hp
      · have hsub : 0 ≤ p.1 - p.2 := (sub_pos.mpr hp.2).le
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hsub _),
          Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (Real.rpow_nonneg hsub _) (abs_hSin_le_one N p.2))
          (Real.exp_pos _).le
      · rw [norm_zero])
    have hswap := integral_integral_swap (f := fun u s => G (u, s)) hG_int
    have h1 : ∫ s : ℝ, ∫ u : ℝ, G (u, s) =
        (∫ v in Ioi (0 : ℝ), v ^ (-θ) * Real.exp (-y * v)) *
          (∫ s in Ioi (0 : ℝ), hSin N s * Real.exp (-y * s)) := by
      have dinner : (fun s : ℝ => ∫ u : ℝ, G (u, s)) =
          (Ioi (0 : ℝ)).indicator fun s =>
            (∫ v in Ioi (0 : ℝ), v ^ (-θ) * Real.exp (-y * v)) *
              (hSin N s * Real.exp (-y * s)) := by
        ext s
        by_cases hs : 0 < s
        · have hsm : s ∈ Ioi (0 : ℝ) := hs
          rw [Set.indicator_of_mem hsm]
          have heq : (fun u : ℝ => G (u, s)) = fun u =>
              ((Ioi (0 : ℝ)).indicator (fun v => v ^ (-θ) * Real.exp (-y * v)) (u - s)) *
                (hSin N s * Real.exp (-y * s)) := by
            ext u
            by_cases hsu : s < u
            · have hpos : u - s ∈ Ioi (0 : ℝ) := sub_pos.mpr hsu
              rw [Set.indicator_of_mem hpos]; dsimp only [G]; rw [if_pos ⟨hs, hsu⟩]
              have : Real.exp (-y * (u - s)) * Real.exp (-y * s) = Real.exp (-y * u) := by
                rw [← Real.exp_add]; ring_nf
              calc (u - s) ^ (-θ) * hSin N s * Real.exp (-y * u)
                  = (u - s) ^ (-θ) * hSin N s * (Real.exp (-y * (u - s)) * Real.exp (-y * s)) := by
                      rw [this]
                _ = (u - s) ^ (-θ) * Real.exp (-y * (u - s)) * (hSin N s * Real.exp (-y * s)) := by
                      ring
            · have hn : ¬ 0 < u - s := by linarith
              have hnm : u - s ∉ Ioi (0 : ℝ) := hn
              rw [Set.indicator_of_notMem hnm]; simp [G, hsu]
          rw [heq, integral_mul_const, integral_sub_right_eq_self,
            integral_indicator measurableSet_Ioi]
        · have hsm : s ∉ Ioi (0 : ℝ) := hs
          rw [Set.indicator_of_notMem hsm]; simp [G, hs]
      rw [dinner, integral_indicator measurableSet_Ioi, integral_const_mul]
    have h2 : ∫ u : ℝ, ∫ s : ℝ, G (u, s) =
        (N : ℝ) ^ (θ - 1) *
          ∫ u in Ioi (0 : ℝ), fracKernel N θ ((N : ℝ) * u) * Real.exp (-y * u) := by
      have dinner : (fun u : ℝ => ∫ s : ℝ, G (u, s)) =
          (Ioi (0 : ℝ)).indicator fun u =>
            (N : ℝ) ^ (θ - 1) * (fracKernel N θ ((N : ℝ) * u) * Real.exp (-y * u)) := by
        ext u
        by_cases hu : 0 < u
        · have hum : u ∈ Ioi (0 : ℝ) := hu
          rw [Set.indicator_of_mem hum]
          have heq : (fun s : ℝ => G (u, s)) =
              (Ioo (0 : ℝ) u).indicator fun s =>
                ((u - s) ^ (-θ) * hSin N s) * Real.exp (-y * u) := by
            ext s
            by_cases hs : s ∈ Ioo (0 : ℝ) u
            · simp [G, hs.1, hs.2]
            · rw [Set.indicator_of_notMem hs]; exact if_neg hs
          rw [heq, integral_indicator measurableSet_Ioo, integral_mul_const,
            ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.le]
          rw [scaled_fracKernel hNpos hu, mul_assoc]
        · have heq : (fun s : ℝ => G (u, s)) = 0 := by
            ext s; exact if_neg fun h => hu (h.1.trans h.2)
          have hum : u ∉ Ioi (0 : ℝ) := hu
          rw [Set.indicator_of_notMem hum]; simp [heq]
      rw [dinner, integral_indicator measurableSet_Ioi, integral_const_mul]
    rw [← h1, ← hswap, h2]
  calc (1 / Real.Gamma (1 - θ) * ∫ v in Ioi (0 : ℝ), v ^ (-θ) * Real.exp (-y * v)) *
        (((N - 1)! : ℝ) * ∫ s in Ioi (0 : ℝ), hSin N s * Real.exp (-y * s))
      = ((N - 1)! : ℝ) / Real.Gamma (1 - θ) *
          ((∫ v in Ioi (0 : ℝ), v ^ (-θ) * Real.exp (-y * v)) *
            (∫ s in Ioi (0 : ℝ), hSin N s * Real.exp (-y * s))) := by ring
    _ = ((N - 1)! : ℝ) * (N : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ) *
          ∫ u in Ioi (0 : ℝ), fracKernel N θ ((N : ℝ) * u) * Real.exp (-y * u) := by
          rw [hprod_eq]; ring

private noncomputable def psiDensity (n m : ℕ) (θ t : ℝ) : ℝ :=
  (2 * ((2 * n + m - 1)! : ℝ) * ((2 * n + m : ℕ) : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ)) *
    ∑' j : ℕ, twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
      fracKernel (2 * n + m) θ (((2 * n + m : ℕ) : ℝ) * t / twoPiMul j)

private lemma summable_psiDensity {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {θ t : ℝ}
    (_hθ0 : 0 < θ) (hθ1 : θ < 1) (ht : 0 ≤ t) :
    Summable (fun j : ℕ => twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
      fracKernel (2 * n + m) θ (((2 * n + m : ℕ) : ℝ) * t / twoPiMul j)) := by
  set N : ℕ := 2 * n + m
  have hdom : Summable (fun j : ℕ =>
      (((N : ℝ) * t) ^ (1 - θ) / (1 - θ)) * (1 / twoPiMul j ^ (2 * n + 1))) :=
    (summable_inv_twoPiMul_pow (by omega)).mul_left _
  refine hdom.of_norm_bounded fun j => ?_
  have hc := twoPiMul_pos j
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hc.le _), Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left
    (abs_fracKernel_le N hθ1 (div_nonneg (by positivity) hc.le))
    (Real.rpow_nonneg hc.le _)).trans_eq ?_
  rw [Real.div_rpow (by positivity) hc.le, div_eq_mul_inv ((_ : ℝ) ^ (1 - θ)),
    ← Real.rpow_neg hc.le]
  have hcp : twoPiMul j ^ (-(2 * (n : ℝ) + θ)) * twoPiMul j ^ (-(1 - θ)) =
      1 / twoPiMul j ^ (2 * n + 1) := by
    rw [← Real.rpow_add hc, show -(2 * (n : ℝ) + θ) + -(1 - θ) = -((2 * n + 1 : ℕ) : ℝ) by
      push_cast; ring, Real.rpow_neg hc.le, Real.rpow_natCast, one_div]
  calc twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
        ((((N : ℝ) * t) ^ (1 - θ) * twoPiMul j ^ (-(1 - θ))) / (1 - θ))
      = (((N : ℝ) * t) ^ (1 - θ) / (1 - θ)) *
          (twoPiMul j ^ (-(2 * (n : ℝ) + θ)) * twoPiMul j ^ (-(1 - θ))) := by ring
    _ = (((N : ℝ) * t) ^ (1 - θ) / (1 - θ)) * (1 / twoPiMul j ^ (2 * n + 1)) := by rw [hcp]

private lemma continuousOn_psiDensity {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ContinuousOn (psiDensity n m θ) (Ioi 0) := by
  intro t₀ (ht₀ : 0 < t₀)
  set R : ℝ := t₀ + 1
  set N : ℕ := 2 * n + m
  have hcball : ContinuousOn (psiDensity n m θ) (Icc 0 R) := by
    unfold psiDensity
    refine continuousOn_const.mul (continuousOn_tsum (fun j => ?_)
      ((summable_inv_twoPiMul_pow (show 2 ≤ 2 * n + 1 by omega)).mul_left
        (((N : ℝ) * R) ^ (1 - θ) / (1 - θ))) ?_)
    · refine continuousOn_const.mul ((continuousOn_fracKernel N hθ0 hθ1).comp
        ((continuousOn_const.mul continuousOn_id).div_const _) fun t ht => ?_)
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg N) ht.1) (twoPiMul_pos j).le
    · intro j t ht
      have hc := twoPiMul_pos j
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hc.le _), Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left
        (abs_fracKernel_le N hθ1 (div_nonneg (mul_nonneg (Nat.cast_nonneg N) ht.1) hc.le))
        (Real.rpow_nonneg hc.le _)).trans ?_
      have hle : ((N : ℝ) * t) ^ (1 - θ) ≤ ((N : ℝ) * R) ^ (1 - θ) :=
        Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg N) ht.1)
          (mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg N)) (by linarith)
      rw [Real.div_rpow (mul_nonneg (Nat.cast_nonneg N) ht.1) hc.le,
        div_eq_mul_inv ((_ : ℝ) ^ (1 - θ)), ← Real.rpow_neg hc.le]
      have hcp : twoPiMul j ^ (-(2 * (n : ℝ) + θ)) * twoPiMul j ^ (-(1 - θ)) =
          1 / twoPiMul j ^ (2 * n + 1) := by
        rw [← Real.rpow_add hc,
          show -(2 * (n : ℝ) + θ) + -(1 - θ) = -((2 * n + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_neg hc.le, Real.rpow_natCast, one_div]
      calc twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
            ((((N : ℝ) * t) ^ (1 - θ) * twoPiMul j ^ (-(1 - θ))) / (1 - θ))
          = (((N : ℝ) * t) ^ (1 - θ) / (1 - θ)) * (1 / twoPiMul j ^ (2 * n + 1)) := by
              rw [← hcp]; ring
        _ ≤ (((N : ℝ) * R) ^ (1 - θ) / (1 - θ)) * (1 / twoPiMul j ^ (2 * n + 1)) := by
              gcongr
  exact (hcball.continuousAt (Icc_mem_nhds ht₀ (by simp [R]))).continuousWithinAt

/-- Master fractional Laplace identity: for `n ≥ 1, m ≥ 0, θ ∈ (0, 1), x > 0`,
`x^{2n + m - 2 + θ} (-1)^m R_n^{(m)}(x) = ∫_0^∞ Ψ_{n,m,θ}(t) e^{-xt} dt`. -/
private lemma rpow_mul_deriv_remainder_eq_laplace {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {θ x : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hx : 0 < x) :
    x ^ (2 * (n : ℝ) + (m : ℝ) - 2 + θ) * ((-1 : ℝ) ^ m * iteratedDeriv m (remainder n) x) =
      laplace (psiDensity n m θ) x := by
  set N : ℕ := 2 * n + m
  have hN : 2 ≤ N := by omega
  have hNcast : (N : ℝ) = 2 * (n : ℝ) + (m : ℝ) := by simp [N]
  have hterm : ∀ j : ℕ,
      x ^ ((N : ℝ) - 2 + θ) * (∫ t in Ioi (0 : ℝ),
        t ^ N / (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2)) * Real.exp (-x * t)) =
      (((N - 1)! : ℝ) * (N : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ)) *
        ∫ t in Ioi (0 : ℝ), (twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
          fracKernel N θ ((N : ℝ) * t / twoPiMul j)) * Real.exp (-x * t) := by
    intro j
    set c : ℝ := twoPiMul j
    have hc : 0 < c := twoPiMul_pos j
    have hsub1 : ∫ t in Ioi (0 : ℝ), t ^ N / (c ^ (2 * n) * (t ^ 2 + c ^ 2)) * Real.exp (-x * t) =
        c ^ ((N : ℝ) - 2 * (n : ℝ) - 1) *
          ∫ u in Ioi (0 : ℝ), u ^ N / (1 + u ^ 2) * Real.exp (-(c * x) * u) := by
      have hm := MeasureTheory.integral_comp_mul_left_Ioi
        (fun t : ℝ => t ^ N / (c ^ (2 * n) * (t ^ 2 + c ^ 2)) * Real.exp (-x * t)) 0 hc
      simp only [mul_zero, smul_eq_mul] at hm
      have hm' : ∫ t in Ioi (0 : ℝ), t ^ N / (c ^ (2 * n) * (t ^ 2 + c ^ 2)) * Real.exp (-x * t) =
          ∫ u in Ioi (0 : ℝ), c * ((c * u) ^ N / (c ^ (2 * n) * ((c * u) ^ 2 + c ^ 2)) *
            Real.exp (-x * (c * u))) := by
        rw [integral_const_mul, ← inv_mul_eq_iff_eq_mul₀ hc.ne', ← hm]
      rw [hm', ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      have hcp : c * (c ^ N / (c ^ (2 * n) * c ^ 2)) = c ^ ((N : ℝ) - 2 * (n : ℝ) - 1) := by
        have h1 : c ^ N / (c ^ (2 * n) * c ^ 2) = c ^ ((N : ℝ) - (2 * (n : ℝ) + 2)) := by
          rw [← Real.rpow_natCast c N, ← Real.rpow_natCast c (2 * n), ← Real.rpow_natCast c 2,
            ← Real.rpow_add hc, ← Real.rpow_sub hc]; push_cast; rfl
        have h2 := Real.rpow_add hc 1 ((N : ℝ) - (2 * (n : ℝ) + 2))
        rw [Real.rpow_one] at h2
        rw [h1, ← h2]; congr 1; ring
      have hrat : (c * u) ^ N / (c ^ (2 * n) * ((c * u) ^ 2 + c ^ 2)) =
          (c ^ N / (c ^ (2 * n) * c ^ 2)) * (u ^ N / (1 + u ^ 2)) := by
        rw [mul_pow, mul_pow, show c ^ 2 * u ^ 2 + c ^ 2 = c ^ 2 * (u ^ 2 + 1) by ring]
        have hcne : c ≠ 0 := hc.ne'
        have hu : 1 + u ^ 2 ≠ 0 := by positivity
        have hu' : u ^ 2 + 1 ≠ 0 := by positivity
        field_simp; ring
      rw [hrat, show -x * (c * u) = -(c * x) * u by ring, ← mul_assoc, ← mul_assoc, hcp, mul_assoc]
    have hsub2 : ∫ t in Ioi (0 : ℝ),
        (c ^ (-(2 * (n : ℝ) + θ)) * fracKernel N θ ((N : ℝ) * t / c)) * Real.exp (-x * t) =
        c ^ (1 - 2 * (n : ℝ) - θ) *
          ∫ u in Ioi (0 : ℝ), fracKernel N θ ((N : ℝ) * u) * Real.exp (-(c * x) * u) := by
      have hm := MeasureTheory.integral_comp_mul_left_Ioi
        (fun t : ℝ => (c ^ (-(2 * (n : ℝ) + θ)) * fracKernel N θ ((N : ℝ) * t / c)) *
          Real.exp (-x * t)) 0 hc
      simp only [mul_zero, smul_eq_mul] at hm
      have hm' : ∫ t in Ioi (0 : ℝ),
          (c ^ (-(2 * (n : ℝ) + θ)) * fracKernel N θ ((N : ℝ) * t / c)) * Real.exp (-x * t) =
          ∫ u in Ioi (0 : ℝ), c * ((c ^ (-(2 * (n : ℝ) + θ)) *
            fracKernel N θ ((N : ℝ) * (c * u) / c)) * Real.exp (-x * (c * u))) := by
        rw [integral_const_mul, ← inv_mul_eq_iff_eq_mul₀ hc.ne', ← hm]
      rw [hm', ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      have h1 : (N : ℝ) * (c * u) / c = (N : ℝ) * u := by
        rw [mul_left_comm, mul_div_cancel_left₀ _ hc.ne']
      have h2 : c * c ^ (-(2 * (n : ℝ) + θ)) = c ^ (1 - 2 * (n : ℝ) - θ) := by
        have h := Real.rpow_add hc 1 (-(2 * (n : ℝ) + θ))
        rw [Real.rpow_one] at h; rw [← h]; congr 1; ring
      rw [h1, show -x * (c * u) = -(c * x) * u by ring, ← mul_assoc, ← mul_assoc, h2, mul_assoc]
    have hcx : x ^ ((N : ℝ) - 2 + θ) * c ^ ((N : ℝ) - 2 * (n : ℝ) - 1) =
        c ^ (1 - 2 * (n : ℝ) - θ) * (c * x) ^ ((N : ℝ) - 2 + θ) := by
      rw [Real.mul_rpow hc.le hx.le, ← mul_assoc, ← Real.rpow_add hc, mul_comm (x ^ _)]
      congr 2; ring
    rw [hsub1, ← mul_assoc, hcx, mul_assoc,
      laplace_rat_eq_fracKernel hN hθ0 hθ1 (mul_pos hc hx), hsub2]
    ring
  rw [deriv_remainder_eq_laplace n m hx, ← hNcast]
  have hlhs_sum : laplace (fun t => t ^ m * binetKernel n t) x =
      2 * ∑' j : ℕ, ∫ t in Ioi (0 : ℝ),
        t ^ N / (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2)) * Real.exp (-x * t) := by
    simp only [laplace, binetKernel]
    have heq : ∫ t in Ioi (0 : ℝ),
        t ^ m * (2 * ∑' j : ℕ, t ^ (2 * n) /
          (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2))) * Real.exp (-x * t) =
        2 * ∫ t in Ioi (0 : ℝ), ∑' j : ℕ,
          t ^ N / (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2)) * Real.exp (-x * t) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      have hrew : t ^ m * (2 * ∑' j : ℕ,
          t ^ (2 * n) / (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2))) * Real.exp (-x * t) =
          2 * ((t ^ m * ∑' j : ℕ,
            t ^ (2 * n) / (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2))) *
            Real.exp (-x * t)) := by ring
      rw [hrew, ← tsum_mul_left, ← tsum_mul_right]
      congr 1; refine tsum_congr fun j => ?_
      simp only [N, pow_add]; ring
    rw [heq, MeasureTheory.integral_tsum]
    · intro j
      exact Continuous.aestronglyMeasurable
        (f := fun t : ℝ => t ^ N / (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2)) *
          Real.exp (-x * t))
        (((continuous_pow N).div (continuous_const.mul ((continuous_pow 2).add continuous_const))
          fun t => ne_of_gt (mul_pos (pow_pos (twoPiMul_pos j) _)
            (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_pos (twoPiMul_pos j))))).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id')))
    · have hle : ∀ j : ℕ, ∫⁻ t in Ioi (0 : ℝ),
          ‖t ^ N / (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2)) * Real.exp (-x * t)‖ₑ ≤
          ENNReal.ofReal (1 / twoPiMul j ^ (2 * n + 2)) *
            ∫⁻ t in Ioi (0 : ℝ), ‖t ^ N * Real.exp (-x * t)‖ₑ := by
        intro j
        rw [← lintegral_const_mul'' _
          ((integrableOn_pow_mul_exp_neg N hx).aestronglyMeasurable.enorm)]
        refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ?_
        have hc := twoPiMul_pos j
        rw [← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
          one_div_mul_eq_div, pow_add (twoPiMul j) (2 * n) 2]
        calc t ^ N / (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2)) * Real.exp (-x * t)
            ≤ t ^ N / (twoPiMul j ^ (2 * n) * twoPiMul j ^ 2) * Real.exp (-x * t) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (pow_nonneg ht.le N)
                (by positivity) (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg t])
                  (by positivity))) (Real.exp_pos _).le
          _ = t ^ N * Real.exp (-x * t) / (twoPiMul j ^ (2 * n) * twoPiMul j ^ 2) := by ring
      have hfin : (∫⁻ t in Ioi (0 : ℝ), ‖t ^ N * Real.exp (-x * t)‖ₑ) ≠ ⊤ :=
        (integrableOn_pow_mul_exp_neg N hx).2.ne
      have hts : (∑' j : ℕ, ENNReal.ofReal (1 / twoPiMul j ^ (2 * n + 2))) ≠ ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun j => by have := twoPiMul_pos j; positivity)
          (summable_inv_twoPiMul_pow (by omega))]
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hts hfin)
        ((ENNReal.tsum_le_tsum hle).trans_eq ENNReal.tsum_mul_right)
  have hrhs_sum : laplace (psiDensity n m θ) x =
      (2 * ((N - 1)! : ℝ) * (N : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ)) *
        ∑' j : ℕ, ∫ t in Ioi (0 : ℝ),
          (twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
            fracKernel N θ ((N : ℝ) * t / twoPiMul j)) * Real.exp (-x * t) := by
    simp only [laplace, psiDensity, N]
    have heq : ∫ t in Ioi (0 : ℝ),
        (2 * ((N - 1)! : ℝ) * (N : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ)) *
          (∑' j : ℕ, twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
            fracKernel N θ ((N : ℝ) * t / twoPiMul j)) * Real.exp (-x * t) =
        (2 * ((N - 1)! : ℝ) * (N : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ)) *
          ∫ t in Ioi (0 : ℝ), ∑' j : ℕ,
            (twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
              fracKernel N θ ((N : ℝ) * t / twoPiMul j)) * Real.exp (-x * t) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [mul_assoc, ← tsum_mul_right]
    change ∫ t in Ioi (0 : ℝ),
        (2 * ((N - 1)! : ℝ) * (N : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ)) *
          (∑' j : ℕ, twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
            fracKernel N θ ((N : ℝ) * t / twoPiMul j)) * Real.exp (-x * t) = _
    rw [heq, MeasureTheory.integral_tsum]
    · intro j
      refine ((continuousOn_const.mul ((continuousOn_fracKernel N hθ0 hθ1).comp
        ((continuousOn_const.mul continuousOn_id).div_const _) fun t (ht : 0 < t) =>
          div_nonneg (mul_nonneg (Nat.cast_nonneg N) ht.le) (twoPiMul_pos j).le)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id')).continuousOn)
        |>.aestronglyMeasurable measurableSet_Ioi
    · have hint_r : IntegrableOn
          (fun t : ℝ => ((N : ℝ) ^ (1 - θ) / (1 - θ)) * (t ^ (1 - θ) * Real.exp (-x * t)))
          (Ioi 0) := (integrableOn_rpow_mul_exp_neg (by linarith) hx).const_mul _
      have hle : ∀ j : ℕ, ∫⁻ t in Ioi (0 : ℝ),
          ‖(twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
            fracKernel N θ ((N : ℝ) * t / twoPiMul j)) * Real.exp (-x * t)‖ₑ ≤
          ENNReal.ofReal (1 / twoPiMul j ^ (2 * n + 1)) *
            ∫⁻ t in Ioi (0 : ℝ),
              ‖((N : ℝ) ^ (1 - θ) / (1 - θ)) * (t ^ (1 - θ) * Real.exp (-x * t))‖ₑ := by
        intro j
        rw [← lintegral_const_mul'' _ hint_r.aestronglyMeasurable.enorm]
        refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ?_
        have hc := twoPiMul_pos j
        rw [← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hc.le _),
          Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le,
          Real.norm_of_nonneg (mul_nonneg (by positivity)
            (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le))]
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (abs_fracKernel_le N hθ1 (div_nonneg (by positivity) hc.le))
          (Real.rpow_nonneg hc.le _)) (Real.exp_pos _).le).trans_eq ?_
        rw [Real.div_rpow (by positivity) hc.le, Real.mul_rpow (Nat.cast_nonneg N) ht.le,
          div_eq_mul_inv (_ * _), ← Real.rpow_neg hc.le]
        have hcp : twoPiMul j ^ (-(2 * (n : ℝ) + θ)) * twoPiMul j ^ (-(1 - θ)) =
            1 / twoPiMul j ^ (2 * n + 1) := by
          rw [← Real.rpow_add hc,
            show -(2 * (n : ℝ) + θ) + -(1 - θ) = -((2 * n + 1 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_neg hc.le, Real.rpow_natCast, one_div]
        calc twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
              (((N : ℝ) ^ (1 - θ) * t ^ (1 - θ) * twoPiMul j ^ (-(1 - θ))) / (1 - θ)) *
              Real.exp (-x * t)
            = (twoPiMul j ^ (-(2 * (n : ℝ) + θ)) * twoPiMul j ^ (-(1 - θ))) *
                ((N : ℝ) ^ (1 - θ) / (1 - θ) * (t ^ (1 - θ) * Real.exp (-x * t))) := by ring
          _ = 1 / twoPiMul j ^ (2 * n + 1) *
                ((N : ℝ) ^ (1 - θ) / (1 - θ) * (t ^ (1 - θ) * Real.exp (-x * t))) := by rw [hcp]
      have hts : (∑' j : ℕ, ENNReal.ofReal (1 / twoPiMul j ^ (2 * n + 1))) ≠ ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun j => by have := twoPiMul_pos j; positivity)
          (summable_inv_twoPiMul_pow (by omega))]
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hts hint_r.2.ne)
        ((ENNReal.tsum_le_tsum hle).trans_eq ENNReal.tsum_mul_right)
  rw [hlhs_sum, hrhs_sum]
  set S₁ : ℝ := ∑' j : ℕ, ∫ t in Ioi (0 : ℝ),
    t ^ N / (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2)) * Real.exp (-x * t)
  set S₂ : ℝ := ∑' j : ℕ, ∫ t in Ioi (0 : ℝ),
    (twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
      fracKernel N θ ((N : ℝ) * t / twoPiMul j)) * Real.exp (-x * t)
  have hS12 : x ^ ((N : ℝ) - 2 + θ) * S₁ =
      (((N - 1)! : ℝ) * (N : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ)) * S₂ := by
    simp only [S₁, S₂, ← tsum_mul_left]
    exact tsum_congr hterm
  calc x ^ ((N : ℝ) - 2 + θ) * (2 * S₁)
      = 2 * (x ^ ((N : ℝ) - 2 + θ) * S₁) := by ring
    _ = 2 * ((((N - 1)! : ℝ) * (N : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ)) * S₂) := by rw [hS12]
    _ = (2 * ((N - 1)! : ℝ) * (N : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ)) * S₂ := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b56f7b7c224a079c0d7aa4a41e2985628bc5e8bb/proofs/arxiv-2610.33699.lean#L3324-L3353 (via LTS Wiki)
/-- Region 1 (`0 < y ≤ π`): the integrand of `F_{N,θ}(y)` is pointwise nonnegative. -/
private lemma fracKernel_nonneg_region1 {N : ℕ} (hN : 1 ≤ N) {θ y : ℝ}
    (_hθ1 : θ < 1) (hy0 : 0 < y) (hy1 : y ≤ Real.pi) :
    0 ≤ fracKernel N θ y := by
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  unfold fracKernel
  refine intervalIntegral.integral_nonneg hy0.le fun x hx => ?_
  have hlt : 0 ≤ y - x := sub_nonneg.mpr hx.2
  refine mul_nonneg (Real.rpow_nonneg hlt _) ?_
  unfold gKernel hSin
  refine mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
  · exact mul_nonneg hN0.le (Real.arctan_nonneg.mpr (div_nonneg hx.1 hN0.le))
  · have hatan : Real.arctan (x / (N : ℝ)) ≤ x / (N : ℝ) := by
      have hu0 : 0 ≤ x / (N : ℝ) := div_nonneg hx.1 hN0.le
      have hf : ∫ t in (0 : ℝ)..(x / (N : ℝ)), (1 + t ^ 2)⁻¹ ≤
          ∫ t in (0 : ℝ)..(x / (N : ℝ)), (1 : ℝ) :=
        intervalIntegral.integral_mono_on hu0
          ((((continuous_const.add (continuous_pow 2)).inv₀ fun t : ℝ => ne_of_gt
            (add_pos_of_pos_of_nonneg one_pos (sq_nonneg t))).intervalIntegrable _ _))
          intervalIntegrable_const fun t _ => inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun t => (1 + t ^ 2)⁻¹)
          (fun t _ => by simpa only [one_div] using Real.hasDerivAt_arctan t)
        ((((continuous_const.add (continuous_pow 2)).inv₀ fun t : ℝ => ne_of_gt
            (add_pos_of_pos_of_nonneg one_pos (sq_nonneg t))).intervalIntegrable _ _)),
        Real.arctan_zero, sub_zero] at hf
      simpa using hf
    calc (N : ℝ) * Real.arctan (x / (N : ℝ)) ≤ (N : ℝ) * (x / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hatan hN0.le
      _ = x := mul_div_cancel₀ x hN0.ne'
      _ ≤ Real.pi := hx.2.trans hy1

/-- The normalized fractional weight differs from 1 by an integrable error. -/
private lemma rpow_weight_bound {w θ : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) :
    0 ≤ w ^ (-θ) - 1 ∧ w ^ (-θ) - 1 ≤ 2 * θ * ((1 - w) * w ^ (-(1 / 2 : ℝ))) := by
  constructor
  · exact sub_nonneg.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw hw1 (by linarith))
  have he : Real.exp ((2 * θ) * (Real.log w * (-(1 / 2 : ℝ)))) ≤
      2 * θ * Real.exp (Real.log w * (-(1 / 2 : ℝ))) + (1 - 2 * θ) := by
    have := convexOn_exp.2
      (show Real.log w * (-(1 / 2 : ℝ)) ∈ (univ : Set ℝ) from trivial)
      (show (0 : ℝ) ∈ (univ : Set ℝ) from trivial)
      (show 0 ≤ 2 * θ by linarith) (show 0 ≤ 1 - 2 * θ by linarith)
      (show 2 * θ + (1 - 2 * θ) = 1 by ring)
    simpa only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] using this
  rw [show 2 * θ * (Real.log w * (-(1 / 2 : ℝ))) = Real.log w * (-θ) by ring,
    ← Real.rpow_def_of_pos hw, ← Real.rpow_def_of_pos hw] at he
  have hwprod : w * w ^ (-(1 / 2 : ℝ)) = w ^ (1 / 2 : ℝ) := by
    nth_rw 1 [← Real.rpow_one w]
    rw [← Real.rpow_add hw]
    norm_num
  have hr : w ^ (-(1 / 2 : ℝ)) - 1 ≤ (1 - w) * w ^ (-(1 / 2 : ℝ)) := by
    rw [sub_mul, one_mul, hwprod]
    exact sub_le_sub_left (Real.rpow_le_one hw.le hw1 (by norm_num)) _
  linarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 * θ by linarith)]

private lemma mul_abs_gKernel_le {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    x * |gKernel N x| ≤ (N : ℝ) := by
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNp : 0 < (N : ℝ) := by linarith
  set z : ℝ := x / (N : ℝ)
  have h := (abs_gKernel_le N x).trans (show (1 + z ^ 2) ^ (-(N : ℝ) / 2) ≤
      (1 + z ^ 2)⁻¹ by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg z]) (by linarith))
  refine (mul_le_mul_of_nonneg_left h hx).trans ?_
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have hxz : x = (N : ℝ) * z := by dsimp only [z]; field_simp
  rw [hxz]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (z - 1)]) hNp.le

private lemma fracKernel_normalized_error_of_weight {N : ℕ} (hN : 2 ≤ N) {y θ β B : ℝ}
    (hy : 0 < y) (hθlt : θ < 1) (hβ : β < 1) (hB : 0 ≤ B)
    (hweight : ∀ w : ℝ, 0 < w → w ≤ 1 →
      0 ≤ w ^ (-θ) - 1 ∧ w ^ (-θ) - 1 ≤ B * ((1 - w) * w ^ (-β))) :
    |y ^ θ * fracKernel N θ y - gPrim N y| ≤ B * (N : ℝ) / (1 - β) := by
  have hg : IntervalIntegrable (gKernel N) volume 0 y :=
    ((continuous_hSin N).comp (continuous_id'.div_const (N : ℝ))).intervalIntegrable 0 y
  have hprim : gPrim N y = ∫ x in (0 : ℝ)..y, gKernel N x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_gPrim hN x) hg, gPrim_zero, sub_zero]
  have heq : y ^ θ * fracKernel N θ y - gPrim N y =
      ∫ x in (0 : ℝ)..y, (y ^ θ * (y - x) ^ (-θ) - 1) * gKernel N x := by
    rw [hprim, fracKernel, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((intervalIntegrable_fracKernel N hθlt hy.le).const_mul _) hg]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  set C : ℝ := B * (N : ℝ) / y * y ^ β
  rw [heq, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x in (0 : ℝ)..y, C * (y - x) ^ (-β) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hy.le ?_
        ((intervalIntegrable_rpow_sub (θ := β) hβ hy.le).const_mul C)
      filter_upwards [volume.ae_ne y] with x hxy hx
      have hx0 : 0 ≤ x := hx.1.le
      have hxy' : x < y := lt_of_le_of_ne hx.2 hxy
      have hw0 : 0 < (y - x) / y := div_pos (sub_pos.mpr hxy') hy
      have hw1 : (y - x) / y ≤ 1 := (div_le_one hy).2 (by linarith)
      have heqw (b : ℝ) : ((y - x) / y) ^ (-b) =
          y ^ b * (y - x) ^ (-b) := by
        rw [Real.div_rpow (by linarith) hy.le, Real.rpow_neg hy.le, div_inv_eq_mul, mul_comm]
      obtain ⟨hw_nonneg, hw_le⟩ := hweight _ hw0 hw1
      rw [heqw] at hw_nonneg
      rw [heqw θ, heqw β, show 1 - (y - x) / y = x / y by field_simp; ring] at hw_le
      rw [norm_mul, Real.norm_of_nonneg hw_nonneg, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_right hw_le (abs_nonneg _)).trans ?_
      calc
        B * (x / y * (y ^ β * (y - x) ^ (-β))) * |gKernel N x| =
            (B / y * y ^ β * (y - x) ^ (-β)) *
              (x * |gKernel N x|) := by ring
        _ ≤ (B / y * y ^ β * (y - x) ^ (-β)) * (N : ℝ) :=
          mul_le_mul_of_nonneg_left (mul_abs_gKernel_le hN hx0) (by positivity)
        _ = C * (y - x) ^ (-β) := by unfold C; ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_rpow_sub hβ hy.le]
      unfold C
      calc
        _ = (B * (N : ℝ) / y / (1 - β)) * (y ^ β * y ^ (1 - β)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hy, show β + (1 - β) = 1 by ring, Real.rpow_one]
          field_simp

private lemma fracKernel_normalized_error {N : ℕ} (hN : 2 ≤ N) {y θ : ℝ}
    (hy : 0 < y) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) :
    |y ^ θ * fracKernel N θ y - gPrim N y| ≤ 4 * θ * (N : ℝ) := by
  refine (fracKernel_normalized_error_of_weight hN hy (by linarith)
    (β := 1 / 2) (B := 2 * θ) (by norm_num) (by linarith)
    (fun _ hw hw1 => rpow_weight_bound hw hw1 hθ hθ1)).trans_eq ?_
  ring

private lemma abs_fracKernel_le_global {N : ℕ} (hN : 4 ≤ N) {θ y : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hy : 0 < y) :
    |fracKernel N θ y| ≤ 3 + (N : ℝ) / (1 - θ) := by
  by_cases hy1 : y ≤ 1
  · refine (abs_fracKernel_le N hθ1 hy.le).trans ?_
    have hp := Real.rpow_le_one hy.le hy1 (show 0 ≤ 1 - θ by linarith)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hdiv := div_le_div_of_nonneg_right (hp.trans hN1) (by linarith : 0 ≤ 1 - θ)
    linarith
  have hwt : ∀ w : ℝ, 0 < w → w ≤ 1 →
      0 ≤ w ^ (-θ) - 1 ∧ w ^ (-θ) - 1 ≤ 1 * ((1 - w) * w ^ (-θ)) := by
    intro w hw hw1
    constructor
    · exact sub_nonneg.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw hw1 (by linarith))
    have hwθ : w ≤ w ^ θ := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hw hw1 hθ1.le
    have hprod : w ^ θ * w ^ (-θ) = 1 := by rw [← Real.rpow_add hw, add_neg_cancel, Real.rpow_zero]
    rw [one_mul, sub_mul, one_mul, ← hprod]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right hwθ (Real.rpow_nonneg hw.le _)) _
  have herr := fracKernel_normalized_error_of_weight (by omega : 2 ≤ N) hy hθ1 hθ1 zero_le_one hwt
  have hG := gPrim_bounds hN y
  have habs := abs_add_le (y ^ θ * fracKernel N θ y - gPrim N y) (gPrim N y)
  rw [sub_add_cancel, abs_mul, abs_of_nonneg (Real.rpow_nonneg hy.le _), abs_of_nonneg hG.1] at habs
  have hle := le_mul_of_one_le_left (abs_nonneg (fracKernel N θ y))
    (Real.one_le_rpow (le_of_not_ge hy1) hθ)
  simp only [one_mul] at herr
  linarith

private lemma exists_fracKernel_nonneg {N : ℕ} (hN : 4 ≤ N) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, ∀ y : ℝ, 0 < y → 0 ≤ fracKernel N θ y := by
  have hNr : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNp : 0 < (N : ℝ) := by linarith
  set c : ℝ := 1 - (1 + (Real.pi / (N : ℝ)) ^ 2) ^ (-((N : ℝ) - 1) / 2)
  have hc : 0 < c := by
    apply sub_pos.mpr
    exact Real.rpow_lt_one_of_one_lt_of_neg (by nlinarith [sq_pos_of_pos (div_pos Real.pi_pos hNp)])
      (by linarith)
  have hc1 : c ≤ 1 := sub_le_self _ (Real.rpow_nonneg (by positivity) _)
  set θ := c / (8 * (N : ℝ))
  have hθ : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 / 2 := (div_le_iff₀ (by positivity : 0 < 8 * (N : ℝ))).2 (by linarith)
  refine ⟨θ, ⟨hθ, by linarith⟩, fun y hy => ?_⟩
  by_cases hyπ : y ≤ Real.pi
  · exact fracKernel_nonneg_region1 (by omega) (by linarith) hy hyπ
  have hcprim : c ≤ gPrim N y := by
    refine le_trans ?_ (gPrim_ge (by omega) y)
    apply sub_le_sub_left
    apply Real.rpow_le_rpow_of_nonpos (by positivity)
    · gcongr
      · exact (not_le.mp hyπ).le
    · linarith
  have herr := fracKernel_normalized_error (by omega : 2 ≤ N) hy hθ.le hθ1
  have hθα : 4 * θ * (N : ℝ) = c / 2 := by
    dsimp only [θ]
    field_simp
    ring
  have hpos : 0 ≤ y ^ θ * fracKernel N θ y := by
    rw [hθα] at herr
    linarith [(abs_le.mp herr).1]
  exact nonneg_of_mul_nonneg_right hpos (Real.rpow_pos_of_pos hy _)

private noncomputable def caputo (p : ℕ) (α s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, (s - u) ^ (-α) *
    ((1 + u ^ 2) ^ (-((p : ℝ) + 1) / 2) * Real.sin (((p : ℝ) + 1) * Real.arctan u))

private noncomputable def density (n m : ℕ) (α t : ℝ) : ℝ :=
  ∑' k : ℕ, twoPiMul k ^ (-(2 * (n : ℝ)) - α) * caputo (2 * n + m - 1) α (t / twoPiMul k)

private lemma caputo_eq_scaled {N : ℕ} (hN : 1 ≤ N) {α s : ℝ} (hs : 0 < s) :
    caputo (N - 1) α s = (N : ℝ) ^ (α - 1) * fracKernel N α ((N : ℝ) * s) := by
  have hN0 : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  simpa only [caputo, hSin, Nat.cast_sub hN, Nat.cast_one, sub_add_cancel] using
    (scaled_fracKernel hN0 (θ := α) hs)

private lemma psiDensity_eq_density {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    {α t : ℝ} (ht : 0 < t) :
    psiDensity n m α t =
      (2 * ((2 * n + m - 1)! : ℝ) / Real.Gamma (1 - α)) * density n m α t := by
  unfold psiDensity density
  set N : ℕ := 2 * n + m
  calc
    _ = (2 * ((N - 1)! : ℝ) / Real.Gamma (1 - α)) *
        ((N : ℝ) ^ (α - 1) * ∑' j : ℕ, twoPiMul j ^ (-(2 * (n : ℝ) + α)) *
          fracKernel N α ((N : ℝ) * t / twoPiMul j)) := by ring
    _ = _ := by
      congr 1
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      have ha := twoPiMul_pos k
      rw [caputo_eq_scaled (by omega : 1 ≤ N) (div_pos ht ha), ← mul_div_assoc,
        show -(2 * (n : ℝ)) - α = -(2 * (n : ℝ) + α) by ring]
      ring

private lemma density_bounded {n : ℕ} (hn : 2 ≤ n) (m : ℕ) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t > 0, |density n m α t| ≤ M := by
  set N : ℕ := 2 * n + m
  have hN : 4 ≤ N := by omega
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set C : ℝ := (N : ℝ) ^ (α - 1) * (3 + (N : ℝ) / (1 - α))
  have hC : 0 ≤ C := by
    have := sub_pos.mpr hα.2
    positivity
  have hdom : Summable (fun k : ℕ => (1 / twoPiMul k ^ (2 * n)) * C) :=
    (summable_inv_twoPiMul_pow (show 2 ≤ 2 * n by omega)).mul_right _
  refine ⟨∑' k, (1 / twoPiMul k ^ (2 * n)) * C,
    tsum_nonneg fun k => by have := twoPiMul_pos k; positivity, fun t ht => ?_⟩
  unfold density
  have hnrm : ∀ k : ℕ, ‖twoPiMul k ^ (-(2 * (n : ℝ)) - α) *
      caputo (N - 1) α (t / twoPiMul k)‖ ≤ (1 / twoPiMul k ^ (2 * n)) * C := by
    intro k
    have ha := twoPiMul_pos k
    have hsa := div_pos ht ha
    have ha1 : 1 ≤ twoPiMul k := (by linarith [Real.pi_gt_three] : 1 ≤ 2 * Real.pi).trans
      (two_pi_le_twoPiMul k)
    have hw : twoPiMul k ^ (-(2 * (n : ℝ)) - α) ≤ 1 / twoPiMul k ^ (2 * n) := by
      rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg ha.le]
      apply Real.rpow_le_rpow_of_exponent_le ha1
      push_cast
      linarith [hα.1]
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ha.le _), Real.norm_eq_abs,
      caputo_eq_scaled (by omega : 1 ≤ N) hsa, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hNr.le _)]
    exact mul_le_mul hw (mul_le_mul_of_nonneg_left
      (abs_fracKernel_le_global hN hα.1.le hα.2 (mul_pos hNr hsa))
      (Real.rpow_nonneg hNr.le _)) (by positivity) (by positivity)
  have hs := hdom.of_norm_bounded hnrm
  exact (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum hnrm hdom)

private lemma continuousOn_density {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) : ContinuousOn (density n m α) (Ioi 0) := by
  let C : ℝ := 2 * ((2 * n + m - 1)! : ℝ) / Real.Gamma (1 - α)
  have hC : 0 < C := div_pos (by positivity) (Real.Gamma_pos_of_pos (sub_pos.mpr hα.2))
  refine ((continuousOn_psiDensity hn m hα.1 hα.2).const_mul C⁻¹).congr ?_
  intro t (ht : 0 < t)
  change density n m α t = C⁻¹ * psiDensity n m α t
  rw [psiDensity_eq_density hn m ht, ← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]

private lemma cm_iff_density {n : ℕ} (hn : 2 ≤ n) (m : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    CompletelyMonotone (fun x => x ^ (2 * (n : ℝ) + (m : ℝ) - 2 + α) *
      ((-1 : ℝ) ^ m * iteratedDeriv m (remainder n) x)) ↔
      ∀ t : ℝ, 0 < t → 0 ≤ density n m α t := by
  have hC : 0 < 2 * ((2 * n + m - 1)! : ℝ) / Real.Gamma (1 - α) :=
    div_pos (by positivity) (Real.Gamma_pos_of_pos (sub_pos.mpr hα.2))
  have hn1 : 1 ≤ n := by omega
  have hΨ_eq := fun t ht => psiDensity_eq_density hn1 m (t := t) ht (α := α)
  have hcont := ((continuousOn_density hn1 m hα).const_mul _).congr (fun _ ht => hΨ_eq _ ht)
  obtain ⟨M, hM, hbound⟩ := density_bounded hn m hα
  let C : ℝ := 2 * ((2 * n + m - 1)! : ℝ) / Real.Gamma (1 - α)
  have hCM : 0 ≤ C * M := mul_nonneg hC.le hM
  have hlin : ∀ t > 0, |psiDensity n m α t| ≤ (C * M) * (1 + t) := by
    intro t ht
    rw [hΨ_eq t ht, abs_mul, abs_of_pos hC]
    exact (mul_le_mul_of_nonneg_left (hbound t ht) hC.le).trans
      (le_mul_of_one_le_right hCM (by linarith))
  have heq := fun x hx => rpow_mul_deriv_remainder_eq_laplace hn1 m hα.1 hα.2 (x := x) hx
  constructor
  · intro hcm t ht
    by_contra! hneg
    apply not_cm_at_negative_density hcont hCM hlin (fun _ hx => heq _ hx) ht _ hcm
    rw [psiDensity_eq_density hn1 m ht]
    exact mul_neg_of_pos_of_neg hC hneg
  · intro hnn
    have hlb := laplaceBound_of_le_pow
      (hcont.aestronglyMeasurable measurableSet_Ioi) (p := 1) hCM
      (fun t ht => by simpa using hlin t ht)
    refine completelyMonotone_of_eqOn_laplace hlb (fun t ht => ?_) (fun _ hx => heq _ hx)
    rw [psiDensity_eq_density hn1 m ht]
    exact mul_nonneg hC.le (hnn t ht)

private lemma fixed_density_nonempty {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    ∃ α ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, 0 < t → 0 ≤ density n m α t := by
  set N : ℕ := 2 * n + m
  obtain ⟨α, hα, hnonneg⟩ := exists_fracKernel_nonneg (N := N) (by omega)
  refine ⟨α, hα, fun t ht => tsum_nonneg fun k => ?_⟩
  have hp := twoPiMul_pos k
  have hs := div_pos ht hp
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [caputo_eq_scaled (by omega : 1 ≤ N) hs]
  exact mul_nonneg (Real.rpow_nonneg hp.le _) (mul_nonneg (Real.rpow_nonneg hN.le _)
    (hnonneg _ (mul_pos hN hs)))

private lemma binetKernel_pos (n : ℕ) {t : ℝ} (ht : 0 < t) : 0 < binetKernel n t := by
  unfold binetKernel
  refine mul_pos zero_lt_two ((summable_binetKernel n t).tsum_pos (fun k => ?_) 0 ?_)
  · have ha := twoPiMul_pos k
    positivity
  · have ha := twoPiMul_pos 0
    positivity

private lemma binetKernel_le_pow {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    binetKernel n t ≤ (2 * ∑' j : ℕ, 1 / twoPiMul j ^ (2 * n)) * t ^ (2 * n - 2) := by
  unfold binetKernel
  rw [mul_assoc, ← tsum_mul_right]
  refine mul_le_mul_of_nonneg_left ((summable_binetKernel n t).tsum_le_tsum (fun j => ?_)
    ((summable_inv_twoPiMul_pow (by omega)).mul_right _)) zero_le_two
  have ha := twoPiMul_pos j
  rw [one_div_mul_eq_div, mul_comm (twoPiMul j ^ (2 * n)), ← div_div,
    div_le_div_iff_of_pos_right (by positivity),
    div_le_iff₀ (by positivity)]
  calc
    t ^ (2 * n) = t ^ (2 * n - 2) * t ^ 2 := by
      rw [← pow_add, show 2 * n - 2 + 2 = 2 * n by omega]
    _ ≤ t ^ (2 * n - 2) * (t ^ 2 + twoPiMul j ^ 2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (pow_nonneg ht.le _)

private lemma remainder_deriv_pos (n m : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < (-1 : ℝ) ^ m * iteratedDeriv m (remainder n) x := by
  rw [deriv_remainder_eq_laplace n m hx, laplace]
  have hp : ∀ t ∈ Ioi (0 : ℝ), 0 < t ^ m * binetKernel n t * Real.exp (-x * t) :=
    fun t ht => mul_pos (mul_pos (pow_pos ht _) (binetKernel_pos n ht)) (Real.exp_pos _)
  apply (integral_pos_iff_support_of_nonneg_ae ?_ (integrableOn_laplacePow
    (laplaceBound_mul_binetKernel n m) 0 hx |>.congr (by simp))).2
  · have hvol : (volume.restrict (Ioi (0 : ℝ))) (Ioi 0) = ⊤ := by
      rw [Measure.restrict_apply measurableSet_Ioi, inter_self, Real.volume_Ioi]
    exact lt_of_lt_of_le (show 0 < (volume.restrict (Ioi (0 : ℝ))) (Ioi 0) by
      rw [hvol]; exact ENNReal.zero_lt_top) (measure_mono (fun t ht => ne_of_gt (hp t ht)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hp t ht).le

private lemma completelyMonotone_antitone {f : ℝ → ℝ} (hf : CompletelyMonotone f) :
    AntitoneOn f (Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _) hf.1.continuousOn
  · rw [isOpen_Ioi.interior_eq]
    exact hf.1.differentiableOn (by simp)
  · intro x hx
    rw [isOpen_Ioi.interior_eq] at hx
    have h := hf.2 1 x hx
    simpa using h

private lemma exponent_le {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {ρ : ℝ}
    (hcm : CompletelyMonotone (fun x => x ^ ρ * ((-1 : ℝ) ^ m * iteratedDeriv m (remainder n) x))) :
    ρ ≤ 2 * (n : ℝ) + (m : ℝ) - 1 := by
  set q : ℕ := 2 * n - 2 + m
  have hq : ((q + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + (m : ℝ) - 1 := by
    dsimp only [q]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega)]
    push_cast
    ring
  by_contra! hρ
  let f : ℝ → ℝ := fun x => x ^ ρ * ((-1 : ℝ) ^ m * iteratedDeriv m (remainder n) x)
  let C : ℝ := 2 * ∑' j : ℕ, 1 / twoPiMul j ^ (2 * n)
  have hbound : ∀ x > 0, f x ≤ (C * (q ! : ℝ)) * x ^ (ρ - ((q + 1 : ℕ) : ℝ)) := by
    intro x hx
    have hi : laplace (fun t => t ^ m * binetKernel n t) x ≤
        ∫ t in Ioi (0 : ℝ), C * (t ^ q * Real.exp (-x * t)) := by
      refine setIntegral_mono_on ?_ ?_ measurableSet_Ioi ?_
      · simpa only [laplacePow, pow_zero, one_mul] using
          integrableOn_laplacePow (laplaceBound_mul_binetKernel n m) 0 hx
      · exact (integrableOn_pow_mul_exp_neg q hx).const_mul C
      · intro t (ht : 0 < t)
        calc
          t ^ m * binetKernel n t * Real.exp (-x * t) ≤
              t ^ m * (C * t ^ (2 * n - 2)) * Real.exp (-x * t) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (binetKernel_le_pow hn ht)
              (pow_nonneg ht.le _)) (Real.exp_pos _).le
          _ = _ := by dsimp only [q]; rw [pow_add]; ring
    rw [integral_const_mul, integral_pow_mul_exp_neg q hx] at hi
    dsimp only [f]
    rw [deriv_remainder_eq_laplace n m hx]
    refine (mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg hx.le _)).trans_eq ?_
    rw [Real.rpow_sub hx, Real.rpow_natCast]
    ring
  have hlim : Tendsto (fun x : ℝ => (C * (q ! : ℝ)) * x ^ (ρ - ((q + 1 : ℕ) : ℝ)))
      (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ => x ^ (ρ - ((q + 1 : ℕ) : ℝ))) 0 :=
      Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))
    have h : ContinuousAt (fun x : ℝ => (C * (q ! : ℝ)) * x ^ (ρ - ((q + 1 : ℕ) : ℝ))) 0 :=
      (continuousAt_const (y := C * (q ! : ℝ))).mul hcont
    have he : ρ - ((q + 1 : ℕ) : ℝ) ≠ 0 := by linarith
    have hT := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [Real.zero_rpow he, mul_zero] using hT
  have hle : f 1 ≤ 0 := by
    apply ge_of_tendsto hlim
    have hnear : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 :=
      Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hnear] with x hx
    have hant : AntitoneOn f (Ioi 0) := completelyMonotone_antitone hcm
    exact (hant hx.1 (Set.mem_Ioi.mpr (zero_lt_one : (0 : ℝ) < 1)) hx.2.le).trans (hbound x hx.1)
  exact (not_le_of_gt (mul_pos (Real.rpow_pos_of_pos zero_lt_one _) (remainder_deriv_pos n m zero_lt_one))) hle

private lemma completelyMonotone_exponent_down {f : ℝ → ℝ} {r s : ℝ} (hrs : r < s)
    (hcm : CompletelyMonotone (fun x => x ^ s * f x)) :
    CompletelyMonotone (fun x => x ^ r * f x) := by
  refine completelyMonotone_congr (fun x (hx : 0 < x) => ?_)
    (completelyMonotone_mul (completelyMonotone_rpow_neg (sub_pos.mpr hrs)) hcm)
  rw [← mul_assoc, ← Real.rpow_add hx, show -(s - r) + s = r by ring]

private theorem threshold_eq (n m : ℕ) (hn : 2 ≤ n) :
    fractionalExcess n m =
      sSup {α ∈ Ioo (0 : ℝ) 1 | ∀ t : ℝ, 0 < t → 0 ≤ density n m α t} := by
  let d : ℝ := 2 * (n : ℝ) + (m : ℝ) - 2
  let f : ℝ → ℝ := fun x => (-1 : ℝ) ^ m * iteratedDeriv m (remainder n) x
  let A : Set ℝ := {ρ | 0 ≤ ρ ∧ CompletelyMonotone (fun x => x ^ ρ * f x)}
  let B : Set ℝ := {α ∈ Ioo (0 : ℝ) 1 | ∀ t : ℝ, 0 < t → 0 ≤ density n m α t}
  change sSup A - d = sSup B
  have hd : 0 ≤ d := by
    have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [d]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hiff {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
      d + α ∈ A ↔ α ∈ B := by
    exact ⟨fun h => ⟨hα, (cm_iff_density (by omega) m hα).1 h.2⟩,
      fun h => ⟨add_nonneg hd hα.1.le, (cm_iff_density (by omega) m hα).2 h.2⟩⟩
  obtain ⟨α₀, hα₀, hα₀sign⟩ := fixed_density_nonempty hn m
  have hB : B.Nonempty := ⟨α₀, hα₀, hα₀sign⟩
  have hB_bdd : BddAbove B := ⟨1, fun _ h => h.1.2.le⟩
  have hA : A.Nonempty := ⟨d + α₀, (hiff hα₀).2 ⟨hα₀, hα₀sign⟩⟩
  have hA_le : ∀ ρ ∈ A, ρ ≤ d + 1 := by
    intro ρ hρ
    have := exponent_le (by omega : 1 ≤ n) m hρ.2
    dsimp only [d]
    linarith
  have hA_bdd : BddAbove A := ⟨d + 1, hA_le⟩
  apply le_antisymm
  · rw [sub_le_iff_le_add']
    apply csSup_le hA
    intro ρ hρ
    by_contra! hbad
    have hαsup : 0 < sSup B := hα₀.1.trans_le (le_csSup hB_bdd ⟨hα₀, hα₀sign⟩)
    have hρ_le := hA_le ρ hρ
    let α := (sSup B + (ρ - d)) / 2
    have hα : α ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩
    have hαA : d + α ∈ A := ⟨add_nonneg hd hα.1.le,
      completelyMonotone_exponent_down (by dsimp [α]; linarith : d + α < ρ) hρ.2⟩
    have := le_csSup hB_bdd ((hiff hα).1 hαA)
    dsimp [α] at this
    linarith
  · apply csSup_le hB
    intro α hα
    have := le_csSup hA_bdd ((hiff hα.1).2 hα)
    linarith

end StirlingFractionalThreshold

theorem OMA.solution : OMA.R_arxiv_2610_33699_R1.H1 :=
  StirlingFractionalThreshold.threshold_eq
