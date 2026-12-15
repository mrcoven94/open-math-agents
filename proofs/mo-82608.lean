import OMAStatements.S_mo_82608

namespace MO82608
open OMA.S_mo_82608 Polynomial

theorem clearDenom {p : ℤ → ℤ} (hp : IsIntValuedPoly p) :
    ∃ b : ℤ, b ≠ 0 ∧ ∃ t : ℤ[X], ∀ n : ℤ, t.eval n = b * p n := by
  obtain ⟨q, hq⟩ := hp
  obtain ⟨b, hb, he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) q
  refine ⟨b, nonZeroDivisors.ne_zero hb, IsLocalization.integerNormalization (nonZeroDivisors ℤ) q, fun n => ?_⟩
  have hh := congrArg (eval (algebraMap ℤ ℚ n)) he
  rw [eval_map, eval₂_at_apply, eval_smul] at hh
  simp [hq, zsmul_eq_mul] at hh
  exact_mod_cast hh

theorem commonPeriod {ι : Type} [Fintype ι] (p : ι → ℤ → ℤ)
    (hp : ∀ i, IsIntValuedPoly (p i)) {m : ℕ} (hm : 0 < m) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ r : ℤ, ∀ i, ∃ q : ℤ → ℤ, IsIntValuedPoly q ∧
      ∀ k : ℤ, p i (Q * k + r) = p i r + m * q k := by
  choose b hb t ht using fun i => clearDenom (hp i)
  let M := ∏ i, (b i).natAbs
  have hM : 0 < M := Finset.prod_pos fun i _ => Int.natAbs_pos.mpr (hb i)
  let Q := M * m
  refine ⟨Q, Nat.mul_pos hM hm, fun r i => ?_⟩
  have hd : b i ∣ (M : ℤ) := by
    rw [← Int.natAbs_dvd]
    exact_mod_cast Finset.dvd_prod_of_mem (fun j => (b j).natAbs) (Finset.mem_univ i)
  have he (k : ℤ) : (m : ℤ) ∣ p i (Q * k + r) - p i r := by
    rw [← mul_dvd_mul_iff_left (hb i), mul_sub, ← ht, ← ht]
    refine dvd_trans ?_ (sub_dvd_eval_sub _ _ _)
    rw [add_sub_cancel_right, show (Q : ℤ) = M * (m : ℤ) by simp [Q]]
    exact dvd_mul_of_dvd_left (mul_dvd_mul_right hd _) _
  choose q hq using he
  obtain ⟨s, hs⟩ := hp i
  refine ⟨q, ⟨(s.comp (C (Q : ℚ) * X + C (r : ℚ)) - C (p i r : ℚ)) *
    C (m : ℚ)⁻¹, fun k => ?_⟩, fun k => by linarith [hq k]⟩
  simp only [eval_mul, eval_sub, eval_comp, eval_add, eval_C, eval_X]
  rw [← Int.cast_natCast (R := ℚ) Q, ← Int.cast_mul, ← Int.cast_add, hs,
    ← Int.cast_sub, hq, Int.cast_mul, Int.cast_natCast]
  field_simp

end MO82608

namespace MO82608
open OMA.S_mo_82608

variable {G : Type} [Group G]

theorem wordCons {l : ℕ} (T : Fin (l+1) → G) (p : Fin (l+1) → ℤ → ℤ) (n : ℤ) :
    polyWord T p n = T 0 ^ p 0 n *
      polyWord (fun i : Fin l => T i.succ) (fun i => p i.succ) n := by
  rw [polyWord, List.ofFn_succ, List.prod_cons]
  rfl

theorem splitWord (H : Subgroup G) {l : ℕ} (T : Fin l → G)
    (p q : Fin l → ℤ → ℤ) (Q r : ℤ)
    (he : ∀ i k, p i (Q * k + r) = p i r + H.normalCore.index * q i k) :
    ∃ U : Fin l → H, ∀ k : ℤ, polyWord T p (Q * k + r) =
      polyWord T p r * H.subtype (polyWord U q k) := by
  induction l with
  | zero => exact ⟨Fin.elim0, by simp [polyWord]⟩
  | succ l ih =>
    let S := fun i : Fin l => T i.succ
    let t := fun i : Fin l => p i.succ
    let u := fun i : Fin l => q i.succ
    obtain ⟨U, hU⟩ := ih S t u (fun i => he i.succ)
    let a := polyWord S t r
    let b := T 0 ^ H.normalCore.index
    let c : H := ⟨MulAut.conj a⁻¹ b, H.normalCore_le
      (H.normalCore_normal.conj_mem b (H.normalCore.pow_index_mem (T 0)) a⁻¹)⟩
    refine ⟨Fin.cons c U, fun k => ?_⟩
    rw [wordCons T, wordCons T, wordCons (Fin.cons c U)]
    simp only [Fin.cons_zero, Fin.cons_succ, map_mul, map_zpow]
    change T 0 ^ p 0 (Q * k + r) * polyWord S t (Q * k + r) =
      T 0 ^ p 0 r * a * (MulAut.conj a⁻¹ b ^ q 0 k * H.subtype (polyWord U u k))
    rw [he, zpow_add, zpow_mul, zpow_natCast, hU, ← map_zpow, MulAut.conj_apply]
    change T 0 ^ p 0 r * b ^ q 0 k * (a * H.subtype (polyWord U u k)) = _
    group

theorem progressions (H : Subgroup G) [H.FiniteIndex] {l d : ℕ}
    (T : Fin l → G) (p : Fin d → Fin l → ℤ → ℤ)
    (hp : ∀ j i, IsIntValuedPoly (p j i)) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ r : ℤ, ∃ U : Fin d → Fin l → H, ∃ q : Fin d → Fin l → ℤ → ℤ,
      (∀ j i, IsIntValuedPoly (q j i)) ∧
      ∀ j k, polyWord T (p j) (Q * k + r) =
        polyWord T (p j) r * H.subtype (polyWord (U j) (q j) k) := by
  have hm : 0 < H.normalCore.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  obtain ⟨Q, hQ, h⟩ := commonPeriod (fun z : Fin d × Fin l => p z.1 z.2)
    (fun z => hp z.1 z.2) hm
  refine ⟨Q, hQ, fun r => ?_⟩
  choose q hq he using fun j i => h r (j, i)
  choose U hu using fun j => splitWord H T (p j) (q j) Q r (he j)
  exact ⟨U, q, hq, hu⟩

end MO82608

namespace MO82608
open Finset Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

noncomputable def mean (a : ℕ → E) (n : ℕ) :=
  (n : ℂ)⁻¹ • ∑ k ∈ range n, a k

omit [NormedSpace ℂ E] in
theorem partitionSum (a : ℕ → E) {Q : ℕ} (hQ : 0 < Q) (n : ℕ) :
    ∑ k ∈ range n, a k =
    ∑ r ∈ range Q, ∑ k ∈ range ((n + (Q - 1 - r)) / Q), a (Q * k + r) := by
  have aux (r k : ℕ) (hr : r < Q) :
      k < (n + (Q - 1 - r)) / Q ↔ Q * k + r < n := by
    rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le hQ, Nat.succ_mul, Nat.mul_comm k]
    omega
  rw [sum_sigma']
  refine sum_bij' (fun k _ => ⟨k % Q, k / Q⟩) (fun z _ => Q * z.2 + z.1)
    (fun k hk => ?_) (fun z hz => ?_) (fun k _ => Nat.div_add_mod k Q)
    (fun z hz => ?_) (fun k _ => ?_)
  · simp only [mem_sigma, mem_range]
    exact ⟨Nat.mod_lt k hQ, (aux _ _ (Nat.mod_lt k hQ)).mpr
      (by rw [Nat.div_add_mod]; exact mem_range.mp hk)⟩
  · simp only [mem_sigma, mem_range] at hz
    exact mem_range.mpr ((aux _ _ hz.1).mp hz.2)
  · obtain ⟨r, k⟩ := z
    simp only [mem_sigma, mem_range] at hz
    simp [Nat.mul_add_div hQ, Nat.mod_eq_of_lt hz.1, Nat.div_eq_of_lt hz.1]
  · rw [Nat.div_add_mod]

theorem lengthRatio {Q : ℕ} (hQ : 0 < Q) (s : ℕ) :
    Tendsto (fun n : ℕ => (((n + s) / Q : ℕ) : ℂ) / n) atTop (𝓝 (Q : ℂ)⁻¹) := by
  have hr : Tendsto (fun n : ℕ => ((s : ℝ) - ((n+s) % Q : ℕ)) / n) atTop (𝓝 0) := by
    refine tendsto_bdd_div_atTop_nhds_zero (b := -(Q : ℝ)) (B := s)
      (.of_forall fun n => ?_) (.of_forall fun n => ?_) tendsto_natCast_atTop_atTop
    · have h : (((n+s) % Q : ℕ) : ℝ) < Q := by exact_mod_cast Nat.mod_lt (n+s) hQ
      linarith [Nat.cast_nonneg (α := ℝ) s]
    · exact sub_le_self _ (Nat.cast_nonneg _)
  have ht : Tendsto (fun n : ℕ => (((n + s) / Q : ℕ) : ℝ) / n) atTop (𝓝 (Q : ℝ)⁻¹) := by
    have h := (hr.const_add 1).div_const (Q : ℝ)
    rw [add_zero, one_div] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hdiv : (Q : ℝ) * (((n+s) / Q : ℕ) : ℝ) + (((n+s) % Q : ℕ) : ℝ) =
        (n : ℝ) + s := by exact_mod_cast Nat.div_add_mod (n+s) Q
    field_simp
    linarith
  simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp ht

theorem meanProgression (a : ℕ → E) {Q : ℕ} (hQ : 0 < Q) (r : ℕ)
    {L : E} (h : Tendsto (mean (fun k => a (Q * k + r))) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (n : ℂ)⁻¹ •
      ∑ k ∈ range ((n + (Q - 1 - r)) / Q), a (Q * k + r)) atTop
      (𝓝 ((Q : ℂ)⁻¹ • L)) := by
  let s := Q - 1 - r
  have ht : Tendsto (fun n => (n + s) / Q) atTop atTop :=
    (Nat.tendsto_div_const_atTop hQ.ne').comp (tendsto_add_atTop_nat s)
  refine ((lengthRatio hQ s).smul (h.comp ht)).congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp_apply, mean, smul_smul]
  congr 1
  have hne : ((((n+s) / Q : ℕ)) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hne, one_mul]

theorem interleave (a : ℕ → E) {Q : ℕ} (hQ : 0 < Q)
    (h : ∀ r : ℕ, ∃ L : E, Tendsto (mean (fun k => a (Q * k + r))) atTop (𝓝 L)) :
    ∃ L : E, Tendsto (mean a) atTop (𝓝 L) := by
  choose L hL using h
  refine ⟨∑ r ∈ range Q, (Q : ℂ)⁻¹ • L r, ?_⟩
  unfold mean
  simp only [partitionSum a hQ, Finset.smul_sum]
  apply tendsto_finsetSum
  intro r _
  simpa only [Finset.smul_sum] using meanProgression a hQ r (hL r)

end MO82608

namespace MO82608
open OMA.S_mo_82608 MeasureTheory Filter Finset
open scoped Topology

variable {X G : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [Group G] [MulAction G X] {d : ℕ}

theorem productMem (v : Fin d → X → ℂ) (h : ∀ j, MemLp (v j) ⊤ μ) :
    MemLp (fun x => ∏ j, v j x) 2 μ := by
  have hprod (s : Finset (Fin d)) : MemLp (fun x => ∏ j ∈ s, v j x) ⊤ μ := by
    induction s using Finset.induction_on with
    | empty => simpa using (memLp_const (μ := μ) (p := ⊤) (1 : ℂ))
    | @insert j s hj ih =>
      simp only [prod_insert hj]
      exact ih.mul (h j)
  exact (hprod univ).mono_exponent le_top

variable (mp : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
  (f : Fin d → Lp ℂ ⊤ μ)

noncomputable def orbit (mp : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (f : Fin d → Lp ℂ ⊤ μ) (g : Fin d → G) : Lp ℂ 2 μ :=
  (productMem (fun j x => f j (g j • x))
    (fun j => (Lp.memLp (f j)).comp_measurePreserving (mp (g j)))).toLp _

theorem orbit_ae (g : Fin d → G) :
    ⇑(orbit mp f g) =ᵐ[μ] fun x => ∏ j, f j (g j • x) :=
  MemLp.coeFn_toLp _

theorem translate (H : Subgroup G) (a : Fin d → G) (b : Fin d → H) :
    orbit mp f (fun j => a j * H.subtype (b j)) =
      orbit (fun h : H => mp (H.subtype h))
        (fun j => Lp.compMeasurePreserving _ (mp (a j)) (f j)) b := by
  let v := fun j => Lp.compMeasurePreserving _ (mp (a j)) (f j)
  have he : ∀ᵐ x ∂μ, ∀ j, v j (b j • x) = f j (a j • (b j • x)) :=
    ae_all_iff.mpr fun j => (mp (H.subtype (b j))).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving (f j) (mp (a j)))
  apply Lp.ext
  refine (orbit_ae _ _ _).trans (EventuallyEq.trans ?_ (orbit_ae _ _ _).symm)
  filter_upwards [he] with x hx
  exact prod_congr rfl fun j _ => (congrArg (⇑(f j)) (mul_smul _ _ _)).trans (hx j).symm

end MO82608

namespace MO82608
open OMA.S_mo_82608 MeasureTheory Finset Filter
open scoped Topology

def Walsh : Prop :=
  ∀ {X G : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    [Group G] [Group.IsNilpotent G] [MulAction G X]
    (mp : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {l d : ℕ} (T : Fin d → Fin l → G) (p : Fin d → Fin l → ℤ → ℤ)
    (_hp : ∀ j i, IsIntValuedPoly (p j i)) (f : Fin d → Lp ℂ ⊤ μ),
    ∃ L : Lp ℂ 2 μ, Tendsto
      (mean (fun k => orbit mp f (fun j => polyWord (T j) (p j) k))) atTop (𝓝 L)

variable {X G : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [Group G] [MulAction G X] {d l : ℕ}

theorem representMean (mp : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (T : Fin l → G) (p : Fin d → Fin l → ℤ → ℤ) (f : Fin d → Lp ℂ ⊤ μ)
    (n : ℕ) :
    ⇑(mean (fun k => orbit mp f (fun j => polyWord T (p j) ((1 + k : ℕ) : ℤ))) n) =ᵐ[μ]
      ergodicAverage T p f n := by
  let a := fun k : ℕ => orbit mp f (fun j => polyWord T (p j) ((1 + k : ℕ) : ℤ))
  have he : ∀ᵐ x ∂μ, ∀ k : ℕ, a k x =
      ∏ j, f j (polyWord T (p j) ((1 + k : ℕ) : ℤ) • x) :=
    ae_all_iff.mpr fun _ => orbit_ae _ _ _
  filter_upwards [he, Lp.coeFn_finsetSum (range n) a,
    Lp.coeFn_smul (n : ℂ)⁻¹ (∑ k ∈ range n, a k)] with x hx hs hm
  change (((n : ℂ)⁻¹ • ∑ k ∈ range n, a k) : Lp ℂ 2 μ) x = _
  rw [hm, Pi.smul_apply, hs, Finset.sum_apply, smul_eq_mul, ergodicAverage,
    ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact congrArg ((n : ℂ)⁻¹ * ·) (sum_congr rfl fun k _ => hx k)

theorem virtualReduction (hw : Walsh) : type_of% @OMA.S_mo_82608.main := by
  intro X G _ μ _ _ _ mp l d T _ hv p hp f
  obtain ⟨H, hH, hnil⟩ := hv
  obtain ⟨Q, hQ, split⟩ := progressions H T p hp
  let a := fun k : ℕ => orbit mp f (fun j => polyWord T (p j) ((1 + k : ℕ) : ℤ))
  have h (r : ℕ) : ∃ L : Lp ℂ 2 μ, Tendsto (mean (fun k => a (Q * k + r))) atTop (𝓝 L) := by
    let s : ℤ := 1 + (r : ℤ)
    obtain ⟨U, q, hq, he⟩ := split s
    let c := fun j => polyWord T (p j) s
    let v := fun j => Lp.compMeasurePreserving _ (mp (c j)) (f j)
    let mpH := fun g : H => mp (H.subtype g)
    have hu : (fun k : ℕ => a (Q * k + r)) =
        fun k : ℕ => orbit mpH v (fun j => polyWord (U j) (q j) k) := by
      funext k
      have hk : ((1 + (Q * k + r) : ℕ) : ℤ) = Q * (k : ℤ) + s := by
        dsimp [s]
        ring
      simp only [a, hk, he]
      exact translate mp f H c (fun j => polyWord (U j) (q j) k)
    rw [hu]
    exact hw μ mpH U q hq v
  obtain ⟨L, hL⟩ := interleave a hQ h
  refine ⟨L, ?_⟩
  rw [tendsto_iff_enorm_sub_tendsto_zero] at hL
  refine hL.congr fun n => ?_
  rw [Lp.enorm_def]
  apply eLpNorm_congr_ae
  refine (Lp.coeFn_sub _ _).trans ?_
  filter_upwards [representMean mp T p f n] with x hx
  exact congrArg (· - L x) hx

end MO82608

namespace MO82608
open Filter
open scoped Topology

/-- A finite probability distribution obtained by repeated bisection. -/
inductive Sample
  | point (n : ℕ)
  | mix (left right : Sample)

namespace Sample

def After (N : ℕ) : Sample → Prop
  | point n => N ≤ n
  | mix a b => a.After N ∧ b.After N

noncomputable def avg {E : Type} [Add E] [SMul ℝ E] (v : ℕ → E) : Sample → E
  | point n => v n
  | mix a b => (1 / 2 : ℝ) • (a.avg v + b.avg v)

theorem avg_mix (f : ℕ → ℝ) (a b : Sample) :
    (mix a b).avg f = (a.avg f + b.avg f) / 2 := by
  rw [avg, smul_eq_mul]
  ring

theorem After.mono {a : Sample} {N M : ℕ} (ha : a.After N) (h : M ≤ N) :
    a.After M := by
  induction a with
  | point n => exact h.trans ha
  | mix a b ia ib => exact ⟨ia ha.1, ib ha.2⟩

theorem avg_le {a : Sample} {N : ℕ} (ha : a.After N) {f : ℕ → ℝ} {c : ℝ}
    (h : ∀ n ≥ N, f n ≤ c) : a.avg f ≤ c := by
  induction a with
  | point n => exact h n ha
  | mix a b ia ib =>
    rw [avg_mix]
    linarith [ia ha.1, ib ha.2]

theorem le_avg (a : Sample) {f : ℕ → ℝ} {c : ℝ} (h : ∀ n, c ≤ f n) :
    c ≤ a.avg f := by
  induction a with
  | point n => exact h n
  | mix a b ia ib => rw [avg_mix]; linarith

theorem avg_sq (a : Sample) (f : ℕ → ℝ) :
    (a.avg f)^2 ≤ a.avg (fun n => f n ^ 2) := by
  induction a with
  | point n => exact le_rfl
  | mix a b ia ib =>
    rw [avg_mix, avg_mix]
    nlinarith [sq_nonneg (a.avg f - b.avg f)]

theorem eventually_all (a : Sample) (F : ℕ → ℕ) :
    ∃ K, ∀ f : ℕ → ℝ, ∀ c : ℝ, (∀ n, F n ≤ K → f n ≤ c) → a.avg f ≤ c := by
  induction a with
  | point n => exact ⟨F n, fun f c h => h n le_rfl⟩
  | mix a b ia ib =>
    obtain ⟨A, hA⟩ := ia
    obtain ⟨B, hB⟩ := ib
    refine ⟨max A B, fun f c h => ?_⟩
    rw [avg_mix]
    linarith [hA f c fun n hn => h n (hn.trans (le_max_left A B)),
      hB f c fun n hn => h n (hn.trans (le_max_right A B))]

end Sample

variable {H : Type} [NormedAddCommGroup H]

/-- All members of the family share a distribution of comparison indices.
The two sequences of endpoints are fixed before choosing the distribution. -/
def Stable (S : Set (ℕ → H)) : Prop :=
  ∀ u v : ℕ → ℕ, (∀ n, n ≤ u n) → (∀ n, n ≤ v n) →
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ w : Sample, w.After N ∧
    ∀ A ∈ S, w.avg (fun n => ‖A (u n) - A (v n)‖) ≤ ε

theorem Stable.converges [CompleteSpace H] {S : Set (ℕ → H)} (hs : Stable S)
    {A : ℕ → H} (hA : A ∈ S) : ∃ L, Tendsto A atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  by_contra! bad
  obtain ⟨ε, hε, h⟩ := bad
  choose u hu v hv hd using h
  obtain ⟨w, _, hw⟩ := hs u v hu hv (ε / 2) (by positivity) 0
  have hl := w.le_avg (f := fun n => ‖A (u n) - A (v n)‖) (c := ε)
    (fun n => by rw [← dist_eq_norm]; exact hd n)
  linarith [hw A hA]

theorem Stable.eventually_constant {S : Set (ℕ → H)}
    (h : ∃ N, ∀ A ∈ S, ∀ n ≥ N, A n = A N) : Stable S := by
  obtain ⟨K, hK⟩ := h
  intro u v hu hv ε hε N
  refine ⟨.point (max N K), le_max_left _ _, fun A hA => ?_⟩
  rw [Sample.avg, hK A hA _ ((le_max_right N K).trans (hu _)),
    hK A hA _ ((le_max_right N K).trans (hv _)), sub_self, norm_zero]
  exact hε.le

end MO82608

namespace MO82608
open Filter

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*}

theorem Sample.inner_avg (w : Sample) (x : H) (v : ℕ → H) :
    inner ℝ x (w.avg v) = w.avg (fun n => inner ℝ x (v n)) := by
  induction w with
  | point n => rfl
  | mix a b ia ib => rw [Sample.avg, real_inner_smul_right, inner_add_right,
      ia, ib, Sample.avg, smul_eq_mul]

theorem Sample.avg_inner (w : Sample) (v : ℕ → H) (x : H) :
    inner ℝ (w.avg v) x = w.avg (fun n => inner ℝ (v n) x) := by
  rw [real_inner_comm, Sample.inner_avg]
  simp_rw [real_inner_comm x]

/-- Each early sample has small correlation with all sufficiently late tests. -/
def Mixing (v : ι → ℕ → H) (δ : ℝ) (w : Sample) : Prop :=
  ∃ K, ∀ i, ∀ m ≥ K, inner ℝ (w.avg (v i)) (v i m) ≤ δ

theorem Mixing.mix {v : ι → ℕ → H} {δ : ℝ} {a b : Sample}
    (ha : Mixing v δ a) (hb : Mixing v δ b) : Mixing v δ (.mix a b) := by
  obtain ⟨A, hA⟩ := ha
  obtain ⟨B, hB⟩ := hb
  refine ⟨max A B, fun i m hm => ?_⟩
  rw [Sample.avg, real_inner_smul_left, inner_add_left]
  linarith [hA i m (le_of_max_le_left hm), hB i m (le_of_max_le_right hm)]

theorem Sample.norm_avg_le (w : Sample) (v : ℕ → H) {B : ℝ} (h : ∀ n, ‖v n‖ ≤ B) :
    ‖w.avg v‖ ≤ B := by
  induction w with
  | point n => exact h n
  | mix a b ia ib =>
    rw [avg, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith [norm_add_le (a.avg v) (b.avg v)]

theorem energyDecay (v : ι → ℕ → H) {B δ : ℝ} (hB : ∀ i n, ‖v i n‖ ≤ B)
    (hδ : 0 < δ) (h : ∀ N, ∃ w : Sample, w.After N ∧ Mixing v δ w) (k N : ℕ) :
    ∃ w : Sample, w.After N ∧ Mixing v δ w ∧
      ∀ i, ‖w.avg (v i)‖^2 ≤ δ + (1 / 2 : ℝ)^k * B^2 := by
  induction k generalizing N with
  | zero =>
    obtain ⟨w, hN, hw⟩ := h N
    refine ⟨w, hN, hw, fun i => ?_⟩
    have ht := w.norm_avg_le _ (hB i)
    have hh := pow_le_pow_left₀ (norm_nonneg _) ht 2
    simpa using hh.trans (le_add_of_nonneg_left hδ.le)
  | succ k ih =>
    obtain ⟨a, ha, hma, ea⟩ := ih N
    obtain ⟨K, hK⟩ := hma
    obtain ⟨b, hb, hmb, eb⟩ := ih (max N K)
    refine ⟨.mix a b, ⟨ha, hb.mono (le_max_left _ _)⟩,
      Mixing.mix ⟨K, hK⟩ hmb, fun i => ?_⟩
    have hc : inner ℝ (a.avg (v i)) (b.avg (v i)) ≤ δ := by
      rw [Sample.inner_avg]
      exact Sample.avg_le (hb.mono (le_max_right _ _)) (hK i)
    rw [Sample.avg, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
      mul_pow, norm_add_sq_real, pow_succ (1/2 : ℝ) k]
    linarith [ea i, eb i]

theorem smallSample (v : ι → ℕ → H) {B : ℝ} (hB : ∀ i n, ‖v i n‖ ≤ B)
    (h : ∀ δ : ℝ, 0 < δ → ∀ N, ∃ w : Sample, w.After N ∧ Mixing v δ w)
    {ε : ℝ} (he : 0 < ε) (N : ℕ) :
    ∃ w : Sample, w.After N ∧ ∀ i, ‖w.avg (v i)‖ ≤ ε := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const (B^2)
  rw [zero_mul] at ht
  have hp : 0 < ε^2 / 2 := by positivity
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hp)).exists
  obtain ⟨w, hw, _, e⟩ := energyDecay v hB hp (h _ hp) k N
  refine ⟨w, hw, fun i => ?_⟩
  nlinarith [e i]

end MO82608

namespace MO82608
open Filter Finset

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem Sample.weighted {J : ℕ} (w : Sample) (c : Fin J → ℝ)
    (f : Fin J → ℕ → ℝ) (r : ℕ → ℝ) :
    w.avg (fun n => (∑ j, c j * f j n) + r n) =
      (∑ j, c j * w.avg (f j)) + w.avg r := by
  induction w with
  | point n => simp only [avg]
  | mix a b ia ib =>
    simp only [avg_mix, ia, ib, ← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib]
    ring

theorem Sample.mono (w : Sample) {f g : ℕ → ℝ} (h : ∀ n, f n ≤ g n) :
    w.avg f ≤ w.avg g := by
  induction w with
  | point n => exact h n
  | mix a b ia ib =>
    rw [avg_mix, avg_mix]
    linarith

/-- The correlation of an early and a late test is bounded by a finite positive
combination of lower-level oscillations, up to an error vanishing in the late index. -/
def Reduced {ι : Type} (V : ι → ℕ → H) (T : Set (ℕ → H))
    (u v : ℕ → ℕ) (C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ cutoff : ℕ → ℕ, ∀ i m,
    ∃ J : ℕ, ∃ c : Fin J → ℝ, ∃ A : Fin J → ℕ → H, ∃ r : ℕ → ℝ,
    (∀ j, 0 ≤ c j) ∧ (∑ j, c j) ≤ C ∧ (∀ j, A j ∈ T) ∧
    (∀ n, cutoff n ≤ m → r n ≤ ε) ∧
    ∀ n, inner ℝ (V i n) (V i m) ≤
      (∑ j, c j * ‖A j (u n) - A j (v n)‖) + r n

theorem Reduced.mixing {ι : Type} {V : ι → ℕ → H} {T : Set (ℕ → H)}
    {u v : ℕ → ℕ} {C : ℝ} (h : Reduced V T u v C)
    (hs : Stable T) (hu : ∀ n, n ≤ u n) (hv : ∀ n, n ≤ v n)
    (hC : 0 < C) (δ : ℝ) (hd : 0 < δ) (N : ℕ) :
    ∃ w : Sample, w.After N ∧ Mixing V δ w := by
  obtain ⟨w, hw, hsmall⟩ := hs u v hu hv (δ / 2 / C) (by positivity) N
  obtain ⟨cutoff, hc⟩ := h (δ / 2) (by positivity)
  obtain ⟨K, hK⟩ := w.eventually_all cutoff
  refine ⟨w, hw, K, fun i m hm => ?_⟩
  obtain ⟨J, c, A, r, hc0, hc1, hA, hr, he⟩ := hc i m
  rw [Sample.avg_inner]
  refine (w.mono he).trans ?_
  rw [Sample.weighted w c (fun j n => ‖A j (u n) - A j (v n)‖) r]
  have hb := hK r (δ/2) fun n hn => hr n (hn.trans hm)
  have ht : (∑ j, c j * w.avg (fun n => ‖A j (u n) - A j (v n)‖)) ≤ δ / 2 := by
    calc
      _ ≤ ∑ j, c j * (δ / 2 / C) := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hsmall _ (hA j)) (hc0 j)
      _ = (∑ j, c j) * (δ / 2 / C) := by rw [sum_mul]
      _ ≤ C * (δ / 2 / C) := mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ = δ / 2 := by field_simp
  linarith

theorem stableStep {S T : Set (ℕ → H)} (hs : Stable T)
    (h : ∀ u v : ℕ → ℕ, (∀ n, n ≤ u n) → (∀ n, n ≤ v n) →
      ∃ V : S → ℕ → H, ∃ x : S → H, ∃ B C : ℝ, 0 < C ∧
      (∀ i, ‖x i‖ ≤ 1) ∧ (∀ i n, ‖V i n‖ ≤ B) ∧
      (∀ i : S, ∀ n, ‖i.val (u n) - i.val (v n)‖^2 ≤ inner ℝ (x i) (V i n)) ∧
      Reduced V T u v C) : Stable S := by
  intro u v hu hv ε he N
  obtain ⟨V, x, B, C, hC, hx, hb, hpair, hr⟩ := h u v hu hv
  obtain ⟨w, hN, hw⟩ := smallSample V hb (hr.mixing hs hu hv hC)
    (show 0 < ε^2 by positivity) N
  refine ⟨w, hN, fun A hA => ?_⟩
  let i : S := ⟨A, hA⟩
  have hsq : (w.avg (fun n => ‖A (u n) - A (v n)‖))^2 ≤ ε^2 := by
    refine (w.avg_sq _).trans ((w.mono (hpair i)).trans ?_)
    rw [← Sample.inner_avg]
    exact (real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (hx i) (norm_nonneg _)).trans (by simpa using hw i))
  nlinarith

end MO82608

namespace MO82608
open Finset

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

noncomputable def av (n : ℕ) (v : ℕ → H) : H :=
  (n : ℝ)⁻¹ • ∑ k ∈ range n, v k

theorem av_sub (n : ℕ) (v w : ℕ → H) :
    av n v - av n w = av n (fun i => v i - w i) := by
  rw [av, av, av, sum_sub_distrib, smul_sub]

theorem av_swap (m n : ℕ) (v : ℕ → ℕ → H) :
    av m (fun i => av n (v i)) = av n (fun j => av m (fun i => v i j)) := by
  simp only [av, ← smul_sum]
  rw [sum_comm, smul_comm]

theorem norm_av (n : ℕ) (v : ℕ → H) :
    ‖av n v‖ ≤ (n : ℝ)⁻¹ * ∑ i ∈ range n, ‖v i‖ := by
  rw [av, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

theorem norm_av_le (n : ℕ) (v : ℕ → H) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i < n, ‖v i‖ ≤ C) : ‖av n v‖ ≤ C := by
  by_cases hn : n = 0
  · simpa [av, hn] using hC
  calc
    _ ≤ _ := norm_av n v
    _ ≤ (n : ℝ)⁻¹ * ∑ _i ∈ range n, C :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun i hi => h i (mem_range.mp hi))) (by positivity)
    _ = C := by simp [← Nat.cast_smul_eq_nsmul ℝ, hn]

theorem av_shift (n l : ℕ) (v : ℕ → H) (hv : ∀ i, ‖v i‖ ≤ 2) :
    ‖av n v - av n (fun k => v (l+k))‖ ≤ 4 * l * (n : ℝ)⁻¹ := by
  have hb (s : ℕ) : ‖∑ k ∈ range l, v (s+k)‖ ≤ (l : ℝ) * 2 := by
    refine (norm_sum_le _ _).trans ?_
    simpa using (sum_le_sum (s := range l) fun k _ => hv (s+k))
  have he : (∑ k ∈ range n, v k) - (∑ k ∈ range n, v (l+k)) =
      (∑ k ∈ range l, v (0+k)) - (∑ k ∈ range l, v (n+k)) := by
    simp only [zero_add]
    rw [sub_eq_sub_iff_add_eq_add, ← sum_range_add, ← sum_range_add, Nat.add_comm n]
  rw [av, av, ← smul_sub, he, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹), mul_comm (4 * (l : ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_sub_le _ _).trans (by linarith [hb 0, hb n])

theorem av_reduce (A : ℕ → H →ₗ[ℝ] H) (v : ℕ → H)
    (h : ∀ i j, ‖A i (v j)‖ ≤ 2) (n m : ℕ) :
    ‖av n (fun i => A i (av m v)) -
      av m (fun j => av n (fun i => A i (v (i+j))))‖ ≤ 4 * n * (m : ℝ)⁻¹ := by
  rw [av_swap m n (fun j i => A i (v (i+j))), av_sub]
  apply norm_av_le _ _ (by positivity)
  intro i hi
  have he : A i (av m v) = av m (fun j => A i (v j)) := by simp [av, map_sum]
  rw [he]
  exact (av_shift m i _ (h i)).trans (by gcongr)

end MO82608

namespace MO82608
open Finset

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A fixed system with the last input exposed as a linear variable. -/
structure System (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  A : ℕ → H →ₗ[ℝ] H
  D : ℕ → H →ₗ[ℝ] H
  adj : ∀ i x y, inner ℝ (D i y) x = inner ℝ y (A i x)
  contract : ∀ i x, ‖A i x‖ ≤ ‖x‖
  dualContract : ∀ i x, ‖D i x‖ ≤ ‖x‖
  x : H
  bound : ‖x‖ ≤ 1

namespace System

variable (s : System H)

noncomputable def action (n : ℕ) (x : H) := av n fun k => s.A k x
noncomputable def dual (n : ℕ) (y : H) := av n fun k => s.D k y
noncomputable def path (n : ℕ) := s.action n s.x
noncomputable def test (a b : ℕ) :=
  s.dual a (s.path a - s.path b) - s.dual b (s.path a - s.path b)
noncomputable def lower (y : H) (j n : ℕ) := av n fun i => s.A i (s.D (i+j) y)

theorem duality (n : ℕ) (x y : H) :
    inner ℝ (s.dual n y) x = inner ℝ y (s.action n x) := by
  simp only [dual, action, av, real_inner_smul_left, real_inner_smul_right,
    sum_inner, inner_sum, s.adj]

theorem test_eq (a b : ℕ) (x : H) :
    inner ℝ (s.test a b) x =
      inner ℝ (s.path a - s.path b) (s.action a x - s.action b x) := by
  rw [test, inner_sub_left, s.duality, s.duality, inner_sub_right]

theorem test_self (a b : ℕ) :
    inner ℝ s.x (s.test a b) = ‖s.path a - s.path b‖^2 := by
  rw [real_inner_comm, s.test_eq]
  exact real_inner_self_eq_norm_sq _

theorem path_bound (a : ℕ) : ‖s.path a‖ ≤ 1 :=
  norm_av_le _ _ zero_le_one fun i _ => (s.contract i s.x).trans s.bound

theorem pair_bound (a b : ℕ) : ‖s.path a - s.path b‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by linarith [s.path_bound a, s.path_bound b])

theorem test_bound (a b : ℕ) : ‖s.test a b‖ ≤ 4 := by
  have h (n : ℕ) : ‖s.dual n (s.path a - s.path b)‖ ≤ 2 :=
    norm_av_le _ _ (by norm_num) fun i _ => (s.dualContract i _).trans (s.pair_bound a b)
  exact (norm_sub_le _ _).trans (by linarith [h a, h b])

theorem shifted (n m : ℕ) (y : H) (hy : ‖y‖ ≤ 2) :
    ‖s.action n (s.dual m y) - av m (fun j => s.lower y j n)‖ ≤
      4 * n * (m : ℝ)⁻¹ :=
  av_reduce s.A (fun k => s.D k y)
    (fun i j => (s.contract i _).trans ((s.dualContract j _).trans hy)) n m

theorem test_dual (a b m : ℕ) (y : H) (hy : ‖y‖ ≤ 2) :
    |inner ℝ (s.test a b) (s.dual m y)| ≤
      2 * (m : ℝ)⁻¹ * (∑ j ∈ range m, ‖s.lower y j a - s.lower y j b‖) +
      (8 * a + 8 * b) * (m : ℝ)⁻¹ := by
  let P := fun n => s.action n (s.dual m y)
  let R := fun n => av m (fun j => s.lower y j n)
  have he : ‖P a - P b‖ ≤ ‖P a - R a‖ + ‖R a - R b‖ + ‖P b - R b‖ := by
    rw [norm_sub_rev (P b)]
    exact (norm_sub_le_norm_sub_add_norm_sub (P a) (R b) (P b)).trans
      (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub (P a) (R a) (R b)) _)
  have hr : ‖R a - R b‖ ≤ (m : ℝ)⁻¹ *
      ∑ j ∈ range m, ‖s.lower y j a - s.lower y j b‖ := by
    dsimp [R]
    rw [av_sub]
    exact norm_av _ _
  rw [s.test_eq]
  refine (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right (s.pair_bound a b) (norm_nonneg _)).trans ?_)
  have ha : ‖P a - R a‖ ≤ 4 * a * (m : ℝ)⁻¹ := s.shifted a m y hy
  have hb : ‖P b - R b‖ ≤ 4 * b * (m : ℝ)⁻¹ := s.shifted b m y hy
  change 2 * ‖P a - P b‖ ≤ _
  linarith

end System
end MO82608

namespace MO82608
open Filter Finset
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem twoWeights (n : ℕ) : (∑ _i : Fin n, 2 * (n : ℝ)⁻¹) ≤ 2 := by
  by_cases hn : n = 0
  · simp [hn]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by field_simp)

theorem pairError (u v : ℕ → ℕ) (hu : ∀ n, n ≤ u n) (hv : ∀ n, n ≤ v n)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ → ℕ, ∀ n m, K n ≤ m →
      (8 * (u n : ℝ) + 8 * (v n : ℝ)) * ((u m : ℝ)⁻¹ + (v m : ℝ)⁻¹) ≤ ε := by
  have ht (w : ℕ → ℕ) (hw : ∀ n, n ≤ w n) :
      Tendsto (fun m => (w m : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono hw tendsto_id)).inv_tendsto_atTop
  have he (n : ℕ) := ((ht u hu).add (ht v hv)).const_mul (8 * (u n : ℝ) + 8 * (v n : ℝ))
  simp only [add_zero, mul_zero] at he
  choose K hK using fun n => eventually_atTop.1 ((he n).eventually (ge_mem_nhds hε))
  exact ⟨K, hK⟩

theorem operatorReduced {ι : Type} (s : ι → System H) (T : Set (ℕ → H))
    (hl : ∀ i a b j, (s i).lower ((s i).path a - (s i).path b) j ∈ T)
    (u v : ℕ → ℕ) (hu : ∀ n, n ≤ u n) (hv : ∀ n, n ≤ v n) :
    Reduced (fun i n => (s i).test (u n) (v n)) T u v 4 := by
  intro ε hε
  obtain ⟨K, hK⟩ := pairError u v hu hv ε hε
  refine ⟨K, fun i m => ?_⟩
  let y := (s i).path (u m) - (s i).path (v m)
  let c := fun (k : ℕ) (_ : Fin k) => 2 * (k : ℝ)⁻¹
  let A := fun (k : ℕ) (j : Fin k) => (s i).lower y j
  refine ⟨u m + v m, Fin.append (c (u m)) (c (v m)), Fin.append (A (u m)) (A (v m)),
    fun n => (8 * (u n : ℝ) + 8 * (v n : ℝ)) * ((u m : ℝ)⁻¹ + (v m : ℝ)⁻¹),
    ?_, ?_, ?_, fun n => hK n m, fun n => ?_⟩
  · intro j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · rw [Fin.append_left]; dsimp [c]; positivity
    · rw [Fin.append_right]; dsimp [c]; positivity
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, c]
    linarith [twoWeights (u m), twoWeights (v m)]
  · intro j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · rw [Fin.append_left]; exact hl i _ _ _
    · rw [Fin.append_right]; exact hl i _ _ _
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, c, A, ← mul_sum]
    have aux (k : ℕ) := (s i).test_dual (u n) (v n) k y ((s i).pair_bound _ _)
    simp only [sum_range] at aux
    change inner ℝ _ ((s i).dual (u m) y - (s i).dual (v m) y) ≤ _
    rw [inner_sub_right]
    linarith [(abs_le.mp (aux (u m))).2, (abs_le.mp (aux (v m))).1]

theorem operatorStep {S T : Set (ℕ → H)} (hs : Stable T)
    (h : ∀ f ∈ S, ∃ s : System H, f = s.path ∧
      ∀ a b j, s.lower (s.path a - s.path b) j ∈ T) : Stable S := by
  choose s he hl using fun i : S => h i.val i.property
  apply stableStep hs
  intro u v hu hv
  refine ⟨fun i n => (s i).test (u n) (v n), fun i => (s i).x, 4, 4, by norm_num,
    fun i => (s i).bound, fun i _ => (s i).test_bound _ _, fun i n => ?_,
    operatorReduced s T hl u v hu hv⟩
  rw [he i, System.test_self]

end MO82608

namespace MO82608
open OMA.S_mo_82608 Filter MeasureTheory
open scoped Topology

section Recursion
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A depth bound is uniform in both late cutoffs and in the shift.
The factor two normalizes the difference of the two input averages. -/
def Depth : ℕ → (ℕ → H) → Prop
  | 0, f => ∀ n ≥ 1, f n = f 1
  | d+1, f => ∃ s : System H, f = s.path ∧ ∀ a b j, ∃ g : ℕ → H,
      Depth d g ∧ s.lower (s.path a - s.path b) j = fun n => (2 : ℝ) • g n

theorem stableDouble {T : Set (ℕ → H)} (h : Stable T) :
    Stable {f | ∃ g ∈ T, f = fun n => (2 : ℝ) • g n} := by
  intro u v hu hv ε he N
  obtain ⟨w, hw, hh⟩ := h u v hu hv (ε/2) (by positivity) N
  refine ⟨w, hw, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  have hd (a : Sample) (z : ℕ → ℝ) : a.avg (fun n => 2 * z n) = 2 * a.avg z := by
    induction a with
    | point n => rfl
    | mix a b ia ib =>
      rw [Sample.avg_mix, Sample.avg_mix, ia, ib]
      ring
  simp only [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  rw [hd]
  linarith [hh g hg]

theorem stableDepth (d : ℕ) : Stable {f : ℕ → H | Depth d f} := by
  induction d with
  | zero =>
    apply Stable.eventually_constant
    exact ⟨1, fun f hf => by simpa only [Set.mem_ofPred_eq, Depth] using hf⟩
  | succ d ih =>
    apply operatorStep (stableDouble ih)
    intro f hf
    simpa only [Set.mem_ofPred_eq, Depth] using hf

theorem depthLimit [CompleteSpace H] {f : ℕ → H} {d : ℕ} (h : Depth d f) :
    ∃ L, Tendsto f atTop (𝓝 L) :=
  (stableDepth d).converges (A := f) h
end Recursion

def NilpotentDepth : Prop :=
  ∀ {X G : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    [Group G] [Group.IsNilpotent G] [MulAction G X]
    (mp : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {l d : ℕ} (T : Fin d → Fin l → G) (p : Fin d → Fin l → ℤ → ℤ)
    (_hp : ∀ j i, IsIntValuedPoly (p j i)) (f : Fin d → Lp ℂ ⊤ μ),
    ∃ c : ℂ, ∃ k : ℕ, ∃ g : ℕ → Lp ℂ 2 μ, Depth k g ∧
      mean (fun n => orbit mp f (fun j => polyWord (T j) (p j) n)) = fun n => c • g n

theorem walshOfDepth (hd : NilpotentDepth) : Walsh := by
  intro X G _ μ _ _ _ _ mp l d T p hp f
  obtain ⟨c, k, g, hg, he⟩ := hd μ mp T p hp f
  obtain ⟨L, hL⟩ := depthLimit hg
  rw [he]
  exact ⟨c • L, hL.const_smul c⟩

theorem reductionToDepth (hd : NilpotentDepth) : type_of% @OMA.S_mo_82608.main :=
  virtualReduction (walshOfDepth hd)

end MO82608

namespace MO82608
open OMA.S_mo_82608 Filter MeasureTheory Finset
open scoped Topology

/-- Finite order of each individual generator suffices here, even if the
subgroup generated by the whole family is infinite. -/
theorem torsionGenerators {X G : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] [Group G] [MulAction G X]
    (mp : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {l d : ℕ} (T : Fin l → G) (ht : ∀ i, IsOfFinOrder (T i))
    (p : Fin d → Fin l → ℤ → ℤ) (hp : ∀ j i, IsIntValuedPoly (p j i))
    (f : Fin d → Lp ℂ ⊤ μ) :
    ∃ L : Lp ℂ 2 μ,
      Tendsto (fun N : ℕ => eLpNorm (fun x : X => ergodicAverage T p f N x - L x) 2 μ)
        atTop (𝓝 0) := by
  let m := ∏ i, orderOf (T i)
  have hm : 0 < m := prod_pos fun i _ => (ht i).orderOf_pos
  have hpow (i : Fin l) : T i ^ m = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (dvd_prod_of_mem (fun a => orderOf (T a)) (mem_univ i))
  obtain ⟨Q, hQ, h⟩ := commonPeriod (fun z : Fin d × Fin l => p z.1 z.2)
    (fun z => hp z.1 z.2) hm
  let a := fun k : ℕ => orbit mp f (fun j => polyWord T (p j) ((1 + k : ℕ) : ℤ))
  have ha (r k : ℕ) : a (Q * k + r) = a r := by
    have hk : ((1 + (Q * k + r) : ℕ) : ℤ) = Q * (k : ℤ) + ((1 + r : ℕ) : ℤ) := by
      simp only [Nat.cast_add, Nat.cast_mul]
      ring
    apply congrArg (orbit mp f)
    funext j
    unfold polyWord
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext i
    obtain ⟨q, _, he⟩ := h ((1 + r : ℕ) : ℤ) (j, i)
    rw [hk, he, zpow_add, zpow_mul, zpow_natCast, hpow, one_zpow, mul_one]
  have hh (r : ℕ) : ∃ L, Tendsto (mean (fun k => a (Q * k + r))) atTop (𝓝 L) := by
    refine ⟨a r, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [mean, ha, sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0), one_smul]
  obtain ⟨L, hL⟩ := interleave a hQ hh
  refine ⟨L, ?_⟩
  rw [tendsto_iff_enorm_sub_tendsto_zero] at hL
  refine hL.congr fun n => ?_
  rw [Lp.enorm_def]
  apply eLpNorm_congr_ae
  refine (Lp.coeFn_sub _ _).trans ?_
  filter_upwards [representMean mp T p f n] with x hx
  exact congrArg (· - L x) hx

end MO82608

namespace MO82608
open Subgroup
open scoped commutatorElement

variable {G : Type} [Group G]

theorem rotateLe (A B C K : Subgroup G) [K.Normal]
    (h : ⁅⁅B,C⁆,A⁆ ≤ K) (i : ⁅⁅C,A⁆,B⁆ ≤ K) : ⁅⁅A,B⁆,C⁆ ≤ K := by
  have e (S : Subgroup G) : S ≤ K ↔ S.map (QuotientGroup.mk' K) = ⊥ := by
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  rw [e, map_commutator, map_commutator] at h i ⊢
  exact commutator_commutator_eq_bot_of_rotate h i

abbrev central (G : Type) [Group G] := (⊤ : Subgroup G).lowerCentralSeries

theorem centralBracket (a b : ℕ) :
    ⁅central G a, central G b⁆ ≤ central G (a+b+1) := by
  induction a generalizing b with
  | zero =>
    rw [commutator_comm, zero_add]
    exact le_rfl
  | succ a ih =>
    change ⁅⁅central G a, ⊤⁆, central G b⁆ ≤ _
    apply rotateLe
    · rw [commutator_comm ⊤, commutator_comm _ (central G a), Nat.succ_add]
      exact ih (b+1)
    · rw [commutator_comm (central G b), Nat.succ_add]
      exact commutator_mono (ih b) le_rfl

def shift (j : ℤ) : (ℤ → G) →* (ℤ → G) where
  toFun f n := f (n+j)
  map_one' := rfl
  map_mul' _ _ := rfl

def diff (j : ℤ) (f : ℤ → G) := shift j f * f⁻¹

variable {s m k a b : ℕ} {f g : ℤ → G}

def testLevel (s : ℕ) : ℕ → ℕ → (ℤ → G) → Prop
  | 0, k, f => ∀ n, f n ∈ central G (k/s)
  | m+1, k, f => testLevel s m k f ∧ ∀ j, testLevel s m (k+1) (diff j f)

theorem weakenLevel (h : a ≤ b) (hf : testLevel s m b f) : testLevel s m a f := by
  induction m generalizing a b f with
  | zero =>
    exact fun n => Subgroup.lowerCentralSeries_antitone _ (Nat.div_le_div_right h) (hf n)
  | succ m ih => exact ⟨ih h hf.1, fun j => ih (Nat.succ_le_succ h) (hf.2 j)⟩

structure LevelLaws (G : Type) [Group G] (s m : ℕ) : Prop where
  unit : ∀ k, testLevel s m k (1 : ℤ → G)
  mul : ∀ {k} {f g : ℤ → G}, testLevel s m k f → testLevel s m k g → testLevel s m k (f*g)
  inv : ∀ {k} {f : ℤ → G}, testLevel s m k f → testLevel s m k f⁻¹
  br : ∀ {a b} {f g : ℤ → G}, testLevel s m a f → testLevel s m b g →
    testLevel s m (a+b) ⁅f,g⁆

theorem LevelLaws.conjugate (L : LevelLaws G s m)
    (hf : testLevel s m a f) (hg : testLevel s m b g) :
    testLevel s m b (f*g*f⁻¹) := by
  rw [show f*g*f⁻¹ = ⁅f,g⁆*g by simp [commutatorElement_def]]
  exact L.mul (weakenLevel (by omega : b ≤ a+b) (L.br hf hg)) hg

theorem diff_br (j : ℤ) (f g : ℤ → G) :
    diff j ⁅f,g⁆ = ⁅shift j f, diff j g⁆ * ⁅diff j g * diff j f, ⁅f,g⁆⁆ *
      (⁅f,g⁆ * (diff j g * ⁅diff j f,g⁆ * (diff j g)⁻¹) * ⁅f,g⁆⁻¹) := by
  simp only [diff, commutatorElement_def, map_mul, map_inv]
  group

theorem levelLaws (G : Type) [Group G] (hs : 0 < s) (m : ℕ) : LevelLaws G s m := by
  induction m with
  | zero =>
    refine ⟨fun k n => (central G (k/s)).one_mem, fun {k f g} hf hg n =>
      (central G (k/s)).mul_mem (hf n) (hg n), fun {k f} hf n =>
      (central G (k/s)).inv_mem (hf n), ?_⟩
    intro a b f g hf hg n
    have h : (a+b)/s ≤ a/s+b/s+1 := by
      apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul hs]
      have ha := (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self (a/s))
      have hb := (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self (b/s))
      simp only [Nat.succ_mul, Nat.add_mul] at *
      omega
    exact Subgroup.lowerCentralSeries_antitone _ h (centralBracket _ _
      (commutator_mem_commutator (hf n) (hg n)))
  | succ m L =>
    constructor
    · intro k
      exact ⟨L.unit k, fun j => by simpa [diff] using L.unit (k+1)⟩
    · intro k f g hf hg
      refine ⟨L.mul hf.1 hg.1, fun j => ?_⟩
      rw [show diff j (f*g) = diff j f * (f * diff j g * f⁻¹) by
        simp only [diff, map_mul]; group]
      exact L.mul (hf.2 j) (L.conjugate hf.1 (hg.2 j))
    · intro k f hf
      refine ⟨L.inv hf.1, fun j => ?_⟩
      rw [show diff j f⁻¹ = f⁻¹ * (diff j f)⁻¹ * (f⁻¹)⁻¹ by
        simp only [diff, map_inv]; group]
      exact L.conjugate (L.inv hf.1) (L.inv (hf.2 j))
    · intro a b f g hf hg
      have z := L.br hf.1 hg.1
      refine ⟨z, fun j => ?_⟩
      have u := hf.2 j
      have v := hg.2 j
      have t : testLevel s m a (shift j f) := by
        simpa [diff] using L.mul (weakenLevel (Nat.le_succ a) u) hf.1
      have w := L.mul (weakenLevel (by omega : 1 ≤ b+1) v)
        (weakenLevel (by omega : 1 ≤ a+1) u)
      rw [diff_br]
      have tv := L.br t v
      rw [← Nat.add_assoc] at tv
      exact L.mul (L.mul tv (weakenLevel (by omega : a+b+1 ≤ 1+(a+b)) (L.br w z)))
        (L.conjugate z (L.conjugate v
          (weakenLevel (by omega : a+b+1 ≤ a+1+b) (L.br u hg.1))))

def layer (G : Type) [Group G] (hs : 0 < s) (k : ℕ) : Subgroup (ℤ → G) where
  carrier := {f | ∀ m, testLevel s m k f}
  one_mem' m := (levelLaws G hs m).unit k
  mul_mem' hf hg m := (levelLaws G hs m).mul (hf m) (hg m)
  inv_mem' hf m := (levelLaws G hs m).inv (hf m)

theorem layerDown (hs : 0 < s) (h : a ≤ b) : layer G hs b ≤ layer G hs a :=
  fun _ hf m => weakenLevel h (hf m)

theorem layerDiff {hs : 0 < s} (hf : f ∈ layer G hs k) (j : ℤ) :
    diff j f ∈ layer G hs (k+1) := fun m => (hf (m+1)).2 j

theorem layerEnd {hs : 0 < s} (hc : central G k = ⊥) (hf : f ∈ layer G hs (k*s)) :
    f = 1 := by
  funext n
  have h : f n ∈ central G (k*s/s) := hf 0 n
  rwa [Nat.mul_div_cancel _ hs, hc, mem_bot] at h

end MO82608

namespace MO82608
open Polynomial OMA.S_mo_82608 Finset

variable {G : Type} [Group G] {s k : ℕ}

theorem powerTest (_hs : 0 < s) (g : G) (m : ℕ) (p : ℤ → ℤ) (q : ℚ[X])
    (hq : ∀ n : ℤ, q.eval (n : ℚ) = (p n : ℚ))
    (hk : q ≠ 0 → k + q.natDegree < s) :
    testLevel s m k (fun n => g ^ p n) := by
  induction m generalizing k p q with
  | zero =>
    intro n
    by_cases h : q = 0
    · have hh := hq n
      simp [h] at hh
      have hz : p n = 0 := by exact_mod_cast hh.symm
      simp [hz]
    · have ht : k < s := (Nat.le_add_right _ _).trans_lt (hk h)
      rw [Nat.div_eq_of_lt ht]
      exact Subgroup.mem_top _
  | succ m ih =>
    refine ⟨ih p q hq hk, fun j => ?_⟩
    have e : diff j (fun n => g ^ p n) = fun n => g ^ (p (n+j) - p n) := by
      funext n
      exact (zpow_sub g _ _).symm
    rw [e]
    apply ih (fun n => p (n+j) - p n) (taylor (j : ℚ) q - q)
    · intro n
      simp only [eval_sub, taylor_eval, ← Int.cast_add, hq, Int.cast_sub]
    · intro hn
      have h : q ≠ 0 := by intro he; simp [he] at hn
      have hd := degree_sub_lt_right (degree_taylor q (j : ℚ)) h (leadingCoeff_taylor _ _)
      have lt := natDegree_lt_natDegree hn hd
      have := hk h
      omega

theorem wordLayer {l d : ℕ} (T : Fin d → Fin l → G) (p : Fin d → Fin l → ℤ → ℤ)
    (hp : ∀ j i, IsIntValuedPoly (p j i)) :
    ∃ s : ℕ, ∃ hs : 0 < s, ∀ j, polyWord (T j) (p j) ∈ layer G hs 0 := by
  choose q hq using hp
  let deg := fun i : Fin d × Fin l => (q i.1 i.2).natDegree
  let s := univ.sup deg + 1
  have hs : 0 < s := Nat.succ_pos _
  refine ⟨s, hs, fun j => ?_⟩
  let v := fun i n => T j i ^ p j i n
  have e : polyWord (T j) (p j) = (List.ofFn v).prod := by
    funext n
    let ev : (ℤ → G) →* G := { toFun := fun f => f n, map_mul' := fun _ _ => rfl,
                                map_one' := rfl }
    change _ = ev (List.ofFn v).prod
    rw [map_list_prod, List.map_ofFn]
    rfl
  rw [e]
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  intro m
  apply powerTest hs _ m _ (q j i) (hq j i)
  intro _
  rw [zero_add]
  exact Nat.lt_succ_of_le (le_sup (f := deg) (mem_univ (j,i)))

end MO82608

namespace MO82608
open Finset
variable {G : Type} [Group G] {s : ℕ} {hs : 0 < s} {k : ℕ}
  {x y z p : ℤ → G}

def Near (hs : 0 < s) (k : ℕ) (x y : ℤ → G) := x*y⁻¹ ∈ layer G hs k

theorem nearSelf (hs : 0 < s) (k : ℕ) (x : ℤ → G) : Near hs k x x := by
  simp [Near]

theorem Near.symm (h : Near hs k x y) : Near hs k y x := by
  simpa [Near] using (layer G hs k).inv_mem h

theorem Near.trans (h : Near hs k x y) (i : Near hs k y z) : Near hs k x z := by
  simpa [Near, mul_assoc] using (layer G hs k).mul_mem h i

def move (g : ℤ → G) (j : ℕ) (h : ℤ → G) := shift j (h*g⁻¹) * g

theorem Near.move (h : Near hs k x y) (j : ℕ) :
    Near hs (k+1) (MO82608.move y j x) x := by
  simpa only [Near, MO82608.move, diff, mul_inv_rev, inv_inv, mul_assoc] using
    layerDiff (hs := hs) (k := k) (f := x*y⁻¹) h j

variable [DecidableEq (ℤ → G)] {W U : Finset (ℤ → G)} {d e : ℕ}

def nextWords (W : Finset (ℤ → G)) (g : ℤ → G) (j : ℕ) :=
  W.erase g ∪ (W.erase g).image (move g j)

theorem nextSize (W : Finset (ℤ → G)) (g : ℤ → G) (j : ℕ) :
    (nextWords W g j).card ≤ W.card * 2 :=
  (card_union_le _ _).trans (by
    rw [mul_two]
    exact Nat.add_le_add card_erase_le (card_image_le.trans card_erase_le))

theorem nextAll {g : ℤ → G} {j : ℕ} {P : (ℤ → G) → Prop}
    (h : ∀ x ∈ W, x ≠ g → P x ∧ P (move g j x)) :
    ∀ x ∈ nextWords W g j, P x := by
  intro x hx
  rcases mem_union.mp hx with hx | hx
  · exact (h x (mem_erase.mp hx).2 (mem_erase.mp hx).1).1
  · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact (h y (mem_erase.mp hy).2 (mem_erase.mp hy).1).2

def Game (p : ℤ → G) : ℕ → Finset (ℤ → G) → Prop
  | 0, W => ∀ x ∈ W, x = p
  | d+1, W => (∀ x ∈ W, x = p) ∨
      ∃ g ∈ W, g ≠ p ∧ ∀ j, Game p d (nextWords W g j)

theorem gameMono (h : Game p d W) (le : d ≤ e) : Game p e W := by
  induction e generalizing d W with
  | zero => simpa [Nat.eq_zero_of_le_zero le] using h
  | succ e ih =>
    cases d with
    | zero => exact Or.inl h
    | succ d =>
      rcases h with h | ⟨g,hg,ne,t⟩
      · exact Or.inl h
      exact Or.inr ⟨g,hg,ne,fun j => ih (t j) (by omega)⟩

theorem nextFilter (R : (ℤ → G) → Prop) [DecidablePred R] {g : ℤ → G} (j : ℕ)
    (h : ∀ x ∈ W, R (move g j x) ↔ R x) :
    (nextWords W g j).filter R = nextWords (W.filter R) g j := by
  ext x
  simp only [mem_filter, nextWords, mem_union, mem_erase, mem_image]
  constructor
  · rintro ⟨hx | ⟨y, ⟨ne, hy⟩, rfl⟩, hr⟩
    · exact Or.inl ⟨hx.1,hx.2,hr⟩
    · exact Or.inr ⟨y,⟨ne, hy,(h y hy).mp hr⟩,rfl⟩
  · rintro (⟨ne,hx,hr⟩ | ⟨y,⟨ne,hy,hr⟩,rfl⟩)
    · exact ⟨Or.inl ⟨ne,hx⟩,hr⟩
    · exact ⟨Or.inr ⟨y,⟨ne,hy⟩,rfl⟩,(h y hy).mpr hr⟩

/-- Play a smaller game within a single class, then remove its last word.
All other classes keep their labels throughout the play. -/
theorem liftGame (R Q : (ℤ → G) → Prop) [DecidablePred R]
    (hp : ¬ R p)
    (step : ∀ x g, Q x → Q g → ∀ j, Q (move g j x) ∧ (R (move g j x) ↔ R x))
    {c : ℤ → G} (small : Game c d (W.filter R)) (hw : ∀ x ∈ W, Q x)
    (finish : ∀ V : Finset (ℤ → G), V.card ≤ W.card * 2^(d+1) →
      (∀ x ∈ V, Q x ∧ ¬ R x) → Game p e V) :
    Game p (e+1+d) W := by
  induction d generalizing W
  all_goals
    have done (h : ∀ x ∈ W.filter R, x = c) : Game p (e+1) W := by
      by_cases he : ∃ g ∈ W, R g
      · obtain ⟨g,hg,hr⟩ := he
        refine Or.inr ⟨g,hg,fun eq => hp (eq ▸ hr),fun j => finish _ ?_ ?_⟩
        · apply (nextSize W g j).trans
          exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
        apply nextAll
        intro x hx ne
        have hn : ¬ R x := fun r => ne ((h x (mem_filter.mpr ⟨hx,r⟩)).trans
          (h g (mem_filter.mpr ⟨hg,hr⟩)).symm)
        have ht := step x g (hw x hx) (hw g hg) j
        exact ⟨⟨hw x hx,hn⟩,ht.1,fun r => hn (ht.2.mp r)⟩
      · apply gameMono (d := e) _ (by omega)
        exact finish W (Nat.le_mul_of_pos_right _ (by positivity))
          (fun x hx => ⟨hw x hx,fun hr => he ⟨x,hx,hr⟩⟩)
  · exact done small
  · rename_i d ih
    rcases small with h | ⟨g,hg,_,t⟩
    · exact gameMono (done h) (by omega)
    obtain ⟨hg,hr⟩ := mem_filter.mp hg
    refine Or.inr ⟨g,hg,fun eq => hp (eq ▸ hr),fun j => ih ?_ ?_ ?_⟩
    · rw [nextFilter R j (fun x hx => (step x g (hw x hx) (hw g hg) j).2)]
      exact t j
    · exact nextAll fun x hx _ => ⟨hw x hx,(step x g (hw x hx) (hw g hg) j).1⟩
    · intro V hv
      apply finish V
      refine hv.trans ((Nat.mul_le_mul_right _ (nextSize W g j)).trans ?_)
      rw [Nat.mul_assoc, ← pow_succ']

end MO82608

namespace MO82608
open Finset OMA.S_mo_82608
variable {G : Type} [Group G] [DecidableEq (ℤ → G)] {s : ℕ} {hs : 0 < s} {k : ℕ}

def UniformPlay (G : Type) [Group G] [DecidableEq (ℤ → G)] (hs : 0 < s) (k : ℕ) :=
  ∀ n : ℕ, ∃ d : ℕ, ∀ (p : ℤ → G) (W : Finset (ℤ → G)), W.card ≤ n →
    (∀ x ∈ W, Near hs k x p) → Game p d W

def Covered (hs : 0 < s) (k : ℕ) (p : ℤ → G) (C : Finset (ℤ → G)) (x : ℤ → G) :=
  Near hs k x p ∧ (Near hs (k+1) x p ∨ ∃ c ∈ C, Near hs (k+1) x c)

theorem coverPlay (up : UniformPlay G hs (k+1)) (r n : ℕ) :
    ∃ d : ℕ, ∀ (p : ℤ → G) (C W : Finset (ℤ → G)), C.card ≤ r → W.card ≤ n →
      (∀ x ∈ W, Covered hs k p C x) → Game p d W := by
  classical
  induction r generalizing n with
  | zero =>
    obtain ⟨d,hd⟩ := up n
    refine ⟨d,fun p C W hc hw h => hd p W hw fun x hx => ?_⟩
    have e : C = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
    simpa [e] using (h x hx).2
  | succ r ih =>
    obtain ⟨d,hd⟩ := up n
    obtain ⟨e,he⟩ := ih (n * 2^(d+1))
    refine ⟨e+1+d,fun p C W hc hw h => ?_⟩
    by_cases hC : C = ∅
    · apply gameMono (d := e) _ (by omega)
      exact he p C W (by simp [hC]) (hw.trans (Nat.le_mul_of_pos_right _ (by positivity))) h
    obtain ⟨c,hc'⟩ := nonempty_iff_ne_empty.mpr hC
    have size : (C.erase c).card ≤ r := by rw [card_erase_of_mem hc']; omega
    by_cases hp : Near hs (k+1) p c
    · apply gameMono (d := e) _ (by omega)
      apply he p (C.erase c) W size (hw.trans (Nat.le_mul_of_pos_right _ (by positivity)))
      intro x hx
      refine ⟨(h x hx).1, ?_⟩
      rcases (h x hx).2 with ht | ⟨z,hz,ht⟩
      · exact Or.inl ht
      by_cases eq : z = c
      · subst z; exact Or.inl (ht.trans hp.symm)
      exact Or.inr ⟨z,mem_erase.mpr ⟨eq,hz⟩,ht⟩
    let R := fun x => Near hs (k+1) x c
    have small := hd c (W.filter R) ((card_filter_le _ _).trans hw)
      (fun _ hx => (mem_filter.mp hx).2)
    refine liftGame R (Covered hs k p C) hp ?_ small h ?_
    · intro x g hx hg j
      have t := (hx.1.trans hg.1.symm).move j
      have t' : Near hs k (move g j x) x := layerDown hs (Nat.le_succ k) t
      refine ⟨⟨t'.trans hx.1,?_⟩,fun a => t.symm.trans a, fun a => t.trans a⟩
      rcases hx.2 with a | ⟨z,hz,a⟩
      · exact Or.inl (t.trans a)
      exact Or.inr ⟨z,hz,t.trans a⟩
    · intro V hv hV
      apply he p (C.erase c) V size (hv.trans (Nat.mul_le_mul_right _ hw))
      intro x hx
      obtain ⟨⟨ha,hb⟩,hn⟩ := hV x hx
      refine ⟨ha,?_⟩
      rcases hb with a | ⟨z,hz,a⟩
      · exact Or.inl a
      exact Or.inr ⟨z,mem_erase.mpr ⟨fun eq => hn (show Near hs (k+1) x c from eq ▸ a),hz⟩,a⟩

theorem uniformPlay (hs : 0 < s) (r : ℕ) (h : ∀ x : ℤ → G, x ∈ layer G hs (k+r) → x = 1) :
    UniformPlay G hs k := by
  induction r generalizing k with
  | zero =>
    intro n
    refine ⟨0,fun p W _ hw x hx => ?_⟩
    exact mul_inv_eq_one.mp (h _ (hw x hx))
  | succ r ih =>
    rw [← Nat.add_assoc, Nat.add_right_comm] at h
    have up := ih (k := k+1) h
    intro n
    obtain ⟨d,hd⟩ := coverPlay up n n
    exact ⟨d,fun p W hw hW => hd p W W hw hw fun x hx =>
      ⟨hW x hx,Or.inr ⟨x,hx,nearSelf _ _ _⟩⟩⟩

theorem wordGame [Group.IsNilpotent G] {l d : ℕ} (T : Fin d → Fin l → G)
    (p : Fin d → Fin l → ℤ → ℤ) (hp : ∀ j i, IsIntValuedPoly (p j i)) :
    ∃ k, Game (1 : ℤ → G) k (insert 1 (univ.image (fun j => polyWord (T j) (p j)))) := by
  obtain ⟨s,hs,h⟩ := wordLayer T p hp
  obtain ⟨r,hr⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp (inferInstance : Group.IsNilpotent G)
  have up : UniformPlay G hs 0 := uniformPlay hs (r*s) (by
    rw [zero_add]
    exact fun _ hx => layerEnd hr hx)
  let W := insert (1 : ℤ → G) (univ.image (fun j => polyWord (T j) (p j)))
  obtain ⟨k,hk⟩ := up W.card
  refine ⟨k,hk 1 W le_rfl fun x hx => ?_⟩
  rcases mem_insert.mp hx with rfl | hx
  · exact nearSelf _ _ _
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  simpa [Near] using h j

end MO82608

namespace MO82608
open MeasureTheory Filter Finset
open scoped ComplexConjugate

variable {X G : Type} [MeasurableSpace X] {μ : Measure X}

structure Good (μ : Measure X) (f : X → ℂ) : Prop where
  meas : AEStronglyMeasurable f μ
  bound : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1

namespace Good
variable {f g : X → ℂ}

theorem unit : Good μ (fun _ => 1) :=
  ⟨aestronglyMeasurable_const, Eventually.of_forall (fun _ => by simp)⟩

theorem mul (h : Good μ f) (i : Good μ g) : Good μ (fun x => f x * g x) := by
  refine ⟨h.meas.mul i.meas, ?_⟩
  filter_upwards [h.bound,i.bound] with x hx ix
  rw [norm_mul]
  exact mul_le_one₀ hx (norm_nonneg _) ix

theorem bar (h : Good μ f) : Good μ (fun x => conj (f x)) := by
  refine ⟨h.meas.star, ?_⟩
  simpa using h.bound

theorem pull (h : Good μ f) {a : X → X} (ha : MeasurePreserving a μ μ) :
    Good μ (fun x => f (a x)) :=
  ⟨h.meas.comp_quasiMeasurePreserving ha.quasiMeasurePreserving,
   ha.quasiMeasurePreserving.ae h.bound⟩

theorem product {ι : Type} (S : Finset ι) (u : ι → X → ℂ) (h : ∀ i, Good μ (u i)) :
    Good μ (fun x => ∏ i ∈ S, u i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (unit (μ := μ))
  | @insert i S hi ih => simpa only [prod_insert hi] using (h i).mul ih

theorem timesMem (h : Good μ f) (x : Lp ℂ 2 μ) :
    MemLp (fun t => f t * x t) 2 μ := by
  refine (Lp.memLp x).of_le (h.meas.mul (Lp.aestronglyMeasurable x)) ?_
  filter_upwards [h.bound] with t ht
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) ht

noncomputable def times (h : Good μ f) : Lp ℂ 2 μ →ₗ[ℝ] Lp ℂ 2 μ where
  toFun x := (h.timesMem x).toLp _
  map_add' x y := by
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans ((EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm))
    filter_upwards [Lp.coeFn_add x y, MemLp.coeFn_toLp (h.timesMem x),
      MemLp.coeFn_toLp (h.timesMem y)] with t ht hx hy
    simp only [Pi.add_apply, ht, hx, hy, mul_add]
  map_smul' c x := by
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm)
    filter_upwards [Lp.coeFn_smul c x, MemLp.coeFn_toLp (h.timesMem x)] with t ht hx
    simp only [Pi.smul_apply, ht, hx, mul_smul_comm]

theorem timesAE (h : Good μ f) (x : Lp ℂ 2 μ) :
    ⇑(h.times x) =ᵐ[μ] fun t => f t * x t := MemLp.coeFn_toLp (h.timesMem x)

theorem contract (h : Good μ f) (x : Lp ℂ 2 μ) : ‖h.times x‖ ≤ ‖x‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [h.bound,h.timesAE x] with t ht he
  rw [he,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) ht

theorem adj (h : Good μ f) (x y : Lp ℂ 2 μ) :
    inner ℝ (h.bar.times y) x = inner ℝ y (h.times x) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.timesAE x,h.bar.timesAE y] with t hx hy
  simp only [hx,hy,Complex.inner,map_mul,starRingEnd_self_apply]
  rw [← mul_assoc, mul_comm (x t)]

variable [IsProbabilityMeasure μ]

theorem mem (h : Good μ f) : MemLp f 2 μ := by
  apply (memLp_const (μ := μ) (p := 2) (1 : ℂ)).of_le h.meas
  simpa using h.bound

noncomputable def vec (h : Good μ f) := h.mem.toLp f

theorem vecAE (h : Good μ f) : ⇑h.vec =ᵐ[μ] f := MemLp.coeFn_toLp _

theorem vecNorm (h : Good μ f) : ‖h.vec‖ ≤ 1 := by
  have e : measureUnivNNReal μ = 1 := by simp [measureUnivNNReal]
  have b : ∀ᵐ t ∂μ, ‖h.vec t‖ ≤ 1 := by
    filter_upwards [h.vecAE,h.bound] with t ht hb
    rwa [ht]
  simpa [e] using Lp.norm_le_of_ae_bound zero_le_one b

end Good

variable [Group G] [MulAction G X]
  (mp : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)

noncomputable def pullIso (g : G) : Lp ℂ 2 μ →ₗᵢ[ℝ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (mp g)

theorem pullAE (g : G) (x : Lp ℂ 2 μ) :
    ⇑(pullIso mp g x) =ᵐ[μ] fun t => x (g • t) :=
  Lp.coeFn_compMeasurePreserving x (mp g)

theorem pullCancel (g : G) (x : Lp ℂ 2 μ) :
    pullIso mp g (pullIso mp g⁻¹ x) = x := by
  apply Lp.ext
  refine (pullAE mp _ _).trans ?_
  filter_upwards [(mp g).quasiMeasurePreserving.ae_eq_comp (pullAE mp g⁻¹ x)] with t ht
  simpa using ht

noncomputable def systemOf [IsProbabilityMeasure μ] (g : ℤ → G)
    {f : X → ℂ} (h : Good μ f) {w : ℕ → X → ℂ} (hw : ∀ i, Good μ (w i)) :
    System (Lp ℂ 2 μ) where
  A i := (hw i).times.comp (pullIso mp (g i)).toLinearMap
  D i := (pullIso mp (g i)⁻¹).toLinearMap.comp (hw i).bar.times
  adj i x y := by
    change inner ℝ (pullIso mp (g i)⁻¹ ((hw i).bar.times y)) x =
      inner ℝ y ((hw i).times (pullIso mp (g i) x))
    rw [← (pullIso mp (g i)).inner_map_map, pullCancel, Good.adj]
  contract i x := ((hw i).contract (pullIso mp (g i) x)).trans (le_of_eq (LinearIsometry.norm_map _ _))
  dualContract i y := (le_of_eq ((pullIso mp (g i)⁻¹).norm_map _)).trans ((hw i).bar.contract y)
  x := h.vec
  bound := h.vecNorm

end MO82608

namespace MO82608
open MeasureTheory Finset Filter
open scoped ComplexConjugate
variable {X G : Type} [MeasurableSpace X] {μ : Measure X}
  [Group G] [MulAction G X]

def factors (W : Finset (ℤ → G)) (F : (ℤ → G) → X → ℂ) (i : ℕ) (t : X) :=
  ∏ h ∈ W, F h (h i • t)

theorem factorsGood (mp : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (W : Finset (ℤ → G)) {F : (ℤ → G) → X → ℂ} (hf : ∀ h, Good μ (F h)) (i : ℕ) :
    Good μ (factors W F i) :=
  Good.product W (fun h x => F h (h i • x)) (fun h => (hf h).pull (mp _))

def Packed (μ : Measure X) (W : Finset (ℤ → G)) (u : ℕ → X → ℂ) :=
  ∃ F : (ℤ → G) → X → ℂ, (∀ h, Good μ (F h)) ∧ ∀ i t, factors W F i t = u i t

variable {W : Finset (ℤ → G)}

theorem Packed.mul {u v : ℕ → X → ℂ} (hu : Packed μ W u) (hv : Packed μ W v) :
    Packed μ W (fun i t => u i t * v i t) := by
  obtain ⟨F,hF,e⟩ := hu
  obtain ⟨B,hB,a⟩ := hv
  refine ⟨fun h t => F h t * B h t,fun h => (hF h).mul (hB h), fun i t => ?_⟩
  change _ = u i t * v i t
  rw [← e,← a]
  exact prod_mul_distrib

theorem pack {ι : Type} (S : Finset ι) (w : ι → ℤ → G) (f : ι → X → ℂ)
    (hw : ∀ h ∈ S, w h ∈ W) (hf : ∀ h, Good μ (f h)) :
    Packed μ W (fun i t => ∏ h ∈ S, f h (w h i • t)) := by
  classical
  refine ⟨fun g t => ∏ h ∈ S with w h = g, f h t,
    fun g => Good.product _ f hf, fun i t => ?_⟩
  refine Eq.trans ?_ (prod_fiberwise_of_maps_to hw (fun h => f h (w h i • t)))
  apply prod_congr rfl
  intro g _
  exact prod_congr rfl fun h hh => by rw [(mem_filter.mp hh).2]

section
variable [DecidableEq (ℤ → G)] {g : ℤ → G}

theorem packLower {F : (ℤ → G) → X → ℂ} (hf : ∀ h, Good μ (F h))
    (one : (1 : ℤ → G) ∈ W) (ne : g ≠ 1) (j : ℕ) {y : X → ℂ} (hy : Good μ y) :
    Packed μ (nextWords W g j) (fun i t =>
      factors (W.erase g) F i t *
        (conj (factors (W.erase g) F (i+j) ((g ↑(i+j))⁻¹ • g i • t)) *
          y ((g ↑(i+j))⁻¹ • g i • t))) := by
  let S := W.erase g
  have hm : ∀ h ∈ S, move g j h ∈ nextWords W g j :=
    fun _ hh => mem_union_right _ (mem_image_of_mem _ hh)
  have a : Packed μ (nextWords W g j) (factors S F) :=
    pack S id F (fun _ hh => mem_union_left _ hh) hf
  have b := pack S (move g j) (fun h x => conj (F h x)) hm (fun h => (hf h).bar)
  have c := pack ({()} : Finset Unit) (fun _ => move g j 1) (fun _ => y)
    (fun _ _ => hm _ (mem_erase.mpr ⟨ne.symm,one⟩)) (fun _ => hy)
  have eq (h : ℤ → G) (i : ℕ) (t : X) :
      move g j h i • t = h ↑(i+j) • (g ↑(i+j))⁻¹ • g i • t := by
    change (h (↑i + ↑j) * (g (↑i + ↑j))⁻¹ * g i) • t = _
    simp only [Nat.cast_add,mul_smul]
  apply a.mul
  have bc := b.mul c
  simpa only [prod_singleton,eq,Pi.one_apply,one_smul,factors,map_prod,S] using bc

end

section
variable [IsProbabilityMeasure μ] (mp : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
  {f : X → ℂ} (hf : Good μ f) {w : ℕ → X → ℂ} (hw : ∀ i, Good μ (w i))

theorem systemAE (g : ℤ → G) (i : ℕ) :
    ⇑((systemOf mp g hf hw).A i (systemOf mp g hf hw).x) =ᵐ[μ]
      fun t => w i t * f (g i • t) := by
  refine ((hw i).timesAE (pullIso mp (g i) hf.vec)).trans ?_
  filter_upwards [pullAE mp (g i) hf.vec,
    (mp (g i)).quasiMeasurePreserving.ae_eq_comp hf.vecAE] with t ht he
  simp only [Function.comp_apply] at he
  rw [ht,he]

theorem lowerAE (g : ℤ → G) (y : Lp ℂ 2 μ) (i j : ℕ) :
    ⇑((systemOf mp g hf hw).A i ((systemOf mp g hf hw).D (i+j) y)) =ᵐ[μ]
      fun t => w i t * (conj (w (i+j) ((g ↑(i+j))⁻¹ • g i • t)) *
        y ((g ↑(i+j))⁻¹ • g i • t)) := by
  let z := (hw (i+j)).bar.times y
  let u := pullIso mp (g ↑(i+j))⁻¹ z
  have h : ⇑u =ᵐ[μ] fun x => conj (w (i+j) ((g ↑(i+j))⁻¹ • x)) *
      y ((g ↑(i+j))⁻¹ • x) :=
    (pullAE mp _ z).trans ((mp _).quasiMeasurePreserving.ae_eq_comp
      ((hw (i+j)).bar.timesAE y))
  refine ((hw i).timesAE (pullIso mp (g i) u)).trans ?_
  filter_upwards [pullAE mp (g i) u, (mp (g i)).quasiMeasurePreserving.ae_eq_comp h] with t ht he
  simp only [Function.comp_apply] at he
  rw [ht,he]

end

theorem goodAv (a : ℕ → Lp ℂ 2 μ) (ha : ∀ i, Good μ ⇑(a i)) (n : ℕ) :
    Good μ ⇑(av n a) := by
  refine ⟨Lp.aestronglyMeasurable _,?_⟩
  filter_upwards [ae_all_iff.mpr (fun i => (ha i).bound), Lp.coeFn_finsetSum (range n) a,
    Lp.coeFn_smul (n : ℝ)⁻¹ (∑ i ∈ range n, a i)] with t ht hs he
  unfold av
  rw [he,Pi.smul_apply,hs,Finset.sum_apply]
  exact norm_av_le n (fun i => a i t) zero_le_one (fun i _ => ht i)

theorem goodHalf {x y : Lp ℂ 2 μ} (hx : Good μ ⇑x) (hy : Good μ ⇑y) :
    Good μ ⇑((2 : ℝ)⁻¹ • (x-y)) := by
  refine ⟨Lp.aestronglyMeasurable _,?_⟩
  filter_upwards [hx.bound,hy.bound,Lp.coeFn_smul (2 : ℝ)⁻¹ (x-y),
    Lp.coeFn_sub x y] with t ht hu he hs
  rw [he,Pi.smul_apply,hs,Pi.sub_apply,norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ)⁻¹)]
  linarith [norm_sub_le (x t) (y t)]

end MO82608

namespace MO82608
open MeasureTheory Filter Finset

section Padding
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem lowerHalf (s : System H) (y : H) (j : ℕ) :
    s.lower y j = fun n => (2 : ℝ) • s.lower ((2 : ℝ)⁻¹ • y) j n := by
  funext n
  simp only [System.lower,av,map_smul,← smul_sum]
  rw [smul_comm (2 : ℝ), smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem flatDepth (d : ℕ) (x : H) (hx : ‖x‖ ≤ 1) :
    Depth d (fun n => av n (fun _ => x)) := by
  induction d generalizing x with
  | zero =>
    intro n hn
    have ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp [av, ← Nat.cast_smul_eq_nsmul ℝ, ne]
  | succ d ih =>
    let s : System H := ⟨fun _ => LinearMap.id,fun _ => LinearMap.id,fun _ _ _ => rfl,
      fun _ _ => le_rfl,fun _ _ => le_rfl,x,hx⟩
    refine ⟨s,rfl,fun a b j => ⟨_,?_,lowerHalf s (s.path a - s.path b) j⟩⟩
    apply ih ((2:ℝ)⁻¹ • (s.path a - s.path b))
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ)⁻¹)]
    linarith [s.pair_bound a b]
end Padding

variable {X G : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [Group G] [MulAction G X] [DecidableEq (ℤ → G)]
  (mp : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
  {W : Finset (ℤ → G)} {F : (ℤ → G) → X → ℂ} {a : ℕ → Lp ℂ 2 μ}

omit [IsProbabilityMeasure μ] in
theorem repGood {v : Lp ℂ 2 μ} {f : X → ℂ} (hf : Good μ f) (he : ⇑v =ᵐ[μ] f) :
    Good μ ⇑v := by
  refine ⟨Lp.aestronglyMeasurable _,?_⟩
  filter_upwards [he,hf.bound] with x hx hb
  rwa [hx]

omit [DecidableEq (ℤ → G)] in
include mp in
theorem baseGame (d : ℕ) (endW : ∀ x ∈ W, x = 1)
    (hf : ∀ h, Good μ (F h)) (ha : ∀ i, ⇑(a i) =ᵐ[μ] factors W F i) :
    Depth d (fun n => av n a) := by
  have e : a = fun _ => (factorsGood mp W hf 0).vec := by
    funext i
    apply Lp.ext
    refine (ha i).trans (EventuallyEq.trans ?_ (factorsGood mp W hf 0).vecAE.symm)
    exact Eventually.of_forall fun x => prod_congr rfl fun g hg => by rw [endW g hg]; rfl
  rw [e]
  exact flatDepth _ _ (Good.vecNorm _)

include mp in
theorem gameDepth {d : ℕ} (play : Game 1 d W) (one : (1 : ℤ → G) ∈ W)
    (hf : ∀ h, Good μ (F h)) (ha : ∀ i, ⇑(a i) =ᵐ[μ] factors W F i) :
    Depth d (fun n => av n a) := by
  induction d generalizing W F a with
  | zero => exact baseGame mp _ play hf ha
  | succ d ih =>
    rcases play with doneW | ⟨g,hg,ne,steps⟩
    · exact baseGame mp _ doneW hf ha
    let hw := factorsGood mp (W.erase g) hf
    let s := systemOf mp g (hf g) hw
    have e : a = fun i => s.A i s.x := by
      funext i
      apply Lp.ext
      refine (ha i).trans (EventuallyEq.trans ?_ (systemAE mp (hf g) hw g i).symm)
      exact Eventually.of_forall fun t => (prod_erase_mul W (fun h => F h (h i • t)) hg).symm
    have bnd (n : ℕ) : Good μ ⇑(s.path n) := by
      have h := goodAv a (fun i => repGood (factorsGood mp W hf i) (ha i)) n
      rw [e] at h
      exact h
    rw [e]
    refine ⟨s,rfl,fun u v j => ⟨_,?_,lowerHalf s (s.path u - s.path v) j⟩⟩
    let y := (2:ℝ)⁻¹ • (s.path u - s.path v)
    obtain ⟨B,hB,he⟩ := packLower hf one ne j (goodHalf (bnd u) (bnd v))
    have ho : (1 : ℤ → G) ∈ nextWords W g j :=
      mem_union_left _ (mem_erase.mpr ⟨ne.symm,one⟩)
    apply ih (W := nextWords W g j) (a := fun i => s.A i (s.D (i+j) y)) (steps j) ho hB
    intro i
    refine (lowerAE mp (hf g) hw g y i j).trans ?_
    exact Eventually.of_forall fun t => (he i t).symm

end MO82608

namespace MO82608
open OMA.S_mo_82608 MeasureTheory Filter Finset

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem scaleInput (f : Lp ℂ ⊤ μ) :
    ∃ c : ℂ, ∃ u : X → ℂ, Good μ u ∧ ∀ x, f x = c * u x := by
  let B := max 1 (lpNorm f ⊤ μ)
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  refine ⟨B,fun x => (B : ℂ)⁻¹ * f x,⟨?_,?_⟩,fun x => (mul_inv_cancel_left₀ hc _).symm⟩
  · exact aestronglyMeasurable_const.mul (Lp.aestronglyMeasurable f)
  · filter_upwards [ae_le_lpNorm_exponent_top (Lp.memLp f)] with x hx
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hB.le,inv_mul_le_iff₀ hB,mul_one]
    exact hx.trans (le_max_right _ _)

theorem scaleAv (a : ℕ → Lp ℂ 2 μ) (c : ℂ) :
    mean (fun i => c • a i) = fun n => c • av n a := by
  funext n
  rw [mean, av, ← smul_sum, smul_comm]
  have he : (n : ℂ)⁻¹ = (((n : ℝ)⁻¹ : ℝ) : ℂ) := by rw [Complex.ofReal_inv, Complex.ofReal_natCast]
  have compat (r : ℝ) (x : Lp ℂ 2 μ) : (r : ℂ) • x = r • x := by
    apply Lp.ext
    refine (Lp.coeFn_smul (r : ℂ) x).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul r x).symm)
    exact Eventually.of_forall fun t => Complex.coe_smul r (x t)
  rw [he, compat]

theorem nilpotentDepthProof : NilpotentDepth := by
  classical
  intro X G _ μ _ _ _ _ mp l d T p hp f
  choose c u hu he using fun j => scaleInput (f j)
  let w := fun j => polyWord (T j) (p j)
  let W := insert (1 : ℤ → G) (univ.image w)
  obtain ⟨k,hk⟩ := wordGame T p hp
  have hw : ∀ j ∈ univ, w j ∈ W :=
    fun j hj => mem_insert_of_mem (mem_image_of_mem w hj)
  obtain ⟨F,hF,hprod⟩ := pack univ w u hw hu
  let hv := factorsGood mp W hF
  let a := fun i => (hv i).vec
  let C := ∏ j, c j
  have ha : (fun i : ℕ => orbit mp f (fun j => w j i)) = fun i => C • a i := by
    funext i
    apply Lp.ext
    refine (orbit_ae mp f _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul C (a i)).symm)
    filter_upwards [(hv i).vecAE] with t ht
    change (∏ j, f j (w j i • t)) = C • (hv i).vec t
    rw [ht, hprod, smul_eq_mul]
    simp only [he, prod_mul_distrib, C]
  refine ⟨C,k,fun n => av n a,gameDepth mp hk (mem_insert_self _ _) hF
    (fun i => (hv i).vecAE),?_⟩
  exact (congrArg mean ha).trans (scaleAv a C)

end MO82608

theorem OMA.solution : type_of% @OMA.S_mo_82608.main :=
  MO82608.reductionToDepth MO82608.nilpotentDepthProof
