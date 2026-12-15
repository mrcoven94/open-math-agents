import OMAStatements.S_mo_366237
noncomputable section
open Filter Set Real MeasureTheory ProbabilityTheory
open scoped Topology ComplexConjugate
namespace OMA.S_mo_366237.PassOne
def arg (u:ℝ):ℂ:=1/4+Complex.I*(u:ℂ)/2
def speed (u:ℝ):ℝ:=((Complex.digamma (arg u)).re - log π)/2
theorem arg_pos (u:ℝ):0<(arg u).re:=by
 norm_num [arg,Complex.div_re,Complex.normSq_apply]
theorem gamma_analytic {z:ℂ} (hz:0<z.re):AnalyticAt ℂ Complex.Gamma z:=by
 have hd:DifferentiableOn ℂ Complex.Gamma {w:ℂ | 0<w.re}:=by
   intro w hw
   apply DifferentiableAt.differentiableWithinAt
   apply Complex.differentiableAt_Gamma
   intro m he
   change 0<w.re at hw
   rw [he,Complex.neg_re,Complex.natCast_re] at hw
   exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg m))) hw
 exact hd.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz)
theorem speed_cont:Continuous speed:=by
 have hd:Continuous fun u=> Complex.digamma (arg u):=by
   apply continuous_iff_continuousAt.2
   intro u
   have hg:=gamma_analytic (arg_pos u)
   have hc:ContinuousAt Complex.digamma (arg u):=
     hg.deriv.continuousAt.div hg.continuousAt (Complex.Gamma_ne_zero_of_re_pos (arg_pos u))
   exact hc.comp (show ContinuousAt arg u by unfold arg; fun_prop)
 unfold speed
 exact ((Complex.continuous_re.comp hd).sub continuous_const).div_const _
theorem theta_deriv (u:ℝ):HasDerivAt theta (speed u) u:=
 intervalIntegral.integral_hasDerivAt_right (speed_cont.intervalIntegrable 0 u)
   (speed_cont.stronglyMeasurableAtFilter _ _) speed_cont.continuousAt
theorem theta_cont:Continuous theta:=
 continuous_iff_continuousAt.2 fun u=> (theta_deriv u).continuousAt
theorem theta_slope {a b:ℝ} (h:a<b) :
   ∃ c∈Ioo a b,speed c*(b-a)=theta b - theta a:=by
 obtain ⟨c,hc,he⟩:=exists_hasDerivAt_eq_slope theta speed h theta_cont.continuousOn
   (fun x _=> theta_deriv x)
 exact ⟨c,hc,(eq_div_iff (sub_ne_zero.mpr h.ne')).mp he⟩
theorem theta_mono {A:ℝ} (h:∀ t≥A,1≤ speed t):StrictMonoOn theta (Ici A):=by
 intro a ha b _ hab
 obtain ⟨c,hc,he⟩:=theta_slope hab
 have hp:=h c (le_trans ha hc.1.le)
 nlinarith
theorem theta_top {A:ℝ} (h:∀ t≥A,1≤ speed t):Tendsto theta atTop atTop:=by
 apply tendsto_atTop.2
 intro x
 filter_upwards [eventually_gt_atTop A,eventually_ge_atTop (A+x - theta A)] with t ht hx
 obtain ⟨c,hc,he⟩:=theta_slope ht
 have hp:=h c hc.1.le
 nlinarith
theorem phase_spec {A:ℝ} (hA:0≤A) (h:∀ t≥A,1≤ speed t)
   {r:ℝ} (hr:theta A≤π*r) :
   A≤phasePoint r∧theta (phasePoint r)=π*r:=by
 obtain ⟨b,hb,hb'⟩:=((eventually_ge_atTop A).and
   ((theta_top h).eventually (eventually_ge_atTop (π*r)))).exists
 obtain ⟨t,ht,he⟩:=intermediate_value_Icc hb theta_cont.continuousOn
   (show π*r∈Icc (theta A) (theta b) from ⟨hr,hb'⟩)
 have hp:phasePoint r=t:=by
   apply IsGreatest.csSup_eq
   refine ⟨⟨hA.trans ht.1,he⟩,?_⟩
   intro u hu
   by_contra! htu
   exact (theta_mono h ht.1 (ht.1.trans htu.le) htu).ne (he.trans hu.2.symm)
 rw [hp]
 exact ⟨ht.1,he⟩
theorem phase_top (hs:Tendsto speed atTop atTop):Tendsto phasePoint atTop atTop:=by
 obtain ⟨A,h⟩:=eventually_atTop.1 (hs.eventually (eventually_ge_atTop 1))
 refine tendsto_atTop.2 fun x=> ?_
 let B:=max A (max 0 x)
 filter_upwards [eventually_ge_atTop (theta B/π)] with r hr
 have hh:∀ t≥B,1≤ speed t:=fun t ht=> h t ((le_max_left _ _).trans ht)
 exact le_trans (show x≤B by unfold B; grind)
   (phase_spec (by unfold B; grind) hh ((div_le_iff₀' pi_pos).mp hr)).1
theorem phase_spacing {A:ℝ} (hA:0≤A) (h:∀ t≥A,1≤ speed t)
   {r s:ℝ} (hr:theta A≤π*r) (hrs:r<s) :
   phasePoint r<phasePoint s ∧
   ∃ c∈Ioo (phasePoint r) (phasePoint s),
     phasePoint s - phasePoint r=π*(s-r)/speed c:=by
 have hlt:=mul_lt_mul_of_pos_left hrs pi_pos
 obtain ⟨ha,he⟩:=phase_spec hA h hr
 obtain ⟨hb,hf⟩:=phase_spec hA h (hr.trans hlt.le)
 have hp:phasePoint r<phasePoint s:=by
   by_contra! he'
   have:=(theta_mono h).monotoneOn hb ha he'
   linarith
 obtain ⟨c,hc,hd⟩:=theta_slope hp
 refine ⟨hp,c,hc,(eq_div_iff (show speed c≠0 by
   linarith [h c (ha.trans hc.1.le)])).2 ?_⟩
 rw [mul_comm,hd,he,hf]
 ring
def strip (T:ℝ):Set ℂ:=
 {s∈riemannZetaZeros | 0<s.re∧s.re<1∧0<s.im∧s.im≤T}
theorem strip_mono:Monotone strip:=by
 rintro s t h z ⟨hz,a,b,c,d⟩
 exact ⟨hz,a,b,c,d.trans h⟩
theorem strip_finite (T:ℝ):(strip T).Finite:=by
 refine (isCompact_closedBall (0:ℂ) (1+T)).inter_riemannZetaZeros_finite.subset ?_
 rintro z ⟨hz,a,b,c,d⟩
 refine ⟨?_,hz⟩
 rw [Metric.mem_closedBall,dist_zero_right]
 refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
 rw [abs_of_pos a,abs_of_pos c]
 exact add_le_add b.le d
theorem count_sum (T:ℝ) :
   zeroCount T=∑ z∈(strip_finite T).toFinset,analyticOrderNatAt riemannZeta z:=
 finsum_mem_eq_finite_toFinset_sum _ (strip_finite T)
theorem count_mono:Monotone zeroCount:=by
 intro s t h
 rw [count_sum,count_sum]
 apply Finset.sum_le_sum_of_subset
 simpa using strip_mono h
theorem count_right (T:ℝ):∃ t > T,zeroCount t=zeroCount T:=by
 have h:∀ᶠ t in 𝓝[>] T,∀ z∈strip (T+1),T<z.im→t<z.im:=by
   rw [eventually_all_finite (strip_finite _)]
   intro z _
   by_cases hz:T<z.im
   · exact (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hz)).mono
       (fun _ ht _=> ht)
   · exact Eventually.of_forall fun _ h=> (hz h).elim
 obtain ⟨t,ht,ht',h'⟩:=((show ∀ᶠ t in 𝓝[>] T,T<t from self_mem_nhdsWithin).and
   ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show T<T+1 by linarith))).and h)).exists
 have he:strip t=strip T:=by
   refine Subset.antisymm ?_ (strip_mono (le_of_lt ht))
   intro z hz
   exact ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1,le_of_not_gt fun hgt=>
     (not_lt_of_ge hz.2.2.2.2) (h' z (strip_mono (le_of_lt ht') hz) hgt)⟩
 refine ⟨t,ht,?_⟩
 change (∑ᶠ z∈strip t,analyticOrderNatAt riemannZeta z) =
   ∑ᶠ z∈strip T,analyticOrderNatAt riemannZeta z
 rw [he]
theorem ordinate_le_iff {n:ℕ} {T:ℝ} (hT:0≤T)
   (hex:∃ t,0≤t∧n≤zeroCount t) :
   ordinate n≤T↔n≤zeroCount T:=by
 constructor
 · intro h
   by_contra hn
   obtain ⟨t,ht,he⟩:=count_right T
   suffices t≤ordinate n from (ht.not_ge (this.trans h))
   apply le_csInf hex
   intro u hu
   exact le_of_not_gt fun hut=> hn (hu.2.trans ((count_mono hut.le).trans_eq he))
 · intro h
   exact csInf_le ⟨0,fun _ hu=> hu.1⟩ ⟨hT,h⟩
def discrepancy (t:ℝ):ℝ:=(zeroCount t:ℝ) - theta t/π - 1
theorem event_iff {n:ℕ} {t d:ℝ} (ht:0≤t+d)
   (hex:∃ u,0≤u∧n≤zeroCount u) :
   ordinate n - t≤d ↔
     -discrepancy (t+d)≤theta (t+d)/π+1 - n:=by
 rw [sub_le_iff_le_add',ordinate_le_iff ht hex,←Nat.cast_le (α:=ℝ)]
 unfold discrepancy
 constructor <;> intro h <;> linarith
def cell (n:ℕ):Set ℝ:=Ioc ((n:ℝ) - 1) n
theorem cell_ceil {u:ℝ} {n:ℕ} (hu:0<u):u∈cell n↔⌈u⌉₊=n:=by
 constructor
 · rintro ⟨hl,hr⟩
   refine le_antisymm (Nat.ceil_le.mpr hr) (le_of_not_gt fun hn=> ?_)
   have hc:(⌈u⌉₊:ℝ)+1≤n:=by exact_mod_cast hn
   linarith [Nat.le_ceil u]
 · rintro rfl
   exact ⟨by linarith [Nat.ceil_lt_add_one hu.le],Nat.le_ceil u⟩
theorem cells_disjoint (s:Finset ℕ):(s:Set ℕ).PairwiseDisjoint cell:=by
 intro i _ j _ hij
 rw [Function.onFun,disjoint_left]
 rintro u ⟨a,b⟩ ⟨c,d⟩
 rcases lt_or_gt_of_ne hij with h | h
 · have:(i:ℝ)+1≤j:=by exact_mod_cast h
   linarith
 · have:(j:ℝ)+1≤ i:=by exact_mod_cast h
   linarith
theorem count_by_volume (N:ℕ) (P:ℕ→Prop) [DecidablePred P] :
   volume.real {u:ℝ | u∈Ioc 0 (N:ℝ)∧P ⌈u⌉₊} =
     ((Finset.Icc 1 N).filter P).card:=by
 let s:=(Finset.Icc 1 N).filter P
 have eq:{u:ℝ | u∈Ioc 0 (N:ℝ)∧P ⌈u⌉₊}=⋃ i∈s,cell i:=by
   ext u
   simp only [mem_ofPred_eq,mem_iUnion,s,Finset.mem_filter,Finset.mem_Icc]
   constructor
   · rintro ⟨⟨hu,hn⟩,hp⟩
     exact ⟨⌈u⌉₊,⟨⟨Nat.ceil_pos.mpr hu,Nat.ceil_le.mpr hn⟩,hp⟩,(cell_ceil hu).mpr rfl⟩
   · rintro ⟨i,⟨⟨hi,hn⟩,hp⟩,hc⟩
     have hi':(1:ℝ)≤ i:=by exact_mod_cast hi
     have hu:0<u:=by linarith [hc.1]
     rw [(cell_ceil hu).mp hc]
     exact ⟨⟨hu,hc.2.trans (by exact_mod_cast hn)⟩,hp⟩
 rw [eq,measureReal_biUnion_finset (cells_disjoint s) (fun _ _=> measurableSet_Ioc)
   (fun _ _=> by rw [cell,Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)]
 have one (n:ℕ):volume.real (cell n)=1:=by
   rw [cell,volume_real_Ioc,sub_sub_cancel,max_eq_left zero_le_one]
 simp [one,s]
section
def Phi (x:ℝ):=cdf (gaussianReal 0 1) x
theorem phi_cont (x:ℝ):ContinuousAt Phi x:=by
 let μ:=gaussianReal 0 1
 have:NullSingletonClass μ:=nullSingletonClass_gaussianReal one_ne_zero
 have h:=(cdf μ).measure_singleton x
 rw [measure_cdf,measure_singleton,eq_comm,ENNReal.ofReal_eq_zero,sub_nonpos] at h
 have hl:=(cdf μ).mono.tendsto_leftLim x
 rw [le_antisymm ((cdf μ).mono.leftLim_le (le_refl x)) h] at hl
 exact continuousAt_iff_continuous_left_right.mpr
   ⟨continuousWithinAt_Iio_iff_Iic.mp hl,(cdf μ).right_continuous x⟩
theorem cdf_squeeze {a:ℕ→ℝ} {x:ℝ}
   (lower:∀ y<x,∃ b:ℕ→ℝ,Tendsto b atTop (𝓝 (Phi y))∧b≤ᶠ[atTop] a)
   (upper:∀ y > x,∃ b:ℕ→ℝ,Tendsto b atTop (𝓝 (Phi y))∧a≤ᶠ[atTop] b) :
   Tendsto a atTop (𝓝 (Phi x)):=by
 refine tendsto_order.2 ⟨?_,?_⟩
 · intro l hl
   obtain ⟨y,hy,h⟩:=((show ∀ᶠ y in 𝓝[<] x,y<x from self_mem_nhdsWithin).and
     ((phi_cont x).continuousWithinAt.tendsto.eventually (lt_mem_nhds hl))).exists
   obtain ⟨b,hb,he⟩:=lower y hy
   exact ((hb.eventually (lt_mem_nhds h)).and he).mono fun _ ht=> lt_of_lt_of_le ht.1 ht.2
 · intro u hu
   obtain ⟨y,hy,h⟩:=((show ∀ᶠ y in 𝓝[>] x,x<y from self_mem_nhdsWithin).and
     ((phi_cont x).continuousWithinAt.tendsto.eventually (gt_mem_nhds hu))).exists
   obtain ⟨b,hb,he⟩:=upper y hy
   exact (he.and (hb.eventually (gt_mem_nhds h))).mono fun _ ht=> lt_of_le_of_lt ht.1 ht.2
variable {Ω:Type*} [MeasurableSpace Ω] (μ:ℕ→Measure Ω)
 [∀ n,IsFiniteMeasure (μ n)]
def normalLimit (X:ℕ→Ω→ℝ):Prop:=
 ∀ x,Tendsto (fun n=> (μ n).real {t | X n t≤x}) atTop (𝓝 (Phi x))
theorem tail_compare (ν:Measure Ω) [IsFiniteMeasure ν] (X Y:Ω→ℝ) {a b:ℝ}
   (hab:a<b) :
   ν.real {t | X t≤a}≤ν.real {t | Y t≤b}+ν.real {t | (b-a)^2≤(X t-Y t)^2}:=by
 refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
 intro t ht
 change X t≤a at ht
 by_cases h:Y t≤b
 · exact Or.inl h
 · right
   change (b-a)^2≤(X t-Y t)^2
   rw [←neg_sq (X t - Y t)]
   exact pow_le_pow_left₀ (by linarith) (by linarith) _
theorem normalLimit_of_prob {X Y:ℕ→Ω→ℝ} (hx:normalLimit μ X)
   (hp:∀ ε:ℝ,0<ε →
     Tendsto (fun n=> (μ n).real {t | ε≤(X n t - Y n t)^2}) atTop (𝓝 0)) :
   normalLimit μ Y:=by
 intro x
 apply cdf_squeeze
 · intro y hy
   have h:=(hx y).sub (hp ((x-y)^2) (by exact sq_pos_of_pos (sub_pos.mpr hy)))
   rw [sub_zero] at h
   refine ⟨_,h,Eventually.of_forall fun n=> ?_⟩
   exact sub_le_iff_le_add.mpr (tail_compare (μ n) (X n) (Y n) hy)
 · intro y hy
   have h:=(hx y).add (hp ((y-x)^2) (by exact sq_pos_of_pos (sub_pos.mpr hy)))
   rw [add_zero] at h
   refine ⟨_,h,Eventually.of_forall fun n=> ?_⟩
   simpa only [sub_sq_comm (Y n _) (X n _)] using tail_compare (μ n) (Y n) (X n) hy
theorem normalLimit_of_L2 {X Y:ℕ→Ω→ℝ} (hx:normalLimit μ X)
   (hi:∀ᶠ n in atTop,Integrable (fun t=> (X n t - Y n t)^2) (μ n))
   (he:Tendsto (fun n=> ∫ t,(X n t - Y n t)^2 ∂μ n) atTop (𝓝 0)) :
   normalLimit μ Y:=by
 apply normalLimit_of_prob μ hx
 intro ε hε
 have h:=he.div_const ε
 rw [zero_div] at h
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
   (Eventually.of_forall fun _=> measureReal_nonneg) ?_
 filter_upwards [hi] with n hn
 rw [le_div_iff₀ hε,mul_comm]
 exact mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun t=> sq_nonneg _) hn ε
end
def TaylorCF (μ:Measure ℝ) (t:ℝ) (n:ℕ):=
 taylorWithinEval (charFun μ) n univ 0 t
def remainder (μ:Measure ℝ) (t:ℝ) (n:ℕ):=
 (∫ x:ℝ,x^(n+1) ∂μ)*t^(n+1)/n.factorial
theorem cf_bound {μ:Measure ℝ} [IsFiniteMeasure μ] (hi:∀ k:ℕ,MemLp id k μ)
   {t:ℝ} (ht:0<t) {n:ℕ} (hn:Even (n+1)) :
   dist (charFun μ t) (TaylorCF μ t n)≤remainder μ t n:=by
 have hd (m:ℕ):ContDiff ℝ m (charFun μ):=by
   simpa using contDiff_charFun' (n:=m) hi
 have he (m:ℕ) (x:ℝ) (hx:x∈Icc 0 t) :
     iteratedDerivWithin m (charFun μ) (Icc 0 t) x=iteratedDeriv m (charFun μ) x:=
   iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht) (hd m).contDiffAt hx
 have hc (x:ℝ) (hx:x∈Icc 0 t) :
     ‖iteratedDerivWithin (n+1) (charFun μ) (Icc 0 t) x‖≤∫ y:ℝ,y^(n+1) ∂μ:=by
   rw [he _ x hx,iteratedDeriv_charFun (hi _),norm_mul,norm_pow,Complex.norm_I,
     one_pow,one_mul]
   refine (norm_integral_le_integral_norm _).trans_eq ?_
   apply integral_congr_ae
   filter_upwards with y
   simp [norm_pow,Complex.norm_exp,hn.pow_abs]
 have h:=taylor_mean_remainder_bound ht.le (n:=n)
   (by simpa using (hd (n+1)).contDiffOn (s:=Icc 0 t)) (right_mem_Icc.mpr ht.le) hc
 have eq:taylorWithinEval (charFun μ) n (Icc 0 t) 0 t=TaylorCF μ t n:=by
   rw [TaylorCF,taylor_within_apply,taylor_within_apply]
   refine Finset.sum_congr rfl fun j _=> ?_
   rw [he _ 0 (left_mem_Icc.mpr ht.le),iteratedDerivWithin_univ]
 rwa [eq,sub_zero,←dist_eq_norm] at h
theorem gauss_remainder {t:ℝ} (ht:0<t) :
   Tendsto (remainder (gaussianReal 0 1) t) atTop (𝓝 0):=by
 let μ:=gaussianReal 0 1
 let F (n:ℕ) (x:ℝ):=(x*t)^(n+1)/(n.factorial:ℝ)
 have hb:Integrable (fun x:ℝ=> exp ((2*t)*|x|)) μ:=
   integrable_exp_mul_abs (X:=id) (integrable_exp_mul_gaussianReal _)
     (integrable_exp_mul_gaussianReal _)
 have h:=tendsto_integral_of_dominated_convergence (F:=F) (f:=fun _=> (0:ℝ)) _
   (fun _=> by unfold F; fun_prop) hb
 have h₁ (n:ℕ):∀ᵐ x ∂μ,‖F n x‖≤exp (2*t*|x|):=by
   filter_upwards with x
   have hp:0<(n.factorial:ℝ):=by positivity
   unfold F
   rw [Real.norm_eq_abs,abs_div,abs_of_pos hp,abs_pow,pow_succ,mul_div_right_comm]
   have hz:=abs_nonneg (x*t)
   refine (mul_le_mul (pow_div_factorial_le_exp _ hz n) (show |x*t|≤exp |x*t| by linarith [add_one_le_exp |x*t|]) hz
       (exp_pos _).le).trans ?_
   rw [←Real.exp_add,abs_mul,abs_of_pos ht]
   exact le_of_eq (congrArg Real.exp (by ring))
 have h₂:∀ᵐ x ∂μ,Tendsto (fun n=> F n x) atTop (𝓝 0):=by
   filter_upwards with x
   simpa [F,pow_succ,mul_div_right_comm] using
     (FloorSemiring.tendsto_pow_div_factorial_atTop (x*t)).mul_const (x*t)
 have hh:=h h₁ h₂
 rw [integral_zero] at hh
 apply hh.congr'
 filter_upwards with n
 unfold F remainder
 simp_rw [mul_pow,integral_div,integral_mul_const]
 rfl
def standard:ProbabilityMeasure ℝ:=⟨gaussianReal 0 1,inferInstance⟩
theorem weak_of_moments (μ:ℕ→ProbabilityMeasure ℝ)
   (hi:∀ i,∀ k:ℕ,MemLp id k (μ i:Measure ℝ))
   (h:∀ k:ℕ,Tendsto (fun i=> ∫ x:ℝ,x^k ∂(μ i:Measure ℝ)) atTop
     (𝓝 (∫ x:ℝ,x^k ∂gaussianReal 0 1))) :
   Tendsto μ atTop (𝓝 standard):=by
 have hg (k:ℕ):MemLp id k (gaussianReal 0 1):=memLp_id_gaussianReal' _ (by simp)
 have pos (t:ℝ) (ht:0<t):Tendsto (fun i=> charFun (μ i:Measure ℝ) t)
     atTop (𝓝 (charFun (gaussianReal 0 1) t)):=by
   apply Metric.tendsto_nhds.mpr
   intro ε hε
   obtain ⟨m,hm⟩:=eventually_atTop.mp ((gauss_remainder ht).eventually
     (gt_mem_nhds (show (0:ℝ)<ε/4 by positivity)))
   let n:=2*m+1
   have hn:Even (n+1):=⟨m+1,by unfold n; omega⟩
   have hsmall:=hm n (by unfold n; omega)
   have he:Tendsto (fun i=> remainder (μ i:Measure ℝ) t n) atTop
       (𝓝 (remainder (gaussianReal 0 1) t n)):=
     ((h (n+1)).mul_const _).div_const _
   have hc:Tendsto (fun i=> TaylorCF (μ i:Measure ℝ) t n) atTop
       (𝓝 (TaylorCF (gaussianReal 0 1) t n)):=by
     simp_rw [TaylorCF,taylorWithinEval_charFun_zero (hg n),
       taylorWithinEval_charFun_zero (hi _ n)]
     exact tendsto_finsetSum _ fun j _=> (h j).ofReal.const_mul _
   filter_upwards [he.eventually (gt_mem_nhds hsmall),
     Metric.tendsto_nhds.mp hc (ε/4) (by positivity)] with i hr hd
   refine lt_of_le_of_lt (dist_triangle4 _ (TaylorCF (μ i:Measure ℝ) t n)
     (TaylorCF (gaussianReal 0 1) t n) _) ?_
   rw [dist_comm (TaylorCF (gaussianReal 0 1) t n)]
   linarith [cf_bound (hi i) ht hn,cf_bound hg ht hn]
 apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
 intro t
 rcases lt_trichotomy t 0 with ht | ht | ht
 · have hc:=Complex.continuous_conj.continuousAt.tendsto.comp (pos (-t) (neg_pos.mpr ht))
   simpa [Function.comp_def,charFun_neg,standard] using hc
 · subst t
   simp [charFun_zero]
 · exact pos t ht
theorem cdf_of_moments (μ:ℕ→ProbabilityMeasure ℝ)
   (hi:∀ i,∀ k:ℕ,MemLp id k (μ i:Measure ℝ))
   (h:∀ k:ℕ,Tendsto (fun i=> ∫ x:ℝ,x^k ∂(μ i:Measure ℝ)) atTop
     (𝓝 (∫ x:ℝ,x^k ∂gaussianReal 0 1))) (x:ℝ) :
   Tendsto (fun i=> (μ i:Measure ℝ).real (Iic x)) atTop
     (𝓝 (cdf (gaussianReal 0 1) x)):=by
 have:NullSingletonClass (gaussianReal 0 1):=nullSingletonClass_gaussianReal one_ne_zero
 have hb:(standard:Measure ℝ) (frontier (Iic x))=0:=by
   rw [frontier_Iic]
   exact measure_singleton x (μ:=gaussianReal 0 1)
 have ht:=ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
   (weak_of_moments μ hi h) hb
 rw [cdf_eq_real]
 exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht
section
theorem log_gap_aux {m n:ℕ} (hm:0< m) (hmn:m<n) :
   1≤(n:ℝ)*(log n - log m):=by
 have hp:(0:ℝ)< m:=by exact_mod_cast hm
 have hq:(m:ℝ)+1≤n:=by exact_mod_cast hmn
 have hn:(0:ℝ)<n:=by linarith
 have h:=log_le_sub_one_of_pos (div_pos hp hn)
 rw [log_div hp.ne' hn.ne'] at h
 have hd:log m - log n+1≤(m:ℝ)/n:=by linarith
 have ht:=(le_div_iff₀ hn).mp hd
 nlinarith
theorem log_gap {m n X:ℕ} (hm:0< m) (hn:0<n)
   (hmx:m≤X) (hnx:n≤X) (hne:m≠n) :
   1≤(X:ℝ)*|log m - log n|:=by
 rcases lt_or_gt_of_ne hne with h | h
 · rw [abs_sub_comm]
   exact (log_gap_aux hm h).trans ((mul_le_mul_of_nonneg_left (le_abs_self _)
     (Nat.cast_nonneg n)).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hnx) (abs_nonneg _)))
 · exact (log_gap_aux hn h).trans ((mul_le_mul_of_nonneg_left (le_abs_self _)
     (Nat.cast_nonneg m)).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hmx) (abs_nonneg _)))
def wave (m n:ℕ) (t:ℝ):ℂ:=
 Complex.exp ((Complex.I*((log m - log n:ℝ):ℂ))*(t:ℂ))
theorem wave_integral {m n X:ℕ} (hm:0< m) (hn:0<n)
   (hmx:m≤X) (hnx:n≤X) (T:ℝ) :
   ‖(∫ t in T..2*T,wave m n t) - (if m=n then (T:ℂ) else 0)‖≤2*(X:ℝ):=by
 by_cases h:m=n
 · subst n
   simp [wave,intervalIntegral.integral_const,sub_eq_add_neg,two_mul]
 rw [if_neg h,sub_zero]
 let z:ℂ:=Complex.I*((log m - log n:ℝ):ℂ)
 have hg:1≤(X:ℝ)*‖z‖:=by
   simpa only [z,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] using log_gap hm hn hmx hnx h
 have hz:z≠0:=by
   intro he
   rw [he,norm_zero,mul_zero] at hg
   norm_num at hg
 have he (t:ℝ):‖Complex.exp (z*t)‖=1:=by
   rw [Complex.norm_exp]
   unfold z
   generalize log m - log n=x
   simp
 unfold wave
 rw [integral_exp_mul_complex hz,norm_div,div_le_iff₀ (norm_pos_iff.mpr hz)]
 refine (norm_sub_le _ _).trans ?_
 rw [he,he]
 nlinarith
variable {ι:Type*} [Fintype ι]
def poly (a b:ι→ℕ) (c:ι→ℂ) (t:ℝ):ℂ:=
 ∑ i,c i*wave (a i) (b i) t
def diag (a b:ι→ℕ) (c:ι→ℂ) (k:ℕ):ℂ:=
 ∑ w:Fin k→ι,if (∏ j,a (w j))=∏ j,b (w j) then ∏ j,c (w j) else 0
theorem wave_prod (a b:ι→ℕ) (ha:∀ i,0<a i) (hb:∀ i,0<b i) (t:ℝ) :
   (∏ i,wave (a i) (b i) t)=wave (∏ i,a i) (∏ i,b i) t:=by
 have h (f:ι→ℕ) (hf:∀ i,0<f i) :
     log (↑(∏ i,f i):ℝ)=∑ i,log (f i):=by
   rw [Nat.cast_prod,Real.log_prod (fun i _=> by exact_mod_cast (hf i).ne')]
 unfold wave
 rw [←Complex.exp_sum,h a ha,h b hb,←Finset.sum_sub_distrib,
   Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul]
theorem poly_pow (a b:ι→ℕ) (c:ι→ℂ) (ha:∀ i,0<a i) (hb:∀ i,0<b i)
   (k:ℕ) (t:ℝ) :
   poly a b c t^k=∑ w:Fin k→ι,(∏ j,c (w j)) *
     wave (∏ j,a (w j)) (∏ j,b (w j)) t:=by
 classical
 have h:=Fintype.prod_sum (κ:=fun _:Fin k=> ι)
   (fun _ i=> c i*wave (a i) (b i) t)
 rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
 rw [poly,h]
 refine Finset.sum_congr rfl fun w _=> ?_
 rw [Finset.prod_mul_distrib,wave_prod (fun j=> a (w j)) (fun j=> b (w j))
   (fun _=> ha _) (fun _=> hb _)]
theorem moment_error (a b:ι→ℕ) (c:ι→ℂ) (X:ℕ)
   (ha:∀ i,0<a i) (hb:∀ i,0<b i)
   (ha':∀ i,a i≤X) (hb':∀ i,b i≤X) (hc:∀ i,‖c i‖≤1)
   (k:ℕ) (T:ℝ) :
   ‖(∫ t in T..2*T,poly a b c t^k) - (T:ℂ)*diag a b c k‖ ≤
     (Fintype.card ι:ℝ)^k*(2*(X:ℝ)^k):=by
 classical
 simp_rw [poly_pow a b c ha hb k]
 rw [intervalIntegral.integral_finsetSum,diag,Finset.mul_sum,←Finset.sum_sub_distrib]
 · refine (norm_sum_le _ _).trans ?_
   have hp (f:ι→ℕ) (hf:∀ i,f i≤X) (w:Fin k→ι) :
       (∏ j,f (w j))≤X^k:=by
     simpa using (Finset.prod_le_prod' (s:=Finset.univ) (f:=fun j=> f (w j))
       (g:=fun _=> X) (fun _ _=> hf _))
   have H:(Fintype.card ι:ℝ)^k*(2*(X:ℝ)^k) =
       ∑ _w:Fin k→ι,(2*(X:ℝ)^k):=by simp
   rw [H]
   refine Finset.sum_le_sum fun w _=> ?_
   rw [intervalIntegral.integral_const_mul]
   have hw:=wave_integral (Finset.prod_pos (fun j _=> ha (w j)))
     (Finset.prod_pos (fun j _=> hb (w j))) (hp a ha' w) (hp b hb' w) T
   have hw':=mul_le_mul_of_nonneg_left hw (norm_nonneg (∏ j,c (w j)))
   rw [←norm_mul,mul_sub,mul_ite,mul_zero,Nat.cast_pow] at hw'
   rw [mul_ite,mul_zero,mul_comm (T:ℂ)]
   refine hw'.trans (mul_le_of_le_one_left (by positivity) ?_)
   rw [norm_prod]
   exact Finset.prod_le_one (fun _ _=> norm_nonneg _) (fun _ _=> hc _)
 · intro w _
   apply Continuous.intervalIntegrable
   unfold wave
   fun_prop
theorem prime_diagonal {l r:List ℕ} (hl:∀ p∈l,Nat.Prime p)
   (hr:∀ p∈r,Nat.Prime p):l.prod=r.prod↔l.Perm r:=by
 exact ⟨fun h=> (Nat.primeFactorsList_unique h hl).trans
   (Nat.primeFactorsList_unique rfl hr).symm,fun h=> h.prod_eq⟩
end
abbrev Signed (X:ℕ):=(Nat.primesLE X)×Bool
def num {X:ℕ} (i:Signed X):ℕ:=if i.2 then i.1.val else 1
def den {X:ℕ} (i:Signed X):ℕ:=if i.2 then 1 else i.1.val
def coeff {X:ℕ} (i:Signed X):ℂ:=
 (if i.2 then Complex.I else -Complex.I)/(2*(√(i.1.val:ℝ):ℂ))
def primeSum (X:ℕ) (t:ℝ):=∑ p∈Nat.primesLE X,-sin (t*log p)/√(p:ℝ)
theorem signed_bound {X:ℕ} (i:Signed X) :
   0<num i∧0<den i∧num i≤X∧den i≤X∧‖coeff i‖≤1:=by
 rcases i with ⟨⟨p,hp⟩,b⟩
 obtain ⟨hx,h⟩:=Nat.mem_primesLE.mp hp
 have h1:=h.one_lt
 have h2:1≤√(p:ℝ):=by
   exact Real.one_le_sqrt.mpr (by exact_mod_cast h1.le)
 have h3:1/(2*√(p:ℝ))≤1:=by
   rw [div_le_iff₀ (by linarith)]
   linarith
 cases b <;> simp [num,den,coeff,abs_of_nonneg (sqrt_nonneg _),h.pos,hx,h1.le.trans hx] <;>
   simpa using h3
theorem signed_sum (X:ℕ) (t:ℝ) :
   (primeSum X t:ℂ)=poly (@num X) den coeff t:=by
 rw [primeSum,Complex.ofReal_sum,←Finset.sum_attach,poly,Fintype.sum_prod_type]
 change (∑ p:Nat.primesLE X,((-sin (t*log p.val)/√(p.val:ℝ):ℝ):ℂ))=_
 refine Finset.sum_congr rfl fun p _=> ?_
 rw [Fintype.sum_bool,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_sin,Complex.sin]
 simp only [num,den,coeff,wave,Bool.false_eq_true,if_false,if_true,Nat.cast_one,
   log_one,sub_zero,zero_sub,Complex.ofReal_neg,Complex.ofReal_mul]
 have eq₁:(t:ℂ)*↑(log p.val)*Complex.I=Complex.I*↑(log p.val)*t:=by ring
 have eq₂:-((t:ℂ)*↑(log p.val))*Complex.I=Complex.I*-↑(log p.val)*t:=by ring
 rw [eq₁,eq₂]
 ring
theorem prime_moment_error (X k:ℕ) (T:ℝ) :
   ‖(∫ t in T..2*T,(primeSum X t:ℂ)^k) - (T:ℂ)*diag (@num X) den coeff k‖ ≤
     ((Nat.primesLE X).card*2:ℝ)^k*(2*(X:ℝ)^k):=by
 simp_rw [signed_sum]
 have h:=moment_error (@num X) den coeff X
   (fun i=> (signed_bound i).1) (fun i=> (signed_bound i).2.1)
   (fun i=> (signed_bound i).2.2.1) (fun i=> (signed_bound i).2.2.2.1)
   (fun i=> (signed_bound i).2.2.2.2) k T
 simpa [Signed] using h
theorem prime_length {ι:Type*} (s:Finset ι) (p:ι→ℕ) (hp:∀ i,Nat.Prime (p i)) :
   ArithmeticFunction.cardFactors (∏ i∈s,p i)=s.card:=by
 classical
 induction s using Finset.induction_on with
 | empty=> simp
 | @insert i s hi ih=>
   have hn:0<∏ j∈s,p j:=Finset.prod_pos (fun j _=> (hp j).pos)
   rw [Finset.prod_insert hi,ArithmeticFunction.cardFactors_mul (hp i).ne_zero hn.ne',
     ArithmeticFunction.cardFactors_apply_prime (hp i),ih,Finset.card_insert_of_notMem hi,
     Nat.add_comm]
theorem prime_diag_odd (X k:ℕ):diag (@num X) den coeff (2*k+1)=0:=by
 apply Finset.sum_eq_zero
 intro w _
 apply if_neg
 intro h
 have hp (j:Fin (2*k+1)):Nat.Prime (num (w j)*den (w j)):=by
   have h₁:=(Nat.mem_primesLE.mp (w j).1.property).2
   unfold num den
   split <;> simpa using h₁
 have hn:0<∏ j,den (w j):=Finset.prod_pos fun j _=> (signed_bound (w j)).2.1
 have he:=prime_length Finset.univ _ hp
 rw [Finset.prod_mul_distrib,h,ArithmeticFunction.cardFactors_mul hn.ne' hn.ne',
   Finset.card_univ,Fintype.card_fin] at he
 omega
theorem prime_odd_error (X k:ℕ) (T:ℝ) :
   ‖(∫ t in T..2*T,(primeSum X t:ℂ)^(2*k+1))‖ ≤
     ((Nat.primesLE X).card*2:ℝ)^(2*k+1)*(2*(X:ℝ)^(2*k+1)):=by
 simpa only [prime_diag_odd,mul_zero,sub_zero] using prime_moment_error X (2*k+1) T
section
def speedLaw:=Tendsto (fun t=> speed t/log t) atTop (𝓝 (1/2:ℝ))
def inverseLaw:=Tendsto (fun r=> log (phasePoint r)/log r) atTop (𝓝 (1:ℝ))
theorem speed_top (h:speedLaw):Tendsto speed atTop atTop:=by
 apply tendsto_atTop_mono' _ _ (tendsto_log_atTop.const_mul_atTop (show (0:ℝ)<1/4 by norm_num))
 filter_upwards [tendsto_log_atTop.eventually_gt_atTop 0,
   (show Tendsto _ _ _ from h).eventually (lt_mem_nhds (show (1:ℝ)/4<1/2 by norm_num))]
     with t ht he
 exact ((lt_div_iff₀ ht).mp he).le
theorem phase_eq (h:speedLaw):∀ᶠ r in atTop,theta (phasePoint r)=π*r:=by
 obtain ⟨A,hA⟩:=eventually_atTop.1 ((speed_top h).eventually_ge_atTop 1)
 filter_upwards [eventually_ge_atTop (theta (max 0 A)/π)] with r hr
 exact (phase_spec (le_max_left _ _) (fun t ht=> hA t ((le_max_right _ _).trans ht))
   ((div_le_iff₀' pi_pos).mp hr)).2
def Flog (t:ℝ):=t*log t
theorem flog_mono:MonotoneOn Flog (Ici 1):=by
 intro x hx y _ hxy
 exact mul_le_mul hxy (log_le_log (zero_lt_one.trans_le hx) hxy) (log_nonneg hx)
   (zero_le_one.trans (le_trans hx hxy))
theorem flog_slope {a b:ℝ} (ha:0<a) (h:a<b) :
   ∃ c∈Ioo a b,(log c+1)*(b-a)=Flog b - Flog a:=by
 have hd (x:ℝ) (hx:a≤x):HasDerivAt Flog (log x+1) x:=by
   have hx':=(ha.trans_le hx).ne'
   simpa [hx'] using! (hasDerivAt_id' x).mul ((hasDerivAt_id' x).log hx')
 obtain ⟨c,hc,he⟩:=exists_hasDerivAt_eq_slope Flog (fun x=> log x+1) h
   (fun x hx=> (hd x hx.1).continuousAt.continuousWithinAt)
   (fun x hx=> hd x hx.1.le)
 exact ⟨c,hc,(eq_div_iff (sub_ne_zero.mpr h.ne')).mp he⟩
variable {α:Type*} {l:Filter α} {a b N w:α→ℝ}
def regular (l:Filter α) (N a:α→ℝ):Prop:=
 Tendsto a l atTop∧Tendsto (fun i=> log (a i)/log (N i)) l (𝓝 1)
theorem regular.phase (ha:regular l N a) (hs:speedLaw) (hi:inverseLaw) :
   regular l N (fun i=> phasePoint (a i)):=by
 refine ⟨(phase_top (speed_top hs)).comp ha.1,?_⟩
 unfold inverseLaw at hi
 have h:=(hi.comp ha.1).mul ha.2
 rw [one_mul] at h
 apply h.congr'
 filter_upwards [(tendsto_log_atTop.comp ha.1).eventually_gt_atTop 0] with i he
 exact div_mul_div_cancel₀ he.ne'
theorem regular.between (hN:Tendsto N l atTop) (ha:regular l N a) (hb:regular l N b)
   {c:α→ℝ} (hc:∀ᶠ i in l,c i∈uIcc (a i) (b i)):regular l N c:=by
 refine ⟨tendsto_atTop_mono' l (hc.mono fun _ h=> h.1) (tendsto_atTop.2 fun t=> ((ha.1.eventually_ge_atTop t).and
   (hb.1.eventually_ge_atTop t)).mono fun _ h=> le_min h.1 h.2),?_⟩
 have h:=ha.2.min hb.2
 have k:=ha.2.max hb.2
 rw [min_self] at h
 rw [max_self] at k
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h k
 all_goals
   filter_upwards [hc,ha.1.eventually_gt_atTop 0,hb.1.eventually_gt_atTop 0,
     (tendsto_log_atTop.comp hN).eventually_gt_atTop 0] with i hi h₁ h₂ hn
   have hp:0<c i:=(lt_min h₁ h₂).trans_le hi.1
   rcases mem_uIcc.mp hi with h | h
   all_goals
     first
     | exact min_le_of_left_le (div_le_div_of_nonneg_right (log_le_log h₁ h.1) hn.le)
     | exact min_le_of_right_le (div_le_div_of_nonneg_right (log_le_log h₂ h.1) hn.le)
     | exact le_max_of_le_left (div_le_div_of_nonneg_right (log_le_log hp h.2) hn.le)
     | exact le_max_of_le_right (div_le_div_of_nonneg_right (log_le_log hp h.2) hn.le)
theorem mean_point (ha:Tendsto a l atTop) (hb:Tendsto b l atTop)
   (f d:ℝ→ℝ) (slope:∀ {x y:ℝ},0<x→x<y →
     ∃ c∈Ioo x y,d c*(y-x)=f y - f x) :
   ∃ c:α→ℝ,∀ᶠ i in l,c i∈uIcc (a i) (b i) ∧
     d (c i)*(b i - a i)=f (b i) - f (a i):=by
 have h (i:α):∃ c,0<a i→0<b i→c∈uIcc (a i) (b i) ∧
     d c*(b i - a i)=f (b i) - f (a i):=by
   by_cases hp:0<a i∧0<b i
   · rcases lt_trichotomy (a i) (b i) with hab | hab | hab
     · obtain ⟨c,hc,he⟩:=slope hp.1 hab
       exact ⟨c,fun _ _=> ⟨mem_uIcc.mpr (.inl ⟨hc.1.le,hc.2.le⟩),he⟩⟩
     · exact ⟨a i,fun _ _=> by simp [hab]⟩
     · obtain ⟨c,hc,he⟩:=slope hp.2 hab
       exact ⟨c,fun _ _=> ⟨mem_uIcc.mpr (.inr ⟨hc.1.le,hc.2.le⟩),by linarith⟩⟩
   · exact ⟨0,fun h₁ h₂=> (hp ⟨h₁,h₂⟩).elim⟩
 choose c hc using h
 refine ⟨c,?_⟩
 filter_upwards [ha.eventually_gt_atTop 0,hb.eventually_gt_atTop 0] with i hi hj
 exact hc i hi hj
theorem phase_limit (hN:Tendsto N l atTop) (hs:speedLaw) (hi:inverseLaw)
   (ha:regular l N a) (hb:regular l N b) {y:ℝ}
   (h:Tendsto (fun i=> (b i - a i)/w i) l (𝓝 y)) :
   Tendsto (fun i=> (phasePoint (b i) - phasePoint (a i)) /
     (2*π*w i/log (N i))) l (𝓝 y):=by
 obtain ⟨c,hc⟩:=mean_point (ha.phase hs hi).1 (hb.phase hs hi).1 theta speed
   (fun _ hlt=> theta_slope hlt)
 have hreg:=regular.between hN (ha.phase hs hi) (hb.phase hs hi) (hc.mono fun _ h=> h.1)
 have hd:=((show Tendsto _ _ _ from hs).comp hreg.1).mul hreg.2
 rw [mul_one] at hd
 have ht:=h.div (hd.const_mul 2) (by norm_num)
 norm_num at ht
 apply ht.congr'
 filter_upwards [hc,ha.1.eventually (phase_eq hs),hb.1.eventually (phase_eq hs),
   (tendsto_log_atTop.comp hreg.1).eventually_gt_atTop 0,
   ((speed_top hs).comp hreg.1).eventually_gt_atTop 0] with i h₁ h₂ h₃ h₄ h₅
 have he:=h₁.2
 rw [h₂,h₃,←mul_sub] at he
 dsimp only [Function.comp_apply] at *
 simp only [Pi.div_apply,div_mul_div_cancel₀ h₄.ne',(eq_div_iff h₅.ne').mpr ((mul_comm _ _).trans he)]
 simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
 field_simp
theorem flog_limit (hN:Tendsto N l atTop) (ha:regular l N a) (hb:regular l N b)
   {y:ℝ} (h:Tendsto (fun i=> (b i - a i)/(w i/log (N i))) l (𝓝 y)) :
   Tendsto (fun i=> (Flog (b i) - Flog (a i))/w i) l (𝓝 y):=by
 obtain ⟨c,hc⟩:=mean_point ha.1 hb.1 Flog (fun x=> log x+1)
   (fun hp hlt=> flog_slope hp hlt)
 have hreg:=regular.between hN ha hb (hc.mono fun _ h=> h.1)
 have hd:=hreg.2.add (tendsto_const_nhds (x:=(1:ℝ)).div_atTop
   (tendsto_log_atTop.comp hN))
 rw [add_zero] at hd
 have ht:=hd.mul h
 rw [one_mul] at ht
 apply ht.congr'
 filter_upwards [hc,(tendsto_log_atTop.comp hN).eventually_gt_atTop 0] with i hi hn
 rw [Function.comp_apply,←hi.2,←add_div,div_div_eq_mul_div]
 dsimp only [Function.comp_apply] at hn
 simp only [div_eq_mul_inv]
 field_simp
end
def mass (N:ℕ) (p:ℝ→Prop):=
 volume.real {u:ℝ | u∈Ioc 0 (N:ℝ)∧p u}/N
theorem ioc_finite (a b:ℝ):volume (Ioc a b)<⊤:=by
 rw [volume_Ioc]
 exact ENNReal.ofReal_lt_top
theorem mass_le {N:ℕ} (p q:ℝ→Prop) (a e:ℝ) (he:0≤e)
   (h:∀ u∈Ioc (e+|a|) (N - |a|),p u→q (u+a)) :
   mass N p≤ mass N q+(e+2*|a|)/N:=by
 let E:={u:ℝ | u∈Ioc 0 (N:ℝ)∧q u}
 let F:=(fun x=> x+a) ⁻¹' E
 let A:=Ioc 0 (e+|a|)
 let B:=Ioc (N - |a|) (N:ℝ)
 have hs:{u:ℝ | u∈Ioc 0 (N:ℝ)∧p u} ⊆ F∪(A∪B):=by
   rintro u ⟨⟨hu,hv⟩,hp⟩
   by_cases hl:u≤e+|a|
   · exact Or.inr (Or.inl ⟨hu,hl⟩)
   by_cases hr:N - |a|<u
   · exact Or.inr (Or.inr ⟨hr,hv⟩)
   exact Or.inl ⟨⟨by linarith [neg_le_abs a],by linarith [le_abs_self a]⟩,
     h u ⟨not_le.mp hl,not_lt.mp hr⟩ hp⟩
 have ht:volume F=volume E:=measure_preimage_add_right volume a E
 have hf:volume F<⊤:=by
   rw [ht]
   exact lt_of_le_of_lt (measure_mono (fun _ hu=> hu.1)) (ioc_finite 0 N)
 have h₁:=measureReal_mono hs (measure_union_lt_top hf
   (measure_union_lt_top (ioc_finite _ _) (ioc_finite _ _))).ne
 have h₂:=h₁.trans ((measureReal_union_le _ _).trans
   (add_le_add le_rfl (measureReal_union_le _ _)))
 have hF:volume.real F=volume.real E:=by simp only [measureReal_def,ht]
 rw [hF,show volume.real A=e+|a| by
   rw [volume_real_Ioc,sub_zero,max_eq_left (by positivity)],
   show volume.real B=|a| by
     rw [volume_real_Ioc,sub_sub_cancel,max_eq_left (abs_nonneg _)]] at h₂
 unfold mass
 rw [←add_div]
 apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
 convert h₂ using 2
 ring
def phaseLaw (w:ℕ→ℝ):Prop:=
 ∀ x:ℝ,Tendsto (fun N=> mass N fun u=>
   u - zeroCount (phasePoint u)≤x*w N) atTop (𝓝 (Phi x))
def small (w:ℕ→ℝ):=Tendsto (fun N:ℕ=> w N/N) atTop (𝓝 0)
theorem loss_small {w e:ℕ→ℝ} (hw:small w) (he:small e) (x:ℝ) :
   Tendsto (fun N:ℕ=> (e N+2*|x*w N|)/N) atTop (𝓝 0):=by
 unfold small at *
 have h:=he.add (((hw.const_mul x).abs).const_mul 2)
 simp only [mul_zero,abs_zero,add_zero] at h
 apply h.congr'
 filter_upwards with N
 simp only [add_div,←mul_div_assoc,abs_div,Nat.abs_cast]
theorem transfer {w e scale:ℕ→ℝ} {D:ℕ→ℝ→ℝ}
   (law:phaseLaw w) (hw:small w) (he:small e) (he₀:∀ N,0≤e N)
   (hz:∀ n,∃ t,0≤t∧n≤zeroCount t)
   (large:∀ᶠ N in atTop,∀ u∈Ioc (e N) (N:ℝ),1≤ordinate ⌈u⌉₊ ∧
     MonotoneOn (D ⌈u⌉₊) (Ici 1))
   (geometry:∀ y:ℝ,∀ᶠ N in atTop,∀ u∈Ioc (e N) (N:ℝ),
     1≤phasePoint (u+y*w N))
   (below:∀ x y:ℝ,y<x→∀ᶠ N in atTop,∀ u∈Ioc (e N) (N:ℝ),
     D ⌈u⌉₊ (phasePoint (u+y*w N))≤x*scale N)
   (above:∀ x y:ℝ,x<y→∀ᶠ N in atTop,∀ u∈Ioc (e N) (N:ℝ),
     x*scale N<D ⌈u⌉₊ (phasePoint (u+y*w N))) :
   asymptoticallyNormal (fun n=> D n (ordinate n)) scale:=by
 intro x
 simp_rw [←count_by_volume]
 apply cdf_squeeze
 · intro y hy
   have ht:=(law y).sub (loss_small hw he (-y))
   rw [sub_zero] at ht
   refine ⟨_,ht,?_⟩
   filter_upwards [large,geometry y,below x y hy] with N hn hg hb
   apply sub_le_iff_le_add.mpr
   apply mass_le _ (fun u=> D ⌈u⌉₊ (ordinate ⌈u⌉₊)≤x*scale N) _ _ (he₀ N)
   rintro u ⟨hu,hv⟩ hp
   let v:=u+-y*w N
   have hv':v∈Ioc (e N) (N:ℝ):=by
     unfold v
     exact ⟨by linarith [neg_le_abs (-y*w N)],by linarith [le_abs_self (-y*w N)]⟩
   have idv:v+y*w N=u:=by unfold v; ring
   have hgg:=hg v hv'
   have hbb:=hb v hv'
   rw [idv] at hgg hbb
   have hc:⌈v⌉₊≤zeroCount (phasePoint u):=Nat.ceil_le.mpr (by unfold v; linarith)
   have ho:=(ordinate_le_iff (zero_le_one.trans hgg) (hz _)).mpr hc
   exact ((hn v hv').2 (hn v hv').1 hgg ho).trans hbb
 · intro y hy
   have ht:=(law y).add (loss_small hw he y)
   rw [add_zero] at ht
   refine ⟨_,ht,?_⟩
   filter_upwards [large,geometry y,above x y hy] with N hn hg hb
   apply mass_le (fun u=> D ⌈u⌉₊ (ordinate ⌈u⌉₊)≤x*scale N) _ _ _ (he₀ N)
   rintro u ⟨hu,hv⟩ hp
   have hu':u∈Ioc (e N) (N:ℝ):=
     ⟨by linarith [abs_nonneg (y*w N)],by linarith [abs_nonneg (y*w N)]⟩
   have ho:ordinate ⌈u⌉₊≤phasePoint (u+y*w N):=by
     by_contra! h
     exact (hb u hu').not_ge (((hn u hu').2 (hg u hu') (hn u hu').1 h.le).trans hp)
   have hc:=Nat.ceil_le.mp ((ordinate_le_iff (zero_le_one.trans (hg u hu')) (hz _)).mp ho)
   linarith
section
open Asymptotics
def width (n:ℕ):=√(2*log (log n))
def raw (n:ℕ):=width n/log n
def unitWidth (n:ℕ):=width n/(2*π)
def cutoff (n:ℕ):=(n:ℝ)/log n
theorem width_top:Tendsto width atTop atTop:=
 tendsto_sqrt_atTop.comp ((tendsto_log_atTop.comp
   (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_atTop (by norm_num))
theorem unit_top:Tendsto unitWidth atTop atTop:=
 width_top.atTop_div_const (by positivity)
theorem cutoff_nonneg (n:ℕ):0≤cutoff n:=by
 by_cases h:n=0
 · simp [h,cutoff]
 exact div_nonneg (Nat.cast_nonneg n) (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h))
theorem cutoff_small:small cutoff:=by
 have h:=(tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).inv_tendsto_atTop
 apply h.congr'
 filter_upwards [eventually_gt_atTop 0] with n hn
 change (log n)⁻¹=((n:ℝ)/log n)/n
 field_simp
theorem cutoff_top:Tendsto cutoff atTop atTop:=by
 have h:=isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
   (tendsto_natCast_atTop_atTop (R:=ℝ))
 have hp:Tendsto (fun n:ℕ=> log n/(n:ℝ)) atTop (𝓝[>] 0):=by
   refine tendsto_nhdsWithin_iff.mpr ⟨h,?_⟩
   filter_upwards [eventually_gt_atTop 1] with n hn
   exact div_pos (log_pos (by exact_mod_cast hn)) (by positivity)
 simpa [Pi.inv_def] using! hp.inv_tendsto_nhdsGT_zero
theorem unit_cutoff:Tendsto (fun n=> unitWidth n/cutoff n) atTop (𝓝 0):=by
 have h:=(tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
   (tendsto_natCast_atTop_atTop (R:=ℝ))
 simp only [one_mul,add_zero] at h
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
   (Eventually.of_forall fun n=> div_nonneg (by unfold unitWidth width; positivity)
     (cutoff_nonneg n)) ?_
 filter_upwards [(tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop
   (R:=ℝ))).eventually_ge_atTop 2] with n hn
 change 2≤log n at hn
 have h₀:0<log n:=by linarith
 have hw:width n≤log n:=by
   apply sqrt_le_iff.mpr
   exact ⟨h₀.le,by nlinarith [log_le_self h₀.le]⟩
 have hu:unitWidth n≤log n:=by
   rw [unitWidth,div_le_iff₀ (by positivity)]
   nlinarith [pi_gt_three]
 rw [cutoff,div_div_eq_mul_div,Function.comp_apply,sq]
 exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu h₀.le) (Nat.cast_nonneg _)
theorem unit_small:small unitWidth:=by
 have h:=unit_cutoff.mul (show Tendsto _ _ _ from cutoff_small)
 rw [mul_zero] at h
 apply h.congr'
 filter_upwards [cutoff_top.eventually_gt_atTop 0] with n hn
 exact div_mul_div_cancel₀ hn.ne'
abbrev Index:=ℕ×ℝ
def bulk:Filter Index:=
 atTop.bind fun n:ℕ=> (𝓟 (Ioc (cutoff n) (n:ℝ))).map (fun u=> (n,u))
theorem in_bulk {P:Index→Prop}:(∀ᶠ i in bulk,P i) ↔
   ∀ᶠ n:ℕ in atTop,∀ u∈Ioc (cutoff n) (n:ℝ),P (n,u):=by
 simp only [bulk,eventually_bind,eventually_map,eventually_principal]
def size (i:Index):ℝ:=i.1
def level (i:Index):=i.2
def stepW (i:Index):=unitWidth i.1
theorem fst_top:Tendsto Prod.fst bulk atTop:=by
 apply tendsto_atTop.2
 intro n
 exact in_bulk.mpr ((eventually_ge_atTop n).mono fun _ h _ _=> h)
theorem size_top:Tendsto size bulk atTop:=tendsto_natCast_atTop_atTop.comp fst_top
theorem step_top:Tendsto stepW bulk atTop:=unit_top.comp fst_top
theorem level_regular:regular bulk size level:=by
 have hN:=tendsto_log_atTop.comp size_top
 have h₁:regular bulk size (fun i=> cutoff i.1):=by
   refine ⟨cutoff_top.comp fst_top,?_⟩
   have h:=tendsto_const_nhds (x:=(1:ℝ)) |>.sub
     (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hN)
   rw [sub_zero] at h
   apply h.congr'
   filter_upwards [size_top.eventually_gt_atTop 0,hN.eventually_gt_atTop 0] with i hi hl
   change 1 - log (log (size i))/log (size i) =
     log (size i/log (size i))/log (size i)
   change 0<log (size i) at hl
   rw [log_div hi.ne' hl.ne',sub_div,div_self hl.ne']
 have h₂:regular bulk size size:=by
   refine ⟨size_top,tendsto_const_nhds.congr' ?_⟩
   filter_upwards [hN.eventually_gt_atTop 0] with i hi
   exact (div_self hi.ne').symm
 apply regular.between size_top h₁ h₂
 exact in_bulk.mpr (Eventually.of_forall fun _ _ hu=> mem_uIcc.mpr (.inl ⟨hu.1.le,hu.2⟩))
theorem step_level:Tendsto (fun i=> stepW i/level i) bulk (𝓝 0):=by
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
   (unit_cutoff.comp fst_top) ?_ ?_
 · filter_upwards [level_regular.1.eventually_gt_atTop 0,step_top.eventually_gt_atTop 0]
     with i hi hj using (div_pos hj hi).le
 · filter_upwards [(in_bulk (P:=fun i=> cutoff i.1<level i)).mpr
     (Eventually.of_forall fun _ _ hu=> hu.1),(cutoff_top.comp fst_top).eventually_gt_atTop 0,
     step_top.eventually_gt_atTop 0] with i hi hj hk
   exact div_le_div_of_nonneg_left hk.le hj hi.le
theorem regular_shift {a:Index→ℝ} {y:ℝ}
   (h:Tendsto (fun i=> (a i - level i)/stepW i) bulk (𝓝 y)) :
   regular bulk size a:=by
 have ht:=(h.mul step_level).add_const 1
 rw [mul_zero,zero_add] at ht
 have eq:a ~[bulk] level:=by
   apply (isEquivalent_iff_tendsto_one (level_regular.1.eventually_ne_atTop 0)).mpr
   apply ht.congr'
   filter_upwards [level_regular.1.eventually_gt_atTop 0,step_top.eventually_gt_atTop 0]
     with i hi hj
   rw [Pi.div_apply,div_mul_div_cancel₀ hj.ne',sub_div,div_self hi.ne',sub_add_cancel]
 exact ⟨eq.symm.tendsto_atTop level_regular.1,
   ((eq.log level_regular.1).div (show (fun i=> log (size i)) ~[bulk] (fun i=> log (size i)) from IsEquivalent.refl)).symm.tendsto_nhds
     level_regular.2⟩
end
def offset (c:ℝ) (i:Index):ℝ:=⌈level i⌉₊ - c
def shift (y:ℝ) (i:Index):=level i+y*stepW i
def mid (i:Index):=midpoint ⌈level i⌉₊
theorem shift_limit (y:ℝ) :
   Tendsto (fun i=> (shift y i - level i)/stepW i) bulk (𝓝 y):=by
 apply tendsto_const_nhds.congr'
 filter_upwards [step_top.eventually_gt_atTop 0] with i hi
 rw [shift,add_sub_cancel_left,mul_div_cancel_right₀ _ hi.ne']
theorem offset_limit (c:ℝ) :
   Tendsto (fun i=> (offset c i - level i)/stepW i) bulk (𝓝 0):=by
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
   (tendsto_const_nhds (x:=-c).div_atTop step_top)
   (tendsto_const_nhds (x:=1-c).div_atTop step_top) ?_ ?_
 all_goals
   filter_upwards [step_top.eventually_gt_atTop 0,level_regular.1.eventually_gt_atTop 0]
     with i hi hl
   apply div_le_div_of_nonneg_right _ hi.le
   unfold offset
   linarith [Nat.le_ceil (level i),Nat.ceil_lt_add_one hl.le]
theorem offset_raw (hs:speedLaw) (hi:inverseLaw) (c y:ℝ) :
   Tendsto (fun i=> (phasePoint (shift y i) - phasePoint (offset c i))/raw i.1)
     bulk (𝓝 y):=by
 have h:=(shift_limit y).sub (offset_limit c)
 rw [sub_zero] at h
 simp_rw [←sub_div,sub_sub_sub_cancel_right] at h
 have ht:=phase_limit size_top hs hi (regular_shift (offset_limit c))
   (regular_shift (shift_limit y)) h
 have he (i:Index):2*π*stepW i=width i.1:=
   mul_div_cancel₀ _ (by positivity)
 simp_rw [he] at ht
 exact ht
theorem mid_raw (hs:speedLaw) (hi:inverseLaw) (y:ℝ) :
   Tendsto (fun i=> (phasePoint (shift y i) - mid i)/raw i.1) bulk (𝓝 y):=by
 have h:=((offset_raw hs hi 2 y).add (offset_raw hs hi 1 y)).div_const 2
 rw [add_self_div_two] at h
 apply h.congr'
 filter_upwards with i
 unfold mid midpoint offset
 ring
theorem mid_regular (hs:speedLaw) (hi:inverseLaw):regular bulk size mid:=by
 apply regular.between size_top ((regular_shift (offset_limit 2)).phase hs hi)
   ((regular_shift (offset_limit 1)).phase hs hi)
 refine Eventually.of_forall fun i=> ?_
 unfold mid midpoint offset
 rw [mem_uIcc]
 rcases le_total (phasePoint ((⌈level i⌉₊:ℝ) - 2))
   (phasePoint ((⌈level i⌉₊:ℝ) - 1)) with h | h
 · exact Or.inl ⟨by linarith,by linarith⟩
 · exact Or.inr ⟨by linarith,by linarith⟩
theorem mid_log (hs:speedLaw) (hi:inverseLaw) (y:ℝ) :
   Tendsto (fun i=> (Flog (phasePoint (shift y i)) - Flog (mid i))/width i.1)
     bulk (𝓝 y):=
 flog_limit (α:=Index) (N:=size) (l:=bulk) (a:=mid)
   (b:=fun i=> phasePoint (shift y i)) (y:=y) (w:=fun i=> width i.1) size_top (mid_regular hs hi)
   ((regular_shift (shift_limit y)).phase hs hi) (mid_raw hs hi y)
theorem via_bulk (hs:speedLaw) (hi:inverseLaw) (law:phaseLaw unitWidth)
   (hz:∀ n,∃ t,0≤t∧n≤zeroCount t)
   (D:ℕ→ℝ→ℝ) (s:ℕ→ℝ) (hp:∀ᶠ n in atTop,0<s n)
   (hm:∀ n,MonotoneOn (D n) (Ici 1))
   (hd:∀ y,Tendsto (fun i=> D ⌈level i⌉₊ (phasePoint (shift y i))/s i.1)
     bulk (𝓝 y)) :
   asymptoticallyNormal (fun n=> D n (ordinate n)) s:=by
 apply transfer law unit_small cutoff_small cutoff_nonneg hz
 · filter_upwards [cutoff_top.eventually_gt_atTop (zeroCount 1)] with N hn
   intro u hu
   refine ⟨le_of_not_gt fun h=> ?_,hm _⟩
   have hc:=(ordinate_le_iff zero_le_one (hz _)).mp h.le
   exact (hn.trans hu.1).not_ge (Nat.ceil_le.mp hc)
 · intro y
   exact in_bulk.mp ((((regular_shift (shift_limit y)).phase hs hi).1).eventually_ge_atTop 1)
 · intro x y hy
   have h:=(hd y).eventually (gt_mem_nhds hy)
   exact in_bulk.mp ((h.and (fst_top.eventually hp)).mono
     fun _ h'=> ((div_lt_iff₀ h'.2).mp h'.1).le)
 · intro x y hy
   have h:=(hd y).eventually (lt_mem_nhds hy)
   exact in_bulk.mp ((h.and (fst_top.eventually hp)).mono
     fun _ h'=> (lt_div_iff₀ h'.2).mp h'.1)
theorem all_three (hs:speedLaw) (hi:inverseLaw) (law:phaseLaw unitWidth)
   (hz:∀ n,∃ t,0≤t∧n≤zeroCount t) :
   asymptoticallyNormal (fun n=> ordinate n - midpoint n) raw ∧
   asymptoticallyNormal (fun n=> Flog (ordinate n) - Flog (midpoint n)) width ∧
   asymptoticallyNormal (fun n=> ordinate n - phasePoint ((n:ℝ) - 3/2)) raw:=by
 have hr:∀ᶠ n in atTop,0<raw n:=by
   filter_upwards [width_top.eventually_gt_atTop 0,eventually_gt_atTop 1] with n hn hn'
   exact div_pos hn (log_pos (by exact_mod_cast hn'))
 refine ⟨via_bulk hs hi law hz (fun n t=> t - midpoint n) raw hr
   (fun _ _ _ _ _ h=> sub_le_sub_right h _) (mid_raw hs hi),
   via_bulk hs hi law hz (fun n t=> Flog t - Flog (midpoint n)) width
     (width_top.eventually_gt_atTop 0) (fun _ _ ha _ hb h=>
       sub_le_sub_right (flog_mono ha hb h) _) (mid_log hs hi),
   via_bulk hs hi law hz (fun n t=> t - phasePoint ((n:ℝ) - 3/2)) raw hr
     (fun _ _ _ _ _ h=> sub_le_sub_right h _) (offset_raw hs hi (3/2))⟩
theorem bound_theta (hs:speedLaw):∀ᶠ t in atTop,
   t/2≤theta t∧theta t≤2*t*log t:=by
 have hs':∀ᶠ t in atTop,1≤ speed t∧speed t≤log t:=by
   filter_upwards [(speed_top hs).eventually_ge_atTop 1,tendsto_log_atTop.eventually_gt_atTop 0,
     (show Tendsto _ _ _ from hs).eventually (gt_mem_nhds (show (1:ℝ)/2<1 by norm_num))]
     with t ht hl hv
   exact ⟨ht,by simpa using ((div_lt_iff₀ hl).mp hv).le⟩
 obtain ⟨A,hA⟩:=eventually_atTop.1 ((eventually_ge_atTop 1).and hs')
 filter_upwards [eventually_gt_atTop A,eventually_ge_atTop (2*(A-theta A)),
   eventually_ge_atTop (theta A),tendsto_log_atTop.eventually_ge_atTop 1] with t ht hl hu hp
 obtain ⟨c,hc,he⟩:=theta_slope ht
 have ha:=(hA A le_rfl).1
 obtain ⟨hc',h₁,h₂⟩:=hA c hc.1.le
 have hlog:=h₂.trans (log_le_log (by linarith) hc.2.le)
 constructor
 · nlinarith
 · nlinarith [mul_le_mul_of_nonneg_right hlog (sub_nonneg.mpr ht.le),
     mul_nonneg (show 0≤A by linarith) (show 0≤log t by linarith)]
theorem theta_log (hs:speedLaw) :
   Tendsto (fun t=> log (theta t)/log t) atTop (𝓝 1):=by
 have h:=(tendsto_const_nhds (x:=log 2)).div_atTop tendsto_log_atTop
 have h₁:=(tendsto_const_nhds (x:=(1:ℝ))).sub h
 have h₂:=(h.add (tendsto_const_nhds (x:=(1:ℝ)))).add
   (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_atTop)
 rw [sub_zero] at h₁
 rw [zero_add,add_zero] at h₂
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
 · filter_upwards [bound_theta hs,eventually_gt_atTop 1] with t ht hp
   have h₀:=zero_lt_one.trans hp
   have hl:=log_pos hp
   have he:=div_le_div_of_nonneg_right (log_le_log (by positivity) ht.1) hl.le
   rwa [log_div h₀.ne' (by norm_num),sub_div,div_self hl.ne'] at he
 · filter_upwards [bound_theta hs,eventually_gt_atTop 1] with t ht hp
   have h₀:=zero_lt_one.trans hp
   have hl:=log_pos hp
   have he:=div_le_div_of_nonneg_right (log_le_log (by linarith) ht.2) hl.le
   rw [log_mul (by positivity) hl.ne',log_mul (by norm_num) h₀.ne',
     add_div,add_div,div_self hl.ne'] at he
   exact he
theorem inverse_of_speed (hs:speedLaw):inverseLaw:=by
 have h:Tendsto (fun r=> log (theta (phasePoint r))/log r) atTop (𝓝 1):=by
   have ht:=((tendsto_const_nhds (x:=log π)).div_atTop tendsto_log_atTop).add_const 1
   rw [zero_add] at ht
   apply ht.congr'
   filter_upwards [phase_eq hs,eventually_gt_atTop 1] with r hr he
   rw [hr,log_mul pi_pos.ne' (zero_lt_one.trans he).ne',add_div,div_self (log_pos he).ne']
 have hi:=phase_top (speed_top hs)
 have ht:=h.div ((theta_log hs).comp hi) one_ne_zero
 rw [div_one] at ht
 apply ht.congr'
 filter_upwards [phase_eq hs,((tendsto_id (x:=(atTop:Filter ℝ))).const_mul_atTop pi_pos).eventually_gt_atTop 1]
   with r hr hp
 have h₀:log (theta (phasePoint r))≠0:=(log_pos (hr.symm ▸ hp)).ne'
 rw [Pi.div_apply,Function.comp_apply]
 simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
 field_simp
theorem unbounded_of_law (law:phaseLaw unitWidth) :
   ∀ n,∃ t,0≤t∧n≤zeroCount t:=by
 intro n
 by_contra! hb
 obtain ⟨x,hx₀,hx⟩:=((eventually_gt_atTop (0:ℝ)).and ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually
   (lt_mem_nhds (show (0:ℝ)<1 by norm_num)))).exists
 have h₁:=(tendsto_const_nhds (x:=(n:ℝ))).div_atTop
   (tendsto_natCast_atTop_atTop (R:=ℝ))
 have ht:=h₁.add ((show Tendsto _ _ _ from unit_small).const_mul x)
 rw [mul_zero,add_zero] at ht
 have hle:Phi x≤0:=by
   apply le_of_tendsto_of_tendsto (law x) ht
   filter_upwards [unit_top.eventually_gt_atTop 0] with N hN
   have hc (t:ℝ):zeroCount t<n:=
     lt_of_le_of_lt (count_mono (le_max_left t 0)) (hb _ (le_max_right _ _))
   have hset:{u:ℝ | u∈Ioc 0 (N:ℝ)∧u - zeroCount (phasePoint u)≤x*unitWidth N}
       ⊆ Ioc 0 (n+x*unitWidth N):=by
     rintro u ⟨hu,he⟩
     have hc':(zeroCount (phasePoint u):ℝ)<n:=by exact_mod_cast hc (phasePoint u)
     exact ⟨hu.1,by linarith⟩
   have hm:=measureReal_mono hset (ioc_finite _ _).ne
   rw [volume_real_Ioc,sub_zero] at hm
   unfold mass
   rw [←mul_div_assoc,←add_div]
   apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
   exact hm.trans (max_le le_rfl (by positivity))
 exact hx.not_ge hle
theorem of_phase_law (hs:speedLaw) (law:phaseLaw unitWidth) :
   asymptoticallyNormal (fun n=> ordinate n - midpoint n) raw ∧
   asymptoticallyNormal (fun n=> Flog (ordinate n) - Flog (midpoint n)) width ∧
   asymptoticallyNormal (fun n=> ordinate n - phasePoint ((n:ℝ) - 3/2)) raw:=
 all_three hs (inverse_of_speed hs) law (unbounded_of_law law)
def phaseMeasure (n:ℕ):Measure ℝ:=
 ENNReal.ofReal (1/(n:ℝ))•volume.restrict (Ioc 0 (n:ℝ))
theorem phase_finite (n:ℕ):IsFiniteMeasure (phaseMeasure n):=by
 constructor
 rw [phaseMeasure,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
 exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ioc_finite _ _)
def fluctuation (n:ℕ) (u:ℝ):ℝ:=
 (u - zeroCount (phasePoint u))/unitWidth n
theorem phase_of_normal (h:normalLimit phaseMeasure fluctuation):phaseLaw unitWidth:=by
 intro x
 apply (h x).congr'
 filter_upwards [unit_top.eventually_gt_atTop 0] with n hn
 rw [phaseMeasure,measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal (by positivity),
   measureReal_restrict_apply' measurableSet_Ioc,inter_comm,one_div,inv_mul_eq_div]
 simp only [mass,fluctuation,div_le_iff₀ hn]
 rfl
theorem of_approximation (hs:speedLaw) (X:ℕ→ℝ→ℝ)
   (hx:normalLimit phaseMeasure X)
   (hint:∀ᶠ n in atTop,Integrable (fun u=> (X n u - fluctuation n u)^2) (phaseMeasure n))
   (he:Tendsto (fun n=> ∫ u,(X n u - fluctuation n u)^2 ∂phaseMeasure n) atTop (𝓝 0)) :
   asymptoticallyNormal (fun n=> ordinate n - midpoint n) raw ∧
   asymptoticallyNormal (fun n=> Flog (ordinate n) - Flog (midpoint n)) width ∧
   asymptoticallyNormal (fun n=> ordinate n - phasePoint ((n:ℝ) - 3/2)) raw:=by
 have:∀ n,IsFiniteMeasure (phaseMeasure n):=phase_finite
 exact of_phase_law hs (phase_of_normal (normalLimit_of_L2 phaseMeasure hx hint he))
theorem logNorm_deriv {f:ℝ→ℂ} {x:ℝ} {d:ℂ}
   (h:HasDerivAt f d x) (hne:f x≠0) :
   HasDerivAt (fun y=> log ‖f y‖) (d/f x).re x:=by
 have hd:=(h.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))).div_const 2
 simp only [Real.log_pow,Nat.cast_ofNat,mul_div_cancel_left₀ _ (two_ne_zero:(2:ℝ)≠0)] at hd
 convert! hd using 1
 rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply,Complex.div_re,Complex.normSq_eq_norm_sq]
 change (d.re*(f x).re/_+d.im*(f x).im/_)=2*(d*(starRingEnd ℂ) (f x)).re/_/2
 simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
 ring
def stepLog (z:ℂ) (h:ℝ):=(log ‖z+h‖ - log ‖z‖)/h
theorem stepLog_eq {z:ℂ} (hz:0<z.re) {h:ℝ} (hh:0<h) :
   ∃ c∈Ioo 0 h,stepLog z h=((z+c)⁻¹).re:=by
 have hd (x:ℝ) (hx:0≤x) :
     HasDerivAt (fun y:ℝ=> log ‖z+y‖) ((z+x)⁻¹).re x:=by
   have hn:z+x≠0:=by
     intro e
     have he:=congrArg Complex.re e
     simp at he
     linarith
   simpa using logNorm_deriv ((hasDerivAt_id' x).ofReal_comp.const_add z) hn
 obtain ⟨c,hc,he⟩:=exists_hasDerivAt_eq_slope _ (fun x:ℝ=> ((z+x)⁻¹).re) hh
   (fun x hx=> (hd x hx.1).continuousAt.continuousWithinAt) (fun x hx=> hd x hx.1.le)
 exact ⟨c,hc,by simpa [stepLog] using he.symm⟩
theorem stepLog_err {z:ℂ} (hz:0<z.re) (hy:1≤z.im) (j:ℕ)
   {h:ℝ} (hh:0<h) (hh':h≤1) :
   |stepLog (z+j) h - stepLog (z+j) 1| ≤
     8*(1/(z.im+j) - 1/(z.im+↑(j+1))):=by
 have hp:0<(z+j).re:=by simp; positivity
 obtain ⟨a,ha,ea⟩:=stepLog_eq hp hh
 obtain ⟨b,hb,eb⟩:=stepLog_eq hp zero_lt_one
 have hn (x:ℝ) (hx:0<x):z.im+j≤2*‖z+j+x‖:=by
   have h₁:=(le_abs_self _).trans (Complex.abs_re_le_norm (z+j+x))
   have h₂:=(le_abs_self _).trans (Complex.abs_im_le_norm (z+j+x))
   simp at h₁ h₂
   linarith
 have h₁:=hn a ha.1
 have h₂:=hn b hb.1
 have hp':1≤z.im+j:=by linarith [Nat.cast_nonneg (α:=ℝ) j]
 have ha':0<‖z+j+a‖:=by linarith
 have hb':0<‖z+j+b‖:=by linarith
 rw [ea,eb,←Complex.sub_re]
 refine (Complex.abs_re_le_norm _).trans ?_
 rw [inv_sub_inv (norm_pos_iff.mp ha') (norm_pos_iff.mp hb'),add_sub_add_left_eq_sub,
   ← Complex.ofReal_sub,Complex.norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
   Nat.cast_add,Nat.cast_one,←add_assoc]
 have hab:|b-a|≤1:=abs_le.mpr ⟨by linarith [ha.2,hb.1],by linarith [ha.1,hb.2]⟩
 refine (div_le_div_of_nonneg_right hab (by positivity)).trans ?_
 have hp'':0<z.im+j:=by linarith
 field_simp
 nlinarith [mul_le_mul h₁ h₂ hp''.le (by positivity)]
theorem logGammaSeq_formula {z:ℂ} (hz:0<z.re) {n:ℕ} (hn:0<n) :
   log ‖Complex.GammaSeq z n‖ =
     z.re*log n+log n.factorial - ∑ j∈Finset.range (n+1),log ‖z+j‖:=by
 have hp:(0:ℝ)<n:=by exact_mod_cast hn
 have hf:(0:ℝ)<n.factorial:=by exact_mod_cast Nat.factorial_pos n
 have he (j:ℕ) (_:j∈Finset.range (n+1)):‖z+j‖≠0:=by
   apply norm_ne_zero_iff.mpr
   intro h
   have:=congrArg Complex.re h
   simp at this
   linarith [Nat.cast_nonneg (α:=ℝ) j]
 rw [Complex.GammaSeq,norm_div,norm_mul,norm_prod,←Complex.ofReal_natCast n,
   Complex.norm_cpow_eq_rpow_re_of_pos hp,Complex.norm_natCast,
   log_div (by positivity) (Finset.prod_ne_zero_iff.mpr he),log_prod he,
   log_mul (by positivity) hf.ne',log_rpow hp]
theorem gamma_step_limit {z:ℂ} (hz:0<z.re) {h:ℝ} (hh:0<h) :
   Tendsto (fun n:ℕ=> log n - ∑ j∈Finset.range (n+1),stepLog (z+j) h)
     atTop (𝓝 ((log ‖Complex.Gamma (z+h)‖ - log ‖Complex.Gamma z‖)/h)):=by
 have hz':0<(z+h).re:=by simp; positivity
 have hl (s:ℂ) (hs:0<s.re):=(Complex.GammaSeq_tendsto_Gamma s).norm.log
   (norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hs))
 apply ((hl _ hz' |>.sub (hl z hz)).div_const h).congr'
 filter_upwards [eventually_gt_atTop 0] with n hn
 simp only [logGammaSeq_formula hz' hn,logGammaSeq_formula hz hn,Complex.add_re,
   Complex.ofReal_re,stepLog,←Finset.sum_div,Finset.sum_sub_distrib,add_right_comm z h]
 field_simp
 ring
theorem digamma_err {z:ℂ} (hz:0<z.re) (hy:1≤z.im) :
   |(Complex.digamma z).re - log ‖z‖|≤8/z.im:=by
 have hn:z≠0:=by intro h; simp [h] at hz
 have hg:=Complex.Gamma_ne_zero_of_re_pos hz
 have hd:HasDerivAt (fun x:ℝ=> Complex.Gamma (z+x)) (deriv Complex.Gamma z) 0:=by
   have e:=(gamma_analytic hz).differentiableAt.hasDerivAt
   have e':HasDerivAt Complex.Gamma (deriv Complex.Gamma z) (z+0):=by simpa using e
   simpa using (e'.comp 0 ((hasDerivAt_id' (0:ℂ)).const_add z)).comp_ofReal
 have hl:=(logNorm_deriv hd (by simpa using hg)).tendsto_slope_zero_right
 simp only [Complex.ofReal_zero,add_zero,zero_add,smul_eq_mul,inv_mul_eq_div] at hl
 apply le_of_tendsto ((hl.sub_const (log ‖z‖)).abs)
 filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
   (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with h hh hh'
 have h₁:=gamma_step_limit hz zero_lt_one
 rw [Complex.ofReal_one,Complex.Gamma_add_one z hn,norm_mul,
   log_mul (norm_ne_zero_iff.mpr hn) (norm_ne_zero_iff.mpr hg),add_sub_cancel_right,div_one] at h₁
 apply le_of_tendsto (((gamma_step_limit hz hh).sub h₁).abs)
 filter_upwards with n
 rw [sub_sub_sub_cancel_left,abs_sub_comm,←Finset.sum_sub_distrib]
 refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
   (fun j _=> stepLog_err hz hy j hh (le_of_lt hh'))).trans ?_)
 rw [←Finset.mul_sum,Finset.sum_range_sub' (fun j:ℕ=> 1/(z.im+j))]
 simp only [Nat.cast_zero,add_zero]
 have hp:0<z.im:=by linarith
 rw [mul_sub,←mul_div_assoc,mul_one]
 exact sub_le_self _ (by positivity)
theorem speed_bound {t:ℝ} (ht:2≤t) :
   |speed t - (log t - log 2 - log π)/2|≤9/t:=by
 have ht':0<t:=by linarith
 have hi:(arg t).im=t/2:=by norm_num [arg,Complex.div_im,Complex.normSq_apply]
 have hr:(arg t).re=1/4:=by norm_num [arg,Complex.div_re,Complex.normSq_apply]
 have he:=digamma_err (arg_pos t) (by rw [hi]; linarith)
 rw [hi] at he
 have h₀:t/2≤‖arg t‖:=hi ▸ (le_abs_self _).trans (Complex.abs_im_le_norm (arg t))
 have hu:‖arg t‖≤t/2+1:=by
   apply le_of_sq_le_sq _ (by positivity)
   rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,hi,hr]
   nlinarith
 have h₁:=log_le_log (by positivity) h₀
 have h₂:=log_le_sub_one_of_pos (div_pos (by linarith:0<‖arg t‖) (by positivity:0<t/2))
 rw [log_div (by linarith) (by positivity)] at h₂
 have h₃:=div_le_div_of_nonneg_right hu (by positivity:0≤t/2)
 rw [add_div,div_self (by positivity)] at h₃
 rw [log_div ht'.ne' (by norm_num)] at h₁ h₂
 rw [show 8/(t/2)=16/t by ring] at he
 rw [show 1/(t/2)=2/t by ring] at h₃
 unfold speed
 rw [div_eq_mul_inv 16 t] at he
 rw [div_eq_mul_inv 2 t] at h₃
 rw [div_eq_mul_inv 9 t]
 exact abs_le.mpr ⟨by linarith [(abs_le.mp he).1,show 0<t⁻¹ by positivity],
   by linarith [(abs_le.mp he).2]⟩
theorem speed_law:speedLaw:=by
 have h (c:ℝ):Tendsto (fun t=> (log t+c)/2/log t) atTop (𝓝 (1/2)):=by
   have hl:=(((tendsto_const_nhds (x:=c)).div_atTop tendsto_log_atTop).const_add 1).div_const 2
   rw [add_zero] at hl
   apply hl.congr'
   filter_upwards [tendsto_log_atTop.eventually_gt_atTop 0] with t ht
   field_simp
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (h (-log 2 - log π - 2)) (h (-log 2 - log π+2))
 all_goals
   filter_upwards [eventually_ge_atTop 9,tendsto_log_atTop.eventually_gt_atTop 0] with t ht hl
   have he:=abs_le.mp (speed_bound (t:=t) (by linarith))
   have hu:9/t≤1:=(div_le_iff₀ (by linarith)).mpr (by linarith)
   apply div_le_div_of_nonneg_right _ hl.le
   linarith
def thetaError (t:ℝ):=theta t - t*(log t - log 2 - log π - 1)/2
theorem thetaError_bound {t:ℝ} (ht:2<t) :
   |thetaError t - thetaError 2|≤9*(log t - log 2):=by
 have aux (s:ℝ) (hs:|s|=1) :
     s*thetaError t - 9*log t≤ s*thetaError 2 - 9*log 2:=by
   let f (x:ℝ):=s*thetaError x - 9*log x
   let g (x:ℝ):=s*(speed x - (log x - log 2 - log π)/2) - 9/x
   have hd (x:ℝ) (hx:2≤x):HasDerivAt f (g x) x:=by
     have hp:0<x:=by linarith
     have dl:=(hasDerivAt_id' x).log hp.ne'
     have dm:=((hasDerivAt_id' x).mul (((dl.sub_const (log 2)).sub_const (log π)).sub_const 1)).div_const 2
     convert! (((theta_deriv x).sub dm).const_mul s).sub (dl.const_mul 9) using 1
     unfold g
     field_simp
     ring
   obtain ⟨c,hc,he⟩:=exists_hasDerivAt_eq_slope f g ht
     (fun x hx=> (hd x hx.1).continuousAt.continuousWithinAt) (fun x hx=> hd x hx.1.le)
   have hc':g c≤0:=by
     apply sub_nonpos.mpr
     refine (le_abs_self _).trans ?_
     rw [abs_mul,hs,one_mul]
     exact speed_bound hc.1.le
   rw [he] at hc'
   by_contra! hb
   exact hc'.not_gt (div_pos (sub_pos.mpr hb) (sub_pos.mpr ht))
 exact abs_le.mpr ⟨by linarith [aux (-1) (by norm_num)],by linarith [aux 1 (by norm_num)]⟩
theorem of_phase_only (law:phaseLaw unitWidth) :
   asymptoticallyNormal (fun n=> ordinate n - midpoint n) raw ∧
   asymptoticallyNormal (fun n=> Flog (ordinate n) - Flog (midpoint n)) width ∧
   asymptoticallyNormal (fun n=> ordinate n - phasePoint ((n:ℝ) - 3/2)) raw:=
 of_phase_law speed_law law
def reciprocalMass (n:ℕ):=∑ p∈Nat.primesLE n,(p:ℝ)⁻¹
theorem log_weight_bound {n:ℕ} (hn:0<n) :
   ∑ p∈Nat.primesLE n,log p/p≤2*log n:=by
 have hN:(0:ℝ)<n:=by exact_mod_cast hn
 have hf:=Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)
 have he:n.factorial.primeFactors=Nat.primesLE n:=by
   ext p
   rw [Nat.mem_primeFactors,Nat.mem_primesLE]
   exact ⟨fun h=> ⟨h.1.dvd_factorial.mp h.2.1,h.1⟩,
     fun h=> ⟨h.2,h.2.dvd_factorial.mpr h.1,Nat.factorial_ne_zero _⟩⟩
 rw [Nat.prod_factorization_eq_prod_primeFactors,he] at hf
 have hu:=Nat.factorial_le_pow n
 rw [←hf] at hu
 have hc:(∏ p∈Nat.primesLE n,(p:ℝ)^n.factorial.factorization p) ≤
     (n:ℝ)^n:=by exact_mod_cast hu
 have hp (p:ℕ) (h:p∈Nat.primesLE n):0<(p:ℝ)^n.factorial.factorization p:=
   pow_pos (by exact_mod_cast (Nat.mem_primesLE.mp h).2.pos) _
 have hl:=log_le_log (Finset.prod_pos hp) hc
 rw [Real.log_prod (fun p h=> (hp p h).ne'),log_pow] at hl
 apply le_of_mul_le_mul_left _ hN
 rw [Finset.mul_sum,mul_left_comm]
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by norm_num:(0:ℝ)≤2))
 rw [Finset.mul_sum]
 refine Finset.sum_le_sum fun p h=> ?_
 obtain ⟨hle,hpr⟩:=Nat.mem_primesLE.mp h
 have hd:n/p≤n.factorial.factorization p:=by
   rw [Nat.factorization_factorial hpr (show Nat.log p n<Nat.log p n+2 by omega)]
   simpa using Finset.single_le_sum (f:=fun i=> n/p^i)
     (fun _ _=> Nat.zero_le _) (show 1∈Finset.Ico 1 (Nat.log p n+2) by simp)
 have hb:n≤2*n.factorial.factorization p*p:=by
   have h₁:=Nat.lt_div_mul_add (a:=n) hpr.pos
   have h₂:=Nat.mul_le_mul_right p (show n/p+1≤2*n.factorial.factorization p by
     have:=Nat.div_pos hle hpr.pos
     omega)
   rw [Nat.add_mul,one_mul] at h₂
   omega
 have hpp:(1:ℝ)≤p:=by exact_mod_cast hpr.one_lt.le
 have hb':(n:ℝ)≤2*(n.factorial.factorization p:ℝ)*p:=by exact_mod_cast hb
 rw [log_pow,←mul_div_assoc,div_le_iff₀ (by linarith)]
 nlinarith only [mul_le_mul_of_nonneg_right hb' (log_nonneg hpp)]
def eulerFactor (s:ℝ):ℕ→*ℝ where
 toFun n:=((n:ℝ)^s)⁻¹
 map_one':=by simp
 map_mul' a b:=by simp [Real.mul_rpow,mul_comm]
theorem eulerSmall {s:ℝ} (hs:0<s) {p:ℕ} (hp:p.Prime) :
   ‖eulerFactor s p‖<1:=by
 have h:1<(p:ℝ)^s:=Real.one_lt_rpow (by exact_mod_cast hp.one_lt) hs
 change ‖((p:ℝ)^s)⁻¹‖<1
 rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
 exact inv_lt_one_of_one_lt₀ h
theorem harmonic_product (n:ℕ) :
   log n≤∏ p∈Nat.primesLE n,(1 - (p:ℝ)⁻¹)⁻¹:=by
 have h:=(EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
   (f:=eulerFactor 1) (fun hp=> eulerSmall zero_lt_one hp) (n+1)).2
 simp only [eulerFactor,MonoidHom.coe_mk,OneHom.coe_mk,Real.rpow_one] at h
 have hl:=log_le_harmonic_floor n (Nat.cast_nonneg n)
 rw [Nat.floor_natCast,harmonic_eq_sum_Icc,Rat.cast_sum] at hl
 simp only [Rat.cast_inv,Rat.cast_natCast] at hl
 refine hl.trans ?_
 rw [Nat.primesLE,←h.tsum_eq,←Finset.sum_attach]
 let f:↥(Finset.Icc 1 n) ↪ ↥(Nat.smoothNumbers (n+1)):=
   ⟨fun i=> ⟨i.val,Nat.mem_smoothNumbers_of_lt (Finset.mem_Icc.mp i.property).1
     (Nat.lt_succ_of_le (Finset.mem_Icc.mp i.property).2)⟩,
     fun _ _ e=> Subtype.ext (congrArg (fun i:↥(Nat.smoothNumbers (n+1))=> i.val) e)⟩
 have he:=h.summable.sum_le_tsum ((Finset.Icc 1 n).attach.map f) (fun _ _=> by positivity)
 rw [Finset.sum_map] at he
 exact he
def squareTotal:=∑' n:ℕ,1/(n:ℝ)^2
theorem mertens_lower {n:ℕ} (hn:1<n) :
   log (log n)≤reciprocalMass n+2*squareTotal:=by
 have hl:=log_le_log (log_pos (by exact_mod_cast hn)) (harmonic_product n)
 have hp (p:ℕ) (h:p∈Nat.primesLE n):1<(p:ℝ):=by
   exact_mod_cast (Nat.mem_primesLE.mp h).2.one_lt
 rw [Real.log_prod (fun p h=> inv_ne_zero (sub_pos.mpr (inv_lt_one_of_one_lt₀ (hp p h))).ne')] at hl
 have hs:=(Real.summable_one_div_nat_pow.mpr (by decide:1<2)).sum_le_tsum
   (Nat.primesLE n) (fun _ _=> by positivity)
 refine hl.trans (le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left hs (by norm_num:(0:ℝ)≤2)) _))
 rw [reciprocalMass,Finset.mul_sum,←Finset.sum_add_distrib]
 refine Finset.sum_le_sum fun p h=> ?_
 have h₂:(2:ℝ)≤p:=by exact_mod_cast (Nat.mem_primesLE.mp h).2.two_le
 have h₁:(0:ℝ)<p:=by linarith
 have h₃:=sub_pos.mpr (inv_lt_one_of_one_lt₀ (hp p h))
 refine (log_le_sub_one_of_pos (inv_pos.mpr h₃)).trans ?_
 rw [show (1 - (p:ℝ)⁻¹)⁻¹=p/((p:ℝ)-1) by field_simp]
 have h₄:0<(p:ℝ)-1:=by linarith
 field_simp
 linarith
theorem mass_comparison (n:ℕ) {s:ℝ} (hs:1<s) :
   reciprocalMass n≤log (∑' m:ℕ,1/(m:ℝ)^s) +
     (s - 1)*∑ p∈Nat.primesLE n,log p/p:=by
 have hs':0<s:=zero_lt_one.trans hs
 have h:=(EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
   (f:=eulerFactor s) (fun hp=> eulerSmall hs' hp) (n+1)).2
 have hu:=Summable.tsum_subtype_le (eulerFactor s) (Nat.smoothNumbers (n+1))
   (fun a=> by change 0≤((a:ℝ)^s)⁻¹; positivity) (Real.summable_nat_rpow_inv.mpr hs)
 rw [h.tsum_eq] at hu
 have hp (p:ℕ) (h:p∈Nat.primesLE n):0<1 - eulerFactor s p:=
   sub_pos.mpr ((le_abs_self _).trans_lt (eulerSmall hs' (Nat.mem_primesLE.mp h).2))
 have hl:=log_le_log (Finset.prod_pos (fun p h=> inv_pos.mpr (hp p h))) hu
 rw [Real.log_prod (fun p h=> (inv_pos.mpr (hp p h)).ne')] at hl
 simp only [one_div]
 refine le_trans ?_ (add_le_add_left hl _)
 rw [reciprocalMass,Finset.mul_sum,←Finset.sum_add_distrib]
 refine Finset.sum_le_sum fun p h=> ?_
 have h₁:0<(p:ℝ):=by exact_mod_cast (Nat.mem_primesLE.mp h).2.pos
 have h₂:=log_le_sub_one_of_pos (hp p h)
 have h₃:=log_le_sub_one_of_pos (Real.rpow_pos_of_pos h₁ (1-s))
 rw [log_rpow h₁,Real.rpow_sub h₁,Real.rpow_one] at h₃
 have h₄:=div_le_div_of_nonneg_right h₃ h₁.le
 rw [sub_div,div_right_comm (p:ℝ),div_self h₁.ne'] at h₄
 rw [log_inv]
 change (p:ℝ)⁻¹≤-log (1 - ((p:ℝ)^s)⁻¹)+_
 change log (1 - ((p:ℝ)^s)⁻¹)≤1 - ((p:ℝ)^s)⁻¹ - 1 at h₂
 simp only [div_eq_mul_inv] at h₄ ⊢
 linarith
theorem mertens_upper:∀ᶠ n:ℕ in atTop,
   reciprocalMass n≤log (log n)+(log 2+2):=by
 have ht:=tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
 have hd:Tendsto (fun n:ℕ=> 1+1/log n) atTop (𝓝[>] 1):=by
   refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
   · simpa using ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop ht).const_add 1
   · filter_upwards [ht.eventually_gt_atTop 0] with n hn
     exact lt_add_of_pos_right _ (one_div_pos.mpr hn)
 filter_upwards [(tendsto_sub_mul_tsum_nat_rpow.comp hd).eventually
   (gt_mem_nhds (show (1:ℝ)<2 by norm_num)),ht.eventually_gt_atTop 0,
   eventually_gt_atTop 1] with n hn hl hn'
 change 0<log n at hl
 let s:=1+1/log n
 have hs:1<s:=lt_add_of_pos_right _ (by positivity)
 let Z:=∑' m:ℕ,1/(m:ℝ)^s
 change (s - 1)*Z<2 at hn
 have he:s - 1=1/log n:=by unfold s; ring
 rw [he,one_div,inv_mul_eq_div] at hn
 have hz:log Z≤log 2+log (log n):=by
   have hp:0<Z:=by
     apply Summable.tsum_pos (i:=1)
     · simp
     · simp only [one_div]
       exact Real.summable_nat_rpow_inv.mpr hs
     · intro i; positivity
   rw [←log_mul (by norm_num) hl.ne']
   exact log_le_log hp ((div_lt_iff₀ hl).mp hn).le
 refine (mass_comparison n hs).trans ?_
 have hw:=mul_le_mul_of_nonneg_left (log_weight_bound (zero_lt_one.trans hn')) (sub_pos.mpr hs).le
 rw [he,show 1/log n*(2*log n)=2 by field_simp] at hw
 unfold Z at hz
 linarith
theorem mertens:∀ᶠ n:ℕ in atTop,
   |reciprocalMass n - log (log n)|≤|2*squareTotal|+|log 2+2|:=by
 filter_upwards [mertens_upper,eventually_gt_atTop 1] with n hu hn
 exact abs_le.mpr ⟨by linarith [mertens_lower hn,le_abs_self (2*squareTotal),abs_nonneg (log 2+2)],
   by linarith [le_abs_self (log 2+2),abs_nonneg (2*squareTotal)]⟩
def tailCoeff {X:ℕ} (Y:ℕ) (i:Signed X):ℂ:=
 if i.1.val∈Nat.primesLE Y then 0 else coeff i
theorem tail_sum {X Y:ℕ} (h:Y≤X) (t:ℝ) :
   poly (@num X) den (tailCoeff Y) t=((primeSum X t - primeSum Y t:ℝ):ℂ):=by
 rw [primeSum,primeSum,←Finset.sum_sdiff_eq_sub (Nat.primesLE_mono h),
   Finset.sdiff_eq_filter,Finset.sum_filter,Complex.ofReal_sum,←Finset.sum_attach,
   poly,Fintype.sum_prod_type]
 refine Finset.sum_congr rfl fun p _=> ?_
 rw [Fintype.sum_bool]
 by_cases hp:p.val∈Nat.primesLE Y
 · simp [tailCoeff,hp]
 simp only [tailCoeff,hp,if_false,not_false_eq_true,if_true,
   Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_sin,Complex.sin,
   num,den,coeff,wave,Bool.false_eq_true,Nat.cast_one,
   log_one,sub_zero,zero_sub,Complex.ofReal_neg,Complex.ofReal_mul]
 have eq₁:(t:ℂ)*↑(log p.val)*Complex.I=Complex.I*↑(log p.val)*t:=by ring
 have eq₂:-((t:ℂ)*↑(log p.val))*Complex.I=Complex.I*-↑(log p.val)*t:=by ring
 rw [eq₁,eq₂]
 ring
theorem diag_two {ι:Type} [Fintype ι] (a b:ι→ℕ) (c:ι→ℂ) :
   diag a b c 2=∑ i,∑ j,if a i*a j=b i*b j then c i*c j else 0:=by
 let e:(Fin 2→ι) ≃ ι×ι:=
   ⟨fun w=> (w 0,w 1),fun p=> ![p.1,p.2],fun w=> by funext i; fin_cases i <;> rfl,
     fun _=> rfl⟩
 rw [diag,←Fintype.sum_prod_type' (fun i j=> if a i*a j=b i*b j then c i*c j else 0)]
 exact Fintype.sum_equiv e _ _ (fun w=> by simp only [Fin.prod_univ_two]; rfl)
theorem pair_unique {X:ℕ} (i j:Signed X) :
   num i*num j=den i*den j↔j=(i.1,!i.2):=by
 rcases i with ⟨p,b⟩
 rcases j with ⟨q,d⟩
 have hp:=(Nat.mem_primesLE.mp p.property).2.one_lt
 have hq:=(Nat.mem_primesLE.mp q.property).2.one_lt
 have h:1<p.val*q.val:=one_lt_mul_of_lt_of_le hp hq.le
 cases b <;> cases d <;> simp only [num,den,Bool.false_eq_true,if_false,if_true,
   Bool.not_true,Bool.not_false,one_mul,mul_one,Prod.mk.injEq,Subtype.val_inj] <;> grind
theorem tail_diag {X Y:ℕ} (h:Y≤X) :
   diag (@num X) den (tailCoeff Y) 2 =
     (((reciprocalMass X - reciprocalMass Y)/2:ℝ):ℂ):=by
 rw [diag_two,reciprocalMass,reciprocalMass,←Finset.sum_sdiff_eq_sub (Nat.primesLE_mono h),
   Finset.sdiff_eq_filter,Finset.sum_filter,Finset.sum_div,Complex.ofReal_sum,
   ← Finset.sum_attach (Nat.primesLE X)]
 simp_rw [pair_unique,Finset.sum_ite_eq',Finset.mem_univ,if_true]
 rw [Fintype.sum_prod_type]
 refine Finset.sum_congr rfl fun p _=> ?_
 rw [Fintype.sum_bool]
 by_cases hp:p.val∈Nat.primesLE Y
 · simp [tailCoeff,hp]
 simp only [tailCoeff,hp,if_false,not_false_eq_true,if_true,coeff,Bool.not_true,
   Bool.false_eq_true,Bool.not_false,Complex.ofReal_div,Complex.ofReal_inv,Complex.ofReal_ofNat]
 have he:(↑(√(p.val:ℝ)):ℂ)^2=↑(p.val:ℝ):=by
   rw [←Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
 rw [←he]
 ring_nf
 simp [Complex.I_sq]
 ring
theorem tail_moment_error {X Y:ℕ} (h:Y≤X) {T:ℝ} (ht:0<T) :
   |(∫ t in T..2*T,(primeSum X t - primeSum Y t)^2) -
     T*((reciprocalMass X - reciprocalMass Y)/2)|≤8*(X:ℝ)^4:=by
 have hc (i:Signed X):‖tailCoeff Y i‖≤1:=by
   unfold tailCoeff
   split
   · simp
   · exact (signed_bound i).2.2.2.2
 have he:=moment_error (@num X) den (tailCoeff Y) X
   (fun i=> (signed_bound i).1) (fun i=> (signed_bound i).2.1)
   (fun i=> (signed_bound i).2.2.1) (fun i=> (signed_bound i).2.2.2.1) hc 2 T
 have ht':T≤2*T:=by linarith
 simp_rw [tail_sum h,←Complex.ofReal_pow] at he
 rw [intervalIntegral.integral_of_le ht',integral_complex_ofReal,tail_diag h,
   ← Complex.ofReal_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at he
 rw [intervalIntegral.integral_of_le ht']
 refine he.trans ?_
 have hcard:(Nat.primesLE X).card≤X:=by
   have hsub:Nat.primesLE X ⊆ Finset.Icc 1 X:=fun p hp=>
     Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos,(Nat.mem_primesLE.mp hp).1⟩
   simpa using Finset.card_le_card hsub
 simp only [Signed,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,Nat.cast_mul,
   Nat.cast_ofNat]
 calc
   _≤((X:ℝ)*2)^2*(2*(X:ℝ)^2):=by gcongr
   _=_:=by ring
theorem tail_limit {X Y:ℝ→ℕ}
   (h:∀ᶠ t in atTop,Y t≤X t∧(X t:ℝ)^4≤t)
   (hx:Tendsto (fun t=> reciprocalMass (X t)/log (log t)) atTop (𝓝 1))
   (hy:Tendsto (fun t=> reciprocalMass (Y t)/log (log t)) atTop (𝓝 1)) :
   Tendsto (fun T=> (∫ t in T..2*T,(primeSum (X T) t - primeSum (Y T) t)^2) /
     (T*log (log T))) atTop (𝓝 0):=by
 have he:=((hx.sub hy).div_const 2).add ((tendsto_const_nhds (x:=(8:ℝ))).div_atTop
   (tendsto_log_atTop.comp tendsto_log_atTop))
 rw [sub_self,zero_div,add_zero] at he
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
 · filter_upwards [eventually_gt_atTop 0,
     (tendsto_log_atTop.comp tendsto_log_atTop).eventually_gt_atTop 0] with T ht hl
   exact div_nonneg (intervalIntegral.integral_nonneg (by linarith)
     (fun _ _=> sq_nonneg _)) (mul_pos ht hl).le
 · filter_upwards [h,eventually_gt_atTop 0,
     (tendsto_log_atTop.comp tendsto_log_atTop).eventually_gt_atTop 0] with T hh ht hl
   have hu:=(abs_le.mp (tail_moment_error hh.1 ht)).2
   change 0<log (log T) at hl
   rw [div_le_iff₀ (mul_pos ht hl)]
   simp only [Function.comp_apply]
   field_simp
   nlinarith only [hu,hh.2]
def shortCut (t:ℝ):=⌊exp (log t/log (log t))⌋₊
def longCut (t:ℝ):=⌊exp (log t/100)⌋₊
theorem ll_top:Tendsto (fun t=> log (log t)) atTop atTop:=
 tendsto_log_atTop.comp tendsto_log_atTop
theorem shortExponent_top :
   Tendsto (fun t=> log t/log (log t)) atTop atTop:=by
 have hp:Tendsto (fun t=> log (log t)/log t) atTop (𝓝[>] 0):=by
   refine tendsto_nhdsWithin_iff.mpr
     ⟨isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_atTop,?_⟩
   filter_upwards [ll_top.eventually_gt_atTop 0,tendsto_log_atTop.eventually_gt_atTop 0]
     with t ht hl using div_pos ht hl
 simpa [Pi.inv_def] using! hp.inv_tendsto_nhdsGT_zero
theorem floor_mass_limit {v:ℝ→ℝ} (hv:Tendsto v atTop atTop)
   (hl:Tendsto (fun t=> log (v t)/log (log t)) atTop (𝓝 1)) :
   Tendsto (fun t=> reciprocalMass ⌊exp (v t)⌋₊/log (log t)) atTop (𝓝 1):=by
 let C:=|2*squareTotal|+|log 2+2|
 have he:∀ᶠ t in atTop,
     log (v t) - (log 2+C)≤reciprocalMass ⌊exp (v t)⌋₊ ∧
     reciprocalMass ⌊exp (v t)⌋₊≤log (v t)+C:=by
   have ht:=tendsto_exp_atTop.comp hv
   filter_upwards [(tendsto_nat_floor_atTop.comp ht).eventually mertens,
     hv.eventually_gt_atTop (2*log 2),ht.eventually_gt_atTop 2] with t hm hv' he'
   change 2<exp (v t) at he'
   have hp:0<v t:=by linarith [log_pos (show (1:ℝ)<2 by norm_num)]
   have hl':exp (v t)/2≤(⌊exp (v t)⌋₊:ℝ):=by linarith [Nat.lt_floor_add_one (exp (v t))]
   have h₁:=log_le_log (by positivity) hl'
   rw [log_div (by positivity) (by norm_num),log_exp] at h₁
   have h₂:=log_le_log (by linarith:0<(⌊exp (v t)⌋₊:ℝ)) (Nat.floor_le (exp_pos _).le)
   rw [log_exp] at h₂
   have h₃:=log_le_log (show 0<v t/2 by positivity)
     (show v t/2≤log ⌊exp (v t)⌋₊ by linarith)
   rw [log_div hp.ne' (by norm_num)] at h₃
   have h₄:=log_le_log (by linarith) h₂
   change |reciprocalMass ⌊exp (v t)⌋₊ - log (log ⌊exp (v t)⌋₊)|≤C at hm
   constructor <;> linarith [abs_le.mp hm]
 have h₁:=hl.sub ((tendsto_const_nhds (x:=log 2+C)).div_atTop ll_top)
 have h₂:=hl.add ((tendsto_const_nhds (x:=C)).div_atTop ll_top)
 rw [sub_zero] at h₁
 rw [add_zero] at h₂
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
 · filter_upwards [he,ll_top.eventually_gt_atTop 0] with t ht hp
   rw [←sub_div]
   exact div_le_div_of_nonneg_right ht.1 hp.le
 · filter_upwards [he,ll_top.eventually_gt_atTop 0] with t ht hp
   rw [←add_div]
   exact div_le_div_of_nonneg_right ht.2 hp.le
theorem short_mass:Tendsto (fun t=> reciprocalMass (shortCut t)/log (log t))
   atTop (𝓝 1):=by
 apply floor_mass_limit shortExponent_top
 have he:=(tendsto_const_nhds (x:=(1:ℝ))).sub (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ll_top)
 rw [sub_zero] at he
 apply he.congr'
 filter_upwards [ll_top.eventually_gt_atTop 0,tendsto_log_atTop.eventually_gt_atTop 0] with t ht hp
 rw [log_div hp.ne' ht.ne',sub_div,div_self ht.ne']
 rfl
theorem long_mass:Tendsto (fun t=> reciprocalMass (longCut t)/log (log t))
   atTop (𝓝 1):=by
 apply floor_mass_limit (tendsto_log_atTop.atTop_div_const (by norm_num:(0:ℝ)<100))
 have he:=(tendsto_const_nhds (x:=(1:ℝ))).sub ((tendsto_const_nhds (x:=log 100)).div_atTop ll_top)
 rw [sub_zero] at he
 apply he.congr'
 filter_upwards [ll_top.eventually_gt_atTop 0,tendsto_log_atTop.eventually_gt_atTop 0] with t ht hp
 rw [log_div hp.ne' (by norm_num),sub_div,div_self ht.ne']
theorem short_small (k:ℕ) :
   Tendsto (fun t=> (shortCut t:ℝ)^k/t) atTop (𝓝 0):=by
 have he:=tendsto_exp_neg_atTop_nhds_zero.comp
   (tendsto_log_atTop.atTop_div_const (show (0:ℝ)<2 by norm_num))
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
 · filter_upwards [eventually_gt_atTop 0] with t ht using by positivity
 filter_upwards [ll_top.eventually_gt_atTop (2*k),eventually_gt_atTop 1] with t hk ht
 have hp:=log_pos ht
 have hp':0<log (log t):=by linarith [Nat.cast_nonneg (α:=ℝ) k]
 apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
   (Nat.floor_le (exp_pos _).le) k) (by linarith:(0:ℝ)≤t)).trans
 rw [←Real.exp_nat_mul,div_le_iff₀ (by linarith:(0:ℝ)<t)]
 conv_rhs=> rhs; rw [←Real.exp_log (by linarith:(0:ℝ)<t)]
 simp only [Function.comp_apply,←Real.exp_add,Real.exp_le_exp]
 field_simp
 nlinarith
theorem prime_tail :
   Tendsto (fun T=> (∫ t in T..2*T,(primeSum (longCut T) t - primeSum (shortCut T) t)^2) /
     (T*log (log T))) atTop (𝓝 0):=by
 refine tail_limit ?_ long_mass short_mass
 filter_upwards [ll_top.eventually_ge_atTop 100,eventually_gt_atTop 1] with t hl ht
 have hp:=log_pos ht
 constructor
 · exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hp.le (by norm_num) hl))
 · refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (exp_pos _).le) 4).trans ?_
   rw [←Real.exp_nat_mul,←Real.le_log_iff_exp_le (zero_lt_one.trans ht)]
   norm_num
   linarith
theorem short_rpow {T:ℝ} (ht:0<T) :
   shortCut T=⌊T^(1/log (log T))⌋₊:=by
 rw [shortCut,Real.rpow_def_of_pos ht]
 simp [div_eq_mul_inv]
theorem long_rpow {T:ℝ} (ht:0<T) :
   longCut T=⌊T^(1/(100:ℝ))⌋₊:=by
 rw [longCut,Real.rpow_def_of_pos ht]
 simp [div_eq_mul_inv]
theorem short_top:Tendsto shortCut atTop atTop:=
 tendsto_nat_floor_atTop.comp (tendsto_exp_atTop.comp shortExponent_top)
section
variable {X k:ℕ}
def mate (i:Signed X):Signed X:=(i.1,!i.2)
theorem mate_invol (i:Signed X):mate (mate i)=i:=by simp [mate]
def weight (i:Signed X):ℝ:=‖coeff i‖^2
theorem weight_pos (i:Signed X):0≤weight i:=sq_nonneg _
theorem weight_le (i:Signed X):weight i≤1:=
 pow_le_one₀ (norm_nonneg _) (signed_bound i).2.2.2.2
theorem coeff_pair (i:Signed X):coeff i*coeff (mate i)=(weight i:ℂ):=by
 have h:coeff (mate i)=(starRingEnd ℂ) (coeff i):=by
   rcases i with ⟨p,b⟩
   cases b <;> simp [mate,coeff,map_ofNat]
 rw [h,Complex.mul_conj,weight,Complex.normSq_eq_norm_sq]
theorem weight_sum (X:ℕ):∑ i:Signed X,weight i=reciprocalMass X/2:=by
 have h:=tail_diag (Nat.zero_le X)
 rw [diag_two] at h
 simp only [tailCoeff,Nat.primesLE_zero,Finset.notMem_empty,if_false,pair_unique,
   Finset.sum_ite_eq',Finset.mem_univ,if_true,←mate.eq_def,coeff_pair] at h
 apply Complex.ofReal_injective
 simpa [reciprocalMass,Nat.primesLE_zero] using h
abbrev Word (X k:ℕ):=Fin k→Signed X
def term (w:Word X k):ℂ:=
 if (∏ j,num (w j))=∏ j,den (w j) then ∏ j,coeff (w j) else 0
def prepend (i:Signed X) (w:Word X k):Word X (k+1):=
 Fin.cons (α:=fun _=> Signed X) i w
theorem has_mate {i:Signed X} {w:Word X k} (h:term (prepend i w)≠0) :
   ∃ j,w j=mate i:=by
 have he:num i*(∏ j,num (w j))=den i*(∏ j,den (w j)):=by
   simp only [term,Fin.prod_univ_succ,prepend,Fin.cons_zero,Fin.cons_succ] at h
   exact of_not_not fun hn=> h (if_neg hn)
 rcases i with ⟨p,b⟩
 have hp:=(Nat.mem_primesLE.mp p.property).2
 cases b
 · change 1*_=p.val*_ at he
   rw [one_mul] at he
   have hd:p.val∣∏ j,num (w j):=he.symm ▸ dvd_mul_right _ _
   obtain ⟨j,_,hj⟩:=(hp.prime.dvd_finsetProd_iff _).mp hd
   refine ⟨j,?_⟩
   rcases hw:w j with ⟨q,b⟩
   rw [hw] at hj
   cases b
   · exact (hp.not_dvd_one hj).elim
   · have eq:p=q:=Subtype.ext ((Nat.prime_dvd_prime_iff_eq hp
       (Nat.mem_primesLE.mp q.property).2).mp hj)
     subst q
     rfl
 · change p.val*_=1*_ at he
   rw [one_mul] at he
   have hd:p.val∣∏ j,den (w j):=he ▸ dvd_mul_right _ _
   obtain ⟨j,_,hj⟩:=(hp.prime.dvd_finsetProd_iff _).mp hd
   refine ⟨j,?_⟩
   rcases hw:w j with ⟨q,b⟩
   rw [hw] at hj
   cases b
   · have eq:p=q:=Subtype.ext ((Nat.prime_dvd_prime_iff_eq hp
       (Nat.mem_primesLE.mp q.property).2).mp hj)
     subst q
     rfl
   · exact (hp.not_dvd_one hj).elim
theorem erase_pair (i:Signed X) (w:Word X (k+1)) (j:Fin (k+1)) (hj:w j=mate i) :
   term (prepend i w)=(weight i:ℂ)*term (fun l=> w (j.succAbove l)):=by
 have he:=(pair_unique i (w j)).mpr hj
 have hp:=(signed_bound i).1.trans_le (Nat.le_mul_of_pos_right _ (signed_bound (w j)).1)
 simp only [term,prepend,Fin.prod_univ_succ (n:=k+1),Fin.cons_zero,Fin.cons_succ]
 rw [Fin.prod_univ_succAbove (fun l=> num (w l)) j,
   Fin.prod_univ_succAbove (fun l=> den (w l)) j,
   Fin.prod_univ_succAbove (fun l=> coeff (w l)) j,←mul_assoc,←mul_assoc,←mul_assoc,
   ← he]
 simp only [Nat.mul_right_inj hp.ne']
 rw [hj,coeff_pair,mul_ite,mul_zero]
theorem term_real (w:Word X k):0≤(term w).re∧(term w).im=0:=by
 induction k using Nat.strong_induction_on with
 | h k ih=>
   cases k with
   | zero=> simp [term]
   | succ k=>
     let i:=w 0
     let v:Word X k:=fun j=> w j.succ
     have he:w=prepend i v:=by
       funext j
       cases j using Fin.cases <;> simp [prepend,i,v]
     rw [he]
     by_cases hz:term (prepend i v)=0
     · simp [hz]
     obtain ⟨j,hj⟩:=has_mate hz
     cases k with
     | zero=> exact Fin.elim0 j
     | succ k=>
       rw [erase_pair i v j hj]
       obtain ⟨hr,hi⟩:=ih k (by omega) (fun l=> v (j.succAbove l))
       simp [Complex.mul_re,Complex.mul_im,hi,mul_nonneg (weight_pos i) hr]
def diagonal (X k:ℕ):=∑ w:Word X k,(term w).re
theorem diag_real (X k:ℕ):diag (@num X) den coeff k=(diagonal X k:ℂ):=by
 change (∑ w:Word X k,term w)=_
 rw [diagonal,Complex.ofReal_sum]
 refine Finset.sum_congr rfl fun w _=> ?_
 exact Complex.ext (by simp) (by simp [(term_real w).2])
theorem diagonal_nn (X k:ℕ):0≤diagonal X k:=
 Finset.sum_nonneg fun _ _=> (term_real _).1
end
section
variable {X k:ℕ}
def allowed (b:Bool) (i:Signed X) (v:Word X k):=
 if b=true∧(∃ l,v l=mate i) then (0:ℝ) else 1
def score (b:Bool) (i:Signed X) (w:Word X (k+1)) (j:Fin (k+1)):=
 if w j=mate i then
   allowed b i (fun l=> w (j.succAbove l))*(term (prepend i w)).re else 0
theorem scores_upper (i:Signed X) (w:Word X (k+1)) :
   (term (prepend i w)).re≤∑ j,score false i w j:=by
 by_cases h:term (prepend i w)=0
 · simp [score,h]
 obtain ⟨j,hj⟩:=has_mate h
 have hn (l:Fin (k+1)) (_:l∈Finset.univ):0≤ score false i w l:=by
   simp [score,allowed]
   split
   · exact (term_real _).1
   · exact le_rfl
 simpa [score,hj,allowed] using Finset.single_le_sum hn (Finset.mem_univ j)
theorem scores_lower (i:Signed X) (w:Word X (k+1)) :
   ∑ j,score true i w j≤(term (prepend i w)).re:=by
 by_cases h:term (prepend i w)=0
 · simp [score,h]
 obtain ⟨j,hj⟩:=has_mate h
 rw [Finset.sum_eq_single j]
 · rw [score,if_pos hj]
   unfold allowed
   split
   · simpa using (term_real (prepend i w)).1
   · simp
 · intro l _ hl
   obtain ⟨m,he⟩:=Fin.exists_succAbove_eq hl.symm
   have hv:∃ m,w (l.succAbove m)=mate i:=⟨m,he.symm ▸ hj⟩
   simp [score,allowed,hv]
 · simp
theorem score_sum (b:Bool) (i:Signed X) (j:Fin (k+1)) :
   ∑ w:Word X (k+1),score b i w j =
     ∑ v:Word X k,allowed b i v*weight i*(term v).re:=by
 rw [←Equiv.sum_comp (Fin.insertNthEquiv (fun _=> Signed X) j),Fintype.sum_prod_type]
 rw [Finset.sum_eq_single (mate i)]
 · refine Finset.sum_congr rfl fun v _=> ?_
   let w:Word X (k+1):=j.insertNth (α:=fun _=> Signed X) (mate i) v
   have hj:w j=mate i:=Fin.insertNth_apply_same _ _ _
   have hv:(fun l=> w (j.succAbove l))=v:=by funext l; exact Fin.insertNth_apply_succAbove _ _ _ _
   change score b i w j=_
   rw [score,if_pos hj,erase_pair i w j hj,hv,Complex.mul_re]
   simp [mul_assoc]
 · intro a _ ha
   apply Finset.sum_eq_zero
   intro v _
   simp [score,Fin.insertNthEquiv_apply,ha]
 · simp
theorem sum_scores (X k:ℕ) (b:Bool) :
   (∑ i:Signed X,∑ w:Word X (k+1),∑ j,score b i w j) =
     (k+1:ℝ)*∑ v:Word X k,(∑ i:Signed X,allowed b i v*weight i)*(term v).re:=by
 calc
   _=∑ i:Signed X,(k+1:ℝ) *
       ∑ v:Word X k,allowed b i v*weight i*(term v).re:=by
     refine Finset.sum_congr rfl fun i _=> ?_
     rw [Finset.sum_comm]
     simp_rw [score_sum]
     simp
   _=_:=by
     rw [←Finset.mul_sum,Finset.sum_comm]
     simp_rw [Finset.sum_mul]
theorem allowed_sum (v:Word X k) :
   reciprocalMass X/2 - k≤∑ i:Signed X,allowed true i v*weight i:=by
 have he (i:Signed X):weight i - allowed true i v*weight i ≤
     ∑ l,if i=mate (v l) then (1:ℝ) else 0:=by
   unfold allowed
   split
   · rename_i h
     obtain ⟨l,hl⟩:=h.2
     have h₁:=Finset.single_le_sum (f:=fun j=> if i=mate (v j) then (1:ℝ) else 0)
       (fun _ _=> by split <;> norm_num) (Finset.mem_univ l)
     rw [hl,mate_invol,if_pos rfl] at h₁
     simpa using (weight_le i).trans h₁
   · rw [one_mul,sub_self]
     exact Finset.sum_nonneg fun _ _=> by split <;> norm_num
 have hs:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> he i)
 rw [Finset.sum_sub_distrib,weight_sum,Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
   (f:=fun (i:Signed X) l=> if i=mate (v l) then (1:ℝ) else 0)] at hs
 simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hs
 linarith
theorem diagonal_succ (X k:ℕ) :
   diagonal X (k+2)=∑ i:Signed X,∑ w:Word X (k+1),(term (prepend i w)).re:=by
 rw [diagonal,←Equiv.sum_comp (Fin.consEquiv (fun _=> Signed X)),Fintype.sum_prod_type]
 rfl
theorem diagonal_bounds (X k:ℕ) :
   (k+1:ℝ)*((reciprocalMass X/2 - k)*diagonal X k)≤diagonal X (k+2) ∧
     diagonal X (k+2)≤(k+1:ℝ)*(reciprocalMass X/2*diagonal X k):=by
 rw [diagonal_succ]
 constructor
 · refine le_trans ?_ (Finset.sum_le_sum fun i _=> Finset.sum_le_sum fun w _=> scores_lower i w)
   rw [sum_scores,diagonal,Finset.mul_sum]
   exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _=>
     mul_le_mul_of_nonneg_right (allowed_sum v) (term_real v).1) (by positivity)
 · refine le_trans (Finset.sum_le_sum fun i _=> Finset.sum_le_sum fun w _=> scores_upper i w) ?_
   rw [sum_scores]
   simp [allowed,weight_sum,diagonal,Finset.mul_sum]
theorem diagonal_zero (X:ℕ):diagonal X 0=1:=by
 simp [diagonal,term,Word]
theorem diagonal_one (X:ℕ):diagonal X 1=0:=by
 have h:=prime_diag_odd X 0
 rw [diag_real] at h
 exact_mod_cast h
end
def gaussMoment (k:ℕ):=∫ x:ℝ,x^k ∂gaussianReal 0 1
def gm:=mgf (fun x:ℝ=> x) (gaussianReal 0 1)
theorem gm_deriv (k:ℕ) (x:ℝ) :
   HasDerivAt (iteratedDeriv k gm) (iteratedDeriv (k+1) gm x) x:=by
 rw [iteratedDeriv_succ]
 exact (differentiableAt_iteratedDeriv_mgf (by simp) k).hasDerivAt
theorem gm_zero (k:ℕ):iteratedDeriv k gm 0=gaussMoment k:=
 iteratedDeriv_mgf_zero (by simp) k
theorem gm_first:iteratedDeriv 1 gm=fun x=> x*gm x:=by
 funext x
 rw [iteratedDeriv_one,gm,mgf_fun_id_gaussianReal]
 simp only [zero_mul,zero_add,NNReal.coe_one,one_mul]
 erw [(((hasDerivAt_id' x).pow 2).div_const 2).exp.deriv]
 simp only [Pi.pow_apply]
 ring
theorem gm_next (k:ℕ) :
   iteratedDeriv (k+2) gm=fun x=>
     (k+1:ℝ)*iteratedDeriv k gm x+x*iteratedDeriv (k+1) gm x:=by
 induction k with
 | zero=>
   funext x
   rw [iteratedDeriv_succ,gm_first,iteratedDeriv_zero]
   erw [
     ((hasDerivAt_id' x).mul (show HasDerivAt gm (iteratedDeriv 1 gm x) x by
       simpa only [iteratedDeriv_zero] using gm_deriv 0 x)).deriv,gm_first]
   simp
 | succ k ih=>
   funext x
   rw [show k+1+2=(k+2)+1 by omega,iteratedDeriv_succ]
   conv_lhs=> rw [ih]
   erw [
     (((gm_deriv k x).const_mul (k+1:ℝ)).add ((hasDerivAt_id' x).mul (gm_deriv (k+1) x))).deriv]
   push_cast
   ring
theorem gauss_next (k:ℕ):gaussMoment (k+2)=(k+1:ℝ)*gaussMoment k:=by
 rw [←gm_zero,gm_next]
 simp [gm_zero]
def primeScale (t:ℝ):=√(log (log t)/2)
theorem scale_top:Tendsto primeScale atTop atTop:=
 tendsto_sqrt_atTop.comp (ll_top.atTop_div_const (by norm_num))
theorem diag_scaled (k:ℕ) :
   Tendsto (fun t=> diagonal (shortCut t) k/primeScale t^k) atTop (𝓝 (gaussMoment k)):=by
 induction k using Nat.twoStepInduction with
 | zero=>
   simp [diagonal_zero,gaussMoment]
 | one=>
   rw [←gm_zero,gm_first]
   simp [diagonal_one]
 | more k ih _=>
   have he:=short_mass.sub ((tendsto_const_nhds (x:=2*(k:ℝ))).div_atTop ll_top)
   rw [sub_zero] at he
   have h₁:=(he.mul ih).const_mul (k+1:ℝ)
   have h₂:=(short_mass.mul ih).const_mul (k+1:ℝ)
   rw [one_mul,←gauss_next] at h₁ h₂
   apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
   · filter_upwards [ll_top.eventually_gt_atTop 0,scale_top.eventually_gt_atTop 0] with t ht hp
     have hb:=(diagonal_bounds (shortCut t) k).1
     rw [pow_add,show primeScale t^2=log (log t)/2 from Real.sq_sqrt (by positivity)]
     field_simp
     linarith
   · filter_upwards [ll_top.eventually_gt_atTop 0,scale_top.eventually_gt_atTop 0] with t ht hp
     have hb:=(diagonal_bounds (shortCut t) k).2
     rw [pow_add,show primeScale t^2=log (log t)/2 from Real.sq_sqrt (by positivity)]
     field_simp
     linarith
theorem moment_real_error (X k:ℕ) {T:ℝ} (ht:0<T) :
   |(∫ t in T..2*T,(primeSum X t)^k) - T*diagonal X k| ≤
     2^(k+1)*(X:ℝ)^(2*k):=by
 have he:=prime_moment_error X k T
 have ht':T≤2*T:=by linarith
 simp_rw [←Complex.ofReal_pow] at he
 rw [intervalIntegral.integral_of_le ht',integral_complex_ofReal,diag_real,←Complex.ofReal_mul,
   ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at he
 rw [intervalIntegral.integral_of_le ht']
 refine he.trans ?_
 have hcard:(Nat.primesLE X).card≤X:=by
   have hsub:Nat.primesLE X ⊆ Finset.Icc 1 X:=fun p hp=>
     Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos,(Nat.mem_primesLE.mp hp).1⟩
   simpa using Finset.card_le_card hsub
 calc
   _≤((X:ℝ)*2)^k*(2*(X:ℝ)^k):=by gcongr
   _=_:=by rw [mul_pow,pow_succ,mul_comm 2 k,pow_mul]; ring
def proxy (T t:ℝ):=primeSum (shortCut T) t/primeScale T
theorem proxy_moment_at {a:ℝ} (ha:0<a) (k:ℕ) :
   Tendsto (fun T=> (∫ t in a*T..2*(a*T),proxy T t^k)/(a*T)) atTop (𝓝 (gaussMoment k)):=by
 have he:Tendsto (fun T=> 2^(k+1)*((shortCut T:ℝ)^(2*k)/(a*T))) atTop (𝓝 0):=by
   have h:=((short_small (2*k)).div_const a).const_mul ((2:ℝ)^(k+1))
   rw [zero_div,mul_zero] at h
   exact h.congr fun t=> by rw [div_div,mul_comm t a]
 have h₁:=(diag_scaled k).sub he
 have h₂:=(diag_scaled k).add he
 rw [sub_zero] at h₁
 rw [add_zero] at h₂
 have hb:∀ᶠ T in atTop,
     |(∫ t in a*T..2*(a*T),proxy T t^k)/(a*T) - diagonal (shortCut T) k/primeScale T^k| ≤
     2^(k+1)*((shortCut T:ℝ)^(2*k)/(a*T)):=by
   filter_upwards [eventually_gt_atTop 0,scale_top.eventually_ge_atTop 1] with T ht hp
   have hp':0<primeScale T:=by linarith
   simp_rw [proxy,div_pow,intervalIntegral.integral_div]
   rw [div_right_comm,←sub_div,abs_div,abs_of_pos (pow_pos hp' k)]
   refine (div_le_self (abs_nonneg _) (one_le_pow₀ hp)).trans ?_
   rw [show (∫ x in a*T..2*(a*T),primeSum (shortCut T) x^k)/(a*T) - diagonal (shortCut T) k=((∫ x in a*T..2*(a*T),primeSum (shortCut T) x^k) - a*T*diagonal (shortCut T) k)/(a*T) by field_simp,abs_div,abs_of_pos (mul_pos ha ht),←mul_div_assoc]
   simpa [mul_comm] using div_le_div_of_nonneg_right (moment_real_error (shortCut T) k (mul_pos ha ht)) (mul_pos ha ht).le
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
 · filter_upwards [hb] with T hT
   linarith [(abs_le.mp hT).1]
 · filter_upwards [hb] with T hT
   linarith [(abs_le.mp hT).2]
theorem proxy_moment (k:ℕ) :
   Tendsto (fun T=> (∫ t in T..2*T,proxy T t^k)/T) atTop (𝓝 (gaussMoment k)):=by
 simpa only [one_mul] using proxy_moment_at zero_lt_one k
def timeMeasure (T:ℝ):Measure ℝ:=
 ENNReal.ofReal (max T 1)⁻¹•volume.restrict (Ioc (max T 1) (2*max T 1))
theorem time_prob (T:ℝ):IsProbabilityMeasure (timeMeasure T):=by
 have hp:0< max T 1:=lt_max_of_lt_right zero_lt_one
 constructor
 rw [timeMeasure,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
   volume_Ioc,show 2*max T 1 - max T 1=max T 1 by ring,ENNReal.ofReal_inv_of_pos hp]
 exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
theorem time_integral {T:ℝ} (ht:1≤T) (f:ℝ→ℝ) :
   (∫ t,f t ∂timeMeasure T)=(∫ t in T..2*T,f t)/T:=by
 rw [timeMeasure,max_eq_left ht,integral_smul_measure,ENNReal.toReal_ofReal
   (inv_nonneg.mpr (zero_le_one.trans ht)),smul_eq_mul,inv_mul_eq_div,
   intervalIntegral.integral_of_le (by linarith)]
theorem time_lp {f:ℝ→ℝ} (hf:Continuous f) (T:ℝ) (k:ENNReal) :
   MemLp f k (timeMeasure T):=by
 obtain ⟨C,hC⟩:=(isCompact_Icc (a:=max T 1) (b:=2*max T 1)).exists_bound_of_continuousOn
   hf.continuousOn
 apply MemLp.smul_measure _ ENNReal.ofReal_ne_top
 apply MemLp.of_bound hf.aestronglyMeasurable C
 filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
 exact hC x ⟨hx.1.le,hx.2⟩
theorem prime_cont (X:ℕ):Continuous (primeSum X):=by
 unfold primeSum
 fun_prop
theorem proxy_cont (T:ℝ):Continuous (proxy T):=
 (prime_cont _).div_const _
def sineProxy (T t:ℝ):=-proxy T t
def longProxy (T t:ℝ):=-(primeSum (longCut T) t/primeScale T)
theorem sine_cont (T:ℝ):Continuous (sineProxy T):=(proxy_cont T).neg
def sineLaw (a T:ℝ):ProbabilityMeasure ℝ:=
 letI:=time_prob (a*T)
 ⟨(timeMeasure (a*T)).map (sineProxy T),
   Measure.isProbabilityMeasure_map (sine_cont T).aemeasurable⟩
theorem sine_lp (a T:ℝ) (k:ℕ):MemLp id k (sineLaw a T:Measure ℝ):=
 (memLp_map_measure_iff aestronglyMeasurable_id (sine_cont T).aemeasurable).mpr
   (time_lp (sine_cont T) (a*T) _)
theorem gauss_neg (k:ℕ):(-1:ℝ)^k*gaussMoment k=gaussMoment k:=by
 induction k using Nat.twoStepInduction with
 | zero=> simp
 | one=> rw [←gm_zero,gm_first]; simp
 | more k ih _=>
   rw [gauss_next,pow_add]
   linear_combination ((k:ℝ)+1)*ih
theorem sine_moment {a:ℝ} (ha:0<a) (k:ℕ) :
   Tendsto (fun T=> ∫ x:ℝ,x^k ∂(sineLaw a T:Measure ℝ)) atTop (𝓝 (gaussMoment k)):=by
 have he:=(proxy_moment_at ha k).const_mul ((-1:ℝ)^k)
 rw [gauss_neg] at he
 apply he.congr'
 filter_upwards [(tendsto_id.const_mul_atTop ha).eventually_ge_atTop 1] with T ht
 change _=∫ x:ℝ,x^k ∂(timeMeasure (a*T)).map (sineProxy T)
 rw [integral_map (sine_cont T).aemeasurable (by fun_prop),time_integral (show 1≤a*T from ht)]
 simp_rw [sineProxy,←neg_one_mul (proxy T _),mul_pow,intervalIntegral.integral_const_mul,
   mul_div_assoc]
theorem short_clt_at {a:ℝ} (ha:0<a) (x:ℝ) :
   Tendsto (fun T=> (timeMeasure (a*T)).real {t | sineProxy T t≤x}) atTop (𝓝 (Phi x)):=by
 apply tendsto_iff_seq_tendsto.mpr
 intro T ht
 have he:=cdf_of_moments (fun n=> sineLaw a (T n)) (fun n=> sine_lp a (T n))
   (fun k=> (sine_moment ha k).comp ht) x
 apply he.congr
 intro n
 exact map_measureReal_apply (sine_cont (T n)).measurable measurableSet_Iic
theorem short_clt (x:ℝ) :
   Tendsto (fun T=> (timeMeasure T).real {t | sineProxy T t≤x}) atTop (𝓝 (Phi x)):=by
 simpa only [one_mul] using short_clt_at zero_lt_one x
theorem proxy_L2:Tendsto (fun T=>
   ∫ t,(sineProxy T t - longProxy T t)^2 ∂timeMeasure T) atTop (𝓝 0):=by
 have he:=prime_tail.const_mul 2
 rw [mul_zero] at he
 apply he.congr'
 filter_upwards [eventually_ge_atTop 1,ll_top.eventually_gt_atTop 0] with T ht hl
 have eq (t:ℝ):(sineProxy T t - longProxy T t)^2 =
     (primeSum (longCut T) t - primeSum (shortCut T) t)^2/(log (log T)/2):=by
   rw [sineProxy,proxy,longProxy,neg_sub_neg,←sub_div,div_pow,primeScale,
     Real.sq_sqrt (by positivity)]
 rw [time_integral ht]
 simp_rw [eq,intervalIntegral.integral_div]
 ring
theorem long_clt (x:ℝ) :
   Tendsto (fun T=> (timeMeasure T).real {t | longProxy T t≤x}) atTop (𝓝 (Phi x)):=by
 apply tendsto_iff_seq_tendsto.mpr
 intro T ht
 let (n:ℕ):=time_prob (T n)
 have hi:∀ᶠ n in atTop,Integrable (fun t=> (sineProxy (T n) t - longProxy (T n) t)^2)
     (timeMeasure (T n)):=by
   filter_upwards with n
   have hc:Continuous (longProxy (T n)):=((prime_cont _).div_const _).neg
   exact memLp_one_iff_integrable.mp (time_lp (((sine_cont (T n)).sub hc).pow 2) _ 1)
 exact normalLimit_of_L2 (fun n=> timeMeasure (T n)) (X:=fun n=> sineProxy (T n))
   (Y:=fun n=> longProxy (T n)) (fun y=> (short_clt y).comp ht) hi (proxy_L2.comp ht) x
theorem short_clt_seq {T:ℕ→ℝ} (hT:Tendsto T atTop atTop)
   {a:ℝ} (ha:0<a) :
   normalLimit (fun n=> timeMeasure (a*T n)) (fun n=> sineProxy (T n)):=
 fun x=> (short_clt_at ha x).comp hT
def selbergError (T t:ℝ):=π*discrepancy t - primeSum (longCut T) t
def selbergL2:Prop:=Tendsto (fun T=>
 (∫ t in T..2*T,(selbergError T t)^2)/(T*log (log T))) atTop (𝓝 0)
theorem selberg_of_bound {C:ℝ} (h:∀ᶠ T in atTop,
   (∫ t in T..2*T,(selbergError T t)^2)≤C*T):selbergL2:=by
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
   ((tendsto_const_nhds (x:=C)).div_atTop ll_top)
 · filter_upwards [eventually_gt_atTop 0,ll_top.eventually_gt_atTop 0] with T ht hl
   exact div_nonneg (intervalIntegral.integral_nonneg (by linarith) (fun _ _=> sq_nonneg _))
     (mul_pos ht hl).le
 · filter_upwards [eventually_gt_atTop 0,ll_top.eventually_gt_atTop 0,h] with T ht hl hb
   field_simp
   linarith
theorem count_meas:Measurable fun t=> (zeroCount t:ℝ):=
 (show Monotone (fun t=> (zeroCount t:ℝ)) from fun _ _ h=> by
   exact Nat.cast_le.mpr (count_mono h)).measurable
theorem count_lp (T:ℝ):MemLp (fun t=> (zeroCount t:ℝ)) 2 (timeMeasure T):=by
 apply MemLp.smul_measure _ ENNReal.ofReal_ne_top
 apply MemLp.of_bound count_meas.aestronglyMeasurable (zeroCount (2*max T 1))
 filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
 rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
 exact_mod_cast count_mono ht.2
theorem selberg_lp (T:ℝ):MemLp (selbergError T) 2 (timeMeasure T):=by
 have h:=(count_lp T).sub (time_lp (theta_cont.div_const π) T 2)
 have h':=h.sub (time_lp (continuous_const (y:=(1:ℝ))) T 2)
 exact (h'.const_mul π).sub (time_lp (prime_cont _) T 2)
def countProxy (T t:ℝ):=-(π*discrepancy t/primeScale T)
theorem count_clt (hs:selbergL2) (x:ℝ) :
   Tendsto (fun T=> (timeMeasure T).real {t | countProxy T t≤x}) atTop (𝓝 (Phi x)):=by
 have hdiff (T t:ℝ) :
     (longProxy T t - countProxy T t)^2=(selbergError T t/primeScale T)^2:=by
   rw [longProxy,countProxy,selbergError,neg_sub_neg,sub_div]
 have he:Tendsto (fun T=> ∫ t,(longProxy T t - countProxy T t)^2 ∂timeMeasure T)
     atTop (𝓝 0):=by
   have h:=(show Tendsto _ _ _ from hs).const_mul 2
   rw [mul_zero] at h
   apply h.congr'
   filter_upwards [eventually_ge_atTop 1,ll_top.eventually_gt_atTop 0] with T ht hl
   rw [time_integral ht]
   simp_rw [hdiff,div_pow,primeScale,Real.sq_sqrt (show 0≤log (log T)/2 by positivity),
     intervalIntegral.integral_div]
   ring
 apply tendsto_iff_seq_tendsto.mpr
 intro T ht
 let _ (n:ℕ):=time_prob (T n)
 refine normalLimit_of_L2 (fun n=> timeMeasure (T n)) (X:=fun n=> longProxy (T n))
   (Y:=fun n=> countProxy (T n)) (fun y=> (long_clt y).comp ht) ?_ (he.comp ht) x
 filter_upwards with n
 simp_rw [hdiff,div_pow]
 exact (selberg_lp (T n)).integrable_sq.div_const _
theorem count_moving (hs:selbergL2) {T z:ℕ→ℝ} {x:ℝ}
   (ht:Tendsto T atTop atTop) (hz:Tendsto z atTop (𝓝 x)) :
   Tendsto (fun n=> (timeMeasure (T n)).real {t | countProxy (T n) t≤z n})
     atTop (𝓝 (Phi x)):=by
 let _ (n:ℕ):=time_prob (T n)
 apply cdf_squeeze
 · intro y hy
   refine ⟨_,(count_clt hs y).comp ht,?_⟩
   filter_upwards [hz.eventually (lt_mem_nhds hy)] with n hn
   exact measureReal_mono (fun t h=> le_trans h hn.le) (measure_ne_top _ _)
 · intro y hy
   refine ⟨_,(count_clt hs y).comp ht,?_⟩
   filter_upwards [hz.eventually (gt_mem_nhds hy)] with n hn
   exact measureReal_mono (fun t h=> le_trans h hn.le) (measure_ne_top _ _)
def timeEvent (n:ℕ) (x:ℝ):={t | theta t/π - zeroCount t≤x*unitWidth n}
theorem measurable_timeEvent (n:ℕ) (x:ℝ):MeasurableSet (timeEvent n x):=
 measurableSet_le ((theta_cont.measurable.div_const π).sub count_meas) measurable_const
theorem event_time_limit (hs:selbergL2) (x:ℝ) {T:ℕ→ℝ}
   (ht:Tendsto T atTop atTop)
   (hr:Tendsto (fun n=> log (T n)/log n) atTop (𝓝 1)) :
   Tendsto (fun n=> (timeMeasure (T n)).real (timeEvent n x)) atTop (𝓝 (Phi x)):=by
 have hn:=tendsto_natCast_atTop_atTop (R:=ℝ)
 have hl:=(hr.log one_ne_zero).div_atTop (ll_top.comp hn)
 have hl':Tendsto (fun n:ℕ=> log (log (T n))/log (log n)) atTop (𝓝 1):=by
   have h:=hl.add_const 1
   rw [zero_add] at h
   apply h.congr'
   filter_upwards [(tendsto_log_atTop.comp ht).eventually_gt_atTop 0,
     (tendsto_log_atTop.comp hn).eventually_gt_atTop 0,
     (ll_top.comp hn).eventually_gt_atTop 0] with n hp hq he
   simp only [Function.comp_apply] at hp hq he ⊢
   rw [log_div hp.ne' hq.ne',sub_div,div_self he.ne',sub_add_cancel]
 have hw:Tendsto (fun n=> π*unitWidth n/primeScale (T n)) atTop (𝓝 1):=by
   have h:=hl'.inv₀ one_ne_zero |>.sqrt
   rw [inv_one,Real.sqrt_one] at h
   apply h.congr'
   filter_upwards [(ll_top.comp ht).eventually_gt_atTop 0,
     (ll_top.comp hn).eventually_gt_atTop 0] with n hp hq
   simp only [Function.comp_apply] at hp hq
   rw [unitWidth,width,primeScale,inv_div,Real.sqrt_div hq.le,
     Real.sqrt_mul (by norm_num:(0:ℝ)≤2),Real.sqrt_div hp.le]
   have hπ:=pi_pos
   have h₂:=Real.sq_sqrt (by norm_num:(0:ℝ)≤2)
   field_simp
   nlinarith
 have hz:=(hw.const_mul x).add ((tendsto_const_nhds (x:=π)).div_atTop (scale_top.comp ht))
 rw [mul_one,add_zero] at hz
 apply (count_moving hs ht hz).congr'
 filter_upwards [(scale_top.comp ht).eventually_gt_atTop 0] with n hp
 congr 1
 ext t
 simp only [countProxy,discrepancy,timeEvent,mem_ofPred_eq,Function.comp_apply]
 have hπ:=pi_pos
 change 0<primeScale (T n) at hp
 field_simp
 constructor <;> intro h <;> linarith
theorem theta_ratio:Tendsto (fun t=> theta t/(t*log t)) atTop (𝓝 (1/2)):=by
 have he:Tendsto (fun t=> thetaError t/t) atTop (𝓝 0):=by
   have hl:=isLittleO_log_id_atTop.tendsto_div_nhds_zero
   have h₁:=((tendsto_const_nhds (x:=thetaError 2+9*log 2)).div_atTop
     (tendsto_id (x:=(atTop:Filter ℝ)))).sub (hl.const_mul 9)
   have h₂:=((tendsto_const_nhds (x:=thetaError 2 - 9*log 2)).div_atTop
     (tendsto_id (x:=(atTop:Filter ℝ)))).add (hl.const_mul 9)
   rw [mul_zero,sub_zero] at h₁
   rw [mul_zero,add_zero] at h₂
   apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
   all_goals
     filter_upwards [eventually_gt_atTop 2] with t ht
     have hb:=abs_le.mp (thetaError_bound ht)
     have hp:0<t:=by linarith
     simp only [id_eq]
     field_simp
     linarith
 have h:=(he.div_atTop tendsto_log_atTop).add
   (((tendsto_const_nhds (x:=(1:ℝ))).sub ((tendsto_const_nhds
     (x:=log 2+log π+1)).div_atTop tendsto_log_atTop)).div_const 2)
 rw [sub_zero,zero_add] at h
 apply h.congr'
 filter_upwards [eventually_gt_atTop 1] with t ht
 have hp:=zero_lt_one.trans ht
 have hl:=log_pos ht
 unfold thetaError
 field_simp
 ring
def timeAt (a:ℝ) (n:ℕ):=a*phasePoint n
def phase (t:ℝ):=theta t/π
theorem timeAt_top {a:ℝ} (ha:0<a):Tendsto (timeAt a) atTop atTop:=
 ((phase_top (speed_top speed_law)).comp tendsto_natCast_atTop_atTop).const_mul_atTop ha
theorem timeAt_log {a:ℝ} (ha:0<a) :
   Tendsto (fun n=> log (timeAt a n)/log n) atTop (𝓝 1):=by
 have hn:=tendsto_natCast_atTop_atTop (R:=ℝ)
 have h:=((tendsto_const_nhds (x:=log a)).div_atTop (tendsto_log_atTop.comp hn)).add
   ((show Tendsto _ _ _ from inverse_of_speed speed_law).comp hn)
 rw [zero_add] at h
 apply h.congr'
 filter_upwards [((phase_top (speed_top speed_law)).comp hn).eventually_gt_atTop 0] with n hp
 change 0<phasePoint n at hp
 rw [timeAt,log_mul ha.ne' hp.ne',add_div]
 rfl
theorem phase_size :
   Tendsto (fun n:ℕ=> phasePoint n*log (phasePoint n)/(n:ℝ)) atTop (𝓝 (2*π)):=by
 have hn:=tendsto_natCast_atTop_atTop (R:=ℝ)
 have ht:=(phase_top (speed_top speed_law)).comp hn
 have h:=(tendsto_const_nhds (x:=π)).div (theta_ratio.comp ht)
   (show (1:ℝ)/2≠0 by norm_num)
 rw [show π/(1/2)=2*π by ring] at h
 apply h.congr'
 filter_upwards [hn.eventually (phase_eq speed_law),ht.eventually_gt_atTop 1,
   eventually_gt_atTop 0] with n he hp hn'
 have hπ:=pi_pos
 change π/(theta (phasePoint n)/(phasePoint n*log (phasePoint n)))=_
 rw [he]
 field_simp
theorem timeAt_rate {a:ℝ} (ha:0<a) (c:ℝ) :
   Tendsto (fun n=> timeAt a n*((log (timeAt a n)/2+c)/π)/n)
     atTop (𝓝 a):=by
 have hn:=tendsto_natCast_atTop_atTop (R:=ℝ)
 have ht:=(phase_top (speed_top speed_law)).comp hn
 have hl:=(tendsto_const_nhds (x:=log a/2+c)).div_atTop (tendsto_log_atTop.comp ht)
 have h:=((phase_size.mul (hl.const_add (1/2))).const_mul a).div_const π
 rw [show a*(2*π*(1/2+0))/π=a by have:=pi_pos; field_simp; ring] at h
 apply h.congr'
 filter_upwards [ht.eventually_gt_atTop 1] with n hp
 change 1<phasePoint n at hp
 rw [timeAt,log_mul ha.ne' (zero_lt_one.trans hp).ne']
 have hl':=log_pos hp
 simp only [Function.comp_apply] at ⊢
 have:=pi_pos
 field_simp
 ring
theorem timeAt_phase {a:ℝ} (ha:0<a) :
   Tendsto (fun n=> phase (timeAt a n)/n) atTop (𝓝 a):=by
 have h:=(timeAt_rate ha 0).mul ((theta_ratio.comp (timeAt_top ha)).const_mul 2)
 rw [show a*(2*(1/2))=a by ring] at h
 apply h.congr'
 filter_upwards [(timeAt_top ha).eventually_gt_atTop 1] with n hp
 have hl:=log_pos hp
 have hp':=zero_lt_one.trans hp
 simp only [phase,Function.comp_apply,add_zero]
 field_simp
theorem speed_dyad {T t:ℝ} (ht:2≤T) (hx:t∈Ioc T (2*T)) :
   log T/2 - (10+|log 2|+|log π|)≤ speed t ∧
   speed t≤log T/2+(10+|log 2|+|log π|):=by
 have hp:0<T:=by linarith
 have hq:=hp.trans hx.1
 have he:=abs_le.mp (speed_bound (ht.trans hx.1.le))
 have h₁:=log_le_log hp hx.1.le
 have h₂:=log_le_log hq hx.2
 rw [log_mul (by norm_num) hp.ne'] at h₂
 have hb:9/t≤5:=(div_le_iff₀ hq).mpr (by linarith [hx.1])
 constructor <;> linarith [le_abs_self (log π),neg_le_abs (log π),
   le_abs_self (log 2),neg_le_abs (log 2)]
theorem dyad_speed_limit {a:ℝ} (ha:0<a) :
   Tendsto (fun n=> speed (timeAt a n)/log n) atTop (𝓝 (1/2)):=by
 have h:=((show Tendsto _ _ _ from speed_law).comp (timeAt_top ha)).mul (timeAt_log ha)
 rw [mul_one] at h
 apply h.congr'
 filter_upwards [(tendsto_log_atTop.comp (timeAt_top ha)).eventually_gt_atTop 0] with n hn
 change 0<log (timeAt a n) at hn
 simp only [Function.comp_apply]
 field_simp
def phaseTest (P:ℕ→ℝ→ℝ→Prop) (n:ℕ):={u | P n u (phasePoint u)}
def timeTest (P:ℕ→ℝ→ℝ→Prop) (n:ℕ):={t | P n (phase t) t}
def partialMass (P:ℕ→ℝ→ℝ→Prop) (n:ℕ) (a:ℝ):=
 volume.real (Ioc 0 (phase (timeAt a n))∩phaseTest P n)/n
def displacement (x:ℝ) (n:ℕ) (u t:ℝ):=u - zeroCount t≤x*unitWidth n
def prefixMass (n:ℕ) (x a:ℝ):=partialMass (displacement x) n a
def speedConst:=10+|log 2|+|log π|
theorem phase_branch:∀ᶠ T in atTop,2≤T∧0≤phase T ∧
   (∀ t≥T,1≤ speed t)∧StrictMonoOn phase (Ici T):=by
 filter_upwards [eventually_ge_atTop 2,bound_theta speed_law,
   eventually_atTop.2 (show ∃ A,∀ T≥A,∀ t≥T,1≤ speed t by
     obtain ⟨A,hA⟩:=eventually_atTop.1 ((speed_top speed_law).eventually_ge_atTop 1)
     exact ⟨A,fun T hT t ht=> hA _ (hT.trans ht)⟩)] with T ht hb he
 exact ⟨ht,div_nonneg (by linarith [hb.1]) pi_pos.le,he,
   fun _ ha _ hb hab=> div_lt_div_of_pos_right (theta_mono he ha hb hab) pi_pos⟩
theorem phase_event_image {T:ℝ} (ht:0≤T) (he:∀ t≥T,1≤ speed t)
   (hm:StrictMonoOn phase (Ici T)) (P:ℕ→ℝ→ℝ→Prop) (n:ℕ) :
   phase '' (Ioc T (2*T)∩timeTest P n) =
     Ioc (phase T) (phase (2*T))∩phaseTest P n:=by
 have hi (u:ℝ) (hu:phase T≤u):T≤phasePoint u∧phase (phasePoint u)=u:=by
   obtain ⟨ha,hb⟩:=phase_spec ht he ((div_le_iff₀' pi_pos).mp hu)
   exact ⟨ha,(div_eq_iff pi_pos.ne').2 (by rw [hb,mul_comm])⟩
 ext u
 constructor
 · rintro ⟨t,⟨⟨hl,hr⟩,hv⟩,rfl⟩
   have hl':=hm ((mem_Ici.mpr (le_refl T))) hl.le hl
   have hr':=hm.monotoneOn hl.le (hl.le.trans hr) hr
   have hp:=hi (phase t) hl'.le
   have hpt:phasePoint (phase t)=t:=hm.injOn hp.1 hl.le hp.2
   refine ⟨⟨hl',hr'⟩,?_⟩
   change P n (phase t) (phasePoint (phase t))
   rw [hpt]
   exact hv
 · rintro ⟨⟨hl,hr⟩,hv⟩
   obtain ⟨ha,hb⟩:=hi u hl.le
   refine ⟨phasePoint u,⟨⟨?_,?_⟩,?_⟩,hb⟩
   · exact ha.lt_of_ne (by intro h; rw [←h] at hb; exact hl.ne hb)
   · by_contra! h
     exact hr.not_gt (hb ▸ hm (show T≤2*T by linarith) ha h)
   · change P n (phase (phasePoint u)) (phasePoint u)
     rw [hb]
     exact hv
theorem jacobian_dyad {T:ℝ} (ht:2≤T) (he:∀ t≥T,1≤ speed t)
   (hm:StrictMonoOn phase (Ici T)) {s:Set ℝ} (hs:MeasurableSet s)
   (hsub:s ⊆ Ioc T (2*T)) :
   volume.real s*((log T/2+-speedConst)/π)≤volume.real (phase '' s) ∧
   volume.real (phase '' s)≤volume.real s*((log T/2+speedConst)/π):=by
 have hfin:=(measure_mono hsub).trans_lt (ioc_finite _ _)
 have hd (t:ℝ) (_:t∈s):HasDerivWithinAt phase (speed t/π) s t:=
   ((theta_deriv t).div_const π).hasDerivWithinAt
 have hj:=integral_image_eq_integral_abs_deriv_smul hs (f':=fun t=> speed t/π)
   hd (hm.injOn.mono (fun t h=> (hsub h).1.le)) (fun _=> (1:ℝ))
 simp only [setIntegral_const,smul_eq_mul,mul_one] at hj
 have hi:IntegrableOn (fun t=> |speed t/π|) s:=
   ((speed_cont.div_const π).abs.integrableOn_Icc (a:=T) (b:=2*T)).mono_set
     (hsub.trans Ioc_subset_Icc_self)
 have hc (c:ℝ):IntegrableOn (fun _=> c) s:=integrableOn_const hfin.ne
 have eq (t:ℝ) (h:t∈s):|speed t/π|=speed t/π:=
   abs_of_nonneg (div_nonneg (zero_le_one.trans (he t (hsub h).1.le)) pi_pos.le)
 rw [hj]
 constructor
 · rw [←smul_eq_mul,←setIntegral_const]
   refine setIntegral_mono_on (hc _) hi hs fun t h=> ?_
   rw [eq t h,←sub_eq_add_neg]
   exact div_le_div_of_nonneg_right (speed_dyad ht (hsub h)).1 pi_pos.le
 · rw [←smul_eq_mul,←setIntegral_const]
   refine setIntegral_mono_on hi (hc _) hs fun t h=> ?_
   rw [eq t h]
   exact div_le_div_of_nonneg_right (speed_dyad ht (hsub h)).2 pi_pos.le
theorem phase_split {a b:ℝ} (ha:0≤a) (hb:a≤b) (s:Set ℝ) :
   volume.real (Ioc 0 b∩s) - volume.real (Ioc 0 a∩s)=volume.real (Ioc a b∩s):=by
 have hfin:volume (Ioc 0 b∩s)≠⊤:=
   ((measure_mono inter_subset_left).trans_lt (ioc_finite _ _)).ne
 have h:=measureReal_inter_add_sdiff (measurableSet_Iic (a:=a)) hfin
 rw [show (Ioc 0 b∩s)∩Iic a=Ioc 0 a∩s by ext; simp; grind,
   show (Ioc 0 b∩s) \ Iic a=Ioc a b∩s by ext; simp; grind] at h
 linarith
theorem dyad_test_limit (P:ℕ→ℝ→ℝ→Prop) (hP:∀ n,MeasurableSet (timeTest P n))
   {a p:ℝ} (ha:0<a)
   (hl:Tendsto (fun n=> (timeMeasure (timeAt a n)).real (timeTest P n)) atTop (𝓝 p)) :
   Tendsto (fun n=> partialMass P n (2*a) - partialMass P n a) atTop (𝓝 (a*p)):=by
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ((timeAt_rate ha (-speedConst)).mul hl)
   ((timeAt_rate ha speedConst).mul hl)
 all_goals
   filter_upwards [(timeAt_top ha).eventually phase_branch,eventually_gt_atTop 0] with n h hn
   let T:=timeAt a n
   obtain ⟨ht,hp,he,hm⟩:=h
   change 2≤T at ht
   have ht':0<T:=by linarith
   have h₂:timeAt (2*a) n=2*T:=mul_assoc _ _ _
   have hb:=hm.monotoneOn (mem_Ici.mpr (le_refl T)) (show T≤2*T by linarith) (by linarith)
   have hj:=jacobian_dyad ht he hm (measurableSet_Ioc.inter (hP n))
     inter_subset_left
   rw [phase_event_image ht'.le he hm] at hj
   rw [partialMass,partialMass,h₂,←sub_div,phase_split hp hb,timeMeasure,
     max_eq_left (show 1≤timeAt a n by change 1≤T; linarith),measureReal_ennreal_smul_apply,
     ENNReal.toReal_ofReal (inv_nonneg.mpr ht'.le),measureReal_restrict_apply' measurableSet_Ioc,
     inter_comm (timeTest P n)]
   have cancel (A B:ℝ):timeAt a n*A/n*((timeAt a n)⁻¹*B)=B*A/n:=by
     change T*A/n*(T⁻¹*B)=_
     field_simp
   rw [cancel]
   apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
   first | exact hj.1 | exact hj.2
theorem partial_bound (P:ℕ→ℝ→ℝ→Prop) {a:ℝ} (ha:0<a) :
   ∀ᶠ n in atTop,0≤partialMass P n a ∧
     partialMass P n a≤phase (timeAt a n)/n:=by
 filter_upwards [(timeAt_top ha).eventually phase_branch] with n hn
 refine ⟨div_nonneg measureReal_nonneg (Nat.cast_nonneg _),
   div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)⟩
 have he:=measureReal_mono (inter_subset_left (s:=Ioc 0 (phase (timeAt a n)))
   (t:=phaseTest P n)) (ioc_finite _ _).ne
 rwa [volume_real_Ioc,sub_zero,max_eq_left hn.2.1] at he
theorem partial_one (P:ℕ→ℝ→ℝ→Prop):∀ᶠ n:ℕ in atTop,
   partialMass P n 1=mass n (fun u=> P n u (phasePoint u)):=by
 filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (phase_eq speed_law)] with n hn
 rw [partialMass,timeAt,one_mul,phase,hn,mul_div_cancel_left₀ _ pi_pos.ne']
 rfl
theorem dyad_phase_limit (hs:selbergL2) (x:ℝ) {a:ℝ} (ha:0<a) :
   Tendsto (fun n=> prefixMass n x (2*a) - prefixMass n x a) atTop (𝓝 (a*Phi x)):=
 dyad_test_limit (displacement x) (fun n=> measurable_timeEvent n x) ha
   (event_time_limit hs x (timeAt_top ha) (timeAt_log ha))
theorem prefix_bound (x:ℝ) {a:ℝ} (ha:0<a) :
   ∀ᶠ n in atTop,0≤prefixMass n x a∧prefixMass n x a≤phase (timeAt a n)/n:=
 partial_bound (displacement x) ha
theorem prefix_one (x:ℝ):∀ᶠ n:ℕ in atTop,
   prefixMass n x 1=mass n (fun u=> u - zeroCount (phasePoint u)≤x*unitWidth n):=
 partial_one (displacement x)
theorem dyadic_closure {F:ℝ→ℕ→ℝ} {p:ℝ}
   (hs:∀ a:ℝ,0<a→Tendsto (fun n=> F (2*a) n - F a n) atTop (𝓝 (a*p)))
   (hb:∀ a:ℝ,0<a→∀ᶠ n in atTop,0≤F a n∧F a n≤2*a) :
   Tendsto (F 1) atTop (𝓝 p):=by
 let r (k:ℕ):=(1/2:ℝ)^k
 have hr (k:ℕ):0<r k:=by unfold r; positivity
 have ht:Tendsto r atTop (𝓝 0):=
   tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
 have he (k:ℕ):Tendsto (fun n=> F 1 n - F (r k) n) atTop (𝓝 ((1-r k)*p)):=by
   induction k with
   | zero=> simp [r]
   | succ k ih=>
     have h:=hs _ (hr (k+1))
     rw [show 2*r (k+1)=r k by unfold r; ring] at h
     have h':=ih.add h
     rw [show (1-r k)*p+r (k+1)*p=(1-r (k+1))*p by unfold r; ring] at h'
     exact h'.congr fun n=> by ring
 have hl:=(ht.const_sub 1).mul_const p
 rw [sub_zero,one_mul] at hl
 have hu:=hl.add (ht.const_mul 2)
 rw [mul_zero,add_zero] at hu
 apply tendsto_order.mpr
 constructor
 · intro a ha
   obtain ⟨k,hk⟩:=(hl.eventually (lt_mem_nhds ha)).exists
   filter_upwards [(he k).eventually (lt_mem_nhds hk),hb _ (hr k)] with n hn h
   linarith [h.1]
 · intro b hbp
   obtain ⟨k,hk⟩:=(hu.eventually (gt_mem_nhds hbp)).exists
   filter_upwards [((he k).add_const (2*r k)).eventually (gt_mem_nhds hk),hb _ (hr k)]
     with n hn h
   linarith [h.2]
theorem selberg_phase (hs:selbergL2):phaseLaw unitWidth:=by
 intro x
 have h:Tendsto (fun n=> prefixMass n x 1) atTop (𝓝 (Phi x)):=by
   apply dyadic_closure (F:=fun a n=> prefixMass n x a) (fun _ ha=> dyad_phase_limit hs x ha)
   intro a ha
   filter_upwards [prefix_bound x ha,(timeAt_phase ha).eventually
     (gt_mem_nhds (show a<2*a by linarith))] with n hn he
   exact ⟨hn.1,hn.2.trans he.le⟩
 exact h.congr' (prefix_one x)
theorem of_selberg (hs:selbergL2) :
   asymptoticallyNormal (fun n=> ordinate n - midpoint n) raw ∧
   asymptoticallyNormal (fun n=> Flog (ordinate n) - Flog (midpoint n)) width ∧
   asymptoticallyNormal (fun n=> ordinate n - phasePoint ((n:ℝ) - 3/2)) raw:=
 of_phase_only (selberg_phase hs)
def regularHeight (t:ℝ):Prop:=∀ z∈strip t,z.im≠t
theorem ae_regularHeight (T:ℝ):∀ᵐ t ∂volume.restrict (Ioc T (2*T)),regularHeight t:=by
 have he:=((strip_finite (2*T)).image Complex.im).countable.measure_zero
   (μ:=volume)
 have ha:∀ᵐ t:ℝ,t ∉ Complex.im '' strip (2*T):=by
   rw [ae_iff]
   convert he using 2
   ext t
   simp
 filter_upwards [ae_restrict_of_ae ha,ae_restrict_mem measurableSet_Ioc] with t ht h
 exact fun z hz hzt=> ht ⟨z,strip_mono h.2 hz,hzt⟩
theorem count_local {t:ℝ} (ht:regularHeight t) :
   ∀ᶠ u in 𝓝 t,zeroCount u=zeroCount t:=by
 have hl:∀ᶠ u in 𝓝 t,∀ z∈strip t,z.im<u:=by
   rw [eventually_all_finite (strip_finite _)]
   exact fun z hz=> lt_mem_nhds (lt_of_le_of_ne hz.2.2.2.2 (ht z hz))
 obtain ⟨b,hb,he⟩:=count_right t
 filter_upwards [hl,gt_mem_nhds hb] with u hu hu'
 refine le_antisymm ((count_mono hu'.le).trans_eq he) ?_
 have hsub:strip t ⊆ strip u:=fun z hz=>
   ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1,(hu z hz).le⟩
 rw [count_sum,count_sum]
 apply Finset.sum_le_sum_of_subset
 simpa using hsub
theorem discrepancy_deriv {t:ℝ} (ht:regularHeight t) :
   HasDerivAt discrepancy (-(speed t/π)) t:=by
 have hd:=((hasDerivAt_const t (zeroCount t:ℝ)).sub ((theta_deriv t).div_const π)).sub_const 1
 rw [zero_sub] at hd
 apply hd.congr_of_eventuallyEq
 filter_upwards [count_local ht] with u hu
 simp [discrepancy,hu]
theorem selberg_of_argument (S:ℝ→ℝ)
   (hv:∀ t,0<t→ regularHeight t→(zeroCount t:ℝ)=theta t/π+1+S t)
   {C:ℝ} (hs:∀ᶠ T in atTop,
     (∫ t in T..2*T,(π*S t - primeSum (longCut T) t)^2)≤C*T):selbergL2:=by
 apply selberg_of_bound (C:=C)
 filter_upwards [hs,eventually_gt_atTop 0] with T hT ht
 have he:(∫ t in T..2*T,(selbergError T t)^2) =
     (∫ t in T..2*T,(π*S t - primeSum (longCut T) t)^2):=by
   rw [intervalIntegral.integral_of_le (by linarith),intervalIntegral.integral_of_le (by linarith)]
   apply integral_congr_ae
   filter_upwards [ae_regularHeight T,ae_restrict_mem measurableSet_Ioc] with t h h'
   rw [selbergError,discrepancy,hv t (ht.trans h'.1) h]
   ring
 exact he.le.trans hT
theorem of_argument_bound (S:ℝ→ℝ)
   (hv:∀ t,0<t→ regularHeight t→(zeroCount t:ℝ)=theta t/π+1+S t)
   {C:ℝ} (hs:∀ᶠ T in atTop,
     (∫ t in T..2*T,(π*S t - primeSum (longCut T) t)^2)≤C*T) :
   asymptoticallyNormal (fun n=> ordinate n - midpoint n) raw ∧
   asymptoticallyNormal (fun n=> Flog (ordinate n) - Flog (midpoint n)) width ∧
   asymptoticallyNormal (fun n=> ordinate n - phasePoint ((n:ℝ) - 3/2)) raw:=
 of_selberg (selberg_of_argument S hv hs)
theorem selberg_ae_eq (T:ℝ) (hT:0<T) (S:ℝ→ℝ)
   (hv:∀ t,0<t→ regularHeight t→(zeroCount t:ℝ)=theta t/π+1+S t) :
   selbergError T=ᵐ[volume.restrict (Ioc T (2*T))]
     (fun t=> π*S t - primeSum (longCut T) t):=by
 filter_upwards [ae_regularHeight T,ae_restrict_mem measurableSet_Ioc] with t h h'
 rw [selbergError,discrepancy,hv t (hT.trans h'.1) h]
 ring
theorem phase_normal {f:ℕ→ℝ→ℝ} (hf:∀ n,Measurable (f n))
   (h:∀ a:ℝ,0<a→normalLimit (fun n=> timeMeasure (timeAt a n)) f) :
   normalLimit phaseMeasure (fun n u=> f n (phasePoint u)):=by
 intro x
 let P (n:ℕ) (_ t:ℝ):=f n t≤x
 have hp (n:ℕ):MeasurableSet (timeTest P n):=measurableSet_le (hf n) measurable_const
 have hr:Tendsto (fun n=> partialMass P n 1) atTop (𝓝 (Phi x)):=by
   apply dyadic_closure (F:=fun a n=> partialMass P n a)
   · exact fun a ha=> dyad_test_limit P hp ha (h a ha x)
   intro a ha
   filter_upwards [partial_bound P ha,(timeAt_phase ha).eventually
     (gt_mem_nhds (show a<2*a by linarith))] with n hn he
   exact ⟨hn.1,hn.2.trans he.le⟩
 apply hr.congr'
 filter_upwards [partial_one P] with n hn
 rw [hn,phaseMeasure,measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal (by positivity),
   measureReal_restrict_apply' measurableSet_Ioc,inter_comm,one_div,inv_mul_eq_div]
 rfl
def phasePrime (n:ℕ) (u:ℝ):=sineProxy (phasePoint n) (phasePoint u)
theorem phase_prime_clt:normalLimit phaseMeasure phasePrime:=by
 have hT:Tendsto (fun n:ℕ=> phasePoint n) atTop atTop:=
   (phase_top (speed_top speed_law)).comp tendsto_natCast_atTop_atTop
 exact phase_normal (f:=fun n=> sineProxy (phasePoint n)) (fun _=> (sine_cont _).measurable)
   (fun _ ha=> short_clt_seq hT ha)
theorem of_phase_error
   (hi:∀ᶠ n in atTop,
     Integrable (fun u=> (phasePrime n u - fluctuation n u)^2) (phaseMeasure n))
   (he:Tendsto (fun n=> ∫ u,(phasePrime n u - fluctuation n u)^2 ∂phaseMeasure n)
     atTop (𝓝 0)) :
   asymptoticallyNormal (fun n=> ordinate n - midpoint n) raw ∧
   asymptoticallyNormal (fun n=> Flog (ordinate n) - Flog (midpoint n)) width ∧
   asymptoticallyNormal (fun n=> ordinate n - phasePoint ((n:ℝ) - 3/2)) raw:=
 of_approximation speed_law phasePrime phase_prime_clt hi he
def zerosTo (T:ℝ):=(strip_finite (3*T)).toFinset
def distanceFromLine (T:ℝ) (z:ℂ):=|z.re - 1/2| *log T
def densityAt (T C c:ℝ):Prop:=
 ∀ j:ℕ,(((zerosTo T).filter fun z=> j≤distanceFromLine T z).card:ℝ) ≤
   C*T*log T*exp (-c*j)
def densityFactor (b c:ℝ):=exp b*∑' j:ℕ,exp (b-c)^j
theorem density_sum {T C b c:ℝ} (ht:1<T) (hc:0≤C)
   (hb:0≤b) (hbc:b<c) (h:densityAt T C c) :
   ∑ z∈zerosTo T,exp (b*distanceFromLine T z) ≤
     C*T*log T*densityFactor b c:=by
 classical
 let d:=distanceFromLine T
 let g (z:ℂ):=⌊d z⌋₊
 let s:=(zerosTo T).image g
 have hp:=zero_lt_one.trans ht
 have hl:=log_pos ht
 have hd (z:ℂ):0≤d z:=mul_nonneg (abs_nonneg _) hl.le
 have hg (j:ℕ) :
     ∑ z∈(zerosTo T).filter (fun z=> g z=j),exp (b*d z) ≤
       C*T*log T*exp b*exp (b-c)^j:=by
   have hsub:(zerosTo T).filter (fun z=> g z=j) ⊆
       (zerosTo T).filter (fun z=> j≤d z):=by
     intro z hz
     obtain ⟨hz,he⟩:=Finset.mem_filter.mp hz
     exact Finset.mem_filter.mpr ⟨hz,he ▸ Nat.floor_le (hd z)⟩
   have hcard:=(Nat.cast_le (α:=ℝ)).mpr (Finset.card_le_card hsub)
   have hs:=Finset.sum_le_card_nsmul ((zerosTo T).filter (fun z=> g z=j))
     (fun z=> exp (b*d z)) (exp (b*(j+1))) (by
       intro z hz
       have he:=(Finset.mem_filter.mp hz).2
       rw [←he]
       exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (d z)).le hb))
   rw [nsmul_eq_mul] at hs
   refine hs.trans ((mul_le_mul_of_nonneg_right (hcard.trans (h j)) (exp_pos _).le).trans ?_)
   rw [←Real.exp_nat_mul,mul_assoc,←exp_add,mul_assoc (C*T*log T),←exp_add]
   exact le_of_eq (by congr 2; ring)
 have hf:∀ z∈zerosTo T,g z∈s:=fun z hz=> Finset.mem_image_of_mem g hz
 have he:=summable_geometric_of_lt_one (exp_pos (b-c)).le
   (Real.exp_lt_one_iff.mpr (by linarith))
 rw [←Finset.sum_fiberwise_of_maps_to hf]
 refine (Finset.sum_le_sum (fun j _=> hg j)).trans ?_
 rw [←Finset.mul_sum,densityFactor,←mul_assoc]
 exact mul_le_mul_of_nonneg_left (he.sum_le_tsum s (fun _ _=> by positivity)) (by positivity)
def windowRadius (T:ℝ) (z:ℂ):=
 100*exp (3/100*distanceFromLine T z)/log T
def window (T:ℝ) (z:ℂ):=
 Icc (z.im - windowRadius T z) (z.im+windowRadius T z)
theorem window_iff {T:ℝ} (ht:1<T) (z:ℂ) (t:ℝ) :
   t∈window T z↔|t - z.im| ≤
     (T^(1/(100:ℝ)))^(3*|z.re - 1/2|)/log (T^(1/(100:ℝ))):=by
 have hp:=zero_lt_one.trans ht
 have he:(T^(1/(100:ℝ)))^(3*|z.re - 1/2|)/log (T^(1/(100:ℝ))) =
     windowRadius T z:=by
   rw [Real.rpow_def_of_pos (by positivity:0<T^(1/(100:ℝ))),Real.log_rpow hp,
     windowRadius,distanceFromLine]
   rw [show 1/(100:ℝ)*log T*(3*|z.re - 1/2|) =
     3/100*(|z.re - 1/2| *log T) by ring]
   ring
 rw [he,window,mem_Icc,abs_le]
 constructor <;> intro h <;> constructor <;> linarith
def coverWeight (T κ t:ℝ):=∑ z∈zerosTo T,
 (window T z).indicator (fun _=> exp (κ*distanceFromLine T z)) t
theorem cover_nn (T κ t:ℝ):0≤coverWeight T κ t:=by
 refine Finset.sum_nonneg fun z _=> ?_
 exact indicator_nonneg (fun _ _=> (exp_pos _).le) _
theorem cover_integrable (T κ:ℝ):Integrable (coverWeight T κ):=by
 apply integrable_finsetSum
 exact fun z _=> (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
theorem cover_integral {T κ:ℝ} (ht:1<T) :
   (∫ t,coverWeight T κ t) =
   (200/log T)*∑ z∈zerosTo T,exp ((3/100+κ)*distanceFromLine T z):=by
 have hl:=log_pos ht
 unfold coverWeight
 rw [integral_finsetSum,Finset.mul_sum]
 · refine Finset.sum_congr rfl fun z _=> ?_
   have hr:0<windowRadius T z:=by unfold windowRadius; positivity
   rw [window,integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,
     volume_real_Icc,max_eq_left (by linarith),add_mul,Real.exp_add,windowRadius]
   ring
 · exact fun z _=> (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
theorem density_cover {T C κ c:ℝ} (ht:1<T) (hc:0≤C) (hk:0<κ)
   (hkc:3/100+κ<c) (h:densityAt T C c) :
   (∫ t in Ioc T (2*T),coverWeight T κ t) ≤
     200*C*densityFactor (3/100+κ) c*T:=by
 refine (setIntegral_le_integral (cover_integrable T κ)
   (Eventually.of_forall (cover_nn T κ))).trans ?_
 rw [cover_integral ht]
 have hl:=log_pos ht
 refine (mul_le_mul_of_nonneg_left (density_sum ht hc (by positivity) hkc h)
   (show 0≤200/log T by positivity)).trans ?_
 exact le_of_eq (by field_simp)
theorem window_local {T t:ℝ} (ht:100≤log T) (hp:1<T) (hx:t∈Ioc T (2*T))
   {z:ℂ} (hz:z∈riemannZetaZeros) (hr:0<z.re) (hr':z.re<1)
   (hw:t∈window T z):z∈zerosTo T:=by
 have hd:|z.re - 1/2|≤1:=abs_le.mpr ⟨by linarith,by linarith⟩
 have hl:=log_pos hp
 have hb:exp (3/100*distanceFromLine T z)≤T:=by
   rw [←Real.le_log_iff_exp_le (zero_lt_one.trans hp),distanceFromLine]
   nlinarith [mul_le_mul_of_nonneg_right hd hl.le]
 have he:windowRadius T z≤T:=by
   rw [windowRadius,div_le_iff₀ hl]
   nlinarith
 rw [window,mem_Icc] at hw
 rw [zerosTo,Set.Finite.mem_toFinset]
 exact ⟨hz,hr,hr',by linarith [hx.1],by linarith [hx.2]⟩
def candidates (T:ℝ):Finset (Option ℂ):=
 open scoped Classical in insert none ((zerosTo T).image some)
theorem candidates_nonempty (T:ℝ):(candidates T).Nonempty:=
 ⟨none,by simp [candidates]⟩
def contribution (T:ℝ):Option ℂ→ℝ→ℝ
 | none=> fun _=> 400
 | some z=> (window T z).indicator (fun _=> 2*distanceFromLine T z)
def scaledShift (T:ℝ):ℝ→ℝ:=(candidates T).sup' (candidates_nonempty T) (contribution T)
def selbergSigma (T t:ℝ):=1/2+scaledShift T t/log T
theorem shift_meas (T:ℝ):Measurable (scaledShift T):=by
 apply Finset.measurable_sup'
 intro z _
 cases z with
 | none=> exact measurable_const
 | some z=> exact measurable_const.indicator measurableSet_Icc
theorem shift_lower (T t:ℝ):400≤ scaledShift T t:=
 Finset.le_sup' (contribution T) (show none∈candidates T by simp [candidates]) t
theorem shift_window {T t:ℝ} {z:ℂ} (hz:z∈zerosTo T) (hw:t∈window T z) :
   2*distanceFromLine T z≤ scaledShift T t:=by
 have h:=Finset.le_sup' (contribution T) (show some z∈candidates T by
   simp [candidates,hz]) t
 change contribution T (some z) t≤ scaledShift T t at h
 rw [contribution,indicator_of_mem hw] at h
 exact h
theorem shift_cases (T t:ℝ):scaledShift T t=400 ∨
   ∃ z∈zerosTo T,t∈window T z∧scaledShift T t=2*distanceFromLine T z:=by
 have he:scaledShift T t =
     (candidates T).sup' (candidates_nonempty T) (fun z=> contribution T z t):=by
   rw [scaledShift,Finset.sup'_apply]
 obtain ⟨z,hz,h⟩:=Finset.exists_mem_eq_sup' (candidates_nonempty T) (fun z=> contribution T z t)
 rw [←he] at h
 cases z with
 | none=> exact Or.inl h
 | some z=>
   right
   refine ⟨z,by simpa [candidates] using hz,?_⟩
   by_cases hw:t∈window T z
   · exact ⟨hw,by simpa [contribution,hw] using h⟩
   · simp [contribution,hw] at h
     linarith [shift_lower T t]
def shiftFactor (κ:ℝ) (k:ℕ):=(2/κ)^k*k.factorial
theorem shift_envelope {T κ:ℝ} (ht:1<T) (hk:0<κ) (t:ℝ) (k:ℕ) :
   scaledShift T t^k≤400^k+shiftFactor κ k*coverWeight T κ t:=by
 have hc:=cover_nn T κ t
 have hf:0≤ shiftFactor κ k:=by unfold shiftFactor; positivity
 rcases shift_cases T t with h | ⟨z,hz,hw,h⟩
 · rw [h]
   exact le_add_of_nonneg_right (mul_nonneg hf hc)
 rw [h]
 refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
 have he:exp (κ*distanceFromLine T z)≤coverWeight T κ t:=by
   have hle:=Finset.single_le_sum
     (f:=fun w=> (window T w).indicator (fun _=> exp (κ*distanceFromLine T w)) t)
     (fun _ _=> indicator_nonneg (fun _ _=> (exp_pos _).le) _) hz
   rw [indicator_of_mem hw] at hle
   exact hle
 refine le_trans ?_ (mul_le_mul_of_nonneg_left he hf)
 have hd:0≤distanceFromLine T z:=mul_nonneg (abs_nonneg _) (log_pos ht).le
 have hl:=Real.pow_div_factorial_le_exp _ (mul_nonneg hk.le hd) k
 have hfac:0<(k.factorial:ℝ):=by positivity
 have hu:=mul_le_mul_of_nonneg_left ((div_le_iff₀ hfac).mp hl)
   (show 0≤(2/κ)^k by positivity)
 rw [←mul_pow,show 2/κ*(κ*distanceFromLine T z)=2*distanceFromLine T z by field_simp] at hu
 unfold shiftFactor
 exact hu.trans_eq (by ring)
def shiftBound (C κ c:ℝ) (k:ℕ):=
 400^k+shiftFactor κ k*(200*C*densityFactor (3/100+κ) c)
theorem shift_moment {T C κ c:ℝ} (ht:1<T) (hc:0≤C) (hk:0<κ)
   (hkc:3/100+κ<c) (h:densityAt T C c) (k:ℕ) :
   IntegrableOn (fun t=> scaledShift T t^k) (Ioc T (2*T)) ∧
   (∫ t in Ioc T (2*T),scaledShift T t^k)≤ shiftBound C κ c k*T:=by
 have hi:Integrable (fun _=> (400:ℝ)^k) (volume.restrict (Ioc T (2*T))):=
   integrableOn_const (ioc_finite _ _).ne
 have hj:=(cover_integrable T κ).integrableOn (s:=Ioc T (2*T))
 have hj':Integrable (coverWeight T κ) (volume.restrict (Ioc T (2*T))):=hj
 have he:=hi.add (hj'.const_mul (shiftFactor κ k))
 have hs:IntegrableOn (fun t=> scaledShift T t^k) (Ioc T (2*T)):=by
   apply he.mono' ((shift_meas T).pow_const k).aestronglyMeasurable
   filter_upwards with t
   have hp:0≤ scaledShift T t:=by linarith [shift_lower T t]
   rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hp _)]
   exact shift_envelope ht hk t k
 refine ⟨hs,(integral_mono hs he (fun t=> shift_envelope ht hk t k)).trans ?_⟩
 simp only [Pi.add_apply]
 rw [integral_add hi (hj'.const_mul _),setIntegral_const,smul_eq_mul,integral_const_mul,
   volume_real_Ioc,max_eq_left (by linarith)]
 have hf:0≤ shiftFactor κ k:=by unfold shiftFactor; positivity
 unfold shiftBound
 linarith only [mul_le_mul_of_nonneg_left (density_cover ht hc hk hkc h) hf]
theorem sigma_moment {T C κ c:ℝ} (ht:1<T) (hc:0≤C) (hk:0<κ)
   (hkc:3/100+κ<c) (h:densityAt T C c) (k:ℕ) :
   (∫ t in T..2*T,(selbergSigma T t - 1/2)^k*log T^k)≤ shiftBound C κ c k*T:=by
 have eq (t:ℝ):(selbergSigma T t - 1/2)^k*log T^k=scaledShift T t^k:=by
   rw [←mul_pow,selbergSigma,add_sub_cancel_left,div_mul_cancel₀ _ (log_pos ht).ne']
 simp_rw [eq,intervalIntegral.integral_of_le (show T≤2*T by linarith)]
 exact (shift_moment ht hc hk hkc h k).2
theorem sigma_min {T:ℝ} (ht:1<T) (t:ℝ) :
   1/2+4/log (T^(1/(100:ℝ)))≤ selbergSigma T t:=by
 rw [Real.log_rpow (zero_lt_one.trans ht),selbergSigma]
 have hl:=log_pos ht
 field_simp
 linarith [shift_lower T t]
def smoothing (x:ℝ) (n:ℕ):ℝ:=
 if (n:ℝ)≤x then 1 else if (n:ℝ)≤x^2 then log (x^2/n)/log x else 0
def weightedLambda (x:ℝ) (n:ℕ):=ArithmeticFunction.vonMangoldt n*smoothing x n
def selbergX (T:ℝ):=T^(1/(100:ℝ))
def selbergPolynomial (T t:ℝ):ℂ:=
 ∑ n∈Finset.Icc 2 ⌊selbergX T^2⌋₊,
   (weightedLambda (selbergX T) n:ℂ) /
     (n:ℂ)^((selbergSigma T t:ℂ)+t*Complex.I)
def argumentPolynomial (T t:ℝ):ℝ:=
 (∑ n∈Finset.Icc 2 ⌊selbergX T^2⌋₊,
   (weightedLambda (selbergX T) n:ℂ) /
     ((n:ℂ)^((selbergSigma T t:ℂ)+t*Complex.I)*(log n:ℂ))).im
def amplitude (A T t:ℝ):=A*((‖selbergPolynomial T t‖+log t)/log T)
def truncation (T t:ℝ):=argumentPolynomial T t - primeSum (longCut T) t
theorem smoothing_prime {x:ℝ} {p:ℕ} (hp:p.Prime) (hx:(p:ℝ)≤x) :
   weightedLambda x p=log p:=by
 simp [weightedLambda,smoothing,hx,ArithmeticFunction.vonMangoldt_apply_prime hp]
theorem smoothing_bounds {x:ℝ} (hx:1<x) (n:ℕ) :
   0≤ smoothing x n∧smoothing x n≤1:=by
 unfold smoothing
 split
 · norm_num
 rename_i hn
 split
 · rename_i hu
   have h:=lt_of_not_ge hn
   have hp:=zero_lt_one.trans hx
   have hq:=hp.trans h
   have hl:=log_pos hx
   constructor
   · exact div_nonneg (log_nonneg ((one_le_div hq).mpr hu)) hl.le
   · rw [div_le_iff₀ hl,one_mul,log_div (by positivity) hq.ne',log_pow]
     push_cast
     linarith [log_le_log hp h.le]
 · norm_num
def pointwiseApprox (A T:ℝ):Prop:=
 ∀ t∈Ioc T (2*T),regularHeight t →
   |π*discrepancy t - argumentPolynomial T t| ≤
     A*(selbergSigma T t - 1/2)*(‖selbergPolynomial T t‖+log t)
theorem square_split {x y a b:ℝ} (h:|x-y|≤a*b) :
   x^2≤a^4+b^4+2*y^2:=by
 have he:=pow_le_pow_left₀ (abs_nonneg _) h 2
 rw [sq_abs] at he
 nlinarith only [he,sq_nonneg (a^2-b^2),sq_nonneg (x-2*y)]
theorem selberg_domination {A T:ℝ} (h:pointwiseApprox A T) :
   ∀ᵐ t ∂volume.restrict (Ioc T (2*T)),
     (selbergError T t)^2≤ scaledShift T t^4+amplitude A T t^4+2*truncation T t^2:=by
 filter_upwards [ae_regularHeight T,ae_restrict_mem measurableSet_Ioc] with t hreg ht
 apply square_split
 rw [selbergError,truncation,sub_sub_sub_cancel_right]
 refine (h t ht hreg).trans_eq ?_
 rw [selbergSigma,amplitude,add_sub_cancel_left]
 ring
def momentBound (f:ℝ→ℝ) (k:ℕ) (B T:ℝ):Prop:=
 IntegrableOn (fun t=> f t^k) (Ioc T (2*T))∧(∫ t in Ioc T (2*T),f t^k)≤B*T
theorem selberg_integrable {T:ℝ} (ht:1≤T) :
   IntegrableOn (fun t=> (selbergError T t)^2) (Ioc T (2*T)):=by
 have he:=(selberg_lp T).integrable_sq
 rw [timeMeasure,max_eq_left ht] at he
 exact (integrable_smul_measure
   (ENNReal.ofReal_pos.mpr (inv_pos.mpr (zero_lt_one.trans_le ht))).ne' ENNReal.ofReal_ne_top).mp he
theorem selberg_mean_square {T A B D C κ c:ℝ} (ht:1<T) (hc:0≤C)
   (hk:0<κ) (hkc:3/100+κ<c) (hd:densityAt T C c)
   (hp:pointwiseApprox A T) (hb:momentBound (amplitude A T) 4 B T)
   (he:momentBound (truncation T) 2 D T) :
   (∫ t in T..2*T,(selbergError T t)^2)≤(shiftBound C κ c 4+B+2*D)*T:=by
 obtain ⟨hi,hu⟩:=shift_moment ht hc hk hkc hd 4
 have hi':Integrable (fun t=> scaledShift T t^4) (volume.restrict (Ioc T (2*T))):=hi
 have hb':Integrable (fun t=> amplitude A T t^4) (volume.restrict (Ioc T (2*T))):=hb.1
 have he':Integrable (fun t=> truncation T t^2) (volume.restrict (Ioc T (2*T))):=he.1
 rw [intervalIntegral.integral_of_le (by linarith)]
 refine (integral_mono_ae (selberg_integrable ht.le) ((hi'.add hb').add (he'.const_mul 2))
   (selberg_domination hp)).trans ?_
 simp only [Pi.add_apply]
 erw [integral_add (hi'.add hb') (he'.const_mul 2),integral_add hi' hb',integral_const_mul]
 linarith only [hu,hb.2,he.2]
theorem selberg_of_estimates {A B D C κ c:ℝ} (hc:0≤C) (hk:0<κ)
   (hkc:3/100+κ<c) (hd:∀ᶠ T in atTop,densityAt T C c)
   (hp:∀ᶠ T in atTop,pointwiseApprox A T)
   (hb:∀ᶠ T in atTop,momentBound (amplitude A T) 4 B T)
   (he:∀ᶠ T in atTop,momentBound (truncation T) 2 D T):selbergL2:=by
 apply selberg_of_bound (C:=shiftBound C κ c 4+B+2*D)
 filter_upwards [eventually_gt_atTop 1,hd,hp,hb,he] with T ht h₁ h₂ h₃ h₄
 exact selberg_mean_square ht hc hk hkc h₁ h₂ h₃ h₄
theorem of_estimates {A B D C κ c:ℝ} (hc:0≤C) (hk:0<κ)
   (hkc:3/100+κ<c) (hd:∀ᶠ T in atTop,densityAt T C c)
   (hp:∀ᶠ T in atTop,pointwiseApprox A T)
   (hb:∀ᶠ T in atTop,momentBound (amplitude A T) 4 B T)
   (he:∀ᶠ T in atTop,momentBound (truncation T) 2 D T) :
   asymptoticallyNormal (fun n=> ordinate n - midpoint n) raw ∧
   asymptoticallyNormal (fun n=> Flog (ordinate n) - Flog (midpoint n)) width ∧
   asymptoticallyNormal (fun n=> ordinate n - phasePoint ((n:ℝ) - 3/2)) raw:=
 of_selberg (selberg_of_estimates hc hk hkc hd hp hb he)
theorem selbergX_log (T:ℝ) (h:1<T) :
   log (selbergX T)=log T/100:=by
 rw [selbergX,log_rpow (zero_lt_one.trans h)]
 ring
def critical (t:ℝ):ℂ:=1/2+Complex.I*t
def gammaPath (t:ℝ):ℂ:=Complex.Gamma (arg t)
def gammaLift (t:ℝ):ℂ:=
 (log ‖gammaPath t‖:ℂ)+Complex.I*((theta t+t*log π/2:ℝ):ℂ)
theorem critical_re (t:ℝ):(critical t).re=1/2:=by
 norm_num [critical,Complex.div_re,Complex.normSq_apply]
theorem path_ne (t:ℝ):gammaPath t≠0:=Complex.Gamma_ne_zero_of_re_pos (arg_pos t)
theorem path_deriv (t:ℝ) :
   HasDerivAt gammaPath (deriv Complex.Gamma (arg t)*(Complex.I/2)) t:=by
 have ha:HasDerivAt arg (Complex.I/2) t:=by
   simpa only [Complex.ofReal_one,mul_one] using! (((hasDerivAt_id' t).ofReal_comp.const_mul Complex.I).div_const 2).const_add (1/4:ℂ)
 exact (gamma_analytic (arg_pos t)).differentiableAt.hasDerivAt.comp t ha
theorem gammaLift_deriv (t:ℝ) :
   HasDerivAt gammaLift (deriv Complex.Gamma (arg t)*(Complex.I/2)/gammaPath t) t:=by
 have hl:=(logNorm_deriv (path_deriv t) (path_ne t)).ofReal_comp
 have ht:=((theta_deriv t).add (((hasDerivAt_id' t).mul_const (log π)).div_const 2)).ofReal_comp
 convert! hl.add (ht.const_mul Complex.I) using 1
 rw [show deriv Complex.Gamma (arg t)*(Complex.I/2)/gammaPath t =
     Complex.I*Complex.digamma (arg t)/2 by
       rw [Complex.digamma_def,logDeriv_apply,gammaPath]; ring]
 unfold speed
 generalize Complex.digamma (arg t)=z
 all_goals
   apply Complex.ext <;>
     norm_num [Complex.div_im,Complex.div_re,Complex.normSq_apply]
   ring
theorem gammaLift_exp (t:ℝ):Complex.exp (gammaLift t)=gammaPath t:=by
 let f (u:ℝ):=Complex.exp (gammaLift u)/gammaPath u
 have hd (u:ℝ):HasDerivAt f 0 u:=by
   convert! (gammaLift_deriv u).cexp.div (path_deriv u) (path_ne u) using 1
   have hp:=path_ne u
   field_simp
   ring
 have he:=is_const_of_deriv_eq_zero (fun u=> (hd u).differentiableAt)
   (fun u=> (hd u).deriv) t 0
 have h₀:gammaPath 0=↑(Real.Gamma (1/4)):=by
   rw [←Complex.Gamma_ofReal]
   simp [gammaPath,arg]
 have ht:theta 0=0:=by simp [theta]
 have hp:=Real.Gamma_pos_of_pos (by norm_num:(0:ℝ)<1/4)
 have hf:f 0=1:=by
   unfold f
   rw [gammaLift,ht,h₀,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
   simp only [zero_mul,zero_div,add_zero,Complex.ofReal_zero,mul_zero]
   rw [←Complex.ofReal_exp,Real.exp_log hp,div_self (by exact_mod_cast hp.ne')]
 exact (div_eq_one_iff_eq (path_ne t)).mp (he.trans hf)
def archLift (t:ℝ):=gammaLift t - (log π:ℂ)*arg t
theorem archLift_im (t:ℝ):(archLift t).im=theta t:=by
 norm_num [archLift,gammaLift,arg,Complex.div_im,Complex.normSq_apply]
 ring
theorem archLift_exp (t:ℝ):Complex.exp (archLift t)=Complex.Gammaℝ (critical t):=by
 have he:critical t/2=arg t:=by unfold critical arg; ring
 rw [Complex.Gammaℝ_def,Complex.cpow_def_of_ne_zero (by exact_mod_cast pi_pos.ne'),
   ← Complex.ofReal_log pi_pos.le,neg_div,he,mul_neg,archLift,sub_eq_add_neg,
   Complex.exp_add,gammaLift_exp,mul_comm]
 rfl
theorem archLift_cont:Continuous archLift:=by
 have h:Continuous gammaLift:=continuous_iff_continuousAt.mpr fun t=>
   (gammaLift_deriv t).continuousAt
 unfold archLift arg
 fun_prop
theorem completion_factor (t:ℝ) :
   completedRiemannZeta (critical t) =
     Complex.exp (archLift t)*riemannZeta (critical t):=by
 have hp:0<(critical t).re:=by rw [critical_re]; norm_num
 have hn:critical t≠0:=by intro h; simp [h] at hp
 rw [archLift_exp,riemannZeta_def_of_ne_zero hn,
   mul_div_cancel₀ _ (Complex.Gammaℝ_ne_zero_of_re_pos hp)]
theorem completion_argument {t:ℝ} {L:ℂ}
   (hL:Complex.exp L=riemannZeta (critical t)) :
   Complex.exp (archLift t+L)=completedRiemannZeta (critical t) ∧
     (archLift t+L).im=theta t+L.im:=by
 exact ⟨by rw [Complex.exp_add,hL,completion_factor],by rw [Complex.add_im,archLift_im]⟩
theorem discrepancy_of_winding {t:ℝ} {L:ℂ}
   (h:(archLift t+L).im=π*((zeroCount t:ℝ) - 1)) :
   π*discrepancy t=L.im:=by
 rw [Complex.add_im,archLift_im] at h
 rw [discrepancy]
 have:=pi_pos
 field_simp
 linarith
theorem selberg_of_winding (L:ℝ→ℂ)
   (hw:∀ t,0<t→ regularHeight t →
     (archLift t+L t).im=π*((zeroCount t:ℝ) - 1))
   {C:ℝ} (hs:∀ᶠ T in atTop,
     (∫ t in T..2*T,((L t).im - primeSum (longCut T) t)^2)≤C*T):selbergL2:=by
 apply selberg_of_bound (C:=C)
 filter_upwards [hs,eventually_gt_atTop 0] with T hT ht
 refine le_trans (le_of_eq ?_) hT
 rw [intervalIntegral.integral_of_le (by linarith),intervalIntegral.integral_of_le (by linarith)]
 apply integral_congr_ae
 filter_upwards [ae_regularHeight T,ae_restrict_mem measurableSet_Ioc] with t h h'
 rw [selbergError,discrepancy_of_winding (hw t (ht.trans h'.1) h)]
theorem archLift_polar (t:ℝ) :
   Complex.Gammaℝ (critical t) =
     (‖Complex.Gammaℝ (critical t)‖:ℂ)*Complex.exp ((theta t:ℂ)*Complex.I):=by
 rw [←archLift_exp,Complex.norm_exp,Complex.ofReal_exp,←Complex.exp_add,
   ← archLift_im t,Complex.re_add_im]
def zetaIncrement (p:ℝ→ℂ) (v:ℂ) (a b:ℝ):=
 ∫ x in a..b,logDeriv riemannZeta (p x)*v
theorem increment_exp {p:ℝ→ℂ} {v:ℂ} {a b:ℝ} (hp:∀ x,HasDerivAt p v x)
   (hs:∀ x∈uIcc a b,p x≠1∧riemannZeta (p x)≠0) :
   riemannZeta (p a)*Complex.exp (zetaIncrement p v a b)=riemannZeta (p b):=by
 let f (x:ℝ):=logDeriv riemannZeta (p x)*v
 let U:={x | p x≠1∧riemannZeta (p x)≠0}
 have hu:IsOpen U:=by
   apply isOpen_iff_mem_nhds.mpr
   intro x hx
   have hc:=(hp x).continuousAt
   have hz:=(differentiableAt_riemannZeta hx.1).continuousAt.comp hc
   exact (hc.eventually_ne hx.1).and (hz.eventually_ne hx.2)
 have hf (x:ℝ) (hx:x∈U):ContinuousAt f x:=by
   have hz:=analyticOn_riemannZeta (p x) hx.1
   exact ((hz.deriv.continuousAt.div hz.continuousAt hx.2).comp (hp x).continuousAt).mul
     continuousAt_const
 let g (x:ℝ):=riemannZeta (p x)*Complex.exp (-zetaIncrement p v a x)
 have hd (x:ℝ) (hx:x∈uIcc a b):HasDerivAt g 0 x:=by
   have hi:IntervalIntegrable f volume a x:=
     (show ContinuousOn f (uIcc a x) from fun y hy=>
       (hf y (hs y (uIcc_subset_uIcc_left hx hy))).continuousWithinAt).intervalIntegrable
   have hF:HasDerivAt (zetaIncrement p v a) (f x) x:=
     intervalIntegral.integral_hasDerivAt_right hi
       (ContinuousAt.stronglyMeasurableAtFilter hu hf x (hs x hx)) (hf x (hs x hx))
   have hz:=(differentiableAt_riemannZeta (hs x hx).1).hasDerivAt.comp x (hp x)
   convert! hz.mul hF.neg.cexp using 1
   simp only [Function.comp_apply,f,logDeriv_apply]
   have hn:=(hs x hx).2
   field_simp
   ring
 have he:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=g) (f':=fun _=> (0:ℂ))
   hd intervalIntegrable_const
 have he':g b=g a:=sub_eq_zero.mp (by simpa using he.symm)
 have ha:g a=riemannZeta (p a):=by simp [g,zetaIncrement]
 rw [ha] at he'
 unfold g at he'
 rw [Complex.exp_neg,←div_eq_mul_inv,div_eq_iff (Complex.exp_ne_zero _)] at he'
 exact he'.symm
def rightPath (y:ℝ):ℂ:=2+Complex.I*y
def crossPath (t x:ℝ):ℂ:=x+Complex.I*t
def zetaLift (t:ℝ):=
 Complex.log (riemannZeta 2)+zetaIncrement rightPath Complex.I 0 t +
   zetaIncrement (crossPath t) 1 2 (1/2)
theorem right_regular (y:ℝ):rightPath y≠1∧riemannZeta (rightPath y)≠0:=by
 have hr:(rightPath y).re=2:=by simp [rightPath]
 refine ⟨?_,riemannZeta_ne_zero_of_one_le_re (by rw [hr]; norm_num)⟩
 intro h
 rw [h,Complex.one_re] at hr
 norm_num at hr
theorem cross_regular {t:ℝ} (ht:0<t) (h:regularHeight t)
   (x:ℝ) (hx:x∈uIcc 2 (1/2:ℝ)) :
   crossPath t x≠1∧riemannZeta (crossPath t x)≠0:=by
 have hi:(crossPath t x).im=t:=by simp [crossPath]
 have hr:(crossPath t x).re=x:=by simp [crossPath]
 constructor
 · intro he
   rw [he,Complex.one_im] at hi
   linarith
 rcases le_or_gt 1 (crossPath t x).re with he | he
 · exact riemannZeta_ne_zero_of_one_le_re he
 intro hz
 rw [uIcc_comm,uIcc_of_le (by norm_num:(1:ℝ)/2≤2)] at hx
 exact h (crossPath t x) ⟨hz,by linarith [hx.1],he,hi.symm ▸ ht,hi.le⟩ hi
theorem zetaLift_exp {t:ℝ} (ht:0<t) (h:regularHeight t) :
   Complex.exp (zetaLift t)=riemannZeta (critical t):=by
 have hr (x:ℝ):HasDerivAt rightPath Complex.I x:=by
   simpa only [Complex.ofReal_one,mul_one] using!
     ((hasDerivAt_id' x).ofReal_comp.const_mul Complex.I).const_add 2
 have hc (x:ℝ):HasDerivAt (crossPath t) 1 x:=by
   simpa only [Complex.ofReal_one] using!
     (hasDerivAt_id' x).ofReal_comp.add_const (Complex.I*t)
 have h₁:=increment_exp (a:=0) (b:=t) hr (fun y _=> right_regular y)
 have h₂:=increment_exp hc (cross_regular ht h)
 have he:rightPath 0=2:=by simp [rightPath]
 have hn:=(right_regular 0).2
 rw [he] at hn h₁
 rw [zetaLift,Complex.exp_add,Complex.exp_add,Complex.exp_log hn,h₁,
   show rightPath t=crossPath t 2 by simp [rightPath,crossPath],h₂]
 simp [critical,crossPath]
def completedAngle (t:ℝ):=(archLift t+zetaLift t).im
theorem completedAngle_spec {t:ℝ} (ht:0<t) (h:regularHeight t) :
   Complex.exp (archLift t+zetaLift t)=completedRiemannZeta (critical t) ∧
     completedAngle t=theta t+(zetaLift t).im:=
 completion_argument (zetaLift_exp ht h)
theorem of_continued_argument
   (hw:∀ t,0<t→ regularHeight t→completedAngle t=π*((zeroCount t:ℝ) - 1))
   {C:ℝ} (hs:∀ᶠ T in atTop,
     (∫ t in T..2*T,((zetaLift t).im - primeSum (longCut T) t)^2)≤C*T) :
   asymptoticallyNormal (fun n=> ordinate n - midpoint n) raw ∧
   asymptoticallyNormal (fun n=> Flog (ordinate n) - Flog (midpoint n)) width ∧
   asymptoticallyNormal (fun n=> ordinate n - phasePoint ((n:ℝ) - 3/2)) raw:=
 of_selberg (selberg_of_winding zetaLift hw hs)
def continuedS (t:ℝ):=(zetaLift t).im/π
theorem count_iff_winding (t:ℝ) :
   (zeroCount t:ℝ)=theta t/π+1+continuedS t ↔
     completedAngle t=π*((zeroCount t:ℝ) - 1):=by
 rw [continuedS,completedAngle,Complex.add_im,archLift_im]
 have:=pi_pos
 field_simp
 constructor <;> intro h <;> linarith
section
variable {ι:Type} (s:Finset ι) (n:ι→ℕ) (b:ι→ℝ)
def dSeries (t:ℝ):ℂ:=
 ∑ i∈s,((b i/√(n i:ℝ):ℝ):ℂ)*wave 1 (n i) t
theorem wave_cross (m k:ℕ) (t:ℝ) :
   wave 1 m t*conj (wave 1 k t)=wave k m t:=by
 simp only [wave,←Complex.exp_conj,map_mul,map_sub,Complex.conj_I,Complex.conj_ofReal,
   ← Complex.exp_add,Complex.ofReal_sub]
 congr 1
 ring
theorem dSeries_square (t:ℝ) :
   (↑(‖dSeries s n b t‖^2):ℂ) =
   ∑ i∈s,∑ j∈s,(↑((b i/√(n i:ℝ))*(b j/√(n j:ℝ))):ℂ) *
     wave (n j) (n i) t:=by
 rw [Complex.sq_norm,←Complex.mul_conj,dSeries,map_sum,Finset.sum_mul_sum]
 refine Finset.sum_congr rfl fun i _=> Finset.sum_congr rfl fun j _=> ?_
 rw [map_mul,Complex.conj_ofReal,mul_mul_mul_comm,wave_cross,Complex.ofReal_mul]
theorem wave_bound {m k X:ℕ} (hm:0< m) (hk:0<k) (hm':m≤X) (hk':k≤X)
   {T:ℝ} (ht:0<T) :
   ‖∫ t in T..2*T,wave k m t‖≤(if k=m then T else 0)+2*X:=by
 have he:=wave_integral hk hm hk' hm' T
 split_ifs at*with h
 · have H:=norm_le_norm_sub_add (∫ t in T..2*T,wave k m t) (T:ℂ)
   rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at H
   linarith
 · simpa using he
theorem dSeries_integral {T:ℝ} (ht:0<T) :
   (∫ t in Ioc T (2*T),‖dSeries s n b t‖^2) ≤
     ∑ i∈s,∑ j∈s,|b i/√(n i:ℝ)| *|b j/√(n j:ℝ)| *
       ‖∫ t in T..2*T,wave (n j) (n i) t‖:=by
 refine (le_abs_self _).trans ?_
 rw [←Real.norm_eq_abs,←Complex.norm_real,←integral_complex_ofReal,
   ← intervalIntegral.integral_of_le (by linarith)]
 simp_rw [dSeries_square]
 rw [intervalIntegral.integral_finsetSum]
 · apply (norm_sum_le _ _).trans
   refine Finset.sum_le_sum fun i _=> ?_
   rw [intervalIntegral.integral_finsetSum]
   · apply (norm_sum_le _ _).trans
     refine Finset.sum_le_sum fun j _=> ?_
     rw [intervalIntegral.integral_const_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
       abs_mul]
   · exact fun j _=> Continuous.intervalIntegrable (by unfold wave; fun_prop) _ _
 · exact fun i _=> Continuous.intervalIntegrable (by unfold wave; fun_prop) _ _
theorem dSeries_moment {X:ℕ} {T D:ℝ} (ht:0<T)
   (hn:∀ i∈s,0<n i∧n i≤X)
   (hb:∀ i∈s,0≤b i∧b i≤1)
   (hf:∀ i∈s,∑ j∈s with n j=n i,b j≤D) :
   (∫ t in Ioc T (2*T),‖dSeries s n b t‖^2) ≤
     (T*(∑ i∈s,b i/n i)+(s.card:ℝ)^2*(2*X))*D:=by
 have hd (i) (hi:i∈s):b i≤D:=
   (Finset.single_le_sum (s:=s.filter (fun j=> n j=n i)) (f:=b) (fun j hj=> (hb j (Finset.mem_filter.mp hj).1).1)
     (Finset.mem_filter.mpr ⟨hi,rfl⟩)).trans (hf i hi)
 have hl (i) (hi:i∈s):|b i/√(n i:ℝ)|≤b i:=by
   have hp:=(hb i hi).1
   rw [abs_of_nonneg (by positivity)]
   exact div_le_self hp (Real.one_le_sqrt.mpr (by exact_mod_cast (hn i hi).1))
 refine (dSeries_integral s n b ht).trans ?_
 rw [add_mul,Finset.mul_sum,Finset.sum_mul,
   show (s.card:ℝ)^2*(2*X)*D=∑ _i∈s,∑ _j∈s,D*(2*X) by
     simp only [Finset.sum_const,nsmul_eq_mul]; ring,←Finset.sum_add_distrib]
 refine Finset.sum_le_sum fun i hi=> ?_
 have hni:0<(n i:ℝ):=by exact_mod_cast (hn i hi).1
 have hbi:=(hb i hi).1
 calc
   _≤∑ j∈s,((if n j=n i then T*(b i/n i)*b j else 0)+D*(2*X)):=by
     refine Finset.sum_le_sum fun j hj=> ?_
     have h:=wave_bound (hn i hi).1 (hn j hj).1 (hn i hi).2 (hn j hj).2 ht
     refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
     rw [mul_add]
     apply add_le_add
     · split
       · rename_i he
         have hbj:=(hb j hj).1
         rw [he,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity),
           div_mul_div_comm,Real.mul_self_sqrt hni.le]
         exact le_of_eq (by ring)
       · simp
     · apply mul_le_mul_of_nonneg_right _ (by positivity)
       exact (mul_le_of_le_one_right (abs_nonneg _) ((hl j hj).trans (hb j hj).2)).trans
         ((hl i hi).trans (hd i hi))
   _≤_:=by
     rw [Finset.sum_add_distrib,←Finset.sum_filter,←Finset.mul_sum]
     exact add_le_add (mul_le_mul_of_nonneg_left (hf i hi) (by positivity)) le_rfl
def pairIndex (p:ℕ×ℕ):=p.1*p.2
def pairWeight (a:ℕ→ℝ) (p:ℕ×ℕ):=a p.1*a p.2
theorem dSeries_pair (S:Finset ℕ) (a:ℕ→ℝ) (hp:∀ m∈S,0< m) (t:ℝ) :
   dSeries S id a t^2=dSeries (S×ˢ S) pairIndex (pairWeight a) t:=by
 rw [sq,dSeries,dSeries,Finset.sum_mul_sum,Finset.sum_product]
 refine Finset.sum_congr rfl fun i hi=> Finset.sum_congr rfl fun j hj=> ?_
 have he:wave 1 i t*wave 1 j t=wave 1 (i*j) t:=by
   have hi':(i:ℝ)≠0:=by exact_mod_cast (hp i hi).ne'
   have hj':(j:ℝ)≠0:=by exact_mod_cast (hp j hj).ne'
   simp only [wave,←Complex.exp_add,Nat.cast_mul,log_mul hi' hj',
     Nat.cast_one,log_one,Complex.ofReal_sub,Complex.ofReal_zero,Complex.ofReal_add]
   congr 1
   ring
 simp only [id_eq,pairIndex,pairWeight,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg i)]
 rw [mul_mul_mul_comm,he,←Complex.ofReal_mul,div_mul_div_comm]
theorem pair_mass (S:Finset ℕ) (a:ℕ→ℝ) :
   ∑ p∈S×ˢ S,pairWeight a p/pairIndex p=(∑ m∈S,a m/m)^2:=by
 rw [sq,Finset.sum_mul_sum,Finset.sum_product]
 simp only [pairWeight,pairIndex,Nat.cast_mul,div_mul_div_comm]
theorem dSeries_cont:Continuous (dSeries s n b):=by
 unfold dSeries wave
 fun_prop
end
section
def nonPrimeMass (n:ℕ):=
 (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n)/(n:ℝ)
def extraMass:=∑' n:ℕ,nonPrimeMass n
theorem extra_bound (s:Finset ℕ):∑ n∈s,nonPrimeMass n≤extraMass:=by
 have hs:Summable nonPrimeMass:=by
   convert! ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div
     (0:ZMod 1) using 1
   funext n
   have h:(n:ZMod 1)=0:=Subsingleton.elim _ _
   simp [nonPrimeMass,ArithmeticFunction.vonMangoldt.residueClass,h]
 exact hs.sum_le_tsum _ (fun n _=> by unfold nonPrimeMass; split <;> positivity)
def terms (N:ℕ):=Finset.Icc 2 N
theorem terms_pos {N n:ℕ} (h:n∈terms N):0<n:=
 lt_of_lt_of_le (by decide:0<2) (Finset.mem_Icc.mp h).1
theorem mangoldt_mass {N:ℕ} (hn:0<N) :
   ∑ n∈terms N,ArithmeticFunction.vonMangoldt n/(n:ℝ)≤2*log N+extraMass:=by
 refine le_trans ?_ (add_le_add (log_weight_bound hn) (extra_bound (terms N)))
 have he:Nat.primesLE N=(terms N).filter Nat.Prime:=by
   ext p
   simp only [terms,Nat.mem_primesLE,Finset.mem_filter,Finset.mem_Icc]
   exact ⟨fun h=> ⟨⟨h.2.two_le,h.1⟩,h.2⟩,fun h=> ⟨h.1.2,h.2⟩⟩
 rw [he,Finset.sum_filter,←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro n _
 by_cases h:n.Prime
 · simp [nonPrimeMass,h,ArithmeticFunction.vonMangoldt_apply_prime h]
 · simp [nonPrimeMass,h]
def decayWeight (L u:ℝ) (a:ℕ→ℝ) (n:ℕ):=
 a n*exp (-(u*(log n/L)))
def controlled (N:ℕ) (L:ℝ) (a:ℕ→ℝ):=
 ∀ n∈terms N,0≤a n∧a n≤ArithmeticFunction.vonMangoldt n/L
variable {N:ℕ} {L u:ℝ} {a:ℕ→ℝ}
theorem log_range (h:log N≤L) {n:ℕ} (hn:n∈terms N):log n≤L:=
 (log_le_log (by exact_mod_cast terms_pos hn)
   (by exact_mod_cast (Finset.mem_Icc.mp hn).2)).trans h
theorem decay_bounds (hl:0<L) (hu:0≤u) (ha:controlled N L a)
   {n:ℕ} (hn:n∈terms N) :
   0≤decayWeight L u a n∧decayWeight L u a n≤ArithmeticFunction.vonMangoldt n/L:=by
 have he:=ha n hn
 have hp:=log_natCast_nonneg n
 exact ⟨mul_nonneg he.1 (exp_pos _).le,
   (mul_le_of_le_one_right he.1 (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans he.2⟩
theorem decay_mass (hl:0<L) (hu:0≤u) (ha:controlled N L a)
   (hn:0<N) (hx:log N≤L) (hm:extraMass≤L) :
   ∑ n∈terms N,decayWeight L u a n/n≤3:=by
 calc
   _≤∑ n∈terms N,ArithmeticFunction.vonMangoldt n/n/L:=by
     refine Finset.sum_le_sum fun n h=> ?_
     rw [div_right_comm _ (n:ℝ) L]
     exact div_le_div_of_nonneg_right (decay_bounds hl hu ha h).2 (Nat.cast_nonneg n)
   _≤_:=by
     rw [←Finset.sum_div,div_le_iff₀ hl]
     linarith [mangoldt_mass hn]
theorem divisor_decay (hl:0<L) (hu:0≤u) {k:ℕ} (hk:log k≤2*L) :
   (log k/L)^2*exp (-(u*(log k/L)))≤4/(1+u)^2:=by
 set r:=log k/L
 have hr:0≤r:=div_nonneg (log_natCast_nonneg k) hl.le
 have hr':r≤2:=(div_le_iff₀ hl).mpr hk
 have h:r*(1+u)≤2*exp (u*r/2):=by linarith [add_one_le_exp (u*r/2)]
 rw [exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by positivity),
   ← mul_pow,show u*r=u*r/2+u*r/2 by ring,Real.exp_add]
 nlinarith only [pow_le_pow_left₀ (by positivity) h 2]
theorem pair_fiber (hl:0<L) (hu:0≤u) (ha:controlled N L a)
   {k:ℕ} (hk:log k≤2*L) :
   ∑ p∈terms N×ˢ terms N with pairIndex p=k,pairWeight (decayWeight L u a) p ≤
     4/(1+u)^2:=by
 let S:=(terms N×ˢ terms N).filter fun p=> pairIndex p=k
 have hp (p) (h:p∈S):p.1∈terms N∧p.2∈terms N∧p.1*p.2=k:=by
   obtain ⟨hs,he⟩:=Finset.mem_filter.mp h
   exact ⟨(Finset.mem_product.mp hs).1,(Finset.mem_product.mp hs).2,he⟩
 have hi:InjOn Prod.fst (S:Set (ℕ×ℕ)):=by
   intro p h q g he
   obtain ⟨h₁,_,h₂⟩:=hp p h
   refine Prod.ext he (Nat.mul_left_cancel (terms_pos h₁) ?_)
   exact h₂.trans (by rw [he,(hp q g).2.2])
 have hs:S.image Prod.fst ⊆ k.divisors:=by
   intro n hn
   obtain ⟨p,h,rfl⟩:=Finset.mem_image.mp hn
   obtain ⟨h₁,h₂,e⟩:=hp p h
   rw [←e]
   exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,(Nat.mul_pos (terms_pos h₁) (terms_pos h₂)).ne'⟩
 have hm:∑ p∈S,ArithmeticFunction.vonMangoldt p.1≤log k:=by
   rw [←Finset.sum_image hi,←ArithmeticFunction.vonMangoldt_sum]
   exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _=> by positivity)
 refine le_trans ?_ (divisor_decay hl hu hk)
 have hlk:=log_natCast_nonneg k
 rw [sq,div_mul_div_comm]
 calc
   _≤∑ p∈S,ArithmeticFunction.vonMangoldt p.1*log k/(L*L) *
       exp (-(u*(log k/L))):=by
     refine Finset.sum_le_sum fun p h=> ?_
     obtain ⟨h₁,h₂,e⟩:=hp p h
     have hlog:log k=log p.1+log p.2:=by
       rw [←e,Nat.cast_mul,log_mul (by exact_mod_cast (terms_pos h₁).ne')
         (by exact_mod_cast (terms_pos h₂).ne')]
     have hh:ArithmeticFunction.vonMangoldt p.2≤log k:=
       ArithmeticFunction.vonMangoldt_le_log.trans (by linarith [log_natCast_nonneg p.1])
     unfold pairWeight decayWeight
     rw [mul_mul_mul_comm,←Real.exp_add,show -(u*(log p.1/L))+-(u*(log p.2/L)) =
       -(u*(log k/L)) by rw [hlog]; ring,←div_mul_div_comm]
     exact mul_le_mul_of_nonneg_right (mul_le_mul (ha _ h₁).2
       ((ha _ h₂).2.trans (div_le_div_of_nonneg_right hh hl.le)) (ha _ h₂).1
       (by positivity)) (exp_pos _).le
   _≤_:=by
     rw [←Finset.sum_mul,←Finset.sum_div,←Finset.sum_mul]
     gcongr
end
section
def horizontal (N:ℕ) (L:ℝ) (a:ℕ→ℝ) (u:ℝ):=
 dSeries (terms N) id (decayWeight L u a)
def diffWeight (L:ℝ) (a:ℕ→ℝ) (n:ℕ):=a n*(log n/L)
structure momentRange (N:ℕ) (T:ℝ):Prop where
 large:1<T
 pos:0<N
 small:(N:ℝ)^6≤T
 logs:log N≤log T
 mass:extraMass≤log T
variable {N:ℕ} {T L u:ℝ} {a:ℕ→ℝ}
theorem terms_card (N:ℕ):(terms N).card≤N:=by
 rw [terms,Nat.card_Icc]
 omega
theorem diff_control (hr:momentRange N T) (ha:controlled N (log T) a) :
   controlled N (log T) (diffWeight (log T) a):=by
 intro n hn
 have h:=ha n hn
 have hl:=log_pos hr.large
 have hn':=log_natCast_nonneg n
 exact ⟨mul_nonneg h.1 (by positivity),
   (mul_le_of_le_one_right h.1 ((div_le_one hl).mpr (log_range hr.logs hn))).trans h.2⟩
theorem fixed_fourth (hr:momentRange N T) (ha:controlled N (log T) a) (hu:0≤u) :
   (∫ t in Ioc T (2*T),‖horizontal N (log T) a u t‖^4)≤44*T/(1+u)^2:=by
 let S:=terms N
 let b:=decayWeight (log T) u a
 have hl:=log_pos hr.large
 have ht:=zero_lt_one.trans hr.large
 have hb (n) (h:n∈S):0≤b n∧b n≤1:=by
   have h':=decay_bounds hl hu ha h
   exact ⟨h'.1,h'.2.trans ((div_le_one hl).mpr
     (ArithmeticFunction.vonMangoldt_le_log.trans (log_range hr.logs h)))⟩
 have hn (p) (h:p∈S×ˢ S):0<pairIndex p∧pairIndex p≤N^2:=by
   obtain ⟨h₁,h₂⟩:=Finset.mem_product.mp h
   rw [pairIndex,sq]
   exact ⟨Nat.mul_pos (terms_pos h₁) (terms_pos h₂),
     Nat.mul_le_mul (Finset.mem_Icc.mp h₁).2 (Finset.mem_Icc.mp h₂).2⟩
 have hw (p) (h:p∈S×ˢ S):0≤pairWeight b p∧pairWeight b p≤1:=by
   obtain ⟨h₁,h₂⟩:=Finset.mem_product.mp h
   exact ⟨mul_nonneg (hb _ h₁).1 (hb _ h₂).1,
     mul_le_one₀ (hb _ h₁).2 (hb _ h₂).1 (hb _ h₂).2⟩
 have hf (p) (h:p∈S×ˢ S) :
     ∑ q∈S×ˢ S with pairIndex q=pairIndex p,pairWeight b q≤4/(1+u)^2:=by
   apply pair_fiber hl hu ha
   have hx:=log_le_log (by exact_mod_cast (hn p h).1:(0:ℝ)<pairIndex p)
     (show (pairIndex p:ℝ)≤(N:ℝ)^2 by exact_mod_cast (hn p h).2)
   rw [log_pow] at hx
   push_cast at hx
   linarith [hr.logs]
 have he (t):‖horizontal N (log T) a u t‖^4 =
     ‖dSeries (S×ˢ S) pairIndex (pairWeight b) t‖^2:=by
   rw [←dSeries_pair S b (fun _ h=> terms_pos h),norm_pow,←pow_mul]
   rfl
 simp_rw [he]
 refine (dSeries_moment _ _ _ ht hn hw hf).trans ?_
 rw [pair_mass,Finset.card_product]
 push_cast
 have hm:(∑ n∈S,b n/n)^2≤3^2:=
   pow_le_pow_left₀ (Finset.sum_nonneg (fun n h=> div_nonneg (hb n h).1 (Nat.cast_nonneg n)))
     (decay_mass hl hu ha hr.pos hr.logs hr.mass) _
 have hc:(S.card:ℝ)≤N:=by exact_mod_cast terms_card N
 calc
   _≤(T*3^2+((N:ℝ)*N)^2*(2*N^2))*(4/(1+u)^2):=by gcongr
   _≤_:=by
     rw [←mul_div_assoc]
     apply div_le_div_of_nonneg_right _ (sq_nonneg _)
     linarith only [hr.small]
theorem horizontal_deriv (N:ℕ) (L:ℝ) (a:ℕ→ℝ) (u t:ℝ) :
   HasDerivAt (fun v=> horizontal N L a v t) (-horizontal N L (diffWeight L a) u t) u:=by
 unfold horizontal dSeries
 rw [←Finset.sum_neg_distrib]
 apply HasDerivAt.fun_sum
 intro i _
 have h:=((((hasDerivAt_id' u).mul_const (log i/L)).neg.exp.const_mul (a i)).div_const
   (√(i:ℝ))).ofReal_comp.mul_const (wave 1 i t)
 convert! h using 1
 simp only [id_eq,decayWeight,diffWeight,Pi.neg_apply]
 push_cast
 ring
theorem horizontal_cont (N:ℕ) (L:ℝ) (a:ℕ→ℝ) :
   Continuous (fun p:ℝ×ℝ=> horizontal N L a p.1 p.2):=by
 unfold horizontal dSeries wave decayWeight
 fun_prop
def fourthRate (N:ℕ) (L:ℝ) (a:ℕ→ℝ) (u t:ℝ):=
 4*(‖horizontal N L a u t‖^4+‖horizontal N L (diffWeight L a) u t‖^4)
theorem fourthRate_cont (N:ℕ) (L:ℝ) (a:ℕ→ℝ) :
   Continuous (Function.uncurry (fourthRate N L a)):=
 continuous_const.mul (((horizontal_cont N L a).norm.pow 4).add
   ((horizontal_cont N L (diffWeight L a)).norm.pow 4))
theorem fourthRate_bound (hr:momentRange N T) (ha:controlled N (log T) a) (hu:0≤u) :
   (∫ t in Ioc T (2*T),fourthRate N (log T) a u t)≤352*T/(1+u)^2:=by
 have hi (b:ℕ→ℝ):IntegrableOn (fun t=> ‖horizontal N (log T) b u t‖^4)
     (Ioc T (2*T)):=((dSeries_cont _ _ _).norm.pow 4).integrableOn_Icc.mono_set Ioc_subset_Icc_self
 unfold fourthRate
 rw [integral_const_mul,integral_add (hi a) (hi _)]
 refine (mul_le_mul_of_nonneg_left (add_le_add (fixed_fourth hr ha hu)
   (fixed_fourth hr (diff_control hr ha) hu)) (by norm_num:(0:ℝ)≤4)).trans_eq ?_
 ring
theorem fourthRate_nn (N:ℕ) (L:ℝ) (a:ℕ→ℝ) (u t:ℝ) :
   0≤fourthRate N L a u t:=by
 unfold fourthRate
 positivity
end
section
theorem fourth_slope (z w:ℂ) :
   2*‖z‖^2*(2*inner ℝ z w)≤4*(‖z‖^4+‖w‖^4):=by
 have h:=(le_abs_self _).trans (abs_real_inner_le_norm z w)
 have hs:2*inner ℝ z w≤‖z‖^2+‖w‖^2:=by
   nlinarith only [h,sq_nonneg (‖z‖-‖w‖)]
 nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg ‖z‖),
   sq_nonneg (‖z‖^2-‖w‖^2),sq_nonneg (‖z‖^2),sq_nonneg (‖w‖^2)]
def fourthMax (N:ℕ) (L:ℝ) (a:ℕ→ℝ) (U t:ℝ):=
 ‖horizontal N L a 0 t‖^4+∫ u in Ioc 0 U,fourthRate N L a u t
variable {N:ℕ} {L T U u:ℝ} {a:ℕ→ℝ}
theorem fourth_ftc {f g:ℝ→ℂ} (hf:∀ v,HasDerivAt f (g v) v)
   (hg:Continuous g) (hu:0≤u) (hu':u≤U) :
   ‖f u‖^4≤‖f 0‖^4+∫ v in Ioc 0 U,4*(‖f v‖^4+‖g v‖^4):=by
 have hc:Continuous f:=continuous_iff_continuousAt.mpr fun v=> (hf v).continuousAt
 let d (v:ℝ):=2*‖f v‖^2*(2*inner ℝ (f v) (g v))
 let r (v:ℝ):=4*(‖f v‖^4+‖g v‖^4)
 have hd:Continuous d:=by unfold d; fun_prop
 have hr:Continuous r:=by unfold r; fun_prop
 have hder (v:ℝ):HasDerivAt (fun x=> ‖f x‖^4) (d v) v:=by
   simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one,←pow_mul,Nat.reduceMul,d]
     using ((hf v).norm_sq.fun_pow 2)
 have hi:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=u)
   (fun v _=> hder v) (hd.intervalIntegrable 0 u)
 have h₁:=intervalIntegral.integral_mono_on hu (hd.intervalIntegrable 0 u (μ:=volume))
   (hr.intervalIntegrable 0 u) (fun v _=> fourth_slope (f v) (g v))
 have h₂:=intervalIntegral.integral_mono_interval le_rfl hu hu'
   (Eventually.of_forall (fun v=> show 0≤r v by unfold r; positivity))
   (hr.intervalIntegrable 0 U (μ:=volume))
 rw [hi] at h₁
 rw [intervalIntegral.integral_of_le (hu.trans hu')] at h₂
 exact sub_le_iff_le_add'.mp (h₁.trans h₂)
theorem horizontal_max (hu:0≤u) (hu':u≤U) (t:ℝ) :
   ‖horizontal N L a u t‖^4≤fourthMax N L a U t:=by
 have hc (b:ℕ→ℝ):Continuous (fun v=> horizontal N L b v t):=
   continuous_iff_continuousAt.mpr fun v=> (horizontal_deriv N L b v t).continuousAt
 have he:=fourth_ftc (fun v=> horizontal_deriv N L a v t)
   (hc (diffWeight L a)).neg hu hu'
 simp only [norm_neg] at he
 exact he
theorem reciprocal_square_integral (hU:0≤U) {B:ℝ} (hb:0≤B) :
   (∫ u in Ioc 0 U,B/(1+u)^2)≤B:=by
 have hi:ContinuousOn (fun u=> B/(1+u)^2) (uIcc 0 U):=by
   rw [uIcc_of_le hU]
   exact continuousOn_const.div (by fun_prop) fun u hu=> by have:=hu.1; positivity
 have hd (v:ℝ) (hv:v∈uIcc 0 U) :
     HasDerivAt (fun u=> -B*(1+u)⁻¹) (B/(1+v)^2) v:=by
   rw [uIcc_of_le hU] at hv
   have hn:1+v≠0:=by linarith [hv.1]
   convert! (((hasDerivAt_id' v).const_add 1).inv hn).const_mul (-B) using 1
   ring
 rw [←intervalIntegral.integral_of_le hU,
   intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi.intervalIntegrable]
 simp only [add_zero,inv_one,mul_one]
 linarith [show 0≤B*(1+U)⁻¹ by positivity]
theorem fourthMax_integral (hr:momentRange N T) (ha:controlled N (log T) a)
   (hU:0≤U) :
   IntegrableOn (fourthMax N (log T) a U) (Ioc T (2*T)) ∧
   (∫ t in Ioc T (2*T),fourthMax N (log T) a U t)≤396*T:=by
 let μ:Measure ℝ:=volume.restrict (Ioc T (2*T))
 let ν:Measure ℝ:=volume.restrict (Ioc 0 U)
 let r:=fourthRate N (log T) a
 have ht:=zero_lt_one.trans hr.large
 have hi:Integrable (Function.uncurry r) (ν.prod μ):=by
   unfold ν μ
   rw [Measure.prod_restrict]
   exact ((fourthRate_cont N (log T) a).continuousOn.integrableOn_compact
     (isCompact_Icc.prod isCompact_Icc)).mono_set
       (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
 have h₁:Integrable (fun t=> ‖horizontal N (log T) a 0 t‖^4) μ:=
   ((dSeries_cont _ _ _).norm.pow 4).integrableOn_Ioc
 have h₂:Integrable (fun t=> ∫ u,r u t ∂ν) μ:=hi.integral_prod_right
 refine ⟨h₁.add h₂,?_⟩
 change (∫ t,‖horizontal N (log T) a 0 t‖^4+(∫ u,r u t ∂ν) ∂μ)≤_
 rw [integral_add h₁ h₂,←integral_integral_swap (f:=r) hi]
 have hj:Integrable (fun u=> 352*T/(1+u)^2) ν:=by
   have hc:ContinuousOn (fun u=> 352*T/(1+u)^2) (Icc 0 U):=
     continuousOn_const.div (by fun_prop) fun u hu=> by have:=hu.1; positivity
   exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
 have hb:(∫ u,(∫ t,r u t ∂μ) ∂ν)≤352*T:=by
   refine (integral_mono_ae hi.integral_prod_left hj ?_).trans
     (reciprocal_square_integral hU (by positivity))
   filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
   exact fourthRate_bound hr ha hu.1.le
 have h₀:=fixed_fourth hr ha (le_refl 0)
 simp only [add_zero,one_pow,div_one] at h₀
 exact (add_le_add h₀ hb).trans_eq (by ring)
theorem horizontal_difference (hu:0≤u) (hu':u≤U) (t:ℝ) :
   ‖horizontal N L a u t - horizontal N L a 0 t‖ ≤
     √(√(fourthMax N L (diffWeight L a) U t))*u:=by
 have h:=(convex_Icc (0:ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le
   (fun v _=> (horizontal_deriv N L a v t).hasDerivWithinAt)
   (C:=√(√(fourthMax N L (diffWeight L a) U t))) (by
     intro v hv
     rw [norm_neg,←Real.sqrt_sq (norm_nonneg _),←Real.sqrt_sq (sq_nonneg _)]
     exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by
       rw [←pow_mul]; exact horizontal_max hv.1 (hv.2.trans hu') t)))
   (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu)
 simpa [Real.norm_eq_abs,abs_of_nonneg hu] using h
theorem horizontal_difference_sq (hu:0≤u) (hu':u≤U) (t:ℝ) :
   ‖horizontal N L a u t - horizontal N L a 0 t‖^2 ≤
     (fourthMax N L (diffWeight L a) U t+u^4)/2:=by
 have he:=pow_le_pow_left₀ (norm_nonneg _)
   (horizontal_difference (N:=N) (L:=L) (a:=a) hu hu' t) 2
 rw [mul_pow,Real.sq_sqrt (sqrt_nonneg _)] at he
 set M:=fourthMax N L (diffWeight L a) U t
 have hm:0≤M:=(pow_nonneg (norm_nonneg _) 4).trans (horizontal_max hu hu' t)
 nlinarith only [he,sq_nonneg (√M - u^2),Real.sq_sqrt hm]
end
def selbergN (T:ℝ):=⌊selbergX T^2⌋₊
theorem selbergX_gt {T:ℝ} (ht:1<T):1<selbergX T:=
 Real.one_lt_rpow ht (by norm_num)
theorem longCut_floor {T:ℝ} (ht:1<T):longCut T=⌊selbergX T⌋₊:=by
 rw [longCut,←selbergX_log T ht,exp_log (zero_lt_one.trans (selbergX_gt ht))]
theorem selberg_range {T:ℝ} (ht:1<T) (hm:extraMass≤log T) :
   momentRange (selbergN T) T:=by
 have hx:=selbergX_gt ht
 have hx':=zero_lt_one.trans hx
 have hn:1≤ selbergN T:=(Nat.le_floor_iff (by positivity:0≤ selbergX T^2)).mpr
   (by push_cast; nlinarith)
 have he:(selbergN T:ℝ)≤ selbergX T^2:=Nat.floor_le (sq_nonneg _)
 have hl:=log_pos ht
 refine ⟨ht,hn,?_,?_,hm⟩
 · refine (pow_le_pow_left₀ (Nat.cast_nonneg _) he 6).trans ?_
   apply (log_le_log_iff (by positivity) (zero_lt_one.trans ht)).mp
   rw [log_pow,log_pow,selbergX_log T ht]
   push_cast
   linarith
 · have hh:=log_le_log (by exact_mod_cast hn:(0:ℝ)<selbergN T) he
   rw [log_pow,selbergX_log T ht] at hh
   push_cast at hh
   linarith
def argumentWeight (T:ℝ) (n:ℕ):=weightedLambda (selbergX T) n/log n
def normalizedWeight (T:ℝ):=diffWeight (log T) (argumentWeight T)
theorem terms_log {N n:ℕ} (hn:n∈terms N):log 2≤log n:=
 log_le_log (by norm_num) (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
theorem terms_log_pos {N n:ℕ} (hn:n∈terms N):0<log n:=
 (log_pos (by norm_num:(1:ℝ)<2)).trans_le (terms_log hn)
theorem weighted_bounds {T:ℝ} (ht:1<T) (n:ℕ) :
   0≤weightedLambda (selbergX T) n ∧
   weightedLambda (selbergX T) n≤ArithmeticFunction.vonMangoldt n:=by
 have h:=smoothing_bounds (selbergX_gt ht) n
 exact ⟨mul_nonneg (by positivity) h.1,mul_le_of_le_one_right (by positivity) h.2⟩
theorem normalized_eq {N n:ℕ} (hn:n∈terms N) (T:ℝ) :
   normalizedWeight T n=weightedLambda (selbergX T) n/log T:=by
 unfold normalizedWeight diffWeight argumentWeight
 rw [←mul_div_assoc,div_mul_cancel₀ _ (terms_log_pos hn).ne']
theorem normalized_control {T:ℝ} (ht:1<T) :
   controlled (selbergN T) (log T) (normalizedWeight T):=by
 intro n hn
 rw [normalized_eq hn]
 exact ⟨div_nonneg (weighted_bounds ht n).1 (log_pos ht).le,
   div_le_div_of_nonneg_right (weighted_bounds ht n).2 (log_pos ht).le⟩
theorem decay_wave_eq {n:ℕ} (hn:0<n) (a:ℕ→ℝ) (L u t:ℝ) :
   (↑(decayWeight L u a n/√(n:ℝ)):ℂ)*wave 1 n t =
     (a n:ℂ)/(n:ℂ)^((↑(1/2+u/L:ℝ):ℂ)+t*Complex.I):=by
 have hn':(0:ℝ)<n:=by exact_mod_cast hn
 have hs:√(n:ℝ)=exp (log n/2):=by rw [Real.exp_half,Real.exp_log hn']
 have he:Complex.log (n:ℂ)=(log n:ℂ):=by
   rw [Complex.ofReal_log hn'.le,Complex.ofReal_natCast]
 rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'),he,decayWeight,hs,
   Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_exp,
   wave,Nat.cast_one,log_one,div_eq_mul_inv,←Complex.exp_neg,
   div_eq_mul_inv (a n:ℂ),←Complex.exp_neg]
 simp only [mul_assoc,←Complex.exp_add]
 congr 2
 simp only [Complex.ofReal_sub,Complex.ofReal_zero,Complex.ofReal_neg,Complex.ofReal_mul,
   Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_ofNat]
 ring
theorem horizontal_eq (N:ℕ) (a:ℕ→ℝ) (L u t:ℝ) :
   horizontal N L a u t=∑ n∈terms N,
     (a n:ℂ)/(n:ℂ)^((↑(1/2+u/L:ℝ):ℂ)+t*Complex.I):=
 Finset.sum_congr rfl fun _ hn=> decay_wave_eq (terms_pos hn) a L u t
theorem argument_eq (T t:ℝ) :
   argumentPolynomial T t =
   (horizontal (selbergN T) (log T) (argumentWeight T) (scaledShift T t) t).im:=by
 rw [horizontal_eq,argumentPolynomial]
 congr 1
 refine Finset.sum_congr rfl fun n _=> ?_
 rw [argumentWeight,Complex.ofReal_div]
 unfold selbergSigma
 ring
theorem amplitude_eq {T:ℝ} (ht:1<T) (A t:ℝ) :
   amplitude A T t=A*(‖horizontal (selbergN T) (log T) (normalizedWeight T)
     (scaledShift T t) t‖+log t/log T):=by
 have he:horizontal (selbergN T) (log T) (normalizedWeight T) (scaledShift T t) t =
     selbergPolynomial T t/(log T:ℂ):=by
   rw [horizontal_eq,selbergPolynomial,Finset.sum_div]
   refine Finset.sum_congr rfl fun n hn=> ?_
   rw [normalized_eq hn,Complex.ofReal_div,div_right_comm]
   rfl
 rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (log_pos ht),
   amplitude,add_div]
theorem shift_interval {T:ℝ} (ht:1<T) (t:ℝ) :
   0≤ scaledShift T t∧scaledShift T t≤400+log T:=by
 have hl:=log_pos ht
 refine ⟨by linarith [shift_lower T t],?_⟩
 rcases shift_cases T t with h | ⟨z,hz,_,h⟩
 · linarith
 rw [zerosTo,Set.Finite.mem_toFinset] at hz
 have hh:|z.re - 1/2|≤1/2:=abs_le.mpr
   ⟨by linarith [hz.2.1],by linarith [hz.2.2.1]⟩
 rw [h,distanceFromLine]
 linarith [mul_le_mul_of_nonneg_right hh hl.le]
theorem measurable_diagonal (g:ℝ→ℝ→ℂ)
   (hg:Continuous (fun p:ℝ×ℝ=> g p.1 p.2)) (v:ℝ→ℝ) (hv:Measurable v) :
   Measurable (fun t=> g (v t) t):=by
 have hh:Measurable (fun t:ℝ=> (v t,t)):=hv.prodMk measurable_id
 exact hg.measurable.comp hh
theorem shifted_meas (T:ℝ) (a:ℕ→ℝ) :
   Measurable (fun t=> horizontal (selbergN T) (log T) a (scaledShift T t) t):=
 measurable_diagonal (horizontal (selbergN T) (log T) a)
   (horizontal_cont (selbergN T) (log T) a) (scaledShift T) (shift_meas T)
def mirrorZero (z:ℂ):=1 - conj z
theorem mirror_mem {T:ℝ} {z:ℂ} (hz:z∈zerosTo T):mirrorZero z∈zerosTo T:=by
 rw [zerosTo,Set.Finite.mem_toFinset] at hz ⊢
 obtain ⟨hz,hr,hr',hi,hi'⟩:=hz
 have h₁:∀ n:ℕ,conj z≠-n:=by
   intro n he
   have he':=congrArg Complex.im he
   simp only [Complex.conj_im,Complex.neg_im,Complex.natCast_im] at he'
   linarith
 have h₂:conj z≠1:=by
   intro he
   have he':=congrArg Complex.im he
   simp only [Complex.conj_im,Complex.one_im] at he'
   linarith
 refine ⟨?_,?_,?_,?_,?_⟩
 · rw [mem_riemannZetaZeros,mirrorZero,riemannZeta_one_sub h₁ h₂,riemannZeta_conj,
     mem_riemannZetaZeros.mp hz,map_zero,mul_zero]
 all_goals
   simp [mirrorZero]
   linarith
theorem zeta_order_finite {z:ℂ} (hz:z∈riemannZetaZeros) :
   analyticOrderAt riemannZeta z≠⊤:=by
 intro h
 have hm:riemannZetaZeros∈𝓝[≠] z:=
   eventually_nhdsWithin_of_eventually_nhds (analyticOrderAt_eq_top.mp h)
 have he:=isDiscrete_iff_nhdsNE.mp isDiscrete_riemannZetaZeros z hz
 rw [inf_eq_left.mpr (le_principal_iff.mpr hm)] at he
 exact NeBot.ne inferInstance he
theorem strip_order_pos {T:ℝ} {z:ℂ} (hz:z∈zerosTo T) :
   1≤(analyticOrderNatAt riemannZeta z:ℝ):=by
 rw [zerosTo,Set.Finite.mem_toFinset] at hz
 have hn:z≠1:=by
   intro h
   have hi:=hz.2.2.2.1
   simp [h] at hi
 have ha:=analyticOn_riemannZeta z hn
 have hp:analyticOrderNatAt riemannZeta z≠0:=by
   intro he
   have hc:=Nat.cast_analyticOrderNatAt (zeta_order_finite hz.1)
   rw [he,Nat.cast_zero] at hc
   exact (ha.analyticOrderAt_ne_zero.mpr hz.1) hc.symm
 exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
theorem zerosTo_card (T:ℝ):((zerosTo T).card:ℝ)≤zeroCount (3*T):=by
 rw [count_sum,Nat.cast_sum]
 have h:((zerosTo T).card:ℝ)=∑ _z∈zerosTo T,(1:ℝ):=by simp
 rw [h]
 exact Finset.sum_le_sum fun _ hz=> strip_order_pos hz
def rightZeros (T j:ℝ):=
 (zerosTo T).filter fun z=> j≤(z.re - 1/2)*log T
theorem mirror_count (T j:ℝ) :
   ((zerosTo T).filter fun z=> j≤distanceFromLine T z).card ≤
     2*(rightZeros T j).card:=by
 classical
 let S:=rightZeros T j
 have hsub:((zerosTo T).filter fun z=> j≤distanceFromLine T z) ⊆
     S∪S.image mirrorZero:=by
   intro z hz
   obtain ⟨hz,h⟩:=Finset.mem_filter.mp hz
   rw [distanceFromLine] at h
   rcases le_total 0 (z.re - 1/2) with he | he
   · rw [abs_of_nonneg he] at h
     exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,h⟩)
   · rw [abs_of_nonpos he] at h
     apply Finset.mem_union_right
     refine Finset.mem_image.mpr ⟨mirrorZero z,Finset.mem_filter.mpr ⟨mirror_mem hz,?_⟩,?_⟩
     · simpa only [mirrorZero,Complex.sub_re,Complex.one_re,Complex.conj_re,
         show 1 - z.re - 1/2=-(z.re - 1/2) by ring] using h
     · simp [mirrorZero]
 rw [two_mul]
 exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
   (Nat.add_le_add_left Finset.card_image_le _))
def excessSum (T σ:ℝ):=
 ∑ z∈zerosTo T,max 0 (z.re - σ)*(analyticOrderNatAt riemannZeta z:ℝ)
theorem excess_count {T:ℝ} (ht:1<T) (j:ℝ) :
   ((rightZeros T j).card:ℝ)≤excessSum T (1/2+(j-1)/log T)*log T:=by
 have hl:=log_pos ht
 let σ:=1/2+(j-1)/log T
 let f (z:ℂ):=max 0 (z.re - σ)*(analyticOrderNatAt riemannZeta z:ℝ)
 have hn (z:ℂ):0≤f z:=mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _)
 have hh:(∑ z∈rightZeros T j,f z)≤excessSum T σ:=
   Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun z _ _=> hn z)
 refine le_trans ?_ (mul_le_mul_of_nonneg_right hh hl.le)
 rw [Finset.sum_mul]
 have he:((rightZeros T j).card:ℝ)=∑ _z∈rightZeros T j,(1:ℝ):=by simp
 rw [he]
 refine Finset.sum_le_sum fun z hz=> ?_
 obtain ⟨hz,h⟩:=Finset.mem_filter.mp hz
 have hx:1≤(z.re - σ)*log T:=by
   unfold σ
   rw [←sub_sub,sub_mul,div_mul_cancel₀ _ hl.ne']
   linarith
 exact hx.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
   (le_mul_of_one_le_right (le_max_left _ _) (strip_order_pos hz))) hl.le)
theorem density_of_excess {T B c:ℝ} (ht:1<T)
   (he:∀ j:ℕ,excessSum T (1/2+((j:ℝ)-1)/log T)≤B*T*exp (-c*((j:ℝ)-1))) :
   densityAt T (2*B*exp c) c:=by
 intro j
 have h:=(Nat.cast_le (α:=ℝ)).mpr (mirror_count T j)
 push_cast at h
 refine h.trans ((mul_le_mul_of_nonneg_left ((excess_count ht j).trans
   (mul_le_mul_of_nonneg_right (he j) (log_pos ht).le)) (by norm_num:(0:ℝ)≤2)).trans_eq ?_)
 rw [show -c*((j:ℝ)-1)=c+-c*j by ring,Real.exp_add]
 ring
def remainderWeight (T:ℝ) (n:ℕ):=
 if n∈Nat.primesLE (longCut T) then 0 else argumentWeight T n
def remainderSeries (T:ℝ):=dSeries (terms (selbergN T)) id (remainderWeight T)
theorem remainder_bounds {T:ℝ} (ht:1<T) {n:ℕ} (hn:n∈terms (selbergN T)) :
   0≤remainderWeight T n∧remainderWeight T n≤1:=by
 unfold remainderWeight argumentWeight
 split
 · norm_num
 exact ⟨div_nonneg (weighted_bounds ht n).1 (terms_log_pos hn).le,
   (div_le_one (terms_log_pos hn)).mpr
     ((weighted_bounds ht n).2.trans ArithmeticFunction.vonMangoldt_le_log)⟩
theorem remainder_le {T:ℝ} (ht:1<T) {n:ℕ} (hn:n∈terms (selbergN T)) :
   remainderWeight T n/n ≤
     100*(ArithmeticFunction.vonMangoldt n/n/log T)+nonPrimeMass n/log 2:=by
 have hl:=log_pos ht
 have h₂:=log_pos (by norm_num:(1:ℝ)<2)
 have hp:=terms_log_pos hn
 have hx:=selbergX_gt ht
 have hs:=weighted_bounds ht n
 unfold remainderWeight nonPrimeMass
 split
 · simp only [zero_div]
   split <;> positivity
 rename_i he
 unfold argumentWeight
 rw [div_right_comm]
 split
 · rename_i h
   have hlt:selbergX T<(n:ℝ):=by
     by_contra! hle
     apply he
     rw [longCut_floor ht,Nat.mem_primesLE]
     exact ⟨(Nat.le_floor_iff (zero_lt_one.trans hx).le).mpr hle,h⟩
   have hh:=log_le_log (zero_lt_one.trans hx) hlt.le
   rw [selbergX_log T ht] at hh
   rw [zero_div,zero_div,add_zero,show 100*(ArithmeticFunction.vonMangoldt n/n/log T) =
     ArithmeticFunction.vonMangoldt n/n/(log T/100) by ring]
   exact div_le_div₀ (by positivity) (div_le_div_of_nonneg_right hs.2 (Nat.cast_nonneg n))
     (by positivity) hh
 · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
   exact div_le_div₀ (by positivity) (div_le_div_of_nonneg_right hs.2 (Nat.cast_nonneg n))
     h₂ (terms_log hn)
def remainderConstant:=300+extraMass/log 2
theorem remainder_mass {T:ℝ} (hr:momentRange (selbergN T) T) :
   ∑ n∈terms (selbergN T),remainderWeight T n/n≤remainderConstant:=by
 have hl:=log_pos hr.large
 refine (Finset.sum_le_sum (fun n h=> remainder_le hr.large h)).trans ?_
 rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_div,←Finset.sum_div,
   remainderConstant]
 apply add_le_add
 · rw [←mul_div_assoc,div_le_iff₀ hl]
   linarith only [hr.logs,hr.mass,mangoldt_mass hr.pos]
 · exact div_le_div_of_nonneg_right (extra_bound _) (log_pos (by norm_num)).le
theorem remainder_moment {T:ℝ} (hr:momentRange (selbergN T) T) :
   (∫ t in Ioc T (2*T),‖remainderSeries T t‖^2)≤(remainderConstant+2)*T:=by
 let N:=selbergN T
 have ht:=zero_lt_one.trans hr.large
 have h:=dSeries_moment (terms N) id (remainderWeight T) (X:=N) (D:=1) ht
   (fun _ hn=> ⟨terms_pos hn,(Finset.mem_Icc.mp hn).2⟩)
   (fun _ hn=> remainder_bounds hr.large hn) (by
     intro i hi
     rw [Finset.sum_filter]
     simp only [id_eq,Finset.sum_ite_eq',if_pos hi]
     exact (remainder_bounds hr.large hi).2)
 simp only [id_eq,mul_one] at h
 have hh:(N:ℝ)^3≤T:=
   (pow_le_pow_right₀ (by exact_mod_cast hr.pos:(1:ℝ)≤N) (by decide:3≤6)).trans hr.small
 have hc:((terms N).card:ℝ)≤N:=by exact_mod_cast terms_card N
 refine h.trans ?_
 have he:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2)
   (show 0≤2*(N:ℝ) by positivity)
 unfold N at *
 linarith only [he,hh,mul_le_mul_of_nonneg_left (remainder_mass hr) ht.le]
theorem prime_wave_im (n:ℕ) (t:ℝ) :
   ((↑(1/√(n:ℝ):ℝ):ℂ)*wave 1 n t).im=-sin (t*log n)/√(n:ℝ):=by
 have h:wave 1 n t=Complex.exp ((↑(-(t*log n):ℝ):ℂ)*Complex.I):=by
   rw [wave,Nat.cast_one,log_one,zero_sub,Complex.ofReal_neg,Complex.ofReal_neg,
     Complex.ofReal_mul]
   congr 1
   ring
 rw [h,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Complex.exp_ofReal_mul_I_im,Real.sin_neg]
 ring
theorem remainder_identity {T:ℝ} (ht:1<T) (t:ℝ) :
   (horizontal (selbergN T) (log T) (argumentWeight T) 0 t).im - primeSum (longCut T) t =
     (remainderSeries T t).im:=by
 have hx:=selbergX_gt ht
 have hs:Nat.primesLE (longCut T) ⊆ terms (selbergN T):=by
   intro n hn
   obtain ⟨h,hp⟩:=Nat.mem_primesLE.mp hn
   rw [longCut_floor ht] at h
   exact Finset.mem_Icc.mpr ⟨hp.two_le,h.trans (Nat.floor_mono (by nlinarith:selbergX T≤ selbergX T^2))⟩
 have he:(terms (selbergN T)).filter (·∈Nat.primesLE (longCut T)) =
     Nat.primesLE (longCut T):=by
   ext n
   rw [Finset.mem_filter]
   exact ⟨And.right,fun h=> ⟨hs h,h⟩⟩
 rw [sub_eq_iff_eq_add,horizontal,dSeries,remainderSeries,dSeries,Complex.im_sum,
   Complex.im_sum,primeSum,←he,Finset.sum_filter,←Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun n hn=> ?_
 simp only [decayWeight,zero_mul,neg_zero,Real.exp_zero,mul_one,id_eq,remainderWeight]
 split
 · rename_i hp
   obtain ⟨h,hp⟩:=Nat.mem_primesLE.mp hp
   rw [longCut_floor ht] at h
   have hle:=(Nat.le_floor_iff (zero_lt_one.trans hx).le).mp h
   rw [argumentWeight,smoothing_prime hp hle,div_self (terms_log_pos hn).ne',
     zero_div,Complex.ofReal_zero,zero_mul,Complex.zero_im,zero_add,prime_wave_im]
 · simp
def selbergMax (T:ℝ):=
 fourthMax (selbergN T) (log T) (normalizedWeight T) (400+log T)
theorem selbergMax_bound {T:ℝ} (hr:momentRange (selbergN T) T) :
   IntegrableOn (selbergMax T) (Ioc T (2*T)) ∧
   (∫ t in Ioc T (2*T),selbergMax T t)≤396*T:=
 fourthMax_integral hr (normalized_control hr.large) (by linarith [log_pos hr.large])
theorem moment_majorant {f g:ℝ→ℝ} {k:ℕ} {B T:ℝ}
   (hf:Measurable f) (hp:∀ t,0≤f t^k)
   (hg:IntegrableOn g (Ioc T (2*T))) (hb:(∫ t in Ioc T (2*T),g t)≤B*T)
   (hle:∀ t∈Ioc T (2*T),f t^k≤g t):momentBound f k B T:=by
 have he:∀ᵐ t ∂volume.restrict (Ioc T (2*T)),f t^k≤g t:=by
   filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h using hle t h
 have hi:IntegrableOn (fun t=> f t^k) (Ioc T (2*T)):=by
   apply Integrable.mono' hg (hf.pow_const k).aestronglyMeasurable
   filter_upwards [he] with t h
   rwa [Real.norm_eq_abs,abs_of_nonneg (hp t)]
 exact ⟨hi,(integral_mono_ae hi hg he).trans hb⟩
theorem amplitude_majorant {T t:ℝ} (ht:2≤T) (h:t∈Ioc T (2*T)) (A:ℝ) :
   amplitude A T t^4≤A^4*8*(selbergMax T t+16):=by
 have ht':1<T:=by linarith
 have hl:=log_pos ht'
 have hy:0≤log t/log T:=div_nonneg (log_nonneg (by linarith [h.1])) hl.le
 have hy':log t/log T≤2:=by
   rw [div_le_iff₀ hl]
   have he:=log_le_log (by linarith [h.1]:0<t) h.2
   rw [log_mul (by norm_num) (by linarith)] at he
   linarith [log_le_log (by norm_num) ht]
 have hh:=shift_interval ht' t
 rw [amplitude_eq ht',mul_pow,mul_assoc (A^4)]
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 have hmax:‖horizontal (selbergN T) (log T) (normalizedWeight T)
     (scaledShift T t) t‖^4≤ selbergMax T t:=horizontal_max hh.1 hh.2 t
 generalize ‖horizontal (selbergN T) (log T) (normalizedWeight T)
     (scaledShift T t) t‖=x at *
 have hy4:=pow_le_pow_left₀ hy hy' 4
 set y:=log t/log T
 have h₂:(x+y)^2≤2*(x^2+y^2):=by nlinarith [sq_nonneg (x-y)]
 nlinarith only [pow_le_pow_left₀ (sq_nonneg _) h₂ 2,sq_nonneg (x^2-y^2),hmax,hy4]
theorem amplitude_moment {T:ℝ} (hr:momentRange (selbergN T) T) (ht:2≤T) (A:ℝ) :
   momentBound (amplitude A T) 4 (A^4*8*(396+16)) T:=by
 obtain ⟨hi,hb⟩:=selbergMax_bound hr
 have h₁:Integrable (selbergMax T) (volume.restrict (Ioc T (2*T))):=hi
 have h₂:Integrable (fun _=> (16:ℝ)) (volume.restrict (Ioc T (2*T))):=
   integrableOn_const (ioc_finite _ _).ne
 have hm:Measurable (amplitude A T):=by
   simp_rw [funext (amplitude_eq hr.large A)]
   exact measurable_const.mul ((shifted_meas T (normalizedWeight T)).norm.add (measurable_id.log.div_const _))
 refine moment_majorant hm (fun _=> by positivity) ((h₁.add h₂).const_mul (A^4*8))
   ?_ (fun _ h=> amplitude_majorant ht h A)
 simp only [Pi.add_apply]
 rw [integral_const_mul,integral_add h₁ h₂,setIntegral_const,smul_eq_mul,volume_real_Ioc,
   max_eq_left (by linarith),mul_assoc (A^4*8)]
 exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
theorem truncation_majorant {T:ℝ} (ht:1<T) (t:ℝ) :
   truncation T t^2≤ selbergMax T t+scaledShift T t^4+2*‖remainderSeries T t‖^2:=by
 have h:=shift_interval ht t
 let f (u:ℝ):=horizontal (selbergN T) (log T) (argumentWeight T) u t
 have hd:‖f (scaledShift T t) - f 0‖^2≤(selbergMax T t+scaledShift T t^4)/2:=
   horizontal_difference_sq (a:=argumentWeight T) (N:=selbergN T) (L:=log T) h.1 h.2 t
 have he:truncation T t =
     (f (scaledShift T t) - f 0).im+(remainderSeries T t).im:=by
   rw [truncation,argument_eq,Complex.sub_im,←remainder_identity ht]
   unfold f
   ring
 rw [he]
 have hi (z:ℂ):z.im^2≤‖z‖^2:=by
   simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm z) 2
 generalize f (scaledShift T t) - f 0=z at *
 nlinarith only [hd,hi z,hi (remainderSeries T t),sq_nonneg (z.im - (remainderSeries T t).im)]
def truncationBound (C κ c:ℝ):=396+shiftBound C κ c 4+2*(remainderConstant+2)
theorem truncation_moment {T C κ c:ℝ} (hr:momentRange (selbergN T) T)
   (hc:0≤C) (hk:0<κ) (hkc:3/100+κ<c) (hd:densityAt T C c) :
   momentBound (truncation T) 2 (truncationBound C κ c) T:=by
 obtain ⟨hi,hb⟩:=selbergMax_bound hr
 obtain ⟨hj,hs⟩:=shift_moment hr.large hc hk hkc hd 4
 let μ:=volume.restrict (Ioc T (2*T))
 have h₁:Integrable (selbergMax T) μ:=hi
 have h₂:Integrable (fun t=> scaledShift T t^4) μ:=hj
 have h₃:Integrable (fun t=> ‖remainderSeries T t‖^2) μ:=
   ((dSeries_cont (terms (selbergN T)) id (remainderWeight T)).norm.pow 2).integrableOn_Ioc
 have hm:Measurable (truncation T):=by
   unfold truncation
   simp_rw [argument_eq]
   exact (Complex.continuous_im.measurable.comp (shifted_meas T (argumentWeight T))).sub (prime_cont (longCut T)).measurable
 refine moment_majorant hm (fun _=> sq_nonneg _) ((h₁.add h₂).add (h₃.const_mul 2))
   ?_ (fun t _=> truncation_majorant hr.large t)
 simp only [Pi.add_apply]
 erw [integral_add (h₁.add h₂) (h₃.const_mul 2),integral_add h₁ h₂,integral_const_mul]
 unfold truncationBound
 linarith only [hb,hs,remainder_moment hr]
theorem selberg_of_density_pointwise {A C κ c:ℝ} (hc:0≤C) (hk:0<κ)
   (hkc:3/100+κ<c) (hd:∀ᶠ T in atTop,densityAt T C c)
   (hp:∀ᶠ T in atTop,pointwiseApprox A T):selbergL2:=by
 have hr:∀ᶠ T in atTop,momentRange (selbergN T) T:=by
   filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually_ge_atTop extraMass]
     with T ht hm using selberg_range ht hm
 refine selberg_of_estimates (B:=A^4*8*(396+16)) (D:=truncationBound C κ c)
   hc hk hkc hd hp ?_ ?_
 · filter_upwards [hr,eventually_ge_atTop 2] with T h ht using amplitude_moment h ht A
 · filter_upwards [hr,hd] with T h he using truncation_moment h hc hk hkc he
theorem of_density_pointwise {A C κ c:ℝ} (hc:0≤C) (hk:0<κ)
   (hkc:3/100+κ<c) (hd:∀ᶠ T in atTop,densityAt T C c)
   (hp:∀ᶠ T in atTop,pointwiseApprox A T) :
   asymptoticallyNormal (fun n=> ordinate n - midpoint n) raw ∧
   asymptoticallyNormal (fun n=> Flog (ordinate n) - Flog (midpoint n)) width ∧
   asymptoticallyNormal (fun n=> ordinate n - phasePoint ((n:ℝ) - 3/2)) raw:=
 of_selberg (selberg_of_density_pointwise hc hk hkc hd hp)
theorem gammaReal_conj (z:ℂ):Complex.Gammaℝ (conj z)=conj (Complex.Gammaℝ z):=by
 have hp:(π:ℂ).arg≠π:=by rw [Complex.arg_ofReal_of_nonneg pi_pos.le]; exact pi_pos.ne
 have h₁:-conj z/2=conj (-z/2):=by simp [map_ofNat]
 have h₂:conj z/2=conj (z/2):=by simp [map_ofNat]
 rw [Complex.Gammaℝ_def,Complex.Gammaℝ_def,h₁,h₂,Complex.cpow_conj _ _ hp,
   Complex.conj_ofReal,Complex.Gamma_conj,map_mul]
theorem completed_factor_right {z:ℂ} (h:0<z.re) :
   completedRiemannZeta z=Complex.Gammaℝ z*riemannZeta z:=by
 have hn:z≠0:=by intro e; simp [e] at h
 rw [riemannZeta_def_of_ne_zero hn,mul_div_cancel₀ _ (Complex.Gammaℝ_ne_zero_of_re_pos h)]
theorem completed_conj_right {z:ℂ} (h:0<z.re) :
   completedRiemannZeta (conj z)=conj (completedRiemannZeta z):=by
 rw [completed_factor_right (by simpa using h:0<(conj z).re),completed_factor_right h,
   gammaReal_conj,riemannZeta_conj,map_mul]
theorem critical_real (t:ℝ):(completedRiemannZeta (critical t)).im=0:=by
 have h:conj (critical t)=1 - critical t:=by
   simp only [critical,map_add,map_div₀,map_one,map_ofNat,map_mul,Complex.conj_I,
     Complex.conj_ofReal]
   ring
 have hc:=completed_conj_right (by rw [critical_re]; norm_num:0<(critical t).re)
 rw [h,completedRiemannZeta_one_sub] at hc
 have hi:=congrArg Complex.im hc
 rw [Complex.conj_im] at hi
 linarith
theorem angle_integer {t:ℝ} (ht:0<t) (h:regularHeight t) :
   ∃ m:ℤ,completedAngle t=π*m:=by
 have hi:=critical_real t
 rw [←(completedAngle_spec ht h).1,Complex.exp_im] at hi
 obtain ⟨m,hm⟩:=Real.sin_eq_zero_iff.mp
   ((mul_eq_zero.mp hi).resolve_left (exp_pos _).ne')
 exact ⟨m,hm.symm.trans (mul_comm _ _)⟩
theorem winding_of_error {t:ℝ} (ht:0<t) (h:regularHeight t)
   (he:|completedAngle t - π*((zeroCount t:ℝ) - 1)|<π) :
   completedAngle t=π*((zeroCount t:ℝ) - 1):=by
 obtain ⟨m,hm⟩:=angle_integer ht h
 rw [hm,←mul_sub,abs_mul,abs_of_pos pi_pos] at he
 have hi:|(m:ℝ) - ((zeroCount t:ℝ) - 1)|<1:=
   (mul_lt_mul_iff_right₀ pi_pos).mp (by simpa using he)
 have hi':|m - ((zeroCount t:ℤ) - 1)|<1:=by exact_mod_cast hi
 have he':m=(zeroCount t:ℤ) - 1:=by
   rw [abs_lt] at hi'
   omega
 rw [hm,he']
 push_cast
 rfl
theorem local_logDeriv {f:ℂ→ℂ} {z:ℂ} (hf:AnalyticAt ℂ f z)
   (ho:analyticOrderAt f z≠⊤) :
   ∃ g:ℂ→ℂ,AnalyticAt ℂ g z ∧
     ∀ᶠ w in 𝓝[≠] z,logDeriv f w =
       (analyticOrderNatAt f z:ℂ)/(w-z)+g w:=by
 obtain ⟨g,hg,hne,he⟩:=hf.analyticOrderAt_ne_top.mp ho
 refine ⟨logDeriv g,hg.deriv.div hg hne,?_⟩
 have hn:=hg.continuousAt.eventually_ne hne
 have hh:=logDeriv_congr_nhds he
 filter_upwards [self_mem_nhdsWithin,
   eventually_nhdsWithin_of_eventually_nhds (hh.and (hn.and hg.eventually_analyticAt))]
   with w hw hw'
 obtain ⟨eq,hnw,ha⟩:=hw'
 let n:=analyticOrderNatAt f z
 have hd:DifferentiableAt ℂ (fun w=> w - z) w:=by fun_prop
 have hp:(w-z)^n≠0:=pow_ne_zero _ (sub_ne_zero.mpr hw)
 rw [eq]
 change logDeriv (fun w=> (w-z)^n*g w) w=(n:ℂ)/(w-z)+logDeriv g w
 rw [logDeriv_mul (f:=fun w=> (w-z)^n) (g:=g) w hp hnw (hd.pow n)
   ha.differentiableAt,logDeriv_fun_pow hd,logDeriv_apply,
   ((hasDerivAt_id' w).sub_const z).deriv,mul_one_div]
theorem strip_logDeriv {T:ℝ} {z:ℂ} (hz:z∈zerosTo T) :
   ∃ g:ℂ→ℂ,AnalyticAt ℂ g z ∧
     ∀ᶠ w in 𝓝[≠] z,logDeriv riemannZeta w =
       (analyticOrderNatAt riemannZeta z:ℂ)/(w-z)+g w:=by
 rw [zerosTo,Set.Finite.mem_toFinset] at hz
 have hn:z≠1:=by
   intro he
   have hi:=hz.2.2.2.1
   simp [he] at hi
 exact local_logDeriv (analyticOn_riemannZeta z hn) (zeta_order_finite hz.1)
theorem strip_residue {T:ℝ} {z:ℂ} (hz:z∈zerosTo T) :
   Tendsto (fun w=> (w-z)*logDeriv riemannZeta w) (𝓝[≠] z)
     (𝓝 (analyticOrderNatAt riemannZeta z:ℂ)):=by
 obtain ⟨g,hg,he⟩:=strip_logDeriv hz
 let m:ℂ:=analyticOrderNatAt riemannZeta z
 have hc:ContinuousAt (fun w=> m+(w-z)*g w) z:=
   continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hg.continuousAt)
 have hl:Tendsto (fun w=> m+(w-z)*g w) (𝓝[≠] z) (𝓝 m):=by
   simpa using hc.continuousWithinAt (s:={z}ᶜ) |>.tendsto
 refine hl.congr' ?_
 filter_upwards [he,self_mem_nhdsWithin] with w hw hne
 rw [hw,mul_add,mul_div_cancel₀ _ (sub_ne_zero.mpr hne)]
def liftApprox (A T:ℝ):Prop:=
 ∀ t∈Ioc T (2*T),regularHeight t →
   |(zetaLift t).im - argumentPolynomial T t| ≤
     A*(selbergSigma T t - 1/2)*(‖selbergPolynomial T t‖+log t)
theorem pointwise_of_winding {T A:ℝ} (ht:1<T)
   (hw:∀ t∈Ioc T (2*T),regularHeight t →
     |completedAngle t - π*((zeroCount t:ℝ) - 1)|<π)
   (ha:liftApprox A T):pointwiseApprox A T:=by
 intro t h hr
 have hp:0<t:=by linarith [h.1]
 have he:=winding_of_error hp hr (hw t h hr)
 rw [discrepancy_of_winding (L:=zetaLift t) he]
 exact ha t h hr
theorem of_excess_and_lift {A B κ c:ℝ} (hb:0≤B) (hk:0<κ)
   (hkc:3/100+κ<c)
   (he:∀ᶠ T in atTop,∀ j:ℕ,
     excessSum T (1/2+((j:ℝ)-1)/log T)≤B*T*exp (-c*((j:ℝ)-1)))
   (hw:∀ᶠ T in atTop,∀ t∈Ioc T (2*T),regularHeight t →
     |completedAngle t - π*((zeroCount t:ℝ) - 1)|<π)
   (ha:∀ᶠ T in atTop,liftApprox A T) :
   asymptoticallyNormal (fun n=> ordinate n - midpoint n) raw ∧
   asymptoticallyNormal (fun n=> Flog (ordinate n) - Flog (midpoint n)) width ∧
   asymptoticallyNormal (fun n=> ordinate n - phasePoint ((n:ℝ) - 3/2)) raw:=by
 refine of_density_pointwise (A:=A) (C:=2*B*exp c) (by positivity) hk hkc ?_ ?_
 · filter_upwards [eventually_gt_atTop 1,he] with T ht h using density_of_excess ht h
 · filter_upwards [eventually_gt_atTop 1,hw,ha] with T ht h g using pointwise_of_winding ht h g
section
def rectTurn (f:ℂ→ℂ) (a b c d:ℝ):ℝ:=
 (∫ x in a..b,(f (x+(c:ℂ)*Complex.I)).im) -
 (∫ x in a..b,(f (x+(d:ℂ)*Complex.I)).im) +
 (∫ y in c..d,(f ((b:ℂ)+y*Complex.I)).re) -
 (∫ y in c..d,(f ((a:ℂ)+y*Complex.I)).re)
theorem turn_kernel {h:ℝ} (hh:h≠0) (r a b:ℝ) :
   (∫ x in a..b,h/((x-r)^2+h^2)) =
     arctan ((b-r)/h) - arctan ((a-r)/h):=by
 have hd (x:ℝ):HasDerivAt (fun y=> arctan ((y-r)/h))
     (h/((x-r)^2+h^2)) x:=by
   convert! (Real.hasDerivAt_arctan ((x-r)/h)).comp x
     (((hasDerivAt_id' x).sub_const r).div_const h) using 1
   have hp:0<(x-r)^2+h^2:=by positivity
   field_simp
   ring
 exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=> hd x)
   (Continuous.intervalIntegrable (continuous_const.div (by fun_prop)
     (fun x=> by positivity)) _ _)
def poleAt (z w:ℂ):=(w-z)⁻¹
theorem pole_horizontal (z:ℂ) (a b y:ℝ) (hy:z.im≠y) :
   (∫ x in a..b,(poleAt z (x+(y:ℂ)*Complex.I)).im) =
     arctan ((b-z.re)/(z.im-y)) - arctan ((a-z.re)/(z.im-y)):=by
 rw [←turn_kernel (sub_ne_zero.mpr hy)]
 apply intervalIntegral.integral_congr
 intro x _
 simp only [poleAt,Complex.inv_im,Complex.normSq_apply,Complex.sub_im,Complex.add_im,
   Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,Complex.sub_re,Complex.add_re,
   Complex.mul_I_re]
 ring_nf
theorem pole_vertical (z:ℂ) (c d x:ℝ) (hx:x≠z.re) :
   (∫ y in c..d,(poleAt z ((x:ℂ)+y*Complex.I)).re) =
     arctan ((d-z.im)/(x-z.re)) - arctan ((c-z.im)/(x-z.re)):=by
 rw [←turn_kernel (sub_ne_zero.mpr hx)]
 apply intervalIntegral.integral_congr
 intro y _
 simp only [poleAt,Complex.inv_re,Complex.normSq_apply,Complex.sub_im,Complex.add_im,
   Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,Complex.sub_re,Complex.add_re,
   Complex.mul_I_re]
 ring_nf
theorem corner_angle {x y:ℝ} (hx:0<x) (hy:0<y) :
   arctan (x/y)+arctan (y/x)=π/2:=by
 rw [←inv_div,Real.arctan_inv_of_pos (by positivity)]
 ring
theorem pole_turn {z:ℂ} {a b c d:ℝ}
   (ha:a<z.re) (hb:z.re<b) (hc:c<z.im) (hd:z.im<d) :
   rectTurn (poleAt z) a b c d=2*π:=by
 rw [rectTurn,pole_horizontal _ _ _ _ hc.ne',pole_horizontal _ _ _ _ hd.ne,
   pole_vertical _ _ _ _ hb.ne',pole_vertical _ _ _ _ ha.ne]
 rw [show a - z.re=-(z.re-a) by ring,show z.im - d=-(d-z.im) by ring,
   show c - z.im=-(z.im-c) by ring]
 simp only [neg_div,div_neg,Real.arctan_neg]
 have h₁:=sub_pos.mpr ha
 have h₂:=sub_pos.mpr hb
 have h₃:=sub_pos.mpr hc
 have h₄:=sub_pos.mpr hd
 linarith only [corner_angle h₁ h₃,corner_angle h₁ h₄,corner_angle h₂ h₃,corner_angle h₂ h₄]
theorem interval_im {f:ℝ→ℂ} {a b:ℝ} (h:a≤b)
   (hi:IntervalIntegrable f volume a b) :
   (∫ x in a..b,(f x).im)=(∫ x in a..b,f x).im:=by
 rw [intervalIntegral.integral_of_le h,intervalIntegral.integral_of_le h]
 exact integral_im hi.1
theorem interval_re {f:ℝ→ℂ} {a b:ℝ} (h:a≤b)
   (hi:IntervalIntegrable f volume a b) :
   (∫ x in a..b,(f x).re)=(∫ x in a..b,f x).re:=by
 rw [intervalIntegral.integral_of_le h,intervalIntegral.integral_of_le h]
 exact integral_re hi.1
open scoped Complex in
theorem rectTurn_zero {f:ℂ→ℂ} {a b c d:ℝ} (hab:a≤b) (hcd:c≤d)
   (hf:DifferentiableOn ℂ f (uIcc a b×ℂ uIcc c d)) :
   rectTurn f a b c d=0:=by
 have hh (y:ℝ) (hy:y∈uIcc c d) :
     IntervalIntegrable (fun x:ℝ=> f (x+(y:ℂ)*Complex.I)) volume a b:=by
   apply ContinuousOn.intervalIntegrable
   apply hf.continuousOn.comp (by fun_prop:ContinuousOn
     (fun x:ℝ=> (x:ℂ)+y*Complex.I) (uIcc a b))
   intro x hx
   simpa [Complex.mem_reProdIm] using And.intro hx hy
 have hv (x:ℝ) (hx:x∈uIcc a b) :
     IntervalIntegrable (fun y:ℝ=> f ((x:ℂ)+y*Complex.I)) volume c d:=by
   apply ContinuousOn.intervalIntegrable
   apply hf.continuousOn.comp (by fun_prop:ContinuousOn
     (fun y:ℝ=> (x:ℂ)+y*Complex.I) (uIcc c d))
   intro y hy
   simpa [Complex.mem_reProdIm] using And.intro hx hy
 have he:=Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
   ⟨a,c⟩ ⟨b,d⟩ hf
 have hi:=congrArg Complex.im he
 rw [rectTurn,interval_im hab (hh c left_mem_uIcc),interval_im hab (hh d right_mem_uIcc),
   interval_re hcd (hv b right_mem_uIcc),interval_re hcd (hv a left_mem_uIcc)]
 simpa only [Complex.sub_im,Complex.add_im,smul_eq_mul,Complex.I_mul_im,
   Complex.zero_im] using hi
theorem rectTurn_scale (f:ℂ→ℂ) (k a b c d:ℝ) :
   rectTurn (fun w=> (k:ℂ)*f w) a b c d=k*rectTurn f a b c d:=by
 simp only [rectTurn,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
   zero_mul,add_zero,sub_zero,intervalIntegral.integral_const_mul]
 ring
theorem pole_turn_order {z:ℂ} {a b c d:ℝ}
   (ha:a<z.re) (hb:z.re<b) (hc:c<z.im) (hd:z.im<d) (m:ℕ) :
   rectTurn (fun w=> (m:ℂ)/(w-z)) a b c d=(m:ℝ)*(2*π):=by
 simpa only [Complex.ofReal_natCast,poleAt,div_eq_mul_inv] using
   (rectTurn_scale (poleAt z) m a b c d).trans (congrArg ((m:ℝ)*·) (pole_turn ha hb hc hd))
end
section
def inside (a b c d:ℝ) (z:ℂ):=
 a<z.re∧z.re<b∧c<z.im∧z.im<d
def onBox (a b c d:ℝ) (z:ℂ):=
 z.re∈uIcc a b∧z.im∈uIcc c d
variable {a b c d:ℝ} {f g p:ℂ→ℂ}
theorem edge_split {l r:ℝ} {F G P:ℝ→ℝ}
   (he:∀ x∈uIcc l r,F x=P x+G x∧ContinuousAt F x∧ContinuousAt P x) :
   (∫ x in l..r,F x)=(∫ x in l..r,P x)+∫ x in l..r,G x:=by
 have hf:ContinuousOn F (uIcc l r):=fun x hx=> (he x hx).2.1.continuousWithinAt
 have hp:ContinuousOn P (uIcc l r):=fun x hx=> (he x hx).2.2.continuousWithinAt
 have hg:ContinuousOn G (uIcc l r):=
   (hf.sub hp).congr (fun x hx=> by simp [Pi.sub_apply,(he x hx).1])
 rw [←intervalIntegral.integral_add hp.intervalIntegrable hg.intervalIntegrable]
 exact intervalIntegral.integral_congr (fun x hx=> (he x hx).1)
theorem turn_split
   (he:∀ z,onBox a b c d z→¬inside a b c d z →
     f z=p z+g z∧ContinuousAt f z∧ContinuousAt p z) :
   rectTurn f a b c d=rectTurn p a b c d+rectTurn g a b c d:=by
 have hh (y:ℝ) (hy:y=c∨y=d) :
     (∫ x in a..b,(f (x+(y:ℂ)*Complex.I)).im) =
     (∫ x in a..b,(p (x+(y:ℂ)*Complex.I)).im) +
     ∫ x in a..b,(g (x+(y:ℂ)*Complex.I)).im:=by
   apply edge_split
   intro x hx
   let q (u:ℝ):=(u:ℂ)+(y:ℂ)*Complex.I
   have hq:ContinuousAt q x:=by unfold q; fun_prop
   have hy':y∈uIcc c d:=hy.elim (fun h=> h ▸ left_mem_uIcc) (fun h=> h ▸ right_mem_uIcc)
   obtain ⟨e,hf,hp⟩:=he (q x) (by simpa [q,onBox] using And.intro hx hy')
     (by simp [inside,q]; grind)
   exact ⟨congrArg Complex.im e |>.trans (Complex.add_im _ _),
     Complex.continuous_im.continuousAt.comp (hf.comp hq),
     Complex.continuous_im.continuousAt.comp (hp.comp hq)⟩
 have hv (x:ℝ) (hx:x=a∨x=b) :
     (∫ y in c..d,(f ((x:ℂ)+y*Complex.I)).re) =
     (∫ y in c..d,(p ((x:ℂ)+y*Complex.I)).re) +
     ∫ y in c..d,(g ((x:ℂ)+y*Complex.I)).re:=by
   apply edge_split
   intro y hy
   let q (u:ℝ):=(x:ℂ)+(u:ℂ)*Complex.I
   have hq:ContinuousAt q y:=by unfold q; fun_prop
   have hx':x∈uIcc a b:=hx.elim (fun h=> h ▸ left_mem_uIcc) (fun h=> h ▸ right_mem_uIcc)
   obtain ⟨e,hf,hp⟩:=he (q y) (by simpa [q,onBox] using And.intro hx' hy)
     (by simp [inside,q]; grind)
   exact ⟨congrArg Complex.re e |>.trans (Complex.add_re _ _),
     Complex.continuous_re.continuousAt.comp (hf.comp hq),
     Complex.continuous_re.continuousAt.comp (hp.comp hq)⟩
 unfold rectTurn
 rw [hh c (.inl rfl),hh d (.inr rfl),hv b (.inr rfl),hv a (.inl rfl)]
 ring
theorem turn_poles (hab:a≤b) (hcd:c≤d) (S:Finset ℂ) (m:ℂ→ℕ)
   (hs:∀ z∈S,inside a b c d z)
   (hf:∀ z,onBox a b c d z→z ∉ S→AnalyticAt ℂ f z)
   (hp:∀ z∈S,∃ r:ℂ→ℂ,AnalyticAt ℂ r z ∧
     ∀ᶠ w in 𝓝[≠] z,f w=(m z:ℂ)/(w-z)+r w) :
   rectTurn f a b c d=∑ z∈S,(m z:ℝ)*(2*π):=by
 classical
 induction S using Finset.induction_on generalizing f with
 | empty=>
   rw [Finset.sum_empty]
   exact rectTurn_zero hab hcd (fun z hz=>
     (hf z hz (Finset.notMem_empty _)).differentiableAt.differentiableWithinAt)
 | @insert z S hz ih=>
   obtain ⟨r,hr,he⟩:=hp z (Finset.mem_insert_self _ _)
   let P (w:ℂ):=(m z:ℂ)/(w-z)
   let G (w:ℂ):=if w=z then r w else f w - P w
   have hP (w) (h:w≠z):AnalyticAt ℂ P w:=
     analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr h)
   have hG (w) (h:w≠z):(fun x=> f x - P x)=ᶠ[𝓝 w] G:=by
     filter_upwards [eventually_ne_nhds h] with x hx
     simp [G,hx]
   have hI:=hs z (Finset.mem_insert_self _ _)
   have hturn:rectTurn f a b c d=rectTurn P a b c d+rectTurn G a b c d:=by
     apply turn_split
     intro w hw hn
     have hwz:w≠z:=by rintro rfl; contradiction
     have hfm:=hf w hw (fun h=> hn (hs w h))
     exact ⟨by simp [G,hwz],hfm.continuousAt,(hP w hwz).continuousAt⟩
   have hr':AnalyticAt ℂ G z:=by
     apply hr.congr
     filter_upwards [eventually_nhdsWithin_iff.mp he] with x hx
     by_cases h:x=z
     · simp [G,h]
     · simp [G,h,P,hx h]
   have hg (w) (hw:onBox a b c d w) (hn:w ∉ S):AnalyticAt ℂ G w:=by
     by_cases h:w=z
     · exact h.symm ▸ hr'
     exact ((hf w hw (by simp [h,hn])).sub (hP w h)).congr (hG w h)
   have hres (w) (hw:w∈S):∃ q:ℂ→ℂ,AnalyticAt ℂ q w ∧
       ∀ᶠ x in 𝓝[≠] w,G x=(m w:ℂ)/(x-w)+q x:=by
     obtain ⟨q,hq,eq⟩:=hp w (Finset.mem_insert_of_mem hw)
     have hn:w≠z:=by rintro rfl; contradiction
     refine ⟨fun x=> q x - P x,hq.sub (hP w hn),?_⟩
     filter_upwards [eq,eventually_nhdsWithin_of_eventually_nhds (hG w hn)] with x hx heq
     rw [←heq,hx,add_sub_assoc]
   obtain ⟨ha,hb,hc,hd⟩:=hI
   rw [hturn,ih (fun w h=> hs w (Finset.mem_insert_of_mem h)) hg hres,
     Finset.sum_insert hz,pole_turn_order ha hb hc hd]
theorem rect_argument (hab:a≤b) (hcd:c≤d) (S:Finset ℂ)
   (hs:∀ z∈S,inside a b c d z)
   (hf:∀ z,onBox a b c d z→AnalyticAt ℂ f z)
   (ho:∀ z∈S,analyticOrderAt f z≠⊤)
   (hz:∀ z,onBox a b c d z→f z=0→z∈S) :
   rectTurn (logDeriv f) a b c d=∑ z∈S,(analyticOrderNatAt f z:ℝ)*(2*π):=by
 apply turn_poles hab hcd S (analyticOrderNatAt f) hs
 · intro z h hn
   exact (hf z h).deriv.div (hf z h) (fun e=> hn (hz z h e))
 · intro z h
   obtain ⟨h₁,h₂,h₃,h₄⟩:=hs z h
   have hh:onBox a b c d z:=by
     rw [onBox,uIcc_of_le hab,uIcc_of_le hcd]
     exact ⟨⟨h₁.le,h₂.le⟩,⟨h₃.le,h₄.le⟩⟩
   exact local_logDeriv (hf z hh) (ho z h)
end
theorem completed_analytic_upper {z:ℂ} (hi:0<z.im):AnalyticAt ℂ completedRiemannZeta z:=by
 have hd:DifferentiableOn ℂ completedRiemannZeta {w:ℂ | 0<w.im}:=by
   intro w hw
   change 0<w.im at hw
   apply DifferentiableAt.differentiableWithinAt
   apply differentiableAt_completedZeta <;> intro h <;> simp [h] at hw
 exact hd.analyticAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hi)
theorem completed_order {z:ℂ} (hi:0<z.im) (hr:0<z.re) :
   analyticOrderAt completedRiemannZeta z=analyticOrderAt riemannZeta z:=by
 let G:=fun w:ℂ=> (Complex.Gammaℝ w)⁻¹
 have hg:AnalyticAt ℂ G z:=(Complex.differentiable_Gammaℝ_inv.differentiableOn
   (s:=Set.univ)).analyticAt (Filter.univ_mem)
 have he:riemannZeta=ᶠ[𝓝 z] completedRiemannZeta*G:=by
   have hn:z≠0:=by intro h; simp [h] at hr
   filter_upwards [eventually_ne_nhds hn] with w hw
   rw [riemannZeta_def_of_ne_zero hw,div_eq_mul_inv]
   rfl
 rw [analyticOrderAt_congr he,analyticOrderAt_mul (completed_analytic_upper hi) hg,
   hg.analyticOrderAt_eq_zero.mpr (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hr)),add_zero]
theorem completed_right_ne {z:ℂ} (hr:1≤z.re):completedRiemannZeta z≠0:=by
 have hp:=zero_lt_one.trans_le hr
 rw [completed_factor_right hp]
 exact mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hp) (riemannZeta_ne_zero_of_one_le_re hr)
theorem completed_strip {z:ℂ} (hz:completedRiemannZeta z=0) :
   z∈riemannZetaZeros∧0<z.re∧z.re<1:=by
 have hl:0<z.re:=by
   by_contra! h
   have he:=completed_right_ne (z:=1-z) (by rw [Complex.sub_re,Complex.one_re]; linarith)
   rw [completedRiemannZeta_one_sub] at he
   contradiction
 have hr:z.re<1:=lt_of_not_ge fun h=> completed_right_ne h hz
 rw [completed_factor_right hl] at hz
 exact ⟨(mul_eq_zero.mp hz).resolve_left (Complex.Gammaℝ_ne_zero_of_re_pos hl),hl,hr⟩
def stripBand (u v:ℝ):=open scoped Classical in (strip_finite v).toFinset \ (strip_finite u).toFinset
theorem band_mem {z:ℂ} {u v:ℝ}:z∈stripBand u v↔z∈strip v∧u<z.im:=by
 rw [stripBand,Finset.mem_sdiff,Set.Finite.mem_toFinset,Set.Finite.mem_toFinset]
 exact ⟨fun h=> ⟨h.1,lt_of_not_ge fun e=> h.2
   ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2.1,e⟩⟩,fun h=>
   ⟨h.1,fun e=> h.2.not_ge e.2.2.2.2⟩⟩
theorem band_order {u v:ℝ} (huv:u≤v) :
   (∑ z∈stripBand u v,(analyticOrderNatAt completedRiemannZeta z:ℝ)) =
     (zeroCount v:ℝ) - zeroCount u:=by
 have hsub:(strip_finite u).toFinset ⊆ (strip_finite v).toFinset:=by
   simpa using strip_mono huv
 rw [count_sum,count_sum,Nat.cast_sum,Nat.cast_sum,←Finset.sum_sdiff_eq_sub hsub]
 refine Finset.sum_congr rfl fun z hz=> ?_
 have h:=(band_mem.mp hz).1
 rw [analyticOrderNatAt,completed_order h.2.2.2.1 h.2.1]
 rfl
theorem completed_turn {u v:ℝ} (hu:0<u) (huv:u≤v)
   (h₁:regularHeight u) (h₂:regularHeight v) :
   rectTurn (logDeriv completedRiemannZeta) (-1) 2 u v =
     ((zeroCount v:ℝ) - zeroCount u)*(2*π):=by
 have hs (z) (hz:z∈stripBand u v):inside (-1) 2 u v z:=by
   obtain ⟨hz,h⟩:=band_mem.mp hz
   exact ⟨by linarith [hz.2.1],by linarith [hz.2.2.1],h,
     lt_of_le_of_ne hz.2.2.2.2 (h₂ z hz)⟩
 have hb (z) (hz:onBox (-1) 2 u v z):u≤z.im∧z.im≤v:=by
   simpa [uIcc_of_le huv] using hz.2
 have hf (z) (hz:onBox (-1) 2 u v z):AnalyticAt ℂ completedRiemannZeta z:=
   completed_analytic_upper (hu.trans_le (hb z hz).1)
 have ho (z) (hz:z∈stripBand u v):analyticOrderAt completedRiemannZeta z≠⊤:=by
   have h:=(band_mem.mp hz).1
   rw [completed_order h.2.2.2.1 h.2.1]
   exact zeta_order_finite h.1
 have hz (z) (h:onBox (-1) 2 u v z) (he:completedRiemannZeta z=0) :
     z∈stripBand u v:=by
   obtain ⟨h₃,h₄,h₅⟩:=completed_strip he
   obtain ⟨hl,hr⟩:=hb z h
   have hi:=hu.trans_le hl
   exact band_mem.mpr ⟨⟨h₃,h₄,h₅,hi,hr⟩,lt_of_le_of_ne hl (fun e=>
     h₁ z ⟨h₃,h₄,h₅,hi,e.ge⟩ e.symm)⟩
 rw [rect_argument (by norm_num) huv (stripBand u v) hs hf ho hz,
   ← Finset.sum_mul,band_order huv]
theorem completed_turn_eq {u v:ℝ} (hu:0<u) (huv:u≤v)
   (h₁:regularHeight u) (h₂:regularHeight v) :
   rectTurn (logDeriv completedRiemannZeta) (-1) 2 u v =
       2*(completedAngle v - completedAngle u) ↔
     completedAngle v - π*((zeroCount v:ℝ) - 1) =
       completedAngle u - π*((zeroCount u:ℝ) - 1):=by
 rw [completed_turn hu huv h₁ h₂]
 constructor <;> intro h <;> linarith
def angleOffset (t:ℝ):=completedAngle t - π*((zeroCount t:ℝ) - 1)
theorem pointwise_of_offset {A T K:ℝ} (ht:1<T) (ha:liftApprox A T)
   (hw:∀ t∈Ioc T (2*T),regularHeight t→angleOffset t=K) :
   pointwiseApprox (A+|K|) T:=by
 intro t h hr
 have he:=hw t h hr
 rw [angleOffset,completedAngle,Complex.add_im,archLift_im] at he
 have hh:π*discrepancy t=(zetaLift t).im - K:=by
   rw [discrepancy]
   have:=pi_pos
   field_simp
   linarith
 have hl:=log_pos ht
 have hd:0≤ scaledShift T t/log T:=
   div_nonneg (shift_interval ht t).1 hl.le
 have hx:1≤(selbergSigma T t - 1/2)*(‖selbergPolynomial T t‖+log t):=by
   rw [selbergSigma,add_sub_cancel_left]
   refine le_trans ?_ (mul_le_mul_of_nonneg_left
     ((log_le_log (zero_lt_one.trans ht) h.1.le).trans (le_add_of_nonneg_left (norm_nonneg _))) hd)
   rw [div_mul_cancel₀ _ hl.ne']
   linarith [shift_lower T t]
 rw [hh,sub_right_comm,add_mul,add_mul]
 exact (abs_sub _ _).trans (add_le_add (ha t h hr)
   (by rw [mul_assoc]; exact le_mul_of_one_le_right (abs_nonneg K) hx))
def gridPoint (x y:ℝ):ℂ:=x+(y:ℂ)*Complex.I
def alongH (f:ℂ→ℂ) (t x:ℝ):=(f (gridPoint x t)).im
def alongV (f:ℂ→ℂ) (x t:ℝ):=(f (gridPoint x t)).re
def eastTurn (f:ℂ→ℂ) (u v:ℝ):=
 (∫ x in (1/2:ℝ)..2,alongH f u x) - (∫ x in (1/2:ℝ)..2,alongH f v x) +
 ∫ y in u..v,alongV f 2 y
def completedD:=logDeriv completedRiemannZeta
theorem completed_conj_all (z:ℂ):completedRiemannZeta (conj z) =
   conj (completedRiemannZeta z):=by
 rcases lt_or_ge 0 z.re with h | h
 · exact completed_conj_right h
 have hh:0<(1-z).re:=by rw [Complex.sub_re,Complex.one_re]; linarith
 simpa only [map_sub,map_one,completedRiemannZeta_one_sub] using completed_conj_right hh
theorem completedD_conj (z:ℂ):completedD (conj z)=conj (completedD z):=by
 have he:conj ∘ completedRiemannZeta ∘ conj=completedRiemannZeta:=by
   funext w
   simp [completed_conj_all]
 have hd:=congrFun (deriv_conj_conj (f:=completedRiemannZeta)) (conj z)
 rw [he] at hd
 simp only [Function.comp_apply,starRingEnd_self_apply] at hd
 rw [completedD,logDeriv_apply,logDeriv_apply,hd,completed_conj_all,map_div₀]
theorem completedD_reflect {z:ℂ} (hi:0<z.im) :
   completedD (1-conj z)=-conj (completedD z):=by
 have he:0<(1-conj z).im:=by simpa using hi
 have hd:=(completed_analytic_upper he).differentiableAt.hasDerivAt.comp (conj z)
   ((hasDerivAt_id' (conj z)).const_sub 1)
 have h:(completedRiemannZeta ∘ fun w:ℂ=> 1-w)=completedRiemannZeta:=
   funext completedRiemannZeta_one_sub
 have hh:deriv completedRiemannZeta (conj z)=-deriv completedRiemannZeta (1-conj z):=by
   simpa only [h,mul_neg,mul_one] using hd.deriv
 rw [←completedD_conj,completedD,logDeriv_apply,logDeriv_apply,
   completedRiemannZeta_one_sub,hh,neg_div,neg_neg]
theorem grid_reflect {t:ℝ} (ht:0<t) (x:ℝ) :
   completedD (gridPoint (1-x) t)=-conj (completedD (gridPoint x t)):=by
 have he:gridPoint (1-x) t=1 - conj (gridPoint x t):=by
   simp only [gridPoint,Complex.ofReal_sub,Complex.ofReal_one,map_add,map_mul,
     Complex.conj_ofReal,Complex.conj_I]
   ring
 rw [he,completedD_reflect (by simpa [gridPoint] using ht:0<(gridPoint x t).im)]
theorem completed_cross {t:ℝ} (ht:0<t) (h:regularHeight t) (x:ℝ) :
   completedRiemannZeta (gridPoint x t)≠0:=by
 intro hz
 obtain ⟨hz,h₁,h₂⟩:=completed_strip hz
 have hi:(gridPoint x t).im=t:=by simp [gridPoint]
 exact h _ ⟨hz,h₁,h₂,hi.symm ▸ ht,hi.le⟩ hi
theorem crossD_cont {t:ℝ} (ht:0<t) (h:regularHeight t) :
   Continuous (alongH completedD t):=by
 refine continuous_iff_continuousAt.mpr fun x=> ?_
 have ha:=completed_analytic_upper (by simpa [gridPoint] using ht:0<(gridPoint x t).im)
 have hc:ContinuousAt completedD (gridPoint x t):=
   (ha.deriv.div ha (completed_cross ht h x)).continuousAt
 have hg:ContinuousAt (fun r=> gridPoint r t) x:=by unfold gridPoint; fun_prop
 exact Complex.continuous_im.continuousAt.comp (hc.comp (f:=fun r=> gridPoint r t) hg)
theorem full_cross {t:ℝ} (ht:0<t) (h:regularHeight t) :
   (∫ x in (-1:ℝ)..2,alongH completedD t x) =
     2*∫ x in (1/2:ℝ)..2,alongH completedD t x:=by
 let f:=alongH completedD t
 have hf:=crossD_cont ht h
 have he (x:ℝ):f (1-x)=f x:=by
   unfold f alongH
   rw [grid_reflect ht,Complex.neg_im,Complex.conj_im,neg_neg]
 have he':=intervalIntegral.integral_comp_sub_left (a:=(1/2:ℝ)) (b:=2) f 1
 simp_rw [he,show (1:ℝ)-2=-1 by norm_num,show (1:ℝ)-1/2=1/2 by norm_num] at he'
 change (∫ x in (-1:ℝ)..2,f x)=2*∫ x in (1/2:ℝ)..2,f x
 rw [←intervalIntegral.integral_add_adjacent_intervals
   (hf.intervalIntegrable (-1) (1/2)) (hf.intervalIntegrable (1/2) 2)]
 linarith
theorem east_count {u v:ℝ} (hu:0<u) (huv:u≤v)
   (h₁:regularHeight u) (h₂:regularHeight v) :
   eastTurn completedD u v=((zeroCount v:ℝ) - zeroCount u)*π:=by
 have hv:=hu.trans_le huv
 have he:(∫ y in u..v,alongV completedD (-1) y)=-(∫ y in u..v,alongV completedD 2 y):=by
   rw [←intervalIntegral.integral_neg]
   apply intervalIntegral.integral_congr
   intro y hy
   rw [uIcc_of_le huv] at hy
   have hh:=grid_reflect (hu.trans_le hy.1) 2
   norm_num at hh
   simp only [alongV,hh,Complex.neg_re,Complex.conj_re]
 have H:=completed_turn hu huv h₁ h₂
 change (∫ x in (-1:ℝ)..2,alongH completedD u x) -
   (∫ x in (-1:ℝ)..2,alongH completedD v x)+(∫ y in u..v,alongV completedD 2 y) -
   (∫ y in u..v,alongV completedD (-1) y)=_ at H
 rw [full_cross hu h₁,full_cross hv h₂,he] at H
 unfold eastTurn
 linarith only [H]
theorem east_split {f p g:ℂ→ℂ} {u v:ℝ}
   (hh:∀ t,t=u∨t=v→∀ x∈uIcc (1/2:ℝ) 2,
     alongH f t x=alongH p t x+alongH g t x ∧
       ContinuousAt (alongH f t) x∧ContinuousAt (alongH p t) x)
   (hv:∀ y∈uIcc u v,alongV f 2 y=alongV p 2 y+alongV g 2 y ∧
     ContinuousAt (alongV f 2) y∧ContinuousAt (alongV p 2) y) :
   eastTurn f u v=eastTurn p u v+eastTurn g u v:=by
 unfold eastTurn
 rw [edge_split (hh u (.inl rfl)),edge_split (hh v (.inr rfl)),edge_split hv]
 ring
theorem grid_re (x y:ℝ):(gridPoint x y).re=x:=by simp [gridPoint]
theorem grid_im (x y:ℝ):(gridPoint x y).im=y:=by simp [gridPoint]
def archD:=logDeriv Complex.Gammaℝ
theorem arch_analytic {z:ℂ} (h:0<z.re):AnalyticAt ℂ Complex.Gammaℝ z:=by
 have ha:AnalyticAt ℂ (fun w=> (Complex.Gammaℝ w)⁻¹) z:=
   (Complex.differentiable_Gammaℝ_inv.differentiableOn (s:=Set.univ)).analyticAt univ_mem
 have he:=ha.inv (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos h))
 exact he.congr (Eventually.of_forall (fun w=> inv_inv (Complex.Gammaℝ w)))
theorem archD_analytic {z:ℂ} (h:0<z.re):AnalyticAt ℂ archD z:=
 (arch_analytic h).deriv.div (arch_analytic h) (Complex.Gammaℝ_ne_zero_of_re_pos h)
theorem archD_eq {z:ℂ} (h:0<z.re) :
   archD z=-(log π:ℂ)/2+Complex.digamma (z/2)*(1/2):=by
 let l (w:ℂ):=(log π:ℂ)*(-w/2)
 let r (w:ℂ):=w/2
 have he:Complex.Gammaℝ =
     fun w=> (Complex.exp ∘ l) w*(Complex.Gamma ∘ r) w:=by
   funext w
   rw [Complex.Gammaℝ_def,Complex.cpow_def_of_ne_zero (by exact_mod_cast pi_pos.ne'),
     ← Complex.ofReal_log pi_pos.le]
   rfl
 have hl:HasDerivAt l ((log π:ℂ)*(-1/2)) z:=
   ((hasDerivAt_id' z).neg.div_const 2).const_mul _
 have hr:HasDerivAt r (1/2) z:=(hasDerivAt_id' z).div_const 2
 have hp:0<(r z).re:=by
   norm_num [r,Complex.div_re,Complex.normSq_apply]
   positivity
 have hg:=(gamma_analytic hp).differentiableAt
 have hx:=(Complex.hasDerivAt_exp (l z)).differentiableAt
 rw [archD,he,logDeriv_mul (f:=Complex.exp ∘ l) (g:=Complex.Gamma ∘ r) z
   (Complex.exp_ne_zero _) (Complex.Gamma_ne_zero_of_re_pos hp)
   (hx.comp z hl.differentiableAt) (hg.comp z hr.differentiableAt),
   logDeriv_comp hx hl.differentiableAt,logDeriv_comp hg hr.differentiableAt,
   Complex.logDeriv_exp,Pi.one_apply,hl.deriv,hr.deriv,Complex.digamma_def]
 unfold r
 ring
theorem arch_speed (t:ℝ):alongV archD (1/2) t=speed t:=by
 have he:gridPoint (1/2) t/2=arg t:=by
   simp only [gridPoint,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,arg]
   ring
 rw [alongV,archD_eq (by rw [grid_re]; norm_num),he,speed]
 norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply]
 ring
theorem arch_turn (u v:ℝ) (huv:u≤v):eastTurn archD u v=theta v - theta u:=by
 have hd:DifferentiableOn ℂ archD (uIcc (1/2:ℝ) 2×ℂ uIcc u v):=by
   intro z hz
   have hx:=hz.1
   rw [uIcc_of_le (by norm_num:(1:ℝ)/2≤2)] at hx
   exact (archD_analytic (by linarith [hx.1]:0<z.re)).differentiableAt.differentiableWithinAt
 have h:=rectTurn_zero (by norm_num:(1:ℝ)/2≤2) huv hd
 change eastTurn archD u v - (∫ t in u..v,alongV archD (1/2) t)=0 at h
 rw [sub_eq_zero.mp h,funext arch_speed]
 exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=> theta_deriv t)
   (speed_cont.intervalIntegrable _ _)
theorem completedD_split {z:ℂ} (hr:0<z.re) (hn:z≠1) (hz:riemannZeta z≠0) :
   completedD z=archD z+logDeriv riemannZeta z:=by
 have he:completedRiemannZeta=ᶠ[𝓝 z] fun w=> Complex.Gammaℝ w*riemannZeta w:=by
   filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hr]
     with w hw using completed_factor_right hw
 rw [completedD,(logDeriv_congr_nhds he).self_of_nhds,
   logDeriv_mul z (Complex.Gammaℝ_ne_zero_of_re_pos hr) hz (arch_analytic hr).differentiableAt
     (differentiableAt_riemannZeta hn)]
 rfl
theorem grid_right (t:ℝ):gridPoint 2 t=rightPath t:=by
 simp [gridPoint,rightPath,mul_comm]
theorem grid_cross (x t:ℝ):gridPoint x t=crossPath t x:=by
 simp [gridPoint,crossPath,mul_comm]
theorem east_decomposition {u v:ℝ} (hu:0<u) (huv:u≤v)
   (h₁:regularHeight u) (h₂:regularHeight v) :
   eastTurn completedD u v=theta v - theta u+eastTurn (logDeriv riemannZeta) u v:=by
 rw [←arch_turn u v huv]
 apply east_split
 · intro t ht x hx
   have ht':0<t:=by rcases ht with rfl | rfl <;> linarith
   have h:regularHeight t:=ht.elim (fun e=> e.symm ▸ h₁) (fun e=> e.symm ▸ h₂)
   have hz:=cross_regular ht' h x (by rwa [uIcc_comm])
   rw [uIcc_of_le (by norm_num:(1:ℝ)/2≤2)] at hx
   have hr:0<(gridPoint x t).re:=by rw [grid_re]; linarith [hx.1]
   rw [←grid_cross] at hz
   refine ⟨congrArg Complex.im (completedD_split hr hz.1 hz.2),(crossD_cont ht' h).continuousAt,?_⟩
   have hg:ContinuousAt (fun r=> gridPoint r t) x:=by unfold gridPoint; fun_prop
   exact Complex.continuous_im.continuousAt.comp
     ((archD_analytic hr).continuousAt.comp (f:=fun r=> gridPoint r t) hg)
 · intro y hy
   rw [uIcc_of_le huv] at hy
   have hr:1≤(gridPoint 2 y).re:=by rw [grid_re]; norm_num
   have hp:=zero_lt_one.trans_le hr
   have hi:0<(gridPoint 2 y).im:=by rw [grid_im]; exact hu.trans_le hy.1
   have hz:=right_regular y
   rw [←grid_right] at hz
   have ha:=completed_analytic_upper hi
   have hc:ContinuousAt completedD (gridPoint 2 y):=
     (ha.deriv.div ha (completed_right_ne hr)).continuousAt
   have hg:ContinuousAt (gridPoint 2) y:=by unfold gridPoint; fun_prop
   exact ⟨congrArg Complex.re (completedD_split hp hz.1 hz.2),
     Complex.continuous_re.continuousAt.comp (hc.comp hg),
     Complex.continuous_re.continuousAt.comp ((archD_analytic hp).continuousAt.comp hg)⟩
theorem east_zeta_count {u v:ℝ} (hu:0<u) (huv:u≤v)
   (h₁:regularHeight u) (h₂:regularHeight v) :
   eastTurn (logDeriv riemannZeta) u v =
     ((zeroCount v:ℝ) - zeroCount u)*π - (theta v - theta u):=by
 have h:=east_count hu huv h₁ h₂
 rw [east_decomposition hu huv h₁ h₂] at h
 linarith only [h]
theorem right_integrable (u v:ℝ) :
   IntervalIntegrable (fun y=> logDeriv riemannZeta (rightPath y)*Complex.I) volume u v:=by
 apply Continuous.intervalIntegrable
 apply Continuous.mul _ continuous_const
 refine continuous_iff_continuousAt.mpr fun y=> ?_
 have h:=right_regular y
 have ha:=analyticOn_riemannZeta (rightPath y) h.1
 exact (ha.deriv.div ha h.2).continuousAt.comp (by unfold rightPath; fun_prop :
   ContinuousAt rightPath y)
theorem right_increment {u v:ℝ} (huv:u≤v) :
   (zetaIncrement rightPath Complex.I u v).im =
     ∫ y in u..v,alongV (logDeriv riemannZeta) 2 y:=by
 rw [zetaIncrement,←interval_im huv (right_integrable u v)]
 simp only [alongV,grid_right,Complex.mul_I_im]
theorem right_difference {u v:ℝ} (huv:u≤v) :
   (zetaIncrement rightPath Complex.I 0 v).im - (zetaIncrement rightPath Complex.I 0 u).im =
     ∫ y in u..v,alongV (logDeriv riemannZeta) 2 y:=by
 rw [←right_increment huv]
 have h:zetaIncrement rightPath Complex.I 0 u+zetaIncrement rightPath Complex.I u v =
     zetaIncrement rightPath Complex.I 0 v:=
   intervalIntegral.integral_add_adjacent_intervals (right_integrable 0 u) (right_integrable u v)
 rw [←h,Complex.add_im,add_sub_cancel_left]
theorem cross_increment {t:ℝ} (ht:0<t) (h:regularHeight t) :
   (zetaIncrement (crossPath t) 1 2 (1/2)).im =
     -(∫ x in (1/2:ℝ)..2,alongH (logDeriv riemannZeta) t x):=by
 have hi:IntervalIntegrable (fun x=> logDeriv riemannZeta (crossPath t x)*1)
     volume (1/2:ℝ) 2:=by
   apply ContinuousOn.intervalIntegrable
   intro x hx
   obtain ⟨hn,hz⟩:=cross_regular ht h x (by rwa [uIcc_comm])
   have ha:=analyticOn_riemannZeta (crossPath t x) hn
   have hc:ContinuousAt (crossPath t) x:=by unfold crossPath; fun_prop
   exact (((ha.deriv.div ha hz).continuousAt.comp hc).mul continuousAt_const).continuousWithinAt
 rw [zetaIncrement,intervalIntegral.integral_symm,Complex.neg_im,
   ← interval_im (by norm_num:(1:ℝ)/2≤2) hi]
 simp only [alongH,grid_cross,mul_one]
theorem zeta_turn {u v:ℝ} (hu:0<u) (huv:u≤v)
   (h₁:regularHeight u) (h₂:regularHeight v) :
   eastTurn (logDeriv riemannZeta) u v=(zetaLift v).im - (zetaLift u).im:=by
 simp only [eastTurn,zetaLift,Complex.add_im,cross_increment hu h₁,
   cross_increment (hu.trans_le huv) h₂,←right_difference huv]
 ring
theorem winding_difference {u v:ℝ} (hu:0<u) (huv:u≤v)
   (h₁:regularHeight u) (h₂:regularHeight v) :
   completedAngle v - completedAngle u=π*((zeroCount v:ℝ) - zeroCount u):=by
 have he:=east_count hu huv h₁ h₂
 rw [east_decomposition hu huv h₁ h₂,zeta_turn hu huv h₁ h₂] at he
 rw [(completedAngle_spec hu h₁).2,(completedAngle_spec (hu.trans_le huv) h₂).2]
 linarith only [he]
theorem offset_eq {u v:ℝ} (hu:0<u) (hv:0<v)
   (h₁:regularHeight u) (h₂:regularHeight v):angleOffset v=angleOffset u:=by
 unfold angleOffset
 rcases le_total u v with h | h
 · linarith only [winding_difference hu h h₁ h₂]
 · linarith only [winding_difference hv h h₂ h₁]
theorem exists_regular:∃ u:ℝ,0<u∧regularHeight u:=by
 by_contra! hn
 apply Set.Ioo_infinite (show (0:ℝ)<1 by norm_num)
 apply ((strip_finite 1).image Complex.im).subset
 intro t ht
 have h:=hn t ht.1
 unfold regularHeight at h
 push Not at h
 obtain ⟨z,hz,e⟩:=h
 exact ⟨z,strip_mono ht.2.le hz,e⟩
theorem winding_constant :
   ∃ k:ℤ,∀ t,0<t→ regularHeight t →
     completedAngle t=π*((zeroCount t:ℝ) - 1+k):=by
 obtain ⟨u,hu,h⟩:=exists_regular
 obtain ⟨m,he⟩:=angle_integer hu h
 refine ⟨m - (zeroCount u:ℤ)+1,fun t ht hr=> ?_⟩
 have hh:=offset_eq hu ht h hr
 unfold angleOffset at hh
 push_cast
 linarith only [he,hh]
theorem pointwise_of_lift {A:ℝ} (ha:∀ᶠ T in atTop,liftApprox A T) :
   ∃ B:ℝ,∀ᶠ T in atTop,pointwiseApprox B T:=by
 obtain ⟨u,hu,h⟩:=exists_regular
 refine ⟨A+|angleOffset u|,?_⟩
 filter_upwards [eventually_gt_atTop 1,ha] with T ht he
 exact pointwise_of_offset ht he (fun t h' hr=> offset_eq hu (by linarith [h'.1]) h hr)
theorem of_density_lift {A C κ c:ℝ} (hc:0≤C) (hk:0<κ)
   (hkc:3/100+κ<c) (hd:∀ᶠ T in atTop,densityAt T C c)
   (ha:∀ᶠ T in atTop,liftApprox A T) :
   asymptoticallyNormal (fun n=> ordinate n - midpoint n) raw ∧
   asymptoticallyNormal (fun n=> Flog (ordinate n) - Flog (midpoint n)) width ∧
   asymptoticallyNormal (fun n=> ordinate n - phasePoint ((n:ℝ) - 3/2)) raw:=by
 obtain ⟨B,hb⟩:=pointwise_of_lift ha
 exact of_density_pointwise hc hk hkc hd hb
theorem of_excess_lift {A B κ c:ℝ} (hb:0≤B) (hk:0<κ) (hkc:3/100+κ<c)
   (he:∀ᶠ T in atTop,∀ j:ℕ,
     excessSum T (1/2+((j:ℝ)-1)/log T)≤B*T*exp (-c*((j:ℝ)-1)))
   (ha:∀ᶠ T in atTop,liftApprox A T) :
   asymptoticallyNormal (fun n=> ordinate n - midpoint n) raw ∧
   asymptoticallyNormal (fun n=> Flog (ordinate n) - Flog (midpoint n)) width ∧
   asymptoticallyNormal (fun n=> ordinate n - phasePoint ((n:ℝ) - 3/2)) raw:=by
 refine of_density_lift (C:=2*B*exp c) (by positivity) hk hkc ?_ ha
 filter_upwards [eventually_gt_atTop 1,he] with T ht h using density_of_excess ht h
section
open Asymptotics
def floorError:=(Ioi (1:ℝ)).indicator (fun x:ℝ=> (x:ℂ) - ⌊x⌋₊)
theorem floorError_bound (x:ℝ):‖floorError x‖≤1:=by
 by_cases h:1<x
 · rw [floorError,indicator_of_mem (mem_Ioi.mpr h),←Complex.ofReal_natCast,
     ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
     abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (by linarith)))]
   linarith [Nat.lt_floor_add_one x]
 simp [floorError,h]
theorem floorError_meas:Measurable floorError:=
 (by fun_prop:Measurable (fun x:ℝ=> (x:ℂ) - ⌊x⌋₊)).indicator measurableSet_Ioi
theorem floorMellin_diff {s:ℂ} (hs:0<s.re) :
   DifferentiableAt ℂ (mellin floorError) (-s):=by
 refine mellin_differentiableAt_of_isBigO_rpow (a:=0) (b:=-s.re-1) ?_ ?_
   (by simpa) ?_ (by simp)
 · have hc:LocallyIntegrableOn (fun _:ℝ=> (1:ℝ)) (Ioi 0) volume:=
     continuous_const.locallyIntegrable.locallyIntegrableOn _
   exact hc.mono floorError_meas.aestronglyMeasurable
     (Eventually.of_forall fun x=> by simpa using floorError_bound x)
 · exact isBigO_of_le _ fun x=> by simpa using floorError_bound x
 · refine isBigO_iff.mpr ⟨1,?_⟩
   filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one:(0:ℝ)<1))]
     with x hx
   have hn:x ∉ Ioi (1:ℝ):=not_lt.mpr (le_of_lt hx)
   rw [floorError,indicator_of_notMem hn,norm_zero,one_mul]
   exact norm_nonneg _
theorem floorMellin_eq (s:ℂ) :
   mellin floorError (-s)=∫ x:ℝ in Ioi 1,floorError x*(x:ℂ)^(-(s+1)):=by
 let f:=fun x:ℝ=> floorError x*(x:ℂ)^(-(s+1))
 have h:(fun x:ℝ=> (x:ℂ)^(-s-1)•floorError x)=(Ioi 1).indicator f:=by
   funext x
   by_cases hx:1<x
   · rw [indicator_of_mem (mem_Ioi.mpr hx),smul_eq_mul,show -s-1=-(s+1) by ring,
       mul_comm]
   simp [floorError,hx]
 rw [mellin,h,setIntegral_indicator measurableSet_Ioi,Ioi_inter_Ioi,max_eq_right zero_le_one]
theorem floorMellin_dom {s:ℂ} :
   ∀ᵐ x:ℝ ∂volume.restrict (Ioi 1),
     ‖floorError x*(x:ℂ)^(-(s+1))‖≤x^(-(s.re+1)):=by
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
 have hp:0<x:=zero_lt_one.trans hx
 rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hp,Complex.neg_re,Complex.add_re,
   Complex.one_re]
 exact mul_le_of_le_one_left (by positivity) (floorError_bound x)
theorem floorMellin_bound {s:ℂ} (hs:0<s.re) :
   ‖mellin floorError (-s)‖≤1/s.re:=by
 have he:-(s.re+1)< -1:=by linarith
 rw [floorMellin_eq]
 refine (norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt he zero_lt_one)
   floorMellin_dom).trans ?_
 rw [integral_Ioi_rpow_of_lt he zero_lt_one,one_rpow,show -(s.re+1)+1=-s.re by ring,
   neg_div_neg_eq]
theorem zeta_floor_right {s:ℂ} (hs:1<s.re) :
   riemannZeta s=s*(1/(s-1) - mellin floorError (-s)):=by
 have he:(-s).re< -1:=by simpa
 have hi:IntegrableOn (fun x:ℝ=> floorError x*(x:ℂ)^(-(s+1))) (Ioi 1):=by
   refine (integrableOn_Ioi_rpow_of_lt (by linarith:-(s.re+1)< -1) zero_lt_one).mono'
     ?_ floorMellin_dom
   exact (floorError_meas.mul (by fun_prop)).aestronglyMeasurable
 have hI:(∫ x:ℝ in Ioi 1,(x:ℂ)^(-s))=1/(s-1):=by
   rw [integral_Ioi_cpow_of_lt he zero_lt_one,Complex.ofReal_one,Complex.one_cpow,
     show -s+1=-(s-1) by ring,neg_div_neg_eq]
 rw [←LSeries_one_eq_riemannZeta hs,LSeries_eq_mul_integral' _ zero_le_one hs,
   ← hI,floorMellin_eq,←integral_sub (integrableOn_Ioi_cpow_of_lt he zero_lt_one) hi]
 · congr 1
   apply setIntegral_congr_fun measurableSet_Ioi
   intro x hx
   have hn:=Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hx).ne'
   dsimp only
   rw [floorError,indicator_of_mem hx,show -s=1+-(s+1) by ring,
     Complex.cpow_add _ _ hn,Complex.cpow_one]
   simp [Nat.card_Icc]
   ring
 · exact isBigO_of_le _ fun n=> by simp [Nat.card_Icc]
theorem zeta_floor {s:ℂ} (hr:0<s.re) (hi:0<s.im) :
   riemannZeta s=s*(1/(s-1) - mellin floorError (-s)):=by
 let U:={z:ℂ | 0<z.re}∩{z:ℂ | 0<z.im}
 have hu:IsOpen U:=(isOpen_lt continuous_const Complex.continuous_re).inter
   (isOpen_lt continuous_const Complex.continuous_im)
 have hv:Convex ℝ U:=(convex_halfSpace_gt Complex.reLm.isLinear 0).inter
   (convex_halfSpace_gt Complex.imLm.isLinear 0)
 have hn (z:ℂ) (hz:z∈U):z≠1:=by
   have h:0<z.im:=hz.2
   intro e
   simp [e] at h
 have hf:DifferentiableOn ℂ (fun z:ℂ=> z*(1/(z-1) - mellin floorError (-z))) U:=by
   intro z hz
   have hc:DifferentiableAt ℂ (fun _:ℂ=> (1:ℂ)) z:=by fun_prop
   exact (differentiableAt_id.mul ((hc.div
     (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr (hn z hz))).sub
     ((floorMellin_diff hz.1).comp z differentiableAt_id.neg))).differentiableWithinAt
 have hg:AnalyticOnNhd ℂ riemannZeta U:=fun z hz=> analyticOn_riemannZeta z (hn z hz)
 refine hg.eqOn_of_preconnected_of_eventuallyEq (hf.analyticOnNhd hu) hv.isPreconnected
   (z₀:=2+Complex.I) (by simp [U]) ?_ (show s∈U from ⟨hr,hi⟩)
 filter_upwards [Complex.continuous_re.continuousAt.eventually
   (lt_mem_nhds (show 1<(2+Complex.I).re by simp))] with z hz using zeta_floor_right hz
theorem zeta_half_bound {s:ℂ} (hr:1/10≤ s.re) (hi:1≤ s.im) :
   ‖riemannZeta s‖≤‖s‖*11:=by
 have hp:0<s.re:=by linarith
 have hn:1≤‖s-1‖:=hi.trans (by simpa using Complex.im_le_norm (s-1))
 rw [zeta_floor hp (by linarith),norm_mul]
 apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
 refine (norm_sub_le _ _).trans ?_
 rw [norm_div,norm_one]
 have hb:1/s.re≤10:=(div_le_iff₀ hp).mpr (by linarith)
 linarith [floorMellin_bound hp,one_div_le_one_div_of_le zero_lt_one hn]
end
section
open Metric MeromorphicOn
def mobMass:ℝ:=∑' n:ℕ,‖LSeries.term
 (fun k=> (ArithmeticFunction.moebius k:ℂ)) 2 n‖
theorem center_bound (t:ℝ):1≤‖riemannZeta (rightPath t)‖*mobMass:=by
 let f:ℕ→ℂ:=fun k=> ArithmeticFunction.moebius k
 have ht:1<(rightPath t).re:=by simp [rightPath]
 have h:=LSeries_one_mul_Lseries_moebius ht
 rw [LSeries_one_eq_riemannZeta ht] at h
 have hs:LSeriesSummable f (rightPath t):=
   ArithmeticFunction.LSeriesSummable_moebius_iff.mpr ht
 have hm:‖LSeries f (rightPath t)‖≤ mobMass:=by
   refine (norm_tsum_le_tsum_norm hs.norm).trans_eq ?_
   exact tsum_congr (fun n=> by simp [LSeries.norm_term_eq,rightPath,f])
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (norm_nonneg _))
 rw [←norm_mul,show riemannZeta (rightPath t)*LSeries f (rightPath t)=1 from h,norm_one]
theorem disk_bounds {t:ℝ} (ht:3≤t) {z:ℂ}
   (hz:z∈closedBall (rightPath t) (19/10)) :
   z≠1∧‖riemannZeta z‖≤33*t:=by
 rw [mem_closedBall,dist_eq_norm] at hz
 have hr:=(Complex.abs_re_le_norm (z-rightPath t)).trans hz
 have hi:=(Complex.abs_im_le_norm (z-rightPath t)).trans hz
 norm_num [rightPath,abs_le] at hr hi
 have him:1≤z.im:=by linarith
 refine ⟨fun e=> by norm_num [e] at him,(zeta_half_bound (by linarith) him).trans ?_⟩
 have hc:‖rightPath t‖≤2+t:=by
   refine (norm_add_le _ _).trans ?_
   simp [abs_of_pos (by linarith:0<t)]
 linarith [norm_le_norm_sub_add z (rightPath t)]
theorem disk_analytic {t:ℝ} (ht:3≤t) :
   AnalyticOnNhd ℂ riemannZeta (closedBall (rightPath t) (19/10)):=
 fun z hz=> analyticOn_riemannZeta z (disk_bounds ht hz).1
theorem jensen_subset {s:Finset ℂ} {t:ℝ} (ht:3≤t)
   (hs:∀ z∈s,z∈closedBall (rightPath t) (37/20)) :
   (∑ z∈s,(analyticOrderNatAt riemannZeta z:ℝ)) ≤
     log (33*t/‖riemannZeta (rightPath t)‖)/log (38/37):=by
 classical
 let C:=closedBall (rightPath t) (37/20)
 let d:=divisor riemannZeta C
 have ha:AnalyticOnNhd ℂ riemannZeta C:=
   (disk_analytic ht).mono (closedBall_subset_closedBall (by norm_num))
 have he (z) (hz:z∈s):(analyticOrderNatAt riemannZeta z:ℝ)=d z:=by
   rw [show d z=_ from ha.divisor_apply (hs z hz)]
   by_cases ho:analyticOrderAt riemannZeta z=⊤
   · simp [analyticOrderNatAt,ho]
   rw [←Nat.cast_analyticOrderNatAt ho]
   simp
 have hf:=d.finiteSupport (isCompact_closedBall ..)
 have hb:(∑ z∈s,d z)≤∑ᶠ z,d z:=by
   rw [finsum_eq_sum_of_support_subset _ (s:=s∪hf.toFinset) (by
     intro x hx
     exact Finset.mem_union_right _ (hf.mem_toFinset.mpr hx))]
   exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
     (fun z _ _=> ha.divisor_nonneg z)
 rw [Finset.sum_congr rfl he,←Int.cast_sum]
 refine (Int.cast_le.mpr hb).trans ?_
 have hj:=AnalyticOnNhd.sum_divisor_le (r:=37/20) (R:=19/10) (M:=33*t)
   (by norm_num) (by norm_num) (by linarith)
   (show AnalyticOnNhd ℂ riemannZeta (closedBall (rightPath t) |19/10|) by
     rw [abs_of_pos (by norm_num:(0:ℝ)<19/10)]
     exact disk_analytic ht) (right_regular t).2 (fun z hz=> by
       rw [abs_of_pos (by norm_num:(0:ℝ)<19/10)] at hz
       exact (disk_bounds ht (sphere_subset_closedBall hz)).2)
 rw [abs_of_pos (by norm_num:(0:ℝ)<37/20),show (19/10:ℝ)/(37/20)=38/37 by norm_num] at hj
 exact hj
def diskConstant:=(1+|log (33*mobMass)|/log 3)/log (38/37)
theorem diskConstant_pos:0<diskConstant:=by
 have h:=log_pos (by norm_num:(1:ℝ)<3)
 have h':=log_pos (by norm_num:(1:ℝ)<38/37)
 unfold diskConstant
 positivity
theorem center_log {t:ℝ} (ht:3≤t) :
   log (33*t/‖riemannZeta (rightPath t)‖) ≤
     (1+|log (33*mobMass)|/log 3)*log t:=by
 have hn:=norm_pos_iff.mpr (right_regular t).2
 have he:=center_bound t
 have hp:0< mobMass:=pos_of_mul_pos_right (zero_lt_one.trans_le he) hn.le
 have ht':0<t:=by linarith
 have hb:33*t/‖riemannZeta (rightPath t)‖≤33*mobMass*t:=by
   rw [div_le_iff₀ hn]
   linarith [mul_le_mul_of_nonneg_left he ht'.le]
 refine (log_le_log (by positivity) hb).trans ?_
 rw [log_mul (by positivity) ht'.ne',add_mul,one_mul,add_comm (log t)]
 have hl:=log_pos (by norm_num:(1:ℝ)<3)
 exact add_le_add_left ((le_abs_self _).trans (by
   rw [div_mul_eq_mul_div,le_div_iff₀ hl]
   exact mul_le_mul_of_nonneg_left (log_le_log (by norm_num) ht) (abs_nonneg _))) _
theorem disk_count {s:Finset ℂ} {t:ℝ} (ht:3≤t)
   (hs:∀ z∈s,z∈closedBall (rightPath t) (37/20)) :
   (∑ z∈s,(analyticOrderNatAt riemannZeta z:ℝ))≤diskConstant*log t:=by
 rw [diskConstant,div_mul_eq_mul_div]
 exact (jensen_subset ht hs).trans (div_le_div_of_nonneg_right (center_log ht)
   (log_pos (by norm_num:(1:ℝ)<38/37)).le)
theorem right_disk {t:ℝ} {z:ℂ} (hr:1/2≤z.re) (hr':z.re<1)
   (hi:|z.im - t|≤1):z∈closedBall (rightPath t) (37/20):=by
 rw [mem_closedBall,dist_eq_norm]
 have he:‖z - rightPath t‖^2=(z.re - 2)^2+(z.im - t)^2:=by
   rw [Complex.sq_norm,Complex.normSq_apply]
   norm_num [rightPath,sq]
 have hh:=pow_le_pow_left₀ (abs_nonneg _) hi 2
 rw [sq_abs] at hh
 nlinarith
end
theorem mirror_twice (z:ℂ):mirrorZero (mirrorZero z)=z:=by simp [mirrorZero]
theorem mirror_injective:Function.Injective mirrorZero:=
 Function.LeftInverse.injective mirror_twice
theorem mirror_order {v:ℝ} {z:ℂ} (hz:z∈strip v) :
   analyticOrderNatAt riemannZeta (mirrorZero z)=analyticOrderNatAt riemannZeta z:=by
 have hi:=hz.2.2.2.1
 have hi':0<(mirrorZero z).im:=by simpa [mirrorZero] using hi
 have hr':0<(mirrorZero z).re:=by simpa [mirrorZero] using hz.2.2.1
 have he:=completed_order hi hz.2.1
 have hn:analyticOrderAt completedRiemannZeta z≠⊤:=he ▸ zeta_order_finite hz.1
 obtain ⟨g,hg,hg0,hge⟩:=(completed_analytic_upper hi).analyticOrderAt_ne_top.mp hn
 have hc:Tendsto mirrorZero (𝓝 (mirrorZero z)) (𝓝 z):=by
   simpa only [mirror_twice] using
     (show Continuous mirrorZero by unfold mirrorZero; fun_prop).tendsto (mirrorZero z)
 have ha:AnalyticAt ℂ (fun w=> conj (g (mirrorZero w))) (mirrorZero z):=by
   obtain ⟨U,hU,h⟩:=(hc.eventually hg.eventually_analyticAt).exists_mem
   apply DifferentiableOn.analyticAt _ hU
   intro w hw
   have hd:=(h w hw).differentiableAt.comp (conj w)
     (show DifferentiableAt ℂ (fun u:ℂ=> 1-u) (conj w) by fun_prop)
   have hh:=hd.conj_conj
   rw [starRingEnd_self_apply] at hh
   exact hh.differentiableWithinAt
 have ho:analyticOrderAt completedRiemannZeta (mirrorZero z) =
     (analyticOrderNatAt completedRiemannZeta z:ℕ∞):=by
   apply (completed_analytic_upper hi').analyticOrderAt_eq_natCast.mpr
   let n:=analyticOrderNatAt completedRiemannZeta z
   refine ⟨fun w=> (-1:ℂ)^n*conj (g (mirrorZero w)),analyticAt_const.mul ha,
     by simp [mirror_twice,hg0],?_⟩
   filter_upwards [hc.eventually hge] with w hw
   have h:=congrArg (starRingEnd ℂ) hw
   rw [smul_eq_mul,map_mul,map_pow,map_sub,mirrorZero,completedRiemannZeta_one_sub,
     completed_conj_all,starRingEnd_self_apply] at h
   rw [h,smul_eq_mul,←mul_assoc,←mul_pow]
   simp only [mirrorZero,map_sub,map_one,starRingEnd_self_apply]
   congr 2
   ring
 rw [analyticOrderNatAt,←completed_order hi' hr',ho,ENat.toNat_natCast,
   analyticOrderNatAt,he]
 rfl
theorem unit_count {t:ℝ} (ht:3≤t) {s:Finset ℂ}
   (hs:∀ z∈s,z∈strip (t+1)∧|z.im-t|≤1) :
   (∑ z∈s,(analyticOrderNatAt riemannZeta z:ℝ))≤2*diskConstant*log t:=by
 classical
 rw [←Finset.sum_filter_add_sum_filter_not s (fun z=> 1/2≤z.re),two_mul,add_mul]
 apply add_le_add
 · apply disk_count ht
   intro z hz
   obtain ⟨hz,hr⟩:=Finset.mem_filter.mp hz
   exact right_disk hr (hs z hz).1.2.2.1 (hs z hz).2
 · let S:=s.filter fun z=> ¬1/2≤z.re
   have hb:∀ w∈S.image mirrorZero,w∈Metric.closedBall (rightPath t) (37/20):=by
     intro w hw
     obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hw
     obtain ⟨hz,hr⟩:=Finset.mem_filter.mp hz
     apply right_disk
     · simp only [mirrorZero,Complex.sub_re,Complex.one_re,Complex.conj_re]
       linarith
     · simpa [mirrorZero] using (hs z hz).1.2.1
     · simpa [mirrorZero] using (hs z hz).2
   refine le_trans (le_of_eq ?_) (disk_count ht hb)
   rw [Finset.sum_image mirror_injective.injOn]
   exact Finset.sum_congr rfl fun z hz=> by rw [mirror_order (hs z (Finset.mem_filter.mp hz).1).1]
theorem count_difference {t:ℝ} (ht:3≤t) :
   (zeroCount (t+1):ℝ) - zeroCount t≤2*diskConstant*log t:=by
 rw [←band_order (by linarith:t≤t+1)]
 have h (z) (hz:z∈stripBand t (t+1)):z∈strip (t+1)∧|z.im-t|≤1:=by
   obtain ⟨hz,hi⟩:=band_mem.mp hz
   exact ⟨hz,abs_le.mpr ⟨by linarith,by linarith [hz.2.2.2.2]⟩⟩
 refine le_trans (le_of_eq ?_) (unit_count ht h)
 refine Finset.sum_congr rfl fun z hz=> ?_
 have he:=(h z hz).1
 rw [analyticOrderNatAt,completed_order he.2.2.2.1 he.2.1]
 rfl
theorem count_prefix {T:ℝ} (hT:3≤T) :
   (zeroCount T:ℝ)≤zeroCount 3+2*diskConstant*log T*T:=by
 have hd:=diskConstant_pos
 have hl:=log_pos (by linarith:1<T)
 have hb (n:ℕ) (hn:(n:ℝ)+2≤T) :
     (zeroCount (n+3):ℝ)≤zeroCount 3+2*diskConstant*log T*n:=by
   induction n with
   | zero=> simp
   | succ n ih=>
     push_cast at hn ⊢
     have h:(n:ℝ)+3≤T:=by linarith
     have hh:=count_difference (by linarith:3≤(n:ℝ)+3)
     have hm:=mul_le_mul_of_nonneg_left (log_le_log (by positivity) h)
       (by positivity:0≤2*diskConstant)
     rw [show (n:ℝ)+1+3=n+3+1 by ring]
     linarith [ih (by linarith)]
 have hn:=Nat.floor_le (show 0≤T-2 by linarith)
 have he:=Nat.lt_floor_add_one (T-2)
 refine le_trans (Nat.cast_le.mpr (count_mono (show T≤(⌊T-2⌋₊:ℝ)+3 by linarith)))
   ((hb _ (by linarith)).trans ?_)
 exact add_le_add_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _
def countConstant:=(zeroCount 3:ℝ)+12*diskConstant
theorem count_triple {T:ℝ} (ht:3≤T) (hl:1≤log T) :
   (zeroCount (3*T):ℝ)≤countConstant*T*log T:=by
 have hp:0<T:=by linarith
 have hd:=diskConstant_pos
 refine (count_prefix (by linarith:3≤3*T)).trans ?_
 rw [log_mul (by norm_num) hp.ne',countConstant]
 have hm:=log_le_log (by norm_num) ht
 have he:1≤T*log T:=one_le_mul_of_one_le_of_one_le (by linarith) hl
 linarith only [mul_le_mul_of_nonneg_left hm (show 0≤diskConstant*T by positivity),
   mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) (zeroCount 3))]
section
open Metric
theorem log_primitive {f:ℂ→ℂ} {c:ℂ} {r:ℝ} (hr:0<r)
   (ha:AnalyticOnNhd ℂ f (ball c r)) (hn:∀ w∈ball c r,f w≠0) :
   ∃ F:ℂ→ℂ,F c=0∧∀ w∈ball c r,
     HasDerivAt F (logDeriv f w) w∧f c*Complex.exp (F w)=f w:=by
 have hd:DifferentiableOn ℂ (logDeriv f) (ball c r):=by
   intro w hw
   have h:=ha w hw
   exact (h.deriv.div h (hn w hw)).differentiableAt.differentiableWithinAt
 obtain ⟨F,hc,hF⟩:=hd.isExactOn_ball.with_val_at c 0
 let g:=fun w=> f w*Complex.exp (-F w)
 have hg (w) (hw:w∈ball c r):HasDerivAt g 0 w:=by
   convert! (ha w hw).differentiableAt.hasDerivAt.mul (hF w hw).neg.cexp using 1
   rw [logDeriv_apply]
   have h:=hn w hw
   field_simp
   ring
 refine ⟨F,hc,fun w hw=> ⟨hF w hw,?_⟩⟩
 have he:g w=g c:=isOpen_ball.is_const_of_deriv_eq_zero
   (convex_ball c r).isPreconnected
   (fun z hz=> (hg z hz).differentiableAt.differentiableWithinAt)
   (fun z hz=> (hg z hz).deriv) hw (mem_ball_self hr)
 simp only [g,hc,Complex.exp_zero,inv_one,mul_one,Complex.exp_neg] at he
 rw [←div_eq_mul_inv,div_eq_iff (Complex.exp_ne_zero _)] at he
 exact he.symm
theorem disk_borel {F:ℂ→ℂ} {c:ℂ} {M:ℝ} (hm:0<M)
   (hd:DifferentiableOn ℂ F (ball c (37/20))) (hc:F c=0)
   (hb:∀ w∈ball c (37/20),(F w).re≤M)
   {z:ℂ} (hz:dist z c≤7/4):‖F z‖≤35*M:=by
 let G:=fun u:ℂ=> F (u+c)
 have hs:MapsTo (fun u=> u+c) (ball 0 (37/20)) (ball c (37/20)):=by
   intro u hu
   simpa [mem_ball,dist_eq_norm] using hu
 have hg:DifferentiableOn ℂ G (ball 0 (37/20)):=hd.comp (by fun_prop) hs
 have hi:‖z-c‖≤7/4:=by rwa [dist_eq_norm] at hz
 have he:=Complex.borelCaratheodory_zero hm hg (fun u hu=> hb _ (hs hu))
   (by norm_num) (mem_ball_zero_iff.mpr (by linarith:‖z-c‖<37/20)) (by simp [G,hc])
 simp only [G,sub_add_cancel] at he
 refine he.trans ((div_le_iff₀ (by linarith)).mpr ?_)
 nlinarith
theorem borel_deriv {F:ℂ→ℂ} {c:ℂ} {M:ℝ} (hm:0<M)
   (hd:DifferentiableOn ℂ F (ball c (37/20))) (hc:F c=0)
   (hb:∀ w∈ball c (37/20),(F w).re≤M)
   {z:ℂ} (hz:dist z c≤17/10):‖deriv F z‖≤700*M:=by
 have he (w) (hw:w∈closedBall z (1/20)):dist w c≤7/4:=by
   linarith [dist_triangle w z c,mem_closedBall.mp hw]
 have hs:closedBall z (1/20) ⊆ ball c (37/20):=
   fun w hw=> mem_ball.mpr (lt_of_le_of_lt (he w hw) (by norm_num))
 refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
   (hd.diffContOnCl_ball hs) (fun w hw=> disk_borel hm hd hc hb
     (he w (sphere_subset_closedBall hw)))).trans_eq ?_
 ring
theorem disk_derivative {f:ℂ→ℂ} {c:ℂ} {M:ℝ} (hm:0<M)
   (ha:AnalyticOnNhd ℂ f (closedBall c (19/10)))
   (hn:∀ w∈ball c (37/20),f w≠0)
   (hb:∀ w∈sphere c (19/10),‖f w‖≤‖f c‖*exp M)
   {z:ℂ} (hz:dist z c≤17/10):‖logDeriv f z‖≤700*M:=by
 have hs:ball c (37/20) ⊆ closedBall c (19/10):=
   ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
 obtain ⟨F,hc,hF⟩:=log_primitive (by norm_num) (ha.mono hs) hn
 have hd:DifferentiableOn ℂ F (ball c (37/20)):=
   fun w hw=> (hF w hw).1.differentiableAt.differentiableWithinAt
 have hmax (w) (hw:w∈ball c (37/20)):‖f w‖≤‖f c‖*exp M:=by
   refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
     (ha.differentiableOn.diffContOnCl_ball (c:=c) (R:=19/10) Subset.rfl) ?_ ?_
   · rwa [frontier_ball c (by norm_num:(19/10:ℝ)≠0)]
   · rw [closure_ball c (by norm_num:(19/10:ℝ)≠0)]
     exact hs hw
 have hF' (w) (hw:w∈ball c (37/20)):(F w).re≤M:=by
   have he:=hmax w hw
   rw [←(hF w hw).2,norm_mul,Complex.norm_exp] at he
   exact exp_le_exp.mp ((mul_le_mul_iff_right₀
     (norm_pos_iff.mpr (hn c (mem_ball_self (by norm_num))))).mp he)
 have hz':z∈ball c (37/20):=mem_ball.mpr (by linarith)
 rw [←(hF z hz').1.deriv]
 exact borel_deriv hm hd hc hF' hz
theorem disk_ratio {f:ℂ→ℂ} {c:ℂ} {M:ℝ} (hm:0<M)
   (ha:AnalyticOnNhd ℂ f (closedBall c (19/10)))
   (hn:∀ w∈ball c (37/20),f w≠0)
   (hb:∀ w∈sphere c (19/10),‖f w‖/‖f c‖≤exp M)
   {z:ℂ} (hz:dist z c≤17/10):‖logDeriv f z‖≤700*M:=by
 apply disk_derivative hm ha hn _ hz
 intro w hw
 rw [mul_comm]
 exact (div_le_iff₀ (norm_pos_iff.mpr (hn c (mem_ball_self (by norm_num))))).mp (hb w hw)
theorem disk_factor_bound {w c z:ℂ} (hw:w∈sphere c (19/10))
   (hz:z∈closedBall c (37/20)) (n:ℕ) :
   ‖c-z‖^n≤exp ((n:ℝ)*log 37)*‖w-z‖^n:=by
 have he:=dist_triangle c z w
 rw [dist_comm z w,dist_comm c w,mem_sphere.mp hw] at he
 have hb:dist c z≤37/20:=by rw [dist_comm]; exact hz
 rw [Real.exp_nat_mul,Real.exp_log (by norm_num:(0:ℝ)<37),←mul_pow]
 apply pow_le_pow_left₀ (norm_nonneg _)
 rw [←dist_eq_norm,←dist_eq_norm]
 linarith
theorem disk_separated {w c z:ℂ} (hw:w∈sphere c (19/10))
   (hz:z∈closedBall c (37/20)):w≠z:=by
 intro he
 subst w
 have h:=mem_sphere.mp hw
 linarith [mem_closedBall.mp hz]
end
def zetaMultiplicity (z:ℂ):=analyticOrderNatAt riemannZeta z
def zeroProduct (s:Finset ℂ) (w:ℂ):=
 ∏ z∈s,(w-z)^zetaMultiplicity z
def poleSum (s:Finset ℂ) (w:ℂ):=
 ∑ z∈s,(zetaMultiplicity z:ℂ)/(w-z)
def stripped (s:Finset ℂ) (z:ℂ):=
 limUnder (𝓝[≠] z) (fun w=> riemannZeta w/zeroProduct s w)
theorem product_analytic (s:Finset ℂ) (w:ℂ):AnalyticAt ℂ (zeroProduct s) w:=
 Finset.analyticAt_fun_prod (f:=fun z w=> (w-z)^zetaMultiplicity z) s
   fun _ _=> (analyticAt_id.sub analyticAt_const).fun_pow _
theorem product_ne {s:Finset ℂ} {w:ℂ} (hw:w ∉ s):zeroProduct s w≠0:=
 Finset.prod_ne_zero_iff.mpr fun z hz=> pow_ne_zero _ (sub_ne_zero.mpr (by rintro rfl; contradiction))
theorem product_deriv {s:Finset ℂ} {w:ℂ} (hw:w ∉ s) :
   logDeriv (zeroProduct s) w=poleSum s w:=by
 unfold zeroProduct
 rw [logDeriv_prod (f:=fun z x=> (x-z)^zetaMultiplicity z)
   (fun z hz=> pow_ne_zero _ (sub_ne_zero.mpr (by rintro rfl; contradiction)))
   (fun z _=> by fun_prop)]
 refine Finset.sum_congr rfl fun z _=> ?_
 have hd:=(hasDerivAt_id' w).sub_const z
 rw [logDeriv_fun_pow hd.differentiableAt,logDeriv_apply,hd.deriv,mul_one_div]
theorem stripped_germ {s:Finset ℂ} {z:ℂ} {f:ℂ→ℂ} (hf:AnalyticAt ℂ f z)
   (he:(fun w=> riemannZeta w/zeroProduct s w)=ᶠ[𝓝[≠] z] f) :
   stripped s=ᶠ[𝓝 z] f:=by
 rw [eventuallyEq_iff_exists_mem] at he
 obtain ⟨U,hU,he⟩:=he
 obtain ⟨V,hV,hvo,hz⟩:=mem_nhdsWithin.mp hU
 filter_upwards [hV.mem_nhds hvo,hf.eventually_analyticAt] with w hw ha
 apply Tendsto.limUnder_eq
 refine (tendsto_nhdsWithin_of_tendsto_nhds ha.continuousAt).congr' ?_
 by_cases e:w=z
 · subst w
   filter_upwards [hU] with x hx using (he hx).symm
 · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
     ((hV.eventually_mem hw).and (eventually_ne_nhds e))]
     with x hx using (he (hz hx)).symm
theorem stripped_off {s:Finset ℂ} {z:ℂ} (hn:z≠1) (hz:z ∉ s) :
   stripped s=ᶠ[𝓝 z] fun w=> riemannZeta w/zeroProduct s w:=
 stripped_germ ((analyticOn_riemannZeta z hn).div (product_analytic s z) (product_ne hz))
   EventuallyEq.rfl
theorem stripped_on {s:Finset ℂ} {z:ℂ} (hn:z≠1) (hz:z∈s)
   (h:z∈riemannZetaZeros):AnalyticAt ℂ (stripped s) z∧stripped s z≠0:=by
 classical
 obtain ⟨g,hg,hg0,hge⟩:=
   (analyticOn_riemannZeta z hn).analyticOrderAt_ne_top.mp (zeta_order_finite h)
 have hp:=product_ne (Finset.notMem_erase z s)
 have ha:=hg.div (product_analytic (s.erase z) z) hp
 have he:stripped s=ᶠ[𝓝 z] (fun w=> g w/zeroProduct (s.erase z) w):=by
   apply stripped_germ ha
   filter_upwards [eventually_nhdsWithin_of_eventually_nhds hge,self_mem_nhdsWithin] with w hw hw'
   have hn':(w-z)^zetaMultiplicity z≠0:=pow_ne_zero _ (sub_ne_zero.mpr hw')
   change riemannZeta w=(w-z)^zetaMultiplicity z•g w at hw
   simp only [zeroProduct,←Finset.prod_erase_mul s (fun u=> (w-u)^zetaMultiplicity u) hz,
     hw,smul_eq_mul]
   rw [mul_comm _ ((w-z)^zetaMultiplicity z),mul_div_mul_left _ _ hn']
   rfl
 exact ⟨ha.congr he.symm,by rw [he.eq_of_nhds]; exact div_ne_zero hg0 hp⟩
theorem stripped_regular {s:Finset ℂ} {z:ℂ} (hn:z≠1)
   (hs:∀ w∈s,w∈riemannZetaZeros):AnalyticAt ℂ (stripped s) z:=by
 by_cases hz:z∈s
 · exact (stripped_on hn hz (hs z hz)).1
 exact ((analyticOn_riemannZeta z hn).div (product_analytic s z)
   (product_ne hz)).congr (stripped_off hn hz).symm
theorem stripped_nonzero {s:Finset ℂ} {z:ℂ} (hn:z≠1)
   (hs:z∈s↔z∈riemannZetaZeros):stripped s z≠0:=by
 by_cases hz:z∈s
 · exact (stripped_on hn hz (hs.mp hz)).2
 rw [(stripped_off hn hz).eq_of_nhds]
 exact div_ne_zero (fun h=> hz (hs.mpr h)) (product_ne hz)
theorem stripped_deriv {s:Finset ℂ} {z:ℂ} (hn:z≠1) (hz:z ∉ s)
   (he:riemannZeta z≠0) :
   logDeriv (stripped s) z=logDeriv riemannZeta z - poleSum s z:=by
 rw [(logDeriv_congr_nhds (stripped_off hn hz)).eq_of_nhds,
   logDeriv_div z he (product_ne hz) (differentiableAt_riemannZeta hn)
     (product_analytic s z).differentiableAt,product_deriv hz]
theorem product_bound {s:Finset ℂ} {w c:ℂ} (hw:w∈Metric.sphere c (19/10))
   (hs:∀ z∈s,z∈Metric.closedBall c (37/20)) :
   ‖zeroProduct s c‖ ≤
     exp ((∑ z∈s,(zetaMultiplicity z:ℝ))*log 37)*‖zeroProduct s w‖:=by
 simp only [zeroProduct,norm_prod,norm_pow,Finset.sum_mul,Real.exp_sum,←Finset.prod_mul_distrib]
 exact Finset.prod_le_prod (by intros; positivity)
   (fun z hz=> disk_factor_bound hw (hs z hz) _)
theorem stripped_bound {s:Finset ℂ} {w c:ℂ} (hw:w∈Metric.sphere c (19/10))
   (hs:∀ z∈s,z∈Metric.closedBall c (37/20)) (hc:c ∉ s)
   (hc':c≠1) (hw':w≠1) {M:ℝ}
   (hb:‖riemannZeta w‖≤‖riemannZeta c‖*exp M) :
   ‖stripped s w‖≤‖stripped s c‖ *
     exp (M+(∑ z∈s,(zetaMultiplicity z:ℝ))*log 37):=by
 have hn:w ∉ s:=fun h=> disk_separated hw (hs w h) rfl
 have hp:=norm_pos_iff.mpr (product_ne hc)
 have hq:=norm_pos_iff.mpr (product_ne hn)
 have he:=mul_le_mul hb (product_bound hw hs) hp.le (by positivity)
 rw [(stripped_off hw' hn).eq_of_nhds,(stripped_off hc' hc).eq_of_nhds,
   norm_div,norm_div,Real.exp_add,div_le_iff₀ hq,div_mul_eq_mul_div,div_mul_eq_mul_div,
   le_div_iff₀ hp]
 exact he.trans_eq (by ring)
section
open Metric
def diskZeros (t:ℝ):=
 ((isCompact_closedBall (rightPath t) (37/20)).inter_riemannZetaZeros_finite).toFinset
theorem disk_mem {t:ℝ} {z:ℂ} :
   z∈diskZeros t↔z∈closedBall (rightPath t) (37/20)∧z∈riemannZetaZeros:=
 Set.Finite.mem_toFinset _
theorem disk_order {t:ℝ} (ht:3≤t) :
   (∑ z∈diskZeros t,(zetaMultiplicity z:ℝ))≤diskConstant*log t:=
 disk_count ht fun _ hz=> (disk_mem.mp hz).1
def partialConstant:=
 (1+|log (33*mobMass)|/log 3)+diskConstant*log 37
theorem partialConstant_pos:0<partialConstant:=by
 have h:=log_pos (by norm_num:(1:ℝ)<3)
 have h':=log_pos (by norm_num:(1:ℝ)<37)
 have hd:=diskConstant_pos
 unfold partialConstant
 positivity
theorem stripped_circle {t:ℝ} (ht:3≤t) {w:ℂ}
   (hw:w∈sphere (rightPath t) (19/10)) :
   ‖stripped (diskZeros t) w‖≤‖stripped (diskZeros t) (rightPath t)‖ *
     exp (partialConstant*log t):=by
 obtain ⟨hn,hb⟩:=disk_bounds ht (sphere_subset_closedBall hw)
 have hc:=(right_regular t).2
 have hs:rightPath t ∉ diskZeros t:=fun h=> hc (disk_mem.mp h).2
 have hp:=norm_pos_iff.mpr hc
 let M:=(1+|log (33*mobMass)|/log 3)*log t
 have he:‖riemannZeta w‖≤‖riemannZeta (rightPath t)‖*exp M:=by
   rw [mul_comm]
   refine hb.trans ((div_le_iff₀ hp).mp ?_)
   have ht0:0<t:=by linarith
   exact (Real.log_le_iff_le_exp (by positivity)).mp (center_log ht)
 refine (stripped_bound hw (fun _ hz=> (disk_mem.mp hz).1) hs
   (right_regular t).1 hn he).trans ?_
 apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
 rw [exp_le_exp,partialConstant,add_mul]
 exact add_le_add_right ((mul_le_mul_of_nonneg_right (disk_order ht)
   (log_pos (by norm_num:(1:ℝ)<37)).le).trans_eq (by ring)) _
theorem disk_partial {t:ℝ} (ht:3≤t) {w:ℂ} (hw:dist w (rightPath t)≤17/10)
   (hn:riemannZeta w≠0) :
   ‖logDeriv riemannZeta w - poleSum (diskZeros t) w‖≤700*(partialConstant*log t):=by
 have hs:w ∉ diskZeros t:=fun h=> hn (disk_mem.mp h).2
 have hw':w∈closedBall (rightPath t) (19/10):=mem_closedBall.mpr (by linarith)
 rw [←stripped_deriv (disk_bounds ht hw').1 hs hn]
 refine disk_derivative (c:=rightPath t) (f:=stripped (diskZeros t)) (z:=w)
   (mul_pos partialConstant_pos (log_pos (by linarith))) ?_ ?_
   (fun _ hz=> stripped_circle ht hz) hw
 · exact fun _ hz=> stripped_regular (disk_bounds ht hz).1 (fun _ hu=> (disk_mem.mp hu).2)
 · intro z hz
   have h:=ball_subset_closedBall hz
   have h':=closedBall_subset_closedBall (by norm_num:(37/20:ℝ)≤19/10) h
   exact stripped_nonzero (disk_bounds ht h').1 (by rw [disk_mem,and_iff_right h])
def localZeros (t:ℝ):=((strip_finite (t+1)).toFinset.filter fun z=> |z.im-t|≤1)
theorem local_mem {t:ℝ} {z:ℂ} :
   z∈localZeros t↔z∈strip (t+1)∧|z.im-t|≤1:=by
 simp only [localZeros,Finset.mem_filter,Set.Finite.mem_toFinset]
theorem disk_strip {t:ℝ} (ht:3≤t) {z:ℂ} (hz:z∈diskZeros t) :
   0<z.re∧z.re<1∧0<z.im:=by
 obtain ⟨hz,he⟩:=disk_mem.mp hz
 rw [mem_closedBall,dist_eq_norm] at hz
 have hr:=(Complex.abs_re_le_norm (z-rightPath t)).trans hz
 have hi:=(Complex.abs_im_le_norm (z-rightPath t)).trans hz
 norm_num [rightPath,abs_le] at hr hi
 exact ⟨by linarith,lt_of_not_ge fun h=> riemannZeta_ne_zero_of_one_le_re h he,by linarith⟩
open scoped Classical in
theorem far_sum {s u:Finset ℂ} {w:ℂ}
   (hs:∀ z∈s,z ∉ u→1/4≤dist w z) :
   ‖poleSum (s \ u) w‖≤4*∑ z∈s,(zetaMultiplicity z:ℝ):=by
 classical
 unfold poleSum
 refine (norm_sum_le _ _).trans ?_
 rw [Finset.mul_sum]
 refine le_trans (b:=∑ z∈s \ u,4*(zetaMultiplicity z:ℝ)) ?_
   (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (by intros; positivity))
 refine Finset.sum_le_sum fun z hz=> ?_
 obtain ⟨hz,hu⟩:=Finset.mem_sdiff.mp hz
 have hh:=hs z hz hu
 rw [dist_eq_norm] at hh
 rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by linarith)]
 nlinarith [Nat.cast_nonneg (α:=ℝ) (zetaMultiplicity z)]
open scoped Classical in
theorem poles_diff (s u:Finset ℂ) (w:ℂ) :
   poleSum s w - poleSum u w=poleSum (s \ u) w - poleSum (u \ s) w:=by
 classical
 unfold poleSum
 have h:=Finset.sum_inter_add_sum_sdiff s u (fun z=> (zetaMultiplicity z:ℂ)/(w-z))
 have h':=Finset.sum_inter_add_sum_sdiff u s (fun z=> (zetaMultiplicity z:ℂ)/(w-z))
 rw [Finset.inter_comm] at h'
 rw [←h,←h']
 abel
def hadamardConstant:=700*partialConstant+12*diskConstant
theorem hadamard_local {t x:ℝ} (ht:3≤t) (hx:x∈Icc (1/2:ℝ) 2)
   (hn:riemannZeta (gridPoint x t)≠0) :
   ‖logDeriv riemannZeta (gridPoint x t) - poleSum (localZeros t) (gridPoint x t)‖ ≤
     hadamardConstant*log t:=by
 classical
 let w:=gridPoint x t
 have hw:dist w (rightPath t)≤3/2:=by
   have he:w - rightPath t=((x-2:ℝ):ℂ):=by
     simp only [w,gridPoint,rightPath,Complex.ofReal_sub,Complex.ofReal_ofNat]
     ring
   rw [dist_eq_norm,he,Complex.norm_real,Real.norm_eq_abs,abs_le]
   constructor <;> linarith [hx.1,hx.2]
 have h₁:∀ z∈diskZeros t,z ∉ localZeros t→1/4≤dist w z:=by
   intro z hz h
   by_contra! he
   rw [dist_eq_norm] at he
   have hi:=(Complex.abs_im_le_norm (w-z)).trans he.le
   simp [w,gridPoint,abs_le] at hi
   obtain ⟨hr,hr',hi'⟩:=disk_strip ht hz
   exact h (local_mem.mpr ⟨⟨(disk_mem.mp hz).2,hr,hr',hi',by linarith⟩,
     abs_le.mpr ⟨by linarith,by linarith⟩⟩)
 have h₂:∀ z∈localZeros t,z ∉ diskZeros t→1/4≤dist w z:=by
   intro z hz h
   by_contra! he
   apply h
   refine disk_mem.mpr ⟨mem_closedBall.mpr ?_,(local_mem.mp hz).1.1⟩
   linarith [dist_triangle z w (rightPath t),dist_comm z w]
 have hp:=disk_partial ht (show dist w (rightPath t)≤17/10 by linarith) hn
 have hd:=far_sum h₁
 have hl:=far_sum h₂
 have hcount:(∑ z∈localZeros t,(zetaMultiplicity z:ℝ))≤2*diskConstant*log t:=
   unit_count ht fun _ hz=> local_mem.mp hz
 refine (norm_sub_le_norm_sub_add_norm_sub _ (poleSum (diskZeros t) w) _).trans ?_
 rw [poles_diff]
 refine (add_le_add hp (norm_sub_le _ _)).trans ?_
 unfold hadamardConstant
 linarith only [hd,hl,disk_order ht,hcount]
end
def deltaShift (T t:ℝ):=selbergSigma T t - 1/2
theorem delta_pos {T:ℝ} (ht:1<T) (t:ℝ):0<deltaShift T t:=by
 rw [deltaShift,selbergSigma,add_sub_cancel_left]
 exact div_pos (by linarith [shift_lower T t]) (log_pos ht)
theorem delta_upper {T:ℝ} (ht:400≤log T) (t:ℝ):deltaShift T t≤1:=by
 have hl:0<log T:=by linarith
 rw [deltaShift,selbergSigma,add_sub_cancel_left,div_le_iff₀ hl]
 rcases shift_cases T t with h | ⟨z,hz,_,h⟩
 · linarith
 rw [zerosTo,Set.Finite.mem_toFinset] at hz
 have hb:|z.re-1/2|≤1/2:=abs_le.mpr
   ⟨by linarith [hz.2.1],by linarith [hz.2.2.1]⟩
 rw [h,distanceFromLine]
 linarith [mul_le_mul_of_nonneg_right hb hl.le]
theorem window_split {T t:ℝ} (ht:1<T) {z:ℂ} (hz:z∈zerosTo T) :
   2*|z.re-1/2|≤deltaShift T t∨3*|z.re-1/2|≤|t-z.im|:=by
 have hl:=log_pos ht
 by_cases h:t∈window T z
 · left
   rw [deltaShift,selbergSigma,add_sub_cancel_left,le_div_iff₀ hl,mul_assoc]
   exact shift_window hz h
 right
 have he:windowRadius T z< |t-z.im|:=by
   by_contra! hn
   apply h
   rw [window,mem_Icc]
   rw [abs_le] at hn
   constructor <;> linarith
 refine le_trans ?_ he.le
 rw [windowRadius,le_div_iff₀ hl,distanceFromLine]
 linarith [Real.add_one_le_exp (3/100*(|z.re-1/2| *log T))]
theorem local_subset {T t:ℝ} (ht:1<T) (hu:t≤2*T) {z:ℂ}
   (hz:z∈localZeros t):z∈zerosTo T:=by
 rw [zerosTo,Set.Finite.mem_toFinset]
 exact strip_mono (by linarith:t+1≤3*T) (local_mem.mp hz).1
theorem mirror_local {t:ℝ} {z:ℂ} (hz:z∈localZeros t) :
   mirrorZero z∈localZeros t:=by
 obtain ⟨h,hi⟩:=local_mem.mp hz
 have he:z∈zerosTo ((t+1)/3):=by
   rw [zerosTo,Set.Finite.mem_toFinset,show 3*((t+1)/3)=t+1 by ring]
   exact h
 have hm:=mirror_mem he
 rw [zerosTo,Set.Finite.mem_toFinset,show 3*((t+1)/3)=t+1 by ring] at hm
 exact local_mem.mpr ⟨hm,by simpa [mirrorZero] using hi⟩
theorem mirror_sum (t:ℝ) (f:ℂ→ℝ) :
   (∑ z∈localZeros t,f (mirrorZero z))=∑ z∈localZeros t,f z:=
 Finset.sum_bij' (fun z _=> mirrorZero z) (fun z _=> mirrorZero z)
   (fun _ hz=> mirror_local hz) (fun _ hz=> mirror_local hz)
   (fun _ _=> mirror_twice _) (fun _ _=> mirror_twice _) (fun _ _=> rfl)
def sqGap (d a y:ℝ):=(d-a)^2+y^2
theorem gap_pos {d a y:ℝ} (hy:y≠0):0<sqGap d a y:=
 add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
theorem paired_gap {d a y:ℝ} (hd:0<d) (hy:y≠0)
   (ha:2*|a|≤d∨3*|a|≤|y|) :
   d/sqGap d a y+d/sqGap d (-a) y ≤
     2*((d-a)/sqGap d a y+(d- -a)/sqGap d (-a) y):=by
 have hs:0≤d^2+y^2 - 3*a^2:=by
   rcases ha with h | h
   · have hh:=pow_le_pow_left₀ (by positivity) h 2
     rw [mul_pow,sq_abs] at hh
     nlinarith
   · have hh:=pow_le_pow_left₀ (by positivity) h 2
     rw [mul_pow,sq_abs,sq_abs] at hh
     nlinarith
 have hp:0<sqGap d a y:=gap_pos hy
 have hq:0<sqGap d (-a) y:=gap_pos hy
 field_simp
 unfold sqGap
 linarith only [mul_nonneg hd.le hs]
theorem local_gap {t:ℝ} (hr:regularHeight t) {z:ℂ} (hz:z∈localZeros t) :
   t-z.im≠0:=by
 have h:=(local_mem.mp hz).1
 apply sub_ne_zero.mpr
 intro e
 exact hr z ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,e.ge⟩ e.symm
def zeroMass (d t:ℝ) (z:ℂ):=
 (zetaMultiplicity z:ℝ)*(d/sqGap d (z.re-1/2) (t-z.im))
def realPole (d t:ℝ) (z:ℂ):=
 (zetaMultiplicity z:ℝ)*((d-(z.re-1/2))/sqGap d (z.re-1/2) (t-z.im))
theorem pole_real_eq (d t:ℝ) :
   (poleSum (localZeros t) (gridPoint (1/2+d) t)).re =
     ∑ z∈localZeros t,realPole d t z:=by
 rw [poleSum,Complex.re_sum]
 refine Finset.sum_congr rfl fun z _=> ?_
 simp [Complex.div_re,Complex.normSq_apply,gridPoint,realPole,sqGap]
 ring_nf
theorem paired_mass {T t:ℝ} (ht:1<T) (hu:t≤2*T) (hr:regularHeight t) :
   (∑ z∈localZeros t,zeroMass (deltaShift T t) t z) ≤
     2*(poleSum (localZeros t) (gridPoint (selbergSigma T t) t)).re:=by
 let d:=deltaShift T t
 let f:=zeroMass d t
 let g:=realPole d t
 have hp (z) (hz:z∈localZeros t) :
     f z+f (mirrorZero z)≤2*(g z+g (mirrorZero z)):=by
   have h:=paired_gap (delta_pos ht t) (local_gap hr hz)
     (window_split ht (local_subset ht hu hz))
   have he:(mirrorZero z).re - 1/2=-(z.re-1/2):=by simp [mirrorZero]; ring
   have ho:zetaMultiplicity (mirrorZero z)=zetaMultiplicity z:=
     mirror_order (local_mem.mp hz).1
   have hi:(mirrorZero z).im=z.im:=by simp [mirrorZero]
   simp only [f,g,zeroMass,realPole,he,ho,hi,←mul_add]
   rw [mul_left_comm]
   exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
 have h:=Finset.sum_le_sum hp
 rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
   mirror_sum t f,mirror_sum t g] at h
 rw [show selbergSigma T t=1/2+d by unfold d deltaShift; ring,pole_real_eq]
 change (∑ z∈localZeros t,f z)≤2*∑ z∈localZeros t,g z
 linarith only [h]
def imagKernel (r y x:ℝ):=y/((x-r)^2+y^2)
theorem kernel_cont {y:ℝ} (hy:y≠0) (r:ℝ):Continuous (imagKernel r y):=
 continuous_const.div (by fun_prop) (fun x=> by positivity)
theorem kernel_far {d r y a x:ℝ} (hd:0<d) (hy:d≤|y|)
   (hr:|a-r|≤|y|) (hx:x∈Icc a (a+d)) :
   |imagKernel r y x - imagKernel r y (a+d)|≤4*d/((a+d-r)^2+y^2):=by
 have hp:=lt_of_lt_of_le hd hy
 have hn:=abs_pos.mp hp
 have hu:|(a+d-r)+(x-r)|≤4*|y|:=by
   rw [abs_le] at hr ⊢
   constructor <;> linarith [hx.1,hx.2]
 have hv:|(a+d-r)-(x-r)|≤d:=abs_le.mpr
   ⟨by linarith [hx.2],by linarith [hx.1]⟩
 have h₁:0<(x-r)^2+y^2:=by positivity
 have h₂:0<(a+d-r)^2+y^2:=by positivity
 rw [imagKernel,imagKernel,div_sub_div _ _ h₁.ne' h₂.ne',
   show y*((a+d-r)^2+y^2)-((x-r)^2+y^2)*y =
     y*((a+d-r)+(x-r))*((a+d-r)-(x-r)) by ring,
   abs_div,abs_mul,abs_mul,abs_of_pos (mul_pos h₁ h₂),←div_div]
 apply div_le_div_of_nonneg_right _ h₂.le
 rw [div_le_iff₀ h₁]
 refine (mul_le_mul (mul_le_mul_of_nonneg_left hu hp.le) hv (abs_nonneg _)
   (by positivity)).trans ?_
 nlinarith [mul_nonneg hd.le (sq_nonneg (x-r)),congrArg (fun u:ℝ=> d*u) (sq_abs y)]
theorem kernel_integral {d r y a:ℝ} (hd:0<d) (hy:y≠0)
   (hr:2*|a-r|≤d∨3*|a-r|≤|y|) :
   |∫ x in a..a+d,imagKernel r y x - imagKernel r y (a+d)| ≤
     21*d*(d/((a+d-r)^2+y^2)):=by
 have hp:0<(a+d-r)^2+y^2:=by positivity
 rcases le_total d |y| with h | h
 · have hh:|a-r|≤|y|:=by rcases hr with h'|h' <;> linarith [abs_nonneg y]
   rw [←Real.norm_eq_abs]
   refine (intervalIntegral.norm_integral_le_of_norm_le_const
     (C:=4*d/((a+d-r)^2+y^2)) ?_).trans ?_
   · intro x hx
     rw [uIoc_of_le (by linarith)] at hx
     rw [Real.norm_eq_abs]
     exact kernel_far hd h hh (Ioc_subset_Icc_self hx)
   rw [add_sub_cancel_left,abs_of_pos hd]
   field_simp
   nlinarith
 have hh:|a-r|≤d:=by rcases hr with h'|h' <;> linarith
 have he:(a+d-r)^2+y^2≤5*d^2:=by
   have hb:|a+d-r|≤2*d:=by
     rw [abs_le] at hh ⊢
     constructor <;> linarith
   have h₁:=pow_le_pow_left₀ (abs_nonneg _) hb 2
   have h₂:=pow_le_pow_left₀ (abs_nonneg _) h 2
   rw [sq_abs] at h₁ h₂
   nlinarith
 rw [intervalIntegral.integral_sub ((kernel_cont hy r).intervalIntegrable _ _)
   intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left]
 refine (abs_sub _ _).trans ?_
 have hi:|∫ x in a..a+d,imagKernel r y x|≤4:=by
   unfold imagKernel
   rw [turn_kernel hy,abs_le]
   constructor <;> linarith [arctan_lt_pi_div_two ((a+d-r)/y),
     neg_pi_div_two_lt_arctan ((a+d-r)/y),arctan_lt_pi_div_two ((a-r)/y),
     neg_pi_div_two_lt_arctan ((a-r)/y),pi_lt_four]
 refine (add_le_add_left hi _).trans ?_
 rw [abs_mul,abs_of_pos hd,imagKernel,abs_div,abs_of_pos hp]
 field_simp
 nlinarith
def imagPole (t:ℝ) (z:ℂ) (x:ℝ):=
 (zetaMultiplicity z:ℝ)*imagKernel z.re (z.im-t) x
theorem pole_imag_eq (t x:ℝ) :
   (poleSum (localZeros t) (gridPoint x t)).im =
     ∑ z∈localZeros t,imagPole t z x:=by
 rw [poleSum,Complex.im_sum]
 refine Finset.sum_congr rfl fun z _=> ?_
 simp [Complex.div_im,Complex.normSq_apply,gridPoint,imagPole,imagKernel]
 ring_nf
theorem imag_cont {t:ℝ} (hr:regularHeight t) {z:ℂ} (hz:z∈localZeros t) :
   Continuous (imagPole t z):=
 continuous_const.mul (kernel_cont (by rw [←neg_sub]; exact neg_ne_zero.mpr (local_gap hr hz)) _)
theorem pole_integral {T t:ℝ} (ht:1<T) (hu:t≤2*T) (hr:regularHeight t)
   {z:ℂ} (hz:z∈localZeros t) :
   |∫ x in (1/2:ℝ)..selbergSigma T t,imagPole t z x - imagPole t z (selbergSigma T t)| ≤
     21*deltaShift T t*zeroMass (deltaShift T t) t z:=by
 have hy:z.im-t≠0:=by rw [←neg_sub]; exact neg_ne_zero.mpr (local_gap hr hz)
 have hh:=window_split (t:=t) ht (local_subset ht hu hz)
 rw [abs_sub_comm z.re,abs_sub_comm t] at hh
 have h:=kernel_integral (delta_pos ht t) hy hh
 rw [show 1/2+deltaShift T t=selbergSigma T t by unfold deltaShift; ring] at h
 unfold imagPole zeroMass sqGap
 simp_rw [←mul_sub]
 rw [intervalIntegral.integral_const_mul,abs_mul,Nat.abs_cast,mul_left_comm (21*deltaShift T t),
   show deltaShift T t - (z.re-1/2)=selbergSigma T t - z.re by unfold deltaShift; ring,
   sub_sq_comm t z.im]
 exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
def imagSum (t x:ℝ):=(poleSum (localZeros t) (gridPoint x t)).im
theorem imagSum_cont {t:ℝ} (hr:regularHeight t):Continuous (imagSum t):=by
 unfold imagSum
 simp_rw [pole_imag_eq]
 exact continuous_finsetSum _ fun _ hz=> imag_cont hr hz
theorem pole_variation {T t:ℝ} (ht:1<T) (hu:t≤2*T) (hr:regularHeight t) :
   |∫ x in (1/2:ℝ)..selbergSigma T t,imagSum t x - imagSum t (selbergSigma T t)| ≤
     21*deltaShift T t*∑ z∈localZeros t,zeroMass (deltaShift T t) t z:=by
 unfold imagSum
 simp_rw [pole_imag_eq,←Finset.sum_sub_distrib]
 rw [intervalIntegral.integral_finsetSum,Finset.mul_sum]
 · exact (Finset.abs_sum_le_sum_abs _ _).trans
     (Finset.sum_le_sum fun _ hz=> pole_integral ht hu hr hz)
 · exact fun _ hz=> ((imag_cont hr hz).sub continuous_const).intervalIntegrable _ _
def zetaD (t x:ℝ):=logDeriv riemannZeta (gridPoint x t)
def zeroTotal (T t:ℝ):=∑ z∈localZeros t,zeroMass (deltaShift T t) t z
theorem sigma_segment {T:ℝ} (ht:1<T) (hl:400≤log T) (t:ℝ) :
   selbergSigma T t∈Icc (1/2:ℝ) 2:=by
 have h:=delta_pos ht t
 have h':=delta_upper hl t
 unfold deltaShift at h h'
 constructor <;> linarith
theorem segment_reg {t:ℝ} (ht:0<t) (hr:regularHeight t)
   {x:ℝ} (hx:x∈Icc (1/2:ℝ) 2) :
   gridPoint x t≠1∧riemannZeta (gridPoint x t)≠0:=by
 rw [grid_cross]
 apply cross_regular ht hr
 rwa [uIcc_comm,uIcc_of_le (by norm_num:(1/2:ℝ)≤2)]
theorem zetaD_cont {t:ℝ} (ht:0<t) (hr:regularHeight t) :
   ContinuousOn (fun x=> (zetaD t x).im) (Icc (1/2:ℝ) 2):=by
 intro x hx
 obtain ⟨hne,hn⟩:=segment_reg ht hr hx
 have ha:=analyticOn_riemannZeta (gridPoint x t) hne
 have hc:ContinuousAt (fun u=> gridPoint u t) x:=by unfold gridPoint; fun_prop
 exact (Complex.continuous_im.continuousAt.comp
   ((ha.deriv.div ha hn).continuousAt.comp (f:=fun u=> gridPoint u t) hc)).continuousWithinAt
theorem mass_bound {T t:ℝ} (ht:1<T) (hl:400≤log T) (hv:3≤t)
   (hu:t≤2*T) (hr:regularHeight t) :
   zeroTotal T t≤2*(‖zetaD t (selbergSigma T t)‖+hadamardConstant*log t):=by
 have hx:=sigma_segment ht hl t
 have hn:=(segment_reg (by linarith:0<t) hr hx).2
 have h:=hadamard_local hv hx hn
 rw [norm_sub_rev] at h
 refine (paired_mass ht hu hr).trans (mul_le_mul_of_nonneg_left
   ((Complex.re_le_norm _).trans ?_) (by norm_num))
 exact (norm_le_norm_sub_add _ (logDeriv riemannZeta (gridPoint (selbergSigma T t) t))).trans
   ((add_le_add_left h _).trans_eq (add_comm _ _))
theorem horizontal_error {t:ℝ} (hv:3≤t) (hr:regularHeight t)
   {b:ℝ} (hb:b∈Icc (1/2:ℝ) 2) :
   |(∫ x in (1/2:ℝ)..b,(zetaD t x).im) - (∫ x in (1/2:ℝ)..b,imagSum t x)| ≤
     hadamardConstant*log t*(b-1/2):=by
 have hi:IntervalIntegrable (fun x=> (zetaD t x).im) volume (1/2:ℝ) b:=by
   apply ContinuousOn.intervalIntegrable
   rw [uIcc_of_le hb.1]
   exact (zetaD_cont (by linarith) hr).mono (Icc_subset_Icc_right hb.2)
 rw [←intervalIntegral.integral_sub hi ((imagSum_cont hr).intervalIntegrable _ _),
   ← Real.norm_eq_abs,←abs_of_nonneg (sub_nonneg.mpr hb.1)]
 apply intervalIntegral.norm_integral_le_of_norm_le_const
 intro x hx
 rw [uIoc_of_le hb.1] at hx
 have hx':x∈Icc (1/2:ℝ) 2:=⟨hx.1.le,hx.2.trans hb.2⟩
 rw [Real.norm_eq_abs,zetaD,imagSum,←Complex.sub_im]
 exact (Complex.abs_im_le_norm _).trans (hadamard_local hv hx'
   (segment_reg (by linarith) hr hx').2)
theorem horizontal_shift {T t:ℝ} (ht:1<T) (hl:400≤log T) (hv:3≤t)
   (hu:t≤2*T) (hr:regularHeight t) :
   |∫ x in (1/2:ℝ)..selbergSigma T t,(zetaD t x).im| ≤
     deltaShift T t*(43*‖zetaD t (selbergSigma T t)‖+44*hadamardConstant*log t):=by
 let b:=selbergSigma T t
 let d:=deltaShift T t
 have hd:0<d:=delta_pos ht t
 have hb:=sigma_segment ht hl t
 have h₁:=horizontal_error hv hr hb
 have h₂:=pole_variation ht hu hr
 rw [intervalIntegral.integral_sub ((imagSum_cont hr).intervalIntegrable _ _)
   intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul] at h₂
 have h₃:=hadamard_local hv hb (segment_reg (by linarith) hr hb).2
 rw [norm_sub_rev] at h₃
 have h₄:|imagSum t b|≤‖zetaD t b‖+hadamardConstant*log t:=
   (Complex.abs_im_le_norm _).trans
     ((norm_le_norm_sub_add _ (zetaD t b)).trans
       ((add_le_add_left h₃ _).trans_eq (add_comm _ _)))
 have h₅:|d*imagSum t b|≤d*(‖zetaD t b‖+hadamardConstant*log t):=by
   rw [abs_mul,abs_of_pos hd]
   exact mul_le_mul_of_nonneg_left h₄ hd.le
 have h₆:=mul_le_mul_of_nonneg_left (mass_bound ht hl hv hu hr)
   (by positivity:0≤21*d)
 have hh:=abs_le.mp h₁
 have hi:=abs_le.mp h₂
 unfold zeroTotal at h₆
 unfold b d deltaShift at *
 rw [abs_le] at h₅ ⊢
 constructor <;> linarith only [hh,hi,h₅,h₆]
def shiftedLift (T t:ℝ):=
 (Complex.log (riemannZeta 2)+zetaIncrement rightPath Complex.I 0 t).im -
   ∫ x in selbergSigma T t..2,(zetaD t x).im
theorem lift_difference {t T:ℝ} (ht:1<T) (hl:400≤log T) (hv:0<t)
   (hr:regularHeight t):(zetaLift t).im - shiftedLift T t =
     -(∫ x in (1/2:ℝ)..selbergSigma T t,(zetaD t x).im):=by
 have hb:=sigma_segment ht hl t
 have hc:=zetaD_cont hv hr
 have h₁:=(hc.mono (Icc_subset_Icc_right hb.2)).intervalIntegrable_of_Icc (μ:=volume) hb.1
 have h₂:=(hc.mono (Icc_subset_Icc_left hb.1)).intervalIntegrable_of_Icc (μ:=volume) hb.2
 have he:=intervalIntegral.integral_add_adjacent_intervals h₁ h₂
 rw [zetaLift,Complex.add_im,cross_increment hv hr,shiftedLift]
 change _+-(∫ x in (1/2:ℝ)..2,(zetaD t x).im) - _=_
 linarith only [he]
theorem lift_shift {T t:ℝ} (ht:1<T) (hl:400≤log T) (hv:3≤t)
   (hu:t≤2*T) (hr:regularHeight t) :
   |(zetaLift t).im - shiftedLift T t| ≤
     deltaShift T t*(43*‖zetaD t (selbergSigma T t)‖+44*hadamardConstant*log t):=by
 rw [lift_difference ht hl (by linarith) hr,abs_neg]
 exact horizontal_shift ht hl hv hu hr
theorem hadamardConstant_pos:0<hadamardConstant:=by
 unfold hadamardConstant
 have:=partialConstant_pos
 have:=diskConstant_pos
 positivity
def contourAt (C T:ℝ):Prop:=
 ∀ t∈Ioc T (2*T),regularHeight t →
   ‖zetaD t (selbergSigma T t)+selbergPolynomial T t‖≤C*log t+zeroTotal T t/4 ∧
   |shiftedLift T t - argumentPolynomial T t| ≤
     C*deltaShift T t*(log t+zeroTotal T t)
theorem absorb_mass {T t C:ℝ} (ht:1<T) (hl:400≤log T) (hv:3≤t)
   (hu:t≤2*T) (hr:regularHeight t)
   (he:‖zetaD t (selbergSigma T t)+selbergPolynomial T t‖ ≤
     C*log t+zeroTotal T t/4) :
   zeroTotal T t≤4*(‖selbergPolynomial T t‖+(C+hadamardConstant)*log t) ∧
   ‖zetaD t (selbergSigma T t)‖≤2*(‖selbergPolynomial T t‖ +
     (C+hadamardConstant)*log t):=by
 have hm:=mass_bound ht hl hv hu hr
 have hn:=norm_sub_le (zetaD t (selbergSigma T t)+selbergPolynomial T t)
   (selbergPolynomial T t)
 rw [add_sub_cancel_right] at hn
 constructor
 · linarith only [hm,he,hn]
 · linarith only [hm,he,hn,mul_pos hadamardConstant_pos (log_pos (by linarith:1<t))]
def liftConstant (C:ℝ):=
 (130+5*C)*(1+C+hadamardConstant)
theorem lift_algebra {C d L P D Z E F:ℝ}
   (hc:0≤C) (hd:0<d) (hl:0≤L) (hp:0≤P)
   (hz:Z≤4*(P+(C+hadamardConstant)*L))
   (ha:D≤2*(P+(C+hadamardConstant)*L))
   (he:E≤d*(43*D+44*hadamardConstant*L))
   (hf:F≤C*d*(L+Z)) :
   E+F≤liftConstant C*d*(P+L):=by
 let M:=(1+C+hadamardConstant)*(P+L)
 have hh:=hadamardConstant_pos
 have h₁:P+(C+hadamardConstant)*L≤M:=by unfold M; nlinarith
 have h₂:hadamardConstant*L≤M:=by unfold M; nlinarith
 have h₃:L≤M:=by unfold M; nlinarith
 have hi:E≤d*(130*M):=he.trans (mul_le_mul_of_nonneg_left (by linarith) hd.le)
 have hj:F≤C*d*(5*M):=
   hf.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
 exact (add_le_add hi hj).trans_eq (by unfold M liftConstant; ring)
theorem lift_of_contour {C T:ℝ} (hc:0≤C) (ht:3≤T) (hl:400≤log T)
   (h:contourAt C T):liftApprox (liftConstant C) T:=by
 intro t hu hr
 have hp:1<T:=by linarith
 have hv:3≤t:=ht.trans hu.1.le
 obtain ⟨he,hf⟩:=h t hu hr
 obtain ⟨hz,ha⟩:=absorb_mass hp hl hv hu.2 hr he
 exact (abs_sub_le _ (shiftedLift T t) _).trans
   (lift_algebra hc (delta_pos hp t) (log_nonneg (by linarith)) (norm_nonneg _)
     hz ha (lift_shift hp hl hv hu.2 hr) hf)
theorem eventual_lift {C:ℝ} (hc:0≤C) (h:∀ᶠ T in atTop,contourAt C T) :
   ∀ᶠ T in atTop,liftApprox (liftConstant C) T:=by
 filter_upwards [eventually_ge_atTop 3,tendsto_log_atTop.eventually_ge_atTop 400,h]
   with T ht hl he using lift_of_contour hc ht hl he
def selbergKernel (L:ℝ) (w:ℂ):=
 (Complex.exp (2*L*w) - Complex.exp (L*w))/(w^2*L)
theorem kernel_inside {L d:ℝ} (hl:0<L) (hd:4≤L*d)
   {w:ℂ} (hw:w.re≤-d/2) :
   ‖selbergKernel L w‖≤d/‖w‖^2/4:=by
 have hp:0<d:=pos_of_mul_pos_right (by linarith:0<L*d) hl.le
 have hn:w≠0:=by intro h; rw [h,Complex.zero_re] at hw; linarith
 have hu:0<‖w‖:=norm_pos_iff.mpr hn
 have he:exp (L*w.re)≤1/2:=by
   have h:2≤exp (-(L*w.re)):=by
     linarith [Real.add_one_le_exp (-(L*w.re)),mul_le_mul_of_nonneg_left hw hl.le]
   rw [exp_neg,inv_eq_one_div,le_div_iff₀ (exp_pos _)] at h
   linarith
 have he':exp (2*L*w.re)≤1/2:=(exp_le_exp.mpr (by nlinarith)).trans he
 rw [selbergKernel,norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl]
 refine (div_le_div_of_nonneg_right (norm_sub_le _ _) (by positivity)).trans ?_
 rw [Complex.norm_exp,Complex.norm_exp]
 have he₁:(2*(L:ℂ)*w).re=2*L*w.re:=by simp [Complex.mul_re]
 rw [he₁,Complex.re_ofReal_mul]
 field_simp
 linarith
theorem kernel_window {T t:ℝ} (ht:1<T) {z:ℂ} (hz:z∈zerosTo T)
   (hw:t∈window T z) :
   ‖selbergKernel (log (selbergX T)) (z-gridPoint (selbergSigma T t) t)‖ ≤
     deltaShift T t/sqGap (deltaShift T t) (z.re-1/2) (t-z.im)/4:=by
 have hl:=log_pos ht
 have ha:4≤log (selbergX T)*deltaShift T t:=by
   rw [selbergX_log T ht,deltaShift,selbergSigma,add_sub_cancel_left]
   field_simp
   linarith [shift_lower T t]
 have hb:(z-gridPoint (selbergSigma T t) t).re≤-deltaShift T t/2:=by
   have hh:=shift_window hz hw
   rw [distanceFromLine] at hh
   have he:2*|z.re-1/2|≤deltaShift T t:=by
     rw [deltaShift,selbergSigma,add_sub_cancel_left,le_div_iff₀ hl,mul_assoc]
     exact hh
   simp only [gridPoint,Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,
     Complex.ofReal_im]
   unfold deltaShift at *
   linarith [le_abs_self (z.re-1/2)]
 refine (kernel_inside (log_pos (selbergX_gt ht)) ha hb).trans_eq ?_
 rw [Complex.sq_norm]
 simp [Complex.normSq_apply,gridPoint,deltaShift,sqGap]
 ring_nf
theorem of_excess_contour {C B κ c:ℝ} (hc:0≤C) (hb:0≤B) (hk:0<κ)
   (hkc:3/100+κ<c)
   (he:∀ᶠ T in atTop,∀ j:ℕ,
     excessSum T (1/2+((j:ℝ)-1)/log T)≤B*T*exp (-c*((j:ℝ)-1)))
   (ha:∀ᶠ T in atTop,contourAt C T) :
   asymptoticallyNormal (fun n=> ordinate n - midpoint n) raw ∧
   asymptoticallyNormal (fun n=> Flog (ordinate n) - Flog (midpoint n)) width ∧
   asymptoticallyNormal (fun n=> ordinate n - phasePoint ((n:ℝ) - 3/2)) raw:=
 of_excess_lift hb hk hkc he (eventual_lift hc ha)
def densityScale (c T σ:ℝ):=T*exp (-c*(σ-1/2)*log T)
def dyadicExcess (B c T:ℝ):Prop:=
 ∀ σ∈Icc (1/2+1/log T) 1,
   excessSum T σ - excessSum (T/2) σ≤B*densityScale c T σ
theorem excess_mono (T:ℝ):Antitone (excessSum T):=by
 intro a b h
 exact Finset.sum_le_sum fun _ _=> mul_le_mul_of_nonneg_right
   (max_le_max le_rfl (sub_le_sub_left h _)) (Nat.cast_nonneg _)
theorem excess_change {a b:ℝ} (hab:a≤b) (T:ℝ) :
   excessSum T a≤excessSum T b+(b-a)*zeroCount (3*T):=by
 rw [count_sum,Nat.cast_sum]
 unfold excessSum zerosTo
 rw [Finset.mul_sum,←Finset.sum_add_distrib]
 refine Finset.sum_le_sum fun z _=> ?_
 rw [←add_mul]
 apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
 exact max_le (by linarith [le_max_left (0:ℝ) (z.re-b)])
   (by linarith [le_max_right (0:ℝ) (z.re-b)])
theorem excess_vanish {σ:ℝ} (hσ:1≤σ) (T:ℝ):excessSum T σ=0:=by
 refine Finset.sum_eq_zero fun z hz=> ?_
 rw [zerosTo,Set.Finite.mem_toFinset] at hz
 rw [max_eq_left (by linarith [hz.2.2.1]:z.re-σ≤0),zero_mul]
theorem excess_count_bound {σ:ℝ} (hσ:0≤σ) (T:ℝ) :
   excessSum T σ≤zeroCount (3*T):=by
 rw [count_sum,Nat.cast_sum]
 refine Finset.sum_le_sum fun z hz=> ?_
 rw [zerosTo,Set.Finite.mem_toFinset] at hz
 exact mul_le_of_le_one_left (Nat.cast_nonneg _)
   (max_le zero_le_one (by linarith [hz.2.2.1]))
theorem scale_half {T c σ:ℝ} (ht:0<T) (hc:0≤c) (hc':c≤1)
   (hσ:σ∈Icc (1/2:ℝ) 1) :
   densityScale c (T/2) σ≤3/4*densityScale c T σ:=by
 have he:exp (c*(σ-1/2)*log 2)≤3/2:=by
   have hb:c*(σ-1/2)≤1/2:=by nlinarith [hσ.1,hσ.2]
   have hi:=mul_le_mul_of_nonneg_right hb (log_pos (by norm_num:(1:ℝ)<2)).le
   have hh:exp (c*(σ-1/2)*log 2)^2≤2:=by
     rw [sq,←exp_add,←Real.le_log_iff_exp_le (by norm_num)]
     linarith
   nlinarith
 rw [densityScale,densityScale,log_div ht.ne' (by norm_num),
   show -c*(σ-1/2)*(log T-log 2)=-c*(σ-1/2)*log T+c*(σ-1/2)*log 2 by ring,exp_add]
 linarith only [mul_le_mul_of_nonneg_left he
   (show 0≤T*exp (-c*(σ-1/2)*log T) by positivity)]
theorem scale_one {T c σ:ℝ} (ht:1≤T) (hc:0≤c) (hc':c≤1)
   (hσ:σ∈Icc (1/2:ℝ) 1):1≤densityScale c T σ:=by
 have hb:c*(σ-1/2)≤1:=by nlinarith [hσ.1,hσ.2]
 unfold densityScale
 rw [←exp_zero,←Real.le_log_iff_exp_le (by positivity)]
 rw [log_mul (by linarith) (exp_pos _).ne',log_exp,exp_zero]
 linarith [mul_le_mul_of_nonneg_right hb (log_nonneg ht)]
theorem countConstant_nn:0≤countConstant:=
 add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) diskConstant_pos.le)
def adjustedDensity (B c:ℝ):=B+countConstant*exp c
theorem extend_dyad {B c T:ℝ} (ht:3≤T) (hl:2≤log T)
   (hb:0≤B) (hc:0≤c) (hd:dyadicExcess B c T)
   {σ:ℝ} (hσ:σ∈Icc (1/2:ℝ) 1) :
   excessSum T σ - excessSum (T/2) σ≤adjustedDensity B c*densityScale c T σ:=by
 have hp:0<T:=by linarith
 have hlog:0<log T:=by linarith
 have hn:=countConstant_nn
 have hs:0≤densityScale c T σ:=by unfold densityScale; positivity
 unfold adjustedDensity
 rw [add_mul]
 let a:=1/2+1/log T
 rcases le_total a σ with h | h
 · exact (hd σ ⟨h,hσ.2⟩).trans (le_add_of_nonneg_right (by positivity))
 have ha:a≤1:=by
   have he:1/log T≤1/2:=(div_le_iff₀ hlog).mpr (by linarith)
   unfold a
   linarith
 have he:densityScale c T a≤densityScale c T σ:=by
   unfold densityScale
   exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
     (mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr hc)) hlog.le)) hp.le
 have hi:T≤exp c*densityScale c T σ:=by
   refine le_trans ?_ (mul_le_mul_of_nonneg_left he (exp_pos _).le)
   rw [densityScale,mul_left_comm,←exp_add,show c+-c*(a-1/2)*log T=0 by
     unfold a
     rw [add_sub_cancel_left,mul_assoc (-c),div_mul_cancel₀ _ hlog.ne']
     ring,exp_zero,mul_one]
 have hh:(a-σ)*zeroCount (3*T)≤countConstant*T:=by
   have h₁:a-σ≤1/log T:=by unfold a; linarith [hσ.1]
   exact (mul_le_mul h₁ (count_triple ht (by linarith)) (Nat.cast_nonneg _) (by positivity)).trans_eq
     (by field_simp)
 linarith only [excess_change h T,excess_mono (T/2) h,hd a ⟨le_rfl,ha⟩,hh,
   mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left he hb]
theorem below_half {B c T:ℝ} (ht:3≤T) (hl:1≤log T) (hb:0≤B)
   (hc:0≤c) (he:excessSum T (1/2)≤B*T) :
   excessSum T (1/2+(-1)/log T)≤(B+countConstant)*T*exp c:=by
 have hp:0<log T:=by linarith
 have ha:1/2+(-1)/log T≤1/2:=by
   rw [neg_div]
   linarith [one_div_pos.mpr hp]
 have hh:=excess_change ha T
 rw [show 1/2 - (1/2+(-1)/log T)=1/log T by ring] at hh
 have hi:(1/log T)*zeroCount (3*T)≤countConstant*T:=
   (mul_le_mul_of_nonneg_left (count_triple ht hl) (by positivity:0≤1/log T)).trans_eq
     (by field_simp)
 have hn:=countConstant_nn
 have hT:0<T:=by linarith
 exact le_trans (by linarith:excessSum T (1/2+(-1)/log T)≤(B+countConstant)*T)
   (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr hc))
theorem band_excess {T:ℝ} (ht:0≤T) (σ:ℝ) :
   excessSum T σ - excessSum (T/2) σ =
   ∑ z∈stripBand (3*T/2) (3*T),
     max 0 (z.re-σ)*(analyticOrderNatAt riemannZeta z:ℝ):=by
 classical
 have hs:(strip_finite (3*T/2)).toFinset ⊆ (strip_finite (3*T)).toFinset:=by
   simpa using strip_mono (by linarith:3*T/2≤3*T)
 unfold excessSum zerosTo stripBand
 rw [Finset.sum_sdiff_eq_sub hs]
 congr 1
 have he:(strip_finite (3*(T/2))).toFinset=(strip_finite (3*T/2)).toFinset:=by
   ext z
   simp only [Set.Finite.mem_toFinset,mul_div_assoc]
 rw [he]
theorem dyadic_of_band {B c T:ℝ} (ht:0≤T)
   (h:∀ σ∈Icc (1/2+1/log T) 1,
     (∑ z∈stripBand (3*T/2) (3*T),
       max 0 (z.re-σ)*(analyticOrderNatAt riemannZeta z:ℝ)) ≤
       B*T*exp (-c*(σ-1/2)*log T)):dyadicExcess B c T:=by
 intro σ hσ
 rw [band_excess ht,densityScale,←mul_assoc]
 exact h σ hσ
theorem density_prefix {B c:ℝ} (hb:0≤B) (hc:0≤c) (hc':c≤1)
   (h:∀ᶠ T in atTop,dyadicExcess B c T) :
   ∃ A:ℝ,0≤A∧∀ T:ℝ,1≤T→∀ σ∈Icc (1/2:ℝ) 1,
     excessSum T σ≤A*densityScale c T σ:=by
 obtain ⟨R,hR⟩:=eventually_atTop.1 (h.and ((eventually_ge_atTop 3).and
   (tendsto_log_atTop.eventually_ge_atTop 2)))
 let A:=(zeroCount (3*R):ℝ)+4*adjustedDensity B c
 have ha:0≤adjustedDensity B c:=by
   have:=countConstant_nn
   unfold adjustedDensity
   positivity
 have hn:0≤A:=by unfold A; positivity
 refine ⟨A,hn,?_⟩
 intro T ht σ hσ
 obtain ⟨n,hn'⟩:=exists_nat_gt T
 induction n generalizing T with
 | zero=> norm_num at hn'; linarith
 | succ n ih=>
   rcases le_total T R with he | he
   · have hm:(zeroCount (3*T):ℝ)≤zeroCount (3*R):=
       Nat.cast_le.mpr (count_mono (by linarith))
     exact (excess_count_bound (by linarith [hσ.1]:0≤σ) T).trans (hm.trans
       ((le_add_of_nonneg_right (by positivity:0≤4*adjustedDensity B c)).trans
         (le_mul_of_one_le_right hn (scale_one ht hc hc' hσ))))
   obtain ⟨hd,h₁,h₂⟩:=hR T he
   push_cast at hn'
   have hi:=ih (T/2) (by linarith) (by linarith)
   have hh:=extend_dyad h₁ h₂ hb hc hd hσ
   have hs:=mul_le_mul_of_nonneg_left (scale_half (by linarith:0<T) hc hc' hσ) hn
   have hp:0≤densityScale c T σ:=by
     have:0<T:=by linarith
     unfold densityScale
     positivity
   have h₃:adjustedDensity B c≤A/4:=by
     unfold A
     linarith [Nat.cast_nonneg (α:=ℝ) (zeroCount (3*R))]
   linarith only [hi,hh,hs,mul_le_mul_of_nonneg_right h₃ hp]
theorem density_scaled {A c T:ℝ} (ht:3≤T) (hl:1≤log T)
   (ha:0≤A) (hc:0≤c)
   (h:∀ σ∈Icc (1/2:ℝ) 1,excessSum T σ≤A*densityScale c T σ) (j:ℕ) :
   excessSum T (1/2+((j:ℝ)-1)/log T) ≤
     (A+countConstant)*T*exp (-c*((j:ℝ)-1)):=by
 have hn:=countConstant_nn
 have hp:0<T:=by linarith
 have hlog:0<log T:=by linarith
 by_cases hj:j=0
 · have he:=h (1/2) ⟨le_rfl,by norm_num⟩
   simp only [densityScale,sub_self,mul_zero,zero_mul,exp_zero,mul_one] at he
   simpa [hj] using below_half ht hl ha hc he
 have hj':1≤(j:ℝ):=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
 let σ:=1/2+((j:ℝ)-1)/log T
 have hσ:1/2≤σ:=le_add_of_nonneg_right (div_nonneg (by linarith) hlog.le)
 rcases le_total 1 σ with he | he
 · rw [excess_vanish he]
   positivity
 refine (h σ ⟨hσ,he⟩).trans ?_
 rw [densityScale,show σ - 1/2=((j:ℝ)-1)/log T by unfold σ; ring,
   mul_assoc (-c),div_mul_cancel₀ _ hlog.ne',←mul_assoc]
 gcongr
 exact le_add_of_nonneg_right hn
theorem excess_of_dyadic {B c:ℝ} (hb:0≤B) (hc:0≤c) (hc':c≤1)
   (h:∀ᶠ T in atTop,dyadicExcess B c T) :
   ∃ A:ℝ,0≤A∧∀ᶠ T in atTop,∀ j:ℕ,
     excessSum T (1/2+((j:ℝ)-1)/log T)≤A*T*exp (-c*((j:ℝ)-1)):=by
 obtain ⟨A,hA,he⟩:=density_prefix hb hc hc' h
 refine ⟨A+countConstant,add_nonneg hA countConstant_nn,?_⟩
 filter_upwards [eventually_ge_atTop 3,tendsto_log_atTop.eventually_ge_atTop 1] with T ht hl
 exact density_scaled ht hl hA hc (he T (by linarith))
theorem of_dyadic_lift {A B c:ℝ} (hb:0≤B) (hc:3/100<c) (hc':c≤1)
   (hd:∀ᶠ T in atTop,dyadicExcess B c T) (ha:∀ᶠ T in atTop,liftApprox A T) :
   asymptoticallyNormal (fun n=> ordinate n - midpoint n) raw ∧
   asymptoticallyNormal (fun n=> Flog (ordinate n) - Flog (midpoint n)) width ∧
   asymptoticallyNormal (fun n=> ordinate n - phasePoint ((n:ℝ) - 3/2)) raw:=by
 obtain ⟨D,hD,he⟩:=excess_of_dyadic hb (by linarith) hc' hd
 exact of_excess_lift (κ:=(c-3/100)/2) hD (by linarith) (by linarith) he ha
theorem of_dyadic_contour {C B c:ℝ} (hC:0≤C) (hb:0≤B)
   (hc:3/100<c) (hc':c≤1)
   (hd:∀ᶠ T in atTop,dyadicExcess B c T) (ha:∀ᶠ T in atTop,contourAt C T) :
   asymptoticallyNormal (fun n=> ordinate n - midpoint n) raw ∧
   asymptoticallyNormal (fun n=> Flog (ordinate n) - Flog (midpoint n)) width ∧
   asymptoticallyNormal (fun n=> ordinate n - phasePoint ((n:ℝ) - 3/2)) raw:=
 of_dyadic_lift hb hc hc' hd (eventual_lift hC ha)
def cubicKernel (L:ℝ) (w:ℂ):=
 4*(Complex.exp (2*L*w) - 2*Complex.exp (3/2*L*w)+Complex.exp (L*w)) /
   (w^3*(L:ℂ)^2)
def cubicBound (u:ℝ):=4*(exp (2*u)+2*exp (3/2*u)+exp u)
theorem cubic_norm {L:ℝ} (w:ℂ) :
   ‖cubicKernel L w‖≤cubicBound (L*w.re)/(‖w‖^3*L^2):=by
 rw [cubicKernel,norm_div,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,
   Real.norm_eq_abs,sq_abs,Complex.norm_ofNat]
 apply div_le_div_of_nonneg_right _ (by positivity)
 unfold cubicBound
 apply mul_le_mul_of_nonneg_left _ (by norm_num)
 refine (norm_add_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans_eq ?_)
 rw [norm_mul,Complex.norm_ofNat,Complex.norm_exp,Complex.norm_exp,Complex.norm_exp]
 norm_num [Complex.mul_re]
 ring_nf
theorem cubic_small {u:ℝ} (hu:u≤-2):cubicBound u≤2:=by
 have he:exp (-1)≤2/5:=by
   rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
   linarith [Real.exp_one_gt_d9]
 have hb (n:ℕ) {v:ℝ} (hv:v≤(n:ℝ)*(-1)):exp v≤(2/5:ℝ)^n:=by
   refine (exp_le_exp.mpr hv).trans ?_
   rw [exp_nat_mul]
   exact pow_le_pow_left₀ (exp_pos _).le he n
 unfold cubicBound
 linarith [hb 4 (v:=2*u) (by norm_num; linarith),hb 3 (v:=3/2*u) (by norm_num; linarith),
   hb 2 (v:=u) (by norm_num; linarith)]
theorem cubic_large {u v:ℝ} (hu:u≤v-4) (hv:0≤v) :
   cubicBound u≤exp (3*v):=by
 have he:16≤exp 4:=by
   have h:=pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 4
   rw [←exp_nat_mul] at h
   norm_num at h
   exact h
 have hb (x:ℝ) (hx:x+4≤3*v):exp x*16≤exp (3*v):=
   (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans
     (by rw [←exp_add]; exact exp_le_exp.mpr hx)
 unfold cubicBound
 linarith [hb (2*u) (by linarith),hb (3/2*u) (by linarith),hb u (by linarith)]
theorem cubic_absorb {L d:ℝ} {w:ℂ} (hl:0<L) (hd:4≤L*d)
   (hw:w≠0) (he:cubicBound (L*w.re)≤L*‖w‖) :
   ‖cubicKernel L w‖≤d/‖w‖^2/4:=by
 have hn:=norm_pos_iff.mpr hw
 refine (cubic_norm w).trans ((div_le_div_of_nonneg_right he (by positivity)).trans ?_)
 field_simp
 linarith
theorem cubic_inside {L d:ℝ} {w:ℂ} (hl:0<L) (hd:4≤L*d)
   (hw:w.re≤-d/2):‖cubicKernel L w‖≤d/‖w‖^2/4:=by
 have hp:0<d:=pos_of_mul_pos_right (by linarith:0<L*d) hl.le
 have hn:w≠0:=by intro h; rw [h,Complex.zero_re] at hw; linarith
 have hi:L*w.re≤-2:=by nlinarith
 refine cubic_absorb hl hd hn ((cubic_small hi).trans ?_)
 have he:=(abs_le.mp (Complex.abs_re_le_norm w)).1
 nlinarith
theorem cubic_outside {L d v:ℝ} {w:ℂ} (hl:0<L) (hd:4≤L*d)
   (hv:0≤v) (hw:w.re≤v-d) (hi:exp (3*(L*v))≤L*|w.im|) :
   ‖cubicKernel L w‖≤d/‖w‖^2/4:=by
 have hn:w≠0:=by
   intro h
   simp [h] at hi
   exact (exp_pos _).not_ge hi
 refine cubic_absorb hl hd hn ?_
 exact (cubic_large (by nlinarith:L*w.re≤L*v-4) (by positivity)).trans
   (hi.trans (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm w) hl.le))
theorem cubic_zero {T t:ℝ} (ht:1<T) {z:ℂ} (hz:z∈zerosTo T) :
   ‖cubicKernel (log (selbergX T)) (z-gridPoint (selbergSigma T t) t)‖ ≤
     deltaShift T t/sqGap (deltaShift T t) (z.re-1/2) (t-z.im)/4:=by
 let L:=log (selbergX T)
 let w:=z-gridPoint (selbergSigma T t) t
 have hl:0<L:=log_pos (selbergX_gt ht)
 have hd:4≤L*deltaShift T t:=by
   have hp:=log_pos ht
   unfold L
   rw [selbergX_log T ht,deltaShift,selbergSigma,add_sub_cancel_left]
   field_simp
   linarith [shift_lower T t]
 have hr:w.re=z.re - 1/2 - deltaShift T t:=by
   simp [w,gridPoint,deltaShift]
 have hi:w.im=z.im - t:=by simp [w,gridPoint]
 have he:sqGap (deltaShift T t) (z.re-1/2) (t-z.im)=‖w‖^2:=by
   rw [Complex.sq_norm,Complex.normSq_apply,hr,hi,sqGap]
   ring
 rw [he]
 by_cases hw:t∈window T z
 · apply cubic_inside hl hd
   have hb:2*|z.re-1/2|≤deltaShift T t:=by
     rw [deltaShift,selbergSigma,add_sub_cancel_left,le_div_iff₀ (log_pos ht),mul_assoc]
     exact shift_window hz hw
   change w.re≤_
   linarith [le_abs_self (z.re-1/2)]
 apply cubic_outside hl hd (abs_nonneg (z.re-1/2))
 · change w.re≤_
   linarith [le_abs_self (z.re-1/2)]
 change exp (3*(L*|z.re-1/2|))≤L*|w.im|
 rw [hi,abs_sub_comm z.im t,←div_le_iff₀' hl]
 have hg:=not_le.mp (mt (window_iff ht z t).mpr hw)
 unfold L selbergX
 rw [show 3*(log (T^(1/(100:ℝ)))*|z.re-1/2|) =
     log (T^(1/(100:ℝ)))*(3*|z.re-1/2|) by ring,
   ← Real.rpow_def_of_pos (show 0<T^(1/(100:ℝ)) from zero_lt_one.trans (selbergX_gt ht))]
 exact hg.le
theorem cubic_sum {T t:ℝ} (ht:1<T) (hu:t≤2*T) :
   ‖∑ z∈localZeros t,(zetaMultiplicity z:ℂ) *
     cubicKernel (log (selbergX T)) (z-gridPoint (selbergSigma T t) t)‖≤zeroTotal T t/4:=by
 refine (norm_sum_le _ _).trans ?_
 rw [zeroTotal,Finset.sum_div]
 refine Finset.sum_le_sum fun z hz=> ?_
 rw [norm_mul,Complex.norm_natCast,zeroMass,mul_div_assoc]
 exact mul_le_mul_of_nonneg_left (cubic_zero ht (local_subset ht hu hz)) (Nat.cast_nonneg _)
def cubicTaper (u:ℝ):ℝ:=
 if u≤1 then 1 else if u≤3/2 then 1-2*(u-1)^2 else if u≤2 then 2*(2-u)^2 else 0
theorem cubic_taper_bounds (u:ℝ):0≤cubicTaper u∧cubicTaper u≤1:=by
 unfold cubicTaper
 split_ifs <;> constructor <;> nlinarith
theorem cubic_taper_formula (u:ℝ) :
   cubicTaper u=2*((max 0 (2-u))^2 - 2*(max 0 (3/2-u))^2+(max 0 (1-u))^2):=by
 unfold cubicTaper
 split_ifs <;> simp only [max_def] <;> split_ifs <;> linarith
def cubicLambda (T:ℝ) (n:ℕ):=
 ArithmeticFunction.vonMangoldt n*cubicTaper (log n/log (selbergX T))
def cubicNormalized (T:ℝ) (n:ℕ):=cubicLambda T n/log T
def cubicArgument (T:ℝ) (n:ℕ):=cubicLambda T n/log n
theorem cubic_lambda_bounds (T:ℝ) (n:ℕ) :
   0≤cubicLambda T n∧cubicLambda T n≤ArithmeticFunction.vonMangoldt n:=
 ⟨mul_nonneg (by positivity) (cubic_taper_bounds _).1,
   mul_le_of_le_one_right (by positivity) (cubic_taper_bounds _).2⟩
theorem cubic_control {T:ℝ} (ht:1<T) :
   controlled (selbergN T) (log T) (cubicNormalized T):=by
 intro n _
 exact ⟨div_nonneg (cubic_lambda_bounds T n).1 (log_pos ht).le,
   div_le_div_of_nonneg_right (cubic_lambda_bounds T n).2 (log_pos ht).le⟩
theorem cubic_low {T:ℝ} (ht:1<T) {n:ℕ} (hn:n∈terms (selbergN T))
   (h:(n:ℝ)≤ selbergX T):cubicArgument T n=argumentWeight T n:=by
 have hp:0<(n:ℝ):=by exact_mod_cast terms_pos hn
 have he:=(div_le_one (log_pos (selbergX_gt ht))).mpr (log_le_log hp h)
 simp [cubicArgument,cubicLambda,cubicTaper,he,argumentWeight,weightedLambda,smoothing,h]
def highWeight (T:ℝ) (a:ℕ→ℝ) (n:ℕ):=
 if (n:ℝ)≤ selbergX T then 0 else a n/100
theorem high_control {T:ℝ} (ht:1<T) {a:ℕ→ℝ}
   (ha:∀ n,0≤a n∧a n≤ArithmeticFunction.vonMangoldt n) :
   controlled (selbergN T) (log T) (highWeight T (fun n=> a n/log n)):=by
 intro n hn
 have hp:=terms_log_pos hn
 have hl:=log_pos ht
 unfold highWeight
 split
 · exact ⟨le_rfl,by positivity⟩
 rename_i h
 have hb:=log_le_log (zero_lt_one.trans (selbergX_gt ht)) (lt_of_not_ge h).le
 rw [selbergX_log T ht] at hb
 rw [div_div]
 exact ⟨div_nonneg (ha n).1 (by positivity),div_le_div₀ (by positivity) (ha n).2 hl (by linarith)⟩
def shiftedSeries (T:ℝ) (a:ℕ→ℝ) (t:ℝ):=
 horizontal (selbergN T) (log T) a (scaledShift T t) t
def cubicP (T t:ℝ):=(log T:ℂ)*shiftedSeries T (cubicNormalized T) t
def cubicQ (T t:ℝ):=(shiftedSeries T (cubicArgument T) t).im
theorem shifted_fourth {T:ℝ} (hr:momentRange (selbergN T) T)
   {a:ℕ→ℝ} (ha:controlled (selbergN T) (log T) a) :
   momentBound (fun t=> ‖shiftedSeries T a t‖) 4 396 T:=by
 obtain ⟨hi,hb⟩:=fourthMax_integral hr ha (U:=400+log T) (by linarith [log_pos hr.large])
 refine moment_majorant (shifted_meas T a).norm (fun _=> by positivity) hi hb ?_
 intro t _
 exact horizontal_max (shift_interval hr.large t).1 (shift_interval hr.large t).2 t
theorem shifted_difference {T:ℝ} (ht:1<T) (t:ℝ) :
   cubicQ T t - argumentPolynomial T t =
     100*((shiftedSeries T (highWeight T (cubicArgument T)) t).im -
       (shiftedSeries T (highWeight T (argumentWeight T)) t).im):=by
 have he:shiftedSeries T (cubicArgument T) t - shiftedSeries T (argumentWeight T) t =
     ((100:ℝ):ℂ)*(shiftedSeries T (highWeight T (cubicArgument T)) t -
       shiftedSeries T (highWeight T (argumentWeight T)) t):=by
   unfold shiftedSeries
   simp_rw [horizontal_eq,←Finset.sum_sub_distrib,Finset.mul_sum]
   refine Finset.sum_congr rfl fun n hn=> ?_
   by_cases h:(n:ℝ)≤ selbergX T
   · simp [highWeight,h,cubic_low ht hn h]
   simp only [highWeight,if_neg h,Complex.ofReal_div,Complex.ofReal_ofNat]
   ring
 rw [cubicQ,argument_eq]
 simpa only [shiftedSeries,Complex.sub_im,Complex.im_ofReal_mul] using congrArg Complex.im he
theorem cubic_tail_sq {T:ℝ} (ht:1<T) (t:ℝ) :
   (cubicQ T t - argumentPolynomial T t)^2 ≤
   10000*(‖shiftedSeries T (highWeight T (cubicArgument T)) t‖^4 +
     ‖shiftedSeries T (highWeight T (argumentWeight T)) t‖^4+2):=by
 have hi (z:ℂ):2*z.im^2≤‖z‖^4+1:=by
   have he:=pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm z) 2
   rw [sq_abs] at he
   nlinarith only [he,sq_nonneg (‖z‖^2-1)]
 rw [shifted_difference ht]
 generalize shiftedSeries T (highWeight T (cubicArgument T)) t=z
 generalize shiftedSeries T (highWeight T (argumentWeight T)) t=w
 nlinarith only [hi z,hi w,sq_nonneg (z.im+w.im)]
theorem cubic_tail_moment {T:ℝ} (hr:momentRange (selbergN T) T) :
   momentBound (fun t=> cubicQ T t - argumentPolynomial T t) 2 (10000*(396+396+2)) T:=by
 have ht:=hr.large
 have h₁:=shifted_fourth hr (high_control ht (cubic_lambda_bounds T))
 have h₂:=shifted_fourth hr (high_control ht (weighted_bounds ht))
 let μ:=volume.restrict (Ioc T (2*T))
 have hi:Integrable (fun t=> ‖shiftedSeries T (highWeight T (cubicArgument T)) t‖^4) μ:=h₁.1
 have hj:Integrable (fun t=> ‖shiftedSeries T (highWeight T (argumentWeight T)) t‖^4) μ:=h₂.1
 have hk:Integrable (fun _=> (2:ℝ)) μ:=integrableOn_const (ioc_finite _ _).ne
 have hm:Measurable (fun t=> cubicQ T t - argumentPolynomial T t):=by
   simp_rw [argument_eq]
   exact (Complex.continuous_im.measurable.comp (shifted_meas T (cubicArgument T))).sub
     (Complex.continuous_im.measurable.comp (shifted_meas T (argumentWeight T)))
 refine moment_majorant hm (fun _=> sq_nonneg _) (((hi.add hj).add hk).const_mul 10000) ?_
   (fun t _=> cubic_tail_sq ht t)
 simp only [Pi.add_apply]
 erw [integral_const_mul,integral_add (hi.add hj) hk,integral_add hi hj,
   setIntegral_const,smul_eq_mul,volume_real_Ioc,max_eq_left (by linarith)]
 unfold cubicArgument argumentWeight at *
 linarith only [h₁.2,h₂.2]
def localResidues (T t:ℝ):=
 ∑ z∈localZeros t,(zetaMultiplicity z:ℂ) *
   cubicKernel (log (selbergX T)) (z-gridPoint (selbergSigma T t) t)
def cubicContourAt (C T:ℝ):Prop:=
 ∀ t∈Ioc T (2*T),regularHeight t →
   ‖zetaD t (selbergSigma T t)+cubicP T t+localResidues T t‖≤C*log t ∧
   |shiftedLift T t - cubicQ T t|≤C*deltaShift T t*(log t+zeroTotal T t)
theorem cubic_lift {T t C:ℝ} (hc:0≤C) (ht:3≤T) (hl:400≤log T)
   (h:cubicContourAt C T) (hu:t∈Ioc T (2*T)) (hr:regularHeight t) :
   |(zetaLift t).im - cubicQ T t| ≤
     liftConstant C*deltaShift T t*(‖cubicP T t‖+log t):=by
 have hp:1<T:=by linarith
 have hv:=ht.trans hu.1.le
 obtain ⟨he,hf⟩:=h t hu hr
 have hn:=norm_sub_le (zetaD t (selbergSigma T t)+cubicP T t+localResidues T t)
   (localResidues T t)
 rw [add_sub_cancel_right] at hn
 have hi:=hn.trans (add_le_add he (cubic_sum hp hu.2))
 have hm:=mass_bound hp hl hv hu.2 hr
 have hj:=norm_sub_le (zetaD t (selbergSigma T t)+cubicP T t) (cubicP T t)
 rw [add_sub_cancel_right] at hj
 refine (abs_sub_le _ (shiftedLift T t) _).trans
   (lift_algebra hc (delta_pos hp t) (log_nonneg (by linarith)) (norm_nonneg _) ?_ ?_
     (lift_shift hp hl hv hu.2 hr) hf)
 · linarith only [hm,hi,hj]
 · linarith only [hm,hi,hj,mul_pos hadamardConstant_pos (log_pos (by linarith:1<t))]
theorem cubic_sq {T t C:ℝ} (hc:0≤C) (ht:3≤T) (hl:400≤log T)
   (h:cubicContourAt C T) (hu:t∈Ioc T (2*T)) (hr:regularHeight t) :
   ((zetaLift t).im - cubicQ T t)^2≤ scaledShift T t^4 +
     (liftConstant C)^4*8*(‖shiftedSeries T (cubicNormalized T) t‖^4+16):=by
 have hp:1<T:=by linarith
 have hv:1<t:=hp.trans hu.1
 have ha:=cubic_lift hc ht hl h hu hr
 have hy:0≤log t/log T:=div_nonneg (log_pos hv).le (log_pos hp).le
 have hy':log t/log T≤2:=by
   rw [div_le_iff₀ (log_pos hp)]
   have he:=log_le_log (by linarith:0<t) hu.2
   rw [log_mul (by norm_num) (by linarith)] at he
   linarith [log_le_log (by norm_num:(0:ℝ)<2) (show 2≤T by linarith)]
 rw [cubicP,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (log_pos hp),
   deltaShift,selbergSigma,add_sub_cancel_left] at ha
 let x:=‖shiftedSeries T (cubicNormalized T) t‖
 let y:=log t/log T
 have he:|(zetaLift t).im - cubicQ T t|≤ scaledShift T t*(liftConstant C*(x+y)):=by
   refine ha.trans_eq ?_
   unfold x y
   have:=log_pos hp
   field_simp
 have hi:=square_split (show |(zetaLift t).im - cubicQ T t - 0| ≤
   scaledShift T t*(liftConstant C*(x+y)) by simpa using he)
 rw [mul_pow] at hi
 have hj:(x+y)^4≤8*(x^4+16):=by
   have hh:(x+y)^2≤2*(x^2+y^2):=by nlinarith [sq_nonneg (x-y)]
   have hh':y^4≤2^4:=pow_le_pow_left₀ hy hy' 4
   nlinarith only [pow_le_pow_left₀ (sq_nonneg _) hh 2,sq_nonneg (x^2-y^2),hh']
 change _≤_+_*(x^4+16)
 linarith only [hi,mul_le_mul_of_nonneg_left hj (show 0≤(liftConstant C)^4 by positivity)]
theorem cubic_decomp {t T K:ℝ} (he:angleOffset t=K) :
   selbergError T t^2≤4*(((zetaLift t).im - cubicQ T t)^2 +
     (cubicQ T t - argumentPolynomial T t)^2+truncation T t^2+K^2):=by
 rw [angleOffset,completedAngle,Complex.add_im,archLift_im] at he
 have hh:π*discrepancy t=(zetaLift t).im - K:=by
   rw [discrepancy]
   have:=pi_pos
   field_simp
   linarith
 have h (a b c d:ℝ):(a+b+c-d)^2≤4*(a^2+b^2+c^2+d^2):=by
   nlinarith only [sq_nonneg (a-b),sq_nonneg (c+d),sq_nonneg (a+b-c+d)]
 rw [selbergError,hh,truncation]
 convert h ((zetaLift t).im - cubicQ T t) (cubicQ T t - argumentPolynomial T t)
   (argumentPolynomial T t - primeSum (longCut T) t) K using 2
 ring
def cubicBudget (A K C κ c:ℝ):=
 4*(shiftBound C κ c 4+liftConstant A^4*8*(396+16) +
   10000*(396+396+2)+truncationBound C κ c+K^2)
theorem cubic_mean {A K C κ c T:ℝ} (hA:0≤A) (hc:0≤C)
   (hk:0<κ) (hkc:3/100+κ<c)
   (ht:3≤T) (hl:400≤log T) (hm:extraMass≤log T)
   (hd:densityAt T C c) (ha:cubicContourAt A T)
   (ho:∀ t,0<t→ regularHeight t→angleOffset t=K) :
   (∫ t in T..2*T,selbergError T t^2)≤cubicBudget A K C κ c*T:=by
 have hp:1<T:=by linarith
 have hr:=selberg_range hp hm
 let μ:=volume.restrict (Ioc T (2*T))
 have hf:=shift_moment hp hc hk hkc hd 4
 have hg:=shifted_fourth hr (cubic_control hp)
 have hi:=cubic_tail_moment hr
 have hj:=truncation_moment hr hc hk hkc hd
 have h₁:Integrable (fun t=> scaledShift T t^4) μ:=hf.1
 have h₂:Integrable (fun t=> ‖shiftedSeries T (cubicNormalized T) t‖^4) μ:=hg.1
 have h₃:Integrable (fun _=> (16:ℝ)) μ:=integrableOn_const (ioc_finite _ _).ne
 have h₄:Integrable (fun t=> (cubicQ T t - argumentPolynomial T t)^2) μ:=hi.1
 have h₅:Integrable (fun t=> truncation T t^2) μ:=hj.1
 have h₆:Integrable (fun _=> K^2) μ:=integrableOn_const (ioc_finite _ _).ne
 have h₇:=(h₂.add h₃).const_mul (liftConstant A^4*8)
 have h₈:=h₁.add h₇
 have h₉:=h₈.add h₄
 have h₁₀:=h₉.add h₅
 rw [intervalIntegral.integral_of_le (by linarith)]
 refine (integral_mono_ae (selberg_integrable hp.le) ((h₁₀.add h₆).const_mul 4) ?_).trans ?_
 · filter_upwards [ae_regularHeight T,ae_restrict_mem measurableSet_Ioc] with t h hu
   simp only [Pi.add_apply]
   refine (cubic_decomp (T:=T) (ho t (by linarith [hu.1]) h)).trans ?_
   exact mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left
     (add_le_add_left (cubic_sq hA ht hl ha hu h) _) _) _) (by norm_num)
 simp only [Pi.add_apply]
 erw [integral_const_mul,integral_add h₁₀ h₆,integral_add h₉ h₅,integral_add h₈ h₄,
   integral_add h₁ h₇,integral_const_mul,integral_add h₂ h₃]
 simp only [μ,setIntegral_const,smul_eq_mul,volume_real_Ioc,max_eq_left (by linarith:0≤2*T-T)]
 unfold cubicBudget
 linarith only [hf.2,hi.2,hj.2,mul_le_mul_of_nonneg_left hg.2
   (show 0≤liftConstant A^4*8 by positivity)]
theorem of_cubic_density {A C κ c:ℝ} (hA:0≤A) (hc:0≤C)
   (hk:0<κ) (hkc:3/100+κ<c)
   (hd:∀ᶠ T in atTop,densityAt T C c) (ha:∀ᶠ T in atTop,cubicContourAt A T) :
   asymptoticallyNormal (fun n=> ordinate n - midpoint n) raw ∧
   asymptoticallyNormal (fun n=> Flog (ordinate n) - Flog (midpoint n)) width ∧
   asymptoticallyNormal (fun n=> ordinate n - phasePoint ((n:ℝ) - 3/2)) raw:=by
 obtain ⟨u,hu,hr⟩:=exists_regular
 apply of_selberg
 apply selberg_of_bound (C:=cubicBudget A (angleOffset u) C κ c)
 filter_upwards [eventually_ge_atTop 3,tendsto_log_atTop.eventually_ge_atTop 400,
   tendsto_log_atTop.eventually_ge_atTop extraMass,hd,ha] with T ht hl hm h₁ h₂
 exact cubic_mean hA hc hk hkc ht hl hm h₁ h₂ (fun _ hv h=> offset_eq hu hv hr h)
theorem of_cubic_dyadic {A B c:ℝ} (hA:0≤A) (hb:0≤B)
   (hc:3/100<c) (hc':c≤1)
   (hd:∀ᶠ T in atTop,dyadicExcess B c T) (ha:∀ᶠ T in atTop,cubicContourAt A T) :
   asymptoticallyNormal (fun n=> ordinate n - midpoint n) raw ∧
   asymptoticallyNormal (fun n=> Flog (ordinate n) - Flog (midpoint n)) width ∧
   asymptoticallyNormal (fun n=> ordinate n - phasePoint ((n:ℝ) - 3/2)) raw:=by
 obtain ⟨D,hD,he⟩:=excess_of_dyadic hb (by linarith) hc' hd
 refine of_cubic_density (c:=c) (κ:=(c-3/100)/2) (C:=2*D*exp c)
   hA (by positivity) (by linarith) (by linarith) ?_ ha
 filter_upwards [eventually_gt_atTop 1,he] with T ht h using density_of_excess ht h
section
def edgeC (f:ℂ→ℂ) (p:ℝ→ℂ) (v:ℂ) (a b:ℝ):=
 ∫ x in a..b,f (p x)*v
def across (y x:ℝ):=(x:ℂ)+y*Complex.I
def upward (x y:ℝ):=(x:ℂ)+y*Complex.I
def boxC (f:ℂ→ℂ) (a b c d:ℝ):=
 edgeC f (across c) 1 a b - edgeC f (across d) 1 a b +
 edgeC f (upward b) Complex.I c d - edgeC f (upward a) Complex.I c d
def rim (a b c d:ℝ) (z:ℂ):=onBox a b c d z∧¬ inside a b c d z
variable {a b c d:ℝ} {f g F:ℂ→ℂ}
theorem box_zero (hf:∀ z,onBox a b c d z→AnalyticAt ℂ f z) :
   boxC f a b c d=0:=by
 have he:=Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
   ⟨a,c⟩ ⟨b,d⟩ (fun z hz=> (hf z hz).differentiableAt.differentiableWithinAt)
 simpa only [boxC,edgeC,across,upward,intervalIntegral.integral_mul_const,mul_one,
   smul_eq_mul,mul_comm Complex.I] using he
theorem across_deriv (y x:ℝ):HasDerivAt (across y) 1 x:=by
 simpa only [Complex.ofReal_one] using! (hasDerivAt_id' x).ofReal_comp.add_const ((y:ℂ)*Complex.I)
theorem upward_deriv (x y:ℝ):HasDerivAt (upward x) Complex.I y:=by
 simpa only [Complex.ofReal_one,one_mul] using! ((hasDerivAt_id' y).ofReal_comp.mul_const Complex.I).const_add (x:ℂ)
theorem across_rim {y:ℝ} (hy:y=c∨y=d) (x:ℝ) (hx:x∈uIcc a b) :
   rim a b c d (across y x):=by
 have hy':y∈uIcc c d:=hy.elim (fun h=> h ▸ left_mem_uIcc) (fun h=> h ▸ right_mem_uIcc)
 simp [rim,onBox,inside,across,hx,hy']
 grind
theorem upward_rim {x:ℝ} (hx:x=a∨x=b) (y:ℝ) (hy:y∈uIcc c d) :
   rim a b c d (upward x y):=by
 have hx':x∈uIcc a b:=hx.elim (fun h=> h ▸ left_mem_uIcc) (fun h=> h ▸ right_mem_uIcc)
 simp [rim,onBox,inside,upward,hy,hx']
 grind
theorem box_add {k:ℂ→ℂ} (h:∀ z,rim a b c d z →
   k z=f z+g z∧ContinuousAt f z∧ContinuousAt g z) :
   boxC k a b c d=boxC f a b c d+boxC g a b c d:=by
 have he {p:ℝ→ℂ} {v:ℂ} {l r:ℝ} (hp:∀ x,HasDerivAt p v x)
     (hr:∀ x∈uIcc l r,rim a b c d (p x)) :
     edgeC k p v l r=edgeC f p v l r+edgeC g p v l r:=by
   have hi (q:ℂ→ℂ) (hq:∀ z,rim a b c d z→ ContinuousAt q z) :
       IntervalIntegrable (fun x=> q (p x)*v) volume l r:=
     ContinuousOn.intervalIntegrable fun x hx=>
       (((hq _ (hr x hx)).comp (hp x).continuousAt).mul continuousAt_const).continuousWithinAt
   unfold edgeC
   rw [←intervalIntegral.integral_add (hi f fun z hz=> (h z hz).2.1)
     (hi g fun z hz=> (h z hz).2.2)]
   exact intervalIntegral.integral_congr fun x hx=> by rw [(h _ (hr x hx)).1,add_mul]
 unfold boxC
 rw [he (across_deriv c) (across_rim (.inl rfl)),he (across_deriv d) (across_rim (.inr rfl)),
   he (upward_deriv b) (upward_rim (.inr rfl)),he (upward_deriv a) (upward_rim (.inl rfl))]
 ring
theorem box_primitive (hf:∀ z,rim a b c d z→HasDerivAt F (f z) z∧ContinuousAt f z) :
   boxC f a b c d=0:=by
 have he {p:ℝ→ℂ} {v:ℂ} {l r:ℝ} (hp:∀ x,HasDerivAt p v x)
     (hr:∀ x∈uIcc l r,rim a b c d (p x)) :
     edgeC f p v l r=F (p r) - F (p l):=
   intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=F ∘ p)
     (fun x hx=> (hf _ (hr x hx)).1.comp x (hp x))
     (ContinuousOn.intervalIntegrable fun x hx=>
       ((((hf _ (hr x hx)).2.comp (hp x).continuousAt)).mul continuousAt_const).continuousWithinAt)
 unfold boxC
 rw [he (across_deriv c) (across_rim (.inl rfl)),he (across_deriv d) (across_rim (.inr rfl)),
   he (upward_deriv b) (upward_rim (.inr rfl)),he (upward_deriv a) (upward_rim (.inl rfl))]
 unfold across upward
 ring
theorem box_pole {z:ℂ} (hz:inside a b c d z) :
   boxC (poleAt z) a b c d=2*π*Complex.I:=by
 obtain ⟨ha,hb,hc,hd⟩:=hz
 have he {p:ℝ→ℂ} {v:ℂ} {l r:ℝ} (hl:l≤r) (hp:∀ x,HasDerivAt p v x)
     (hr:∀ x∈uIcc l r,rim a b c d (p x)) :
     (edgeC (poleAt z) p v l r).re=log ‖p r - z‖ - log ‖p l - z‖ ∧
     (edgeC (poleAt z) p v l r).im=∫ x in l..r,(poleAt z (p x)*v).im:=by
   have hn (x) (hx:x∈uIcc l r):p x - z≠0:=
     sub_ne_zero.mpr fun h=> (hr x hx).2 (h.symm ▸ (show inside a b c d z from ⟨ha,hb,hc,hd⟩))
   have hi:IntervalIntegrable (fun x=> poleAt z (p x)*v) volume l r:=
     ContinuousOn.intervalIntegrable fun x hx=>
       ((((hp x).continuousAt.sub continuousAt_const).inv₀ (hn x hx)).mul
         continuousAt_const).continuousWithinAt
   refine ⟨?_,(interval_im hl hi).symm⟩
   rw [edgeC,←interval_re hl hi]
   apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x=> log ‖p x - z‖)
   · intro x hx
     simpa only [div_eq_inv_mul,poleAt] using logNorm_deriv ((hp x).sub_const z) (hn x hx)
   · exact ⟨hi.1.re,hi.2.re⟩
 have h₁:=he (ha.trans hb).le (across_deriv c) (across_rim (.inl rfl))
 have h₂:=he (ha.trans hb).le (across_deriv d) (across_rim (.inr rfl))
 have h₃:=he (hc.trans hd).le (upward_deriv b) (upward_rim (.inr rfl))
 have h₄:=he (hc.trans hd).le (upward_deriv a) (upward_rim (.inl rfl))
 apply Complex.ext
 · simp only [boxC,Complex.sub_re,Complex.add_re,h₁.1,h₂.1,h₃.1,h₄.1,Complex.mul_I_re,
     Complex.mul_im,Complex.ofReal_im,Complex.im_ofNat,across,upward]
   ring
 · simpa only [boxC,Complex.sub_im,Complex.add_im,h₁.2,h₂.2,h₃.2,h₄.2,Complex.mul_I_im,
     Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero,
     mul_one,across,upward,rectTurn] using pole_turn ha hb hc hd
theorem box_residue {z:ℂ} (hz:inside a b c d z) (m:ℂ) :
   boxC (fun w=> m/(w-z)) a b c d=2*π*Complex.I*m:=by
 simp only [boxC,edgeC,div_eq_mul_inv,mul_assoc,intervalIntegral.integral_const_mul,
   ← mul_sub,←mul_add]
 exact (congrArg (m*·) (box_pole hz)).trans (by ring)
end
def simplePart (f:ℂ→ℂ) (z m:ℂ):=
 ∃ g:ℂ→ℂ,AnalyticAt ℂ g z∧∀ᶠ w in 𝓝[≠] z,f w=m/(w-z)+g w
theorem box_poles {a b c d:ℝ} {f:ℂ→ℂ} (S:Finset ℂ) (m:ℂ→ℂ)
   (hs:∀ z∈S,inside a b c d z)
   (hf:∀ z,onBox a b c d z→z ∉ S→AnalyticAt ℂ f z)
   (hp:∀ z∈S,simplePart f z (m z)) :
   boxC f a b c d=2*π*Complex.I*∑ z∈S,m z:=by
 classical
 induction S using Finset.induction_on generalizing f with
 | empty=>
   rw [Finset.sum_empty,mul_zero]
   exact box_zero fun z hz=> hf z hz (Finset.notMem_empty _)
 | @insert z S hz ih=>
   obtain ⟨r,hr,he⟩:=hp z (Finset.mem_insert_self _ _)
   let P (w:ℂ):=(m z:ℂ)/(w-z)
   let G (w:ℂ):=if w=z then r w else f w - P w
   have hP (w) (h:w≠z):AnalyticAt ℂ P w:=
     analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr h)
   have hG (w) (h:w≠z):(fun x=> f x - P x)=ᶠ[𝓝 w] G:=by
     filter_upwards [eventually_ne_nhds h] with x hx
     simp [G,hx]
   have hI:=hs z (Finset.mem_insert_self _ _)
   have hturn:boxC f a b c d=boxC P a b c d+boxC G a b c d:=by
     apply box_add
     rintro w ⟨hw,hn⟩
     have hwz:w≠z:=by rintro rfl; contradiction
     have hfm:=hf w hw (fun h=> hn (hs w h))
     exact ⟨by simp [G,hwz],(hP w hwz).continuousAt,
       ((hfm.sub (hP w hwz)).congr (hG w hwz)).continuousAt⟩
   have hr':AnalyticAt ℂ G z:=by
     apply hr.congr
     filter_upwards [eventually_nhdsWithin_iff.mp he] with x hx
     by_cases h:x=z
     · simp [G,h]
     · simp [G,h,P,hx h]
   have hg (w) (hw:onBox a b c d w) (hn:w ∉ S):AnalyticAt ℂ G w:=by
     by_cases h:w=z
     · exact h.symm ▸ hr'
     exact ((hf w hw (by simp [h,hn])).sub (hP w h)).congr (hG w h)
   have hres (w) (hw:w∈S):∃ q:ℂ→ℂ,AnalyticAt ℂ q w ∧
       ∀ᶠ x in 𝓝[≠] w,G x=(m w:ℂ)/(x-w)+q x:=by
     obtain ⟨q,hq,eq⟩:=hp w (Finset.mem_insert_of_mem hw)
     have hn:w≠z:=by rintro rfl; contradiction
     refine ⟨fun x=> q x - P x,hq.sub (hP w hn),?_⟩
     filter_upwards [eq,eventually_nhdsWithin_of_eventually_nhds (hG w hn)] with x hx heq
     rw [←heq,hx,add_sub_assoc]
   rw [hturn,ih (fun w h=> hs w (Finset.mem_insert_of_mem h)) hg hres,
     Finset.sum_insert hz,box_residue hI,mul_add]
theorem slope_analytic {g:ℂ→ℂ} {z:ℂ} (hg:AnalyticAt ℂ g z) :
   AnalyticAt ℂ (dslope g z) z:=by
 obtain ⟨s,hs,ha⟩:=hg.exists_mem_nhds_analyticOnNhd
 exact ((Complex.differentiableOn_dslope hs).mpr ha.differentiableOn).analyticAt hs
theorem simple_weight {f g:ℂ→ℂ} {z m:ℂ} (hf:simplePart f z m)
   (hg:AnalyticAt ℂ g z):simplePart (fun w=> f w*g w) z (m*g z):=by
 obtain ⟨r,hr,he⟩:=hf
 refine ⟨fun w=> m*dslope g z w+r w*g w,
   (analyticAt_const.mul (slope_analytic hg)).add (hr.mul hg),?_⟩
 filter_upwards [he,self_mem_nhdsWithin] with w hw hn
 have h:w≠z:=hn
 rw [hw,dslope_of_ne _ h,slope_def_field]
 ring
theorem cubic_analytic {s z:ℂ} {L:ℝ} (hl:0<L) (hz:z≠s) :
   AnalyticAt ℂ (fun w=> cubicKernel L (w-s)) z:=by
 have h:AnalyticAt ℂ (fun w=> w-s) z:=analyticAt_id.sub analyticAt_const
 exact (analyticAt_const.mul (((analyticAt_const.mul h).cexp.sub
   (analyticAt_const.mul (analyticAt_const.mul h).cexp)).add (analyticAt_const.mul h).cexp)).div
   ((h.pow 3).mul analyticAt_const) (mul_ne_zero (pow_ne_zero 3 (sub_ne_zero.mpr hz))
     (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hl.ne')))
theorem cubic_simple (s:ℂ) {L:ℝ} (hl:0<L) :
   simplePart (fun w=> cubicKernel L (w-s)) s 1:=by
 let f (w:ℂ):=Complex.exp (L/2*(w-s))
 have h:AnalyticAt ℂ (fun w=> w-s) s:=analyticAt_id.sub analyticAt_const
 have hf:AnalyticAt ℂ f s:=(analyticAt_const.mul h).cexp
 let g (w:ℂ):=4*Complex.exp (L*(w-s))*(dslope f s w)^2/(L:ℂ)^2
 have hg:AnalyticAt ℂ g s:=
   ((analyticAt_const.mul (analyticAt_const.mul h).cexp).mul
     ((slope_analytic hf).pow 2)).div analyticAt_const (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hl.ne'))
 have hd:deriv f s=L/2:=by
   simpa [f] using ((((hasDerivAt_id' s).sub_const s).const_mul ((L:ℂ)/2)).cexp).deriv
 have hn:(L:ℂ)≠0:=by exact_mod_cast hl.ne'
 have h₀:g s=1:=by
   simp only [g,dslope_same,hd,sub_self,mul_zero,Complex.exp_zero]
   field_simp
   ring
 refine ⟨dslope g s,slope_analytic hg,?_⟩
 filter_upwards [self_mem_nhdsWithin] with w hw
 have hw':w≠s:=hw
 have hp:=sub_ne_zero.mpr hw'
 rw [dslope_of_ne _ hw',slope_def_field,h₀]
 change cubicKernel L (w-s)=_
 rw [cubicKernel,show 2*(L:ℂ)*(w-s)=L*(w-s)+L/2*(w-s)+L/2*(w-s) by ring,
   show 3/2*(L:ℂ)*(w-s)=L*(w-s)+L/2*(w-s) by ring,
   Complex.exp_add,Complex.exp_add]
 simp only [g,dslope_of_ne _ hw',slope_def_field,f,sub_self,mul_zero,Complex.exp_zero]
 field_simp
 ring
theorem upper_strip {z:ℂ} (hi:0<z.im) (hz:riemannZeta z=0) :
   z∈riemannZetaZeros∧0<z.re∧z.re<1:=by
 have hn:z≠0:=by intro h; simp [h] at hi
 have hg:Complex.Gammaℝ z≠0:=by
   rw [Ne,Complex.Gammaℝ_eq_zero_iff]
   rintro ⟨n,rfl⟩
   simp at hi
 rw [riemannZeta_def_of_ne_zero hn,div_eq_zero_iff] at hz
 exact completed_strip (hz.resolve_right hg)
def cubicIntegrand (L:ℝ) (s w:ℂ):=logDeriv riemannZeta w*cubicKernel L (w-s)
theorem cubic_residue {L u v:ℝ} {s:ℂ} (hl:0<L) (hu:0<u)
   (h₁:regularHeight u) (h₂:regularHeight v) (hs:inside (-1) 2 u v s)
   (hn:riemannZeta s≠0) :
   boxC (cubicIntegrand L s) (-1) 2 u v=2*π*Complex.I *
     (logDeriv riemannZeta s+∑ z∈stripBand u v,
       (zetaMultiplicity z:ℂ)*cubicKernel L (z-s)):=by
 classical
 let S:=stripBand u v
 have hS:s ∉ S:=fun h=> hn (band_mem.mp h).1.1
 let m (z:ℂ):=if z=s then logDeriv riemannZeta s else
   (zetaMultiplicity z:ℂ)*cubicKernel L (z-s)
 have he:∑ z∈insert s S,m z=logDeriv riemannZeta s +
     ∑ z∈S,(zetaMultiplicity z:ℂ)*cubicKernel L (z-s):=by
   rw [Finset.sum_insert hS,show m s=logDeriv riemannZeta s by simp [m]]
   congr 1
   exact Finset.sum_congr rfl fun z hz=> if_neg (by rintro rfl; contradiction)
 have hi:=hu.trans hs.2.2.1
 have ha (z:ℂ) (hz:0<z.im):AnalyticAt ℂ riemannZeta z:=
   analyticOn_riemannZeta z (by intro h; change z=1 at h; simp [h] at hz)
 rw [←he]
 apply box_poles
 · intro z hz
   rcases Finset.mem_insert.mp hz with rfl | h
   · exact hs
   obtain ⟨h,h'⟩:=band_mem.mp h
   exact ⟨by linarith [h.2.1],by linarith [h.2.2.1],h',lt_of_le_of_ne h.2.2.2.2 (h₂ z h)⟩
 · intro z hz h
   rw [Finset.mem_insert,not_or] at h
   have huv:=hs.2.2.1.trans hs.2.2.2
   have hy:z.im∈Icc u v:=by simpa [uIcc_of_le huv.le] using hz.2
   have hpos:=hu.trans_le hy.1
   have hne:riemannZeta z≠0:=by
     intro e
     obtain ⟨h₃,h₄,h₅⟩:=upper_strip hpos e
     exact h.2 (band_mem.mpr ⟨⟨h₃,h₄,h₅,hpos,hy.2⟩,lt_of_le_of_ne hy.1
       (fun eq=> h₁ z ⟨h₃,h₄,h₅,hpos,eq.ge⟩ eq.symm)⟩)
   exact ((ha z hpos).deriv.div (ha z hpos) hne).mul (cubic_analytic hl h.1)
 · intro z hz
   rcases Finset.mem_insert.mp hz with rfl | h
   · have hd:AnalyticAt ℂ (logDeriv riemannZeta) z:=(ha z hi).deriv.div (ha z hi) hn
     unfold cubicIntegrand
     simpa only [m,if_pos rfl,mul_one,mul_comm] using
       simple_weight (cubic_simple z hl) hd
   have hne:z≠s:=by rintro rfl; contradiction
   have hz':=(band_mem.mp h).1
   rw [show m z=_ from if_neg hne]
   exact simple_weight (local_logDeriv (ha z hz'.2.2.2.1) (zeta_order_finite hz'.1))
     (cubic_analytic hl hne)
def expCube (r:ℝ) (w:ℂ):=Complex.exp (r*w)/w^3
def highPoles (r:ℝ) (w:ℂ):=1/w^3+r/w^2
theorem high_analytic (r:ℝ) {w:ℂ} (hw:w≠0):AnalyticAt ℂ (highPoles r) w:=
 (analyticAt_const.div (analyticAt_id.pow 3) (pow_ne_zero 3 hw)).add
   (analyticAt_const.div (analyticAt_id.pow 2) (pow_ne_zero 2 hw))
theorem high_deriv (r:ℝ) {w:ℂ} (hw:w≠0) :
   HasDerivAt (fun z:ℂ=> -(1/2)/z^2 - r/z) (highPoles r w) w:=by
 convert! ((hasDerivAt_const w (-(1/2:ℂ))).div ((hasDerivAt_id' w).pow 2)
   (pow_ne_zero 2 hw)).sub ((hasDerivAt_const w (r:ℂ)).div (hasDerivAt_id' w) hw) using 1
 simp only [highPoles]
 norm_num
 field_simp
 ring
def cubeRest (r:ℝ) (z:ℂ):=
 (Complex.exp (r*z) - (1+r*z+(r*z)^2/2))/z^3
theorem cube_extension (r:ℝ):∃ g:ℂ→ℂ,(∀ z,AnalyticAt ℂ g z) ∧
   ∀ z≠0,g z=cubeRest r z:=by
 have hd:DifferentiableOn ℂ (cubeRest r) (univ \ {0}):=by
   intro z hz
   have hn:z≠0:=hz.2
   apply DifferentiableAt.differentiableWithinAt
   unfold cubeRest
   fun_prop (disch:=positivity)
 have ht:Tendsto (fun z:ℂ=> (r:ℂ)*z) (𝓝[≠] 0) (𝓝 0):=by
   simpa using (tendsto_const_nhds (x:=(r:ℂ))).mul
     (show Tendsto (fun z:ℂ=> z) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds)
 have he:=(Complex.exp_sub_sum_range_succ_isLittleO_pow 2).comp_tendsto ht
 have hb:=((Asymptotics.isBigO_refl (fun z:ℂ=> z^2) (𝓝[≠] 0)).const_mul_left
   ((r:ℂ)^2))
 simp only [Function.comp_def,mul_pow] at he
 have hh:=(he.trans_isBigO hb).mul_isBigO
   (Asymptotics.isBigO_refl (fun z:ℂ=> (z^3)⁻¹) (𝓝[≠] 0))
 have ho:(fun z=> cubeRest r z - cubeRest r 0)=o[𝓝[≠] (0:ℂ)] fun z=> (z-0)⁻¹:=by
   apply hh.congr'
   · filter_upwards with z
     norm_num [cubeRest,Finset.sum_range_succ,Nat.factorial,div_eq_mul_inv]
     left
     ring
   filter_upwards [self_mem_nhdsWithin] with z hz
   have hn:z≠0:=hz
   rw [sub_zero]
   field_simp
 have ha:=Complex.differentiableOn_update_limUnder_of_isLittleO Filter.univ_mem hd ho
 exact ⟨_,fun _=> ha.analyticAt Filter.univ_mem,fun _ hz=> Function.update_of_ne hz _ _⟩
theorem expCube_box {a b c d:ℝ} (hz:inside a b c d 0) (r:ℝ) :
   boxC (expCube r) a b c d=2*π*Complex.I*(r^2/2:ℂ):=by
 obtain ⟨g,hg,he⟩:=cube_extension r
 let p:=fun w:ℂ=> ((r:ℂ)^2/2)/(w-0)
 have hn (z) (h:rim a b c d z):z≠0:=by rintro rfl; exact h.2 hz
 have hp (z:ℂ) (h:z≠0):AnalyticAt ℂ p z:=
   analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr h)
 have hs:boxC (fun z=> p z+highPoles r z) a b c d =
     boxC p a b c d+boxC (highPoles r) a b c d:=
   box_add (fun z h=> ⟨rfl,(hp z (hn z h)).continuousAt,(high_analytic r (hn z h)).continuousAt⟩)
 have hq:boxC (highPoles r) a b c d=0:=
   box_primitive (fun z h=> ⟨high_deriv r (hn z h),(high_analytic r (hn z h)).continuousAt⟩)
 rw [box_add (f:=fun z=> p z+highPoles r z) (g:=g),hs,hq,box_zero (fun z _=> hg z),
   add_zero,add_zero,box_residue hz]
 intro z h
 have hne:=hn z h
 refine ⟨?_,((hp z hne).add (high_analytic r hne)).continuousAt,(hg z).continuousAt⟩
 rw [he z hne]
 unfold expCube p highPoles cubeRest
 field_simp
 ring
def closeAt (r H:ℝ):=if 0≤r then -H else H
theorem perron_box {r H c l u:ℝ} (hc:0<c) (hH:c≤H) (hl:l<0) (hu:0<u) :
   boxC (expCube r) (closeAt r H) c l u =
     2*π*Complex.I*((max 0 r:ℝ)^2/2:ℂ):=by
 unfold closeAt
 split
 · rename_i h
   rw [max_eq_right h]
   exact expCube_box ⟨by simp; linarith,hc,hl,hu⟩ r
 rename_i h
 rw [max_eq_left (le_of_not_ge h)]
 push_cast
 norm_num
 apply box_zero
 intro z hz
 have hne:z≠0:=by
   have hy:=hz.1
   rw [uIcc_comm,uIcc_of_le hH] at hy
   intro e
   simp [e] at hy
   linarith [hy.1]
 exact (analyticAt_const.mul analyticAt_id).cexp.div (analyticAt_id.pow 3) (pow_ne_zero 3 hne)
theorem expCube_norm {r c H:ℝ} {z:ℂ} (hh:0<H) (hz:H≤‖z‖)
   (hr:r*z.re≤r*c):‖expCube r z‖≤exp (r*c)/H^3:=by
 rw [expCube,norm_div,norm_pow,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
   Complex.ofReal_im,zero_mul,sub_zero]
 exact div_le_div₀ (exp_pos _).le (exp_le_exp.mpr hr) (by positivity)
   (pow_le_pow_left₀ hh.le hz 3)
theorem close_product {r c H x:ℝ} (hc:0<c) (hH:c≤H)
   (hx:x∈uIcc (closeAt r H) c):r*x≤r*c:=by
 unfold closeAt at hx
 split at hx
 · rename_i h
   rw [uIcc_of_le (by linarith)] at hx
   exact mul_le_mul_of_nonneg_left hx.2 h
 rename_i h
 rw [uIcc_comm,uIcc_of_le hH] at hx
 exact mul_le_mul_of_nonpos_left hx.1 (le_of_not_ge h)
def verticalC (f:ℂ→ℂ) (c l u:ℝ):=∫ y in l..u,f (upward c y)
theorem box_error (f:ℂ→ℂ) (a c l u:ℝ) (m:ℂ)
   (he:boxC f a c l u=m*Complex.I) :
   ‖verticalC f c l u - m‖ ≤
     ‖edgeC f (across u) 1 a c‖+‖edgeC f (across l) 1 a c‖ +
     ‖edgeC f (upward a) Complex.I l u‖:=by
 have hv:edgeC f (upward c) Complex.I l u=verticalC f c l u*Complex.I:=
   intervalIntegral.integral_mul_const _ _
 rw [boxC,hv] at he
 have hi:(verticalC f c l u - m)*Complex.I =
     edgeC f (across u) 1 a c - edgeC f (across l) 1 a c+edgeC f (upward a) Complex.I l u:=by
   linear_combination he
 have h:‖(verticalC f c l u - m)*Complex.I‖=‖verticalC f c l u - m‖:=by
   rw [norm_mul,Complex.norm_I,mul_one]
 rw [←h,hi]
 exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
theorem perron_truncated {r H c l u:ℝ} (hc:0<c) (hH:c≤H)
   (hl:l≤-H) (hu:H≤u) (hw:u-l≤8*H) :
   ‖verticalC (expCube r) c l u - (π:ℂ)*(max 0 r:ℝ)^2‖≤12*exp (r*c)/H^2:=by
 have hh:=hc.trans_le hH
 let a:=closeAt r H
 have ha:|a|=H:=by unfold a closeAt; split <;> simp [abs_of_pos hh]
 have hd:|c-a|≤2*H:=by
   exact (abs_sub _ _).trans (by rw [ha,abs_of_pos hc]; linarith)
 have hb (y:ℝ) (hy:H≤|y|) :
     ‖edgeC (expCube r) (across y) 1 a c‖≤exp (r*c)/H^3*(2*H):=by
   refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (by positivity:0≤exp (r*c)/H^3))
   apply intervalIntegral.norm_integral_le_of_norm_le_const
   intro x hx
   rw [mul_one]
   apply expCube_norm hh
   · exact le_trans (by simpa [across] using hy) (Complex.abs_im_le_norm _)
   simpa [across] using close_product hc hH (uIoc_subset_uIcc hx)
 have hv:‖edgeC (expCube r) (upward a) Complex.I l u‖≤exp (r*c)/H^3*(8*H):=by
   have hi:|u-l|≤8*H:=by rwa [abs_of_nonneg (by linarith:0≤u-l)]
   refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (by positivity:0≤exp (r*c)/H^3))
   apply intervalIntegral.norm_integral_le_of_norm_le_const
   intro y _
   rw [norm_mul,Complex.norm_I,mul_one]
   apply expCube_norm hh
   · exact le_trans (by simpa [upward] using ha.ge) (Complex.abs_re_le_norm _)
   simpa [upward,a] using close_product (r:=r) hc hH left_mem_uIcc
 refine (box_error _ a c l u _ ?_).trans ((add_le_add (add_le_add
   (hb u (hu.trans (le_abs_self _))) (hb l (by linarith [neg_le_abs l]))) hv).trans_eq ?_)
 · unfold a
   rw [perron_box hc hH (by linarith) (by linarith)]
   ring
 field_simp
 ring
def mellinColumn (L x:ℝ) (w:ℂ):=Complex.exp (-(x:ℂ)*w)*cubicKernel L w
theorem column_decomp (L x:ℝ) (w:ℂ) :
   mellinColumn L x w=4/(L:ℂ)^2 *
     (expCube (2*L-x) w - 2*expCube (3/2*L-x) w+expCube (L-x) w):=by
 unfold mellinColumn cubicKernel expCube
 push_cast
 simp only [sub_eq_neg_add,add_mul,Complex.exp_add]
 ring
theorem vertical_decomp {c:ℝ} (hc:0<c) (L x l u:ℝ) :
   verticalC (mellinColumn L x) c l u=4/(L:ℂ)^2 *
     (verticalC (expCube (2*L-x)) c l u - 2*verticalC (expCube (3/2*L-x)) c l u +
     verticalC (expCube (L-x)) c l u):=by
 have hi (r:ℝ):IntervalIntegrable (fun y=> expCube r (upward c y)) volume l u:=by
   have hn (y:ℝ):upward c y≠0:=by
     intro he
     have h:=congrArg Complex.re he
     simp [upward] at h
     exact hc.ne' h
   apply Continuous.intervalIntegrable
   unfold expCube
   apply Continuous.div
   · unfold upward; fun_prop
   · unfold upward; fun_prop
   exact fun y=> pow_ne_zero _ (hn y)
 have h₂:=(hi (3/2*L-x)).const_mul (2:ℂ)
 simp only [verticalC,column_decomp]
 rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
   ((hi _).sub h₂) (hi _),intervalIntegral.integral_sub (hi _) h₂,
   intervalIntegral.integral_const_mul]
def quadMain (r:ℝ):=(π:ℂ)*(max 0 r:ℝ)^2
theorem max_scale {L:ℝ} (hl:0<L) (x a:ℝ) :
   max 0 (a*L-x)=max 0 (a-x/L)*L:=by
 rw [max_mul_of_nonneg _ _ hl.le,zero_mul,sub_mul,div_mul_cancel₀ _ hl.ne']
theorem column_value {L:ℝ} (hl:0<L) (x:ℝ) :
   4/(L:ℂ)^2*(quadMain (2*L-x) - 2*quadMain (3/2*L-x)+quadMain (L-x)) =
     2*π*cubicTaper (x/L):=by
 unfold quadMain
 rw [cubic_taper_formula,max_scale hl x 2,max_scale hl x (3/2),
   show max 0 (L-x)=max 0 (1-x/L)*L by simpa using max_scale hl x 1]
 simp only [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_add,
   Complex.ofReal_sub,Complex.ofReal_pow]
 have hn:(L:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hl.ne'
 field_simp
 ring
theorem column_norm {L B:ℝ} (hl:0<L) {a b d:ℂ}
   (ha:‖a‖≤B) (hb:‖b‖≤B) (hd:‖d‖≤B) :
   ‖4/(L:ℂ)^2*(a-2*b+d)‖≤16*B/L^2:=by
 have hi:=(norm_add_le (a-2*b) d).trans (add_le_add_left (norm_sub_le _ _) _)
 rw [norm_mul,Complex.norm_ofNat] at hi
 rw [norm_mul,norm_div,norm_pow,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,sq_abs]
 refine (mul_le_mul_of_nonneg_left (show ‖a-2*b+d‖≤4*B by linarith)
   (by positivity:0≤4/L^2)).trans_eq ?_
 ring
theorem cubic_mellin {L H c l u:ℝ} (hL:0<L) (hc:0<c) (hH:c≤H)
   (hl:l≤-H) (hu:H≤u) (hw:u-l≤8*H) (x:ℝ) :
   ‖verticalC (mellinColumn L x) c l u - 2*π*cubicTaper (x/L)‖ ≤
     192*exp (2*L*c)/(H^2*L^2)*exp (-x*c):=by
 let E (r:ℝ):=verticalC (expCube r) c l u - quadMain r
 have he (r:ℝ) (hr:r≤2*L-x):‖E r‖≤12*exp ((2*L-x)*c)/H^2:=by
   refine (perron_truncated (r:=r) hc hH hl hu hw).trans ?_
   gcongr
 rw [vertical_decomp hc,←column_value hL]
 convert! column_norm hL (he (2*L-x) le_rfl) (he (3/2*L-x) (by linarith))
   (he (L-x) (by linarith)) using 1
 · congr 1
   unfold E
   ring
 rw [sub_mul,sub_eq_add_neg,exp_add,neg_mul]
 ring
theorem truncated_cubic_mellin {L H c l u y:ℝ} (hL:0<L) (hc:0<c) (hH:c≤H)
   (hl:l≤-H) (hu:H≤u) (hw:u-l≤8*H) (hy:0<y) :
   ‖(∫ v in l..u,(y:ℂ)^(-upward c v)*cubicKernel L (upward c v)*Complex.I) /
     (2*π*Complex.I) - (cubicTaper (log y/L):ℂ)‖ ≤
     192*exp (2*L*c)/(H^2*L^2)*y^(-c)/(2*π):=by
 have hp:(π:ℂ)≠0:=Complex.ofReal_ne_zero.mpr pi_ne_zero
 have he (w:ℂ):(y:ℂ)^(-w)*cubicKernel L w=mellinColumn L (log y) w:=by
   rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
     ← Complex.ofReal_log hy.le,mul_neg,←neg_mul]
   rfl
 simp only [he,intervalIntegral.integral_mul_const]
 change ‖verticalC (mellinColumn L (log y)) c l u*Complex.I/_ - _‖≤_
 rw [mul_div_mul_right _ _ Complex.I_ne_zero,div_sub' (mul_ne_zero two_ne_zero hp),
   norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos,
   Real.rpow_def_of_pos hy,mul_neg,←neg_mul]
 exact div_le_div_of_nonneg_right (cubic_mellin hL hc hH hl hu hw _) (by positivity)
def lambdaTerm (s:ℂ):=LSeries.term (fun n=> (ArithmeticFunction.vonMangoldt n:ℂ)) s
theorem lambda_translate (s w:ℂ) (n:ℕ) :
   lambdaTerm (s+w) n=lambdaTerm s n*Complex.exp (-(log n:ℂ)*w):=by
 by_cases hn:n=0
 · simp [hn,lambdaTerm,LSeries.term_def]
 have he:Complex.log (n:ℂ)=(log n:ℂ):=by
   rw [Complex.ofReal_log (Nat.cast_nonneg _),Complex.ofReal_natCast]
 simp only [lambdaTerm,LSeries.term_of_ne_zero hn,
   Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),he,mul_add,Complex.exp_add,
   neg_mul,Complex.exp_neg,div_eq_mul_inv,mul_inv]
 ring
theorem lambda_norm (s w:ℂ) (n:ℕ) :
   ‖lambdaTerm (s+w) n‖=‖lambdaTerm s n‖*exp (-log n*w.re):=by
 rw [lambda_translate,norm_mul,Complex.norm_exp]
 rw [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
   neg_zero,zero_mul,sub_zero]
theorem cubic_term {L H c l u:ℝ} (hL:0<L) (hc:0<c) (hH:c≤H)
   (hl:l≤-H) (hu:H≤u) (hw:u-l≤8*H) (s:ℂ) (n:ℕ) :
   ‖verticalC (fun w=> lambdaTerm (s+w) n*cubicKernel L w) c l u -
     2*π*(lambdaTerm s n*cubicTaper (log n/L))‖ ≤
     192*exp (2*L*c)/(H^2*L^2)*‖lambdaTerm (s+c) n‖:=by
 have he:verticalC (fun w=> lambdaTerm (s+w) n*cubicKernel L w) c l u =
     lambdaTerm s n*verticalC (mellinColumn L (log n)) c l u:=by
   simp only [verticalC,lambda_translate,mul_assoc,mellinColumn,intervalIntegral.integral_const_mul]
 rw [he,mul_left_comm (2*(π:ℂ)),←mul_sub,norm_mul,lambda_norm,Complex.ofReal_re,
   mul_left_comm (192*_/_)]
 exact mul_le_mul_of_nonneg_left (cubic_mellin hL hc hH hl hu hw _) (norm_nonneg _)
def lambdaMass:=∑' n,‖lambdaTerm 2 n‖
theorem lambda_mass {s:ℂ} (hs:s.re=2) :
   HasSum (fun n=> ‖lambdaTerm s n‖) lambdaMass:=by
 have h:Summable (lambdaTerm 2):=
   ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
 have he:(fun n=> ‖lambdaTerm s n‖)=fun n=> ‖lambdaTerm 2 n‖:=by
   ext n
   simp only [lambdaTerm,LSeries.norm_term_eq,hs,Complex.re_ofNat]
 rw [he]
 exact h.norm.hasSum
theorem lambda_series {s:ℂ} (hs:1<s.re) :
   HasSum (lambdaTerm s) (-logDeriv riemannZeta s):=by
 rw [logDeriv_apply,←neg_div,←ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
 exact (show Summable (lambdaTerm s) from ArithmeticFunction.LSeriesSummable_vonMangoldt hs).hasSum
theorem lambda_cont (n:ℕ):Continuous (fun s=> lambdaTerm s n):=by
 simp only [lambdaTerm,LSeries.term_def]
 by_cases hn:n=0
 · simp [hn]; exact continuous_const
 simp only [if_neg hn,Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]
 exact continuous_const.div (by fun_prop) (fun _=> Complex.exp_ne_zero _)
theorem column_series {s:ℂ} {L c l u:ℝ} (hL:0<L) (hc:0<c)
   (hs:s.re+c=2) (h:l≤u) :
   HasSum (fun n=> verticalC (fun w=> lambdaTerm (s+w) n*cubicKernel L w) c l u)
     (-verticalC (fun w=> logDeriv riemannZeta (s+w)*cubicKernel L w) c l u):=by
 have he (y:ℝ):(s+upward c y).re=2:=by simpa [upward] using hs
 have hm:=lambda_mass (s:=s+c) (by simpa using hs)
 have hk:Continuous (fun y=> cubicKernel L (upward c y)):=by
   apply continuous_iff_continuousAt.mpr
   intro y
   have hn:upward c y≠0:=by
     intro e
     have hh:=congrArg Complex.re e
     simp [upward] at hh
     exact hc.ne' hh
   have ha:=(cubic_analytic hL hn).continuousAt.comp (upward_deriv c y).continuousAt
   simpa only [Function.comp_def,sub_zero] using ha
 simp only [verticalC,intervalIntegral.integral_of_le h,←integral_neg]
 apply hasSum_integral_of_dominated_convergence
   (fun n y=> ‖lambdaTerm (s+c) n‖*‖cubicKernel L (upward c y)‖)
 · intro n
   exact (((lambda_cont n).comp (continuous_const.add
     (show Continuous (upward c) by unfold upward; fun_prop))).mul hk).aestronglyMeasurable
 · intro n
   filter_upwards with y
   rw [norm_mul,lambda_norm,lambda_norm,Complex.ofReal_re]
   simp [upward]
 · filter_upwards with y using hm.summable.mul_right _
 · simp only [tsum_mul_right,hm.tsum_eq]
   exact ((hk.norm.const_mul lambdaMass).intervalIntegrable l u).1
 · filter_upwards with y
   rw [←neg_mul]
   exact (lambda_series (s:=s+upward c y) (by rw [he]; norm_num)).mul_right _
def cubicDirichlet (T:ℝ) (s:ℂ):=
 ∑ n∈terms (selbergN T),(cubicLambda T n:ℂ)/(n:ℂ)^s
theorem cubicP_eq {T:ℝ} (ht:1<T) (t:ℝ) :
   cubicP T t=cubicDirichlet T (gridPoint (selbergSigma T t) t):=by
 rw [cubicP,shiftedSeries,horizontal_eq,Finset.mul_sum,cubicDirichlet]
 refine Finset.sum_congr rfl fun n _=> ?_
 rw [cubicNormalized,Complex.ofReal_div,←mul_div_assoc,mul_div_cancel₀ _
   (Complex.ofReal_ne_zero.mpr (log_pos ht).ne')]
 rfl
theorem lambda_taper {T:ℝ} (ht:1<T) (s:ℂ) :
   HasSum (fun n=> lambdaTerm s n*cubicTaper (log n/log (selbergX T))) (cubicDirichlet T s):=by
 let f (n:ℕ):=lambdaTerm s n*cubicTaper (log n/log (selbergX T))
 have he:cubicDirichlet T s=∑ n∈terms (selbergN T),f n:=by
   apply Finset.sum_congr rfl
   intro n hn
   rw [cubicLambda,Complex.ofReal_mul]
   simp only [f,lambdaTerm,LSeries.term_of_ne_zero (terms_pos hn).ne']
   ring
 rw [he]
 apply hasSum_sum_of_ne_finset_zero
 intro n hn
 by_cases h:2≤n
 · have hx:=selbergX_gt ht
   have hp:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
   have hy:selbergX T^2<(n:ℝ):=by
     by_contra! hc
     exact hn (Finset.mem_Icc.mpr ⟨h,Nat.le_floor hc⟩)
   have hr:2<log n/log (selbergX T):=by
     rw [lt_div_iff₀ (log_pos hx)]
     have ha:=log_lt_log (pow_pos (zero_lt_one.trans hx) 2) hy
     simpa [log_pow] using ha
   rw [cubicTaper,if_neg (by linarith),if_neg (by linarith),if_neg (by linarith)]
   simp
 have hn':n=0∨n=1:=by omega
 rcases hn' with rfl | rfl <;> simp [lambdaTerm,LSeries.term_def]
theorem right_column {T H c l u:ℝ} {s:ℂ} (ht:1<T) (hs:s.re+c=2)
   (hc:0<c) (hH:c≤H) (hl:l≤-H) (hu:H≤u) (hw:u-l≤8*H) :
   ‖verticalC (fun w=> logDeriv riemannZeta (s+w)*cubicKernel (log (selbergX T)) w)
       c l u+2*π*cubicDirichlet T s‖ ≤
     192*exp (2*log (selbergX T)*c)/(H^2*log (selbergX T)^2)*lambdaMass:=by
 have hL:=log_pos (selbergX_gt ht)
 have hi:=column_series hL hc hs (by linarith:l≤u)
 have hm:=lambda_mass (s:=s+c) (by simpa using hs)
 rw [←norm_neg,neg_add_rev,add_comm,←sub_eq_add_neg]
 exact (hi.sub ((lambda_taper ht s).mul_left _)).norm_le_of_bounded
   (hm.mul_left _) (cubic_term hL hc hH hl hu hw s)
theorem cubic_right {T H x t l u:ℝ} (ht:1<T) (hx:x<2)
   (hH:2-x≤H) (hl:l-t≤-H) (hu:H≤u-t) (hw:u-l≤8*H) :
   ‖verticalC (cubicIntegrand (log (selbergX T)) (gridPoint x t)) 2 l u +
     2*π*cubicDirichlet T (gridPoint x t)‖ ≤
     192*exp (2*log (selbergX T)*(2-x))/(H^2*log (selbergX T)^2)*lambdaMass:=by
 have h:=right_column ht (s:=gridPoint x t) (by simp [gridPoint]) (sub_pos.mpr hx)
   hH hl hu (by linarith)
 unfold verticalC at *
 rw [←intervalIntegral.integral_comp_sub_right] at h
 have he (y:ℝ):gridPoint x t+upward (2-x) (y-t)=upward 2 y:=by
   simp only [gridPoint,upward,Complex.ofReal_sub,Complex.ofReal_ofNat]
   ring
 simpa only [he,cubicIntegrand,show ∀ y,upward 2 y - gridPoint x t =
     upward (2-x) (y-t) from fun y=> sub_eq_iff_eq_add'.mpr (he y).symm] using h
section
open Metric
theorem gamma_upper_ne {z:ℂ} (hi:0<z.im):Complex.Gammaℝ z≠0:=by
 rw [Ne,Complex.Gammaℝ_eq_zero_iff]
 rintro ⟨n,rfl⟩
 simp at hi
theorem gamma_upper_an {z:ℂ} (hi:0<z.im):AnalyticAt ℂ Complex.Gammaℝ z:=by
 have ha:AnalyticAt ℂ (fun w=> (Complex.Gammaℝ w)⁻¹) z:=
   (Complex.differentiable_Gammaℝ_inv.differentiableOn (s:=Set.univ)).analyticAt univ_mem
 exact (ha.inv (inv_ne_zero (gamma_upper_ne hi))).congr (Eventually.of_forall fun _=> inv_inv _)
theorem split_upper {z:ℂ} (hi:0<z.im) (hz:riemannZeta z≠0) :
   completedD z=archD z+logDeriv riemannZeta z:=by
 have he:completedRiemannZeta=ᶠ[𝓝 z] fun w=> Complex.Gammaℝ w*riemannZeta w:=by
   filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hi] with w hw
   have hw':0<w.im:=hw
   rw [riemannZeta_def_of_ne_zero (by intro h; simp [h] at hw'),mul_div_cancel₀ _
     (gamma_upper_ne hw')]
 have hn:z≠1:=by intro h; simp [h] at hi
 rw [completedD,(logDeriv_congr_nhds he).self_of_nhds,
   logDeriv_mul z (gamma_upper_ne hi) hz (gamma_upper_an hi).differentiableAt
     (differentiableAt_riemannZeta hn)]
 rfl
theorem arch_step {z:ℂ} (hi:0<z.im):archD (z+2)=archD z+1/z:=by
 have hn:z≠0:=by intro h; simp [h] at hi
 let k:=(2*(π:ℂ))⁻¹
 have hk:k≠0:=inv_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero))
 have he:Complex.Gammaℝ ∘ (fun w=> w+2)=ᶠ[𝓝 z] fun w=> Complex.Gammaℝ w*w*k:=by
   filter_upwards [eventually_ne_nhds hn] with w hw
   rw [Function.comp_apply,Complex.Gammaℝ_add_two hw,div_div,div_eq_mul_inv]
 have hh:=(logDeriv_congr_nhds he).self_of_nhds
 have ha:DifferentiableAt ℂ Complex.Gammaℝ (z+2):=
   (gamma_upper_an (by simpa using hi)).differentiableAt
 have hd:=(hasDerivAt_id' z).add_const 2
 rw [logDeriv_comp (g:=fun w=> w+2) ha hd.differentiableAt,hd.deriv,mul_one,logDeriv_mul_const _ _ hk] at hh
 change _=logDeriv (fun w=> Complex.Gammaℝ w*id w) z at hh
 rw [logDeriv_mul (g:=id) z (gamma_upper_ne hi) hn (gamma_upper_an hi).differentiableAt
     differentiableAt_id,logDeriv_id] at hh
 exact hh
theorem arch_real_bound {y:ℝ} (hy:10≤y) (hl:1≤log y) {z:ℂ}
   (hz:z∈ball (gridPoint (1/2) y) (37/20)):|(archD z).re|≤12*log y:=by
 rw [mem_ball,dist_eq_norm] at hz
 have hr:=abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hz)
 have hi:=abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hz)
 rw [Complex.sub_re,grid_re] at hr
 rw [Complex.sub_im,grid_im] at hi
 have hp:0<z.im:=by linarith
 have hx:0<(z+2).re:=by simp; linarith
 let w:=(z+2)/2
 have hwr:w.re=(z.re+2)/2:=by simp [w]
 have hwi:w.im=z.im/2:=by simp [w]
 have hw:1≤w.im:=by linarith
 have low:=hw.trans (Complex.im_le_norm _)
 have high:‖w‖≤y:=by
   apply le_of_sq_le_sq _ (by linarith)
   rw [Complex.sq_norm,Complex.normSq_apply]
   nlinarith [sq_le_sq' (by linarith:-3≤w.re) (by linarith:w.re≤3),
     sq_le_sq' (by linarith:-(y/2+1)≤w.im) (by linarith:w.im≤y/2+1)]
 have hd:=abs_le.mp ((digamma_err (by linarith:0<w.re) hw).trans
   (show 8/w.im≤8 by rw [div_le_iff₀ (by linarith)]; linarith))
 have hn:‖1/z‖≤1:=by
   rw [norm_div,norm_one,div_le_iff₀ (by linarith [Complex.im_le_norm z])]
   linarith [Complex.im_le_norm z]
 have he:=arch_step hp
 rw [archD_eq hx] at he
 have he':=congrArg Complex.re he
 rw [←mul_div_assoc,mul_one] at he'
 simp only [Complex.add_re,Complex.div_ofNat_re,Complex.neg_re,Complex.ofReal_re] at he'
 change -(log π)/2+(Complex.digamma w).re/2=_ at he'
 rw [abs_le]
 constructor <;> linarith [abs_le.mp ((Complex.abs_re_le_norm _).trans hn),
   log_nonneg low,log_le_log (by linarith:0<‖w‖) high,
   log_nonneg (by linarith [pi_gt_three]:1≤π),log_le_sub_one_of_pos pi_pos,pi_lt_four]
theorem arch_variation {y x:ℝ} (hy:10≤y) (hl:1≤log y) (hx:x∈Icc (-1:ℝ) 2) :
   ‖archD (gridPoint x y) - archD (gridPoint (1/2) y)‖≤840*log y:=by
 let c:=gridPoint (1/2) y
 have hc:=arch_real_bound hy hl (mem_ball_self (by norm_num))
 have hd:DifferentiableOn ℂ (fun z=> archD z - archD c) (ball c (37/20)):=by
   intro z hz
   have hi:=abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt (show ‖z-c‖<37/20 from
     by rwa [mem_ball,dist_eq_norm] at hz))
   rw [Complex.sub_im,show c.im=y from grid_im _ _] at hi
   have hp:0<z.im:=by linarith
   have ha:=gamma_upper_an hp
   exact ((ha.deriv.div ha (gamma_upper_ne hp)).sub analyticAt_const).differentiableAt.differentiableWithinAt
 have hb (z) (hz:z∈ball c (37/20)):(archD z - archD c).re≤24*log y:=by
   rw [Complex.sub_re]
   unfold c
   linarith [abs_le.mp hc,abs_le.mp (arch_real_bound hy hl hz)]
 have hx':dist (gridPoint x y) c≤7/4:=by
   rw [dist_eq_norm,show gridPoint x y - c=((x-1/2:ℝ):ℂ) by simp [c,gridPoint],
     Complex.norm_real,Real.norm_eq_abs,abs_le]
   constructor <;> linarith [hx.1,hx.2]
 exact (disk_borel (by linarith) hd (sub_self _) hb hx').trans_eq (by ring)
theorem reflected_logDeriv {x y:ℝ} (hy:10≤y) (hl:1≤log y)
   (hx:x∈Icc (-1:ℝ) 2) (hn:riemannZeta (gridPoint x y)≠0)
   (hn':riemannZeta (gridPoint (1-x) y)≠0) :
   ‖zetaD y x‖≤‖zetaD y (1-x)‖+1704*log y:=by
 let c:=archD (gridPoint (1/2) y)
 have he:=grid_reflect (by linarith:0<y) x
 rw [split_upper (by rw [grid_im]; linarith) hn',split_upper (by rw [grid_im]; linarith) hn,
   map_add] at he
 have hh:conj (zetaD y x)=-zetaD y (1-x) - (archD (gridPoint (1-x) y)-c) -
     conj (archD (gridPoint x y)-c) - (c+conj c):=by
   unfold zetaD
   rw [map_sub]
   linear_combination he
 have hc:‖c+conj c‖≤24*log y:=by
   rw [Complex.add_conj,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
   linarith [show |c.re|≤12*log y from arch_real_bound hy hl (mem_ball_self (by norm_num))]
 rw [←Complex.norm_conj,hh]
 refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) hc).trans ?_)
 rw [Complex.norm_conj]
 refine (add_le_add_left (add_le_add (norm_sub_le _ _) (arch_variation hy hl hx)) _).trans ?_
 rw [norm_neg]
 linarith [arch_variation hy hl (show 1-x∈Icc (-1:ℝ) 2 by constructor <;> linarith [hx.1,hx.2])]
end
def safeScale:=16*diskConstant+4
def safeLine (T y:ℝ):=
 regularHeight y∧∀ z∈localZeros y,1/(safeScale*log T)≤|z.im-y|
theorem log_band {T y:ℝ} (ht:40≤T) (hy:y∈Icc (T/4) (3*T)) :
   10≤y∧1≤log y∧log y≤2*log T:=by
 have h:10≤y:=by linarith [hy.1]
 refine ⟨h,(le_log_iff_exp_le (by linarith)).mpr (by linarith [exp_one_lt_d9]),?_⟩
 have he:=log_le_log (by linarith:0<y) (show y≤T^2 by nlinarith [hy.2])
 simpa [log_pow] using he
theorem band_count {T y:ℝ} (ht:40≤T) (hy:y∈Icc (T/4) (3*T))
   {S:Finset ℂ} (hs:∀ z∈S,z∈localZeros y) :
   ∑ z∈S,(zetaMultiplicity z:ℝ)≤4*diskConstant*log T:=by
 obtain ⟨hh,_,hl⟩:=log_band ht hy
 refine (unit_count (by linarith:3≤y) (fun z hz=> local_mem.mp (hs z hz))).trans ?_
 linarith [mul_le_mul_of_nonneg_left hl diskConstant_pos.le]
theorem safe_exists {T y:ℝ} (ht:40≤T) (hl:400≤log T)
   (hy:y∈Icc (T/4) (3*T)):∃ x∈Icc (y-1/2) (y+1/2),safeLine T x:=by
 let S:=localZeros y
 have hd:=diskConstant_pos
 have hp:0<log T:=by linarith
 have hk:4≤ safeScale:=by unfold safeScale; linarith
 have hq:2<safeScale*log T:=by nlinarith
 let r:=1/(safeScale*log T)
 have hr:0<r:=one_div_pos.mpr (by linarith)
 have hr':r≤1/2:=(div_le_div_of_nonneg_left zero_le_one (by norm_num) hq.le)
 have hcard:(S.card:ℝ)≤4*diskConstant*log T:=by
   refine le_trans ?_ (band_count ht hy (S:=S) (fun _ h=> h))
   rw [show (S.card:ℝ)=∑ _z∈S,(1:ℝ) by simp]
   refine Finset.sum_le_sum fun z hz=> strip_order_pos (T:=(y+1)/3) ?_
   rw [zerosTo,Set.Finite.mem_toFinset,show 3*((y+1)/3)=y+1 by ring]
   exact (local_mem.mp hz).1
 let I:=fun z:ℂ=> Icc (z.im-r) (z.im+r)
 have hex:¬ Icc (y-1/2) (y+1/2) ⊆ ⋃ z∈S,I z:=by
   intro h
   have he:=(measureReal_mono (μ:=volume) h 
     (S.finite_toSet.isCompact_biUnion (f:=I) (fun _ _=> isCompact_Icc)).measure_lt_top.ne).trans
     (measureReal_biUnion_finset_le S I)
   have hi (z):volume.real (I z)=2*r:=by
     rw [volume_real_Icc,max_eq_left (by linarith)]
     ring
   simp only [hi,Finset.sum_const,nsmul_eq_mul,volume_real_Icc] at he
   rw [max_eq_left (by linarith)] at he
   unfold r at he
   have hne:0<safeScale*log T:=by linarith
   field_simp at he
   unfold safeScale at he
   nlinarith
 obtain ⟨x,hx,hout⟩:=not_subset.mp hex
 have hg (z:ℂ) (hz:z∈localZeros x):r≤|z.im-x|:=by
   by_contra! h
   obtain ⟨h₁,h₂⟩:=abs_lt.mp h
   have h₃:=(local_mem.mp hz).1
   apply hout
   have hz':z∈S:=local_mem.mpr ⟨⟨h₃.1,h₃.2.1,h₃.2.2.1,h₃.2.2.2.1,
     by linarith [hx.2]⟩,abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩⟩
   exact mem_iUnion₂.mpr ⟨z,hz',by constructor <;> linarith⟩
 refine ⟨x,hx,?_,hg⟩
 intro z hz he
 have h:=hg z (local_mem.mpr ⟨strip_mono (by linarith:x≤x+1) hz,by simp [he]⟩)
 rw [he,sub_self,abs_zero] at h
 linarith
def sideCost:=2*hadamardConstant+4*diskConstant*safeScale+3408
theorem sideCost_pos:0<sideCost:=by
 have:=diskConstant_pos
 have:=hadamardConstant_pos
 unfold sideCost safeScale
 positivity
theorem safe_bound {T x y:ℝ} (ht:40≤T) (hl:400≤log T)
   (hy:y∈Icc (T/4) (3*T)) (hs:safeLine T y) (hx:x∈Icc (-1:ℝ) 2) :
   ‖zetaD y x‖≤ sideCost*log T^2:=by
 obtain ⟨hv,hw,hu⟩:=log_band ht hy
 have hn (a):riemannZeta (gridPoint a y)≠0:=by
   intro e
   obtain ⟨h₁,h₂,h₃⟩:=upper_strip (by rw [grid_im]; linarith) e
   exact hs.1 _ ⟨h₁,h₂,h₃,by rw [grid_im]; linarith,(grid_im _ _).le⟩ (grid_im _ _)
 have hp:=diskConstant_pos
 have hk:0<safeScale*log T:=by
   have:0<log T:=by linarith
   unfold safeScale
   positivity
 have hb (a:ℝ) (ha:a∈Icc (1/2:ℝ) 2):‖zetaD y a‖ ≤
     hadamardConstant*log y+(4*diskConstant*log T)*(safeScale*log T):=by
   refine (norm_le_norm_sub_add _ (poleSum (localZeros y) (gridPoint a y))).trans
     (add_le_add (hadamard_local (by linarith) ha (hn a)) ?_)
   refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
     (band_count ht hy (fun _ h=> h)) hk.le))
   rw [Finset.sum_mul]
   refine Finset.sum_le_sum fun z hz=> ?_
   have h:1/(safeScale*log T)≤‖gridPoint a y-z‖:=by
     refine (hs.2 z hz).trans ?_
     rw [abs_sub_comm]
     simpa only [Complex.sub_im,grid_im] using Complex.abs_im_le_norm (gridPoint a y-z)
   rw [norm_div,Complex.norm_natCast,div_eq_mul_inv]
   exact mul_le_mul_of_nonneg_left (by rw [←one_div]; exact (one_div_le
     (by linarith [one_div_pos.mpr hk]) hk).mpr h) (Nat.cast_nonneg _)
 have hh:‖zetaD y x‖≤hadamardConstant*log y +
     (4*diskConstant*log T)*(safeScale*log T)+1704*log y:=by
   rcases le_total (1/2) x with h | h
   · exact (hb x ⟨h,hx.2⟩).trans (le_add_of_nonneg_right (by linarith))
   exact (reflected_logDeriv hv hw hx (hn x) (hn _)).trans (add_le_add_left
     (hb _ ⟨by linarith,by linarith [hx.1]⟩) _)
 unfold sideCost
 have h₁:log y≤2*log T^2:=by nlinarith
 linarith only [hh,h₁,mul_le_mul_of_nonneg_left h₁ hadamardConstant_pos.le]
theorem lambdaMass_nn:0≤lambdaMass:=tsum_nonneg fun _=> norm_nonneg _
theorem east_bound (y:ℝ):‖zetaD y 2‖≤lambdaMass:=by
 rw [zetaD,←norm_neg]
 exact (lambda_series (by rw [grid_re]; norm_num)).norm_le_of_bounded
   (lambda_mass (grid_re 2 y)) (fun _=> le_rfl)
def westCost:=(lambdaMass+3408)*20000
theorem westCost_pos:0<westCost:=by
 have:=lambdaMass_nn
 unfold westCost
 positivity
theorem west_bound {T y:ℝ} (ht:40≤T) (hl:400≤log T) (hy:y∈Icc (T/4) (3*T)) :
   ‖zetaD y (-1)‖≤(lambdaMass+3408)*log T:=by
 obtain ⟨hv,hw,hu⟩:=log_band ht hy
 have hn:riemannZeta (gridPoint (-1) y)≠0:=by
   intro e
   have h:=(upper_strip (by rw [grid_im]; linarith) e).2.1
   rw [grid_re] at h
   norm_num at h
 have hi:=reflected_logDeriv hv hw (by constructor <;> norm_num) hn
   (riemannZeta_ne_zero_of_one_le_re (by rw [grid_re]; norm_num))
 norm_num at hi
 nlinarith [east_bound y,lambdaMass_nn]
theorem west_point {T t x y:ℝ} (ht:40≤T) (hl:400≤log T) (hy:y∈Icc (T/4) (3*T))
   (hx:1/2≤x) :
   ‖cubicIntegrand (log (selbergX T)) (gridPoint x t) (gridPoint (-1) y)‖ ≤
     westCost*(1/((y-t)^2+1^2)):=by
 let w:=gridPoint (-1) y - gridPoint x t
 have hr:w.re=-1-x:=by simp [w,grid_re]
 have hi:w.im=y-t:=by simp [w,grid_im]
 have hn:1≤‖w‖:=by linarith [abs_le.mp (Complex.abs_re_le_norm w)]
 have hh:(y-t)^2+1^2≤‖w‖^3:=by
   refine le_trans ?_ (pow_le_pow_right₀ hn (by decide:2≤3))
   rw [Complex.sq_norm,Complex.normSq_apply,hr,hi]
   nlinarith
 have he:=selbergX_log T (by linarith)
 have hb:cubicBound (log (selbergX T)*w.re)≤2:=cubic_small (by nlinarith)
 have hp:0<log T:=by linarith
 have hm:=lambdaMass_nn
 rw [cubicIntegrand,norm_mul]
 refine (mul_le_mul (west_bound ht hl hy) (cubic_norm w) (norm_nonneg _) (by positivity)).trans ?_
 rw [he] at hb ⊢
 refine (mul_le_mul_of_nonneg_left (div_le_div₀ (by norm_num) hb
   (by positivity:0<((y-t)^2+1^2)*(log T/100)^2) (mul_le_mul_of_nonneg_right hh
     (sq_nonneg _))) (by positivity:0≤(lambdaMass+3408)*log T)).trans ?_
 unfold westCost
 field_simp
 nlinarith
theorem west_edge {T t x l u:ℝ} (ht:40≤T) (hl:400≤log T)
   (ha:T/4≤l) (hb:u≤3*T) (hc:l≤u) (hx:1/2≤x) :
   ‖edgeC (cubicIntegrand (log (selbergX T)) (gridPoint x t)) (upward (-1)) Complex.I l u‖ ≤
     westCost*π:=by
 let g (y:ℝ):=1/((y-t)^2+1^2)
 have hi:Continuous g:=continuous_const.div (by fun_prop) (fun _=> by positivity)
 refine (intervalIntegral.norm_integral_le_of_norm_le (g:=fun y=> westCost*g y)
   hc ?_ ((hi.const_mul _).intervalIntegrable _ _)).trans ?_
 · filter_upwards with y hy
   rw [norm_mul,Complex.norm_I,mul_one]
   exact west_point ht hl ⟨ha.trans hy.1.le,hy.2.trans hb⟩ hx
 unfold g
 rw [intervalIntegral.integral_const_mul,turn_kernel one_ne_zero]
 exact mul_le_mul_of_nonneg_left
   (by linarith [arctan_lt_pi_div_two ((u-t)/1),neg_pi_div_two_lt_arctan ((l-t)/1)]) westCost_pos.le
theorem taper_growth {T c:ℝ} (ht:1<T) (hc:c≤2) :
   exp (2*log (selbergX T)*c)≤T:=by
 rw [selbergX_log T ht,←le_log_iff_exp_le (by linarith)]
 nlinarith [log_pos ht]
theorem side_kernel {T:ℝ} {w:ℂ} (ht:40≤T) (hl:400≤log T)
   (hr:w.re≤2) (hi:T/4≤‖w‖) :
   ‖cubicKernel (log (selbergX T)) w‖≤10240000/log T^2:=by
 have hp:1<T:=by linarith
 have hL:=log_pos (selbergX_gt hp)
 have hb:cubicBound (log (selbergX T)*w.re)≤16*T:=by
   have h (a:ℝ) (ha:a≤2*log (selbergX T)*2):exp a≤T:=
     (exp_le_exp.mpr ha).trans (taper_growth hp le_rfl)
   unfold cubicBound
   linarith [h (2*(log (selbergX T)*w.re)) (by nlinarith),
     h (3/2*(log (selbergX T)*w.re)) (by nlinarith),h (log (selbergX T)*w.re) (by nlinarith)]
 have hT:0<T:=by linarith
 have hp':0<log T:=by linarith
 refine (cubic_norm w).trans ((div_le_div₀ (by positivity) hb
   (by positivity:0<(T/4)^3*log (selbergX T)^2)
   (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hi 3) (sq_nonneg _))).trans ?_)
 rw [selbergX_log T hp]
 field_simp
 nlinarith
theorem safe_edge {T x t y:ℝ} (ht:40≤T) (hl:400≤log T)
   (hy:y∈Icc (T/4) (3*T)) (hs:safeLine T y) (hi:T/4≤|y-t|) (hx:1/2≤x) :
   ‖edgeC (cubicIntegrand (log (selbergX T)) (gridPoint x t)) (across y) 1 (-1) 2‖ ≤
     sideCost*30720000:=by
 have hp:0<log T:=by linarith
 refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
   (C:=sideCost*10240000) ?_) (by norm_num; ring_nf; exact le_rfl)
 intro a ha
 have ha':=uIoc_subset_uIcc ha
 rw [uIcc_of_le (by norm_num:(-1:ℝ)≤2)] at ha'
 rw [mul_one,cubicIntegrand,norm_mul]
 have hn:T/4≤‖gridPoint a y - gridPoint x t‖:=hi.trans
   (by simpa only [Complex.sub_im,grid_im] using Complex.abs_im_le_norm (gridPoint a y-gridPoint x t))
 have hr:(gridPoint a y - gridPoint x t).re≤2:=by
   rw [Complex.sub_re,grid_re,grid_re]; linarith [ha'.2]
 have:=sideCost_pos
 exact (mul_le_mul (safe_bound ht hl hy hs ha') (side_kernel ht hl hr hn)
   (norm_nonneg _) (by positivity)).trans_eq (by field_simp)
theorem cubic_decay {u v:ℝ} (hv:0≤v) :
   cubicBound (u-v)≤exp (-v)*cubicBound u:=by
 have h (x y:ℝ) (he:x≤-v+y):exp x≤exp (-v)*exp y:=by
   rw [←exp_add]; exact exp_le_exp.mpr he
 unfold cubicBound
 linarith [h (2*(u-v)) (2*u) (by linarith),h (3/2*(u-v)) (3/2*u) (by linarith),
   h (u-v) u (by linarith)]
theorem shift_scale {T:ℝ} (ht:1<T) (t:ℝ) :
   4≤log (selbergX T)*deltaShift T t:=by
 have hp:=log_pos ht
 rw [selbergX_log T ht,deltaShift,selbergSigma,add_sub_cancel_left]
 field_simp
 linarith [shift_lower T t]
theorem horizontal_numerator {T t x:ℝ} (ht:1<T) (hx:selbergSigma T t≤x)
   {z:ℂ} (hz:z∈zerosTo T) :
   cubicBound (log (selbergX T)*(z.re-selbergSigma T t)) ≤
     log (selbergX T)*‖z-gridPoint x t‖:=by
 let L:=log (selbergX T)
 have hl:0<L:=log_pos (selbergX_gt ht)
 have hd:=shift_scale ht t
 change 4≤L*deltaShift T t at hd
 have hr:z.re - selbergSigma T t=z.re - 1/2 - deltaShift T t:=by
   unfold deltaShift; ring
 by_cases hw:t∈window T z
 · have hb:2*|z.re-1/2|≤deltaShift T t:=by
     rw [deltaShift,selbergSigma,add_sub_cancel_left,le_div_iff₀ (log_pos ht),mul_assoc]
     exact shift_window hz hw
   have he:z.re-selbergSigma T t≤-deltaShift T t/2:=by
     linarith [le_abs_self (z.re-1/2)]
   have hn:=(abs_le.mp (Complex.abs_re_le_norm (z-gridPoint x t))).1
   rw [Complex.sub_re,grid_re] at hn
   exact (cubic_small (by change L*_≤_; nlinarith)).trans (by
     change 2≤L*_
     nlinarith [mul_le_mul_of_nonneg_left (by linarith :
       deltaShift T t/2≤‖z-gridPoint x t‖) hl.le])
 have hg:=not_le.mp (mt (window_iff ht z t).mpr hw)
 have hi:exp (3*(L*|z.re-1/2|))≤L*|t-z.im|:=by
   rw [←div_le_iff₀' hl,show 3*(L*|z.re-1/2|)=L*(3*|z.re-1/2|) by ring]
   unfold L
   rw [←rpow_def_of_pos (zero_lt_one.trans (selbergX_gt ht))]
   exact hg.le
 refine (cubic_large (v:=L*|z.re-1/2|) ?_ (by positivity)).trans
   (hi.trans (mul_le_mul_of_nonneg_left ?_ hl.le))
 · change L*_≤_
   nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (z.re-1/2)) hl.le]
 rw [abs_sub_comm]
 simpa only [Complex.sub_im,grid_im] using Complex.abs_im_le_norm (z-gridPoint x t)
def horizontalDecay (T t x:ℝ):=exp (-(log (selbergX T)*(x-selbergSigma T t)))
theorem horizontal_kernel {T t x:ℝ} (ht:1<T) (hx:selbergSigma T t≤x)
   {z:ℂ} (hz:z∈zerosTo T) (hi:t-z.im≠0) :
   ‖cubicKernel (log (selbergX T)) (z-gridPoint x t)‖ ≤
     horizontalDecay T t x/(log (selbergX T)*‖z-gridPoint x t‖^2):=by
 have hl:=log_pos (selbergX_gt ht)
 have hn:z-gridPoint x t≠0:=by
   intro he
   rw [sub_eq_zero.mp he,grid_im,sub_self] at hi
   contradiction
 have hp:=norm_pos_iff.mpr hn
 refine (cubic_norm _).trans (div_le_of_le_mul₀ (by positivity)
   (by unfold horizontalDecay; positivity) ?_)
 rw [Complex.sub_re,grid_re,show log (selbergX T)*(z.re-x) =
   log (selbergX T)*(z.re-selbergSigma T t) - log (selbergX T)*(x-selbergSigma T t) by ring]
 refine (cubic_decay (mul_nonneg hl.le (sub_nonneg.mpr hx))).trans
   ((mul_le_mul_of_nonneg_left (horizontal_numerator ht hx hz) (exp_pos _).le).trans_eq ?_)
 unfold horizontalDecay
 field_simp
theorem shift_gap {T t x:ℝ} (ht:1<T) (hx:selbergSigma T t≤x)
   {z:ℂ} (hz:z∈zerosTo T) :
   sqGap (deltaShift T t) (z.re-1/2) (t-z.im)≤2*‖z-gridPoint x t‖^2:=by
 rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,grid_re,Complex.sub_im,grid_im,sqGap]
 by_cases he:z.re≤ selbergSigma T t
 · unfold deltaShift
   nlinarith [sq_le_sq' (by linarith:-(x-z.re)≤ selbergSigma T t-z.re)
     (by linarith:selbergSigma T t-z.re≤x-z.re),sq_nonneg (t-z.im)]
 have hd:=delta_pos ht t
 rcases window_split (t:=t) ht hz with h | h
 · unfold deltaShift at *
   linarith [le_abs_self (z.re-1/2)]
 have hh:=pow_le_pow_left₀ (by positivity) h 2
 rw [mul_pow,sq_abs,sq_abs] at hh
 unfold deltaShift at *
 nlinarith [sq_nonneg (x-z.re),sq_le_sq' (by linarith :
   -(z.re-1/2)≤z.re-selbergSigma T t) (by linarith:z.re-selbergSigma T t≤z.re-1/2)]
def localShifted (T t x:ℝ):=
 ∑ z∈localZeros t,(zetaMultiplicity z:ℂ)*cubicKernel (log (selbergX T)) (z-gridPoint x t)
theorem local_decay {T t x:ℝ} (ht:1<T) (hu:t≤2*T) (hr:regularHeight t)
   (hx:selbergSigma T t≤x) :
   ‖localShifted T t x‖≤horizontalDecay T t x*zeroTotal T t:=by
 refine (norm_sum_le _ _).trans ?_
 rw [zeroTotal,Finset.mul_sum]
 refine Finset.sum_le_sum fun z hz=> ?_
 have h:=local_subset ht hu hz
 have hi:=local_gap hr hz
 have hl:=log_pos (selbergX_gt ht)
 have hg:=gap_pos (d:=deltaShift T t) (a:=z.re-1/2) hi
 have he:=shift_gap ht hx h
 have hn:0<‖z-gridPoint x t‖^2:=by linarith
 have hd:=delta_pos ht t
 rw [norm_mul,Complex.norm_natCast,zeroMass,mul_left_comm (horizontalDecay T t x)]
 apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
 refine (horizontal_kernel ht hx h hi).trans ?_
 rw [div_eq_mul_one_div]
 apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
 rw [div_le_div_iff₀ (by positivity) hg]
 linarith only [he,mul_le_mul_of_nonneg_right (shift_scale ht t) hn.le,hn]
def heightBin (t:ℝ) (z:ℂ):=⌊|z.im-t|⌋₊
def tailCost:=800*diskConstant*(∑' k:ℕ,1/(k:ℝ)^2)
theorem tailCost_nn:0≤tailCost:=
 mul_nonneg (mul_nonneg (by norm_num) diskConstant_pos.le) (tsum_nonneg fun _=> by positivity)
theorem bin_count {T t l u:ℝ} (ht:40≤T) (hl:400≤log T)
   (ha:T/4≤l) (hb:u≤3*T) (k:ℕ) {S:Finset ℂ}
   (hs:∀ z∈S,z∈stripBand l u∧heightBin t z=k) :
   ∑ z∈S,(zetaMultiplicity z:ℝ)≤8*diskConstant*log T:=by
 classical
 have hcount (A:Finset ℂ) (he:A ⊆ S)
     (hd:∀ z∈A,∀ w∈A,|z.im-w.im|≤1) :
     ∑ z∈A,(zetaMultiplicity z:ℝ)≤4*diskConstant*log T:=by
   rcases A.eq_empty_or_nonempty with h | ⟨w,hw⟩
   · rw [h,Finset.sum_empty]
     have:=diskConstant_pos
     have:0<log T:=by linarith
     positivity
   have hh:=band_mem.mp (hs w (he hw)).1
   apply band_count ht (y:=w.im) ⟨ha.trans hh.2.le,hh.1.2.2.2.2.trans hb⟩
   intro z hz
   have h:=(band_mem.mp (hs z (he hz)).1).1
   exact local_mem.mpr ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,
     by linarith [abs_le.mp (hd z hz w hw)]⟩,hd z hz w hw⟩
 have hbin (z) (hz:z∈S):(k:ℝ)≤|z.im-t|∧|z.im-t|<k+1:=by
   rw [←(hs z hz).2]
   exact ⟨Nat.floor_le (abs_nonneg _),Nat.lt_floor_add_one _⟩
 rw [←Finset.sum_filter_add_sum_filter_not S (fun z=> t≤z.im),
   show 8*diskConstant*log T=4*diskConstant*log T+4*diskConstant*log T by ring]
 apply add_le_add <;> apply hcount _ (Finset.filter_subset _ _)
 all_goals
   intro z hz w hw
   obtain ⟨h₁,h₂⟩:=Finset.mem_filter.mp hz
   obtain ⟨h₃,h₄⟩:=Finset.mem_filter.mp hw
   have h₅:=hbin z h₁
   have h₆:=hbin w h₃
   rw [abs_le]
   first
   | rw [abs_of_nonneg (sub_nonneg.mpr h₂)] at h₅
     rw [abs_of_nonneg (sub_nonneg.mpr h₄)] at h₆
   | rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h₂))] at h₅
     rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h₄))] at h₆
   constructor <;> linarith
theorem outside_gap {t l u:ℝ} {z:ℂ} (hz:z∈stripBand l u) (hn:z ∉ localZeros t) :
   1< |z.im-t|:=by
 by_contra! h
 have he:=(band_mem.mp hz).1
 exact hn (local_mem.mpr ⟨⟨he.1,he.2.1,he.2.2.1,he.2.2.2.1,by linarith [abs_le.mp h]⟩,h⟩)
theorem bin_weight {T t x l u:ℝ} (ht:1<T) (hb:u≤3*T)
   (hx:selbergSigma T t≤x) {z:ℂ} (hz:z∈stripBand l u) (hn:z ∉ localZeros t) :
   ‖cubicKernel (log (selbergX T)) (z-gridPoint x t)‖ ≤
     100/log T*(1/(heightBin t z:ℝ)^2):=by
 have hi:=outside_gap hz hn
 have he:t-z.im≠0:=by
   intro e
   rw [sub_eq_zero.mp e,sub_self,abs_zero] at hi
   linarith
 have h:z∈zerosTo T:=by
   rw [zerosTo,Set.Finite.mem_toFinset]
   exact strip_mono hb (band_mem.mp hz).1
 have hl:=log_pos (selbergX_gt ht)
 have hp:=log_pos ht
 have hd:horizontalDecay T t x≤1:=
   exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hl.le (sub_nonneg.mpr hx)))
 have hk:1≤heightBin t z:=Nat.le_floor (by push_cast; exact hi.le)
 have hk':0<(heightBin t z:ℝ):=by exact_mod_cast hk
 have hg:(heightBin t z:ℝ)≤‖z-gridPoint x t‖:=(Nat.floor_le (abs_nonneg _)).trans
   (by simpa only [Complex.sub_im,grid_im] using Complex.abs_im_le_norm (z-gridPoint x t))
 refine (horizontal_kernel ht hx h he).trans ((div_le_div₀ zero_le_one hd
   (by positivity:0<log (selbergX T)*(heightBin t z:ℝ)^2)
   (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk'.le hg 2) hl.le)).trans_eq ?_)
 rw [selbergX_log T ht]
 field_simp
theorem local_in_band {l t u:ℝ} (hl:l<t-1) (hu:t+1≤u) :
   localZeros t ⊆ stripBand l u:=by
 intro z hz
 obtain ⟨hs,hi⟩:=local_mem.mp hz
 exact band_mem.mpr ⟨strip_mono hu hs,by linarith [abs_le.mp hi]⟩
theorem distant_sum {T t x l u:ℝ} (ht:40≤T) (hl:400≤log T)
   (ha:T/4≤l) (hb:u≤3*T) (hx:selbergSigma T t≤x)
   (hs:localZeros t ⊆ stripBand l u) :
   ‖(∑ z∈stripBand l u,(zetaMultiplicity z:ℂ) *
     cubicKernel (log (selbergX T)) (z-gridPoint x t)) - localShifted T t x‖≤tailCost:=by
 classical
 let S:=stripBand l u \ localZeros t
 let B:=S.image (heightBin t)
 rw [localShifted,←Finset.sum_sdiff_eq_sub hs]
 refine (norm_sum_le _ _).trans ?_
 rw [←Finset.sum_fiberwise_of_maps_to (show ∀ z∈S,heightBin t z∈B from
   fun z hz=> Finset.mem_image_of_mem _ hz)]
 have hd:=diskConstant_pos
 have hp:0<log T:=by linarith
 have hi:=(Real.summable_one_div_nat_pow.mpr (by decide:1<2)).sum_le_tsum B
   (fun _ _=> by positivity)
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (by positivity:0≤800*diskConstant))
 rw [Finset.mul_sum]
 refine Finset.sum_le_sum fun k _=> ?_
 let A:=S.filter fun z=> heightBin t z=k
 have hc:=bin_count (t:=t) ht hl ha hb k (S:=A) (fun _ hz=>
   ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1,(Finset.mem_filter.mp hz).2⟩)
 refine le_trans ?_ ((mul_le_mul_of_nonneg_right hc
   (by positivity:0≤100/log T*(1/(k:ℝ)^2))).trans_eq (by field_simp; ring))
 rw [Finset.sum_mul]
 refine Finset.sum_le_sum fun z hz=> ?_
 obtain ⟨h,hk⟩:=Finset.mem_filter.mp hz
 obtain ⟨hz,hn⟩:=Finset.mem_sdiff.mp h
 rw [norm_mul,Complex.norm_natCast,←hk]
 exact mul_le_mul_of_nonneg_left (bin_weight (by linarith) hb hx hz hn) (Nat.cast_nonneg _)
theorem east_series {t:ℝ} (ht:0≤t) :
   HasSum (fun n=> ∫ y in (0:ℝ)..t,lambdaTerm (rightPath y) n*Complex.I)
     (-zetaIncrement rightPath Complex.I 0 t):=by
 have hm:=lambda_mass (s:=2) (by norm_num)
 simp only [zetaIncrement,intervalIntegral.integral_of_le ht,←integral_neg]
 apply hasSum_integral_of_dominated_convergence (fun n _=> ‖lambdaTerm 2 n‖)
 · intro n
   exact (((lambda_cont n).comp (show Continuous rightPath by unfold rightPath; fun_prop)).mul
     continuous_const).aestronglyMeasurable
 · intro n
   filter_upwards with y
   simp [lambdaTerm,LSeries.norm_term_eq,rightPath]
 · exact Eventually.of_forall fun _=> hm.summable
 · exact integrableOn_const (ioc_finite _ _).ne
 · filter_upwards with y
   rw [←neg_mul]
   exact (lambda_series (by simp [rightPath])).mul_right _
theorem east_term (n:ℕ) (t:ℝ) :
   ‖∫ y in (0:ℝ)..t,lambdaTerm (rightPath y) n*Complex.I‖ ≤
     2/log 2*‖lambdaTerm 2 n‖:=by
 by_cases hn:2≤n
 · have hp:log 2≤log n:=log_le_log (by norm_num) (by exact_mod_cast hn)
   have hl:=log_pos (by norm_num:(1:ℝ)<2)
   let c:=-(log n:ℂ)*Complex.I
   have hc:‖c‖=log n:=by
     rw [show c=_ from rfl,norm_mul,Complex.norm_I,mul_one,norm_neg,Complex.norm_real,
       Real.norm_eq_abs,abs_of_pos (hl.trans_le hp)]
   have hn':c≠0:=norm_pos_iff.mp (by linarith)
   have he (x:ℝ):lambdaTerm (rightPath x) n =
       lambdaTerm 2 n*Complex.exp (c*x):=by
     rw [rightPath,lambda_translate]
     simp only [c,mul_assoc]
   simp only [he,intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul]
   rw [integral_exp_mul_complex hn',norm_mul,Complex.norm_I,mul_one,norm_mul,norm_div,hc,
     mul_comm (2/log 2)]
   apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
   refine div_le_div₀ (by norm_num) ((norm_sub_le _ _).trans ?_) hl hp
   rw [Complex.norm_exp,Complex.norm_exp]
   simp only [c,Complex.mul_re,Complex.ofReal_im,Complex.neg_im,
     neg_zero,zero_mul,mul_zero,sub_zero]
   norm_num
 have h:n=0∨n=1:=by omega
 rcases h with rfl | rfl <;> simp [lambdaTerm,LSeries.term_def]
theorem east_lift {t:ℝ} (ht:0≤t) :
   |(Complex.log (riemannZeta 2)+zetaIncrement rightPath Complex.I 0 t).im| ≤
     π+2/log 2*lambdaMass:=by
 rw [Complex.add_im,Complex.log_im]
 refine (abs_add_le _ _).trans (add_le_add (Complex.abs_arg_le_pi _) ?_)
 refine (Complex.abs_im_le_norm _).trans ?_
 rw [←norm_neg]
 exact (east_series ht).norm_le_of_bounded
   ((lambda_mass (s:=2) (by norm_num)).mul_left _) (fun n=> east_term n t)
def cubicAnti (T:ℝ) (s:ℂ):=∑ n∈terms (selbergN T),
 (cubicArgument T n:ℂ)/(n:ℂ)^s
theorem cubicQ_eq (T t:ℝ) :
   cubicQ T t=(cubicAnti T (gridPoint (selbergSigma T t) t)).im:=by
 rw [cubicQ,shiftedSeries,horizontal_eq]
 rfl
theorem anti_east (T t:ℝ):‖cubicAnti T (gridPoint 2 t)‖≤1/log 2*lambdaMass:=by
 have hm:=lambda_mass (grid_re 2 t)
 have hl:=log_pos (by norm_num:(1:ℝ)<2)
 refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
   (hm.summable.sum_le_tsum (terms (selbergN T)) (by intros; positivity) |>.trans_eq hm.tsum_eq)
     (by positivity:0≤1/log 2)))
 rw [Finset.mul_sum]
 refine Finset.sum_le_sum fun n hn=> ?_
 have he:(cubicArgument T n:ℂ)/(n:ℂ)^gridPoint 2 t =
     (cubicTaper (log n/log (selbergX T))/log n:ℝ)*lambdaTerm (gridPoint 2 t) n:=by
   rw [lambdaTerm,LSeries.term_of_ne_zero (terms_pos hn).ne',cubicArgument,cubicLambda]
   push_cast
   ring
 rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
   (div_nonneg (cubic_taper_bounds _).1 (terms_log_pos hn).le)]
 exact mul_le_mul_of_nonneg_right (div_le_div₀ zero_le_one (cubic_taper_bounds _).2
   hl (terms_log hn)) (norm_nonneg _)
theorem dirichlet_int (T t a b:ℝ) :
   (∫ x in a..b,cubicDirichlet T (gridPoint x t)) =
     cubicAnti T (gridPoint a t) - cubicAnti T (gridPoint b t):=by
 have he (x:ℝ) (n:ℕ) (hn:n∈terms (selbergN T)) :
     (cubicLambda T n:ℂ)/(n:ℂ)^gridPoint x t =
     ((cubicLambda T n:ℂ)*Complex.exp (-(log n:ℂ)*(t*Complex.I))) *
       Complex.exp (-(log n:ℂ)*x):=by
   have h:Complex.log (n:ℂ)=(log n:ℂ):=by
     rw [Complex.ofReal_log (Nat.cast_nonneg _),Complex.ofReal_natCast]
   rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (terms_pos hn).ne'),h,
     div_eq_mul_inv,←Complex.exp_neg,←neg_mul,gridPoint,mul_add,Complex.exp_add]
   ring
 unfold cubicDirichlet cubicAnti
 rw [intervalIntegral.integral_finsetSum,←Finset.sum_sub_distrib]
 · refine Finset.sum_congr rfl fun n hn=> ?_
   have hp:(log n:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (terms_log_pos hn).ne'
   simp only [he _ n hn,cubicArgument,Complex.ofReal_div,div_right_comm
     (cubicLambda T n:ℂ) (log n:ℂ)]
   rw [intervalIntegral.integral_const_mul,integral_exp_mul_complex (neg_ne_zero.mpr hp)]
   ring
 intro n hn
 simp only [he _ n hn]
 apply Continuous.intervalIntegrable
 fun_prop
theorem dirichlet_cont (T t:ℝ) :
   Continuous (fun x=> cubicDirichlet T (gridPoint x t)):=by
 unfold cubicDirichlet
 apply continuous_finsetSum
 intro n hn
 simp only [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (terms_pos hn).ne')]
 exact continuous_const.div (by unfold gridPoint; fun_prop) (fun _=> Complex.exp_ne_zero _)
def edgeCost:=sideCost*30720000+sideCost*30720000+westCost*π
def uniformCost:=edgeCost+3072*lambdaMass+tailCost
theorem edgeCost_pos:0<edgeCost:=by
 have:=sideCost_pos
 have:=westCost_pos
 unfold edgeCost
 positivity
theorem uniformCost_pos:0<uniformCost:=by
 have:=edgeCost_pos
 have:=lambdaMass_nn
 have:=tailCost_nn
 unfold uniformCost
 positivity
theorem right_cost {T x:ℝ} (ht:40≤T) (hl:400≤log T) (hx:1/2≤x) :
   192*exp (2*log (selbergX T)*(2-x))/((T/4)^2*log (selbergX T)^2)*lambdaMass ≤
     3072*lambdaMass:=by
 have hp:1<T:=by linarith
 have hL:1≤log (selbergX T):=by rw [selbergX_log T hp]; linarith
 have hu:0<T:=by linarith
 apply mul_le_mul_of_nonneg_right _ lambdaMass_nn
 refine (div_le_div₀ (by positivity)
   (mul_le_mul_of_nonneg_left (taper_growth hp (by linarith:2-x≤2)) (by norm_num:(0:ℝ)≤192))
   (by positivity:0<(T/4)^2) (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hL))).trans ?_
 field_simp
 linarith
theorem contour_triangle {v r p:ℂ} (he:‖v - 2*π*r‖≤edgeCost)
   (hp:‖v+2*π*p‖≤3072*lambdaMass) :
   ‖r+p‖≤edgeCost+3072*lambdaMass:=by
 have h:=(norm_sub_le _ _).trans (add_le_add hp he)
 rw [show v+2*π*p - (v-2*π*r)=2*π*(r+p) by ring,norm_mul,norm_mul,
   Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos,add_comm
   (3072*lambdaMass)] at h
 exact (le_mul_of_one_le_left (norm_nonneg _) (by linarith [pi_gt_three]:1≤2*π)).trans h
theorem cubic_uniform {T t x:ℝ} (ht:40≤T) (hl:400≤log T)
   (hu:t∈Ioc T (2*T)) (hr:regularHeight t)
   (hx:selbergSigma T t≤x) (hx':x<2) :
   ‖zetaD t x+cubicDirichlet T (gridPoint x t)+localShifted T t x‖≤uniformCost:=by
 have hp:1<T:=by linarith
 have hL:=log_pos (selbergX_gt hp)
 have hh:=hu.1
 have hh':=hu.2
 have hx₀:=(sigma_segment hp hl t).1.trans hx
 obtain ⟨l,⟨hl₁,hl₂⟩,hls⟩:=safe_exists ht hl
   (show t-T/2∈Icc (T/4) (3*T) by constructor <;> linarith)
 obtain ⟨u,⟨hu₁,hu₂⟩,hus⟩:=safe_exists ht hl
   (show t+T/2∈Icc (T/4) (3*T) by constructor <;> linarith)
 have hbl:l∈Icc (T/4) (3*T):=⟨by linarith,by linarith⟩
 have hbu:u∈Icc (T/4) (3*T):=⟨by linarith,by linarith⟩
 let s:=gridPoint x t
 let L:=log (selbergX T)
 let R:=∑ z∈stripBand l u,(zetaMultiplicity z:ℂ)*cubicKernel L (z-s)
 let f:=cubicIntegrand L s
 have hinside:inside (-1) 2 l u s:=by
   simp only [inside,s,grid_re,grid_im]; exact ⟨by linarith,hx',by linarith,by linarith⟩
 have hn:=(segment_reg (by linarith:0<t) hr ⟨hx₀,hx'.le⟩).2
 have he:boxC f (-1) 2 l u=2*π*(zetaD t x+R)*Complex.I:=by
   rw [cubic_residue hL (by linarith) hls.1 hus.1 hinside hn]
   change 2*π*Complex.I*(zetaD t x+R)=_
   ring
 have htop:=safe_edge ht hl hbu hus (by linarith [le_abs_self (u-t)]:T/4≤|u-t|) hx₀
 have hbot:=safe_edge ht hl hbl hls (by linarith [neg_le_abs (l-t)]:T/4≤|l-t|) hx₀
 have hwest:=west_edge (t:=t) ht hl hbl.1 hbu.2 (by linarith) hx₀
 have hleft:‖verticalC f 2 l u - 2*π*(zetaD t x+R)‖≤edgeCost:=
   (box_error _ _ _ _ _ _ he).trans (add_le_add (add_le_add htop hbot) hwest)
 have hright:=(cubic_right hp hx' (by linarith:2-x≤T/4) (by linarith:l-t≤-(T/4))
   (by linarith:T/4≤u-t) (by linarith)).trans (right_cost ht hl hx₀)
 have hfar:‖R - localShifted T t x‖≤tailCost:=
   distant_sum ht hl hbl.1 hbu.2 hx (local_in_band (by linarith) (by linarith))
 have h:=contour_triangle hleft hright
 rw [show zetaD t x+cubicDirichlet T s+localShifted T t x =
   (zetaD t x+R+cubicDirichlet T s) - (R - localShifted T t x) by abel]
 exact (norm_sub_le _ _).trans (add_le_add h hfar)
theorem shift_before_two {T:ℝ} (hl:400≤log T) (t:ℝ):selbergSigma T t<2:=by
 have hd:=delta_upper hl t
 unfold deltaShift at hd
 linarith
theorem cubic_at_shift {T t:ℝ} (ht:40≤T) (hl:400≤log T)
   (hu:t∈Ioc T (2*T)) (hr:regularHeight t) :
   ‖zetaD t (selbergSigma T t)+cubicP T t+localResidues T t‖≤uniformCost:=by
 rw [cubicP_eq (by linarith)]
 exact cubic_uniform ht hl hu hr le_rfl (shift_before_two hl t)
theorem cubic_point {T t x:ℝ} (ht:40≤T) (hl:400≤log T)
   (hu:t∈Ioc T (2*T)) (hr:regularHeight t)
   (hx:selbergSigma T t≤x) (hx':x<2) :
   |(zetaD t x).im+(cubicDirichlet T (gridPoint x t)).im| ≤
     uniformCost+horizontalDecay T t x*zeroTotal T t:=by
 rw [←Complex.add_im]
 have he:=cubic_uniform ht hl hu hr hx hx'
 have hi:=local_decay (by linarith:1<T) hu.2 hr hx
 have hh:=(norm_sub_le _ _).trans (add_le_add he hi)
 rw [add_sub_cancel_right] at hh
 exact (Complex.abs_im_le_norm _).trans hh
theorem zeroTotal_nn {T:ℝ} (ht:1<T) (t:ℝ):0≤zeroTotal T t:=by
 apply Finset.sum_nonneg
 intro z _
 have:=delta_pos ht t
 unfold zeroMass sqGap
 positivity
theorem decay_integral {T:ℝ} (ht:1<T) (t:ℝ) :
   (∫ x in selbergSigma T t..2,horizontalDecay T t x)≤deltaShift T t:=by
 let L:=log (selbergX T)
 let b:=selbergSigma T t
 have hl:0<L:=log_pos (selbergX_gt ht)
 have hd (x:ℝ):HasDerivAt (fun y=> horizontalDecay T t y/(-L))
     (horizontalDecay T t x) x:=by
   unfold horizontalDecay
   convert! (((((hasDerivAt_id' x).sub_const b).const_mul L).neg).exp.div_const (-L)) using 1
   rw [mul_one,mul_div_cancel_right₀ _ (neg_ne_zero.mpr hl.ne')]
   rfl
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=> hd x)
   (Continuous.intervalIntegrable (by unfold horizontalDecay; fun_prop) _ _)]
 have he:horizontalDecay T t b=1:=by simp [horizontalDecay,b]
 have h:=shift_scale ht t
 change 4≤L*deltaShift T t at h
 change horizontalDecay T t 2/ -L - horizontalDecay T t b/ -L≤_
 rw [he,←sub_div,div_neg,←neg_div,div_le_iff₀ hl]
 linarith [show 0<horizontalDecay T t 2 from exp_pos _]
theorem integrated_error {T t:ℝ} (ht:40≤T) (hl:400≤log T)
   (hu:t∈Ioc T (2*T)) (hr:regularHeight t) :
   |∫ x in selbergSigma T t..2,((zetaD t x).im+(cubicDirichlet T (gridPoint x t)).im)| ≤
     2*uniformCost+deltaShift T t*zeroTotal T t:=by
 have hp:1<T:=by linarith
 have hb:=sigma_segment hp hl t
 have hi:Continuous (fun x=> horizontalDecay T t x*zeroTotal T t):=by
   unfold horizontalDecay; fun_prop
 rw [←Real.norm_eq_abs]
 refine (intervalIntegral.norm_integral_le_of_norm_le hb.2 ?_
   (intervalIntegrable_const (c:=uniformCost) |>.add (hi.intervalIntegrable _ _))).trans ?_
 · filter_upwards [show ∀ᵐ x:ℝ ∂volume,x≠2 by
     rw [ae_iff]
     simp only [ne_eq,not_not]
     exact measure_singleton (2:ℝ)] with x he hx
   rw [Real.norm_eq_abs]
   exact cubic_point ht hl hu hr hx.1.le (lt_of_le_of_ne hx.2 he)
 rw [intervalIntegral.integral_add intervalIntegrable_const (hi.intervalIntegrable _ _),
   intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_mul_const]
 exact add_le_add (mul_le_mul_of_nonneg_right (by linarith [hb.1]) uniformCost_pos.le)
   (mul_le_mul_of_nonneg_right (decay_integral hp t) (zeroTotal_nn hp t))
def contourCost:=π+2/log 2*lambdaMass+1/log 2*lambdaMass+2*uniformCost+1
theorem contourCost_ge:uniformCost≤contourCost∧1≤contourCost:=by
 have:=lambdaMass_nn
 have:=uniformCost_pos
 have:=pi_pos
 have:=log_pos (by norm_num:(1:ℝ)<2)
 have h₁:0≤2/log 2*lambdaMass:=by positivity
 have h₂:0≤1/log 2*lambdaMass:=by positivity
 unfold contourCost
 constructor <;> linarith
theorem contour_horizontal {T t:ℝ} (ht:40≤T) (hl:400≤log T)
   (hu:t∈Ioc T (2*T)) (hr:regularHeight t) :
   |shiftedLift T t - cubicQ T t|≤contourCost+deltaShift T t*zeroTotal T t:=by
 have hp:1<T:=by linarith
 have hv:0<t:=by linarith [hu.1]
 have hb:=sigma_segment hp hl t
 have hi:=((zetaD_cont hv hr).mono (Icc_subset_Icc_left hb.1)).intervalIntegrable_of_Icc
   (μ:=volume) hb.2
 have hc:=dirichlet_cont T t
 have h:=integrated_error ht hl hu hr
 have hc':Continuous (fun x=> (cubicDirichlet T (gridPoint x t)).im):=
   Complex.continuous_im.comp hc
 rw [intervalIntegral.integral_add hi (hc'.intervalIntegrable _ _),
   interval_im hb.2 (hc.intervalIntegrable _ _),dirichlet_int,Complex.sub_im] at h
 have he:=(Complex.abs_im_le_norm _).trans (anti_east T t)
 rw [shiftedLift,cubicQ_eq,abs_le]
 unfold contourCost
 constructor <;> linarith only [abs_le.mp h,abs_le.mp he,abs_le.mp (east_lift hv.le)]
theorem cubic_contour {T:ℝ} (ht:40≤T) (hl:400≤log T) :
   cubicContourAt contourCost T:=by
 intro t hu hr
 obtain ⟨hc,hc'⟩:=contourCost_ge
 have hp:1<T:=by linarith
 have hv:=log_le_log (zero_lt_one.trans hp) hu.1.le
 have hd:=delta_pos hp t
 have he:1≤deltaShift T t*log t:=by
   refine le_trans ?_ (mul_le_mul_of_nonneg_left hv hd.le)
   rw [deltaShift,selbergSigma,add_sub_cancel_left,div_mul_cancel₀ _ (log_pos hp).ne']
   linarith [shift_lower T t]
 constructor
 · exact (cubic_at_shift ht hl hu hr).trans (hc.trans
     (le_mul_of_one_le_right (by linarith) (by linarith)))
 refine (contour_horizontal ht hl hu hr).trans ?_
 rw [mul_assoc contourCost,mul_add,mul_add]
 exact add_le_add (le_mul_of_one_le_right (by linarith) he)
   (le_mul_of_one_le_left (mul_nonneg hd.le (zeroTotal_nn hp t)) hc')
theorem eventual_cubic:∀ᶠ T in atTop,cubicContourAt contourCost T:=by
 filter_upwards [eventually_ge_atTop 40,tendsto_log_atTop.eventually_ge_atTop 400]
   with T ht hl using cubic_contour ht hl
theorem of_dyadic_only {B c:ℝ} (hb:0≤B) (hc:3/100<c) (hc':c≤1)
   (hd:∀ᶠ T in atTop,dyadicExcess B c T) :
   asymptoticallyNormal (fun n=> ordinate n - midpoint n) raw ∧
   asymptoticallyNormal (fun n=> Flog (ordinate n) - Flog (midpoint n)) width ∧
   asymptoticallyNormal (fun n=> ordinate n - phasePoint ((n:ℝ) - 3/2)) raw:=
 of_cubic_dyadic (zero_le_one.trans contourCost_ge.2) hb hc hc' hd eventual_cubic
theorem of_sixteenth {B:ℝ} (hb:0≤B)
   (hd:∀ᶠ T in atTop,dyadicExcess B (1/16) T) :
   asymptoticallyNormal (fun n=> ordinate n - midpoint n) raw ∧
   asymptoticallyNormal (fun n=> Flog (ordinate n) - Flog (midpoint n)) width ∧
   asymptoticallyNormal (fun n=> ordinate n - phasePoint ((n:ℝ) - 3/2)) raw:=
 of_dyadic_only hb (by norm_num) (by norm_num) hd
section
open Asymptotics
def wholeFraction (x:ℝ):=(x:ℂ) - ⌊x⌋₊
def unitJump:=(Ici (1:ℝ)).indicator (fun _=> (1:ℂ))
theorem floor_converges {s:ℂ} (hs:0<s.re):MellinConvergent floorError (-s):=by
 refine mellinConvergent_of_isBigO_rpow (a:=0) (b:=-s.re-1) ?_ ?_
   (by simpa) ?_ (by simp)
 · have hc:LocallyIntegrableOn (fun _:ℝ=> (1:ℝ)) (Ioi 0) volume:=
     continuous_const.locallyIntegrable.locallyIntegrableOn _
   exact hc.mono floorError_meas.aestronglyMeasurable
     (Eventually.of_forall fun x=> by simpa using floorError_bound x)
 · exact isBigO_of_le _ fun x=> by simpa using floorError_bound x
 · refine isBigO_iff.mpr ⟨1,?_⟩
   filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one:(0:ℝ)<1))]
     with x hx
   have hn:x ∉ Ioi (1:ℝ):=not_lt.mpr (le_of_lt hx)
   rw [floorError,indicator_of_notMem hn,norm_zero,one_mul]
   exact norm_nonneg _
theorem whole_mellin {s:ℂ} (hp:0<s.re) (hq:s.re<1) (hi:0<s.im) :
   HasMellin wholeFraction (-s) (-(riemannZeta s/s)):=by
 have h:=hasMellin_cpow_Ioc 1 (s:=-s) (by simp; linarith)
 have he:=hasMellin_add (floor_converges hp) h.1
 let F:=fun x=> floorError x+(Ioc (0:ℝ) 1).indicator (fun t=> (t:ℂ)^(1:ℂ)) x
 have ha:(fun x:ℝ=> (x:ℂ)^(-s-1)•F x)=ᵐ[volume.restrict (Ioi 0)]
     fun x:ℝ=> (x:ℂ)^(-s-1)•wholeFraction x:=by
   filter_upwards [ae_restrict_mem measurableSet_Ioi,
     show ∀ᵐ x:ℝ ∂volume.restrict (Ioi 0),x≠1 by
       rw [ae_iff]; simp only [ne_eq,not_not]; exact measure_singleton _] with x hx hn
   change 0<x at hx
   rcases hn.lt_or_gt with h | h
   · simp [F,wholeFraction,floorError,h.not_gt,hx,h.le,Nat.floor_eq_zero.mpr h]
   simp [F,wholeFraction,floorError,h,h.not_ge]
 refine ⟨Integrable.congr he.1 ha,(integral_congr_ae ha.symm).trans (he.2.trans ?_)⟩
 have hn:s≠0:=by intro e; simp [e] at hp
 rw [h.2,zeta_floor hp hi,mul_div_cancel_left₀ _ hn,show -s+1=-(s-1) by ring,div_neg]
 ring
theorem jump_mellin {s:ℂ} (hp:0<s.re):HasMellin unitJump (-s) (1/s):=by
 have he:(-s-1).re< -1:=by simp; linarith
 have h:Ici (1:ℝ) ⊆ Ioi (0:ℝ):=fun x hx=> show (0:ℝ)<x from lt_of_lt_of_le zero_lt_one hx
 simp_rw [HasMellin,mellin,MellinConvergent,unitJump,←indicator_smul,smul_eq_mul,mul_one,
   IntegrableOn,integrable_indicator_iff measurableSet_Ici,integral_indicator measurableSet_Ici]
 unfold IntegrableOn
 rw [Measure.restrict_restrict_of_subset h]
 constructor
 · exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr
     (integrableOn_Ioi_cpow_of_lt he zero_lt_one)
 rw [integral_Ici_eq_integral_Ioi,integral_Ioi_cpow_of_lt he zero_lt_one,
   Complex.ofReal_one,Complex.one_cpow,sub_add_cancel,neg_div_neg_eq]
def mollifier (S:Finset ℕ) (a:ℕ→ℝ) (s:ℂ):=
 ∑ d∈S,(a d:ℂ)/(d:ℂ)^s
def floorSum (S:Finset ℕ) (a:ℕ→ℝ) (x:ℝ):=
 ∑ d∈S,(-(a d:ℂ))*wholeFraction (x/d)
def mollifierError (S:Finset ℕ) (a:ℕ→ℝ) (x:ℝ):=floorSum S a x - unitJump x
theorem floor_sum_mellin {s:ℂ} (hp:0<s.re) (hq:s.re<1) (hi:0<s.im)
   (S:Finset ℕ) (a:ℕ→ℝ) (hs:0 ∉ S) :
   HasMellin (floorSum S a) (-s) (riemannZeta s*mollifier S a s/s):=by
 induction S using Finset.induction_on with
 | empty=> simp [HasMellin,MellinConvergent,mellin,floorSum,mollifier]
 | @insert d S hd ih=>
   have hn:0<(d:ℝ):=by
     exact_mod_cast Nat.pos_of_ne_zero (by rintro rfl; simp at hs)
   have h:=whole_mellin hp hq hi
   have ht:=hasMellin_const_smul ((MellinConvergent.comp_mul_left
     (inv_pos.mpr hn)).mpr h.1) (-(a d:ℂ))
   have hh:=ih (by simp_all)
   have he:=hasMellin_add ht.1 hh.1
   rw [ht.2,hh.2,mellin_comp_mul_left _ _ (inv_pos.mpr hn),h.2,neg_neg,
     Complex.ofReal_inv,Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hn.le]; exact pi_pos.ne),
     Complex.ofReal_natCast,smul_eq_mul,smul_eq_mul] at he
   have hv:floorSum (insert d S) a=fun x=>
       (-(a d:ℂ))*wholeFraction ((d:ℝ)⁻¹*x)+floorSum S a x:=by
     ext x
     simp only [floorSum,Finset.sum_insert hd,div_eq_inv_mul]
   rw [hv,mollifier,Finset.sum_insert hd]
   refine ⟨he.1,he.2.trans ?_⟩
   unfold mollifier
   ring
theorem mollifier_mellin {s:ℂ} (hp:0<s.re) (hq:s.re<1) (hi:0<s.im)
   (S:Finset ℕ) (a:ℕ→ℝ) (hs:0 ∉ S) :
   HasMellin (mollifierError S a) (-s) ((riemannZeta s*mollifier S a s - 1)/s):=by
 have h:=floor_sum_mellin hp hq hi S a hs
 have g:=jump_mellin hp
 have e:=hasMellin_sub h.1 g.1
 rw [h.2,g.2,←sub_div] at e
 exact e
def mellinDifference (A:ℝ→ℂ) (u x:ℝ):=A ((1+u)*x) - A x
theorem difference_mellin {s:ℂ} (hp:0<s.re) (hq:s.re<1) (hi:0<s.im)
   (S:Finset ℕ) (a:ℕ→ℝ) (hs:0 ∉ S) {u:ℝ} (hu:0≤u) :
   HasMellin (mellinDifference (mollifierError S a) u) (-s)
     ((((1+u:ℝ):ℂ)^s - 1)*(riemannZeta s*mollifier S a s - 1)/s):=by
 have h:=mollifier_mellin hp hq hi S a hs
 have h₁:0<1+u:=by linarith
 have he:=hasMellin_sub ((MellinConvergent.comp_mul_left h₁).mpr h.1) h.1
 rw [mellin_comp_mul_left _ _ h₁,neg_neg,h.2,smul_eq_mul] at he
 exact ⟨he.1,he.2.trans (by ring)⟩
theorem jump_difference {x u:ℝ} (hx:1≤x) (hu:0≤u) :
   unitJump ((1+u)*x) - unitJump x=0:=by
 have h:1≤(1+u)*x:=by nlinarith
 simp [unitJump,h,hx]
end
section
open scoped FourierTransform
theorem fourier_compat {f:ℝ→ℂ} (hf:Integrable f) (h₂:MemLp f 2) :
   𝓕 f=ᵐ[volume] (fun x=> (𝓕 (h₂.toLp f):Lp ℂ 2 (volume:Measure ℝ)) x):=by
 let F:=h₂.toLp f
 have hc:Continuous (𝓕 f):=VectorFourier.fourierIntegral_continuous
   (L:=innerₗ ℝ) continuous_fourierChar continuous_inner hf
 apply ae_eq_of_integral_contDiff_smul_eq hc.locallyIntegrable
   ((Lp.memLp (𝓕 F)).locallyIntegrable (by norm_num))
 intro g hg hs
 let G:SchwartzMap ℝ ℂ:=(hs.comp_left Complex.ofReal_zero).toSchwartzMap
   (Complex.ofRealCLM.contDiff.comp hg)
 have he:=congrArg (fun a=> a G) (Lp.fourier_toTemperedDistribution_eq F)
 rw [TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply,
   Lp.toTemperedDistribution_apply] at he
 change (∫ x,G x•𝓕 f x)=∫ x,G x•(𝓕 F) x
 rw [←he,SchwartzMap.fourier_coe]
 have hv:(∫ x,𝓕 (⇑G) x•f x)=∫ x,G x•𝓕 f x:=by
   simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L:=innerₗ ℝ)
     continuous_fourierChar continuous_inner G.integrable hf
 rw [←hv]
 apply integral_congr_ae
 filter_upwards [h₂.coeFn_toLp] with x hx
 rw [←hx]
theorem l2_complex (f:Lp ℂ 2 (volume:Measure ℝ)) :
   (∫ x,‖f x‖^2)=‖f‖^2:=by
 have he:=L2.inner_def (𝕜:=ℂ) f f
 simp only [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,←Complex.ofReal_pow] at he
 rw [integral_complex_ofReal] at he
 exact Complex.ofReal_injective he.symm
theorem fourier_energy {f:ℝ→ℂ} (hf:Integrable f) (h₂:MemLp f 2) :
   Integrable (fun x=> ‖𝓕 f x‖^2)∧(∫ x,‖𝓕 f x‖^2)=∫ x,‖f x‖^2:=by
 have he:=fourier_compat hf h₂
 have hh:=(Lp.memLp (𝓕 (h₂.toLp f))).ae_eq he.symm
 refine ⟨(memLp_two_iff_integrable_sq_norm hh.1).mp hh,?_⟩
 calc
   _=∫ x,‖(𝓕 (h₂.toLp f)) x‖^2:=integral_congr_ae (by
     filter_upwards [he] with x hx; rw [hx])
   _=∫ x,‖h₂.toLp f x‖^2:=by rw [l2_complex,l2_complex,Lp.norm_fourier_eq]
   _=_:=integral_congr_ae (by filter_upwards [h₂.coeFn_toLp] with x hx; rw [hx])
def logProfile (f:ℝ→ℂ) (σ u:ℝ):=exp (σ*u)•f (exp (-u))
def energyDensity (f:ℝ→ℂ) (σ x:ℝ):=x^(-2*σ-1)*‖f x‖^2
theorem log_substitution {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g:ℝ→E) :
   (IntegrableOn g (Ioi 0)↔Integrable (fun u=> exp (-u)•g (exp (-u)))) ∧
   (∫ x in Ioi 0,g x)=∫ u,exp (-u)•g (exp (-u)):=by
 let p (u:ℝ):=exp (-u)
 have hd:∀ u∈univ,HasDerivWithinAt p (-exp (-u)) univ u:=by
   intro u _
   simpa only [mul_neg_one] using ((hasDerivAt_neg u).exp.hasDerivWithinAt (s:=univ))
 have hi:InjOn p univ:=by
   intro u _ v _ h
   exact neg_injective (exp_injective h)
 have he:p '' univ=Ioi 0:=by
   change (Real.exp ∘ Neg.neg) '' univ=_
   rw [Set.image_comp,Set.image_univ_of_surjective neg_surjective,Set.image_univ,range_exp]
 rw [←he,integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd hi,
   integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hd hi]
 simp [p,abs_of_pos (exp_pos _)]
theorem profile_energy (f:ℝ→ℂ) (σ:ℝ) :
   (fun u=> exp (-u)•energyDensity f σ (exp (-u)))=fun u=> ‖logProfile f σ u‖^2:=by
 ext u
 rw [energyDensity,smul_eq_mul,logProfile,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _),
   mul_pow,Real.rpow_def_of_pos (exp_pos _),log_exp,←mul_assoc,←exp_add,sq (exp _),
   ← exp_add]
 ring_nf
theorem profile_integrable {f:ℝ→ℂ} {σ t:ℝ} (hm:Measurable f)
   (hf:MellinConvergent f (-gridPoint σ t)):Integrable (logProfile f σ):=by
 have hi:=(log_substitution _).1.mp hf
 have hh:Measurable (logProfile f σ):=by unfold logProfile; fun_prop
 refine hi.mono hh.aestronglyMeasurable (Eventually.of_forall fun u=> ?_)
 simp only [logProfile,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _),
   Complex.norm_cpow_eq_rpow_re_of_pos (exp_pos _),Complex.sub_re,Complex.neg_re,grid_re,
   Complex.one_re,Real.rpow_def_of_pos (exp_pos _),log_exp,←mul_assoc,←exp_add]
 exact le_of_eq (by ring_nf)
theorem mellin_energy {f:ℝ→ℂ} {σ t:ℝ} (hm:Measurable f)
   (hf:MellinConvergent f (-gridPoint σ t)) (he:IntegrableOn (energyDensity f σ) (Ioi 0)) :
   Integrable (fun y=> ‖mellin f (-gridPoint σ y)‖^2) ∧
   (∫ y,‖mellin f (-gridPoint σ y)‖^2)=2*π*∫ x in Ioi 0,energyDensity f σ x:=by
 have hi:=profile_integrable hm hf
 have h:=log_substitution (energyDensity f σ)
 rw [profile_energy] at h
 have h₂:=(memLp_two_iff_integrable_sq_norm hi.1).mpr (h.1.mp he)
 obtain ⟨hF,eq⟩:=fourier_energy hi h₂
 have hp:0<2*π:=by positivity
 have hh (y:ℝ):mellin f (-gridPoint σ y)=𝓕 (logProfile f σ) (y/(-(2*π))):=by
   rw [mellin_eq_fourier,Complex.neg_re,grid_re,neg_neg,Complex.neg_im,grid_im,div_neg,neg_div]
   rfl
 simp only [hh]
 refine ⟨hF.comp_div (neg_ne_zero.mpr hp.ne'),?_⟩
 rw [Measure.integral_comp_div (fun x=> ‖𝓕 (logProfile f σ) x‖^2),abs_neg,abs_of_pos hp,
   smul_eq_mul,eq,h.2]
theorem measurable_difference (S:Finset ℕ) (a:ℕ→ℝ) (u:ℝ) :
   Measurable (mellinDifference (mollifierError S a) u):=by
 have hm:Measurable (mollifierError S a):=by
   apply Measurable.sub
   · unfold floorSum wholeFraction
     fun_prop
   exact measurable_const.indicator measurableSet_Ici
 exact (hm.comp (measurable_const.mul measurable_id)).sub hm
theorem difference_energy {σ t:ℝ} (hp:0<σ) (hq:σ<1) (hi:0<t)
   (S:Finset ℕ) (a:ℕ→ℝ) (hs:0 ∉ S) {u:ℝ} (hu:0≤u)
   (he:IntegrableOn (energyDensity (mellinDifference (mollifierError S a) u) σ) (Ioi 0)) :
   (∫ y,‖mellin (mellinDifference (mollifierError S a) u) (-gridPoint σ y)‖^2) =
     2*π*∫ x in Ioi 0,energyDensity (mellinDifference (mollifierError S a) u) σ x:=
 (mellin_energy (measurable_difference S a u) (difference_mellin (s:=gridPoint σ t)
   (by rwa [grid_re]) (by rwa [grid_re]) (by rwa [grid_im]) S a hs hu).1 he).2
end
theorem dilation_phase {T t u:ℝ} (ht:1≤T) (hy:t∈Icc T (4*T))
   (hu:u∈Icc (1/(4*T)) (1/(2*T))) :
   log (1+u)*t∈Icc (1/8:ℝ) 2:=by
 have hp:0<T:=by linarith
 have hl:=(div_le_iff₀ (by positivity:0<4*T)).mp hu.1
 have hh:=(le_div_iff₀ (by positivity:0<2*T)).mp hu.2
 have hn:0<u:=lt_of_lt_of_le (by positivity) hu.1
 have hx:u≤1:=by nlinarith
 have he:u/2≤log (1+u):=by
   refine le_trans ?_ (one_sub_inv_le_log_of_pos (by positivity:0<1+u))
   field_simp
   nlinarith
 have h:=log_le_sub_one_of_pos (by positivity:0<1+u)
 constructor
 · exact le_trans (by linarith:1/8≤u/2*T) (mul_le_mul he hy.1 hp.le (by linarith))
 exact le_trans (mul_le_mul (by linarith:log (1+u)≤u) hy.2
   (hp.le.trans hy.1) hn.le) (by linarith)
theorem phase_sine {x:ℝ} (hx:x∈Icc (1/8:ℝ) 2):1/16≤ sin x:=by
 have h (v:ℝ) (hv:1/8≤v) (hv':v≤π/2):1/16≤ sin v:=by
   refine le_trans ?_ (mul_le_sin (by linarith) hv')
   rw [div_mul_eq_mul_div,le_div_iff₀ pi_pos]
   linarith [pi_lt_four]
 rcases le_total x (π/2) with he | he
 · exact h x hx.1 he
 rw [←sin_pi_sub x]
 exact h _ (by linarith [hx.2,pi_gt_three]) (by linarith)
theorem dilation_lower {T t u σ:ℝ} (ht:1≤T) (hy:t∈Icc T (4*T))
   (hu:u∈Icc (1/(4*T)) (1/(2*T))) (hs:0≤σ) :
   1/16≤‖((1+u:ℝ):ℂ)^gridPoint σ t - 1‖:=by
 have hp:0<T:=by linarith
 have hn:0<u:=lt_of_lt_of_le (by positivity) hu.1
 refine le_trans ?_ (Complex.im_le_norm _)
 rw [Complex.sub_im,Complex.one_im,sub_zero,
   Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
   ← Complex.ofReal_log (by positivity),Complex.exp_im,Complex.mul_im,Complex.mul_re,
   Complex.ofReal_re,Complex.ofReal_im,grid_im,grid_re,zero_mul,zero_mul,add_zero,sub_zero]
 have h:=phase_sine (dilation_phase ht hy hu)
 exact h.trans (le_mul_of_one_le_left (by linarith)
   (one_le_exp_iff.mpr (mul_nonneg (log_nonneg (by linarith)) hs)))
def mollifiedSquare (S:Finset ℕ) (a:ℕ→ℝ) (σ t:ℝ):=
 ‖riemannZeta (gridPoint σ t)*mollifier S a (gridPoint σ t) - 1‖^2
def diffEnergy (S:Finset ℕ) (a:ℕ→ℝ) (u σ:ℝ):=
 energyDensity (mellinDifference (mollifierError S a) u) σ
theorem dilation_square {T t u σ:ℝ} (ht:1≤T) (hy:t∈Icc T (4*T))
   (hu:u∈Icc (1/(4*T)) (1/(2*T))) (hp:0<σ) (hq:σ<1)
   (S:Finset ℕ) (a:ℕ→ℝ) (hs:0 ∉ S) :
   mollifiedSquare S a σ t≤(80*T)^2 *
     ‖mellin (mellinDifference (mollifierError S a) u) (-gridPoint σ t)‖^2:=by
 have hv:0<T:=by linarith
 have hi:0<t:=hv.trans_le hy.1
 have hn:0≤u:=le_trans (by positivity) hu.1
 have hz:0<‖gridPoint σ t‖:=hi.trans_le (by
   simpa only [grid_im] using Complex.im_le_norm (gridPoint σ t))
 have hb:‖gridPoint σ t‖≤5*T:=by
   refine (norm_add_le _ _).trans ?_
   rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
     Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp,abs_of_pos hi]
   linarith [hy.2]
 have he:=difference_mellin (s:=gridPoint σ t) (by rwa [grid_re]) (by rwa [grid_re])
   (by rwa [grid_im]) S a hs hn
 rw [he.2,norm_div,norm_mul,←mul_pow]
 apply pow_le_pow_left₀ (norm_nonneg _)
 rw [←mul_div_assoc,le_div_iff₀ hz]
 have hd:=dilation_lower ht hy hu hp.le
 rw [←mul_assoc,mul_comm _ ‖gridPoint σ t‖]
 exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
theorem mollifier_l2 {T u σ:ℝ} (ht:1≤T) (hu:u∈Icc (1/(4*T)) (1/(2*T)))
   (hp:0<σ) (hq:σ<1) (S:Finset ℕ) (a:ℕ→ℝ) (hs:0 ∉ S)
   (he:IntegrableOn (diffEnergy S a u σ) (Ioi 0)) :
   IntegrableOn (mollifiedSquare S a σ) (Ioc T (4*T)) ∧
   (∫ t in Ioc T (4*T),mollifiedSquare S a σ t) ≤
     (80*T)^2*(2*π*∫ x in Ioi 0,diffEnergy S a u σ x):=by
 have hv:0<T:=by linarith
 have hn:0≤u:=le_trans (by positivity) hu.1
 have h:=difference_mellin (s:=gridPoint σ T) (by rwa [grid_re]) (by rwa [grid_re])
   (by rwa [grid_im]) S a hs hn
 obtain ⟨hi,eq⟩:=mellin_energy (measurable_difference S a u) h.1 he
 have hm:Measurable (mollifiedSquare S a σ):=by
   unfold mollifiedSquare mollifier gridPoint
   have hz:Measurable riemannZeta:=by
     exact measurable_of_continuousOn_compl_singleton 1 fun _ h=>
       (differentiableAt_riemannZeta h).continuousAt.continuousWithinAt
   fun_prop
 have hj:=(hi.const_mul ((80*T)^2)).integrableOn (s:=Ioc T (4*T))
 have hb:=fun t (hy:t∈Ioc T (4*T))=> dilation_square ht (Ioc_subset_Icc_self hy) hu hp hq S a hs
 have ha:IntegrableOn (mollifiedSquare S a σ) (Ioc T (4*T)):=by
   refine hj.mono' hm.aestronglyMeasurable ?_
   filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hy
   rw [Real.norm_eq_abs,abs_of_nonneg (by unfold mollifiedSquare; positivity)]
   exact hb t hy
 refine ⟨ha,(integral_mono_ae ha hj ?_).trans ?_⟩
 · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hy using hb t hy
 rw [integral_const_mul,diffEnergy,←eq]
 exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hi
   (Eventually.of_forall fun _=> sq_nonneg _)) (sq_nonneg _)
theorem mean_of_difference {T σ B:ℝ} (ht:1≤T) (hp:0<σ) (hq:σ<1)
   (S:Finset ℕ) (a:ℕ→ℝ) (hs:0 ∉ S)
   (h:∃ u∈Icc (1/(4*T)) (1/(2*T)),IntegrableOn (diffEnergy S a u σ) (Ioi 0) ∧
     (∫ x in Ioi 0,diffEnergy S a u σ x)≤B/T*exp (-(1/8)*(σ-1/2)*log T)) :
   (∫ t in Ioc T (4*T),mollifiedSquare S a σ t) ≤
     (12800*π*B)*T*exp (-(1/8)*(σ-1/2)*log T):=by
 obtain ⟨u,hu,hi,he⟩:=h
 have hp':0<T:=by linarith
 exact (mollifier_l2 ht hu hp hq S a hs hi).2.trans
   ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
     (by positivity:0≤2*π)) (sq_nonneg _)).trans_eq (by field_simp; ring))
section
open ArithmeticFunction
def mollifierLength (T:ℝ):=T^(1/8:ℝ)
def sieveRange (z:ℝ):=Finset.Icc 1 ⌊z⌋₊
def sieveWeight (z:ℝ) (d:ℕ):=
 (moebius d:ℝ)*(if (d:ℝ)≤√z then 1 else
   if (d:ℝ)≤z then 2*log (z/d)/log z else 0)
def sieveCoeff (z:ℝ) (n:ℕ):=∑ d∈n.divisors,sieveWeight z d
theorem sieveRange_mem {z:ℝ} (hz:0≤z) {d:ℕ} :
   d∈sieveRange z↔0<d∧(d:ℝ)≤z:=by
 rw [sieveRange,Finset.mem_Icc,Nat.le_floor_iff hz]
 rfl
theorem sieveRange_zero (z:ℝ):0 ∉ sieveRange z:=by simp [sieveRange]
theorem sieve_low {z:ℝ} {d:ℕ} (hd:(d:ℝ)≤√z) :
   sieveWeight z d=moebius d:=by simp [sieveWeight,hd]
theorem sieve_high {z:ℝ} (hz:1<z) {d:ℕ} (hd:d ∉ sieveRange z) :
   sieveWeight z d=0:=by
 by_cases h:d=0
 · simp [h,sieveWeight]
 have hh:z<d:=lt_of_not_ge fun he=>
   hd ((sieveRange_mem (by linarith)).mpr ⟨Nat.pos_of_ne_zero h,he⟩)
 have hx:√z≤z:=by nlinarith [sq_sqrt (by linarith:0≤z)]
 simp [sieveWeight,hh.not_ge,(hx.trans_lt hh).not_ge]
theorem sieve_bound {z:ℝ} (hz:1<z) (d:ℕ):|sieveWeight z d|≤1:=by
 have hμ:|(moebius d:ℝ)|≤1:=by exact_mod_cast (abs_moebius_le_one (n:=d))
 have hp:0<z:=by linarith
 rw [sieveWeight,abs_mul]
 refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans hμ
 split
 · norm_num
 rename_i h
 split
 · rename_i he
   have hd:=(sqrt_pos.mpr hp).trans (lt_of_not_ge h)
   have hl:=log_pos hz
   have hn:=log_nonneg ((one_le_div hd).mpr he)
   rw [abs_of_nonneg (by positivity),div_le_iff₀ hl,log_div hp.ne' hd.ne']
   have hh:=log_le_log (sqrt_pos.mpr hp) (le_of_not_ge h)
   rw [log_sqrt hp.le] at hh
   linarith
 norm_num
def logCut (z:ℝ) (d:ℕ):=max 0 (log z - Real.log d)
theorem sieve_log {z:ℝ} (hz:1<z) {d:ℕ} (hd:0<d) :
   sieveWeight z d=2/log z *
     ((moebius d:ℝ)*logCut z d - (moebius d:ℝ)*logCut (√z) d):=by
 have hp:0<z:=by linarith
 have hn:0<(d:ℝ):=by exact_mod_cast hd
 have hl:=log_pos hz
 have hx:√z≤z:=by nlinarith [sq_sqrt hp.le]
 unfold sieveWeight logCut
 split
 · rename_i he
   rw [max_eq_right (sub_nonneg.mpr (log_le_log hn (he.trans hx))),
     max_eq_right (sub_nonneg.mpr (log_le_log hn he)),log_sqrt hp.le]
   field_simp
   ring
 rename_i he
 rw [max_eq_left (sub_nonpos.mpr (log_le_log (sqrt_pos.mpr hp) (le_of_not_ge he)))]
 split
 · rename_i hh
   rw [max_eq_right (sub_nonneg.mpr (log_le_log hn hh)),log_div hp.ne' hn.ne']
   ring
 rename_i hh
 rw [max_eq_left (sub_nonpos.mpr (log_le_log hp (le_of_not_ge hh)))]
 ring
theorem mu_divisors (n:ℕ) :
   ∑ d∈n.divisors,(moebius d:ℝ)=if n=1 then 1 else 0:=by
 have h:=congrArg (fun f:ArithmeticFunction ℤ=> f n) coe_zeta_mul_moebius
 change (↑zeta*moebius) n=(1:ArithmeticFunction ℤ) n at h
 rw [coe_zeta_mul_apply,one_apply] at h
 split <;> rename_i he <;> simp [he] at h ⊢
 exact_mod_cast h
theorem sieve_cancel {z:ℝ} {n:ℕ} (hn:(n:ℝ)≤√z) :
   sieveCoeff z n=if n=1 then 1 else 0:=by
 rw [←mu_divisors]
 exact Finset.sum_congr rfl fun d hd=> sieve_low ((Nat.cast_le.mpr (Nat.divisor_le hd)).trans hn)
theorem sieve_reindex {z:ℝ} (hz:1<z) (n:ℕ) (hn:0<n) :
   (∑ d∈sieveRange z,if d∣n then sieveWeight z d else 0)=sieveCoeff z n:=by
 rw [←Finset.sum_filter,sieveCoeff]
 apply Finset.sum_subset
 · intro d hd
   exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2,hn.ne'⟩
 intro d hd h
 exact sieve_high hz (fun he=> h (Finset.mem_filter.mpr ⟨he,(Nat.mem_divisors.mp hd).1⟩))
theorem length_log {T:ℝ} (ht:1<T):1< mollifierLength T ∧
   log (mollifierLength T)=log T/8∧mollifierLength T^4≤T:=by
 have hp:=zero_lt_one.trans ht
 have he:1< mollifierLength T:=Real.one_lt_rpow ht (by norm_num:(0:ℝ)<1/8)
 have hl:log (mollifierLength T)=log T/8:=by
   rw [mollifierLength,log_rpow hp]; ring
 refine ⟨he,hl,(log_le_log_iff (pow_pos (zero_lt_one.trans he) _) hp).mp ?_⟩
 rw [log_pow,hl]
 push_cast
 linarith [log_pos ht]
theorem sieve_one {z:ℝ} (hz:1<z):sieveCoeff z 1=1:=by
 have h:((1:ℕ):ℝ)≤√z:=by
   rw [Nat.cast_one,le_sqrt (by norm_num) (by linarith)]
   linarith
 simpa using sieve_cancel h
end
section
open ArithmeticFunction (moebius)
theorem range_multiples {Y:ℝ} (hy:0<Y) {d:ℕ} (hd:0<d) (f:ℕ→ℝ) :
   ∑ m∈sieveRange (Y/d),f (d*m) =
     ∑ n∈sieveRange Y,if d∣n then f n else 0:=by
 have hp:0<(d:ℝ):=by exact_mod_cast hd
 rw [←Finset.sum_filter]
 refine Finset.sum_bij (fun m _=> d*m) ?_ (fun _ _ _ _ h=> Nat.eq_of_mul_eq_mul_left hd h)
   ?_ (fun _ _=> rfl)
 · intro m hm
   obtain ⟨h,h'⟩:=(sieveRange_mem (by positivity)).mp hm
   exact Finset.mem_filter.mpr ⟨(sieveRange_mem hy.le).mpr ⟨Nat.mul_pos hd h,
     by rw [Nat.cast_mul]; exact (le_div_iff₀' hp).mp h'⟩,dvd_mul_right _ _⟩
 intro n hn
 obtain ⟨hn,⟨m,rfl⟩⟩:=Finset.mem_filter.mp hn
 obtain ⟨h,h'⟩:=(sieveRange_mem hy.le).mp hn
 rw [Nat.cast_mul] at h'
 exact ⟨m,(sieveRange_mem (by positivity)).mpr
   ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at h),(le_div_iff₀' hp).mpr h'⟩,rfl⟩
theorem mu_hyperbola {Y:ℝ} (hy:1≤Y) (f:ℕ→ℝ) :
   ∑ d∈sieveRange Y,(moebius d:ℝ)*(∑ m∈sieveRange (Y/d),f (d*m))=f 1:=by
 have hp:=zero_lt_one.trans_le hy
 have he:∀ d∈sieveRange Y,(moebius d:ℝ)*(∑ m∈sieveRange (Y/d),f (d*m)) =
     ∑ n∈sieveRange Y,(if d∣n then (moebius d:ℝ) else 0)*f n:=by
   intro d hd
   rw [range_multiples hp ((sieveRange_mem hp.le).mp hd).1,Finset.mul_sum]
   exact Finset.sum_congr rfl fun n _=> by split <;> simp
 rw [Finset.sum_congr rfl he,Finset.sum_comm]
 have hh (n) (hn:n∈sieveRange Y) :
     (∑ d∈sieveRange Y,(if d∣n then (moebius d:ℝ) else 0)*f n) =
     if n=1 then f 1 else 0:=by
   obtain ⟨h,h'⟩:=(sieveRange_mem hp.le).mp hn
   have heq:(sieveRange Y).filter (·∣n)=n.divisors:=by
     ext d
     rw [Finset.mem_filter,sieveRange_mem hp.le,Nat.mem_divisors]
     exact ⟨fun hh=> ⟨hh.2,h.ne'⟩,fun hh=>
       ⟨⟨Nat.pos_of_dvd_of_pos hh.1 h,(Nat.cast_le.mpr (Nat.le_of_dvd h hh.1)).trans h'⟩,hh.1⟩⟩
   rw [←Finset.sum_mul,←Finset.sum_filter,heq,mu_divisors]
   split <;> simp_all
 rw [Finset.sum_congr rfl hh,Finset.sum_ite_eq']
 simp [sieveRange_mem hp.le,hy]
theorem mu_harmonic {Y:ℝ} (hy:1≤Y) :
   ∑ d∈sieveRange Y,(moebius d:ℝ)/d*harmonic ⌊Y/d⌋₊=1:=by
 have h:=mu_hyperbola hy (fun n=> (n:ℝ)⁻¹)
 simp only [Nat.cast_one,inv_one] at h
 refine Eq.trans (Finset.sum_congr rfl ?_) h
 intro d _
 rw [harmonic_eq_sum_Icc,Rat.cast_sum,Finset.mul_sum,Finset.mul_sum]
 refine Finset.sum_congr rfl fun m _=> ?_
 push_cast
 simp only [mul_inv,div_eq_mul_inv,mul_assoc]
theorem mu_reciprocal {Y:ℝ} (hy:1≤Y) :
   |∑ d∈sieveRange Y,(moebius d:ℝ)/d|≤2:=by
 have hp:=zero_lt_one.trans_le hy
 have h:=mu_hyperbola hy (fun _=> 1)
 simp only [Finset.sum_const,nsmul_eq_mul,mul_one,sieveRange,Nat.card_Icc,
   Nat.add_sub_cancel] at h
 change ∑ d∈sieveRange Y,(moebius d:ℝ)*⌊Y/d⌋₊=1 at h
 have he:|(∑ d∈sieveRange Y,(moebius d:ℝ)/d)*Y - 1|≤Y:=by
   conv_lhs=> rhs; rhs; rw [←h]
   rw [Finset.sum_mul,←Finset.sum_sub_distrib]
   refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (b:=∑ _d∈sieveRange Y,(1:ℝ)) ?_ ?_)
   · refine Finset.sum_le_sum fun d _=> ?_
     have hm:|(moebius d:ℝ)|≤1:=by
       exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
     rw [div_mul_eq_mul_div,mul_div_assoc,←mul_sub,abs_mul,
       abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (by positivity:0≤Y/d)))]
     exact mul_le_one₀ hm (sub_nonneg.mpr (Nat.floor_le (by positivity)))
       (by linarith [Nat.lt_floor_add_one (Y/d)])
   simpa [sieveRange,Nat.card_Icc] using Nat.floor_le hp.le
 rw [abs_le] at he ⊢
 constructor
 · exact (mul_le_mul_iff_left₀ hp).mp (by linarith)
 exact (mul_le_mul_iff_left₀ hp).mp (by linarith)
theorem harmonic_floor_error {x:ℝ} (hx:1≤x) :
   |log x - (harmonic ⌊x⌋₊:ℝ)+eulerMascheroniConstant|≤2/x:=by
 let n:=⌊x⌋₊
 have hn:1≤n:=Nat.le_floor (by simpa)
 have h₁:(1:ℝ)≤n:=by exact_mod_cast hn
 have hp:0<(n:ℝ):=by linarith
 have h₂:(n:ℝ)≤x:=Nat.floor_le (by linarith)
 have h₃:x<n+1:=Nat.lt_floor_add_one _
 have ha:=eulerMascheroniSeq_lt_eulerMascheroniConstant n
 have hb:=eulerMascheroniConstant_lt_eulerMascheroniSeq' n
 rw [eulerMascheroniSeq] at ha
 rw [eulerMascheroniSeq',if_neg (by omega)] at hb
 have he:=log_le_sub_one_of_pos (by positivity:0<((n:ℝ)+1)/n)
 rw [log_div (by positivity) hp.ne'] at he
 have hi:log (n+1:ℝ) - log n≤2/x:=by
   refine he.trans ?_
   have h:0<x:=by linarith
   field_simp
   linarith
 rw [abs_le]
 change -(2/x)≤log x - (harmonic n:ℝ)+_∧_
 constructor <;> linarith [log_le_log hp h₂,log_le_log (by linarith:0<x) h₃.le]
def muLog (Y:ℝ):=
 ∑ d∈sieveRange Y,(moebius d:ℝ)/d*log (Y/d)
theorem mu_log_bound {Y:ℝ} (hy:1≤Y):|muLog Y|≤5:=by
 let γ:=eulerMascheroniConstant
 let R:=∑ d∈sieveRange Y,(moebius d:ℝ)/d
 have hp:=zero_lt_one.trans_le hy
 have hg:|γ|≤1:=abs_le.mpr ⟨by unfold γ; linarith [one_half_lt_eulerMascheroniConstant],
   by unfold γ; linarith [eulerMascheroniConstant_lt_two_thirds]⟩
 have hh:|R*γ|≤2:=by
   rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hg).trans (mu_reciprocal hy)
 have he:|muLog Y - 1+R*γ|≤2:=by
   unfold muLog R
   rw [←mu_harmonic hy,Finset.sum_mul,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
   refine (Finset.abs_sum_le_sum_abs _ _).trans
     (le_trans (b:=∑ _d∈sieveRange Y,2/Y) ?_ ?_)
   · refine Finset.sum_le_sum fun d hd=> ?_
     obtain ⟨hd,hd'⟩:=(sieveRange_mem hp.le).mp hd
     have hn:0<(d:ℝ):=by exact_mod_cast hd
     have hm:|(moebius d:ℝ)|≤1:=by
       exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
     rw [←mul_sub,←mul_add,abs_mul,abs_div,abs_of_pos hn]
     exact (mul_le_mul (div_le_div_of_nonneg_right hm hn.le)
       (harmonic_floor_error ((one_le_div hn).mpr hd')) (abs_nonneg _)
       (by positivity)).trans_eq (by field_simp)
   simp only [Finset.sum_const,nsmul_eq_mul,sieveRange,Nat.card_Icc,Nat.add_sub_cancel]
   exact (mul_le_mul_of_nonneg_right (Nat.floor_le hp.le)
     (by positivity:0≤2/Y)).trans_eq (mul_div_cancel₀ _ hp.ne')
 rw [abs_le]
 constructor <;> linarith [abs_le.mp he,abs_le.mp hh]
end
section
open ArithmeticFunction (moebius)
def muPiece (F:ℝ→ℝ) (q:ℕ) (Y:ℝ) (d:ℕ):=
 if q∣d then (moebius d:ℝ)/d*F (Y/d) else 0
def muTail (F:ℝ→ℝ) (q:ℕ) (Y:ℝ):=∑ d∈sieveRange Y,muPiece F q Y d
theorem mu_sq_zero {p d:ℕ} (hp:p.Prime) (hd:p*p∣d):moebius d=0:=
 ArithmeticFunction.moebius_eq_zero_of_not_squarefree
   (fun hs=> Nat.squarefree_iff_prime_squarefree.mp hs p hp hd)
theorem mu_piece_step (F:ℝ→ℝ) (Y:ℝ) {p q:ℕ} (hp:p.Prime) (hq:¬ p∣q) (d:ℕ) :
   muPiece F (p*q) Y (p*d)=((p:ℝ)⁻¹) *
     (muPiece F (p*q) (Y/p) d - muPiece F q (Y/p) d):=by
 have hc:=hp.coprime_iff_not_dvd.mpr hq
 have he:p*q∣d↔p∣d∧q∣d:=
   ⟨fun h=> ⟨dvd_trans (dvd_mul_right _ _) h,dvd_trans (dvd_mul_left _ _) h⟩,
     fun h=> hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
 simp only [muPiece,Nat.mul_dvd_mul_iff_left hp.pos,he]
 by_cases hd:p∣d
 · simp [hd,mu_sq_zero hp (mul_dvd_mul_left p hd)]
 have h:=ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
   (hp.coprime_iff_not_dvd.mpr hd)
 simp only [hd,false_and,if_false,h,ArithmeticFunction.moebius_apply_prime hp,Nat.cast_mul,
   Int.cast_mul,Int.cast_neg,Int.cast_one,div_div]
 split <;> ring
theorem mu_tail_step (F:ℝ→ℝ) {Y:ℝ} (hy:0<Y) {p q:ℕ} (hp:p.Prime)
   (hq:¬p∣q):muTail F (p*q) Y =
   (p:ℝ)⁻¹*(muTail F (p*q) (Y/p) - muTail F q (Y/p)):=by
 have h:=range_multiples hy hp.pos (muPiece F (p*q) Y)
 have he (d:ℕ):(if p∣d then muPiece F (p*q) Y d else 0)=muPiece F (p*q) Y d:=by
   split
   · rfl
   rename_i hn
   exact (if_neg (fun e:p*q∣d=> hn (dvd_trans (dvd_mul_right _ _) e))).symm
 simp only [he,mu_piece_step F Y hp hq,←Finset.mul_sum,Finset.sum_sub_distrib] at h
 exact h.symm
theorem tail_factor {p q:ℕ} (hp:p.Prime) (hq:¬p∣q) (hn:0<q) :
   (p:ℝ)⁻¹*(5/((p*q).totient:ℝ)+5/(q.totient:ℝ))=5/((p*q).totient:ℝ):=by
 have hi:(1:ℝ)<p:=by exact_mod_cast hp.one_lt
 have hh:0<(q.totient:ℝ):=by exact_mod_cast Nat.totient_pos.mpr hn
 rw [Nat.totient_mul_of_prime_of_not_dvd hp hq,Nat.cast_mul,Nat.cast_sub hp.one_lt.le,Nat.cast_one]
 have hp':0<(p:ℝ):=by linarith
 have hs:(p:ℝ)-1≠0:=by linarith
 field_simp
 ring
theorem tail_uniform (F:ℝ→ℝ) (hF:∀ Y,1≤Y→|muTail F 1 Y|≤5)
   (Y:ℝ) (q:ℕ) (hq:0<q):|muTail F q Y|≤5/(q.totient:ℝ):=by
 suffices ∀ n:ℕ,∀ X:ℝ,⌊X⌋₊≤n→∀ k:ℕ,0<k →
     |muTail F k X|≤5/(k.totient:ℝ) from this _ Y le_rfl q hq
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih=>
   intro X hx k hk
   by_cases hl:1≤X
   · by_cases he:k=1
     · simpa [he] using hF X hl
     obtain ⟨p,hp,m,hkm⟩:=Nat.exists_prime_and_dvd he
     subst k
     by_cases hm:p∣m
     · have hz:muTail F (p*m) X=0:=by
         refine Finset.sum_eq_zero fun d _=> ?_
         have hh:p*m∣d→moebius d=0:=
           fun h=> mu_sq_zero hp (dvd_trans (mul_dvd_mul_left p hm) h)
         unfold muPiece
         split
         · rename_i h; simp [hh h]
         rfl
       rw [hz,abs_zero]
       positivity
     have hm':0< m:=Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
     have hp':(2:ℝ)≤p:=by exact_mod_cast hp.two_le
     have h₀:0<(p:ℝ):=by linarith
     have h₁:1≤⌊X⌋₊:=Nat.le_floor (by simpa)
     have h₂:⌊X/p⌋₊<n:=by
       refine lt_of_lt_of_le ((Nat.floor_lt (div_nonneg (by linarith) h₀.le)).mpr ?_) hx
       rw [div_lt_iff₀ h₀]
       nlinarith [Nat.lt_floor_add_one X,show (1:ℝ)≤⌊X⌋₊ by exact_mod_cast h₁]
     rw [mu_tail_step F (by linarith) hp hm,abs_mul,abs_of_pos (inv_pos.mpr h₀)]
     refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
       (add_le_add (ih _ h₂ _ le_rfl _ hk) (ih _ h₂ _ le_rfl _ hm'))) (by positivity)).trans_eq ?_
     exact tail_factor hp hm hm'
   have he:sieveRange X=∅:=by simp [sieveRange,Nat.floor_eq_zero.mpr (lt_of_not_ge hl)]
   rw [muTail,he,Finset.sum_empty,abs_zero]
   positivity
theorem mu_log_tail (Y:ℝ) {q:ℕ} (hq:0<q) :
   |muTail log q Y|≤5/(q.totient:ℝ):=by
 refine tail_uniform _ ?_ Y q hq
 exact fun X hx=> by simpa [muTail,muPiece,muLog] using mu_log_bound hx
theorem mu_plain_tail (Y:ℝ) {q:ℕ} (hq:0<q) :
   |muTail (fun _=> 1) q Y|≤5/(q.totient:ℝ):=by
 refine tail_uniform _ ?_ Y q hq
 intro X hx
 simpa [muTail,muPiece] using (mu_reciprocal hx).trans (by norm_num:(2:ℝ)≤5)
theorem mu_log_prefix {X Y:ℝ} (hx:1≤X) (hy:X≤Y) {q:ℕ} (hq:0<q) :
   |∑ d∈sieveRange X,muPiece log q Y d|≤5/(q.totient:ℝ)*(1+log Y):=by
 have hp:=zero_lt_one.trans_le hx
 have hy':=hp.trans_le hy
 have he:∑ d∈sieveRange X,muPiece log q Y d =
     muTail log q X+muTail (fun _=> 1) q X*(log Y-log X):=by
   rw [muTail,muTail,Finset.sum_mul,←Finset.sum_add_distrib]
   refine Finset.sum_congr rfl fun d hd=> ?_
   have hn:(d:ℝ)≠0:=Nat.cast_ne_zero.mpr ((sieveRange_mem hp.le).mp hd).1.ne'
   simp only [muPiece,log_div hp.ne' hn,log_div hy'.ne' hn]
   split <;> ring
 rw [he,mul_add,mul_one]
 refine (abs_add_le _ _).trans (add_le_add (mu_log_tail _ hq) ?_)
 rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (log_le_log hp hy))]
 exact mul_le_mul (mu_plain_tail X hq) (sub_le_self _ (log_nonneg hx))
   (sub_nonneg.mpr (log_le_log hp hy)) (by positivity)
end
def abelKernel (Y δ x:ℝ):=x^(-δ)*(2*δ+δ^2*(log Y-log x))/x
def abelPrimitive (Y δ d x:ℝ):=
 -(x^(-δ))*(log Y-log d+δ*(log x-log d)*(log Y-log x))
theorem abel_deriv (Y δ d:ℝ) {x:ℝ} (hx:0<x) :
   HasDerivAt (abelPrimitive Y δ d) (abelKernel Y δ x*(log x-log d)) x:=by
 have hl:=Real.hasDerivAt_log hx.ne'
 have hp:=Real.hasDerivAt_rpow_const (p:=-δ) (Or.inl hx.ne')
 convert! hp.neg.mul ((((hl.sub_const (log d)).const_mul δ).mul
   (hl.const_sub (log Y))).const_add (log Y-log d)) using 1
 simp only [Pi.mul_apply,Pi.neg_apply]
 rw [rpow_sub_one hx.ne']
 unfold abelKernel
 field_simp
 ring
theorem abel_cont (Y δ:ℝ) (d:ℕ) :
   ContinuousOn (fun x=> abelKernel Y δ x*logCut x d) (Ioi 0):=by
 intro x hx
 have hp:0<x:=hx
 apply ContinuousAt.continuousWithinAt
 unfold abelKernel logCut
 fun_prop (disch:=first | exact hp.ne' | exact Or.inl hp.ne')
theorem abel_cut {Y:ℝ} (δ:ℝ) {d:ℕ} (hd:1≤(d:ℝ)) (hy:(d:ℝ)≤Y) :
   (∫ x in (1:ℝ)..Y,abelKernel Y δ x*logCut x d) =
     (d:ℝ)^(-δ)*logCut Y d - Y^(-δ)*logCut Y d:=by
 have hp:=zero_lt_one.trans_le hd
 have hi (a b:ℝ) (ha:0<a) (hb:a≤b) :
     IntervalIntegrable (fun x=> abelKernel Y δ x*logCut x d) volume a b:=by
   apply ContinuousOn.intervalIntegrable
   rw [uIcc_of_le hb]
   exact (abel_cont Y δ d).mono (fun _ h=> ha.trans_le h.1)
 rw [←intervalIntegral.integral_add_adjacent_intervals (hi _ _ zero_lt_one hd) (hi _ _ hp hy)]
 have he:(∫ x in (1:ℝ)..d,abelKernel Y δ x*logCut x d)=0:=by
   refine (intervalIntegral.integral_congr (g:=fun _=> (0:ℝ)) ?_).trans (by simp)
   intro x hx
   dsimp only
   rw [uIcc_of_le hd] at hx
   rw [logCut,max_eq_left (sub_nonpos.mpr (log_le_log (zero_lt_one.trans_le hx.1) hx.2)),mul_zero]
 rw [he,zero_add,intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=abelPrimitive Y δ d) _
   (hi _ _ hp hy)]
 · rw [logCut,max_eq_right (sub_nonneg.mpr (log_le_log hp hy))]
   unfold abelPrimitive
   ring
 intro x hx
 rw [uIcc_of_le hy] at hx
 rw [logCut,max_eq_right (sub_nonneg.mpr (log_le_log hp hx.1))]
 exact abel_deriv Y δ d (hp.trans_le hx.1)
theorem mu_cut_eq {x Y:ℝ} (hx:1≤x) (hy:x≤Y) (q:ℕ) :
   ∑ d∈sieveRange Y,muPiece (fun _=> 1) q Y d*logCut x d=muTail log q x:=by
 have hp:=zero_lt_one.trans_le hx
 have hy':=hp.trans_le hy
 have hs:sieveRange x ⊆ sieveRange Y:=fun d hd=> (sieveRange_mem hy'.le).mpr
   ⟨((sieveRange_mem hp.le).mp hd).1,((sieveRange_mem hp.le).mp hd).2.trans hy⟩
 rw [←Finset.sum_subset hs]
 · refine Finset.sum_congr rfl fun d hd=> ?_
   obtain ⟨hd,he⟩:=(sieveRange_mem hp.le).mp hd
   have hn:0<(d:ℝ):=by exact_mod_cast hd
   rw [logCut,max_eq_right (sub_nonneg.mpr (log_le_log hn he))]
   simp only [muPiece,log_div hp.ne' hn.ne']
   split <;> ring
 intro d hd h
 have he:x≤d:=le_of_not_ge fun e=>
   h ((sieveRange_mem hp.le).mpr ⟨((sieveRange_mem hy'.le).mp hd).1,e⟩)
 rw [logCut,max_eq_left (sub_nonpos.mpr (log_le_log hp he)),mul_zero]
def shiftedMu (q:ℕ) (Y δ:ℝ):=
 ∑ d∈sieveRange Y,muPiece (fun _=> 1) q Y d*(d:ℝ)^(-δ)*logCut Y d
theorem abel_tail {Y:ℝ} (hy:1≤Y) (q:ℕ) (δ:ℝ) :
   (∫ x in (1:ℝ)..Y,abelKernel Y δ x*muTail log q x) =
     shiftedMu q Y δ - Y^(-δ)*muTail log q Y:=by
 let b:=muPiece (fun _=> 1) q Y
 have he:(∫ x in (1:ℝ)..Y,abelKernel Y δ x*muTail log q x) =
     ∫ x in (1:ℝ)..Y,∑ d∈sieveRange Y,b d*(abelKernel Y δ x*logCut x d):=by
   apply intervalIntegral.integral_congr
   intro x hx
   dsimp only
   rw [uIcc_of_le hy] at hx
   rw [←mu_cut_eq hx.1 hx.2,Finset.mul_sum]
   exact Finset.sum_congr rfl fun _ _=> mul_left_comm _ _ _
 rw [he,intervalIntegral.integral_finsetSum,←mu_cut_eq hy le_rfl,shiftedMu,Finset.mul_sum,
   ← Finset.sum_sub_distrib]
 · refine Finset.sum_congr rfl fun d hd=> ?_
   obtain ⟨h,h'⟩:=(sieveRange_mem (zero_le_one.trans hy)).mp hd
   rw [intervalIntegral.integral_const_mul,abel_cut δ (by exact_mod_cast h) h']
   unfold b
   ring
 intro d _
 apply IntervalIntegrable.const_mul
 apply ContinuousOn.intervalIntegrable
 rw [uIcc_of_le hy]
 exact (abel_cont Y δ d).mono (fun _ h=> zero_lt_one.trans_le h.1)
theorem abel_bound {Y δ x:ℝ} (hd:0≤δ) (hy:δ*log Y≤1) (hx:x∈Icc 1 Y) :
   |abelKernel Y δ x|≤3*δ*(1/x):=by
 have hp:=zero_lt_one.trans_le hx.1
 have hn:=sub_nonneg.mpr (log_le_log hp hx.2)
 have hs:δ*(log Y-log x)≤1:=by nlinarith [log_nonneg hx.1]
 rw [abelKernel,abs_of_nonneg (by positivity),←mul_div_assoc,mul_one]
 apply div_le_div_of_nonneg_right _ hp.le
 exact (mul_le_of_le_one_left (by positivity)
   (rpow_le_one_of_one_le_of_nonpos hx.1 (neg_nonpos.mpr hd))).trans (by nlinarith)
theorem shifted_mu_bound {Y δ:ℝ} (hy:1≤Y) (hd:0≤δ) (hh:δ*log Y≤1)
   {q:ℕ} (hq:0<q):|shiftedMu q Y δ|≤20/(q.totient:ℝ):=by
 let C:=5/(q.totient:ℝ)
 have hc:0≤C:=by unfold C; positivity
 have hp:=zero_lt_one.trans_le hy
 have hi:IntervalIntegrable (fun x:ℝ=> 1/x) volume 1 Y:=by
   apply ContinuousOn.intervalIntegrable
   rw [uIcc_of_le hy]
   exact continuousOn_const.div continuousOn_id fun x hx=> (zero_lt_one.trans_le hx.1).ne'
 have he:|shiftedMu q Y δ - Y^(-δ)*muTail log q Y|≤3*C:=by
   rw [←abel_tail hy,←Real.norm_eq_abs]
   refine (intervalIntegral.norm_integral_le_of_norm_le hy ?_ (hi.const_mul (3*δ*C))).trans ?_
   · filter_upwards with x hx
     rw [Real.norm_eq_abs,abs_mul]
     exact (mul_le_mul (abel_bound hd hh (Ioc_subset_Icc_self hx)) (mu_log_tail x hq)
       (abs_nonneg _) (by have:0<x:=zero_lt_one.trans hx.1; positivity)).trans_eq
       (by unfold C; ring)
   rw [intervalIntegral.integral_const_mul,integral_one_div_of_pos zero_lt_one hp,div_one]
   linarith [mul_le_mul_of_nonneg_left hh hc]
 have hm:|Y^(-δ)*muTail log q Y|≤C:=by
   rw [abs_mul,abs_of_nonneg (rpow_nonneg hp.le _)]
   exact (mul_le_of_le_one_left (abs_nonneg _)
     (rpow_le_one_of_one_le_of_nonpos hy (neg_nonpos.mpr hd))).trans (mu_log_tail Y hq)
 have h:=(abs_sub_le (shiftedMu q Y δ) (Y^(-δ)*muTail log q Y) 0)
 rw [sub_zero,sub_zero] at h
 exact h.trans ((add_le_add he hm).trans_eq (by unfold C; ring))
section
open ArithmeticFunction (moebius)
def sieveSum (z δ:ℝ) (q:ℕ):=
 ∑ d∈sieveRange z,if q∣d then sieveWeight z d/(d:ℝ)^(1+δ) else 0
theorem cut_extend {z Y:ℝ} (hy:1≤Y) (hz:Y≤z) (q:ℕ) (δ:ℝ) :
   shiftedMu q Y δ=∑ d∈sieveRange z,
     muPiece (fun _=> 1) q z d*(d:ℝ)^(-δ)*logCut Y d:=by
 have hp:=zero_lt_one.trans_le hy
 have ht:=hp.trans_le hz
 have hs:sieveRange Y ⊆ sieveRange z:=fun d hd=> (sieveRange_mem ht.le).mpr
   ⟨((sieveRange_mem hp.le).mp hd).1,((sieveRange_mem hp.le).mp hd).2.trans hz⟩
 apply Finset.sum_subset hs
 intro d hd h
 have he:Y≤d:=le_of_not_ge fun e=>
   h ((sieveRange_mem hp.le).mpr ⟨((sieveRange_mem ht.le).mp hd).1,e⟩)
 rw [logCut,max_eq_left (sub_nonpos.mpr (log_le_log hp he)),mul_zero]
theorem sieve_sum_eq {z:ℝ} (hz:1<z) (q:ℕ) (δ:ℝ) :
   sieveSum z δ q=2/log z*(shiftedMu q z δ - shiftedMu q (√z) δ):=by
 have hp:=zero_lt_one.trans hz
 have h₁:1≤√z:=(le_sqrt zero_le_one hp.le).mpr (by linarith)
 have h₂:√z≤z:=by nlinarith [sq_sqrt hp.le]
 rw [cut_extend h₁ h₂,shiftedMu,←Finset.sum_sub_distrib,Finset.mul_sum]
 refine Finset.sum_congr rfl fun d hd=> ?_
 have hn:=((sieveRange_mem hp.le).mp hd).1
 have he:0<(d:ℝ):=by exact_mod_cast hn
 simp only [muPiece,sieve_log hz hn,Real.rpow_add he,Real.rpow_one,Real.rpow_neg he.le]
 split <;> ring
theorem sieve_sum_bound {z δ:ℝ} (hz:1<z) (hd:0≤δ) (hh:δ*log z≤1)
   {q:ℕ} (hq:0<q) :
   |sieveSum z δ q|≤80/((q.totient:ℝ)*log z):=by
 have hp:=zero_lt_one.trans hz
 have h₁:1≤√z:=(le_sqrt zero_le_one hp.le).mpr (by linarith)
 have h₂:δ*log (√z)≤1:=by rw [log_sqrt hp.le]; linarith
 have hl:=log_pos hz
 rw [sieve_sum_eq hz,abs_mul,abs_of_pos (by positivity:0<2/log z)]
 refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
   (shifted_mu_bound hz.le hd hh hq) (shifted_mu_bound h₁ hd h₂ hq))) (by positivity)).trans_eq ?_
 ring
theorem two_sieve_sums {T:ℝ} (ht:1<T) {q:ℕ} (hq:0<q) :
   |sieveSum (mollifierLength T) 0 q|≤640/((q.totient:ℝ)*log T) ∧
   |sieveSum (mollifierLength T) (2/log T) q|≤640/((q.totient:ℝ)*log T):=by
 obtain ⟨hz,hl,_⟩:=length_log ht
 have hp:=log_pos ht
 have he:2/log T*log (mollifierLength T)≤1:=by
   rw [hl]
   field_simp
   norm_num
 constructor
 · exact (sieve_sum_bound hz le_rfl (by simp) hq).trans_eq (by rw [hl]; ring)
 exact (sieve_sum_bound hz (by positivity) he hq).trans_eq (by rw [hl]; ring)
def sieveLinear (z:ℝ):=∑ d∈sieveRange z,sieveWeight z d/d
theorem sieve_linear {T:ℝ} (ht:1<T) :
   |sieveLinear (mollifierLength T)|≤640/log T:=by
 simpa [sieveLinear,sieveSum] using (two_sieve_sums ht (q:=1) zero_lt_one).1
def stripEnergy (z δ:ℝ):=
 ∑ q∈sieveRange z,(q:ℝ)^(1+δ)*(sieveSum z δ q)^2
def totientMoment (z:ℝ):=
 ∑ q∈sieveRange z,(q:ℝ)/(q.totient:ℝ)^2
theorem coefficient_energy {z δ:ℝ} (hz:1<z) (hd:0≤δ) (hh:δ*log z≤1) :
   stripEnergy z δ≤(exp 1*80^2/(log z)^2)*totientMoment z:=by
 have hp:=zero_lt_one.trans hz
 have hl:=log_pos hz
 rw [stripEnergy,totientMoment,Finset.mul_sum]
 refine Finset.sum_le_sum fun q hq=> ?_
 obtain ⟨hq,hq'⟩:=(sieveRange_mem hp.le).mp hq
 have hi:0<(q:ℝ):=by exact_mod_cast hq
 have he:(q:ℝ)^δ≤exp 1:=by
   rw [rpow_def_of_pos hi]
   exact exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left (log_le_log hi hq') hd])
 rw [rpow_add hi,rpow_one,←sq_abs]
 refine (mul_le_mul (mul_le_mul_of_nonneg_left he hi.le)
   (pow_le_pow_left₀ (abs_nonneg _) (sieve_sum_bound hz hd hh hq) 2)
   (sq_nonneg _) (by positivity)).trans_eq ?_
 ring
theorem diagonal_gain {T σ:ℝ} (ht:1<T) (hs:1/2+1/log T≤σ)
   {n:ℕ} (hn:√(mollifierLength T)<(n:ℝ)) :
   (n:ℝ)^((1+2/log T)-2*σ)≤exp (1/8)*exp (-(1/8)*(σ-1/2)*log T):=by
 obtain ⟨hz,hl,_⟩:=length_log ht
 have hp:=log_pos ht
 have hy:=zero_lt_one.trans hz
 have hx:=sqrt_pos.mpr hy
 have he:=log_le_log hx hn.le
 rw [log_sqrt hy.le,hl] at he
 rw [rpow_def_of_pos (hx.trans hn),←exp_add]
 apply exp_le_exp.mpr
 have hh:1+2/log T-2*σ≤0:=by
   rw [show 2/log T=2*(1/log T) by ring]; linarith
 have h:=mul_le_mul_of_nonpos_right he hh
 have h₁:(2/log T)*log T=2:=div_mul_cancel₀ _ hp.ne'
 linarith
theorem sieve_diagonal_point {T σ:ℝ} (ht:1<T) (hs:1/2+1/log T≤σ)
   {n:ℕ} (hn:1<n) :
   (sieveCoeff (mollifierLength T) n)^2/(n:ℝ)^(2*σ) ≤
     exp (1/8)*exp (-(1/8)*(σ-1/2)*log T) *
       ((sieveCoeff (mollifierLength T) n)^2/(n:ℝ)^(1+2/log T)):=by
 have hp:0<(n:ℝ):=by exact_mod_cast zero_lt_one.trans hn
 rcases le_or_gt (n:ℝ) (√(mollifierLength T)) with h | h
 · simp [sieve_cancel h,hn.ne']
 refine le_trans ?_ (mul_le_mul_of_nonneg_right (diagonal_gain ht hs h) (by positivity))
 rw [rpow_sub hp]
 exact le_of_eq (by field_simp)
end
def invertDiv (K:ℕ→ℝ) (n:ℕ):=
 ∑ x∈n.divisorsAntidiagonal,(ArithmeticFunction.moebius x.1:ℝ)*K x.2
theorem invert_div_eq (K:ℕ→ℝ) (n:ℕ) (hn:0<n) :
   ∑ d∈n.divisors,invertDiv K d=K n:=
 (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f:=invertDiv K) (g:=K)).mpr
   (fun _ _=> rfl) n hn
theorem gcd_expand {z:ℝ} (hz:0<z) (K b:ℕ→ℝ) {d e:ℕ}
   (hd:d∈sieveRange z) :
   b d*b e*K (d.gcd e)=∑ q∈sieveRange z,invertDiv K q *
     ((if q∣d then b d else 0)*(if q∣e then b e else 0)):=by
 obtain ⟨h,h'⟩:=(sieveRange_mem hz.le).mp hd
 have hg:=Nat.gcd_pos_of_pos_left e h
 have he:(sieveRange z).filter (·∣d.gcd e)=(d.gcd e).divisors:=by
   ext q
   rw [Finset.mem_filter,sieveRange_mem hz.le,Nat.mem_divisors]
   exact ⟨fun hu=> ⟨hu.2,hg.ne'⟩,fun hu=>
     ⟨⟨Nat.pos_of_dvd_of_pos hu.1 hg,(Nat.cast_le.mpr ((Nat.le_of_dvd hg hu.1).trans
       (Nat.gcd_le_left e h))).trans h'⟩,hu.1⟩⟩
 rw [←invert_div_eq K _ hg,←he,Finset.sum_filter,Finset.mul_sum]
 refine Finset.sum_congr rfl fun q _=> ?_
 by_cases h₁:q∣d <;> by_cases h₂:q∣e <;> simp [Nat.dvd_gcd_iff,h₁,h₂]
 ring
theorem gcd_square {z:ℝ} (hz:0<z) (K b:ℕ→ℝ) :
   (∑ d∈sieveRange z,∑ e∈sieveRange z,b d*b e*K (d.gcd e)) =
     ∑ q∈sieveRange z,invertDiv K q*(∑ d∈sieveRange z,if q∣d then b d else 0)^2:=by
 simp only [sq,Finset.sum_mul_sum]
 simp only [Finset.mul_sum]
 conv_rhs=> rw [Finset.sum_comm]
 refine Finset.sum_congr rfl fun d hd=> ?_
 rw [Finset.sum_comm (f:=fun q e=> invertDiv K q *
   ((if q∣d then b d else 0)*(if q∣e then b e else 0)))]
 exact Finset.sum_congr rfl fun _ _=> gcd_expand hz K b hd
def zetaMass (a:ℝ):=∑' n:ℕ,1/(n:ℝ)^a
theorem multiples_rpow {a:ℝ} (ha:1<a) {d:ℕ} (hd:0<d) :
   HasSum (fun n:ℕ=> if d∣n then 1/(n:ℝ)^a else 0)
     (1/(d:ℝ)^a*zetaMass a):=by
 have hi:Function.Injective (fun n:ℕ=> d*n):=fun _ _ h=> Nat.eq_of_mul_eq_mul_left hd h
 rw [←hi.hasSum_iff]
 · refine (((Real.summable_one_div_nat_rpow.mpr ha).hasSum).mul_left
     (1/(d:ℝ)^a)).congr_fun fun n=> ?_
   rw [Function.comp_apply,if_pos (dvd_mul_right d n),Nat.cast_mul,
     Real.mul_rpow (by positivity) (by positivity)]
   ring
 intro n hn
 exact if_neg (by rintro ⟨m,rfl⟩; exact hn ⟨m,rfl⟩)
theorem pair_rpow {a:ℝ} (ha:1<a) (b:ℕ→ℝ) {d e:ℕ} (hd:0<d) (he:0<e) :
   HasSum (fun n:ℕ=>
     ((if d∣n then b d else 0)*(if e∣n then b e else 0))/(n:ℝ)^a)
     (zetaMass a*(b d/(d:ℝ)^a*(b e/(e:ℝ)^a)*(d.gcd e:ℝ)^a)):=by
 have hg:=Nat.gcd_pos_of_pos_left e hd
 have hl:=Nat.lcm_pos hd he
 have h:=(multiples_rpow ha hl).mul_left (b d*b e)
 have hp:0<(d.gcd e:ℝ)^a:=by positivity
 have hq:0<(d.lcm e:ℝ)^a:=by positivity
 have hm:(d:ℝ)^a*(e:ℝ)^a=(d.gcd e:ℝ)^a*(d.lcm e:ℝ)^a:=by
   rw [←Real.mul_rpow (by positivity) (by positivity),
     ← Real.mul_rpow (by positivity) (by positivity),←Nat.cast_mul,←Nat.cast_mul,Nat.gcd_mul_lcm]
 have eq:zetaMass a*(b d/(d:ℝ)^a*(b e/(e:ℝ)^a)*(d.gcd e:ℝ)^a) =
     b d*b e*(1/(d.lcm e:ℝ)^a*zetaMass a):=by
   rw [div_mul_div_comm,hm]
   field_simp
 rw [eq]
 apply h.congr_fun
 intro n
 simp only [Nat.lcm_dvd_iff]
 by_cases h₁:d∣n <;> by_cases h₂:e∣n <;> simp [h₁,h₂]
 ring
def diagonalMass (z δ:ℝ):=zetaMass (1+δ) *
 ∑ q∈sieveRange z,invertDiv (fun n=> (n:ℝ)^(1+δ)) q*sieveSum z δ q^2
theorem diagonal_identity {z δ:ℝ} (hz:1<z) (hδ:0<δ) :
   HasSum (fun n:ℕ=> sieveCoeff z n^2/(n:ℝ)^(1+δ)) (diagonalMass z δ):=by
 let a:=1+δ
 let S:=sieveRange z
 let b:=sieveWeight z
 let B (d:ℕ):=b d/(d:ℝ)^a
 let K (n:ℕ):=(n:ℝ)^a
 let F (d n:ℕ):=if d∣n then b d else 0
 have hp:=zero_lt_one.trans hz
 have hi:HasSum (fun n=> ∑ d∈S,∑ e∈S,F d n*F e n/(n:ℝ)^a)
     (∑ d∈S,∑ e∈S,zetaMass a*(B d*B e*K (d.gcd e))):=
   hasSum_sum fun d hd=> hasSum_sum fun e he=>
     pair_rpow (show 1<a by unfold a; linarith) b
       ((sieveRange_mem hp.le).mp hd).1 ((sieveRange_mem hp.le).mp he).1
 simp only [←Finset.mul_sum,←Finset.sum_div] at hi
 rw [gcd_square hp K B] at hi
 apply hi.congr_fun
 intro n
 by_cases hn:n=0
 · have ha:a≠0:=by unfold a; linarith
   simp [hn,show 1+δ≠0 from ha,a,Real.zero_rpow]
 change sieveCoeff z n^2/(n:ℝ)^a=_
 rw [sq,←sieve_reindex hz n (Nat.pos_of_ne_zero hn),Finset.sum_mul]
theorem finite_diagonal {T σ:ℝ} (ht:1<T) (hs:1/2+1/log T≤σ)
   (S:Finset ℕ) (hS:∀ n∈S,1<n) :
   ∑ n∈S,(sieveCoeff (mollifierLength T) n)^2/(n:ℝ)^(2*σ) ≤
     exp (1/8)*exp (-(1/8)*(σ-1/2)*log T) *
       diagonalMass (mollifierLength T) (2/log T):=by
 have hd:=diagonal_identity (length_log ht).1 (div_pos two_pos (log_pos ht))
 refine le_trans ?_ (mul_le_mul_of_nonneg_left
   ((hd.summable.sum_le_tsum S (fun _ _=> by positivity)).trans_eq hd.tsum_eq) (by positivity))
 rw [Finset.mul_sum]
 exact Finset.sum_le_sum fun n hn=> sieve_diagonal_point ht hs (hS n hn)
theorem inverse_positive_bound {K:ℕ→ℝ} (h:∀ n,0≤K n) (q:ℕ) :
   |invertDiv K q|≤∑ d∈q.divisors,K d:=by
 rw [invertDiv,←Nat.sum_divisorsAntidiagonal' (fun _ d=> K d)]
 refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _=> ?_)
 rw [abs_mul,abs_of_nonneg (h _)]
 exact mul_le_of_le_one_left (h _) (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one)
def primePenalty (n p:ℕ):=if p∈n.primeFactors then 14/(p:ℝ) else 0
def eulerBudget:=exp (14*zetaMass 2)
theorem prime_ratio {p:ℝ} (hp:2≤p):(p/(p-1))^3≤1+14/p:=by
 have h:0<p-1:=by linarith
 have h':0<p:=by linarith
 have he:p/(p-1)≤1+2/p:=by field_simp; linarith
 have hx:2/p≤1:=(div_le_one h').mpr hp
 have h₂:=pow_le_pow_of_le_one (by positivity) hx (by decide:1≤2)
 have h₃:=pow_le_pow_of_le_one (by positivity) hx (by decide:1≤3)
 refine (pow_le_pow_left₀ (by positivity) he 3).trans ?_
 rw [show 14/p=7*(2/p) by ring]
 linarith
theorem totient_ratio {n:ℕ} (hn:0<n) :
   (n:ℝ)/n.totient=∏ p∈n.primeFactors,(p:ℝ)/(p-1:ℕ):=by
 have ht:=Nat.totient_pos.mpr hn
 have hp:0<∏ p∈n.primeFactors,(p-1):=
   Finset.prod_pos fun p h=> Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors h).one_lt
 rw [Finset.prod_div_distrib,←Nat.cast_prod,←Nat.cast_prod,
   div_eq_div_iff (by positivity) (by positivity),mul_comm _ (n.totient:ℝ)]
 exact_mod_cast (Nat.totient_mul_prod_primeFactors n).symm
theorem ratio_product {z:ℝ} (hz:1≤z) {n:ℕ} (hn:n∈sieveRange z) :
   ((n:ℝ)/n.totient)^3≤∏ p∈sieveRange z,(1+primePenalty n p):=by
 obtain ⟨h,h'⟩:=(sieveRange_mem (zero_le_one.trans hz)).mp hn
 have hs:n.primeFactors ⊆ sieveRange z:=by
   intro p hp
   obtain ⟨ha,hb,_⟩:=Nat.mem_primeFactors.mp hp
   exact (sieveRange_mem (zero_le_one.trans hz)).mpr
     ⟨ha.pos,(Nat.cast_le.mpr (Nat.le_of_dvd h hb)).trans h'⟩
 have hp (p:ℕ):0≤primePenalty n p:=by unfold primePenalty; split <;> positivity
 rw [totient_ratio h,←Finset.prod_pow]
 refine le_trans ?_ (Finset.prod_le_prod_of_subset_of_one_le hs
   (fun p _=> by linarith [hp p]) (fun p _ _=> by linarith [hp p]))
 refine Finset.prod_le_prod (by intros; positivity) fun p h₁=> ?_
 have ha:=Nat.prime_of_mem_primeFactors h₁
 rw [primePenalty,if_pos h₁,Nat.cast_sub ha.one_lt.le,Nat.cast_one]
 exact prime_ratio (by exact_mod_cast ha.two_le)
theorem harmonic_range {z:ℝ} (hz:1≤z) :
   (∑ n∈sieveRange z,1/(n:ℝ))≤1+log z:=by
 have h:1≤⌊z⌋₊:=Nat.le_floor (by simpa)
 have hp:0<(⌊z⌋₊:ℝ):=by exact_mod_cast h
 have he:=harmonic_le_one_add_log ⌊z⌋₊
 rw [harmonic_eq_sum_Icc,Rat.cast_sum] at he
 push_cast at he
 simpa [sieveRange,one_div] using he.trans (add_le_add_right
   (log_le_log hp (Nat.floor_le (zero_le_one.trans hz))) 1)
theorem penalty_sum {z:ℝ} (hz:1≤z) (S:Finset ℕ) (hs:S ⊆ sieveRange z) :
   (∑ n∈sieveRange z,(∏ p∈S,primePenalty n p)*(1/(n:ℝ))) ≤
     (∏ p∈S,(14/(p:ℝ)^2))*(1+log z):=by
 let d:=∏ p∈S,p
 let W:=∏ p∈S,(14/(p:ℝ))
 have hp:=zero_lt_one.trans_le hz
 have hd:0<d:=Finset.prod_pos fun _ h=> ((sieveRange_mem hp.le).mp (hs h)).1
 have hw:0≤W:=Finset.prod_nonneg fun _ _=> by positivity
 have he:(∏ p∈S,(14/(p:ℝ)^2))=W/d:=by
   unfold W d
   rw [Nat.cast_prod,←Finset.prod_div_distrib]
   exact Finset.prod_congr rfl fun _ _=> by ring
 have hm:(∑ n∈sieveRange z,(∏ p∈S,primePenalty n p)*(1/(n:ℝ))) ≤
     W*(∑ m∈sieveRange (z/d),1/((d*m:ℕ):ℝ)):=by
   rw [range_multiples hp hd (fun n=> 1/(n:ℝ)),Finset.mul_sum]
   refine Finset.sum_le_sum fun n _=> ?_
   simp only [primePenalty,Finset.prod_ite_zero]
   split
   · rename_i h
     rw [if_pos (show d∣n from dvd_trans (Finset.prod_dvd_prod_of_subset _ _
       (fun p=> p) (show S ⊆ n.primeFactors from h)) (Nat.prod_primeFactors_dvd n))]
   rw [zero_mul]
   split <;> positivity
 have hsub:sieveRange (z/d) ⊆ sieveRange z:=by
   intro m h
   obtain ⟨h,h'⟩:=(sieveRange_mem (by positivity)).mp h
   exact (sieveRange_mem hp.le).mpr ⟨h,h'.trans (div_le_self hp.le (by exact_mod_cast hd))⟩
 refine hm.trans ?_
 rw [he,div_mul_eq_mul_div,mul_div_assoc]
 apply mul_le_mul_of_nonneg_left _ hw
 have hi:=(Finset.sum_le_sum_of_subset_of_nonneg (f:=fun m:ℕ=> 1/(m:ℝ))
   hsub (fun _ _ _=> by positivity)).trans (harmonic_range hz)
 refine le_trans ?_ (div_le_div_of_nonneg_right hi (Nat.cast_nonneg d))
 rw [Finset.sum_div]
 exact le_of_eq (Finset.sum_congr rfl fun _ _=> by push_cast; ring)
theorem totient_average {z:ℝ} (hz:1≤z) :
   ∑ n∈sieveRange z,((n:ℝ)/n.totient)^3*(1/(n:ℝ))≤eulerBudget*(1+log z):=by
 let P:=sieveRange z
 refine (Finset.sum_le_sum (fun n hn=> mul_le_mul_of_nonneg_right (ratio_product hz hn)
   (by positivity:0≤1/(n:ℝ)))).trans ?_
 simp only [Finset.prod_one_add,Finset.sum_mul]
 rw [Finset.sum_comm]
 refine (Finset.sum_le_sum (fun S hs=> penalty_sum hz S (Finset.mem_powerset.mp hs))).trans ?_
 rw [←Finset.sum_mul,←Finset.prod_one_add]
 apply mul_le_mul_of_nonneg_right _ (by linarith [log_nonneg hz])
 have h:(∑ p∈P,14/(p:ℝ)^2)≤14*zetaMass 2:=by
   have hs:=(Real.summable_one_div_nat_rpow.mpr (by norm_num:(1:ℝ)<2)).sum_le_tsum P
     (by intros; positivity)
   refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by norm_num:(0:ℝ)≤14))
   rw [Finset.mul_sum]
   exact le_of_eq (Finset.sum_congr rfl fun _ _=> by norm_num; ring)
 refine le_trans ?_ (exp_le_exp.mpr h)
 rw [exp_sum]
 exact Finset.prod_le_prod (by intros; positivity)
   fun _ _=> by rw [add_comm]; exact add_one_le_exp _
theorem eulerBudget_pos:0<eulerBudget:=
 exp_pos _
theorem totient_mul_upper (d m:ℕ):(m*d).totient≤ m*d.totient:=by
 induction m using Nat.strong_induction_on with
 | h m ih=>
   by_cases hm:m=0
   · simp [hm]
   by_cases h:m=1
   · simp [h]
   obtain ⟨p,hp,k,rfl⟩:=Nat.exists_prime_and_dvd h
   have hk:0<k:=Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
   have hl:k<p*k:=by nlinarith [hp.two_le]
   rw [mul_assoc,mul_assoc]
   refine le_trans ?_ (Nat.mul_le_mul_left _ (ih k hl))
   by_cases hd:p∣k*d
   · rw [Nat.totient_mul_of_prime_of_dvd hp hd]
   rw [Nat.totient_mul_of_prime_of_not_dvd hp hd]
   exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
theorem divisors_totient {n:ℕ} (hn:0<n) :
   (∑ d∈n.divisors,(d:ℝ))≤(n:ℝ)^2/n.totient:=by
 have ht:0<(n.totient:ℝ):=by exact_mod_cast Nat.totient_pos.mpr hn
 rw [le_div_iff₀ ht,Finset.sum_mul,sq]
 have hh:(∑ d∈n.divisors,(d.totient:ℝ))=n:=by exact_mod_cast Nat.sum_totient n
 refine le_trans ?_ (congrArg ((n:ℝ)*·) hh).le
 rw [Finset.mul_sum]
 refine Finset.sum_le_sum fun d hd=> ?_
 obtain ⟨m,he⟩:=(Nat.mem_divisors.mp hd).1
 rw [he,mul_comm d m]
 have h:=Nat.mul_le_mul_left d (totient_mul_upper d m)
 exact_mod_cast h.trans_eq (show d*(m*d.totient)=m*d*d.totient by ring)
theorem divisor_cost {z:ℝ} (hz:1≤z) :
   (∑ q∈sieveRange z,(∑ d∈q.divisors,(d:ℝ))/(q.totient:ℝ)^2) ≤
     eulerBudget*(1+log z):=by
 refine le_trans (Finset.sum_le_sum ?_) (totient_average hz)
 intro q hq
 have h:=((sieveRange_mem (zero_le_one.trans hz)).mp hq).1
 have ht:=Nat.totient_pos.mpr h
 exact (div_le_div_of_nonneg_right (divisors_totient h)
   (sq_nonneg (q.totient:ℝ))).trans_eq (by field_simp)
theorem zeta_mass_bound {δ:ℝ} (hd:0<δ):zetaMass (1+δ)≤1+1/δ:=by
 have hp:1<1+δ:=by linarith
 have he:-(1+δ)< -1:=by linarith
 have hi:=integrableOn_Ioi_rpow_of_lt he zero_lt_one
 have ha:AntitoneOn (fun x:ℝ=> x^(-(1+δ))) (Ici ((1:ℕ):ℝ)):=by
   intro x hx y _ h
   simp at hx
   exact rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx) h (by linarith)
 have hh:=AntitoneOn.tsum_comp_add_le_integral 1 ha (by simpa using hi)
   (fun x hx=> rpow_nonneg (by simp at hx; linarith) _)
 rw [Nat.cast_one,integral_Ioi_rpow_of_lt he zero_lt_one,one_rpow,
   show -(1+δ)+1=-δ by ring,neg_div_neg_eq] at hh
 have h:=Real.summable_one_div_nat_rpow.mpr hp
 rw [zetaMass,h.tsum_eq_zero_add,((summable_nat_add_iff 1).mpr h).tsum_eq_zero_add]
 simp only [Nat.cast_zero,Nat.cast_one,zero_rpow (by linarith:1+δ≠0),
   div_zero,zero_add,one_rpow,div_one]
 exact add_le_add_right (by simpa only [Real.rpow_neg (Nat.cast_nonneg _),one_div] using hh) 1
theorem inverse_linear_bound {K:ℕ→ℝ} {D z:ℝ} (hn:∀ n,0≤K n)
   (hk:∀ d∈sieveRange z,K d≤D*d) (hz:1<z) {q:ℕ} (hq:q∈sieveRange z) :
   |invertDiv K q|≤D*∑ d∈q.divisors,(d:ℝ):=by
 obtain ⟨h,h'⟩:=(sieveRange_mem (zero_lt_one.trans hz).le).mp hq
 refine (inverse_positive_bound hn q).trans ?_
 rw [Finset.mul_sum]
 exact Finset.sum_le_sum fun d hd=> hk d ((sieveRange_mem (zero_lt_one.trans hz).le).mpr
   ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 h,(Nat.cast_le.mpr (Nat.divisor_le hd)).trans h'⟩)
theorem sieve_form_bound {K:ℕ→ℝ} {D z δ:ℝ} (hn:∀ n,0≤K n)
   (hk:∀ d∈sieveRange z,K d≤D*d) (hD:0≤D) (hz:1<z)
   (hd:0≤δ) (hh:δ*log z≤1) :
   (∑ q∈sieveRange z,invertDiv K q*sieveSum z δ q^2) ≤
     D*80^2/log z^2*(eulerBudget*(1+log z)):=by
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (divisor_cost hz.le) (by positivity))
 rw [Finset.mul_sum]
 refine Finset.sum_le_sum fun q hq=> ?_
 have h:=((sieveRange_mem (zero_lt_one.trans hz).le).mp hq).1
 rw [←sq_abs (sieveSum _ _ _)]
 refine (mul_le_mul ((le_abs_self _).trans (inverse_linear_bound hn hk hz hq))
   (pow_le_pow_left₀ (abs_nonneg _) (sieve_sum_bound hz hd hh h) 2)
   (sq_nonneg _) (by positivity)).trans_eq ?_
 ring
def diagonalBudget:=32*exp 1*80^2*eulerBudget
theorem mollifier_diagonal {T:ℝ} (ht:1<T) (hl:8≤log T) :
   diagonalMass (mollifierLength T) (2/log T)≤diagonalBudget:=by
 obtain ⟨hz,hz',_⟩:=length_log ht
 have hp:=log_pos ht
 have hd:0<2/log T:=by positivity
 have hh:2/log T*log (mollifierLength T)≤1:=by rw [hz']; field_simp; norm_num
 have hk (d:ℕ) (h:d∈sieveRange (mollifierLength T)) :
     (d:ℝ)^(1+2/log T)≤exp 1*d:=by
   obtain ⟨h,h'⟩:=(sieveRange_mem (zero_lt_one.trans hz).le).mp h
   have hi:0<(d:ℝ):=by exact_mod_cast h
   rw [rpow_add hi,rpow_one,rpow_def_of_pos hi,mul_comm]
   exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
     (by linarith [mul_le_mul_of_nonneg_left (log_le_log hi h') hd.le])) hi.le
 have h₁:zetaMass (1+2/log T)≤log T:=
   (zeta_mass_bound hd).trans (by field_simp; linarith)
 have h₂:=sieve_form_bound (fun n=> by positivity) hk (exp_pos _).le hz hd.le hh
 have h₃:0≤zetaMass (1+2/log T):=tsum_nonneg fun _=> by positivity
 have h₄:=eulerBudget_pos
 rw [hz'] at h₂
 refine (mul_le_mul_of_nonneg_left h₂ h₃).trans ?_
 refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
 unfold diagonalBudget
 field_simp
 linarith
theorem mollifier_diagonal_gain {T σ:ℝ} (ht:1<T) (hl:8≤log T)
   (hs:1/2+1/log T≤σ) (S:Finset ℕ) (hS:∀ n∈S,1<n) :
   ∑ n∈S,(sieveCoeff (mollifierLength T) n)^2/(n:ℝ)^(2*σ) ≤
     exp (1/8)*exp (-(1/8)*(σ-1/2)*log T)*diagonalBudget:=
 (finite_diagonal ht hs S hS).trans
   (mul_le_mul_of_nonneg_left (mollifier_diagonal ht hl) (by positivity))
def remainderUnit (x:ℝ):=x - ⌊x⌋₊
def divisorIncrement (x h:ℝ) (d:ℕ):=
 (⌊(x+h)/d⌋₊:ℝ) - ⌊x/d⌋₊ - h/d
def weightedIncrement (z x h:ℝ):=
 ∑ d∈sieveRange z,sieveWeight z d*divisorIncrement x h d
def periodKernel (h:ℝ) (d:ℕ):=
 (d:ℝ)^2*remainderUnit (h/d)*(1-remainderUnit (h/d))
def periodMean (h:ℝ) (d e:ℕ):=periodKernel h (d.gcd e)/((d:ℝ)*e)
def pairAverage (z h:ℝ):=
 ∑ d∈sieveRange z,∑ e∈sieveRange z,sieveWeight z d*sieveWeight z e*periodMean h d e
theorem unit_fraction_bounds {x:ℝ} (hx:0≤x) :
   0≤remainderUnit x∧remainderUnit x≤1∧remainderUnit x≤x:=
 ⟨sub_nonneg.mpr (Nat.floor_le hx),by unfold remainderUnit; linarith [Nat.lt_floor_add_one x],
   sub_le_self _ (Nat.cast_nonneg _)⟩
theorem divisor_increment_bound {x h:ℝ} (hx:0≤x) (hh:0≤h) (d:ℕ) :
   |divisorIncrement x h d|≤1:=by
 have he:divisorIncrement x h d=remainderUnit (x/d)-remainderUnit ((x+h)/d):=by
   unfold divisorIncrement remainderUnit
   rw [add_div]
   ring
 have h₁:=unit_fraction_bounds (by positivity:0≤x/d)
 have h₂:=unit_fraction_bounds (by positivity:0≤(x+h)/d)
 rw [he,abs_le]
 constructor <;> linarith [h₁.2.1,h₂.2.1]
theorem diff_high {x u:ℝ} (hx:1≤x) (hu:0≤u) (z:ℝ) :
   mellinDifference (mollifierError (sieveRange z) (sieveWeight z)) u x =
     (weightedIncrement z x (u*x):ℂ):=by
 rw [mellinDifference,mollifierError,mollifierError,sub_sub_sub_comm,jump_difference hx hu,
   sub_zero,floorSum,floorSum,←Finset.sum_sub_distrib,weightedIncrement,Complex.ofReal_sum]
 refine Finset.sum_congr rfl fun d _=> ?_
 rw [show (1+u)*x=x+u*x by ring,wholeFraction,wholeFraction,divisorIncrement,add_div]
 push_cast
 ring
theorem energy_high {x u:ℝ} (hx:1≤x) (hu:0≤u) (z σ:ℝ) :
   energyDensity (mellinDifference (mollifierError (sieveRange z) (sieveWeight z)) u) σ x =
     x^(-2*σ-1)*weightedIncrement z x (u*x)^2:=by
 rw [energyDensity,diff_high hx hu,Complex.norm_real,Real.norm_eq_abs,sq_abs]
theorem kernel_range {h:ℝ} (hh:0≤h) (d:ℕ) :
   0≤periodKernel h d∧periodKernel h d≤ min h d*d:=by
 obtain ⟨hp,hu,hv⟩:=unit_fraction_bounds (by positivity:0≤h/d)
 unfold periodKernel
 have hn:=sub_nonneg.mpr hu
 refine ⟨by positivity,?_⟩
 refine (mul_le_of_le_one_right (by positivity) (sub_le_self _ hp)).trans ?_
 rw [min_mul_of_nonneg _ _ (Nat.cast_nonneg _)]
 refine le_min ?_ (by rw [←sq]; exact mul_le_of_le_one_right (sq_nonneg _) hu)
 by_cases he:d=0
 · simp [he]
 have hd:0<(d:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero he
 exact (mul_le_mul_of_nonneg_left hv (sq_nonneg (d:ℝ))).trans_eq (by field_simp)
theorem pair_average_eq {z:ℝ} (hz:0<z) (h:ℝ) :
   pairAverage z h =
     ∑ q∈sieveRange z,invertDiv (periodKernel h) q*sieveSum z 0 q^2:=by
 have he:=gcd_square hz (periodKernel h) (fun d=> sieveWeight z d/d)
 simp only [sieveSum,add_zero,rpow_one]
 rw [←he]
 refine Finset.sum_congr rfl fun d _=> Finset.sum_congr rfl fun e _=> ?_
 unfold periodMean
 ring
theorem pair_average_bound {z h:ℝ} (hz:1<z) (hl:1≤log z) (hh:0≤h) :
   pairAverage z h≤(12800*eulerBudget)*min h z/log z:=by
 have hp:=zero_lt_one.trans hz
 have hn (n):=(kernel_range hh n).1
 have hk (d) (hd:d∈sieveRange z):periodKernel h d≤ min h z*d:=
   (kernel_range hh d).2.trans (mul_le_mul_of_nonneg_right
     (min_le_min le_rfl ((sieveRange_mem hp.le).mp hd).2) (Nat.cast_nonneg _))
 rw [pair_average_eq hp]
 refine (sieve_form_bound hn hk (by positivity) hz le_rfl (by simp)).trans ?_
 have hL:=log_pos hz
 have he:=eulerBudget_pos
 have ht:=mul_le_mul_of_nonneg_left (by linarith:1+log z≤2*log z) he.le
 refine (mul_le_mul_of_nonneg_left ht (by positivity :
   0≤ min h z*80^2/log z^2)).trans_eq ?_
 field_simp
 ring
theorem weighted_square (z x h:ℝ) :
   weightedIncrement z x h^2 =
     ∑ d∈sieveRange z,∑ e∈sieveRange z,sieveWeight z d*sieveWeight z e *
       (divisorIncrement x h d*divisorIncrement x h e):=by
 rw [weightedIncrement,sq,Finset.sum_mul_sum]
 exact Finset.sum_congr rfl fun _ _=> Finset.sum_congr rfl fun _ _=> by ring
theorem pair_error_bound {z:ℝ} (hz:1<z) (f:ℕ→ℕ→ℝ) (h:ℝ)
   (he:∀ d∈sieveRange z,∀ e∈sieveRange z,|f d e - periodMean h d e|≤z^2) :
   |(∑ d∈sieveRange z,∑ e∈sieveRange z,sieveWeight z d*sieveWeight z e*f d e) -
     pairAverage z h|≤z^4:=by
 rw [pairAverage,←Finset.sum_sub_distrib]
 refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans
   (b:=∑ _d∈sieveRange z,∑ _e∈sieveRange z,z^2) ?_ ?_)
 · refine Finset.sum_le_sum fun d hd=> ?_
   rw [←Finset.sum_sub_distrib]
   refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he'=> ?_)
   rw [←mul_sub,abs_mul,abs_mul]
   exact (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ (sieve_bound hz d)
     (abs_nonneg _) (sieve_bound hz e))).trans (he d hd e he')
 simp only [Finset.sum_const,nsmul_eq_mul,sieveRange,Nat.card_Icc,Nat.add_sub_cancel]
 have hp:=Nat.floor_le (zero_lt_one.trans hz).le
 rw [←mul_assoc,←sq,show z^4=z^2*z^2 by ring]
 exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hp _) (sq_nonneg _)
def sieveEnergy (z u σ:ℝ):=diffEnergy (sieveRange z) (sieveWeight z) u σ
theorem energy_meas (z u σ:ℝ):Measurable (sieveEnergy z u σ):=by
 unfold sieveEnergy diffEnergy energyDensity
 have:=measurable_difference (sieveRange z) (sieveWeight z) u
 fun_prop
theorem energy_nn {x:ℝ} (hx:0<x) (z u σ:ℝ):0≤ sieveEnergy z u σ x:=by
 unfold sieveEnergy diffEnergy energyDensity
 positivity
def nextJump (z x y:ℝ):=
 if ⌊y⌋₊=⌊x⌋₊ then 0 else sieveCoeff z (⌊x⌋₊+1)
theorem floor_change {z x y:ℝ} (hz:1<z) (hx:0≤x) (h:x≤y) (hy:y<x+1) :
   floorSum (sieveRange z) (sieveWeight z) y - floorSum (sieveRange z) (sieveWeight z) x =
     ((nextJump z x y - sieveLinear z*(y-x):ℝ):ℂ):=by
 have he:⌊y⌋₊=⌊x⌋₊∨⌊y⌋₊=⌊x⌋₊+1:=by
   have hb:=Nat.floor_mono hy.le
   rw [Nat.floor_add_one hx] at hb
   have:=Nat.floor_mono h
   omega
 have hj:nextJump z x y=∑ d∈sieveRange z,sieveWeight z d *
     ((⌊y/d⌋₊:ℝ) - ⌊x/d⌋₊):=by
   rcases he with e|e
   · simp [nextJump,Nat.floor_div_natCast,e]
   rw [nextJump,if_neg (by omega),←sieve_reindex hz _ (by omega)]
   refine Finset.sum_congr rfl fun d _=> ?_
   rw [Nat.floor_div_natCast,Nat.floor_div_natCast,e,Nat.succ_div]
   split <;> simp
 rw [floorSum,floorSum,←Finset.sum_sub_distrib,hj,sieveLinear,Finset.sum_mul,
   ← Finset.sum_sub_distrib,Complex.ofReal_sum]
 refine Finset.sum_congr rfl fun _ _=> ?_
 unfold wholeFraction
 push_cast
 ring
def jumpCap (z u σ:ℝ) (n:ℕ):=
 (Ico ((n:ℝ)/(1+u)) (n:ℝ)).indicator
   (fun _=> 16*((sieveCoeff z n)^2/(n:ℝ)^(2*σ))/n)
theorem jumpCap_nn (z u σ:ℝ) (n:ℕ) (x:ℝ):0≤jumpCap z u σ n x:=
 indicator_nonneg (fun _ _=> by positivity) _
theorem jump_cap_bound {x u σ:ℝ} {n:ℕ} (hx:0<x) (hu:0≤u) (hu':u≤1)
   (hs:0≤σ) (hs':σ≤3/4) (ha:x<n) (hb:(n:ℝ)≤(1+u)*x) (z:ℝ) :
   2*x^(-2*σ-1)*sieveCoeff z n^2≤jumpCap z u σ n x:=by
 have hn:=hx.trans ha
 rw [jumpCap,indicator_of_mem (show x∈Ico ((n:ℝ)/(1+u)) n from
   ⟨(div_le_iff₀ (by positivity)).mpr (by linarith),ha⟩)]
 have hp:(n:ℝ)^(2*σ+1)≤8*x^(2*σ+1):=by
   refine (rpow_le_rpow hn.le (show (n:ℝ)≤2*x by nlinarith) (by positivity:0≤2*σ+1)).trans ?_
   rw [mul_rpow (by norm_num) hx.le]
   refine mul_le_mul_of_nonneg_right ?_ (by positivity)
   convert! (rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ)≤2)
     (by linarith:2*σ+1≤3)) using 1
   norm_num
 rw [rpow_add_one hn.ne'] at hp
 rw [show -2*σ-1=-(2*σ+1) by ring,rpow_neg hx.le]
 field_simp
 nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg (sieveCoeff z n))]
def netJump (z x y:ℝ):=nextJump z x y - (if 1≤y then 1 else 0)+(if 1≤x then 1 else 0)
theorem small_jump {x u σ T z:ℝ} (hx:0<x) (ht:x≤T) (hu:0≤u) (hu':u≤1)
   (hw:u*x<1) (hs:0≤σ) (hs':σ≤3/4) (hz:1<z) :
   2*x^(-2*σ-1)*netJump z x ((1+u)*x)^2 ≤
     ∑ n∈Finset.Icc 2 ⌊2*T⌋₊,jumpCap z u σ n x:=by
 let y:=(1+u)*x
 have hp:x≤y:=by unfold y; nlinarith
 have hq:y<x+1:=by unfold y; linarith
 have hn:0≤∑ n∈Finset.Icc 2 ⌊2*T⌋₊,jumpCap z u σ n x:=
   Finset.sum_nonneg fun n _=> jumpCap_nn _ _ _ n _
 change 2*x^(-2*σ-1)*netJump z x y^2≤_
 by_cases h:1≤x
 · rw [netJump,if_pos h,if_pos (h.trans hp),sub_add_cancel]
   by_cases e:⌊y⌋₊=⌊x⌋₊
   · simpa [nextJump,e] using hn
   have hc:⌊x⌋₊+1≤⌊y⌋₊:=Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.floor_mono hp) (Ne.symm e))
   have hb:=(Nat.cast_le (α:=ℝ) |>.mpr hc).trans (Nat.floor_le (hx.le.trans hp))
   have ha:x<((⌊x⌋₊+1:ℕ):ℝ):=by simpa using Nat.lt_floor_add_one x
   have hm:⌊x⌋₊+1∈Finset.Icc 2 ⌊2*T⌋₊:=by
     rw [Finset.mem_Icc]
     exact ⟨Nat.add_le_add_right (Nat.le_floor (by simpa using h:((1:ℕ):ℝ)≤x)) 1,Nat.le_floor (hb.trans (by
       unfold y; nlinarith))⟩
   rw [nextJump,if_neg e]
   exact (jump_cap_bound hx hu hu' hs hs' ha hb z).trans
     (Finset.single_le_sum (f:=fun n=> jumpCap z u σ n x) (fun _ _=> jumpCap_nn _ _ _ _ _) hm)
 have he:=Nat.floor_eq_zero.mpr (lt_of_not_ge h)
 by_cases b:1≤y
 · have e:⌊y⌋₊=1:=(Nat.floor_eq_iff (hx.le.trans hp)).mpr (by push_cast; constructor <;> linarith)
   simpa [netJump,nextJump,h,b,he,e,sieve_one hz] using hn
 simpa [netJump,nextJump,h,b,he,Nat.floor_eq_zero.mpr (lt_of_not_ge b)] using hn
theorem dilation_bounds {T:ℝ} (ht:1<T) :
   0≤1/(4*T)∧1/(4*T)≤1∧1/(4*T)∈Icc (1/(4*T)) (1/(2*T)) ∧
   ∀ x≤T,1/(4*T)*x<1:=by
 have hp:=zero_lt_one.trans ht
 have hu:0≤1/(4*T):=by positivity
 refine ⟨hu,?_,⟨le_rfl,?_⟩,?_⟩
 · field_simp
   linarith
 · field_simp
   norm_num
 intro x hx
 refine (mul_le_mul_of_nonneg_left hx hu).trans_lt ?_
 field_simp
 norm_num
def slopeCost (z u σ x:ℝ):=2*(sieveLinear z*u)^2*x^(1-2*σ)
def jumpCost (T z u σ x:ℝ):=∑ n∈Finset.Icc 2 ⌊2*T⌋₊,jumpCap z u σ n x
theorem small_dominant {x u σ T z:ℝ} (hx:0<x) (ht:x≤T) (hu:0≤u) (hu':u≤1)
   (hw:u*x<1) (hs:0≤σ) (hs':σ≤3/4) (hz:1<z) :
   sieveEnergy z u σ x≤jumpCost T z u σ x+slopeCost z u σ x:=by
 let y:=(1+u)*x
 have hp:x≤y:=by unfold y; nlinarith
 have hq:y<x+1:=by unfold y; linarith
 have he:mellinDifference (mollifierError (sieveRange z) (sieveWeight z)) u x =
     ((netJump z x y - sieveLinear z*u*x:ℝ):ℂ):=by
   rw [mellinDifference,mollifierError,mollifierError,sub_sub_sub_comm,floor_change hz hx.le hp hq]
   unfold netJump unitJump
   simp only [indicator_apply,mem_Ici,show (1+u)*x=y from rfl]
   by_cases ha:1≤y <;> by_cases hb:1≤x <;> simp [ha,hb] <;> unfold y <;> push_cast <;> ring
 rw [sieveEnergy,diffEnergy,energyDensity,he,Complex.norm_real,Real.norm_eq_abs,sq_abs]
 refine le_trans ?_ (add_le_add_left (small_jump hx ht hu hu' hw hs hs' hz) _)
 have ha:x^(1-2*σ)=x^(-2*σ-1)*x^2:=by
   rw [show 1-2*σ=-2*σ-1+(2:ℝ) by ring,rpow_add hx,rpow_two]
 rw [slopeCost,ha]
 change _≤2*_*netJump z x y^2+_
 linarith only [mul_nonneg (rpow_nonneg hx.le (-2*σ-1)) (sq_nonneg (netJump z x y+sieveLinear z*u*x))]
theorem jumpCap_int (z u σ:ℝ) (n:ℕ):Integrable (jumpCap z u σ n):=
 (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const measure_Ico_lt_top.ne)
theorem jump_integral {T z u σ:ℝ} (hu:0≤u) :
   (∫ x,jumpCost T z u σ x)≤16*u *
     ∑ n∈Finset.Icc 2 ⌊2*T⌋₊,sieveCoeff z n^2/(n:ℝ)^(2*σ):=by
 unfold jumpCost
 rw [integral_finsetSum _ (fun n _=> jumpCap_int z u σ n),Finset.mul_sum]
 refine Finset.sum_le_sum fun n hn=> ?_
 have hp:0<n:=lt_of_lt_of_le (by decide:0<2) (Finset.mem_Icc.mp hn).1
 rw [jumpCap,integral_indicator measurableSet_Ico,setIntegral_const,smul_eq_mul,volume_real_Ico]
 have hw:max ((n:ℝ)-n/(1+u)) 0≤u*n:=by
   refine max_le ?_ (by positivity)
   field_simp
   nlinarith [mul_nonneg (sq_nonneg u) (Nat.cast_nonneg (α:=ℝ) n)]
 exact (mul_le_mul_of_nonneg_right hw (by positivity)).trans_eq (by field_simp)
def delay (T σ:ℝ):=exp (-(1/8)*(σ-1/2)*log T)
theorem decay_delay {T σ:ℝ} (ht:1<T) (hs:1/2≤σ) :
   T^(-2*σ)≤1/T*delay T σ:=by
 have hp:=zero_lt_one.trans ht
 rw [one_div,inv_mul_eq_div,le_div_iff₀ hp,←rpow_add_one hp.ne',rpow_def_of_pos hp,delay]
 exact exp_le_exp.mpr (by nlinarith [log_pos ht])
theorem slope_integral {T σ:ℝ} (ht:1<T) (hl:8≤log T) (hs:1/2≤σ) (hh:σ≤3/4) :
   IntegrableOn (slopeCost (mollifierLength T) (1/(4*T)) σ) (Ioc 0 T) ∧
   (∫ x in Ioc 0 T,slopeCost (mollifierLength T) (1/(4*T)) σ x) ≤
     640^2/T*delay T σ:=by
 have hp:=zero_lt_one.trans ht
 have h:-1<1-2*σ:=by linarith
 refine ⟨((intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=T) h).1.const_mul _),?_⟩
 unfold slopeCost
 rw [integral_const_mul,←intervalIntegral.integral_of_le hp.le,integral_rpow (.inl h),
   zero_rpow (by linarith:1-2*σ+1≠0),sub_zero]
 have he:|sieveLinear (mollifierLength T)|≤640:=
   (sieve_linear ht).trans (div_le_self (by norm_num) (by linarith))
 have hc:=pow_le_pow_left₀ (abs_nonneg _) he 2
 rw [sq_abs] at hc
 rw [mul_pow,show 1-2*σ+1=-2*σ+(2:ℝ) by ring,rpow_add hp,rpow_two]
 refine le_trans (b:=640^2*T^(-2*σ)) ?_
   ((mul_le_mul_of_nonneg_left (decay_delay ht hs) (by norm_num:(0:ℝ)≤640^2)).trans_eq (by ring))
 have hd:0< -2*σ+2:=by linarith
 field_simp
 rw [div_le_iff₀ (by linarith:0< -σ+1)]
 linarith [sq_nonneg (sieveLinear (mollifierLength T))]
def smallBudget:=4*exp (1/8)*diagonalBudget+640^2
theorem small_energy {T σ:ℝ} (ht:1<T) (hl:8≤log T)
   (hs:1/2+1/log T≤σ) (hh:σ≤3/4) :
   IntegrableOn (sieveEnergy (mollifierLength T) (1/(4*T)) σ) (Ioc 0 T) ∧
   (∫ x in Ioc 0 T,sieveEnergy (mollifierLength T) (1/(4*T)) σ x) ≤
     smallBudget/T*delay T σ:=by
 let z:=mollifierLength T
 let u:=1/(4*T)
 have hp:=zero_lt_one.trans ht
 have hu:0≤u:=by unfold u; positivity
 have hq:u≤1:=by unfold u; field_simp; linarith
 have hσ:1/2≤σ:=by linarith [show 0<1/log T by have:=log_pos ht; positivity]
 obtain ⟨hi,he⟩:=slope_integral ht hl hσ hh
 have hj:Integrable (jumpCost T z u σ):=integrable_finsetSum _ fun n _=> jumpCap_int z u σ n
 have ha:=(hj.integrableOn (s:=Ioc 0 T)).add hi
 have hb:∀ᵐ x ∂volume.restrict (Ioc 0 T),‖sieveEnergy z u σ x‖ ≤
     jumpCost T z u σ x+slopeCost z u σ x:=by
   filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
   rw [Real.norm_eq_abs,abs_of_nonneg (energy_nn hx.1 _ _ _)]
   exact small_dominant hx.1 hx.2 hu hq ((mul_le_mul_of_nonneg_left hx.2 hu).trans_lt
     (by unfold u; field_simp; norm_num)) (by linarith) hh (length_log ht).1
 have hf:=ha.mono' (energy_meas z u σ).aestronglyMeasurable hb
 refine ⟨hf,(integral_mono_ae hf ha (hb.mono fun x h=> (le_abs_self _).trans h)).trans ?_⟩
 simp only [Pi.add_apply]
 rw [integral_add hj.integrableOn hi]
 have hj':=setIntegral_le_integral (s:=Ioc 0 T) hj (Eventually.of_forall fun x=>
   Finset.sum_nonneg fun _ _=> jumpCap_nn _ _ _ _ x)
 have hd:=mollifier_diagonal_gain ht hl hs (Finset.Icc 2 ⌊2*T⌋₊) (fun _ h=> (Finset.mem_Icc.mp h).1)
 refine (add_le_add (hj'.trans ((jump_integral hu).trans
   (mul_le_mul_of_nonneg_left hd (by positivity)))) he).trans_eq ?_
 unfold smallBudget delay u
 ring
theorem smallBudget_pos:0<smallBudget:=by
 have:=eulerBudget_pos
 unfold smallBudget diagonalBudget
 positivity
theorem delay_pos (T σ:ℝ):0<delay T σ:=exp_pos _
theorem hermite_nat {a:ℕ} (ha:0<a) (n:ℕ) :
   (∑ j∈Finset.range a,(((n+j)/a:ℕ):ℝ))=n:=by
 induction n with
 | zero=>
   rw [Nat.cast_zero]
   exact Finset.sum_eq_zero fun j hj=> by
     rw [zero_add,Nat.div_eq_of_lt (Finset.mem_range.mp hj),Nat.cast_zero]
 | succ n ih=>
   let f (j:ℕ):ℝ:=((n+j)/a:ℕ)
   have he:=Finset.sum_range_succ f a
   rw [Finset.sum_range_succ'] at he
   have hf:f a=f 0+1:=by simp [f,Nat.add_div_right _ ha]
   rw [hf] at he
   change (∑ j∈Finset.range a,f j)=n at ih
   simp only [add_assoc,add_comm 1,Nat.cast_add,Nat.cast_one]
   change (∑ j∈Finset.range a,f (j+1))=(n:ℝ)+1
   linarith
theorem hermite_floor {g a:ℕ} (hg:0<g) (ha:0<a) {x:ℝ} (hx:0≤x) :
   (∑ j∈Finset.range a,(⌊(x+g*j)/(↑(g*a:ℕ):ℝ)⌋₊:ℝ))=⌊x/g⌋₊:=by
 refine Eq.trans ?_ (hermite_nat ha ⌊x/g⌋₊)
 refine Finset.sum_congr rfl fun j _=> ?_
 rw [show (x+g*j)/(↑(g*a:ℕ):ℝ)=(x/g+j)/a by push_cast; field_simp,
   Nat.floor_div_natCast,Nat.floor_add_natCast (by positivity)]
theorem hermite_sum {g a:ℕ} (hg:0<g) (ha:0<a) {x h:ℝ} (hx:0≤x) (hh:0≤h) :
   ∑ j∈Finset.range a,divisorIncrement (x+g*j) h (g*a)=divisorIncrement x h g:=by
 simp only [divisorIncrement,add_right_comm x _ h,Finset.sum_sub_distrib,Finset.sum_const,
   Finset.card_range,nsmul_eq_mul]
 rw [hermite_floor hg ha (add_nonneg hx hh),hermite_floor hg ha hx,Nat.cast_mul]
 field_simp
theorem increment_shift {d:ℕ} (hd:0<d) {x h:ℝ} (hx:0≤x) (hh:0≤h) (k:ℕ) :
   divisorIncrement (x+d*k) h d=divisorIncrement x h d:=by
 have he (y:ℝ) (hy:0≤y):⌊(y+d*k)/d⌋₊=⌊y/d⌋₊+k:=by
   rw [show (y+d*k)/d=y/d+k by field_simp,Nat.floor_add_natCast (by positivity)]
 rw [divisorIncrement,divisorIncrement,add_right_comm x _ h,he _ (by positivity),he _ hx]
 push_cast
 ring
theorem increment_mod {g a:ℕ} (hg:0<g) (ha:0<a) {x h:ℝ} (hx:0≤x)
   (hh:0≤h) (k:ℕ) :
   divisorIncrement (x+g*k) h (g*a)=divisorIncrement (x+g*(k%a:ℕ)) h (g*a):=by
 have he:x+g*k=x+g*(k%a:ℕ)+(↑(g*a:ℕ):ℝ)*(k/a:ℕ):=by
   have h₁:(↑(k%a:ℕ):ℝ)+a*(k/a:ℕ)=k:=by exact_mod_cast Nat.mod_add_div k a
   push_cast
   linear_combination -(g:ℝ)*h₁
 rw [he,increment_shift (by positivity) (by positivity) hh]
theorem residue_product {a b:ℕ} (ha:0<a) (hb:0<b) (hc:a.Coprime b)
   (f g:ℕ→ℝ) :
   (∑ k∈Finset.range (a*b),f (k%a)*g (k%b)) =
     (∑ i∈Finset.range a,f i)*∑ j∈Finset.range b,g j:=by
 rw [Finset.sum_mul_sum,←Finset.sum_product']
 refine Finset.sum_bij (fun k _=> (k%a,k%b)) ?_ ?_ ?_ (fun _ _=> rfl)
 · exact fun k _=> Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt k ha),
     Finset.mem_range.mpr (Nat.mod_lt k hb)⟩
 · intro i hi j hj he
   have hm:i % (a*b)=j % (a*b):=(Nat.modEq_and_modEq_iff_modEq_mul hc).mp
     ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
   rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hi),Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] at hm
 · rintro ⟨i,j⟩ h
   obtain ⟨hi,hj⟩:=Finset.mem_product.mp h
   let k:=Nat.chineseRemainder hc i j
   exact ⟨k,Finset.mem_range.mpr (Nat.chineseRemainder_lt_mul hc _ _ ha.ne' hb.ne'),
     Prod.ext (Eq.trans k.prop.1 (Nat.mod_eq_of_lt (Finset.mem_range.mp hi)))
       (Eq.trans k.prop.2 (Nat.mod_eq_of_lt (Finset.mem_range.mp hj)))⟩
theorem crt_increments {g a b:ℕ} (hg:0<g) (ha:0<a) (hb:0<b) (hc:a.Coprime b)
   {x h:ℝ} (hx:0≤x) (hh:0≤h) :
   ∑ k∈Finset.range (a*b),divisorIncrement (x+g*k) h (g*a) *
     divisorIncrement (x+g*k) h (g*b)=divisorIncrement x h g^2:=by
 let F (n k:ℕ):=divisorIncrement (x+g*k) h (g*n)
 refine Eq.trans ?_ ((residue_product ha hb hc (F a) (F b)).trans ?_)
 · refine Finset.sum_congr rfl fun k _=> ?_
   exact congrArg₂ (·*·) (increment_mod hg ha hx hh k) (increment_mod hg hb hx hh k)
 unfold F
 rw [hermite_sum hg ha hx hh,hermite_sum hg hb hx hh,sq]
theorem increment_add {x y h:ℝ} (d:ℕ) :
   divisorIncrement x (y+h) d=divisorIncrement x y d+divisorIncrement (x+y) h d:=by
 unfold divisorIncrement
 rw [←add_assoc,add_div y h]
 ring
theorem increment_floor_mono {x y h:ℝ} (hy:y≤h) (d:ℕ) :
   divisorIncrement x y d+y/d≤divisorIncrement x h d+h/d:=by
 simp only [divisorIncrement,sub_add_cancel,sub_le_sub_iff_right,Nat.cast_le]
 exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
theorem increment_meas {f g:ℝ→ℝ} (hf:Measurable f) (hg:Measurable g) (d:ℕ) :
   Measurable (fun x=> divisorIncrement (f x) (g x) d):=by
 unfold divisorIncrement
 fun_prop
theorem bounded_interval {a b C:ℝ} {f:ℝ→ℝ} (hb:a≤b)
   (hm:Measurable f) (h:∀ x∈Icc a b,|f x|≤C) :
   IntervalIntegrable f volume a b:=by
 rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
 refine (integrableOn_const (C:=C) measure_Ioc_lt_top.ne).mono' hm.aestronglyMeasurable ?_
 filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
 rw [Real.norm_eq_abs]
 exact h x (Ioc_subset_Icc_self hx)
theorem increment_int {a b h:ℝ} (ha:0≤a) (hb:a≤b) (hh:0≤h) (d:ℕ) :
   IntervalIntegrable (fun x=> divisorIncrement x h d) volume a b:=
 bounded_interval hb (increment_meas measurable_id measurable_const d)
   (fun _ hx=> divisor_increment_bound (ha.trans hx.1) hh d)
theorem increment_average {d p:ℕ} (hd:0<d) (hp:d∣p)
   {v h:ℝ} (hv:0≤v) (hh:0≤h) :
   (∫ x in v..v+p,divisorIncrement x h d)=0:=by
 let f (x:ℝ):=remainderUnit (x/d)
 have hi {a b:ℝ} (ha:0≤a) (hb:a≤b):IntervalIntegrable f volume a b:=by
   refine bounded_interval (C:=1) hb (by unfold f remainderUnit; fun_prop) fun x hx=> ?_
   have:=ha.trans hx.1
   obtain ⟨h₁,h₂,_⟩:=unit_fraction_bounds (by positivity:0≤x/d)
   exact (abs_of_nonneg h₁).le.trans h₂
 have he:(∫ x in v+p..v+p+h,f x)=∫ x in v..v+h,f x:=by
   rw [add_right_comm v (p:ℝ) h,←intervalIntegral.integral_comp_add_right f]
   refine intervalIntegral.integral_congr fun x hx=> ?_
   rw [uIcc_of_le (by linarith)] at hx
   have:=hv.trans hx.1
   obtain ⟨k,rfl⟩:=hp
   simp only [f,remainderUnit,Nat.cast_mul,show (x+d*k)/d=x/d+k by field_simp,
     Nat.floor_add_natCast (by positivity:0≤x/d),Nat.cast_add]
   ring
 have h₁:=hi hv (show v≤v+p by simp)
 have h₂:=hi (add_nonneg hv hh) (show v+h≤v+p+h by simp)
 have h₃:=hi hv (show v≤v+h by linarith)
 have ha:IntervalIntegrable (fun x=> f (x+h)) volume v (v+p):=
   (IntervalIntegrable.comp_add_right_iff).mpr h₂
 have hf:(fun x=> divisorIncrement x h d)=fun x=> f x - f (x+h):=by
   ext x
   unfold divisorIncrement f remainderUnit
   rw [add_div]
   ring
 rw [hf,intervalIntegral.integral_sub h₁ ha,intervalIntegral.integral_comp_add_right]
 linarith only [he,intervalIntegral.integral_add_adjacent_intervals h₁
   (hi (by positivity) (show v+p≤v+p+h by linarith)),
   intervalIntegral.integral_add_adjacent_intervals h₃ h₂]
theorem increment_square {x h:ℝ} (hx:0≤x) (hh:0≤h) (g:ℕ) :
   divisorIncrement x h g^2 =
     (1-2*remainderUnit (h/g))*divisorIncrement x h g +
     remainderUnit (h/g)*(1-remainderUnit (h/g)):=by
 have h₁:=Nat.floor_le (by positivity:0≤x/g)
 have h₂:=Nat.floor_le (by positivity:0≤h/g)
 have ha:⌊x/g⌋₊+⌊h/g⌋₊≤⌊(x+h)/g⌋₊:=Nat.le_floor (by
   rw [Nat.cast_add,add_div]; linarith)
 have hb:⌊(x+h)/g⌋₊<⌊x/g⌋₊+⌊h/g⌋₊+2:=by
   apply Nat.floor_lt (by positivity) |>.mpr
   push_cast
   rw [add_div]
   linarith [Nat.lt_floor_add_one (x/g),Nat.lt_floor_add_one (h/g)]
 have he:⌊(x+h)/g⌋₊=⌊x/g⌋₊+⌊h/g⌋₊ ∨
     ⌊(x+h)/g⌋₊=⌊x/g⌋₊+⌊h/g⌋₊+1:=by omega
 unfold divisorIncrement remainderUnit
 rcases he with e|e <;> rw [e] <;> push_cast <;> ring
theorem square_average {v h:ℝ} (hv:0≤v) (hh:0≤h) {g:ℕ} (hg:0<g) :
   (∫ x in v..v+g,divisorIncrement x h g^2) =
     (g:ℝ)*remainderUnit (h/g)*(1-remainderUnit (h/g)):=by
 have hl:v≤v+g:=by simp
 refine (intervalIntegral.integral_congr (fun x hx=> increment_square
   (hv.trans (show v≤x by rw [uIcc_of_le hl] at hx; exact hx.1)) hh g)).trans ?_
 rw [intervalIntegral.integral_add ((increment_int hv hl hh g).const_mul _)
   intervalIntegrable_const,intervalIntegral.integral_const_mul,
   increment_average hg (dvd_refl _) hv hh,intervalIntegral.integral_const,smul_eq_mul]
 ring
theorem period_split {f:ℝ→ℝ} {v p:ℝ} (hv:0≤v) (hp:0≤p)
   (hi:∀ a b,0≤a→a≤b→IntervalIntegrable f volume a b) (n:ℕ) :
   (∫ x in v..v+p*n,f x) =
     ∫ x in v..v+p,∑ k∈Finset.range n,f (x+p*k):=by
 rw [intervalIntegral.integral_finsetSum]
 · induction n with
   | zero=> simp
   | succ n ih=>
     rw [Finset.sum_range_succ,←ih,intervalIntegral.integral_comp_add_right f,
       add_right_comm v p (p*n),intervalIntegral.integral_add_adjacent_intervals
         (hi _ _ hv (by simp [mul_nonneg hp])) (hi _ _ (by positivity) (by linarith))]
     push_cast
     ring_nf
 intro k _
 exact (IntervalIntegrable.comp_add_right_iff).mpr (hi _ _ (by positivity) (by linarith))
def fixedPair (h:ℝ) (d e:ℕ) (x:ℝ):=divisorIncrement x h d*divisorIncrement x h e
theorem fixed_int {v y h:ℝ} (hv:0≤v) (hy:v≤y) (hh:0≤h) (d e:ℕ) :
   IntervalIntegrable (fixedPair h d e) volume v y:=by
 refine bounded_interval (C:=1) hy ((increment_meas measurable_id measurable_const d).mul
   (increment_meas measurable_id measurable_const e)) fun x hx=> ?_
 rw [fixedPair,abs_mul]
 exact mul_le_one₀ (divisor_increment_bound (hv.trans hx.1) hh d)
   (abs_nonneg _) (divisor_increment_bound (hv.trans hx.1) hh e)
theorem period_integral {v h:ℝ} (hv:0≤v) (hh:0≤h)
   {d e:ℕ} (hd:0<d) (he:0<e) :
   (∫ x in v..v+d.lcm e,fixedPair h d e x)=(d.lcm e:ℝ)*periodMean h d e:=by
 let g:=d.gcd e
 have hg:0<g:=Nat.gcd_pos_of_pos_left e hd
 obtain ⟨a,b,hc,h₁,h₂⟩:=Nat.exists_coprime d e
 have da:d=g*a:=h₁.trans (mul_comm _ _)
 have eb:e=g*b:=h₂.trans (mul_comm _ _)
 have ha:0<a:=Nat.pos_of_ne_zero (by intro h; simp [h] at da; omega)
 have hb:0<b:=Nat.pos_of_ne_zero (by intro h; simp [h] at eb; omega)
 have hp:d.lcm e=g*(a*b):=by
   apply Nat.eq_of_mul_eq_mul_left hg
   rw [show g*d.lcm e=d*e from Nat.gcd_mul_lcm _ _,da,eb]
   ring
 have hf:(∫ x in v..v+d.lcm e,fixedPair h d e x) =
     (g:ℝ)*remainderUnit (h/g)*(1-remainderUnit (h/g)):=by
   rw [hp,Nat.cast_mul,period_split hv (Nat.cast_nonneg g)
     (fun _ _ h₁ h₂=> fixed_int h₁ h₂ hh d e),←square_average hv hh hg]
   refine intervalIntegral.integral_congr fun x hx=> ?_
   rw [uIcc_of_le (by simp)] at hx
   rw [da,eb]
   exact crt_increments hg ha hb hc (hv.trans hx.1) hh
 rw [hf,periodMean,periodKernel,←Nat.cast_mul,←Nat.gcd_mul_lcm,Nat.cast_mul]
 have hl:=Nat.lcm_pos hd he
 change _=_*((g:ℝ)^2*remainderUnit (h/g)*(1-remainderUnit (h/g))/((g:ℝ)*d.lcm e))
 field_simp
def arcCost (x:ℝ):=remainderUnit x*(1-remainderUnit x)
theorem arc_change {x y:ℝ} (hx:0≤x) (hy:x≤y):|arcCost y - arcCost x|≤y-x:=by
 obtain ⟨ha,hb,_⟩:=unit_fraction_bounds hx
 obtain ⟨hc,hd,_⟩:=unit_fraction_bounds (hx.trans hy)
 have hm:=Nat.floor_mono hy
 unfold arcCost
 rcases hm.eq_or_lt with e|e
 · have he:remainderUnit y - remainderUnit x=y-x:=by unfold remainderUnit; rw [e]; ring
   rw [show _ - _=(remainderUnit y-remainderUnit x)*(1-remainderUnit y-remainderUnit x)
     from (show remainderUnit y*(1-remainderUnit y)-remainderUnit x*(1-remainderUnit x)=_
       by ring),abs_mul,he,abs_of_nonneg (sub_nonneg.mpr hy)]
   exact mul_le_of_le_one_right (by linarith) (abs_le.mpr (by constructor <;> linarith))
 have he:(⌊x⌋₊:ℝ)+1≤⌊y⌋₊:=by exact_mod_cast e
 have h:1-remainderUnit x+remainderUnit y≤y-x:=by unfold remainderUnit; linarith
 rw [abs_le]
 constructor <;> nlinarith [mul_nonneg ha (sub_nonneg.mpr hb),mul_nonneg hc (sub_nonneg.mpr hd)]
theorem mean_formula {d e:ℕ} (hd:0<d) (he:0<e) (h:ℝ) :
   periodMean h d e=((d.gcd e:ℝ)/d.lcm e)*arcCost (h/d.gcd e):=by
 have hg:=Nat.gcd_pos_of_pos_left e hd
 have hl:=Nat.lcm_pos hd he
 rw [periodMean,periodKernel,←Nat.cast_mul,←Nat.gcd_mul_lcm,Nat.cast_mul,arcCost]
 field_simp
theorem mean_change {d e:ℕ} (hd:0<d) (he:0<e)
   {x y:ℝ} (hx:0≤x) (hy:x≤y) :
   |periodMean y d e - periodMean x d e|≤y-x:=by
 have hg:=Nat.gcd_pos_of_pos_left e hd
 have hl:(1:ℝ)≤d.lcm e:=by exact_mod_cast Nat.lcm_pos hd he
 rw [mean_formula hd he,mean_formula hd he,←mul_sub,abs_mul,abs_of_nonneg (by positivity)]
 refine (mul_le_mul_of_nonneg_left (arc_change (by positivity)
   (div_le_div_of_nonneg_right hy (Nat.cast_nonneg (d.gcd e)))) (by positivity)).trans ?_
 rw [←sub_div]
 exact le_trans (le_of_eq (by field_simp:_=(y-x)/d.lcm e)) (div_le_self (by linarith) hl)
theorem mean_bound {d e:ℕ} (hd:0<d) (he:0<e) {h:ℝ} (hh:0≤h) :
   |periodMean h d e|≤1:=by
 have hl:=Nat.lcm_pos hd he
 have hg:=Nat.gcd_pos_of_pos_left e hd
 have hd':(d.gcd e:ℝ)≤d.lcm e:=by
   exact_mod_cast (Nat.gcd_le_left e hd).trans (Nat.le_of_dvd hl (Nat.dvd_lcm_left d e))
 obtain ⟨ha,hb,_⟩:=unit_fraction_bounds (by positivity:0≤h/d.gcd e)
 rw [mean_formula hd he,arcCost,abs_of_nonneg (mul_nonneg (by positivity)
   (mul_nonneg ha (sub_nonneg.mpr hb)))]
 exact mul_le_one₀ ((div_le_one (by positivity)).mpr hd') (mul_nonneg ha (by linarith))
   (mul_le_one₀ hb (by linarith) (by linarith))
theorem frozen_change {x h y w:ℝ} (hy:h≤y)
   (hw:y≤h+w) {d:ℕ} (hd:0<d) :
   |divisorIncrement x y d - divisorIncrement x h d|≤divisorIncrement (x+h) w d+2*w:=by
 have h₁:=increment_floor_mono (x:=x) hy d
 have h₂:=increment_floor_mono (x:=x) hw d
 rw [increment_add] at h₂
 have hw':0≤w:=by linarith
 have ha:w/d≤w:=div_le_self hw' (by exact_mod_cast hd)
 have hb:=div_le_div_of_nonneg_right hy (Nat.cast_nonneg (α:=ℝ) d)
 have hc:=div_le_div_of_nonneg_right hw (Nat.cast_nonneg (α:=ℝ) d)
 rw [add_div] at hc h₂
 have h₃:=increment_floor_mono (x:=x+h) hw' d
 rw [show divisorIncrement (x+h) 0 d=0 by simp [divisorIncrement],zero_div] at h₃
 rw [abs_le]
 constructor <;> linarith
def corrError (u:ℝ) (d e:ℕ) (x:ℝ):=fixedPair (u*x) d e x - periodMean (u*x) d e
theorem corr_bound {x u:ℝ} (hx:0≤x) (hu:0≤u) {d e:ℕ} (hd:0<d) (he:0<e) :
   |corrError u d e x|≤2:=by
 unfold corrError fixedPair
 refine (abs_sub _ _).trans ?_
 rw [abs_mul]
 have h:=mul_le_one₀ (divisor_increment_bound hx (mul_nonneg hu hx) d)
   (abs_nonneg _) (divisor_increment_bound hx (mul_nonneg hu hx) e)
 linarith [mean_bound hd he (mul_nonneg hu hx)]
theorem corr_int {a b u:ℝ} (ha:0≤a) (hb:a≤b) (hu:0≤u)
   {d e:ℕ} (hd:0<d) (he:0<e):IntervalIntegrable (corrError u d e) volume a b:=by
 refine bounded_interval hb ?_ fun _ hx=> corr_bound (ha.trans hx.1) hu hd he
 unfold corrError fixedPair divisorIncrement periodMean periodKernel remainderUnit
 fun_prop
theorem frozen_pair {x h y w:ℝ} (hx:0≤x) (hh:0≤h) (hy:h≤y)
   (hw:y≤h+w) {d e:ℕ} (hd:0<d) (he:0<e) :
   |(fixedPair y d e x - periodMean y d e) - (fixedPair h d e x - periodMean h d e)| ≤
     divisorIncrement (x+h) w d+divisorIncrement (x+h) w e+5*w:=by
 rw [sub_sub_sub_comm]
 refine (abs_sub _ _).trans ?_
 have ha:=mean_change hd he hh hy
 have hb:|fixedPair y d e x - fixedPair h d e x| ≤
     (divisorIncrement (x+h) w d+2*w)+(divisorIncrement (x+h) w e+2*w):=by
   rw [show fixedPair y d e x - fixedPair h d e x =
     (divisorIncrement x y d - divisorIncrement x h d)*divisorIncrement x y e +
     divisorIncrement x h d*(divisorIncrement x y e-divisorIncrement x h e) by unfold fixedPair; ring]
   refine (abs_add_le _ _).trans ?_
   rw [abs_mul,abs_mul]
   exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (divisor_increment_bound hx
     (hh.trans hy) e)).trans (frozen_change hy hw hd))
     ((mul_le_of_le_one_left (abs_nonneg _) (divisor_increment_bound hx hh d)).trans
       (frozen_change hy hw he))
 linarith
theorem translated_average {v h w:ℝ} (hv:0≤v) (hh:0≤h) (hw:0≤w)
   {d p:ℕ} (hd:0<d) (hp:d∣p) :
   IntervalIntegrable (fun x=> divisorIncrement (x+h) w d) volume v (v+p) ∧
   (∫ x in v..v+p,divisorIncrement (x+h) w d)=0:=by
 constructor
 · exact (IntervalIntegrable.comp_add_right_iff).mpr
     (increment_int (add_nonneg hv hh) (by simp) hw d)
 rw [intervalIntegral.integral_comp_add_right (fun x=> divisorIncrement x w d),add_right_comm v]
 exact increment_average hd hp (add_nonneg hv hh) hw
theorem freeze_integral {u v:ℝ} (hu:0≤u) (hv:0≤v)
   {d e:ℕ} (hd:0<d) (he:0<e) :
   |∫ x in v..v+d.lcm e,corrError u d e x|≤5*u*(d.lcm e:ℝ)^2:=by
 let p:=d.lcm e
 let h:=u*v
 let w:=u*p
 have hh:0≤h:=mul_nonneg hu hv
 have hw:0≤w:=mul_nonneg hu (Nat.cast_nonneg _)
 have hl:v≤v+p:=by simp
 obtain ⟨i₁,e₁⟩:=translated_average hv hh hw hd (Nat.dvd_lcm_left d e)
 obtain ⟨i₂,e₂⟩:=translated_average hv hh hw he (Nat.dvd_lcm_right d e)
 have hi:=(fixed_int hv hl hh d e).sub (intervalIntegrable_const (c:=periodMean h d e))
 have hz:(∫ x in v..v+p,fixedPair h d e x - periodMean h d e)=0:=by
   rw [intervalIntegral.integral_sub (fixed_int hv hl hh d e) intervalIntegrable_const,
     period_integral hv hh hd he,intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left,sub_self]
 rw [←sub_zero (∫ x in v..v+d.lcm e,corrError u d e x),←hz,
   ← intervalIntegral.integral_sub (corr_int hv hl hu hd he) hi,←Real.norm_eq_abs]
 refine (intervalIntegral.norm_integral_le_of_norm_le hl ?_
   ((i₁.add i₂).add (intervalIntegrable_const (c:=5*w)))).trans_eq ?_
 · filter_upwards with x hx
   rw [Real.norm_eq_abs]
   exact frozen_pair (hv.trans hx.1.le) hh (mul_le_mul_of_nonneg_left hx.1.le hu)
     (by unfold h w; rw [←mul_add]; exact mul_le_mul_of_nonneg_left hx.2 hu) hd he
 rw [intervalIntegral.integral_add (i₁.add i₂) intervalIntegrable_const,
   intervalIntegral.integral_add i₁ i₂,e₁,e₂,intervalIntegral.integral_const,smul_eq_mul]
 unfold w p
 ring
theorem cumulative_error {T Y p K:ℝ} (ht:0≤T) (hy:T≤Y) (hp:0<p) (hk:0≤K)
   {f:ℝ→ℝ} (hi:∀ a b,0≤a→a≤b→IntervalIntegrable f volume a b)
   (hf:∀ x,0≤x→|f x|≤2) (hh:∀ v,0≤v→|∫ x in v..v+p,f x|≤K*p^2) :
   |∫ x in T..Y,f x|≤(2+K*Y)*p:=by
 have he (n:ℕ):|∫ x in T..T+n*p,f x|≤n*(K*p^2):=by
   induction n with
   | zero=> simp
   | succ n ih=>
     have hn:T≤T+n*p:=le_add_of_nonneg_right (by positivity)
     push_cast
     rw [add_mul,one_mul,←add_assoc,←intervalIntegral.integral_add_adjacent_intervals
       (hi _ _ ht hn) (hi _ _ (ht.trans hn) (by linarith)),add_mul,one_mul]
     exact (abs_add_le _ _).trans (add_le_add ih (hh _ (ht.trans hn)))
 let n:=⌊(Y-T)/p⌋₊
 have hn:=(le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hy) hp.le))
 have hn':T+n*p≤Y:=by unfold n; linarith
 have hl:=(div_lt_iff₀ hp).mp (Nat.lt_floor_add_one ((Y-T)/p))
 have hm:T≤T+n*p:=le_add_of_nonneg_right (by positivity)
 rw [←intervalIntegral.integral_add_adjacent_intervals (hi _ _ ht hm) (hi _ _ (ht.trans hm) hn')]
 refine (abs_add_le _ _).trans ((add_le_add (d:=2*p) (he n) ?_).trans ?_)
 · exact (show |∫ x in T+n*p..Y,f x|≤2*p by
     rw [←Real.norm_eq_abs]
     refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=2) ?_).trans ?_
     · intro x hx
       rw [uIoc_of_le hn'] at hx
       rw [Real.norm_eq_abs]
       exact hf _ ((ht.trans hm).trans hx.1.le)
     rw [abs_of_nonneg (sub_nonneg.mpr hn')]
     unfold n
     linarith)
 have hb:(n:ℝ)*p≤Y:=by linarith
 linarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg hk hp.le)]
theorem pair_total {z u T Y:ℝ} (hz:1<z) (hu:0≤u) (ht:0≤T) (hy:T≤Y)
   {d e:ℕ} (hd:d∈sieveRange z) (he:e∈sieveRange z) :
   |∫ x in T..Y,corrError u d e x|≤(2+5*u*Y)*z^2:=by
 have hz':=(zero_lt_one.trans hz).le
 obtain ⟨ha,ha'⟩:=(sieveRange_mem hz').mp hd
 obtain ⟨hb,hb'⟩:=(sieveRange_mem hz').mp he
 have hp:0<(d.lcm e:ℝ):=by exact_mod_cast Nat.lcm_pos ha hb
 have hq:(d.lcm e:ℝ)≤z^2:=by
   rw [sq]
   have h:d.lcm e≤d*e:=Nat.le_of_dvd (by positivity)
     (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
   exact (Nat.cast_le.mpr h).trans (by rw [Nat.cast_mul]; exact mul_le_mul ha' hb' (by positivity) hz')
 have:=ht.trans hy
 exact (cumulative_error ht hy hp (by positivity:0≤5*u)
   (fun _ _ h k=> corr_int h k hu ha hb) (fun _ h=> corr_bound h hu ha hb)
   (fun _ h=> freeze_integral hu h ha hb)).trans (mul_le_mul_of_nonneg_left hq (by positivity))
def corrSum (z u x:ℝ):=∑ d∈sieveRange z,∑ e∈sieveRange z,
 sieveWeight z d*sieveWeight z e*corrError u d e x
theorem corr_sum_eq (z u x:ℝ) :
   corrSum z u x=weightedIncrement z x (u*x)^2 - pairAverage z (u*x):=by
 simp only [corrSum,corrError,fixedPair,mul_sub,Finset.sum_sub_distrib,weighted_square,pairAverage]
theorem corr_sum_bound {z u T Y:ℝ} (hz:1<z) (hu:0≤u) (ht:0≤T) (hy:T≤Y) :
   IntervalIntegrable (corrSum z u) volume T Y ∧
   |∫ x in T..Y,corrSum z u x|≤(2+5*u*Y)*z^4:=by
 let K:=2+5*u*Y
 have:=ht.trans hy
 have hk:0<K:=by unfold K; positivity
 have hd {d:ℕ} (h:d∈sieveRange z):=((sieveRange_mem (zero_lt_one.trans hz).le).mp h).1
 have hi d (h:d∈sieveRange z) e (k:e∈sieveRange z):=
   (corr_int ht hy hu (hd h) (hd k)).const_mul (sieveWeight z d*sieveWeight z e)
 have hj d (h:d∈sieveRange z):IntervalIntegrable (fun x=>
     ∑ e∈sieveRange z,sieveWeight z d*sieveWeight z e*corrError u d e x) volume T Y:=by
   exact ⟨integrable_finsetSum _ fun e k=> (hi d h e k).1,integrable_finsetSum _ fun e k=> (hi d h e k).2⟩
 constructor
 · unfold corrSum
   exact ⟨integrable_finsetSum _ fun d h=> (hj d h).1,integrable_finsetSum _ fun d h=> (hj d h).2⟩
 unfold corrSum
 rw [intervalIntegral.integral_finsetSum hj,Finset.sum_congr rfl
   (fun d h=> intervalIntegral.integral_finsetSum (hi d h))]
 have he:=pair_error_bound hz (fun d e=> (∫ x in T..Y,corrError u d e x)/K) 0
 have hn (d e:ℕ):periodMean 0 d e=0:=by simp [periodMean,periodKernel,remainderUnit]
 simp only [hn,sub_zero,pairAverage,mul_zero,Finset.sum_const_zero] at he
 specialize he (fun d h e k=> by
   rw [abs_div,abs_of_pos hk,div_le_iff₀ hk,mul_comm]
   exact pair_total hz hu ht hy h k)
 simp only [←mul_div_assoc,←Finset.sum_div,abs_div,abs_of_pos hk] at he
 simp only [intervalIntegral.integral_const_mul]
 exact (div_le_iff₀ hk).mp he |>.trans_eq (mul_comm _ _)
def tailSlice (f:ℝ→ℝ) (σ y x:ℝ):=if x<y then y^(-2*σ-2)*f x else 0
theorem slice_integral (f:ℝ→ℝ) (σ T y:ℝ) :
   (∫ x in Ioi T,tailSlice f σ y x)=y^(-2*σ-2)*∫ x in Ioc T y,f x:=by
 have he:tailSlice f σ y=(Iio y).indicator (fun x=> y^(-2*σ-2)*f x):=by
   ext x
   simp [tailSlice,indicator_apply]
 rw [he,setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,←integral_Ioc_eq_integral_Ioo,
   integral_const_mul]
theorem slice_tail {T σ:ℝ} (ht:0<T) (hs:1/2<σ) (f:ℝ→ℝ)
   {x:ℝ} (hx:T<x) :
   (2*σ+1)*(∫ y in Ioi T,tailSlice f σ y x)=x^(-2*σ-1)*f x:=by
 have he:(fun y=> tailSlice f σ y x)=(Ioi x).indicator (fun y=> y^(-2*σ-2)*f x):=by
   ext y
   simp [tailSlice,indicator_apply]
 rw [he,setIntegral_indicator measurableSet_Ioi,Ioi_inter_Ioi,max_eq_right hx.le,integral_mul_const,
   integral_Ioi_rpow_of_lt (by linarith) (ht.trans hx),show -2*σ-2+1=-2*σ-1 by ring]
 have h:2*σ+1≠0:=by linarith
 rw [show -2*σ-1=-(2*σ+1) by ring,neg_div_neg_eq,←mul_assoc,mul_div_cancel₀ _ h]
theorem slice_nonneg {f:ℝ→ℝ} (hf:∀ x,0≤f x) {y:ℝ} (hy:0≤y) (σ x:ℝ) :
   0≤tailSlice f σ y x:=by
 unfold tailSlice
 split
 · exact mul_nonneg (rpow_nonneg hy _) (hf _)
 exact le_rfl
theorem slice_bound {T σ C:ℝ} (ht:0<T) {f:ℝ→ℝ}
   (hb:∀ y,T≤y→(∫ x in Ioc T y,f x)≤C*y^2) {y:ℝ} (hy:T<y) :
   (∫ x in Ioi T,tailSlice f σ y x)≤C*y^(-2*σ):=by
 have hp:=ht.trans hy
 rw [slice_integral]
 refine (mul_le_mul_of_nonneg_left (hb y hy.le) (by positivity:0≤y^(-2*σ-2))).trans_eq ?_
 rw [mul_left_comm,←rpow_two,←rpow_add hp,sub_add_cancel]
theorem slice_prod {T σ C:ℝ} (ht:0<T) (hs:1/2<σ) {f:ℝ→ℝ}
   (hm:Measurable f) (hf:∀ x,0≤f x)
   (hi:∀ y,T≤y→IntegrableOn f (Ioc T y))
   (hb:∀ y,T≤y→(∫ x in Ioc T y,f x)≤C*y^2) :
   Integrable (Function.uncurry (tailSlice f σ)) ((volume.restrict (Ioi T)).prod
     (volume.restrict (Ioi T))):=by
 let μ:=volume.restrict (Ioi T)
 have ha:AEStronglyMeasurable (Function.uncurry (tailSlice f σ)) (μ.prod μ):=by
   apply Measurable.aestronglyMeasurable
   exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
     ((measurable_fst.pow_const _).mul (hm.comp measurable_snd)) measurable_const
 apply (integrable_prod_iff ha).mpr
 constructor
 · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
   change T<y at hy
   have he:tailSlice f σ y=(Iio y).indicator (fun x=> y^(-2*σ-2)*f x):=by
     ext x
     simp [tailSlice,indicator_apply]
   change Integrable (tailSlice f σ y) μ
   rw [he,integrable_indicator_iff measurableSet_Iio,IntegrableOn,show μ=volume.restrict (Ioi T) from rfl,
     Measure.restrict_restrict measurableSet_Iio,inter_comm,Ioi_inter_Iio]
   exact ((hi y hy.le).mono_set Ioo_subset_Ioc_self).const_mul _
 refine ((integrableOn_Ioi_rpow_of_lt (by linarith:-2*σ< -1) ht).const_mul C).mono'
   ha.norm.integral_prod_right' ?_
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
 change T<y at hy
 simp only [Function.uncurry,Real.norm_eq_abs,
   abs_of_nonneg (slice_nonneg hf (ht.trans hy).le σ _)]
 rw [abs_of_nonneg (integral_nonneg (slice_nonneg hf (ht.trans hy).le σ))]
 exact slice_bound ht hb hy
theorem weighted_tail {T σ C:ℝ} (ht:0<T) (hs:1/2<σ) {f:ℝ→ℝ}
   (hm:Measurable f) (hf:∀ x,0≤f x)
   (hi:∀ y,T≤y→IntegrableOn f (Ioc T y))
   (hb:∀ y,T≤y→(∫ x in Ioc T y,f x)≤C*y^2) :
   IntegrableOn (fun x=> x^(-2*σ-1)*f x) (Ioi T) ∧
   (∫ x in Ioi T,x^(-2*σ-1)*f x)≤(2*σ+1)*C*(T^(-2*σ+1)/(2*σ-1)):=by
 have hp:=slice_prod ht hs hm hf hi hb
 have he:(fun x=> (2*σ+1)*∫ y in Ioi T,tailSlice f σ y x)=ᵐ[volume.restrict (Ioi T)]
     fun x=> x^(-2*σ-1)*f x:=by
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using slice_tail ht hs _ hx
 refine ⟨(hp.integral_prod_right.const_mul _).congr he,?_⟩
 rw [←integral_congr_ae he,integral_const_mul,←integral_integral_swap (f:=tailSlice f σ) hp]
 have ha:-2*σ< -1:=by linarith
 have h:(∫ y in Ioi T,∫ x in Ioi T,tailSlice f σ y x)≤∫ y in Ioi T,C*y^(-2*σ):=by
   refine integral_mono_ae hp.integral_prod_left
     ((integrableOn_Ioi_rpow_of_lt ha ht).const_mul C) ?_
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using slice_bound ht hb hy
 refine (mul_le_mul_of_nonneg_left h (by linarith:0≤2*σ+1)).trans_eq ?_
 rw [integral_const_mul,integral_Ioi_rpow_of_lt ha ht]
 rw [show -2*σ+1=-(2*σ-1) by ring,neg_div_neg_eq,mul_assoc]
theorem tail_constant {T σ C:ℝ} (ht:1<T) (hs:1/2+1/log T≤σ) (hh:σ≤3/4)
   (hc:0≤C) :
   (2*σ+1)*(C/(T*log T))*(T^(-2*σ+1)/(2*σ-1))≤(2*C)/T*delay T σ:=by
 have hp:=zero_lt_one.trans ht
 have hl:=log_pos ht
 have ha:1/2<σ:=by linarith [show 0<1/log T by positivity]
 have hd:0<2*σ-1:=by linarith
 refine le_trans (b:=2*C*T^(-2*σ)) ?_
   ((mul_le_mul_of_nonneg_left (decay_delay ht ha.le) (by positivity:0≤2*C)).trans_eq (by ring))
 rw [rpow_add_one hp.ne']
 have he:2*σ+1≤2*(log T*(2*σ-1)):=by
   have:=(div_le_iff₀ hl).mp (show 1/log T≤σ-1/2 by linarith)
   linarith
 field_simp
 nlinarith
def movingSquare (z u x:ℝ):=weightedIncrement z x (u*x)^2
theorem moving_meas (z u:ℝ):Measurable (movingSquare z u):=by
 unfold movingSquare weightedIncrement divisorIncrement
 fun_prop
theorem moving_integral {T Y z u:ℝ} (ht:0≤T) (hy:T≤Y) (hz:1<z)
   (hl:1≤log z) (hu:0≤u) :
   IntegrableOn (movingSquare z u) (Ioc T Y) ∧
   (∫ x in Ioc T Y,movingSquare z u x) ≤
     (2+5*u*Y)*z^4+(12800*eulerBudget)*(u*Y)/log z*Y:=by
 let M:=12800*eulerBudget*(u*Y)/log z
 have he:=eulerBudget_pos
 have hp:=ht.trans hy
 have hL:=log_pos hz
 have hm:0≤M:=by unfold M; positivity
 obtain ⟨hi,hb⟩:=corr_sum_bound hz hu ht hy
 rw [intervalIntegral.integral_of_le hy] at hb
 have ha:=hi.1.add (integrableOn_const (C:=M) measure_Ioc_lt_top.ne)
 have hd:∀ᵐ x ∂volume.restrict (Ioc T Y),‖movingSquare z u x‖≤corrSum z u x+M:=by
   filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
   rw [Real.norm_eq_abs,movingSquare,abs_of_nonneg (sq_nonneg _),corr_sum_eq]
   have h:=(pair_average_bound hz hl (mul_nonneg hu (ht.trans hx.1.le))).trans
     (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans
       (mul_le_mul_of_nonneg_left hx.2 hu)) (by positivity)) hL.le)
   unfold M
   linarith
 have hf:=ha.mono' (moving_meas z u).aestronglyMeasurable hd
 refine ⟨hf,(integral_mono_ae hf ha (hd.mono fun x h=> (le_abs_self _).trans h)).trans ?_⟩
 simp only [Pi.add_apply]
 rw [integral_add hi.1 (integrableOn_const measure_Ioc_lt_top.ne),setIntegral_const,smul_eq_mul,
   volume_real_Ioc_of_le hy,mul_comm (Y-T)]
 exact add_le_add ((le_abs_self _).trans hb) (mul_le_mul_of_nonneg_left (by linarith) hm)
theorem fourth_length {T:ℝ} (ht:1<T):log T*mollifierLength T^4≤2*T:=by
 have hp:=zero_lt_one.trans ht
 have he:mollifierLength T^4=√T:=by
   apply (log_injOn_pos (by have:=(length_log ht).1; exact pow_pos (zero_lt_one.trans this) _) (sqrt_pos.mpr hp))
   rw [log_pow,(length_log ht).2.1,log_sqrt hp.le]
   push_cast
   ring
 rw [he]
 have hl:=log_le_sub_one_of_pos (sqrt_pos.mpr hp)
 rw [log_sqrt hp.le] at hl
 nlinarith [sq_sqrt hp.le,sqrt_nonneg T]
def tailBudget:=8+25600*eulerBudget
theorem tailBudget_pos:0<tailBudget:=by
 have:=eulerBudget_pos
 unfold tailBudget
 positivity
theorem cumulative_square {T Y:ℝ} (ht:1<T) (hl:8≤log T) (hy:T≤Y) :
   IntegrableOn (movingSquare (mollifierLength T) (1/(4*T))) (Ioc T Y) ∧
   (∫ x in Ioc T Y,movingSquare (mollifierLength T) (1/(4*T)) x) ≤
     tailBudget/(T*log T)*Y^2:=by
 have hp:=zero_lt_one.trans ht
 have hq:=hp.trans_le hy
 have hL:=log_pos ht
 obtain ⟨hz,he,_⟩:=length_log ht
 obtain ⟨hi,h⟩:=moving_integral hp.le hy hz (by linarith) (by positivity:0≤1/(4*T))
 refine ⟨hi,h.trans ?_⟩
 rw [he,tailBudget,add_div,add_mul _ _ (Y^2)]
 refine add_le_add ?_ (le_of_eq (by ring))
 have h₁:=mul_le_mul_of_nonneg_left (fourth_length ht) (by positivity:0≤8*T+5*Y)
 field_simp
 nlinarith [mul_le_mul_of_nonneg_left hy hp.le,mul_le_mul_of_nonneg_right hy hq.le]
theorem large_energy {T σ:ℝ} (ht:1<T) (hl:8≤log T)
   (hs:1/2+1/log T≤σ) (hh:σ≤3/4) :
   IntegrableOn (sieveEnergy (mollifierLength T) (1/(4*T)) σ) (Ioi T) ∧
   (∫ x in Ioi T,sieveEnergy (mollifierLength T) (1/(4*T)) σ x) ≤
     (2*tailBudget)/T*delay T σ:=by
 let z:=mollifierLength T
 let u:=1/(4*T)
 have hp:=zero_lt_one.trans ht
 have hu:0≤u:=by unfold u; positivity
 have hσ:1/2<σ:=by linarith [show 0<1/log T by have:=log_pos ht; positivity]
 obtain ⟨hi,he⟩:=weighted_tail hp hσ (moving_meas z u) (fun x=> sq_nonneg _)
   (fun _ h=> (cumulative_square ht hl h).1) (fun _ h=> (cumulative_square ht hl h).2)
 have ha:sieveEnergy z u σ=ᵐ[volume.restrict (Ioi T)] fun x=> x^(-2*σ-1)*movingSquare z u x:=by
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using energy_high (ht.le.trans
     (le_of_lt hx)) hu z σ
 exact ⟨hi.congr ha.symm,(integral_congr_ae ha).le.trans
   (he.trans (tail_constant ht hs hh tailBudget_pos.le))⟩
def energyBudget:=smallBudget+2*tailBudget
theorem energyBudget_pos:0<energyBudget:=by
 have:=smallBudget_pos
 have:=tailBudget_pos
 unfold energyBudget
 positivity
theorem full_energy {T σ:ℝ} (ht:1<T) (hl:8≤log T)
   (hs:1/2+1/log T≤σ) (hh:σ≤3/4) :
   IntegrableOn (sieveEnergy (mollifierLength T) (1/(4*T)) σ) (Ioi 0) ∧
   (∫ x in Ioi 0,sieveEnergy (mollifierLength T) (1/(4*T)) σ x) ≤
     energyBudget/T*delay T σ:=by
 obtain ⟨hi,he⟩:=small_energy ht hl hs hh
 obtain ⟨hj,hf⟩:=large_energy ht hl hs hh
 have hd:Disjoint (Ioc 0 T) (Ioi T):=disjoint_left.mpr fun _ h k=> not_lt.mpr h.2 k
 rw [←Ioc_union_Ioi_eq_Ioi (zero_lt_one.trans ht).le,setIntegral_union hd measurableSet_Ioi hi hj]
 exact ⟨hi.union hj,(add_le_add he hf).trans_eq (by unfold energyBudget; ring)⟩
def meanBudget:=12800*π*energyBudget
theorem meanBudget_pos:0< meanBudget:=by
 have:=energyBudget_pos
 unfold meanBudget
 positivity
theorem mollifier_mean {T σ:ℝ} (ht:1<T) (hl:8≤log T)
   (hs:1/2+1/log T≤σ) (hh:σ≤3/4) :
   (∫ t in Ioc T (4*T),mollifiedSquare (sieveRange (mollifierLength T))
     (sieveWeight (mollifierLength T)) σ t)≤ meanBudget*T*delay T σ:=by
 have hp:0<σ:=by linarith [show 0<1/log T by have:=log_pos ht; positivity]
 exact mean_of_difference ht.le hp (by linarith) _ _ (sieveRange_zero _)
   ⟨_,(dilation_bounds ht).2.2.1,full_energy ht hl hs hh⟩
def sievePoly (z:ℝ):=mollifier (sieveRange z) (sieveWeight z)
def mollError (z:ℝ) (s:ℂ):=riemannZeta s*sievePoly z s - 1
def littleG (z:ℝ) (s:ℂ):=1 - mollError z s^2
theorem sieve_analytic (z:ℝ) (s:ℂ):AnalyticAt ℂ (sievePoly z) s:=by
 unfold sievePoly mollifier
 refine Finset.analyticAt_fun_sum _ fun n hn=> ?_
 have he:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr (fun h=> sieveRange_zero z (h ▸ hn))
 simp only [Complex.cpow_def_of_ne_zero he]
 exact analyticAt_const.div (analyticAt_const.mul analyticAt_id).cexp (Complex.exp_ne_zero _)
theorem little_analytic (z:ℝ) {s:ℂ} (hs:s≠1):AnalyticAt ℂ (littleG z) s:=
 analyticAt_const.sub ((((analyticOn_riemannZeta s hs).mul (sieve_analytic z s)).sub
   analyticAt_const).pow 2)
theorem little_factor (z:ℝ) (s:ℂ) :
   littleG z s=riemannZeta s*(sievePoly z s*(2-riemannZeta s*sievePoly z s)):=by
 unfold littleG mollError
 ring
theorem little_log (z:ℝ) (s:ℂ):log ‖littleG z s‖≤‖mollError z s‖^2:=by
 by_cases h:littleG z s=0
 · simp [h]
 have he:=norm_sub_le (1:ℂ) (mollError z s^2)
 rw [norm_one,norm_pow] at he
 exact (log_le_sub_one_of_pos (norm_pos_iff.mpr h)).trans (by unfold littleG; linarith)
theorem zeta_three {s:ℂ} (hs:s.re=3):‖riemannZeta s‖≤2:=by
 have hp:1<s.re:=by linarith
 rw [←LSeries_one_eq_riemannZeta hp]
 refine (norm_tsum_le_tsum_norm (LSeriesSummable_one_iff.mpr hp).norm).trans ?_
 refine le_trans (b:=zetaMass 3) (Summable.tsum_le_tsum
   (fun n=> ?_) (LSeriesSummable_one_iff.mpr hp).norm
     (Real.summable_one_div_nat_rpow.mpr (by norm_num))) ?_
 · rw [LSeries.norm_term_eq,hs,Pi.one_apply,norm_one]
   split <;> first | exact le_rfl | positivity
 convert! (zeta_mass_bound (by norm_num:(0:ℝ)<2)).trans (by norm_num:(1:ℝ)+1/2≤2) using 2
 norm_num
def muTerm (s:ℂ):=LSeries.term (fun n=> (ArithmeticFunction.moebius n:ℂ)) s
def polyTerm (z:ℝ) (s:ℂ):=LSeries.term (fun n=> (sieveWeight z n:ℂ)) s
theorem poly_hasSum {z:ℝ} (hz:1<z) (s:ℂ) :
   HasSum (polyTerm z s) (sievePoly z s):=by
 have he:sievePoly z s=∑ n∈sieveRange z,polyTerm z s n:=by
   unfold sievePoly mollifier polyTerm
   refine Finset.sum_congr rfl fun n hn=> ?_
   rw [LSeries.term_of_ne_zero (show n≠0 from fun h=> sieveRange_zero z (h ▸ hn))]
 rw [he]
 exact hasSum_sum_of_ne_finset_zero fun n hn=> by
   simp [polyTerm,LSeries.term,sieve_high hz hn]
theorem poly_term_bound {z:ℝ} (hz:1<z) {s:ℂ} (hs:s.re=3) (n:ℕ) :
   ‖polyTerm z s n - muTerm s n‖≤2/√z*(1/(n:ℝ)^(2:ℝ)):=by
 have hp:=zero_lt_one.trans hz
 by_cases h:(n:ℝ)≤√z
 · have e:polyTerm z s n=muTerm s n:=by
     simp [polyTerm,muTerm,LSeries.term,sieve_low h]
   rw [e,sub_self,norm_zero]
   positivity
 have hn:=(sqrt_pos.mpr hp).trans (lt_of_not_ge h)
 have hn':n≠0:=by exact_mod_cast hn.ne'
 refine (norm_sub_le _ _).trans ?_
 rw [polyTerm,muTerm,LSeries.norm_term_eq,LSeries.norm_term_eq,hs,if_neg hn',if_neg hn',
   Complex.norm_real,Real.norm_eq_abs,←add_div]
 have hm:‖(ArithmeticFunction.moebius n:ℂ)‖≤1:=by
   rw [←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
   exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=n)
 refine (div_le_div_of_nonneg_right (show |sieveWeight z n|+‖(ArithmeticFunction.moebius n:ℂ)‖≤2
   by linarith [sieve_bound hz n]) (by positivity:0≤(n:ℝ)^(3:ℝ))).trans ?_
 rw [show (3:ℝ)=2+1 by norm_num,rpow_add_one hn.ne']
 field_simp
 exact (lt_of_not_ge h).le
theorem moll_east {z:ℝ} (hz:1<z) {s:ℂ} (hs:s.re=3) :
   ‖mollError z s‖≤8/√z:=by
 have hp:=zero_lt_one.trans hz
 have hr:1<s.re:=by linarith
 have hi:Summable (muTerm s):=ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hr
 have he:riemannZeta s*(∑' n,muTerm s n)=1:=by
   rw [←LSeries_one_eq_riemannZeta hr]
   exact LSeries_one_mul_Lseries_moebius hr
 have h₁:=(poly_hasSum hz s).sub hi.hasSum
 have h₂:=Real.summable_one_div_nat_rpow.mpr (by norm_num:(1:ℝ)<2)
 have ha:‖sievePoly z s - ∑' n,muTerm s n‖≤2/√z*zetaMass 2:=by
   rw [←h₁.tsum_eq,zetaMass,←tsum_mul_left]
   exact (norm_tsum_le_tsum_norm h₁.summable.norm).trans
     (h₁.summable.norm.tsum_le_tsum (poly_term_bound hz hs) (h₂.mul_left _))
 have hb:zetaMass 2≤2:=by
   have h:=zeta_mass_bound (by norm_num:(0:ℝ)<1)
   norm_num at h
   exact h
 rw [mollError,←he,←mul_sub,norm_mul]
 refine (mul_le_mul (zeta_three hs) (ha.trans (mul_le_mul_of_nonneg_left hb
   (by positivity))) (norm_nonneg _) (by norm_num)).trans_eq ?_
 ring
theorem little_east {z:ℝ} (hz:1<z) {s:ℂ} (hs:s.re=3) :
   ‖littleG z s - 1‖≤64/z:=by
 rw [littleG,sub_right_comm,sub_self,zero_sub,norm_neg,norm_pow]
 refine (pow_le_pow_left₀ (norm_nonneg _) (moll_east hz hs) 2).trans_eq ?_
 rw [div_pow,sq_sqrt (by linarith)]
 norm_num
section
def edgeGood (f:ℂ→ℂ) (p:ℝ→ℂ) (x:ℝ):=AnalyticAt ℂ f (p x)∧f (p x)≠0
def edgeD (f:ℂ→ℂ) (p:ℝ→ℂ) (v:ℂ) (x:ℝ):=logDeriv f (p x)*v
def edgeLog (f:ℂ→ℂ) (p:ℝ→ℂ) (v:ℂ) (b x:ℝ):=
 Complex.log (f (p b))+∫ t in b..x,edgeD f p v t
variable {a b:ℝ} {f:ℂ→ℂ} {p:ℝ→ℂ} {v:ℂ}
theorem edgeD_cont (hp:∀ x,HasDerivAt p v x) {x:ℝ} (h:edgeGood f p x) :
   ContinuousAt (edgeD f p v) x:=
 ((h.1.deriv.continuousAt.div h.1.continuousAt h.2).comp (hp x).continuousAt).mul continuousAt_const
theorem edgeLog_deriv (hp:∀ x,HasDerivAt p v x) (h:∀ x∈uIcc a b,edgeGood f p x)
   {x:ℝ} (hx:x∈uIcc a b) :
   HasDerivAt (edgeLog f p v b) (edgeD f p v x) x:=by
 have hu:IsOpen {y | edgeGood f p y}:=by
   refine isOpen_iff_mem_nhds.mpr fun y hy=> ?_
   have e:edgeGood f p y:=hy
   exact ((hp y).continuousAt.eventually e.1.eventually_analyticAt).and
     ((e.1.continuousAt.comp (hp y).continuousAt).eventually_ne e.2)
 have hi:IntervalIntegrable (edgeD f p v) volume b x:=by
   rw [uIcc_comm a b] at h hx
   exact ContinuousOn.intervalIntegrable fun y hy=>
     (edgeD_cont hp (h y (uIcc_subset_uIcc_left hx hy))).continuousWithinAt
 exact (intervalIntegral.integral_hasDerivAt_right hi
   (ContinuousAt.stronglyMeasurableAtFilter hu (fun _ hy=> edgeD_cont hp hy) x (h x hx))
   (edgeD_cont hp (h x hx))).const_add _
theorem edgeLog_end (f:ℂ→ℂ) (p:ℝ→ℂ) (v:ℂ) (b:ℝ) :
   edgeLog f p v b b=Complex.log (f (p b)):=by simp [edgeLog]
theorem edgeLog_exp (hp:∀ x,HasDerivAt p v x) (h:∀ x∈uIcc a b,edgeGood f p x)
   {x:ℝ} (hx:x∈uIcc a b):Complex.exp (edgeLog f p v b x)=f (p x):=by
 let g (y:ℝ):=f (p y)*Complex.exp (-edgeLog f p v b y)
 have hd (y:ℝ) (hy:y∈uIcc b x):HasDerivAt g 0 y:=by
   have hy':y∈uIcc a b:=by
     rw [uIcc_comm] at hx ⊢
     exact uIcc_subset_uIcc_left hx hy
   have hf:=(h y hy').1.differentiableAt.hasDerivAt.comp y (hp y)
   convert! hf.mul (edgeLog_deriv hp h hy').neg.cexp using 1
   simp only [Function.comp_apply,edgeD,logDeriv_apply]
   have:=(h y hy').2
   field_simp
   ring
 have he:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=g) (f':=fun _=> (0:ℂ))
   hd intervalIntegrable_const
 have eq:g x=g b:=sub_eq_zero.mp (by simpa using he.symm)
 have hn:=(h b right_mem_uIcc).2
 have hb:g b=1:=by simp [g,edgeLog_end,Complex.exp_neg,Complex.exp_log hn,hn]
 rw [hb] at eq
 unfold g at eq
 rw [Complex.exp_neg,←div_eq_mul_inv,div_eq_iff (Complex.exp_ne_zero _),one_mul] at eq
 exact eq.symm
theorem edgeLog_re (hp:∀ x,HasDerivAt p v x) (h:∀ x∈uIcc a b,edgeGood f p x)
   {x:ℝ} (hx:x∈uIcc a b):(edgeLog f p v b x).re=log ‖f (p x)‖:=by
 rw [←edgeLog_exp hp h hx,Complex.norm_exp,Real.log_exp]
def littleD (f:ℂ→ℂ) (σ:ℝ) (w:ℂ):=logDeriv f w*(w-σ)
theorem edge_parts {L:ℝ→ℂ} (σ:ℝ) (hp:∀ x,HasDerivAt p v x)
   (h:∀ x∈uIcc a b,edgeGood f p x)
   (hl:∀ x∈uIcc a b,HasDerivAt L (edgeD f p v x) x) :
   edgeC (littleD f σ) p v a b =
     L b*(p b-σ) - L a*(p a-σ) - (∫ x in a..b,L x)*v:=by
 have hc:ContinuousOn L (uIcc a b):=fun x hx=> (hl x hx).continuousAt.continuousWithinAt
 have hi:IntervalIntegrable (fun x=> littleD f σ (p x)*v) volume a b:=by
   refine ContinuousOn.intervalIntegrable fun x hx=> ?_
   have e:=h x hx
   exact ((((e.1.deriv.continuousAt.div e.1.continuousAt e.2).comp (hp x).continuousAt).mul
     ((hp x).continuousAt.sub continuousAt_const)).mul continuousAt_const).continuousWithinAt
 rw [edgeC,eq_sub_iff_add_eq,←intervalIntegral.integral_mul_const,
   ← intervalIntegral.integral_add hi (hc.intervalIntegrable.mul_const v)]
 apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x=> L x*(p x-σ))
 · intro x hx
   convert! (hl x hx).mul ((hp x).sub_const (σ:ℂ)) using 1
   unfold edgeD littleD
   ring
 exact hi.add (hc.intervalIntegrable.mul_const v)
def sideLog (f:ℂ→ℂ) (x t:ℝ):=log ‖f (upward x t)‖
theorem west_parts (hab:a≤b) {σ:ℝ} (h:∀ x∈uIcc a b,edgeGood f (upward σ) x) :
   (edgeC (littleD f σ) (upward σ) Complex.I a b).im =
     b*sideLog f σ b - a*sideLog f σ a - ∫ t in a..b,sideLog f σ t:=by
 let L:=edgeLog f (upward σ) Complex.I b
 have hd:∀ x∈uIcc a b,HasDerivAt L (edgeD f (upward σ) Complex.I x) x:=
   fun _ hx=> edgeLog_deriv (upward_deriv _) h hx
 have hi:IntervalIntegrable L volume a b:=ContinuousOn.intervalIntegrable fun x hx=>
   (hd x hx).continuousAt.continuousWithinAt
 have he (x) (hx:x∈uIcc a b):(L x).re=sideLog f σ x:=edgeLog_re (upward_deriv _) h hx
 rw [edge_parts σ (upward_deriv _) h hd,Complex.sub_im,Complex.sub_im,Complex.mul_I_im,
   ← interval_re hab hi,intervalIntegral.integral_congr he]
 simp only [upward,add_sub_cancel_left,Complex.mul_im,Complex.mul_I_re,Complex.ofReal_im,
   Complex.I_im,Complex.ofReal_re,he _ right_mem_uIcc,he _ left_mem_uIcc]
 ring
theorem side_cont {σ:ℝ} (h:∀ x∈uIcc a b,edgeGood f (upward σ) x) :
   ContinuousOn (sideLog f σ) (uIcc a b):=by
 intro x hx
 have he:=h x hx
 exact (((he.1.continuousAt.comp (upward_deriv σ x).continuousAt).norm).log
   (norm_ne_zero_iff.mpr he.2)).continuousWithinAt
theorem east_parts (hab:a≤b) (σ:ℝ) (h:∀ t∈uIcc a b,edgeGood f (upward 3) t)
   (hs:∀ t∈uIcc a b,0<(f (upward 3 t)).re) :
   (edgeC (littleD f σ) (upward 3) Complex.I a b).im =
     b*sideLog f 3 b - a*sideLog f 3 a - (∫ t in a..b,sideLog f 3 t) +
     (3-σ)*((f (upward 3 b)).arg - (f (upward 3 a)).arg):=by
 let L:=fun t=> Complex.log (f (upward 3 t))
 have hd:∀ t∈uIcc a b,HasDerivAt L (edgeD f (upward 3) Complex.I t) t:=by
   intro t ht
   have he:=(h t ht).1.differentiableAt.hasDerivAt.comp t (upward_deriv 3 t)
   convert! he.clog_real (Or.inl (hs t ht)) using 1
   simp only [edgeD,logDeriv_apply,Function.comp_apply]
   ring
 have hi:IntervalIntegrable L volume a b:=ContinuousOn.intervalIntegrable fun x hx=>
   (hd x hx).continuousAt.continuousWithinAt
 rw [edge_parts σ (upward_deriv _) h hd,Complex.sub_im,Complex.sub_im,Complex.mul_I_im,
   ← interval_re hab hi]
 have hr (t):(L t).re=sideLog f 3 t:=Complex.log_re _
 have hj (t):(L t).im=(f (upward 3 t)).arg:=Complex.log_im _
 simp only [Complex.mul_im,Complex.sub_im,Complex.sub_re,hr,hj,Complex.ofReal_im,Complex.ofReal_re]
 simp [upward,sideLog]
 ring
def sideAngle (f:ℂ→ℂ) (t x:ℝ):=(edgeLog f (across t) 1 3 x).im
theorem across_parts {t σ:ℝ} (hs:σ≤3) (h:∀ x∈uIcc σ 3,edgeGood f (across t) x) :
   (edgeC (littleD f σ) (across t) 1 σ 3).im =
     t*(sideLog f 3 t - sideLog f σ t)+(3-σ)*(f (upward 3 t)).arg -
     ∫ x in σ..3,sideAngle f t x:=by
 let L:=edgeLog f (across t) 1 3
 have hd:∀ x∈uIcc σ 3,HasDerivAt L (edgeD f (across t) 1 x) x:=
   fun _ hx=> edgeLog_deriv (across_deriv _) h hx
 have hi:IntervalIntegrable L volume σ 3:=ContinuousOn.intervalIntegrable fun x hx=>
   (hd x hx).continuousAt.continuousWithinAt
 have hr (x) (hx:x∈uIcc σ 3):(L x).re=sideLog f x t:=edgeLog_re (across_deriv _) h hx
 have hj:(L 3).im=(f (upward 3 t)).arg:=by unfold L; rw [edgeLog_end]; exact Complex.log_im _
 rw [edge_parts σ (across_deriv _) h hd,mul_one,Complex.sub_im,Complex.sub_im,←interval_im hs hi]
 change _ - (∫ x in σ..3,(L x).im)=_ - (∫ x in σ..3,(L x).im)
 simp only [Complex.mul_im,Complex.sub_im,Complex.sub_re,hr _ left_mem_uIcc,hr _ right_mem_uIcc,hj]
 simp [across,upward,sideLog]
 ring
end
section
open Metric MeromorphicOn
def analyticZeros (f:ℂ→ℂ) (c:ℂ) (r:ℝ):=
 ((divisor f (closedBall c r)).finiteSupport (isCompact_closedBall ..)).toFinset
theorem disk_finite_order {f:ℂ→ℂ} {c z:ℂ} {r:ℝ} (hr:0≤r)
   (ha:AnalyticOnNhd ℂ f (closedBall c r)) (hn:f c≠0) (hz:z∈closedBall c r) :
   analyticOrderAt f z≠⊤:=by
 have hc:=mem_closedBall_self (x:=c) hr
 exact ha.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c r).isPreconnected
   hc hz (by rw [(ha c hc).analyticOrderAt_eq_zero.mpr hn]; simp)
theorem disk_divisor {f:ℂ→ℂ} {c z:ℂ} {r:ℝ} (hr:0≤r)
   (ha:AnalyticOnNhd ℂ f (closedBall c r)) (hn:f c≠0) (hz:z∈closedBall c r) :
   divisor f (closedBall c r) z=(analyticOrderNatAt f z:ℤ):=by
 rw [ha.divisor_apply hz,←Nat.cast_analyticOrderNatAt (disk_finite_order hr ha hn hz)]
 simp
theorem disk_zero_iff {f:ℂ→ℂ} {c z:ℂ} {r:ℝ} (hr:0≤r)
   (ha:AnalyticOnNhd ℂ f (closedBall c r)) (hn:f c≠0) (hz:z∈closedBall c r) :
   z∈analyticZeros f c r↔f z=0:=by
 rw [analyticZeros,Set.Finite.mem_toFinset,Function.mem_support,disk_divisor hr ha hn hz,
   Int.natCast_ne_zero,←(ha z hz).analyticOrderAt_ne_zero,
   ← Nat.cast_analyticOrderNatAt (disk_finite_order hr ha hn hz)]
 simp
theorem jensen_card {f:ℂ→ℂ} (ha:AnalyticOnNhd ℂ f (closedBall 3 (29/10)))
   (hn:f 3≠0) {M:ℝ} (hm:1≤M) (hb:∀ z∈closedBall (3:ℂ) (29/10),‖f z‖≤M) :
   ((analyticZeros f 3 (5/2)).card:ℝ)≤log (M/‖f 3‖)/log (29/25):=by
 let C:=closedBall (3:ℂ) (5/2)
 let d:=divisor f C
 have hu:AnalyticOnNhd ℂ f C:=ha.mono (closedBall_subset_closedBall (by norm_num))
 have hd:((analyticZeros f 3 (5/2)).card:ℤ)≤∑ᶠ z,d z:=by
   rw [finsum_eq_sum_of_support_subset _ (s:=analyticZeros f 3 (5/2))
     (fun _ h=> by rw [Finset.mem_coe,analyticZeros,Set.Finite.mem_toFinset]; exact h)]
   have he:∀ z∈analyticZeros f 3 (5/2),(1:ℤ)≤d z:=by
     intro z hz
     have h:d z≠0:=by rw [analyticZeros,Set.Finite.mem_toFinset] at hz; exact hz
     have:=hu.divisor_nonneg z
     change 0≤d z at this
     omega
   simpa using Finset.sum_le_sum he
 have hj:=AnalyticOnNhd.sum_divisor_le (r:=5/2) (R:=29/10) (M:=M)
   (by norm_num) (by norm_num) hm (show AnalyticOnNhd ℂ f (closedBall 3 |29/10|) by
     rw [abs_of_pos (by norm_num:(0:ℝ)<29/10)]; exact ha) hn (fun z hz=> by
       rw [abs_of_pos (by norm_num:(0:ℝ)<29/10)] at hz
       exact hb z (sphere_subset_closedBall hz))
 rw [abs_of_pos (by norm_num:(0:ℝ)<5/2),show (29/10:ℝ)/(5/2)=29/25 by norm_num] at hj
 refine le_trans ?_ hj
 exact_mod_cast hd
theorem angle_count {a:ℝ} (h₃:a≤3)
   {θ:ℝ→ℝ} (hc:ContinuousOn θ (Icc a 3)) (he:|θ 3|≤π)
   (S:Finset ℂ) (hz:∀ x∈Icc a 3,cos (θ x)=0→(x:ℂ)∈S) :
   ∀ x∈Icc a 3,|θ x|≤(S.card+2:ℝ)*π:=by
 intro x hx
 by_contra! h
 let N:=S.card+1
 let v (k:ℕ):=π/2+(↑(k+1:ℕ):ℝ)*π
 have hv (k:ℕ) (hk:k<N):∃ y∈Icc a 3,|θ y|=v k:=by
   have h₁:|θ 3|≤v k:=by unfold v; push_cast; nlinarith [pi_pos]
   have h₂:v k≤|θ x|:=by
     have hk':(k:ℝ)≤S.card:=by exact_mod_cast Nat.le_of_lt_succ hk
     unfold v
     push_cast
     nlinarith [pi_pos]
   exact (isPreconnected_Icc.intermediate_value (right_mem_Icc.mpr h₃) hx hc.abs ⟨h₁,h₂⟩)
 have hsub:(Finset.range N).image v ⊆ S.image (fun w=> |θ w.re|):=by
   intro t ht
   obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨y,hy,hy'⟩:=hv k (Finset.mem_range.mp hk)
   have hcos:cos (θ y)=0:=by
     rw [←Real.cos_abs,hy',show v k=_ from rfl,cos_add_nat_mul_pi,cos_pi_div_two,mul_zero]
   exact Finset.mem_image.mpr ⟨y,hz y hy hcos,by simpa using hy'⟩
 have hv':Function.Injective v:=by
   intro i j h
   unfold v at h
   have:=mul_right_cancel₀ pi_pos.ne' (add_left_cancel h)
   exact Nat.succ.inj (by exact_mod_cast this)
 have ht:=(Finset.card_le_card hsub).trans Finset.card_image_le
 rw [Finset.card_image_of_injective _ hv',Finset.card_range] at ht
 exact Nat.not_succ_le_self _ ht
theorem avoid_height {a b:ℝ} (h:a<b) (S:Finset ℂ) :
   ∃ y∈Ioo a b,∀ w∈S,w.im≠y:=by
 by_contra! hn
 apply (Set.Ioo_infinite h)
 refine (S.finite_toSet.image Complex.im).subset ?_
 intro y hy
 obtain ⟨w,hw,he⟩:=hn y hy
 exact ⟨w,hw,he⟩
theorem avoid_abscissa (S:Finset ℂ) (a:ℝ) :
   ∀ᶠ x in 𝓝[>] a,∀ w∈S,w.re≠x:=by
 rw [eventually_all_finset]
 intro w _
 by_cases h:w.re=a
 · filter_upwards [self_mem_nhdsWithin] with x hx using h ▸ (ne_of_lt hx)
 exact (eventually_ne_nhds (Ne.symm h)).filter_mono nhdsWithin_le_nhds |>.mono fun _ h=> h.symm
def highCenter (T:ℝ):=3+(5*T/2:ℝ)*Complex.I
theorem high_mem {T:ℝ} (ht:6≤T) {w:ℂ} (hr:w.re∈Icc 0 3)
   (hi:w.im∈Icc T (4*T)):w∈closedBall (highCenter T) (2*T):=by
 rw [mem_closedBall,dist_eq_norm]
 refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
 norm_num [highCenter]
 rw [abs_of_nonpos (by linarith [hr.2]:w.re - 3≤0),add_comm,←le_sub_iff_add_le,abs_le]
 constructor <;> linarith [hr.1,hi.1,hi.2]
theorem high_ne {T:ℝ} (ht:0<T) {w:ℂ} (hw:w∈closedBall (highCenter T) (2*T)) :
   w≠1:=by
 rw [mem_closedBall,dist_comm,dist_eq_norm] at hw
 have h:=(Complex.im_le_norm _).trans hw
 intro he
 simp [he,highCenter] at h
 linarith
end
section
open Metric
theorem east_positive {z:ℝ} (hz:128≤z) {s:ℂ} (hs:s.re=3) :
   0<(littleG z s).re∧littleG z s≠0∧-log ‖littleG z s‖≤128/z:=by
 have hp:1<z:=by linarith
 have h:=little_east hp hs
 have he:=(Complex.re_le_norm (1-littleG z s)).trans ((norm_sub_rev _ _).le.trans h)
 rw [Complex.sub_re,Complex.one_re] at he
 have hk:64/z≤1/2:=by rw [div_le_iff₀ (by linarith:0<z)]; linarith
 have hq:1/2≤‖littleG z s‖:=by linarith [Complex.re_le_norm (littleG z s)]
 have hn:0<‖littleG z s‖:=by linarith
 refine ⟨by linarith,norm_pos_iff.mp hn,?_⟩
 have hi:=one_sub_inv_le_log_of_pos hn
 have hu:1-‖littleG z s‖≤64/z:=by linarith [Complex.re_le_norm (littleG z s)]
 have ha:0≤64/z:=div_nonneg (by norm_num) (by linarith)
 have hb:‖littleG z s‖⁻¹-1≤2*(64/z):=by
   rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ hn]
   nlinarith
 rw [show 128/z=2*(64/z) by ring]
 linarith
theorem poly_norm {z:ℝ} (hz:1<z) {s:ℂ} (hs:0≤ s.re):‖sievePoly z s‖≤z:=by
 have hp:=(zero_lt_one.trans hz).le
 unfold sievePoly mollifier
 refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 ?_).trans ?_)
 · intro n hn
   have h:=((sieveRange_mem hp).mp hn).1
   rw [norm_div,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast_cpow_of_pos h]
   exact (div_le_self (abs_nonneg _) (one_le_rpow (by exact_mod_cast h) hs)).trans (sieve_bound hz n)
 simpa [sieveRange,nsmul_eq_mul,Nat.card_Icc] using Nat.floor_le hp
theorem little_reflect (z:ℝ) (s:ℂ):littleG z (conj s)=conj (littleG z s):=by
 have he:sievePoly z (conj s)=conj (sievePoly z s):=by
   unfold sievePoly mollifier
   rw [map_sum]
   refine Finset.sum_congr rfl fun n _=> ?_
   have hp:(n:ℂ).arg≠π:=by
     rw [←Complex.ofReal_natCast,Complex.arg_ofReal_of_nonneg (by positivity)]
     exact pi_pos.ne
   rw [Complex.cpow_conj _ _ hp,map_div₀,Complex.conj_ofReal]
   simp
 simp only [littleG,mollError,riemannZeta_conj,he,map_sub,map_one,map_pow,map_mul]
def symG (z t:ℝ) (w:ℂ):=littleG z (w+t*Complex.I)+littleG z (w-t*Complex.I)
theorem sym_real (z t x:ℝ):symG z t x=(2:ℂ)*(littleG z (across t x)).re:=by
 have he:(x:ℂ)-t*Complex.I=conj (across t x):=by simp [across,sub_eq_add_neg]
 rw [symG,he,little_reflect]
 change littleG z (across t x)+conj (littleG z (across t x))=_
 apply Complex.ext <;> simp; ring
theorem sym_center {z:ℝ} (hz:128≤z) (t:ℝ):1≤‖symG z t 3‖:=by
 have h:=little_east (by linarith:1<z) (show (across t 3).re=3 by simp [across])
 have he:=(Complex.re_le_norm (1-littleG z (across t 3))).trans ((norm_sub_rev _ _).le.trans h)
 rw [Complex.sub_re,Complex.one_re] at he
 have hk:64/z≤1/2:=by rw [div_le_iff₀ (by linarith:0<z)]; linarith
 apply le_trans _ (Complex.re_le_norm _)
 have h₃:=sym_real z t 3
 norm_num at h₃
 rw [h₃]
 norm_num
 linarith
theorem little_growth {T z:ℝ} (ht:128≤T) (hz:1<z) (hu:z≤T)
   {s:ℂ} (hr:1/10≤ s.re) (hi:1≤ s.im) (hn:‖s‖≤10*T) :
   ‖littleG z s‖≤5*T^6:=by
 have hp:1≤T:=by linarith
 have hζ:‖riemannZeta s‖≤T^2:=(zeta_half_bound hr hi).trans (by nlinarith)
 have hψ:=(poly_norm hz (show 0≤ s.re by linarith)).trans hu
 have he:‖mollError z s‖≤2*T^3:=by
   refine (norm_sub_le _ _).trans ?_
   rw [norm_mul,norm_one]
   nlinarith [mul_le_mul hζ hψ (norm_nonneg _) (sq_nonneg T),one_le_pow₀ hp (n:=3)]
 refine (norm_sub_le _ _).trans ?_
 rw [norm_one,norm_pow]
 nlinarith [pow_le_pow_left₀ (norm_nonneg _) he 2,one_le_pow₀ hp (n:=6)]
theorem sym_disk {T z t:ℝ} (ht:128≤T) (hz:1<z) (hu:z≤T)
   (hy:t∈Icc T (4*T)) {w:ℂ} (hw:w∈closedBall (3:ℂ) (29/10)) :
   AnalyticAt ℂ (symG z t) w∧‖symG z t w‖≤T^7:=by
 rw [mem_closedBall,dist_eq_norm] at hw
 have hr:=(Complex.abs_re_le_norm (w-3)).trans hw
 have hi:=(Complex.abs_im_le_norm (w-3)).trans hw
 norm_num [abs_le] at hr hi
 have h₁:1≤(w+t*Complex.I).im:=by simp; linarith [hy.1]
 have h₂:1≤(conj (w-t*Complex.I)).im:=by simp; linarith [hy.1]
 have hn:‖w‖≤6:=by
   have h:=norm_le_norm_sub_add w 3
   norm_num at h
   linarith
 have hm:‖(t:ℂ)*Complex.I‖≤4*T:=by simpa [abs_of_nonneg (by linarith [hy.1]:0≤t)] using hy.2
 constructor
 · have ha:w+t*Complex.I≠1:=by intro e; norm_num [e] at h₁
   have hb:w-t*Complex.I≠1:=by intro e; norm_num [e] at h₂
   exact ((little_analytic z ha).comp (f:=fun x=> x+t*Complex.I) (analyticAt_id.add analyticAt_const)).add
     ((little_analytic z hb).comp (f:=fun x=> x-t*Complex.I) (analyticAt_id.sub analyticAt_const))
 have ha:=little_growth ht hz hu (by simp; linarith) h₁
   ((norm_add_le _ _).trans (by linarith))
 have hb:=little_growth ht hz hu (by simp; linarith) h₂ (by
   rw [RCLike.norm_conj]; exact (norm_sub_le _ _).trans (by linarith))
 rw [little_reflect,RCLike.norm_conj] at hb
 exact (norm_add_le _ _).trans (by nlinarith [mul_le_mul_of_nonneg_right (show 10≤T by linarith) (show 0≤T^6 by positivity)])
theorem east_good {z:ℝ} (hz:128≤z) (t:ℝ) :
   edgeGood (littleG z) (upward 3) t:=by
 have hr:(upward 3 t).re=3:=by simp [upward]
 have hn:upward 3 t≠1:=by intro e; norm_num [e] at hr
 exact ⟨little_analytic _ hn,(east_positive hz hr).2.1⟩
theorem east_re {z:ℝ} (hz:128≤z) (t:ℝ):0<(littleG z (upward 3 t)).re:=
 (east_positive hz (by simp [upward]:(upward 3 t).re=3)).1
end
section
open Metric
def highZeros (T z:ℝ):=analyticZeros (littleG z) (highCenter T) (2*T)
def boxZeros (T z σ a b:ℝ):=open scoped Classical in
 (highZeros T z).filter (onBox σ 3 a b)
def bandSum (T σ:ℝ):=∑ w∈stripBand (3*T/2) (3*T),
 max 0 (w.re-σ)*(analyticOrderNatAt riemannZeta w:ℝ)
structure SafeBox (T z σ a b:ℝ):Prop where
 ht:128≤T
 hz:128≤z
 hs:σ∈Icc (1/2:ℝ) (3/4)
 ha:a∈Ioo T (3*T/2)
 hb:b∈Ioo (3*T) (4*T)
 wa:∀ w∈highZeros T z,w.im≠a
 wb:∀ w∈highZeros T z,w.im≠b
 ws:∀ w∈highZeros T z,w.re≠σ
variable {T z σ a b:ℝ}
theorem SafeBox.le (h:SafeBox T z σ a b):σ≤3∧a≤b:=by
 constructor <;> linarith [h.hs.2,h.ha.2,h.hb.1,h.ht]
theorem SafeBox.disk (h:SafeBox T z σ a b) {w:ℂ} (hw:onBox σ 3 a b w) :
   w∈closedBall (highCenter T) (2*T):=by
 rw [onBox,uIcc_of_le h.le.1,uIcc_of_le h.le.2] at hw
 exact high_mem (by linarith [h.ht]) ⟨by linarith [hw.1.1,h.hs.1],hw.1.2⟩
   ⟨h.ha.1.le.trans hw.2.1,hw.2.2.trans h.hb.2.le⟩
theorem SafeBox.local_data (h:SafeBox T z σ a b) {w:ℂ} (hw:onBox σ 3 a b w) :
   AnalyticAt ℂ (littleG z) w∧analyticOrderAt (littleG z) w≠⊤ ∧
   (w∈highZeros T z↔littleG z w=0):=by
 have hp:0<T:=by linarith [h.ht]
 have ha:AnalyticOnNhd ℂ (littleG z) (closedBall (highCenter T) (2*T)):=
   fun _ hu=> little_analytic _ (high_ne hp hu)
 have hn:=(east_positive h.hz (show (highCenter T).re=3 by simp [highCenter])).2.1
 exact ⟨ha _ (h.disk hw),disk_finite_order (by positivity) ha hn (h.disk hw),
   disk_zero_iff (by positivity) ha hn (h.disk hw)⟩
theorem SafeBox.interior (h:SafeBox T z σ a b) {w:ℂ} (hw:onBox σ 3 a b w)
   (he:w∈highZeros T z):inside σ 3 a b w:=by
 have hr:w.re≠3:=fun e=> (east_positive h.hz e).2.1 ((h.local_data hw).2.2.mp he)
 rw [onBox,uIcc_of_le h.le.1,uIcc_of_le h.le.2] at hw
 exact ⟨lt_of_le_of_ne hw.1.1 (h.ws w he).symm,lt_of_le_of_ne hw.1.2 hr,
   lt_of_le_of_ne hw.2.1 (h.wa w he).symm,lt_of_le_of_ne hw.2.2 (h.wb w he)⟩
theorem SafeBox.good (h:SafeBox T z σ a b) {w:ℂ} (hw:rim σ 3 a b w) :
   AnalyticAt ℂ (littleG z) w∧littleG z w≠0:=
 ⟨(h.local_data hw.1).1,fun e=> hw.2 (h.interior hw.1 ((h.local_data hw.1).2.2.mpr e))⟩
theorem little_order {w:ℂ} (hn:w≠1) (ho:analyticOrderAt (littleG z) w≠⊤) :
   analyticOrderNatAt riemannZeta w≤analyticOrderNatAt (littleG z) w:=by
 let f (s:ℂ):=sievePoly z s*(2-riemannZeta s*sievePoly z s)
 have ha:=analyticOn_riemannZeta w hn
 have hf:AnalyticAt ℂ f w:=(sieve_analytic z w).mul
   (analyticAt_const.sub (ha.mul (sieve_analytic z w)))
 have he:littleG z=riemannZeta*f:=funext (little_factor z)
 rw [he,analyticOrderAt_mul ha hf] at ho
 rw [he,analyticOrderNatAt_mul ha hf (by intro e; simp [e] at ho) (by intro e; simp [e] at ho)]
 exact Nat.le_add_right _ _
def boxMass (T z σ a b:ℝ):=∑ w∈boxZeros T z σ a b,
 (analyticOrderNatAt (littleG z) w:ℝ)*(w.re-σ)
theorem band_le_mass (h:SafeBox T z σ a b):bandSum T σ≤boxMass T z σ a b:=by
 classical
 let S:=(stripBand (3*T/2) (3*T)).filter (fun w=> σ<w.re)
 have hm {w} (hw:w∈S):onBox σ 3 a b w∧w∈boxZeros T z σ a b:=by
   obtain ⟨hw,hs⟩:=Finset.mem_filter.mp hw
   obtain ⟨⟨hz,_,hr,_,hi⟩,hl⟩:=band_mem.mp hw
   have hu:onBox σ 3 a b w:=by
     rw [onBox,uIcc_of_le h.le.1,uIcc_of_le h.le.2]
     exact ⟨⟨hs.le,by linarith⟩,⟨by linarith [h.ha.2],by linarith [h.hb.1]⟩⟩
   refine ⟨hu,Finset.mem_filter.mpr ⟨(h.local_data hu).2.2.mpr ?_,hu⟩⟩
   rw [little_factor,mem_riemannZetaZeros.mp hz,zero_mul]
 unfold bandSum boxMass
 rw [←Finset.sum_filter_of_ne (p:=fun w:ℂ=> σ<w.re) (by
   intro w _ hn
   by_contra! e
   simp [max_eq_left (sub_nonpos.mpr e)] at hn)]
 refine (Finset.sum_le_sum (s:=S) (g:=fun w=>
   (analyticOrderNatAt (littleG z) w:ℝ)*(w.re-σ)) ?_).trans
   (Finset.sum_le_sum_of_subset_of_nonneg (fun _ hw=> (hm hw).2) ?_)
 · intro w hw
   have he:=(Finset.mem_filter.mp hw).2
   rw [max_eq_right (sub_nonneg.mpr he.le),mul_comm]
   exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (little_order
     (high_ne (by linarith [h.ht]) (h.disk (hm hw).1)) (h.local_data (hm hw).1).2.1))
     (sub_nonneg.mpr he.le)
 intro w hw _
 obtain ⟨he,hu⟩:=Finset.mem_filter.mp hw
 exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (h.interior hu he).1.le)
theorem little_residue (h:SafeBox T z σ a b) :
   (boxC (littleD (littleG z) σ) σ 3 a b).im=2*π*boxMass T z σ a b:=by
 classical
 let m (w:ℂ):=(analyticOrderNatAt (littleG z) w:ℂ)*(w-σ)
 have he:boxC (littleD (littleG z) σ) σ 3 a b =
     2*π*Complex.I*∑ w∈boxZeros T z σ a b,m w:=by
   apply box_poles
   · intro w hw
     obtain ⟨he,hu⟩:=Finset.mem_filter.mp hw
     exact h.interior hu he
   · intro w hw hn
     obtain ⟨ha,_,he⟩:=h.local_data hw
     have hu:littleG z w≠0:=fun e=> hn (Finset.mem_filter.mpr ⟨he.mpr e,hw⟩)
     exact (ha.deriv.div ha hu).mul (analyticAt_id.sub analyticAt_const)
   intro w hw
   obtain ⟨ha,ho,_⟩:=h.local_data (Finset.mem_filter.mp hw).2
   exact simple_weight (f:=logDeriv (littleG z)) (g:=fun w=> w-σ)
     (local_logDeriv ha ho) (analyticAt_id.sub analyticAt_const)
 rw [he]
 simp [boxMass,m,Complex.mul_im,Complex.mul_re,Complex.re_sum]
end
section
open Metric
def angleBudget:=(7/log (29/25)+2)*π*3
theorem angleBudget_pos:0<angleBudget:=by
 have:=log_pos (by norm_num:(1:ℝ)<29/25)
 unfold angleBudget
 positivity
theorem sym_count {T z t:ℝ} (ht:128≤T) (hz:128≤z) (hu:z≤T)
   (hy:t∈Icc T (4*T)) :
   ((analyticZeros (symG z t) 3 (5/2)).card:ℝ)≤7/log (29/25)*log T:=by
 have hd:=fun w hw=> sym_disk ht (by linarith:1<z) hu hy (w:=w) hw
 have h:=sym_center hz t
 have hp:=zero_lt_one.trans_le h
 have hm:1≤T^7:=one_le_pow₀ (by linarith)
 refine (jensen_card (fun w hw=> (hd w hw).1) (norm_pos_iff.mp hp) hm
   (fun w hw=> (hd w hw).2)).trans ?_
 have he:=log_le_log (div_pos (zero_lt_one.trans_le hm) hp)
   (div_le_self (zero_le_one.trans hm) h)
 rw [log_pow] at he
 push_cast at he
 rw [div_mul_eq_mul_div]
 exact div_le_div_of_nonneg_right he (log_pos (by norm_num)).le
theorem angle_integral {T z t σ:ℝ} (ht:128≤T) (hl:8≤log T)
   (hz:128≤z) (hu:z≤T) (hy:t∈Icc T (4*T)) (hs:σ∈Icc (1/2:ℝ) (3/4))
   (h:∀ x∈uIcc σ 3,edgeGood (littleG z) (across t) x) :
   |∫ x in σ..3,sideAngle (littleG z) t x|≤angleBudget*log T:=by
 have h₃:σ≤3:=by linarith [hs.2]
 let θ:=sideAngle (littleG z) t
 let S:=analyticZeros (symG z t) 3 (5/2)
 have hc:ContinuousOn θ (Icc σ 3):=by
   rw [←uIcc_of_le h₃]
   exact fun x hx=> (Complex.continuous_im.continuousAt.comp
     (edgeLog_deriv (across_deriv _) h hx).continuousAt).continuousWithinAt
 have he:|θ 3|≤π:=by
   unfold θ sideAngle
   rw [edgeLog_end,Complex.log_im]
   exact Complex.abs_arg_le_pi _
 have hz':∀ x∈Icc σ 3,cos (θ x)=0→(x:ℂ)∈S:=by
   intro x hx hcos
   have hw:(x:ℂ)∈closedBall (3:ℂ) (5/2):=by
     rw [mem_closedBall,dist_eq_norm]
     norm_cast
     rw [Real.norm_eq_abs,abs_le]
     constructor <;> linarith [hs.1,hx.1,hx.2]
   have ha:AnalyticOnNhd ℂ (symG z t) (closedBall (3:ℂ) (5/2)):=fun w hw=>
     (sym_disk ht (by linarith:1<z) hu hy (closedBall_subset_closedBall (by norm_num) hw)).1
   rw [show S=_ from rfl,disk_zero_iff (by norm_num) ha
     (norm_pos_iff.mp (zero_lt_one.trans_le (sym_center hz t))) hw,sym_real,
     ← edgeLog_exp (across_deriv _) h (show x∈uIcc σ 3 by rwa [uIcc_of_le h₃]),Complex.exp_re]
   change (2:ℂ)*(((_:ℝ)*cos (θ x):ℝ):ℂ)=0
   rw [hcos,mul_zero,Complex.ofReal_zero,mul_zero]
 have hb:=angle_count h₃ hc he S hz'
 rw [←Real.norm_eq_abs]
 refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=(S.card+2:ℝ)*π) ?_).trans ?_
 · intro x hx
   rw [uIoc_of_le h₃] at hx
   exact hb x (Ioc_subset_Icc_self hx)
 rw [abs_of_nonneg (sub_nonneg.mpr h₃)]
 have h₁:(S.card+2:ℝ)≤(7/log (29/25)+2)*log T:=by
   unfold S
   linarith [sym_count ht hz hu hy]
 refine (mul_le_mul (mul_le_mul_of_nonneg_right h₁ pi_pos.le)
   (show 3-σ≤3 by linarith [hs.1]) (by linarith) (mul_nonneg (by
     linarith [Nat.cast_nonneg (α:=ℝ) S.card]) pi_pos.le)).trans_eq ?_
 unfold angleBudget
 ring
variable {T z σ a b:ℝ}
theorem little_formula (h:SafeBox T z σ a b) :
   2*π*boxMass T z σ a b =
     (∫ t in a..b,sideLog (littleG z) σ t) - (∫ t in a..b,sideLog (littleG z) 3 t) +
     (∫ x in σ..3,sideAngle (littleG z) b x) - (∫ x in σ..3,sideAngle (littleG z) a x):=by
 rw [←little_residue h,boxC,Complex.sub_im,Complex.add_im,Complex.sub_im,
   across_parts h.le.1 (fun x hx=> h.good (across_rim (.inl rfl) x hx)),
   across_parts h.le.1 (fun x hx=> h.good (across_rim (.inr rfl) x hx)),
   east_parts h.le.2 σ (fun _ _=> east_good h.hz _) (fun _ _=> east_re h.hz _),
   west_parts h.le.2 (fun t ht=> h.good (upward_rim (.inl rfl) t ht))]
 ring
theorem east_side (h:SafeBox T z σ a b) :
   -(∫ t in a..b,sideLog (littleG z) 3 t)≤512*T/z:=by
 have hp:0<z:=by linarith [h.hz]
 rw [←intervalIntegral.integral_neg]
 refine (intervalIntegral.integral_mono_on h.le.2
   (side_cont (fun _ _=> east_good h.hz _)).intervalIntegrable.neg
   (intervalIntegrable_const (c:=128/z)) ?_).trans ?_
 · intro t _
   exact (east_positive h.hz (show (upward 3 t).re=3 by simp [upward])).2.2
 rw [intervalIntegral.integral_const,smul_eq_mul]
 field_simp
 linarith [h.ha.1,h.hb.2,h.ht]
theorem west_side (h:SafeBox T (mollifierLength T) σ a b) (hl:8≤log T)
   (hs:1/2+1/log T≤σ) :
   (∫ t in a..b,sideLog (littleG (mollifierLength T)) σ t)≤ meanBudget*T*delay T σ:=by
 have ht:1<T:=by linarith [h.ht]
 have hh:=h.hs.2
 have hp:0<σ:=by linarith [h.hs.1]
 have hi:=(mollifier_l2 ht.le (dilation_bounds ht).2.2.1 hp (by linarith) _ _
   (sieveRange_zero _) (full_energy ht hl hs hh).1).1
 have hu:Ioc a b ⊆ Ioc T (4*T):=Ioc_subset_Ioc h.ha.1.le h.hb.2.le
 rw [intervalIntegral.integral_of_le h.le.2]
 refine le_trans ?_ ((setIntegral_mono_set hi (Eventually.of_forall fun _=> sq_nonneg _)
   (Eventually.of_forall hu)).trans (mollifier_mean ht hl hs hh))
 exact setIntegral_mono_on (side_cont (fun t ht=>
   h.good (upward_rim (.inl rfl) t ht))).intervalIntegrable.1 (hi.mono_set hu)
   measurableSet_Ioc (fun t _=> little_log _ _)
end
def densityBudget:=meanBudget+512+4*angleBudget
theorem densityBudget_pos:0<densityBudget:=by
 have:=angleBudget_pos
 have:=meanBudget_pos
 unfold densityBudget
 positivity
theorem length_large {T:ℝ} (ht:128≤T) (hl:1024≤log T) :
   128≤ mollifierLength T∧mollifierLength T≤T:=by
 obtain ⟨hz,he,_⟩:=length_log (by linarith:1<T)
 have hp:=zero_lt_one.trans hz
 constructor
 · linarith [log_le_sub_one_of_pos hp]
 exact (log_le_log_iff hp (by linarith)).mp (by linarith)
theorem delay_lower {T σ:ℝ} (ht:1<T) (hs:σ≤3/4) :
   T/mollifierLength T≤T*delay T σ∧log T≤2*(T*delay T σ):=by
 obtain ⟨hz,he,_⟩:=length_log ht
 have hp:=zero_lt_one.trans hz
 have hl:=log_pos ht
 have h₁:T/mollifierLength T≤T*delay T σ:=by
   rw [div_eq_mul_inv,show (mollifierLength T)⁻¹=exp (-log (mollifierLength T)) by rw [exp_neg,exp_log hp],delay]
   exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (by linarith)
 refine ⟨h₁,le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by norm_num))⟩
 rw [←mul_div_assoc,le_div_iff₀ hp]
 exact (mul_le_mul_of_nonneg_left (le_self_pow₀ hz.le (by decide:(4:ℕ)≠0)) hl.le).trans
   (fourth_length ht)
theorem safe_density {T σ a b:ℝ} (h:SafeBox T (mollifierLength T) σ a b)
   (hl:1024≤log T) (hs:1/2+1/log T≤σ) :
   bandSum T σ≤densityBudget*T*delay T σ:=by
 have ht:=h.ht
 have hL:8≤log T:=by linarith
 have hb:=(length_large ht hl).2
 have ha:=angle_integral ht hL h.hz hb
   (show a∈Icc T (4*T) from ⟨h.ha.1.le,by linarith [h.ha.2]⟩) h.hs
   (fun x hx=> h.good (across_rim (.inl rfl) x hx))
 have hb':=angle_integral ht hL h.hz hb (show b∈Icc T (4*T) from
   ⟨by linarith [h.hb.1],h.hb.2.le⟩) h.hs (fun x hx=> h.good (across_rim (.inr rfl) x hx))
 have hn:0≤bandSum T σ:=Finset.sum_nonneg fun _ _=>
   mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _)
 have he:=band_le_mass h
 refine (he.trans (le_mul_of_one_le_left (hn.trans he) (by linarith [pi_gt_three] :
   1≤2*π))).trans ?_
 rw [little_formula h]
 obtain ⟨h₁,h₂⟩:=delay_lower (by linarith:1<T) h.hs.2
 have hh:=east_side h
 rw [mul_div_assoc] at hh
 unfold densityBudget
 linarith only [west_side h hL hs,hh,(abs_le.mp ha).1,(abs_le.mp hb').2,h₁,
   mul_le_mul_of_nonneg_left h₂ angleBudget_pos.le]
theorem safe_at {T σ:ℝ} (ht:128≤T) (hl:1024≤log T)
   (hs:1/2+1/log T≤σ) (hh:σ≤3/4)
   (hw:∀ w∈highZeros T (mollifierLength T),w.re≠σ) :
   bandSum T σ≤densityBudget*T*delay T σ:=by
 let S:=highZeros T (mollifierLength T)
 obtain ⟨a,ha,wa⟩:=avoid_height (by linarith:T<3*T/2) S
 obtain ⟨b,hb,wb⟩:=avoid_height (by linarith:3*T<4*T) S
 have hp:0<log T:=by linarith
 exact safe_density (a:=a) (b:=b)
   ⟨ht,(length_large ht hl).1,⟨by linarith [show 0<1/log T by positivity],hh⟩,
     ha,hb,wa,wb,hw⟩ hl hs
theorem band_cont (T:ℝ):Continuous (bandSum T):=by
 unfold bandSum
 fun_prop
theorem delay_cont (T:ℝ):Continuous (fun x=> densityBudget*T*delay T x):=by
 unfold delay
 fun_prop
theorem band_below {T σ:ℝ} (ht:128≤T) (hl:1024≤log T)
   (hs:1/2+1/log T≤σ) (hh:σ<3/4) :
   bandSum T σ≤densityBudget*T*delay T σ:=by
 refine le_of_tendsto_of_tendsto ((band_cont T).continuousWithinAt (s:=Ioi σ) (x:=σ))
   ((delay_cont T).continuousWithinAt (s:=Ioi σ) (x:=σ)) ?_
 filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hh),
   avoid_abscissa (highZeros T (mollifierLength T)) σ] with x hx hx' he
 exact safe_at ht hl (hs.trans (le_of_lt hx)) (le_of_lt hx') he
theorem band_endpoint {T:ℝ} (ht:128≤T) (hl:1024≤log T) :
   bandSum T (3/4)≤densityBudget*T*delay T (3/4):=by
 have hh:1/2+1/log T<3/4:=by
   rw [←lt_sub_iff_add_lt',div_lt_iff₀ (by linarith:0<log T)]
   linarith
 refine le_of_tendsto_of_tendsto ((band_cont T).continuousWithinAt (s:=Iio (3/4)) (x:=3/4))
   ((delay_cont T).continuousWithinAt (s:=Iio (3/4)) (x:=3/4)) ?_
 filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hh)] with x hx hx'
 exact band_below ht hl (le_of_lt hx') hx
theorem band_decrease (T:ℝ):Antitone (bandSum T):=by
 intro a b hab
 exact Finset.sum_le_sum fun _ _=> mul_le_mul_of_nonneg_right
   (max_le_max le_rfl (sub_le_sub_left hab _)) (Nat.cast_nonneg _)
theorem dyadic_sixteenth {T:ℝ} (ht:128≤T) (hl:1024≤log T) :
   dyadicExcess densityBudget (1/16) T:=by
 refine dyadic_of_band (by linarith) fun σ hσ=> ?_
 have hp:0<log T:=by linarith
 have hn:=mul_nonneg densityBudget_pos.le (by linarith:0≤T)
 rcases lt_or_ge σ (3/4) with h|h
 · refine (band_below ht hl hσ.1 h).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hn)
   have hx:1/2≤σ:=by linarith [hσ.1,show 0<1/log T by positivity]
   exact mul_le_mul_of_nonneg_right (by linarith) hp.le
 refine ((band_decrease T h).trans (band_endpoint ht hl)).trans
   (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hn)
 exact mul_le_mul_of_nonneg_right (by linarith [hσ.2]) hp.le
theorem eventual_sixteenth:∃ B:ℝ,0≤B∧∀ᶠ T in atTop,dyadicExcess B (1/16) T:=by
 refine ⟨densityBudget,densityBudget_pos.le,?_⟩
 filter_upwards [eventually_ge_atTop 128,tendsto_log_atTop.eventually_ge_atTop 1024]
   with T ht hl using dyadic_sixteenth ht hl
end OMA.S_mo_366237.PassOne
end
open OMA.S_mo_366237.PassOne
theorem OMA.solution : type_of% @OMA.S_mo_366237.main := by
 obtain ⟨B,hB,h⟩ := eventual_sixteenth
 exact of_sixteenth hB h
