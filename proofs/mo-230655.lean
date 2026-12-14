import OMAStatements.S_mo_230655
noncomputable section
namespace Quintic
open Set Filter Topology
open scoped ComplexConjugate Manifold ContDiff

abbrev Amb := Bool → ℂ × ℂ × ℂ

def den (x : ℂ) := 1 + x * conj x
lemma dn (x : ℂ) : den x ≠ 0 := by
  rw [den, Complex.mul_conj, ← Complex.ofReal_one, ← Complex.ofReal_add]
  exact Complex.ofReal_ne_zero.mpr (by have := Complex.normSq_nonneg x; positivity)

def emb (i : Bool) (x y : ℂ) : Amb := fun j =>
  if i = j then (1 / den x, x / den x, y / den x)
  else (x * conj x / den x, conj x / den x, y * conj x / den x)

lemma flip (i : Bool) {x : ℂ} (y : ℂ) (h : x ≠ 0) :
    emb (!i) (1/x) (y/x) = emb i x y := by
  have hc : conj x ≠ 0 := by simpa using h
  have he : den (1/x) = den x / (x * conj x) := by
    simp only [den, map_div₀, map_one]
    field_simp
    ring
  funext j
  have hd := dn x
  cases i <;> cases j <;> simp only [emb, Bool.not_true, Bool.not_false, he, map_div₀, map_one,
    Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Prod.mk.injEq] <;>
    refine ⟨?_, ?_, ?_⟩ <;> field_simp

def valid (x y : ℂ) := x^5 + y^5 + 1 = 0

lemma vf {x y : ℂ} (h : valid x y) (hx : x ≠ 0) : valid (1/x) (y/x) := by
  unfold valid at *
  field_simp
  linear_combination h

def curve : Set Amb := {p | ∃ i x y, valid x y ∧ p = emb i x y}

lemma ce (i : Bool) : Continuous (fun p : ℂ × ℂ => emb i p.1 p.2) := by
  apply continuous_pi
  intro j
  have hd : Continuous den := by unfold den; fun_prop
  by_cases h : i = j <;> simp only [emb, h, ↓reduceIte] <;> fun_prop (disch := intro p; exact dn _)

lemma compact_curve : IsCompact curve := by
  let K := {q : ℂ × ℂ | valid q.1 q.2 ∧ ‖q.1‖ ≤ 1}
  have hk : IsCompact K := by
    apply (isCompact_closedBall (0 : ℂ × ℂ) 2).of_isClosed_subset
    · exact (isClosed_eq (f := fun q : ℂ × ℂ => q.1^5 + q.2^5 + 1)
        (by fun_prop) continuous_const).inter (isClosed_le (f := fun q : ℂ × ℂ => ‖q.1‖) (by fun_prop) continuous_const)
    rintro ⟨x,y⟩ ⟨h, hx⟩
    change valid x y at h
    change ‖x‖ ≤ 1 at hx
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    refine ⟨hx.trans (by norm_num), ?_⟩
    have hy : y^5 = -(x^5 + 1) := by unfold valid at h; linear_combination h
    have he := norm_add_le (x^5) 1
    rw [← norm_neg, ← hy, norm_pow, norm_pow, norm_one] at he
    by_contra! hb
    have h1 := pow_le_one₀ (norm_nonneg x) hx (n := 5)
    have h2 := pow_lt_pow_left₀ hb (by norm_num) (by decide : 5 ≠ 0)
    linarith
  have hr : curve = ⋃ i : Bool, (fun q : ℂ × ℂ => emb i q.1 q.2) '' K := by
    ext p
    simp only [curve, mem_ofPred_eq, mem_iUnion, mem_image]
    constructor
    · rintro ⟨i,x,y,h,rfl⟩
      by_cases hx : ‖x‖ ≤ 1
      · exact ⟨i, (x,y), ⟨h,hx⟩, rfl⟩
      have hn : x ≠ 0 := by intro he; simp [he] at hx
      refine ⟨!i, (1/x, y/x), ⟨vf h hn, ?_⟩, flip i y hn⟩
      simp only [norm_div, norm_one]
      exact (div_le_iff₀ (norm_pos_iff.mpr hn)).mpr (by simpa using (not_le.mp hx).le)
    · rintro ⟨i,q,h,rfl⟩
      exact ⟨i,_,_,h.1,rfl⟩
  rw [hr]
  exact isCompact_iUnion (fun i => hk.image (ce i))

theorem mkch {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (a : X)
    (f : X → Y) (g : Y → X) (P : Y → Prop) (Q : X → Prop)
    (hf : ∀ᶠ x in 𝓝 a, ContinuousAt f x ∧ g (f x) = x ∧ Q x)
    (hg : ∀ᶠ y in 𝓝 (f a), ContinuousAt g y ∧ f (g y) = y ∧ P y) :
    ∃ e : OpenPartialHomeomorph X Y, a ∈ e.source ∧ (⇑e = f) ∧ (⇑e.symm = g) ∧
      (∀ y ∈ e.target, P y) ∧ (∀ x ∈ e.source, Q x) := by
  obtain ⟨s,hs,os,ha⟩ := mem_nhds_iff.mp hf
  obtain ⟨t,ht,ot,hb⟩ := mem_nhds_iff.mp hg
  have cf : ContinuousOn f s := fun x hx => (hs hx).1.continuousWithinAt
  have cg : ContinuousOn g t := fun y hy => (ht hy).1.continuousWithinAt
  let e : OpenPartialHomeomorph X Y := {
    toFun := f
    invFun := g
    source := s ∩ f ⁻¹' t
    target := t ∩ g ⁻¹' s
    map_source' := fun x hx => ⟨hx.2, show g (f x) ∈ s by rw [(hs hx.1).2.1]; exact hx.1⟩
    map_target' := fun y hy => ⟨hy.2, show f (g y) ∈ t by rw [(ht hy.1).2.1]; exact hy.1⟩
    left_inv' := fun _ hx => (hs hx.1).2.1
    right_inv' := fun _ hy => (ht hy.1).2.1
    open_source := cf.isOpen_inter_preimage os ot
    open_target := cg.isOpen_inter_preimage ot os
    continuousOn_toFun := cf.mono inter_subset_left
    continuousOn_invFun := cg.mono inter_subset_left }
  exact ⟨e,⟨ha,hb⟩,rfl,rfl,fun _ h => (ht h.1).2.2,fun _ h => (hs h.1).2.2⟩

lemma implicit5 {u v : ℂ} (h : u^5 + v^5 + 1 = 0) (hv : v ≠ 0) :
    ∃ g : ℂ → ℂ, (∀ᶠ z in 𝓝 u, AnalyticAt ℂ g z ∧ z^5 + g z^5 + 1 = 0 ∧ g z ≠ 0) ∧
      (∀ᶠ w in 𝓝 v, ∀ z : ℂ, z^5 + w^5 + 1 = 0 → g z = w) := by
  let f := fun z : ℂ => z^5
  have ha : AnalyticAt ℂ f v := by unfold f; fun_prop
  have hd : deriv f v ≠ 0 := by
    unfold f
    rw [deriv_pow_field]
    norm_num
    exact hv
  let r := ha.hasStrictDerivAt.localInverse f _ _ hd
  let k := fun z : ℂ => -(z^5 + 1)
  have hk : k u = f v := by unfold k f; linear_combination -h
  have he : ∀ᶠ w in 𝓝 v, r (f w) = w := ha.hasStrictDerivAt.eventually_left_inverse hd
  have hr : ∀ᶠ w in 𝓝 (f v), f (r w) = w := ha.hasStrictDerivAt.eventually_right_inverse hd
  have ar : AnalyticAt ℂ r (f v) := ha.analyticAt_localInverse hd
  have ak : AnalyticAt ℂ k u := by unfold k; fun_prop
  have ag : AnalyticAt ℂ (r ∘ k) u := (show AnalyticAt ℂ r (k u) by rw [hk]; exact ar).comp ak
  have gn : (r ∘ k) u ≠ 0 := by rw [Function.comp_apply, hk, he.self_of_nhds]; exact hv
  have tk : Tendsto k (𝓝 u) (𝓝 (f v)) := hk ▸ ak.continuousAt
  refine ⟨r ∘ k, ?_, ?_⟩
  · filter_upwards [ag.eventually_analyticAt, tk.eventually hr, ag.continuousAt.eventually_ne gn]
      with z a b c
    refine ⟨a, ?_, c⟩
    change (r (k z))^5 = -(z^5 + 1) at b
    simp only [Function.comp_apply]
    linear_combination b
  · filter_upwards [he] with w hw z hz
    have : k z = f w := by unfold k f; linear_combination -hz
    rw [Function.comp_apply, this, hw]


abbrev C := ↥curve
def good (p : Amb) (i : Bool) := (p i).1 ≠ 0
def X (p : Amb) (i : Bool) := (p i).2.1 / (p i).1
def Y (p : Amb) (i : Bool) := (p i).2.2 / (p i).1

lemma readE (i : Bool) (x y : ℂ) :
    good (emb i x y) i ∧ X (emb i x y) i = x ∧ Y (emb i x y) i = y := by
  have := dn x
  simp only [good,X,Y,emb,↓reduceIte]
  refine ⟨one_div_ne_zero this, ?_, ?_⟩ <;> field_simp

lemma flipN (i : Bool) {x y : ℂ} (h : good (emb i x y) (!i)) : x ≠ 0 := by
  intro e
  cases i <;> simp [good, emb, e] at h

lemma readP {p : C} {i : Bool} (hp : good p i) :
    valid (X p i) (Y p i) ∧ emb i (X p i) (Y p i) = p.val := by
  suffices ∃ x y, valid x y ∧ p.val = emb i x y by
    obtain ⟨x,y,h,e⟩ := this
    rw [e, (readE i x y).2.1, (readE i x y).2.2]
    exact ⟨h,rfl⟩
  obtain ⟨j,x,y,h,e⟩ := p.property
  by_cases t : i = j
  · exact ⟨x,y,h,t.symm ▸ e⟩
  have ti : i = (!j) := by cases i <;> cases j <;> simp_all
  rw [ti,e] at hp
  have hn := flipN j hp
  exact ⟨_,_,vf h hn, by rw [ti,flip j y hn,e]⟩

def pick (b : Bool) (x y : ℂ) := if b then y else x

structure Patch where
  i : Bool
  b : Bool
  e : OpenPartialHomeomorph C ℂ
  x : ℂ → ℂ
  y : ℂ → ℂ
  read : ∀ p : C, e p = pick b (X p i) (Y p i)
  reg : ∀ z ∈ e.target, AnalyticAt ℂ x z ∧ AnalyticAt ℂ y z ∧
    valid (x z) (y z) ∧ pick (!b) (x z) (y z) ≠ 0 ∧ (e.symm z).val = emb i (x z) (y z)

set_option maxHeartbeats 900000 in
lemma patch_at (p : C) (i b : Bool) (hp : good p i)
    (hv : pick (!b) (X p i) (Y p i) ≠ 0) : ∃ d : Patch, p ∈ d.e.source := by
  classical
  let f := fun q : C => pick b (X q i) (Y q i)
  let l := fun q : C => pick (!b) (X q i) (Y q i)
  have val : ∀ q : C, good q i → valid (f q) (l q) := by
    intro q hq
    have := (readP hq).1
    cases b <;> simp only [valid,f,l,pick,Bool.not_false,Bool.not_true,↓reduceIte,
      Bool.false_eq_true] at * <;> linear_combination this
  obtain ⟨g,hg,hg'⟩ := implicit5 (val p hp) hv
  let x := fun z => pick b z (g z)
  let y := fun z => pick b (g z) z
  let r := fun z => emb i (x z) (y z)
  let s : ℂ → C := fun z => if h : r z ∈ curve then ⟨r z,h⟩ else p
  have sr : ∀ z, valid (x z) (y z) → (s z).val = r z := by
    intro z h
    have hm : r z ∈ curve := ⟨i,_,_,h,rfl⟩
    simp [s,hm]
  let P := fun z => AnalyticAt ℂ x z ∧ AnalyticAt ℂ y z ∧ valid (x z) (y z) ∧
    pick (!b) (x z) (y z) ≠ 0 ∧ (s z).val = r z
  have hP : ∀ᶠ z in 𝓝 (f p), P z := by
    filter_upwards [hg] with z hz
    have vh : valid (x z) (y z) := by
      cases b <;> simp [valid,x,y,pick,add_comm] <;> linear_combination hz.2.1
    refine ⟨?_,?_,vh,?_,sr z vh⟩
    · cases b <;> simp [x,pick,hz.1]
      exact analyticAt_id
    · cases b <;> simp [y,pick,hz.1]
      exact analyticAt_id
    · cases b <;> simpa [pick,x,y] using hz.2.2
  have ct : Continuous (fun q : C => q.val i) := (continuous_apply i).comp continuous_subtype_val
  have c : ∀ q : C, good q i → ContinuousAt f q ∧ ContinuousAt l q := by
    intro q hq
    unfold good at hq
    have cx : ContinuousAt (fun q : C => X q i) q :=
      ct.snd.fst.continuousAt.div ct.fst.continuousAt hq
    have cy : ContinuousAt (fun q : C => Y q i) q :=
      ct.snd.snd.continuousAt.div ct.fst.continuousAt hq
    cases b
    · exact ⟨cx,cy⟩
    · exact ⟨cy,cx⟩
  have hf : ∀ᶠ q in 𝓝 p, ContinuousAt f q ∧ s (f q) = q ∧ True := by
    have ht : Continuous (fun q : C => (q.val i).1) := ct.fst
    filter_upwards [ht.continuousAt.eventually_ne hp, (c p hp).2.eventually hg',
      (c p hp).1.eventually hP] with q hq he hpr
    refine ⟨(c q hq).1, Subtype.ext ?_,trivial⟩
    have he' : g (f q) = l q := he _ (val q hq)
    rw [hpr.2.2.2.2]
    unfold r x y
    rw [he']
    cases b <;> simpa [pick,f,l] using (readP (p := q) (i := i) hq).2
  have hs : ∀ᶠ z in 𝓝 (f p), ContinuousAt s z ∧ f (s z) = z ∧ P z := by
    filter_upwards [hP.eventually_nhds] with z hz
    have a := hz.self_of_nhds
    refine ⟨?_,?_,a⟩
    · have cr : ContinuousAt r z :=
        (ce i).continuousAt.comp (f := fun w => (x w, y w)) (x := z)
          (a.1.continuousAt.prodMk a.2.1.continuousAt)
      apply IsInducing.subtypeVal.continuousAt_iff.mpr
      exact cr.congr (hz.mono fun w hw => hw.2.2.2.2.symm)
    · unfold f
      rw [a.2.2.2.2, show r z = emb i (x z) (y z) from rfl,
        (readE i _ _).2.1, (readE i _ _).2.2]
      cases b <;> simp [x,y,pick]
  obtain ⟨e,he,ef,es,H,_⟩ := mkch p f s P (fun _ => True) hf hs
  exact ⟨⟨i,b,e,x,y,fun q => congrFun ef q, by rw [es]; exact H⟩,he⟩

lemma patches (p : C) : ∃ d : Patch, p ∈ d.e.source := by
  obtain ⟨i,x,y,h,e⟩ := p.property
  have hp : good p i := e.symm ▸ (readE i x y).1
  by_cases hy : y = 0
  · have hx : x ≠ 0 := by intro he; simp [valid,he,hy] at h
    exact patch_at p i true hp (by rw [e,(readE i _ _).2.1]; exact hx)
  exact patch_at p i false hp (by rw [e,(readE i _ _).2.2]; exact hy)


namespace Patch
variable (d : Patch)
def a (z : ℂ) := if d.b then -1 / (d.x z)^4 else 1 / (d.y z)^4
def sg : ℂ := if d.i then -1 else 1
def A (z : ℂ) := d.sg * d.a z
def U (z : ℂ) (i : Bool) : ℂ := if d.i = i then 1 else d.x z

lemma ana {z : ℂ} (hz : z ∈ d.e.target) :
    AnalyticAt ℂ d.A z ∧ d.A z ≠ 0 ∧ ∀ i, AnalyticAt ℂ (fun w => d.U w i) z := by
  obtain ⟨hx,hy,_,hn,_⟩ := d.reg z hz
  have hsg : d.sg ≠ 0 := by unfold sg; split <;> simp
  have ha : AnalyticAt ℂ d.a z ∧ d.a z ≠ 0 := by
    unfold a
    by_cases hb : d.b = true
    · simp [pick,hb] at hn
      simp only [hb,↓reduceIte]
      exact ⟨analyticAt_const.div (hx.pow 4) (pow_ne_zero _ hn),
        div_ne_zero (by simp) (pow_ne_zero _ hn)⟩
    · simp [pick,hb] at hn
      simp only [hb]
      exact ⟨analyticAt_const.div (hy.pow 4) (pow_ne_zero _ hn),
        div_ne_zero one_ne_zero (pow_ne_zero _ hn)⟩
  refine ⟨analyticAt_const.mul ha.1, mul_ne_zero hsg ha.2, fun i => ?_⟩
  by_cases h : d.i = i <;> simp [U,h,hx,analyticAt_const]

lemma coords {z : ℂ} (hz : z ∈ d.e.target) :
    good (d.e.symm z) d.i ∧ X (d.e.symm z) d.i = d.x z ∧ Y (d.e.symm z) d.i = d.y z := by
  rw [(d.reg z hz).2.2.2.2]
  exact readE _ _ _

lemma derivs {z : ℂ} (hz : z ∈ d.e.target) :
    HasDerivAt d.x (d.a z * (d.y z)^4) z ∧ HasDerivAt d.y (-(d.a z) * (d.x z)^4) z := by
  obtain ⟨hx,hy,_,hn,_⟩ := d.reg z hz
  have dx := hx.differentiableAt.hasDerivAt
  have dy := hy.differentiableAt.hasDerivAt
  have he : (fun w => d.x w ^ 5 + d.y w ^ 5 + 1) =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
    filter_upwards [d.e.open_target.mem_nhds hz] with w hw using (d.reg w hw).2.2.1
  have HC : HasDerivAt (fun w => d.x w ^ 5 + d.y w ^ 5 + 1)
      ((5:ℂ) * d.x z ^ 4 * deriv d.x z + 5 * d.y z ^ 4 * deriv d.y z) z := by
    simpa using! ((((dx.pow 5).hasFDerivAt.add (dy.pow 5).hasFDerivAt).add_const 1).hasDerivAt)
  have H := HC.unique
    ((hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq he)
  have ht : (fun w => pick d.b (d.x w) (d.y w)) =ᶠ[𝓝 z] id := by
    filter_upwards [d.e.open_target.mem_nhds hz] with w hw
    have e := d.e.right_inv hw
    rw [d.read,(d.coords hw).2.1,(d.coords hw).2.2] at e
    exact e
  by_cases h : d.b = true
  · simp [pick,h] at hn
    simp only [pick,h,↓reduceIte] at ht
    have J := dy.unique ((hasDerivAt_id z).congr_of_eventuallyEq ht)
    rw [J] at H
    have ex : d.a z * d.y z ^ 4 = deriv d.x z := by
      rw [a,if_pos h,div_mul_eq_mul_div,div_eq_iff (pow_ne_zero 4 hn)]
      linear_combination -H / 5
    have ey : -d.a z * d.x z ^ 4 = deriv d.y z := by
      rw [a,if_pos h,J,← neg_div,neg_neg,one_div,inv_mul_cancel₀ (pow_ne_zero 4 hn)]
    rw [ex,ey]
    exact ⟨dx,dy⟩
  · simp [pick,h] at hn
    simp [pick,h] at ht
    have J := dx.unique ((hasDerivAt_id z).congr_of_eventuallyEq ht)
    rw [J] at H
    have ex : d.a z * d.y z ^ 4 = deriv d.x z := by
      rw [a,if_neg h,J,one_div,inv_mul_cancel₀ (pow_ne_zero 4 hn)]
    have ey : -d.a z * d.x z ^ 4 = deriv d.y z := by
      rw [a,if_neg h,← neg_div,div_mul_eq_mul_div,div_eq_iff (pow_ne_zero 4 hn)]
      linear_combination -H / 5
    rw [ex,ey]
    exact ⟨dx,dy⟩

variable (b : Patch)
def ch (z : ℂ) := b.e (d.e.symm z)
def scale (z : ℂ) := 1 / d.U z b.i

lemma atOverlap {z : ℂ} (h : z ∈ d.e.target) (k : d.e.symm z ∈ b.e.source) :
    d.U z b.i ≠ 0 ∧ b.x (d.ch b z) = d.U z (!b.i) / d.U z b.i ∧
    b.y (d.ch b z) = d.y z / d.U z b.i := by
  have hc := b.coords (b.e.map_source k)
  rw [b.e.left_inv k, (d.reg z h).2.2.2.2] at hc
  unfold ch
  rw [← hc.2.1,← hc.2.2]
  by_cases he : d.i = b.i
  · rw [← he]
    simp [U,(readE d.i (d.x z) (d.y z)).2.1,(readE d.i (d.x z) (d.y z)).2.2]
  · have he' : b.i = (!d.i) := by revert he; cases b.i <;> cases d.i <;> simp
    rw [he'] at hc ⊢
    have hn := flipN d.i hc.1
    rw [← flip d.i (d.y z) hn]
    simp [U,hn,(readE (!d.i) (d.x z)⁻¹ (d.y z / d.x z)).2.1,
      (readE (!d.i) (d.x z)⁻¹ (d.y z / d.x z)).2.2]


lemma equ {z : ℂ} (h : z ∈ d.e.target) (k : d.e.symm z ∈ b.e.source) (i : Bool) :
    b.U (d.ch b z) i = d.scale b z * d.U z i := by
  obtain ⟨hn,hx,_⟩ := d.atOverlap b h k
  unfold scale
  by_cases hi : b.i = i
  · rw [← hi, show b.U (d.ch b z) b.i = 1 by simp [U]]
    field_simp
  · have hi' : i = (!b.i) := by revert hi; cases i <;> cases b.i <;> simp
    rw [show b.U (d.ch b z) i = b.x (d.ch b z) by simp [U,hi],hx,hi']
    ring

lemma ratio {u v f : ℂ → ℂ} {du dv z : ℂ} (hf : AnalyticAt ℂ f z)
    (hu : HasDerivAt u du z) (hv : HasDerivAt v dv z) (hn : v z ≠ 0)
    (he : f =ᶠ[𝓝 z] fun w => u w / v w) :
    deriv f z = (du * v z - u z * dv) / v z ^ 2 := by
  have he' : (f * v) =ᶠ[𝓝 z] u := by
    filter_upwards [he, hv.continuousAt.eventually_ne hn] with w hw hnw
    exact (eq_div_iff hnw).mp hw
  have H : f z * dv + deriv f z * v z = du := by
    have r := (hf.differentiableAt.hasDerivAt.hasFDerivAt.mul hv.hasFDerivAt).hasDerivAt
    have e := r.unique (hu.congr_of_eventuallyEq he')
    simpa [mul_comm,add_comm] using e
  rw [he.eq_of_nhds] at H
  field_simp at H ⊢
  linear_combination H

lemma trans {z : ℂ} (h : z ∈ d.e.target) (k : d.e.symm z ∈ b.e.source) :
    AnalyticAt ℂ (d.ch b) z ∧ AnalyticAt ℂ (d.scale b) z ∧
    d.A z = b.A (d.ch b z) * (deriv (d.ch b) z * d.scale b z ^ 2) := by
  have ho : ∀ᶠ w in 𝓝 z, w ∈ d.e.target ∧ d.e.symm w ∈ b.e.source :=
    (eventually_mem_set.mpr (d.e.open_target.mem_nhds h)).and
      ((d.e.symm.continuousAt h).eventually (b.e.open_source.eventually_mem k))
  have he : d.ch b =ᶠ[𝓝 z] fun w => pick b.b
      (d.U w (!b.i) / d.U w b.i) (d.y w / d.U w b.i) := by
    filter_upwards [ho] with w hw
    have hc := b.coords (b.e.map_source hw.2)
    rw [b.e.left_inv hw.2] at hc
    obtain ⟨_,hx,hy⟩ := d.atOverlap b hw.1 hw.2
    rw [← hx,← hy]
    unfold ch
    exact (b.read _).trans (congrArg₂ (pick b.b) hc.2.1 hc.2.2)
  obtain ⟨hn,hx,hy⟩ := d.atOverlap b h k
  have u := (d.ana h).2.2
  have v := (d.reg z h).2.1
  have hb := (b.reg (d.ch b z) (b.e.map_source k)).2.2.2.1
  rw [hx,hy] at hb
  have af : AnalyticAt ℂ (d.ch b) z := by
    apply AnalyticAt.congr _ he.symm
    by_cases bb : b.b = true
    · simp only [pick,bb,↓reduceIte]
      exact v.div (u _) hn
    · simp only [pick,bb]
      exact (u _).div (u _) hn
  refine ⟨af, analyticAt_const.div (u _) hn, ?_⟩
  obtain ⟨dx,dy⟩ := d.derivs h
  have eqn := (d.reg z h).2.2.1
  unfold valid at eqn
  unfold A scale
  rw [show b.a (d.ch b z) = (if b.b then -1 / (d.U z (!b.i) / d.U z b.i)^4
    else 1 / (d.y z / d.U z b.i)^4) by unfold a; rw [hx,hy]]
  by_cases hi : d.i = b.i
  · have hs : d.sg = b.sg := by simp [sg,hi]
    rw [hs]
    by_cases bb : b.b = true
    · simp [U,hi,bb,pick] at he hb ⊢
      rw [(dy.congr_of_eventuallyEq he).deriv]
      field_simp
    · simp [U,hi,bb,pick] at he hb ⊢
      rw [(dx.congr_of_eventuallyEq he).deriv]
      field_simp
  · have ti : d.i = (!b.i) := by revert hi; cases d.i <;> cases b.i <;> simp
    have hs : d.sg = -b.sg := by unfold sg; rw [ti]; cases b.i <;> simp
    rw [hs]
    simp only [U,ti, Bool.not_eq_self,↓reduceIte] at hn he hb ⊢
    by_cases bb : b.b = true
    · simp [bb,pick] at he hb ⊢
      rw [ratio af dy dx hn he]
      field_simp
      linear_combination (b.sg * d.a z) * eqn
    · simp [bb,pick,-one_div] at he hb ⊢
      rw [ratio af (hasDerivAt_const z (1 : ℂ)) dx hn he]
      have hny : d.y z ≠ 0 := by intro he'; simp [he'] at hb
      field_simp
      ring

end Patch


abbrev S := AddCircle (1 : ℝ)
abbrev T := (S × S) × (S × S)
abbrev L := ℂ × ℂ
abbrev E := Fin 3 → ℂ

lemma prodLocal {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : IsLocalHomeomorph f) : IsLocalHomeomorph (Prod.map f f) := by
  rintro ⟨a,b⟩
  obtain ⟨e,h,k⟩ := hf a
  obtain ⟨e',h',k'⟩ := hf b
  exact ⟨e.prod e', ⟨h,h'⟩, by rw [show Prod.map f f = Prod.map e e' from congrArg₂ Prod.map k k']; rfl⟩

def quotient (u : L) : T := ((u.1.re,u.1.im),(u.2.re,u.2.im))

lemma qlocal : IsLocalHomeomorph quotient :=
  prodLocal ((prodLocal (AddCircle.isLocalHomeomorph_coe (1 : ℝ))).comp
    Complex.equivRealProdCLM.toHomeomorph.isLocalHomeomorph)

lemma qsurj : Function.Surjective quotient := by
  rintro ⟨⟨a,b⟩,c,d⟩
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective b
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective d
  exact ⟨(⟨r,s⟩,⟨t,u⟩),rfl⟩

def liftT (t : T) := qlocal.localInverseAt (qsurj t).choose

lemma lift_mem (t : T) : t ∈ (liftT t).source := by
  have := qlocal.apply_self_mem_localInverseAt_source (x := (qsurj t).choose)
  rwa [(qsurj t).choose_spec] at this

lemma lift_eq (t : T) : ⇑(liftT t).symm = quotient := qlocal.localInverseAt_symm _

lemma lift_add (s t u : T) (hs : u ∈ (liftT s).source) (ht : u ∈ (liftT t).source) :
    ∃ c : L, ∀ᶠ w in 𝓝 u, liftT t w = liftT s w + c := by
  let c := liftT t u - liftT s u
  have hz : liftT s u + c = liftT t u := by simp [c]
  have q (a v : T) (h : v ∈ (liftT a).source) : quotient (liftT a v) = v := by
    rw [← lift_eq a, (liftT a).left_inv h]
  have hq : quotient c = 0 := by
    rw [show quotient c = quotient (liftT t u) - quotient (liftT s u) by
          simp [c,quotient],q t u ht,q s u hs,sub_self]
  have ha : ContinuousAt (fun v => liftT s v + c) u :=
    ((liftT s).continuousAt hs).add continuousAt_const
  have hm : liftT s u + c ∈ (liftT t).target := hz.symm ▸ (liftT t).map_source ht
  refine ⟨c, ?_⟩
  filter_upwards [(liftT t).open_source.mem_nhds ht,(liftT s).open_source.mem_nhds hs,
    ha.eventually ((liftT t).open_target.eventually_mem hm)] with v h h' he
  apply (liftT t).symm.injOn ((liftT t).map_source h) he
  rw [lift_eq, q t v h, show quotient (liftT s v + c) = quotient (liftT s v) + quotient c by
    simp [quotient],hq,add_zero,q s v h']

def tw (a b : ℂ) (u : L) : L := (a*u.1 - b*conj u.2, a*u.2 + b*conj u.1)
def untw (a b : ℂ) (w : L) : L :=
  let r := a*conj a + b*conj b
  ((conj a*w.1 + b*conj w.2) / r, (conj a*w.2 - b*conj w.1) / r)

lemma untw_tw (a b : ℂ) (h : a*conj a + b*conj b ≠ 0) (u : L) :
    untw a b (tw a b u) = u := by
  ext1 <;> simp only [untw,tw,map_add,map_mul,map_sub,starRingEnd_self_apply] <;>
    apply (div_eq_iff h).2 <;> ring

lemma tw_untw (a b : ℂ) (h : a*conj a + b*conj b ≠ 0) (w : L) :
    tw a b (untw a b w) = w := by
  have e : conj (a*conj a + b*conj b) = a*conj a + b*conj b := by
    simp only [map_add,map_mul,starRingEnd_self_apply]
    ring
  ext1 <;> simp only [untw,tw,map_div₀,e,map_add,map_sub,map_mul,starRingEnd_self_apply] <;>
    field_simp <;> ring

def pack (z : ℂ) (w : L) : E := ![z,w.1,w.2]
def rest (q : E) : L := (q 1,q 2)
lemma eta (q : E) : pack (q 0) (rest q) = q := by funext i; fin_cases i <;> rfl

lemma cpack {Z : Type} [TopologicalSpace Z] {f : Z → ℂ} {g : Z → L} {p : Z}
    (hf : ContinuousAt f p) (hg : ContinuousAt g p) :
    ContinuousAt (fun w => pack (f w) (g w)) p := by
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact hf
  · exact hg.fst
  · exact hg.snd


abbrev N := C × T
namespace Patch
variable (d : Patch)

def F (t : T) (p : N) : E :=
  pack (d.e p.1) (tw (d.U (d.e p.1) false) (d.U (d.e p.1) true) (liftT t p.2))
def G (t : T) (q : E) : N :=
  (d.e.symm (q 0), (liftT t).symm (untw (d.U (q 0) false) (d.U (q 0) true) (rest q)))

lemma nz (z : ℂ) : d.U z false * conj (d.U z false) + d.U z true * conj (d.U z true) ≠ 0 := by
  cases h : d.i <;> simpa [U,h,den,add_comm] using dn (d.x z)

lemma GF (t : T) (p : N) (h : p.1 ∈ d.e.source) (k : p.2 ∈ (liftT t).source) :
    d.G t (d.F t p) = p := by
  change (d.e.symm (d.e p.1), (liftT t).symm (untw (d.U (d.e p.1) false) (d.U (d.e p.1) true) (tw _ _ (liftT t p.2)))) = p
  rw [untw_tw _ _ (d.nz _),d.e.left_inv h,(liftT t).left_inv k]

lemma chart (p : N) (hp : p.1 ∈ d.e.source) :
    ∃ e : OpenPartialHomeomorph N E, p ∈ e.source ∧ ⇑e = d.F p.2 ∧
      (∀ q ∈ e.source, q.1 ∈ d.e.source ∧ q.2 ∈ (liftT p.2).source) := by
  let t := p.2
  let Q := fun q : N => q.1 ∈ d.e.source ∧ q.2 ∈ (liftT t).source
  let g := fun q : E => untw (d.U (q 0) false) (d.U (q 0) true) (rest q)
  have hf : ∀ᶠ q in 𝓝 p, ContinuousAt (d.F t) q ∧ d.G t (d.F t q) = q ∧ Q q := by
    filter_upwards [(d.e.open_source.prod (liftT t).open_source).mem_nhds
      (show p ∈ d.e.source ×ˢ (liftT t).source from ⟨hp,lift_mem t⟩)] with q h
    refine ⟨?_,d.GF t q h.1 h.2,h⟩
    have hc : ContinuousAt (fun w : N => d.e w.1) q :=
      (d.e.continuousAt h.1).comp continuousAt_fst
    have hl : ContinuousAt (fun w : N => liftT t w.2) q :=
      ((liftT t).continuousAt h.2).comp continuousAt_snd
    have hu (i : Bool) : ContinuousAt (fun w : N => d.U (d.e w.1) i) q :=
      ((d.ana (d.e.map_source h.1)).2.2 i).continuousAt.comp (f := fun w : N => d.e w.1) hc
    apply cpack hc
    unfold tw
    fun_prop
  have cg (q : E) (hq : q 0 ∈ d.e.target) : ContinuousAt g q := by
    have hu (i : Bool) : ContinuousAt (fun w : E => d.U (w 0) i) q :=
      ((d.ana hq).2.2 i).continuousAt.comp (f := fun w : E => w 0) (continuous_apply 0).continuousAt
    simp only [g,untw,rest]
    have h0 := hu false
    have h1 := hu true
    have h2 : ContinuousAt (fun w : E => w 1) q := (continuous_apply 1).continuousAt
    have h3 : ContinuousAt (fun w : E => w 2) q := (continuous_apply 2).continuousAt
    have hd := (h0.mul h0.star).add (h1.mul h1.star)
    exact (((h0.star.mul h2).add (h1.mul h3.star)).div hd (d.nz (q 0))).prodMk
      (((h0.star.mul h3).sub (h1.mul h2.star)).div hd (d.nz (q 0)))
  have hc : d.F t p 0 ∈ d.e.target := d.e.map_source hp
  have ht : g (d.F t p) ∈ (liftT t).target := by
    change untw (d.U (d.e p.1) false) (d.U (d.e p.1) true) (tw _ _ (liftT t p.2)) ∈ (liftT t).target
    rw [untw_tw _ _ (d.nz _)]
    exact (liftT t).map_source (lift_mem t)
  have hg : ∀ᶠ q in 𝓝 (d.F t p), ContinuousAt (d.G t) q ∧ d.F t (d.G t q) = q ∧ True := by
    filter_upwards [((continuous_apply (0 : Fin 3)).continuousAt (x := d.F t p)).eventually
      (d.e.open_target.eventually_mem hc), (cg _ hc).eventually
      ((liftT t).open_target.eventually_mem ht)] with q h k
    refine ⟨ContinuousAt.prodMk ((d.e.symm.continuousAt h).comp (f := fun w : E => w 0) (continuous_apply 0).continuousAt)
      (((liftT t).symm.continuousAt k).comp (cg q h)),?_,trivial⟩
    change pack (d.e (d.e.symm (q 0))) (tw (d.U (d.e (d.e.symm (q 0))) false)
      (d.U (d.e (d.e.symm (q 0))) true) (liftT t ((liftT t).symm (g q)))) = q
    rw [d.e.right_inv h,(liftT t).right_inv k]
    unfold g
    rw [tw_untw _ _ (d.nz _),eta]
  obtain ⟨e,he,ef,_,_,h⟩ := mkch p (d.F t) (d.G t) (fun _ => True) Q hf hg
  exact ⟨e,he,ef,h⟩

end Patch


lemma aproj (i : Fin 3) (p : E) : AnalyticAt ℂ (fun q : E => q i) p :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).analyticAt p

def tri (f r g h : ℂ → ℂ) (q : E) : E :=
  pack (f (q 0)) (r (q 0) * q 1 + g (q 0), r (q 0) * q 2 + h (q 0))

lemma jac {p : E} {f r g h : ℂ → ℂ}
    (af : AnalyticAt ℂ f (p 0)) (ar : AnalyticAt ℂ r (p 0))
    (ag : AnalyticAt ℂ g (p 0)) (ah : AnalyticAt ℂ h (p 0)) :
    AnalyticAt ℂ (tri f r g h) p ∧
    LinearMap.det (fderiv ℂ (tri f r g h) p).toLinearMap = deriv f (p 0) * r (p 0)^2 ∧
    ∀ v : ℂ, fderiv ℂ (tri f r g h) p (pack 0 (v,0)) = pack 0 (r (p 0) * v,0) := by
  have ht : AnalyticAt ℂ (tri f r g h) p := by
    apply (analyticAt_pi_iff (Fm := fun _ : Fin 3 => ℂ) (f := fun i w => tri f r g h w i)).mpr
    intro i
    fin_cases i
    · exact af.comp_of_eq (aproj 0 p) rfl
    · exact ((ar.comp_of_eq (aproj 0 p) rfl).mul (aproj 1 p)).add (ag.comp_of_eq (aproj 0 p) rfl)
    · exact ((ar.comp_of_eq (aproj 0 p) rfl).mul (aproj 2 p)).add (ah.comp_of_eq (aproj 0 p) rfl)
  have hd := hasFDerivAt_pi'.mp ht.differentiableAt.hasFDerivAt
  have pr (i : Fin 3) := hasFDerivAt_apply (𝕜 := ℂ) i p
  have d0 := (hd 0).unique (af.differentiableAt.hasDerivAt.comp_hasFDerivAt p (pr 0))
  have dr := ar.differentiableAt.hasDerivAt.comp_hasFDerivAt p (pr 0)
  have d1 := (hd 1).unique ((dr.mul (pr 1)).add
    (ag.differentiableAt.hasDerivAt.comp_hasFDerivAt p (pr 0)))
  have d2 := (hd 2).unique ((dr.mul (pr 2)).add
    (ah.differentiableAt.hasDerivAt.comp_hasFDerivAt p (pr 0)))
  let D := fderiv ℂ (tri f r g h) p
  have a0 (v : E) : D v 0 = deriv f (p 0) * v 0 :=
    congrArg (fun l : E →L[ℂ] ℂ => l v) d0
  have a1 (v : E) (hv : v 0 = 0) : D v 1 = r (p 0) * v 1 := by
    simpa [D,hv] using congrArg (fun l : E →L[ℂ] ℂ => l v) d1
  have a2 (v : E) (hv : v 0 = 0) : D v 2 = r (p 0) * v 2 := by
    simpa [D,hv] using congrArg (fun l : E →L[ℂ] ℂ => l v) d2
  refine ⟨ht,?_,?_⟩
  · change LinearMap.det D.toLinearMap = _
    rw [← LinearMap.det_toMatrix', Matrix.det_fin_three]
    simp only [LinearMap.toMatrix'_apply,ContinuousLinearMap.coe_coe,
      a0,a1 (Pi.single 1 1) (by simp),a1 (Pi.single 2 1) (by simp),
      a2 (Pi.single 1 1) (by simp),a2 (Pi.single 2 1) (by simp)]
    simp [pow_two,mul_assoc]
  · intro v
    change D _ = _
    funext i
    fin_cases i
    · exact (a0 _).trans (mul_zero _)
    · exact a1 _ rfl
    · exact (a2 _ rfl).trans (mul_zero _)


def box (p : N) := (patches p.1).choose
def rect (p : N) := ((box p).chart p (patches p.1).choose_spec).choose
lemma rect_data (p : N) : p ∈ (rect p).source ∧ ⇑(rect p) = (box p).F p.2 ∧
      (∀ q ∈ (rect p).source, q.1 ∈ (box p).e.source ∧ q.2 ∈ (liftT p.2).source) :=
  ((box p).chart p (patches p.1).choose_spec).choose_spec

def seed : N := (⟨emb false 0 (-1),false,0,-1,by norm_num [valid],rfl⟩,0)

def domain : TopologicalSpace.Opens N := by
  letI : ChartedSpace E N := ⟨range rect,rect,fun p => (rect_data p).1,fun p => ⟨p,rfl⟩⟩
  letI : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace E N
  exact ⟨connectedComponent seed,isOpen_connectedComponent⟩

abbrev M := ↥domain
def origin : M := ⟨seed,mem_connectedComponent⟩
def co (x : M) := (rect x.val).subtypeRestr (s := domain) ⟨origin⟩
def patch (x : M) := box x.val
lemma form (x q : M) : co x q = (patch x).F x.val.2 q.val :=
  congrFun (rect_data x.val).2.1 q.val
lemma inside {x p : M} (h : p ∈ (co x).source) :
    p.val.1 ∈ (patch x).e.source ∧ p.val.2 ∈ (liftT x.val.2).source :=
  (rect_data x.val).2.2 p.val h.2
lemma mem (x : M) : x ∈ (co x).source := ⟨trivial,(rect_data x.val).1⟩
lemma base {x : M} {z : E} (h : z ∈ (co x).target) : z 0 ∈ (patch x).e.target := by
  have hq := (inside ((co x).map_target h)).1
  have e := congrFun ((co x).right_inv h) 0
  rw [form] at e
  rw [← e]
  exact (patch x).e.map_source hq

def coef (x : M) (z : E) := (patch x).A (z 0)
def field (x : M) (z : E) := pack 0 ((patch x).U (z 0) true,0)
lemma coef_ana (x : M) (z : E) (h : z ∈ (co x).target) :
    AnalyticAt ℂ (coef x) z ∧ coef x z ≠ 0 ∧ AnalyticAt ℂ (field x) z := by
  obtain ⟨ha,hn,hu⟩ := (patch x).ana (base h)
  refine ⟨ha.comp_of_eq (aproj 0 z) rfl,hn,?_⟩
  apply (analyticAt_pi_iff (Fm := fun _ : Fin 3 => ℂ) (f := fun i w => field x w i)).mpr
  intro i
  fin_cases i
  · exact analyticAt_const
  · exact (hu true).comp_of_eq (aproj 0 z) rfl
  · exact analyticAt_const

def change (x y : M) (z : E) := co y ((co x).symm z)

lemma overlap {x y p : M} (h : p ∈ (co x).source) (k : p ∈ (co y).source) :
    AnalyticAt ℂ (change x y) (co x p) ∧
    coef x (co x p) = coef y (co y p) *
      LinearMap.det (fderiv ℂ (change x y) (co x p)).toLinearMap ∧
    fderiv ℂ (change x y) (co x p) (field x (co x p)) = field y (co y p) := by
  let d := patch x
  let b := patch y
  let z := d.e p.val.1
  have hz : z ∈ d.e.target := d.e.map_source (inside h).1
  have ep : d.e.symm z = p.val.1 := d.e.left_inv (inside h).1
  have hk : d.e.symm z ∈ b.e.source := by rw [ep]; exact (inside k).1
  have e0 : co x p 0 = z := by rw [form]; rfl
  have e1 : co y p 0 = d.ch b z := by rw [form,Patch.ch,ep]; rfl
  obtain ⟨c, hc⟩ := lift_add x.val.2 y.val.2 p.val.2 (inside h).2 (inside k).2
  let g := fun w => (tw (b.U (d.ch b w) false) (b.U (d.ch b w) true) c).1
  let l := fun w => (tw (b.U (d.ch b w) false) (b.U (d.ch b w) true) c).2
  have he : change x y =ᶠ[𝓝 (co x p)] tri (d.ch b) (d.scale b) g l := by
    have ht : Tendsto (co x).symm (𝓝 (co x p)) (𝓝 p) := (co x).tendsto_symm h
    have cs : Continuous (fun q : M => q.val.2) := by fun_prop
    filter_upwards [(co x).open_target.mem_nhds ((co x).map_source h),
      ht.eventually ((co y).open_source.eventually_mem k),
      ht.eventually (cs.continuousAt.eventually hc)] with w hw hw' hw''
    let q := (co x).symm w
    have hx : q ∈ (co x).source := (co x).map_target hw
    have hq : d.e.symm (d.e q.val.1) = q.val.1 := d.e.left_inv (inside hx).1
    have eq (i : Bool) : b.U (b.e q.val.1) i = d.scale b (d.e q.val.1) * d.U (d.e q.val.1) i := by
      have t := d.equ b (d.e.map_source (inside hx).1)
        (by rw [hq]; exact (inside hw').1) i
      rwa [Patch.ch,hq] at t
    change co y q = _
    conv => rhs; arg 5; rw [← (co x).right_inv hw]
    change co y q = tri _ _ _ _ (co x q)
    rw [form,form]
    change b.F y.val.2 q.val = tri _ _ _ _ (d.F x.val.2 q.val)
    change liftT y.val.2 q.val.2 = liftT x.val.2 q.val.2 + c at hw''
    have c0 : d.F x.val.2 q.val 0 = d.e q.val.1 := rfl
    have c1 : d.F x.val.2 q.val 1 = (tw (d.U (d.e q.val.1) false) (d.U (d.e q.val.1) true)
      (liftT x.val.2 q.val.2)).1 := rfl
    have c2 : d.F x.val.2 q.val 2 = (tw (d.U (d.e q.val.1) false) (d.U (d.e q.val.1) true)
      (liftT x.val.2 q.val.2)).2 := rfl
    rw [tri,c0,c1,c2,Patch.F]
    simp only [g,l,Patch.ch,hq,hw'',eq,tw,Prod.fst_add,Prod.snd_add,map_add]
    apply congrArg (pack _)
    ext1 <;> ring
  obtain ⟨af,ar,vol⟩ := d.trans b hz hk
  have hu (i : Bool) : AnalyticAt ℂ (fun w => b.U (d.ch b w) i) z :=
    ((b.ana (b.e.map_source hk)).2.2 i).comp_of_eq af rfl
  have ag : AnalyticAt ℂ g z :=
    ((hu false).mul analyticAt_const).sub ((hu true).mul analyticAt_const)
  have al : AnalyticAt ℂ l z :=
    ((hu false).mul analyticAt_const).add ((hu true).mul analyticAt_const)
  have J := jac (p := co x p) (f := d.ch b) (r := d.scale b) (g := g) (h := l)
    (by rw [e0]; exact af) (by rw [e0]; exact ar) (by rw [e0]; exact ag) (by rw [e0]; exact al)
  refine ⟨J.1.congr he.symm,?_,?_⟩
  · rw [he.fderiv_eq,J.2.1,coef,coef,e0,e1]
    exact vol
  · rw [he.fderiv_eq,field,field,J.2.2,e0,e1]
    exact congrArg (fun a => pack 0 (a,0)) (d.equ b hz hk true).symm


abbrev charts : ChartedSpace E M := ⟨range co,co,mem,fun x => ⟨x,rfl⟩⟩

lemma manifold : @IsManifold ℂ _ E _ _ E _ 𝓘(ℂ,E) ω M _ charts := by
  let _ := charts
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ z hz
  have hx : z ∈ (co x).target := hz.1.1
  have hy : (co x).symm z ∈ (co y).source := hz.1.2
  have a := (overlap ((co x).map_target hx) hy).1
  rw [(co x).right_inv hx] at a
  exact a.contDiffAt.contDiffWithinAt

def V (p : M) : E := field p (co p p)

lemma section_analytic :
    letI := charts
    letI := manifold
    let I := 𝓘(ℂ,E)
    let v : (p : M) → TangentSpace I p := fun p => V p
    ContMDiff I (I.prod I) ω (fun p => (⟨p,v p⟩ : TangentBundle I M)) := by
  let _ := charts
  let _ := manifold
  let I := 𝓘(ℂ,E)
  let v : (p : M) → TangentSpace I p := fun p => V p
  change ContMDiff I (I.prod I) ω (fun p => (⟨p,v p⟩ : TangentBundle I M))
  intro x
  apply (Bundle.contMDiffAt_section (s := v) x).2
  have hc : ContMDiffAt I I ω (co x) x := contMDiffAt_extChartAt
  have hf : ContMDiffAt I I ω (field x) (co x x) :=
    (coef_ana x _ ((co x).map_source (mem x))).2.2.contDiffAt.contMDiffAt
  apply (hf.comp x hc).congr_of_eventuallyEq
  filter_upwards [(co x).open_source.mem_nhds (mem x)] with p hp
  change fderivWithin ℂ (change p x) (range (id : E → E)) (co p p) (V p) = field x (co x p)
  rw [range_id, fderivWithin_univ]
  exact (overlap (mem p) hp).2.2

lemma seed_data : (patch origin).i = false ∧ (patch origin).b = false := by
  let d := patch origin
  have ht := (inside (mem origin)).1
  obtain ⟨h,hx,hy⟩ := d.coords (d.e.map_source ht)
  have hn := (d.reg _ (d.e.map_source ht)).2.2.2.1
  rw [d.e.left_inv ht] at h hx hy
  change good (emb false 0 (-1)) d.i at h
  change X (emb false 0 (-1)) d.i = _ at hx
  have hi : d.i = false := by
    cases he : d.i
    · rfl
    · simp [he,good,emb] at h
  rw [hi,(readE false 0 (-1)).2.1] at hx
  refine ⟨hi,?_⟩
  change d.b = false
  cases hb : d.b
  · rfl
  · simp [hb,pick,← hx] at hn

lemma seed_field {z : E} (hz : z ∈ (co origin).target) : field origin z = pack 0 (z 0,0) := by
  let d := patch origin
  have ht := base hz
  have h := d.e.right_inv ht
  rw [d.read,(d.coords ht).2.1,(d.coords ht).2.2] at h
  change pick (patch origin).b _ _ = z 0 at h
  simp [pick,seed_data.2] at h
  change (patch origin).x (z 0) = z 0 at h
  simp [field,Patch.U,seed_data.1,h]

lemma vanishes : V origin = 0 := by
  unfold V
  rw [seed_field ((co origin).map_source (mem origin))]
  have h : co origin origin 0 = 0 := by
    rw [form]
    change (patch origin).e origin.val.1 = 0
    rw [Patch.read,seed_data.1,seed_data.2]
    exact (readE false 0 (-1)).2.1
  rw [h]
  funext i
  fin_cases i <;> rfl

lemma nonzero : ∃ p, V p ≠ 0 := by
  let q := co origin origin
  let f := fun t => pack (q 0 + t) (rest q)
  have cf : ContinuousAt f 0 := cpack (continuousAt_const.add continuousAt_id) continuousAt_const
  have hf : f 0 = q := by simp [f,eta]
  have h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), f t ∈ (co origin).target :=
    (cf.eventually ((co origin).open_target.eventually_mem
      (by rw [hf]; exact (co origin).map_source (mem origin)))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,hn⟩ := (h.and self_mem_nhdsWithin).exists
  let p := (co origin).symm (f t)
  refine ⟨p,fun he => ?_⟩
  have e := (overlap (mem p) ((co origin).map_target ht)).2.2
  rw [show field p (co p p) = V p by rfl] at e
  rw [he,map_zero,(co origin).right_inv ht,seed_field ht] at e
  have hz := congrFun vanishes 1
  unfold V at hz
  rw [seed_field ((co origin).map_source (mem origin))] at hz
  change q 0 = 0 at hz
  have hj := congrFun e 1
  change 0 = q 0 + t at hj
  rw [hz,zero_add] at hj
  exact hn hj.symm

lemma cpt : CompactSpace M := by
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp compact_curve
  exact isCompact_iff_compactSpace.mp
    (isClosed_connectedComponent (x := seed)).isCompact

lemma conn : ConnectedSpace M := isConnected_iff_connectedSpace.mp
  (isConnected_connectedComponent (x := seed))

end Quintic


open Quintic
open scoped Manifold ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_230655.main := by
  refine ⟨M,3,inferInstance,charts,manifold,inferInstance,inferInstance,conn,cpt,?_,
    (fun p => V p), section_analytic,nonzero,origin,vanishes⟩
  exact ⟨coef,fun x z hz => (coef_ana x z hz).1,
    fun x p hp => (coef_ana x _ ((co x).map_source hp)).2.1,
    fun x y p hp => (overlap hp.1 hp.2).2.1⟩

