import OMAReductions.R_Erdos503_erdos_503_variants_R2_R1

/-!
# The planar upper bound in Erdős problem 503

Normalize a diameter to the unit interval. Apart from the endpoints, each point
lies on the perpendicular bisector or on one of two open circular arcs.
The arcs together contain at most two points. If either arc is occupied,
the diameter bound also limits the bisector to two points.
-/

-- Credit: @mrcoven94

open scoped EuclideanGeometry

namespace Diameter503

private abbrev Point := ℝ × ℝ

private def d (a b : Point) : ℝ :=
  (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2

private def Iso (u v w : ℝ) : Prop := u = v ∨ u = w ∨ v = w

private structure Frame (S : Finset Point) : Prop where
  left : (0, 0) ∈ S
  right : (1, 0) ∈ S
  bound : ∀ a ∈ S, ∀ b ∈ S, d a b ≤ 1
  iso : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, Iso (d a b) (d a c) (d b c)

private theorem distSq (a b : ℝ²) :
    dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

private theorem normalize {A : Set ℝ²} (h : A.IsIsosceles) (hf : A.Finite)
    (hn : 1 < A.ncard) : ∃ S, Frame S ∧ S.card = A.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card A hf] at hn ⊢
  let T := hf.toFinset
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hn
  obtain ⟨⟨p, q⟩, hpq, hmax⟩ := (T ×ˢ T).exists_max_image
    (fun r => dist r.1 r.2 ^ 2) ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩⟩
  obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
  let D := dist p q ^ 2
  have pos : 0 < D := lt_of_lt_of_le (pow_pos (dist_pos.mpr hab) 2)
    (hmax (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩))
  let f (r : ℝ²) : Point :=
    (((r 0 - p 0) * (q 0 - p 0) + (r 1 - p 1) * (q 1 - p 1)) / D,
     ((r 1 - p 1) * (q 0 - p 0) - (r 0 - p 0) * (q 1 - p 1)) / D)
  have scale (r s : ℝ²) : d (f r) (f s) = dist r s ^ 2 / D := by
    simp only [d, f, distSq r s]
    field_simp
    unfold D
    rw [distSq]
    ring
  have inj : Function.Injective f := by
    intro r s e
    have hz := scale r s
    rw [e, show d (f s) (f s) = 0 by simp [d]] at hz
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hz.symm).resolve_right pos.ne'))
  refine ⟨T.image f, ⟨?_, ?_, ?_, ?_⟩, Finset.card_image_of_injective _ inj⟩
  · exact Finset.mem_image.mpr ⟨p, hp, by simp [f]⟩
  · refine Finset.mem_image.mpr ⟨q, hq, Prod.ext ?_ ?_⟩
    · change _ / D = (1 : ℝ)
      rw [div_eq_iff pos.ne', one_mul]
      unfold D
      rw [distSq]
      ring
    · simp [f, mul_comm]
  · intro x hx y hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
    rw [scale, div_le_iff₀ pos, one_mul]
    exact hmax (r, s) (Finset.mem_product.mpr ⟨hr, hs⟩)
  · intro x hx y hy z hz
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    rw [scale, scale, scale]
    by_cases e : r = s
    · exact Or.inr (Or.inr (by rw [e]))
    by_cases g : s = t
    · exact Or.inl (by rw [g])
    by_cases k : r = t
    · exact Or.inr (Or.inl (by rw [k, dist_comm t s]))
    have hi := h.2 (hf.mem_toFinset.mp hr) (hf.mem_toFinset.mp hs) (hf.mem_toFinset.mp ht) e g k
    change IsIsosceles r s t at hi
    unfold IsIsosceles at hi
    rw [dist_comm t r] at hi
    rcases hi with he | he | he
    · exact Or.inr (Or.inl (by rw [he]))
    · exact Or.inr (Or.inr (by rw [he]))
    · exact Or.inl (by rw [he])

private def flip (a : Point) : Point := (1 - a.1, a.2)

private theorem flip_flip (a : Point) : flip (flip a) = a := by
  simp [flip]

private theorem flip_dist (a b : Point) : d (flip a) (flip b) = d a b := by
  simp only [flip, d]
  ring

private theorem reflect {S : Finset Point} (F : Frame S) : Frame (S.image flip) := by
  refine ⟨Finset.mem_image.mpr ⟨_, F.right, by simp [flip]⟩,
    Finset.mem_image.mpr ⟨_, F.left, by simp [flip]⟩, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    rw [flip_dist]
    exact F.bound _ ha _ hb
  · intro x hx y hy z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
    rw [flip_dist, flip_dist, flip_dist]
    exact F.iso _ ha _ hb _ hc

private structure Arc (a : Point) : Prop where
  lo : 1 / 2 < a.1
  hi : a.1 < 1
  circle : a.1 ^ 2 + a.2 ^ 2 = 1

private theorem Arc.large {a : Point} (h : Arc a) : (1 - a.1) ^ 2 < a.2 ^ 2 := by
  nlinarith [h.circle, mul_pos (show 0 < a.1 by linarith [h.lo]) (sub_pos.mpr h.hi)]

private theorem Arc.ne {a : Point} (h : Arc a) : a.2 ≠ 0 := by
  intro e
  have := h.large
  rw [e] at this
  nlinarith [sq_nonneg (1 - a.1)]

private theorem classify {S : Finset Point} (F : Frame S) {a : Point} (ha : a ∈ S)
    (h : 1 / 2 < a.1) (hne : a ≠ (1, 0)) : Arc a := by
  have hi := F.iso _ F.left _ F.right _ ha
  simp only [Iso, d] at hi
  have hc : a.1 ^ 2 + a.2 ^ 2 = 1 := by
    have hb := F.bound _ F.left _ ha
    simp only [d] at hb
    rcases hi with e | e | e <;> linarith
  refine ⟨h, ?_, hc⟩
  by_contra! ge
  have he : a.1 = 1 := by nlinarith [sq_nonneg a.2]
  exact hne (Prod.ext he (show a.2 = 0 by nlinarith))

-- Equal chords from a to the endpoint and to b determine the first coordinate of b.
private theorem chord {a b : Point} (ha : Arc a) (hb : Arc b)
    (e : d (1, 0) a = d a b) :
    b.1 = 2 * a.1 ^ 2 - 1 ∧ a.2 * b.2 = a.1 * (1 - b.1) := by
  simp only [d] at e
  have dot : a.2 * b.2 = a.1 * (1 - b.1) := by linarith [hb.circle]
  refine ⟨?_, dot⟩
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (sub_pos.mpr hb.hi).ne'
  rw [mul_zero]
  linear_combination -(1 - b.1 ^ 2) * ha.circle - a.2 ^ 2 * hb.circle +
    (a.2 * b.2 + a.1 * (1 - b.1)) * dot

private theorem onArc {S : Finset Point} (F : Frame S) {a b : Point}
    (ma : a ∈ S) (mb : b ∈ S) (ha : Arc a) (hb : Arc b) (lt : b.1 < a.1) :
    b.1 = 2 * a.1 ^ 2 - 1 ∧ a.2 * b.2 = a.1 * (1 - b.1) := by
  rcases F.iso _ F.right _ ma _ mb with e | e | e
  · simp only [d] at e
    linarith [ha.circle, hb.circle]
  · exact chord ha hb e
  · rw [show d a b = d b a by unfold d; ring] at e
    have := (chord hb ha e).1
    nlinarith [hb.lo, hb.hi]

private theorem arcBound {S T : Finset Point} (F : Frame S)
    (sub : T ⊆ S) (arc : ∀ a ∈ T, Arc a) : T.card ≤ 2 := by
  by_contra! big
  have nonempty := Finset.card_pos.mp (show 0 < T.card by omega)
  obtain ⟨a, ma, top⟩ := T.exists_max_image Prod.fst nonempty
  obtain ⟨b, mb, bot⟩ := T.exists_min_image Prod.fst nonempty
  have ha := arc a ma
  have hb := arc b mb
  apply big.not_ge
  rcases (top b mb).eq_or_lt with eq | lt
  · apply le_trans (b := ({a, (a.1, -a.2)} : Finset Point).card) _ Finset.card_le_two
    apply Finset.card_le_card
    intro c mc
    have ex := le_antisymm (top c mc) (eq ▸ bot c mc : a.1 ≤ c.1)
    have ey : c.2 ^ 2 = a.2 ^ 2 := by
      have hc := (arc c mc).circle
      rw [ex] at hc
      linarith [ha.circle]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp ey).imp (Prod.ext ex) (Prod.ext ex)
  · have ab := onArc F (sub ma) (sub mb) ha hb lt
    apply le_trans (b := ({a, b} : Finset Point).card) _ Finset.card_le_two
    apply Finset.card_le_card
    intro c mc
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases (top c mc).eq_or_lt with e | l
    · have cb := onArc F (sub mc) (sub mb) (arc c mc) hb (lt.trans_eq e.symm)
      left
      apply Prod.ext e
      apply mul_right_cancel₀ hb.ne
      rw [cb.2, e, ab.2]
    · have ac := onArc F (sub ma) (sub mc) ha (arc c mc) l
      have e := ac.1.trans ab.1.symm
      right
      apply Prod.ext e
      apply mul_left_cancel₀ ha.ne
      rw [ac.2, e, ab.2]

-- Points on different arcs must be reflections of one another.
private theorem across {S : Finset Point} (F : Frame S) {a b : Point}
    (ma : a ∈ S) (mb : b ∈ S) (ha : Arc a) (hb : Arc (flip b)) : a = flip b := by
  obtain ⟨al, au, ac⟩ := ha
  have blarge := hb.large
  obtain ⟨bl, bu, bc⟩ := hb
  simp only [flip] at bl bu bc blarge
  have close := F.bound _ ma _ mb
  have p := F.iso _ F.left _ ma _ mb
  have q := F.iso _ F.right _ ma _ mb
  simp only [Iso, d] at close p q
  have pos : 0 < a.2 * b.2 := by
    nlinarith [mul_pos (sub_pos.mpr au) (show 0 < b.1 by linarith)]
  have far : (1 - a.1) * b.1 < a.2 * b.2 := by
    have aa := (Arc.large (a := a) ⟨al, au, ac⟩)
    have bb : b.1 ^ 2 < b.2 ^ 2 := by linarith
    have sq := (mul_le_mul_of_nonneg_right aa.le (sq_nonneg b.1)).trans_lt
      (mul_lt_mul_of_pos_left bb ((sq_nonneg _).trans_lt aa))
    rw [← mul_pow, ← mul_pow] at sq
    exact lt_of_not_ge fun ge => sq.not_ge (pow_le_pow_left₀ pos.le ge 2)
  have ex : a.1 = 1 - b.1 := by
    rcases p with e | e | e <;> rcases q with g | g | g <;> linarith
  apply Prod.ext ex
  change a.2 = b.2
  rw [ex] at ac
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show a.2 ^ 2 = b.2 ^ 2 by linarith) with h | h
  · exact h
  · rw [h] at pos
    nlinarith

private theorem offBound {S T : Finset Point} (F : Frame S) (sub : T ⊆ S)
    (arcs : ∀ a ∈ T, Arc a ∨ Arc (flip a)) : T.card ≤ 2 := by
  by_cases r : ∃ a ∈ T, Arc a
  · obtain ⟨a, ma, ha⟩ := r
    by_cases l : ∃ b ∈ T, Arc (flip b)
    · obtain ⟨b, mb, hb⟩ := l
      have ab := across F (sub ma) (sub mb) ha hb
      apply le_trans (b := ({a, b} : Finset Point).card) _ Finset.card_le_two
      apply Finset.card_le_card
      intro c mc
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases arcs c mc with hc | hc
      · exact Or.inl ((across F (sub mc) (sub mb) hc hb).trans ab.symm)
      · exact Or.inr (Function.LeftInverse.injective flip_flip
          ((across F (sub ma) (sub mc) ha hc).symm.trans ab))
    · exact arcBound F sub fun c mc => (arcs c mc).resolve_right fun h => l ⟨c, mc, h⟩
  · rw [← Finset.card_image_of_injective T (Function.LeftInverse.injective flip_flip)]
    apply arcBound (reflect F) (Finset.image_subset_image sub)
    intro c mc
    obtain ⟨b, mb, rfl⟩ := Finset.mem_image.mp mc
    exact (arcs b mb).resolve_left fun h => r ⟨b, mb, h⟩

private theorem lineBound {S L : Finset Point} (F : Frame S) (sub : L ⊆ S)
    (line : ∀ c ∈ L, c.1 = 1 / 2) : L.card ≤ 3 := by
  by_contra! big
  have ne := Finset.card_pos.mp (show 0 < L.card by omega)
  obtain ⟨a, ma, bot⟩ := L.exists_min_image Prod.snd ne
  obtain ⟨b, mb, top⟩ := L.exists_max_image Prod.snd ne
  apply big.not_ge
  apply le_trans (b := ({a, b, (1 / 2, (a.2 + b.2) / 2)} : Finset Point).card) _
    Finset.card_le_three
  apply Finset.card_le_card
  intro c mc
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases (bot c mc).eq_or_lt with e | ac
  · exact Or.inl (Prod.ext ((line c mc).trans (line a ma).symm) e.symm)
  rcases (top c mc).eq_or_lt with e | cb
  · exact Or.inr (Or.inl (Prod.ext ((line c mc).trans (line b mb).symm) e))
  right
  right
  apply Prod.ext (line c mc)
  change c.2 = (a.2 + b.2) / 2
  have hi := F.iso _ (sub ma) _ (sub mc) _ (sub mb)
  simp only [d, line a ma, line b mb, line c mc, Iso, add_right_inj] at hi
  rcases hi with e | e | e <;> rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h | h <;> linarith

-- On the bisector, the two possible unit distances give heights of opposite signs.
private def Boundary (a : Point) (t : ℝ) : Prop :=
  (t ^ 2 = 3 / 4 ∧ 0 < a.2 * t) ∨
  (t ^ 2 - 2 * a.2 * t = a.1 - 1 / 4 ∧ a.2 * t < 0)

private theorem bisector {S : Finset Point} (F : Frame S) {a c : Point}
    (ma : a ∈ S) (ha : Arc a) (mc : c ∈ S) (lc : c.1 = 1 / 2) :
    2 * a.2 * c.2 = 1 - a.1 ∨ Boundary a c.2 := by
  have p := F.bound _ F.left _ mc
  have q := F.bound _ ma _ mc
  have hi := F.iso _ F.left _ ma _ mc
  simp only [Iso, d, lc] at p q hi
  rcases hi with e | e | e
  · exact Or.inr (Or.inl ⟨by linarith [ha.circle], by linarith [ha.circle, ha.hi]⟩)
  · right
    right
    have eq : c.2 ^ 2 - 2 * a.2 * c.2 = a.1 - 1 / 4 := by linarith
    refine ⟨eq, ?_⟩
    by_contra! ge
    have small : 2 * a.2 * c.2 ≤ 1 - a.1 := by linarith
    have hsq := pow_le_pow_left₀ (show 0 ≤ 2 * a.2 * c.2 by linarith) small 2
    have big : 1 < 4 * c.2 ^ 2 := by linarith [ha.lo]
    nlinarith only [hsq, ha.large, mul_le_mul_of_nonneg_left big.le (sq_nonneg a.2)]
  · left
    linarith [ha.circle]

-- A bisector point at unit distance from the endpoint and one at unit distance
-- from the arc point would be farther apart than the diameter.
private theorem separated {a : Point} (ha : Arc a) {t u : ℝ}
    (ht : t ^ 2 = 3 / 4) (pt : 0 < a.2 * t)
    (hu : u ^ 2 - 2 * a.2 * u = a.1 - 1 / 4) (nu : a.2 * u < 0) :
    1 < (t - u) ^ 2 := by
  have bigger : a.2 ^ 2 < t ^ 2 := by nlinarith [ha.circle, ha.lo]
  have h : t * u < a.2 * u := by
    rcases mul_pos_iff.mp pt with ⟨p, q⟩ | ⟨p, q⟩
    · exact mul_lt_mul_of_neg_right (show a.2 < t by nlinarith)
        (neg_of_mul_neg_right nu p.le)
    · exact mul_lt_mul_of_pos_right (show t < a.2 by nlinarith)
        (pos_of_mul_neg_right nu p.le)
  linarith [ha.lo]

private theorem boundaryUnique {a : Point} (ha : Arc a) {t u : ℝ}
    (ht : Boundary a t) (hu : Boundary a u) (dtu : (t - u) ^ 2 ≤ 1) : t = u := by
  rcases ht with ⟨et, pt⟩ | ⟨et, pt⟩ <;> rcases hu with ⟨eu, pu⟩ | ⟨eu, pu⟩
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (et.trans eu.symm) with h | h
    · exact h
    · rw [h] at pt
      linarith
  · exact False.elim ((separated ha et pt eu pu).not_ge dtu)
  · linarith [separated ha eu pu et pt]
  · have h : (t - u) * (t + u - 2 * a.2) = 0 := by linarith
    rcases mul_eq_zero.mp h with e | e
    · exact sub_eq_zero.mp e
    · nlinarith [congrArg (a.2 * ·) e]

private theorem lineWithArc {S L : Finset Point} (F : Frame S) (sub : L ⊆ S)
    (line : ∀ c ∈ L, c.1 = 1 / 2) {a : Point} (ma : a ∈ S) (ha : Arc a) : L.card ≤ 2 := by
  let P (c : Point) := 2 * a.2 * c.2 = 1 - a.1
  rw [← Finset.card_filter_add_card_filter_not (s := L) P]
  refine Nat.add_le_add (show _ ≤ 1 from ?_) (show _ ≤ 1 from ?_)
  · apply Finset.card_le_one.mpr
    intro c mc b mb
    obtain ⟨hc, ec⟩ := Finset.mem_filter.mp mc
    obtain ⟨hb, eb⟩ := Finset.mem_filter.mp mb
    exact Prod.ext ((line c hc).trans (line b hb).symm)
      (mul_left_cancel₀ (mul_ne_zero two_ne_zero ha.ne) (Eq.trans ec (Eq.symm eb)))
  · apply Finset.card_le_one.mpr
    intro c mc b mb
    obtain ⟨hc, ec⟩ := Finset.mem_filter.mp mc
    obtain ⟨hb, eb⟩ := Finset.mem_filter.mp mb
    apply Prod.ext ((line c hc).trans (line b hb).symm)
    apply boundaryUnique ha ((bisector F ma ha (sub hc) (line c hc)).resolve_left ec)
      ((bisector F ma ha (sub hb) (line b hb)).resolve_left eb)
    have h := F.bound _ (sub hc) _ (sub hb)
    simpa [d, line c hc, line b hb] using h

private theorem frameBound {S : Finset Point} (F : Frame S) : S.card ≤ 6 := by
  let T := (S.erase (0, 0)).erase (1, 0)
  let L := T.filter fun c => c.1 = 1 / 2
  let U := T.filter fun c => ¬ c.1 = 1 / 2
  have size : T.card = S.card - 1 - 1 := by
    have hr : (1, 0) ∈ S.erase (0, 0) := Finset.mem_erase.mpr ⟨by norm_num, F.right⟩
    unfold T
    rw [Finset.card_erase_of_mem hr, Finset.card_erase_of_mem F.left]
  have split : L.card + U.card = T.card :=
    Finset.card_filter_add_card_filter_not (fun c : Point => c.1 = 1 / 2)
  have sub : T ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have sl : L ⊆ S := (Finset.filter_subset _ _).trans sub
  have su : U ⊆ S := (Finset.filter_subset _ _).trans sub
  have line (c) (mc : c ∈ L) : c.1 = 1 / 2 := (Finset.mem_filter.mp mc).2
  have arcs (c) (mc : c ∈ U) : Arc c ∨ Arc (flip c) := by
    obtain ⟨mt, ne⟩ := Finset.mem_filter.mp mc
    obtain ⟨nr, rest⟩ := Finset.mem_erase.mp mt
    rcases lt_or_gt_of_ne ne with lt | gt
    · right
      apply classify (reflect F) (Finset.mem_image_of_mem flip (su mc))
      · change 1 / 2 < 1 - c.1
        linarith
      · intro e
        apply (Finset.mem_erase.mp rest).1
        rw [← flip_flip c, e]
        simp [flip]
    · exact Or.inl (classify F (su mc) gt nr)
  have ub := offBound F su arcs
  by_cases h : U.Nonempty
  · obtain ⟨a, ma⟩ := h
    have lb : L.card ≤ 2 := by
      rcases arcs a ma with ha | ha
      · exact lineWithArc F sl line (su ma) ha
      · apply lineWithArc (reflect F) _ line (Finset.mem_image_of_mem flip (su ma)) ha
        intro c mc
        exact Finset.mem_image.mpr ⟨c, sl mc, Prod.ext (by
          change 1 - c.1 = c.1
          rw [line c mc]
          norm_num) rfl⟩
    omega
  · have lb := lineBound F sl line
    have empty : U.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)
    omega

end Diameter503

theorem OMA.solution : OMA.R_Erdos503_erdos_503_variants_R2_R1.H2 := by
  rintro k ⟨A, h, rfl⟩
  rcases A.finite_or_infinite with hf | hi
  · by_contra! big
    obtain ⟨S, F, size⟩ := Diameter503.normalize h hf (by omega)
    exact big.not_ge (size ▸ Diameter503.frameBound F)
  · rw [hi.ncard]
    exact Nat.zero_le _
