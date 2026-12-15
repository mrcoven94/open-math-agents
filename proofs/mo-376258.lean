import OMAStatements.S_mo_376258

namespace Euler376
open WeierstrassCurve OMA.S_mo_376258
open Polynomial

section
variable {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

lemma quadLift (x : K) (a b : R)
    (h : x^2 + (algebraMap R K a * x + algebraMap R K b) = 0) :
    ∃ r : R, algebraMap R K r = x := by
  apply IsIntegrallyClosed.isIntegral_iff.mp
  refine ⟨X^2 + (C a * X + C b), monic_X_pow_add ?_, ?_⟩
  · compute_degree; norm_num
  · simpa only [eval₂_add, eval₂_pow, eval₂_mul, eval₂_X, eval₂_C, map_pow, map_mul] using h

lemma cancelUnit (v : Kˣ) (n : ℕ) (y z : K)
    (h : y = (↑v⁻¹ : K)^n * z) : (v : K)^n * y = z := by
  rw [h, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]

set_option maxHeartbeats 800000 in
/-- Subtracting the transformed eighth invariant from the sixth times r
gives a monic quartic. The second and sixth coefficients then give monic
quadratics for s and t. This works even in residue characteristics 2 and 3. -/
lemma liftRST (A B : WeierstrassCurve R) (D : VariableChange K)
    (h : B.map (algebraMap R K) = D • A.map (algebraMap R K))
    (u : R) (hu : algebraMap R K u = D.u) :
    ∃ r s t : R, algebraMap R K r = D.r ∧ algebraMap R K s = D.s ∧
      algebraMap R K t = D.t := by
  have h₆ := congrArg WeierstrassCurve.b₆ h
  have h₈ := congrArg WeierstrassCurve.b₈ h
  rw [variableChange_b₆, map_b₆, map_b₆, map_b₄, map_b₂] at h₆
  rw [variableChange_b₈, map_b₈, map_b₈, map_b₆, map_b₄, map_b₂] at h₈
  have e₆ := cancelUnit D.u 6 _ _ h₆
  have e₈ := cancelUnit D.u 8 _ _ h₈
  have hr : ∃ r : R, algebraMap R K r = D.r := by
    apply IsIntegrallyClosed.isIntegral_iff.mp
    refine ⟨X^4 + (C (-A.b₄) * X^2 + C (-2*A.b₆-u^6*B.b₆) * X +
      C (u^8*B.b₈-A.b₈)), monic_X_pow_add ?_, ?_⟩
    · compute_degree; norm_num
    · simp only [eval₂_add, eval₂_pow, eval₂_mul, eval₂_X, eval₂_C]
      simp only [map_pow, map_mul, map_neg, map_sub, map_ofNat, hu, e₆, e₈]
      ring
  obtain ⟨r, er⟩ := hr
  have h₂ := congrArg WeierstrassCurve.a₂ h
  have h₀ := congrArg WeierstrassCurve.a₆ h
  rw [variableChange_a₂, map_a₂, map_a₂, map_a₁] at h₂
  rw [variableChange_a₆, map_a₆, map_a₆, map_a₄, map_a₂, map_a₃, map_a₁] at h₀
  have hs := quadLift D.s A.a₁ (u^2*B.a₂-A.a₂-3*r) (by
    simp only [map_sub, map_mul, map_pow, map_ofNat, hu, er, cancelUnit D.u 2 _ _ h₂]
    ring)
  have ht := quadLift D.t (A.a₃+r*A.a₁)
    (u^6*B.a₆-A.a₆-r*A.a₄-r^2*A.a₂-r^3) (by
    simp only [map_add, map_sub, map_mul, map_pow, hu, er, cancelUnit D.u 6 _ _ h₀]
    ring)
  exact ⟨r, hs.choose, ht.choose, er, hs.choose_spec, ht.choose_spec⟩

end

section
variable {F : Type} [Field F]

def changeXY (D : VariableChange F) : F × F ≃ F × F where
  toFun z := (↑D.u ^ 2 * z.1 + D.r, ↑D.u ^ 3 * z.2 + ↑D.u ^ 2 * D.s * z.1 + D.t)
  invFun z := ((z.1-D.r) / ↑D.u ^ 2, (z.2 - D.s * (z.1 - D.r) - D.t) / ↑D.u ^ 3)
  left_inv := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> dsimp <;> field_simp <;> ring
  right_inv := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> dsimp <;> field_simp <;> ring

set_option maxHeartbeats 800000 in
lemma countChange (A : WeierstrassCurve F) (D : VariableChange F) :
    affineCount (D • A) = affineCount A := by
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (changeXY D) ?_
  rintro ⟨x,y⟩
  simp only [Affine.equation_iff', changeXY, Equiv.coe_fn_mk, variableChange_a₁,
    variableChange_a₂, variableChange_a₃, variableChange_a₄, variableChange_a₆,
    Units.val_inv_eq_inv_val]
  field_simp
  constructor <;> intro h <;> linear_combination h

lemma deltaChange (A : WeierstrassCurve F) (D : VariableChange F) :
    (D • A).Δ = 0 ↔ A.Δ = 0 := by
  simp [variableChange_Δ]

lemma countEquiv {G : Type} [Field G] (A : WeierstrassCurve F) (e : F ≃+* G) :
    affineCount (A.map e.toRingHom) = affineCount A := by
  symm
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (e.toEquiv.prodCongr e.toEquiv) ?_
  rintro ⟨x,y⟩
  simp only [Affine.equation_iff, Equiv.prodCongr_apply, RingEquiv.toEquiv_eq_coe,
    RingEquiv.coe_toEquiv, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  rw [← e.injective.eq_iff]
  simp only [map_add, map_mul, map_pow]
  rfl

end
end Euler376

namespace Euler376
open WeierstrassCurve

abbrev Cubic := WeierstrassCurve ℤ
abbrev Triple := ℕ × ℕ × ℕ

def shift (A : Cubic) (z : Triple) : Cubic :=
  VariableChange.mk 1 (z.1 : ℤ) (z.2.1 : ℤ) (z.2.2 : ℤ) • A

def passes (A : Cubic) (p : ℕ) (z : Triple) : Bool :=
  let T := shift A z
  decide ((p : ℤ)^1 ∣ T.a₁ ∧ (p : ℤ)^2 ∣ T.a₂ ∧ (p : ℤ)^3 ∣ T.a₃ ∧
    (p : ℤ)^4 ∣ T.a₄ ∧ (p : ℤ)^6 ∣ T.a₆)

def descend (A : Cubic) (p : ℕ) (z : Triple) : Cubic :=
  let T := shift A z
  ⟨T.a₁ / (p : ℤ)^1, T.a₂ / (p : ℤ)^2, T.a₃ / (p : ℤ)^3,
    T.a₄ / (p : ℤ)^4, T.a₆ / (p : ℤ)^6⟩

def triples (n : ℕ) : List Triple :=
  (List.range n).flatMap fun r => (List.range n).flatMap fun s =>
    (List.range n).map fun t => (r,s,t)

def findStep (A : Cubic) (p : ℕ) := (triples (p^6)).find? (passes A p)

def run (p : ℕ) (A : Cubic) : ℕ → Cubic
  | 0 => A
  | n+1 =>
    let B := run p A n
    match findStep B p with
    | none => B
    | some z => descend B p z

variable {p : ℕ} [hp : Fact p.Prime]

/-- Reduction modulo the sixth power preserves every divisibility test. -/
lemma forceStep (A : Cubic) (r s t : ℤ_[p])
    (h : let B := VariableChange.mk 1 r s t • A.map (Int.castRingHom ℤ_[p])
         (p : ℤ_[p])^1 ∣ B.a₁ ∧ (p : ℤ_[p])^2 ∣ B.a₂ ∧ (p : ℤ_[p])^3 ∣ B.a₃ ∧
         (p : ℤ_[p])^4 ∣ B.a₄ ∧ (p : ℤ_[p])^6 ∣ B.a₆) :
    findStep A p ≠ none := by
  let f := PadicInt.toZModPow (p := p) 6
  let z : Triple := ((f r).val, (f s).val, (f t).val)
  have mem : z ∈ triples (p^6) := by
    simp [z, triples, ZMod.val_lt]
  let B := VariableChange.mk 1 r s t • A.map (Int.castRingHom ℤ_[p])
  have eq : (shift A z).map (Int.castRingHom (ZMod (p^6))) = B.map f := by
    unfold shift B
    rw [← map_variableChange, ← map_variableChange, map_map]
    have ef : f.comp (Int.castRingHom ℤ_[p]) = Int.castRingHom (ZMod (p^6)) :=
      Subsingleton.elim _ _
    rw [ef]
    congr 1
    ext <;> simp [VariableChange.map, z]
  have aux (m : ℕ) (hm : m ≤ 6) (a : ℤ) (b : ℤ_[p]) (he : (a : ZMod (p^6)) = f b)
      (hb : (p : ℤ_[p])^m ∣ b) : (p : ℤ)^m ∣ a := by
    rw [← PadicInt.pow_p_dvd_int_iff]
    have hd : (p : ℤ_[p])^6 ∣ (a : ℤ_[p]) - b := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
        map_sub, map_intCast, sub_eq_zero]
      exact he
    exact (dvd_sub_left hb).mp ((pow_dvd_pow _ hm).trans hd)
  have ok : passes A p z = true := by
    unfold passes
    apply decide_eq_true
    obtain ⟨e₁,e₂,e₃,e₄,e₆⟩ := WeierstrassCurve.mk.inj eq
    exact ⟨aux 1 (by decide) _ _ e₁ h.1, aux 2 (by decide) _ _ e₂ h.2.1,
      aux 3 (by decide) _ _ e₃ h.2.2.1, aux 4 (by decide) _ _ e₄ h.2.2.2.1,
      aux 6 (by decide) _ _ e₆ h.2.2.2.2⟩
  intro hn
  have := List.find?_eq_none.mp hn z mem
  simp [ok] at this

noncomputable def scaleP (p : ℕ) [h : Fact p.Prime] : (Padic p)ˣ :=
  Units.mk0 p (by exact_mod_cast h.out.ne_zero)

noncomputable def stepChange (p : ℕ) [Fact p.Prime] (z : Triple) : VariableChange ℚ_[p] :=
  ⟨scaleP p, z.1, z.2.1, z.2.2⟩

lemma stepSpec (A : Cubic) (z : Triple) (h : passes A p z) :
    (descend A p z).map (Int.castRingHom ℚ_[p]) =
      stepChange p z • A.map (Int.castRingHom ℚ_[p]) ∧
    A.Δ = (p : ℤ)^12 * (descend A p z).Δ := by
  let g := Int.castRingHom ℚ_[p]
  have aux (m : ℕ) (a : ℤ) (ha : (p : ℤ)^m ∣ a) :
      g (a / (p : ℤ)^m) = (↑(scaleP p)⁻¹ : ℚ_[p])^m * g a := by
    conv_rhs => rw [← Int.mul_ediv_cancel' ha, map_mul, map_pow]
    rw [← mul_assoc, ← mul_pow, show g p = (scaleP p : ℚ_[p]) by simp [g, scaleP],
      Units.inv_mul, one_pow, one_mul]
  have he : (descend A p z).map g = stepChange p z • A.map g := by
    obtain ⟨h₁,h₂,h₃,h₄,h₆⟩ := of_decide_eq_true h
    ext <;> simp only [descend, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      aux _ _ h₁, aux _ _ h₂, aux _ _ h₃, aux _ _ h₄, aux _ _ h₆]
    all_goals
      simp [g, shift, stepChange, variableChange_def]
  refine ⟨he, ?_⟩
  have hd := congrArg WeierstrassCurve.Δ he
  rw [map_Δ, variableChange_Δ, map_Δ] at hd
  have hd' := congrArg (fun x => (↑(scaleP p) : ℚ_[p])^12 * x) hd
  change _ = (↑(scaleP p) : ℚ_[p])^12 * ((↑(scaleP p)⁻¹ : ℚ_[p])^12 * g A.Δ) at hd'
  rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul] at hd'
  apply (Int.cast_injective (α := ℚ_[p]))
  simpa [scaleP, g] using hd'.symm

end Euler376

namespace Euler376
open WeierstrassCurve OMA.S_mo_376258

lemma scaleIntegral {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (A : WeierstrassCurve R) (M : WeierstrassCurve K) [IsMinimal R M]
    (D : VariableChange K) (h : M = D • A.map (algebraMap R K)) (hd : M.Δ ≠ 0) :
    ∃ u : R, algebraMap R K u = D.u := by
  have h' : D⁻¹ • M = A.map (algebraMap R K) := by rw [h, inv_smul_smul]
  have hi : WeierstrassCurve.IsIntegral R (D⁻¹ • M) := ⟨A,h'⟩
  have hl : valuation_Δ_aux R (D⁻¹ • M) ≤ valuation_Δ_aux R ((1 : VariableChange K) • M) :=
    le_of_not_gt fun hgt => hgt.not_ge (IsMinimal.val_Δ_maximal.2 hi hgt.le)
  rw [one_smul] at hl
  let v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  have hle : v (D⁻¹ • M).Δ ≤ v M.Δ := by
    simpa only [valuation_Δ_aux_eq_of_isIntegral] using (show
      (valuation_Δ_aux R (D⁻¹ • M)).val ≤ (valuation_Δ_aux R M).val from hl)
  rw [variableChange_Δ, VariableChange.inv_def, inv_inv, map_mul, map_pow] at hle
  apply IsDiscreteValuationRing.exists_lift_of_le_one
  apply (pow_le_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0)).mp
  exact le_of_mul_le_mul_right (hle.trans_eq (one_mul _).symm)
    (lt_of_le_of_ne zero_le ((map_ne_zero v).mpr hd).symm)

variable {p : ℕ} [hp : Fact p.Prime]

lemma noStepUnit (A : Cubic) (B : WeierstrassCurve ℤ_[p])
    (D : VariableChange ℚ_[p]) (u r s t : ℤ_[p])
    (hu : algebraMap ℤ_[p] ℚ_[p] u = D.u)
    (hr : algebraMap ℤ_[p] ℚ_[p] r = D.r)
    (hs : algebraMap ℤ_[p] ℚ_[p] s = D.s)
    (ht : algebraMap ℤ_[p] ℚ_[p] t = D.t)
    (h : B.map (algebraMap ℤ_[p] ℚ_[p]) =
      D • (A.map (Int.castRingHom ℤ_[p])).map (algebraMap ℤ_[p] ℚ_[p]))
    (hn : findStep A p = none) : IsUnit u := by
  by_contra hnu
  have hu' : (p : ℤ_[p]) ∣ u := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p]
    exact hnu
  let g := algebraMap ℤ_[p] ℚ_[p]
  let E := VariableChange.mk 1 r s t
  let T := E • A.map (Int.castRingHom ℤ_[p])
  have he : T.map g = VariableChange.mk D.u⁻¹ 0 0 0 • B.map g := by
    unfold T
    rw [← map_variableChange, show B.map g = _ from h, ← mul_smul]
    congr 1
    ext <;> simp [E, VariableChange.map, VariableChange.mul_def, g, hr, hs, ht]
  have aux (a b : ℤ_[p]) (n : ℕ) (e : g a = (D.u : ℚ_[p])^n * g b) :
      (p : ℤ_[p])^n ∣ a := by
    refine (pow_dvd_pow_of_dvd hu' n).trans ⟨b, ?_⟩
    apply IsFractionRing.injective ℤ_[p] ℚ_[p]
    rw [map_mul, map_pow, hu]
    exact e
  apply forceStep A r s t _ hn
  change (p : ℤ_[p])^1 ∣ T.a₁ ∧ (p : ℤ_[p])^2 ∣ T.a₂ ∧ (p : ℤ_[p])^3 ∣ T.a₃ ∧
         (p : ℤ_[p])^4 ∣ T.a₄ ∧ (p : ℤ_[p])^6 ∣ T.a₆
  refine ⟨aux _ B.a₁ 1 ?_, aux _ B.a₂ 2 ?_, aux _ B.a₃ 3 ?_, aux _ B.a₄ 4 ?_, aux _ B.a₆ 6 ?_⟩
  all_goals
    first | rw [← map_a₁, he] | rw [← map_a₂, he] | rw [← map_a₃, he] |
      rw [← map_a₄, he] | rw [← map_a₆, he]
    simp [variableChange_def]

lemma identify (A : Cubic) (M : WeierstrassCurve ℚ_[p]) [IsMinimal ℤ_[p] M]
    (D : VariableChange ℚ_[p]) (h : M = D • A.map (Int.castRingHom ℚ_[p])) (hd : M.Δ ≠ 0)
    (hn : findStep A p = none) :
    affineCount (M.reduction ℤ_[p]) = affineCount (A.map (Int.castRingHom (ZMod p))) ∧
    ((M.reduction ℤ_[p]).Δ = 0 ↔ (A.map (Int.castRingHom (ZMod p))).Δ = 0) := by
  let g := algebraMap ℤ_[p] ℚ_[p]
  let X := A.map (Int.castRingHom ℤ_[p])
  let B := integralModel ℤ_[p] M
  have hx : M = D • X.map g := by
    unfold X
    rw [map_map, Subsingleton.elim (g.comp _) (Int.castRingHom ℚ_[p])]
    exact h
  have hb : B.map g = D • X.map g := (baseChange_integralModel_eq ℤ_[p] M).trans hx
  obtain ⟨u,hu⟩ := scaleIntegral X M D hx hd
  obtain ⟨r,s,t,hr,hs,ht⟩ := liftRST X B D hb u hu
  have hunit := noStepUnit A B D u r s t hu hr hs ht hb hn
  let E := VariableChange.mk hunit.unit r s t
  have he : E.map g = D := by
    ext <;> simp [E, VariableChange.map, g, hu, hr, hs, ht]
  have heq : B = E • X := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective ℤ_[p] ℚ_[p])
    change B.map g = (E • X).map g
    rw [← map_variableChange]
    exact hb.trans (congrArg (fun c => c • X.map g) he.symm)
  let e := PadicInt.residueField (p := p)
  let f := IsLocalRing.residue ℤ_[p]
  have hm : (X.map f).map e.toRingHom = A.map (Int.castRingHom (ZMod p)) := by
    unfold X
    rw [map_map, map_map]
    exact congrArg A.map (Subsingleton.elim _ _)
  change affineCount (B.map f) = _ ∧ ((B.map f).Δ = 0 ↔ _)
  rw [heq, ← map_variableChange, countChange, deltaChange, ← hm, countEquiv, map_Δ]
  simp

end Euler376

namespace Euler376
open WeierstrassCurve OMA.S_mo_376258

def common (W : WeierstrassCurve ℚ) : ℕ :=
  W.a₁.den * W.a₂.den * W.a₃.den * W.a₄.den * W.a₆.den

def scaled (q : ℚ) (n d : ℕ) : ℤ := q.num * (↑(d / q.den) : ℤ) * (d : ℤ)^n

def clearDen (W : WeierstrassCurve ℚ) : Cubic :=
  let d := common W
  ⟨scaled W.a₁ 0 d, scaled W.a₂ 1 d, scaled W.a₃ 2 d, scaled W.a₄ 3 d, scaled W.a₆ 5 d⟩

lemma common_pos (W : WeierstrassCurve ℚ) : 0 < common W := by
  unfold common
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos W.a₁.den_pos W.a₂.den_pos)
    W.a₃.den_pos) W.a₄.den_pos) W.a₆.den_pos

lemma scaled_spec (q : ℚ) (n d : ℕ) (hd : q.den ∣ d) :
    (scaled q n d : ℚ) = (d : ℚ)^(n+1) * q := by
  have he : (d : ℚ) = (q.den : ℚ) * ↑(d / q.den) := by exact_mod_cast (Nat.mul_div_cancel' hd).symm
  simp only [scaled, Int.cast_mul, Int.cast_pow, Int.cast_natCast, pow_succ]
  conv_rhs => rhs; rw [← Rat.num_div_den q]
  rw [he]
  have : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  field_simp

lemma clear_spec (W : WeierstrassCurve ℚ) :
    ∃ E : VariableChange ℚ, (clearDen W).map (Int.castRingHom ℚ) = E • W := by
  let d := common W
  let u := Units.mk0 (d : ℚ) (by exact_mod_cast (common_pos W).ne')
  refine ⟨⟨u⁻¹,0,0,0⟩, ?_⟩
  have a : W.a₁.den ∣ d := by unfold d common; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _
  have b : W.a₂.den ∣ d := by unfold d common; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
  have c : W.a₃.den ∣ d := by unfold d common; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have e : W.a₄.den ∣ d := by unfold d common; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have f : W.a₆.den ∣ d := dvd_mul_left _ _
  ext <;> simp [clearDen, variableChange_def, u]
  · simpa using scaled_spec _ 0 _ a
  · exact scaled_spec _ 1 _ b
  · exact scaled_spec _ 2 _ c
  · exact scaled_spec _ 3 _ e
  · exact scaled_spec _ 5 _ f

def nextModel (p : ℕ) (A : Cubic) : Cubic :=
  match findStep A p with
  | none => A
  | some z => descend A p z

lemma run_succ (p : ℕ) (A : Cubic) (n : ℕ) :
    run p A (n+1) = run p (nextModel p A) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change nextModel p (run p A (n+1)) = nextModel p (run p (nextModel p A) n)
    rw [ih]

variable {p : ℕ} [hp : Fact p.Prime]

/-- Every successful step reduces the absolute discriminant strictly. -/
lemma run_end (n : ℕ) (A : Cubic) (hA : A.Δ ≠ 0) (h : A.Δ.natAbs ≤ n) :
    findStep (run p A n) p = none ∧
    ∃ E : VariableChange ℚ_[p], (run p A n).map (Int.castRingHom ℚ_[p]) =
      E • A.map (Int.castRingHom ℚ_[p]) := by
  induction n generalizing A with
  | zero => omega
  | succ n ih =>
    rw [run_succ]
    cases e : findStep A p with
    | none =>
      have eq : ∀ k, run p A k = A := by
        intro k
        induction k with
        | zero => rfl
        | succ k hk => rw [run, hk, e]
      rw [show nextModel p A = A by simp [nextModel, e], eq]
      exact ⟨e, 1, (one_smul _ _).symm⟩
    | some z =>
      have ok : passes A p z := List.find?_some e
      obtain ⟨he,hd⟩ := stepSpec A z ok
      have hn : (descend A p z).Δ ≠ 0 := fun hz => hA (by rw [hd,hz,mul_zero])
      have lt : (descend A p z).Δ.natAbs < A.Δ.natAbs := by
        rw [hd, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hn)
          (one_lt_pow₀ hp.out.one_lt (by decide))
      obtain ⟨hf,E,hE⟩ := ih (descend A p z) hn (by omega)
      rw [show nextModel p A = descend A p z by simp [nextModel,e]]
      refine ⟨hf, E * stepChange p z, ?_⟩
      rw [hE, he, mul_smul]

def model (W : WeierstrassCurve ℚ) (p : ℕ) : Cubic :=
  run p (clearDen W) (clearDen W).Δ.natAbs

lemma model_spec (W : WeierstrassCurve ℚ) (h : W.Δ ≠ 0) :
    affineCount (reductionAt W p) = affineCount ((model W p).map (Int.castRingHom (ZMod p))) ∧
    ((reductionAt W p).Δ = 0 ↔ ((model W p).map (Int.castRingHom (ZMod p))).Δ = 0) := by
  obtain ⟨E,he⟩ := clear_spec W
  have ha : (clearDen W).Δ ≠ 0 := by
    intro hz
    apply h
    rw [← deltaChange W E, ← he, map_Δ, hz, map_zero]
  obtain ⟨hf,D,hd⟩ := run_end (p := p) _ (clearDen W) ha le_rfl
  let g := algebraMap ℚ ℚ_[p]
  let V := W.map g
  let C := (V.exists_isMinimal ℤ_[p]).choose
  have hc : (V.minimal ℤ_[p]).Δ ≠ 0 := by
    change (C • V).Δ ≠ 0
    rw [ne_eq, deltaChange, show V = W.map g from rfl, map_Δ]
    exact (map_ne_zero g).mpr h
  apply identify (model W p) (V.minimal ℤ_[p]) (C * (D * E.map g)⁻¹) _ hc hf
  have he' := congrArg (fun A : WeierstrassCurve ℚ => A.map g) he
  change ((clearDen W).map (Int.castRingHom ℚ)).map g = (E • W).map g at he'
  rw [map_map, ← map_variableChange, Subsingleton.elim (g.comp _) (Int.castRingHom ℚ_[p])] at he'
  unfold model
  rw [hd, he', ← mul_smul D, mul_smul C, inv_smul_smul]
  rfl

end Euler376

namespace Euler376
open WeierstrassCurve OMA.S_mo_376258

def residual (A : Cubic) (x y : ℤ) : ℤ :=
  y^2 + A.a₁*x*y + A.a₃*y - (x^3 + A.a₂*x^2 + A.a₄*x + A.a₆)

def points (A : Cubic) (p : ℕ) : ℕ :=
  ∑ x ∈ Finset.range p, ∑ y ∈ Finset.range p,
    if (p : ℤ) ∣ residual A x y then 1 else 0

def tr (W : WeierstrassCurve ℚ) (p : ℕ) : ℤ := (p : ℤ) - points (model W p) p

def corr (W : WeierstrassCurve ℚ) (p : ℕ) : ℤ :=
  if (p : ℤ) ∣ (model W p).Δ then 0 else p

lemma points_spec (A : Cubic) (p : ℕ) [Fact p.Prime] :
    points A p = affineCount (A.map (Int.castRingHom (ZMod p))) := by
  classical
  let e : Fin p ≃ ZMod p :=
    ⟨fun x => x.val, fun z => ⟨z.val, ZMod.val_lt z⟩,
      fun x => Fin.ext (ZMod.val_natCast_of_lt x.isLt), fun z => ZMod.natCast_zmod_val z⟩
  unfold affineCount points
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_ones,
    Finset.sum_filter, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_equiv e _ _ fun x => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_equiv e _ _ fun y => ?_
  simp [← ZMod.intCast_zmod_eq_zero_iff_dvd, residual, Affine.equation_iff', e]

lemma local_spec (W : WeierstrassCurve ℚ) (h : W.Δ ≠ 0) (p : ℕ) [Fact p.Prime] :
    tr W p = traceAt W p ∧ corr W p = localCorrection W p := by
  obtain ⟨hc,hd⟩ := model_spec (p := p) W h
  constructor
  · rw [tr, traceAt, hc, points_spec]
  · unfold corr localCorrection
    simp only [hd, map_Δ, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]

def pairRec (t b : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1,t)
  | n+1 =>
    let v := pairRec t b n
    (v.2,t*v.2-b*v.1)

def localC (W : WeierstrassCurve ℚ) (p k : ℕ) : ℤ :=
  (pairRec (tr W p) (corr W p) k).1

def computeA (x : Input) : ℤ :=
  if x.2 = 0 then 0 else
    ∏ p ∈ x.2.primeFactors, localC x.1 p (x.2.factorization p)

lemma zero (W : WeierstrassCurve ℚ) : computeA (W,0) = 0 := rfl

lemma one (W : WeierstrassCurve ℚ) : computeA (W,1) = 1 := by simp [computeA]

lemma coprime (W : WeierstrassCurve ℚ) (m n : ℕ) (h : m.Coprime n) :
    computeA (W,m*n) = computeA (W,m)*computeA (W,n) := by
  by_cases hm : m = 0
  · simp [hm, zero]
  by_cases hn : n = 0
  · simp [hn, zero]
  simp only [computeA, if_neg hm, if_neg hn, if_neg (mul_ne_zero hm hn),
    Nat.primeFactors_mul hm hn, Finset.prod_union h.disjoint_primeFactors,
    Nat.factorization_mul hm hn, Finsupp.add_apply]
  congr 1
  · refine Finset.prod_congr rfl fun q hq => ?_
    have hz : q ∉ n.factorization.support := by
      rw [Nat.support_factorization]
      exact Finset.disjoint_left.mp h.disjoint_primeFactors hq
    rw [Finsupp.notMem_support_iff.mp hz, add_zero]
  · refine Finset.prod_congr rfl fun q hq => ?_
    have hz : q ∉ m.factorization.support := by
      rw [Nat.support_factorization]
      exact Finset.disjoint_left.mp h.disjoint_primeFactors.symm hq
    rw [Finsupp.notMem_support_iff.mp hz, zero_add]

lemma power (W : WeierstrassCurve ℚ) (p k : ℕ) [hp : Fact p.Prime] :
    computeA (W,p^k) = localC W p k := by
  by_cases hk : k = 0
  · rw [hk,pow_zero,one]
    rfl
  simp [computeA, hp.out.ne_zero, Nat.primeFactors_prime_pow hk hp.out,
    hp.out.factorization_pow]

lemma arithmetic (W : WeierstrassCurve ℚ) (h : W.Δ ≠ 0) :
    computeA (W, 0) = 0 ∧ computeA (W, 1) = 1 ∧
    (∀ m n : ℕ, m.Coprime n → computeA (W, m * n) = computeA (W, m) * computeA (W, n)) ∧
    ∀ (p : ℕ) [Fact p.Prime],
      computeA (W, p) = traceAt W p ∧
      ∀ k : ℕ, computeA (W, p ^ (k + 2)) =
        traceAt W p * computeA (W, p ^ (k + 1)) - localCorrection W p * computeA (W, p ^ k) := by
  refine ⟨zero W, one W, coprime W, ?_⟩
  intro p hp
  obtain ⟨ht,hb⟩ := local_spec W h p
  constructor
  · have e := power W p 1
    rw [pow_one] at e
    exact e.trans ht
  · intro k
    rw [power, power, power, ← ht, ← hb]
    rfl

end Euler376

namespace Euler376.PR
open Primrec
open OMA.S_mo_376258

lemma splitInt : Primrec Equiv.intEquivNatSumNat := by
  apply Primrec.encode_iff.mp
  exact Primrec.encode.of_eq (by intro z; cases z <;> rfl)

lemma natInt : Primrec (fun n : ℕ => (n : ℤ)) := by
  apply Primrec.encode_iff.mp
  exact nat_double.of_eq (fun _ => rfl)

lemma negInt : Primrec Int.negSucc := by
  apply Primrec.encode_iff.mp
  exact nat_double_succ.of_eq (fun _ => rfl)

lemma positive : Primrec Int.toNat := by
  have a : Primrec₂ (fun (_ : ℤ) (n : ℕ) => n) := Primrec₂.mk snd
  have b : Primrec₂ (fun (_ : ℤ) (_ : ℕ) => 0 : ℤ → ℕ → ℕ) := Primrec₂.mk (const 0)
  exact (sumCasesOn splitInt a b).of_eq (by intro z; cases z <;> rfl)

lemma negative : Primrec (fun z : ℤ => (-z).toNat) := by
  have a : Primrec₂ (fun (_ : ℤ) (_ : ℕ) => 0 : ℤ → ℕ → ℕ) := Primrec₂.mk (const 0)
  have b : Primrec₂ (fun (_ : ℤ) (n : ℕ) => n.succ) := Primrec₂.mk (succ.comp snd)
  exact (sumCasesOn splitInt a b).of_eq (by intro z; cases z with
    | ofNat n => change 0 = (-(n : ℤ)).toNat; omega
    | negSucc n => rfl)

lemma abs : Primrec Int.natAbs :=
  (nat_add.comp positive negative).of_eq fun z => by omega

lemma diff : Primrec₂ (fun m n : ℕ => (m : ℤ) - n) := by
  apply Primrec₂.mk
  refine (Primrec.ite (nat_le.comp snd fst) (natInt.comp (nat_sub.comp fst snd))
    (negInt.comp (nat_sub.comp (nat_sub.comp snd fst) (const 1)))).of_eq ?_
  rintro ⟨m,n⟩
  dsimp
  split <;> omega

lemma za : Primrec₂ (fun a b : ℤ => a + b) := by
  apply Primrec₂.mk
  refine (diff.comp (nat_add.comp (positive.comp fst) (positive.comp snd))
    (nat_add.comp (negative.comp fst) (negative.comp snd))).of_eq ?_
  rintro ⟨m,n⟩
  dsimp
  omega

lemma zs : Primrec₂ (fun a b : ℤ => a - b) := by
  apply Primrec₂.mk
  refine (diff.comp (nat_add.comp (positive.comp fst) (negative.comp snd))
    (nat_add.comp (negative.comp fst) (positive.comp snd))).of_eq ?_
  rintro ⟨m,n⟩
  dsimp
  omega

lemma zm : Primrec₂ (fun a b : ℤ => a * b) := by
  apply Primrec₂.mk
  refine (diff.comp
    (nat_add.comp (nat_mul.comp (positive.comp fst) (positive.comp snd))
      (nat_mul.comp (negative.comp fst) (negative.comp snd)))
    (nat_add.comp (nat_mul.comp (positive.comp fst) (negative.comp snd))
      (nat_mul.comp (negative.comp fst) (positive.comp snd)))).of_eq ?_
  rintro ⟨m,n⟩
  dsimp
  have aux (z : ℤ) : (z.toNat : ℤ) - (-z).toNat = z := by omega
  linear_combination ((n.toNat : ℤ) - (-n).toNat) * aux m + m * aux n

lemma zd : Primrec₂ (fun a : ℤ => fun b : ℕ => a / (b : ℤ)) := by
  apply Primrec₂.mk
  refine (Primrec.ite (Primrec.eq.comp snd (const 0)) (const 0)
    (Primrec.ite (Primrec.eq.comp (negative.comp fst) (const 0))
      (natInt.comp (nat_div.comp (positive.comp fst) snd))
      (negInt.comp (nat_div.comp (nat_sub.comp (negative.comp fst) (const 1)) snd)))).of_eq ?_
  rintro ⟨m, _|n⟩
  · simp
  cases m with
  | ofNat a => simp [Int.natCast_ediv]
  | negSucc a =>
    dsimp
    rfl

lemma ndvd : PrimrecRel (fun a b : ℕ => a ∣ b) := by
  unfold PrimrecRel
  exact (Primrec.eq.comp (nat_mod.comp snd fst) (const 0)).of_eq fun _ => Nat.dvd_iff_mod_eq_zero.symm

lemma zdvd : PrimrecRel (fun a b : ℤ => a ∣ b) := by
  unfold PrimrecRel
  exact (ndvd.comp (abs.comp fst) (abs.comp snd)).of_eq fun _ => Int.natAbs_dvd_natAbs

lemma powPR {M : Type} [Primcodable M] [Monoid M] (mul : Primrec₂ (fun a b : M => a * b)) :
    Primrec₂ (fun a : M => fun b : ℕ => a^b) := by
  have step : Primrec₂ (fun a : M × ℕ => fun b : M => b * a.1) :=
    Primrec₂.mk (mul.comp snd (fst.comp fst))
  apply Primrec₂.mk
  refine (nat_iterate snd (const 1) step).of_eq ?_
  rintro ⟨x,n⟩
  dsimp
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ]

lemma zp : Primrec₂ (fun a : ℤ => fun b : ℕ => a^b) := powPR zm
lemma np : Primrec₂ (fun a : ℕ => fun b : ℕ => a^b) := powPR nat_mul

lemma sign : PrimrecPred (fun z : ℤ => z < 0) :=
  (nat_lt.comp (const 0) negative).of_eq (fun _ => by omega)

end Euler376.PR

namespace Euler376.Machine
open Turing PartrecToTM2 ToPartrec StateTransition Relation
open TM2.Stmt

/- The extra stack holds the external Boolean list. The other four stacks
and the local state are those of the partial recursive function evaluator.
Three labels handle initialization, input and output. The remaining labels
belong to the finite support of the particular evaluator program. -/

abbrev Keys := Option K'
abbrev Alphabet : Keys → Type
  | none => Bool
  | some _ => Γ'

abbrev State := Option Γ'
abbrev Labels (c : Code) := Option (Option (Option ↥(codeSupp c .halt)))
abbrev Instr (c : Code) := TM2.Stmt Alphabet (Labels c) State
abbrev Conf (c : Code) := TM2.Cfg Alphabet (Labels c) State

noncomputable def index (c : Code) (l : Λ') : Labels c := by
  classical
  exact if h : l ∈ codeSupp c .halt then some (some (some ⟨l,h⟩)) else none

def bank (xs : List Bool) (s : K' → List Γ') : ∀ k, List (Alphabet k)
  | none => xs
  | some k => s k

lemma upd (xs : List Bool) (s : K' → List Γ') (k : K') (a : List Γ') :
    Function.update (bank xs s) (some k) a = bank xs (Function.update s k a) := by
  funext i
  cases i with
  | none => rfl
  | some i =>
    by_cases e : i = k
    · subst i
      rw [Function.update_self]
      exact (Function.update_self k a s).symm
    · rw [Function.update_of_ne (by simpa using e : some i ≠ some k)]
      exact (Function.update_of_ne e a s).symm

lemma updIO (xs ys : List Bool) (s : K' → List Γ') :
    Function.update (bank xs s) none ys = bank ys s := by
  funext i
  cases i <;> rfl

noncomputable def liftStmt (c : Code) : Stmt' → Instr c
  | .push k f q => .push (some k) f (liftStmt c q)
  | .peek k f q => .peek (some k) f (liftStmt c q)
  | .pop k f q => .pop (some k) f (liftStmt c q)
  | .load f q => .load f (liftStmt c q)
  | .branch f q r => .branch f (liftStmt c q) (liftStmt c r)
  | .goto f => .goto (fun v => index c (f v))
  | .halt => .goto (fun _ => some none)

noncomputable def liftCfg (c : Code) (a : Cfg') : Conf c :=
  ⟨some (a.l.elim (some none) (index c)), a.var, bank [] a.stk⟩

lemma liftSpec (c : Code) (q : Stmt') (v : State) (s : K' → List Γ') :
    TM2.stepAux (liftStmt c q) v (bank [] s) = liftCfg c (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | branch f q r hq hr =>
    rw [liftStmt, TM2.stepAux, TM2.stepAux]
    cases f v
    · exact hr v s
    · exact hq v s
  | goto | halt => rfl
  | load f q ih => exact ih _ _
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    rw [liftStmt, TM2.stepAux, upd]
    exact ih _ _
  | push k f q ih =>
    rw [liftStmt, TM2.stepAux, upd]
    exact ih _ _

noncomputable def program (c : Code) : Labels c → Instr c
  | none => push (some .main) (fun _ => Γ'.cons)
      (push (some .main) (fun _ => Γ'.bit1) (goto fun _ => some (some none)))
  | some (some none) => pop none (fun _ b => b.map fun x => if (x : Bool) then Γ'.bit1 else Γ'.bit0)
      (branch Option.isSome
        (push (some .main) (fun x => x.getD Γ'.bit0) (goto fun _ => some (some none)))
        (goto fun _ => index c (trNormal c .halt)))
  | some none => pop (some .main) (fun _ x => x)
      (peek (some .main) (fun v x => if (x : Option Γ') = some Γ'.cons then none else v)
        (branch Option.isSome
          (push none (fun v => decide (v = some Γ'.bit1)) (goto fun _ => some none))
          (pop (some .main) (fun _ _ => none) .halt)))
  | some (some (some l)) => liftStmt c (PartrecToTM2.tr l.val)

lemma simulate (c : Code) (v w : List ℕ) (h : w ∈ c.eval v) :
    Reaches (TM2.step (program c)) (liftCfg c (PartrecToTM2.init c v))
      (liftCfg c (PartrecToTM2.halt w)) := by
  have hmem : PartrecToTM2.halt w ∈ StateTransition.eval (TM2.step PartrecToTM2.tr)
      (PartrecToTM2.init c v) := by
    rw [PartrecToTM2.tr_eval]
    exact (Part.mem_map_iff _).mpr ⟨w,h,rfl⟩
  have ht := (mem_eval.mp hmem).1
  let _ : Inhabited Λ' := ⟨trNormal c .halt⟩
  have hs := tr_supports c Cont'.halt
  suffices ∀ b, Reaches (TM2.step PartrecToTM2.tr) (PartrecToTM2.init c v) b →
      b.l ∈ Finset.insertNone (codeSupp c .halt) ∧
      Reaches (TM2.step (program c)) (liftCfg c (PartrecToTM2.init c v)) (liftCfg c b) from
    (this _ ht).2
  intro b hb
  induction hb with
  | refl => exact ⟨Finset.some_mem_insertNone.mpr hs.1, .refl⟩
  | @tail a b _ e ih =>
    refine ⟨TM2.step_supports PartrecToTM2.tr hs e ih.1, ih.2.tail ?_⟩
    rcases a with ⟨_|l,x,s⟩
    · cases e
    have hl : l ∈ codeSupp c .halt := Finset.some_mem_insertNone.mp ih.1
    change some (TM2.stepAux (PartrecToTM2.tr l) x s) = some b at e
    cases Option.some.inj e
    change TM2.step (program c) (liftCfg c ⟨some l,x,s⟩) = _
    simp only [liftCfg, Option.elim, index, dif_pos hl, TM2.step, program]
    exact congrArg some (liftSpec c _ _ _)

end Euler376.Machine

namespace Euler376.Machine
open Turing PartrecToTM2 ToPartrec StateTransition Relation

def digit (b : Bool) : Γ' := if b then .bit1 else .bit0

def bits (l : List Bool) : List Γ' := l.map digit ++ [Γ'.bit1, Γ'.cons]

def unpacked : List Bool → PosNum
  | [] => .one
  | b :: l => if b then (unpacked l).bit1 else (unpacked l).bit0

def pack (l : List Bool) : ℕ := ↑(unpacked l.reverse)

lemma bits_eq (l : List Bool) : trList [pack l] = bits l.reverse := by
  have he (xs : List Bool) : trPosNum (unpacked xs) = xs.map digit ++ [Γ'.bit1] := by
    induction xs with
    | nil => rfl
    | cons b t ih => cases b <;> simp [unpacked, trPosNum, ih, digit]
  have eq : (↑(pack l) : Num) = Num.pos (unpacked l.reverse) :=
    PosNum.of_to_nat _
  simp [trNat, eq, trNum, he, bits]

lemma pack_injective : Function.Injective pack := by
  intro a b h
  have he := congrArg (fun n => trList [n]) h
  simp only [bits_eq, bits, List.append_cancel_right_eq] at he
  have hi : Function.Injective digit := by decide
  exact List.reverse_injective (List.map_injective_iff.mpr hi he)

def ioStk (xs : List Bool) (ys : List Γ') := bank xs (K'.elim ys [] [] [])

lemma updMain (xs : List Bool) (ys zs : List Γ') :
    Function.update (ioStk xs ys) (some K'.main) zs = ioStk xs zs := by
  unfold ioStk
  rw [upd, K'.elim_update_main]

lemma updBool (xs ys : List Bool) (zs : List Γ') :
    Function.update (ioStk xs zs) none ys = ioStk ys zs := updIO _ _ _

lemma loadBits (c : Code) (xs : List Bool) (ys : List Γ') (v : State) :
    Reaches (TM2.step (program c)) ⟨some (some (some none)),v,ioStk xs ys⟩
      ⟨some (index c (trNormal c .halt)),none,ioStk [] (xs.reverse.map digit ++ ys)⟩ := by
  induction xs generalizing v ys with
  | nil =>
    apply ReflTransGen.single
    simp only [Option.mem_def, TM2.step, program, TM2.stepAux, updBool]
    rfl
  | cons b xs ih =>
    rw [List.reverse_cons, List.map_append, List.append_assoc, List.map_singleton,
      List.singleton_append]
    refine ReflTransGen.head ?_ (ih (digit b :: ys) (some (digit b)))
    change TM2.step (program c) _ = _
    simp only [TM2.step, program, TM2.stepAux, updBool, updMain]
    cases b <;> rfl

lemma emitBits (c : Code) (xs ys : List Bool) (v : State) :
    Reaches (TM2.step (program c)) ⟨some (some none),v,ioStk ys (bits xs)⟩
      ⟨none,none,ioStk (xs.reverse ++ ys) []⟩ := by
  induction xs generalizing v ys with
  | nil =>
    apply ReflTransGen.single
    simp only [Option.mem_def, TM2.step, program, TM2.stepAux, updMain]
    rfl
  | cons b xs ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine ReflTransGen.head ?_ (ih (b :: ys) (some (digit b)))
    change TM2.step (program c) _ = _
    simp only [TM2.step, program, TM2.stepAux, updMain, updBool]
    cases b <;> cases xs with
    | nil => rfl
    | cons a xs => cases a <;> rfl

abbrev keysFinite : Fintype K' :=
  ⟨{.main,.rev,.aux,.stack}, by intro k; cases k <;> simp⟩

noncomputable abbrev machine (c : Code) : FinTM2 :=
  letI := keysFinite
  { K := Keys
    k₀ := none
    k₁ := none
    Γ := Alphabet
    Λ := Labels c
    main := none
    σ := State
    initialState := none
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := program c }

lemma io_eq (xs : List Bool) :
    (fun k : Keys => if h : k = none then (by rw [h]; exact xs) else []) =
      ioStk xs [] := by
  funext k
  cases k with
  | none => rfl
  | some k => cases k <;> rfl

lemma machineSpec (c : Code) (xs ys : List Bool) (h : [pack ys] ∈ c.eval [pack xs]) :
    Nonempty (TM2Outputs (machine c) xs (some ys)) := by
  have hh := simulate c _ _ h
  rw [show liftCfg c (PartrecToTM2.init c [pack xs]) =
        ⟨some (index c (trNormal c .halt)),none,ioStk [] (bits xs.reverse)⟩ by
          unfold PartrecToTM2.init; rw [bits_eq]; rfl,
      show liftCfg c (PartrecToTM2.halt [pack ys]) =
        ⟨some (some none),none,ioStk [] (bits ys.reverse)⟩ by
          unfold PartrecToTM2.halt; rw [bits_eq]; rfl] at hh
  have ho := emitBits c ys.reverse [] none
  rw [List.reverse_reverse, List.append_nil] at ho
  have reach : Reaches (TM2.step (program c)) ⟨some none,none,ioStk xs []⟩
      ⟨none,none,ioStk ys []⟩ := by
    refine ReflTransGen.head ?_ ((loadBits c xs [Γ'.bit1,Γ'.cons] none).trans (hh.trans ho))
    simp only [Option.mem_def, TM2.step, program, TM2.stepAux, updMain]
    rfl
  have ev {α : Type} {f : α → Option α} {a b : α} (hr : Reaches f a b) :
      Nonempty (EvalsTo f a (some b)) := by
    induction hr with
    | refl => exact ⟨EvalsTo.refl f a⟩
    | tail _ e ih => exact ⟨EvalsTo.trans _ _ _ _ ih.some ⟨1,e⟩⟩
  unfold TM2Outputs initList haltList
  have h1 := io_eq xs
  have h2 := io_eq ys
  rw [← h1, ← h2] at reach
  exact ev reach

lemma bridge {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    {g : ℕ →. ℕ} (hg : Partrec g)
    (h : ∀ a, pack (eb (f a)) ∈ g (pack (ea a))) :
    Nonempty (TM2Computable ea eb f) := by
  obtain ⟨c,hc⟩ := Code.exists_code (Nat.Partrec'.part_iff₁.mpr hg)
  refine ⟨⟨⟨machine c, Equiv.refl Bool, Equiv.refl Bool⟩, fun a => ?_⟩⟩
  have he := hc ⟨[pack (ea a)],rfl⟩
  have out : [pack (eb (f a))] ∈ c.eval [pack (ea a)] := by
    rw [show c.eval [pack (ea a)] = _ from he]
    exact (Part.mem_map_iff _).mpr ⟨_, h a, rfl⟩
  change TM2Outputs (machine c) (List.map id (ea a)) (some (List.map id (eb (f a))))
  rw [List.map_id, List.map_id]
  exact (machineSpec c _ _ out).some

end Euler376.Machine

namespace Euler376.PR
open Primrec WeierstrassCurve

def cubicEquiv : Cubic ≃ ℤ × ℤ × ℤ × ℤ × ℤ :=
  ⟨fun a => (a.a₁,a.a₂,a.a₃,a.a₄,a.a₆), fun a => ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩,
    fun _ => rfl, fun _ => rfl⟩

scoped instance cubicCode : Primcodable Cubic := Primcodable.ofEquiv _ cubicEquiv

lemma coords : Primrec cubicEquiv := Primrec.of_equiv
lemma c1 : Primrec (fun a : Cubic => a.a₁) := fst.comp coords
lemma c2 : Primrec (fun a : Cubic => a.a₂) := fst.comp (snd.comp coords)
lemma c3 : Primrec (fun a : Cubic => a.a₃) := fst.comp (snd.comp (snd.comp coords))
lemma c4 : Primrec (fun a : Cubic => a.a₄) := fst.comp (snd.comp (snd.comp (snd.comp coords)))
lemma c6 : Primrec (fun a : Cubic => a.a₆) := snd.comp (snd.comp (snd.comp (snd.comp coords)))

lemma cubic {α : Type} [Primcodable α] {a b c d e : α → ℤ}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) (hd : Primrec d) (he : Primrec e) :
    Primrec (fun x => (⟨a x,b x,c x,d x,e x⟩ : Cubic)) :=
  (Primrec.of_equiv_iff cubicEquiv).mp (ha.pair (hb.pair (hc.pair (hd.pair he))))

lemma disc : Primrec (fun a : Cubic => a.Δ) := by
  have b2 := za.comp (zp.comp c1 (const 2)) (zm.comp (const 4) c2)
  have b4 := za.comp (zm.comp (const 2) c4) (zm.comp c1 c3)
  have b6 := za.comp (zp.comp c3 (const 2)) (zm.comp (const 4) c6)
  have b8 := zs.comp (za.comp (zs.comp (za.comp (zm.comp (zp.comp c1 (const 2)) c6)
    (zm.comp (zm.comp (const 4) c2) c6)) (zm.comp (zm.comp c1 c3) c4))
    (zm.comp c2 (zp.comp c3 (const 2)))) (zp.comp c4 (const 2))
  have neg := (zs.comp (const 0) (zp.comp b2 (const 2))).of_eq
    (g := fun a : Cubic => -a.b₂^2) (fun _ => zero_sub _)
  exact za.comp (zs.comp (zs.comp (zm.comp neg b8) (zm.comp (const 8) (zp.comp b4 (const 3))))
    (zm.comp (const 27) (zp.comp b6 (const 2)))) (zm.comp (zm.comp (zm.comp (const 9) b2) b4) b6)

lemma shiftPR : Primrec₂ shift := by
  apply Primrec₂.mk
  have r : Primrec (fun x : Cubic × Triple => (x.2.1 : ℤ)) := natInt.comp (fst.comp snd)
  have s : Primrec (fun x : Cubic × Triple => (x.2.2.1 : ℤ)) := natInt.comp (fst.comp (snd.comp snd))
  have t : Primrec (fun x : Cubic × Triple => (x.2.2.2 : ℤ)) := natInt.comp (snd.comp (snd.comp snd))
  simp only [shift, variableChange_def, inv_one, Units.val_one, one_pow, one_mul]
  apply cubic
  · exact za.comp (c1.comp fst) (zm.comp (const 2) s)
  · exact zs.comp (za.comp (zs.comp (c2.comp fst) (zm.comp s (c1.comp fst)))
      (zm.comp (const 3) r)) (zp.comp s (const 2))
  · exact za.comp (za.comp (c3.comp fst) (zm.comp r (c1.comp fst))) (zm.comp (const 2) t)
  · exact zs.comp (za.comp (zs.comp (za.comp (zs.comp (c4.comp fst) (zm.comp s (c3.comp fst)))
      (zm.comp (zm.comp (const 2) r) (c2.comp fst))) (zm.comp (za.comp t (zm.comp r s))
      (c1.comp fst))) (zm.comp (const 3) (zp.comp r (const 2)))) (zm.comp (zm.comp (const 2) s) t)
  · exact zs.comp (zs.comp (zs.comp (za.comp (za.comp (za.comp (c6.comp fst)
      (zm.comp r (c4.comp fst))) (zm.comp (zp.comp r (const 2)) (c2.comp fst)))
      (zp.comp r (const 3))) (zm.comp t (c3.comp fst))) (zp.comp t (const 2)))
      (zm.comp (zm.comp r t) (c1.comp fst))

lemma passesPR : Primrec₂ (fun x : Cubic × ℕ => passes x.1 x.2) := by
  apply Primrec₂.mk
  have a : Primrec (fun x : (Cubic × ℕ) × Triple => shift x.1.1 x.2) :=
    shiftPR.comp (fst.comp fst) snd
  have p : Primrec (fun x : (Cubic × ℕ) × Triple => (x.1.2 : ℤ)) := natInt.comp (snd.comp fst)
  exact ((zdvd.comp (zp.comp p (const 1)) (c1.comp a)).and
    ((zdvd.comp (zp.comp p (const 2)) (c2.comp a)).and
    ((zdvd.comp (zp.comp p (const 3)) (c3.comp a)).and
    ((zdvd.comp (zp.comp p (const 4)) (c4.comp a)).and
    (zdvd.comp (zp.comp p (const 6)) (c6.comp a)))))).decide

lemma triplesPR : Primrec triples := by
  unfold triples
  apply list_flatMap list_range
  apply Primrec₂.mk
  apply list_flatMap (list_range.comp fst)
  apply Primrec₂.mk
  apply list_map (list_range.comp (fst.comp fst))
  exact Primrec₂.mk ((snd.comp (fst.comp fst)).pair ((snd.comp fst).pair snd))

lemma findPR : Primrec₂ findStep := by
  have aux (f : Triple → Bool) (l : List Triple) :
      l.foldr (fun x y => cond (f x) (some x) y) none = l.find? f := by
    induction l with
    | nil => rfl
    | cons a l ih => cases e : f a <;> simp [e, ih]
  have step : Primrec₂ (fun x : Cubic × ℕ => fun y : Triple × Option Triple =>
      cond (passes x.1 x.2 y.1) (some y.1) y.2) :=
    Primrec₂.mk (Primrec.cond (passesPR.comp fst (fst.comp snd))
      (option_some.comp (fst.comp snd)) (snd.comp snd))
  exact Primrec₂.mk ((list_foldr (triplesPR.comp (np.comp snd (const 6))) (const none)
    step).of_eq fun _ => aux _ _)

lemma downPR : Primrec₂ (fun x : Cubic × ℕ => descend x.1 x.2) := by
  apply Primrec₂.mk
  have a : Primrec (fun x : (Cubic × ℕ) × Triple => shift x.1.1 x.2) :=
    shiftPR.comp (fst.comp fst) snd
  have p : Primrec (fun x : (Cubic × ℕ) × Triple => x.1.2) := snd.comp fst
  unfold descend
  simp only [← Nat.cast_pow]
  exact cubic (zd.comp (c1.comp a) (np.comp p (const 1))) (zd.comp (c2.comp a) (np.comp p (const 2)))
    (zd.comp (c3.comp a) (np.comp p (const 3))) (zd.comp (c4.comp a) (np.comp p (const 4)))
    (zd.comp (c6.comp a) (np.comp p (const 6)))

lemma nextPR : Primrec₂ nextModel := by
  have pr := option_casesOn (findPR.comp fst snd) fst downPR
  apply Primrec₂.mk
  refine (pr.comp (snd.pair fst)).of_eq ?_
  rintro ⟨p,A⟩
  dsimp [nextModel]
  cases findStep A p <;> rfl

/-- Iterate the single-step search with a bound supplied by the discriminant. -/
lemma modelPR : Primrec₂ (fun a : Cubic => fun p : ℕ => run p a a.Δ.natAbs) := by
  have step : Primrec₂ (fun x : Cubic × ℕ => nextModel x.2) :=
    Primrec₂.mk (nextPR.comp (snd.comp fst) snd)
  apply Primrec₂.mk
  refine (nat_iterate (abs.comp (disc.comp fst)) fst step).of_eq ?_
  rintro ⟨a,p⟩
  dsimp
  generalize a.Δ.natAbs = n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

end Euler376.PR

namespace Euler376.PR
open Primrec OMA.S_mo_376258 Machine

lemma digitsPR : Primrec (Nat.digits 2) := by
  let g (_ : ℕ) (l : List (List ℕ)) :=
    if l.length = 0 then some [] else
      (l[l.length / 2]?).map (fun t => l.length % 2 :: t)
  have hg : Primrec₂ g := by
    apply Primrec₂.mk
    have n : Primrec (fun x : ℕ × List (List ℕ) => x.2.length) := list_length.comp snd
    exact Primrec.ite (Primrec.eq.comp n (const 0)) (const (some []))
      (option_map (list_getElem?.comp snd (nat_div.comp n (const 2)))
        (Primrec₂.mk (list_cons.comp ((nat_mod.comp n (const 2)).comp fst) snd)))
  have h := nat_strong_rec (fun (_ : ℕ) => Nat.digits 2) hg (by
    intro a n
    by_cases hn : n = 0
    · simp [g,hn]
    have hl : n / 2 < n := by omega
    simp only [g, List.length_map, List.length_range, if_neg hn, List.getElem?_map,
      List.getElem?_eq_getElem (show n / 2 < (List.range n).length by simpa using hl), List.getElem_range, Option.map_some]
    exact congrArg some (Nat.digits_def' (by decide : 1 < 2) (Nat.pos_of_ne_zero hn)).symm)
  exact h.comp (const 0) Primrec.id

def binary (n : ℕ) := (Nat.digits 2 n).map (fun b => b == 1)

lemma binaryPR : Primrec binary :=
  list_map digitsPR (Primrec₂.mk (Primrec.beq.comp snd (const 1)))

lemma encNatPR : Primrec encodeNat := by
  have step : Primrec₂ (fun (_ : ℕ) (l : List Bool) => true :: l) :=
    Primrec₂.mk (list_cons.comp (const true) snd)
  have rep : Primrec (fun n => List.replicate n true) := by
    refine (nat_iterate Primrec.id (const []) step).of_eq ?_
    intro n
    dsimp
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, List.replicate_succ]
  exact list_append.comp (list_append.comp (rep.comp (list_length.comp binaryPR))
    (const [false])) binaryPR

lemma encIntPR : Primrec encodeInt := list_cons.comp sign.decide (encNatPR.comp abs)

lemma packPR : Primrec pack := by
  have step : Primrec₂ (fun (_ : List Bool) (x : Bool × ℕ) =>
      cond x.1 (x.2 + x.2 + 1) (x.2 + x.2)) :=
    Primrec₂.mk (Primrec.cond (fst.comp snd)
      (succ.comp (nat_add.comp (snd.comp snd) (snd.comp snd)))
      (nat_add.comp (snd.comp snd) (snd.comp snd)))
  refine (list_foldr list_reverse (const 1) step).of_eq ?_
  intro l
  unfold pack
  generalize l.reverse = xs
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [unpacked, ih, PosNum.cast_bit0, PosNum.cast_bit1]

def unpack (n : ℕ) := (binary n).reverse.drop 1

lemma unpackPR : Primrec unpack := list_drop.comp (const 1) (list_reverse.comp binaryPR)

lemma unpack_pack (l : List Bool) : unpack (pack l) = l := by
  have h (xs : List Bool) : binary (unpacked xs) = xs ++ [true] := by
    induction xs with
    | nil =>
      change binary 1 = _
      simp [binary]
    | cons b xs ih =>
      have hpos := PosNum.to_nat_pos (unpacked (b::xs))
      have e : (unpacked (b::xs) : ℕ) / 2 = (unpacked xs : ℕ) := by
        cases b <;> simp [unpacked, PosNum.cast_bit0, PosNum.cast_bit1] <;> omega
      have d : ((unpacked (b::xs) : ℕ) % 2 == 1) = b := by
        cases b <;> simp [unpacked, PosNum.cast_bit0, PosNum.cast_bit1] <;> omega
      unfold binary at ih ⊢
      rw [Nat.digits_def' (by decide : 1 < 2) hpos, List.map_cons, d, e, ih]
      rfl
  simp [unpack, pack, h]

def number (xs : List Bool) := Nat.ofDigits 2 (xs.map (fun b => cond b 1 0))

lemma numberPR : Primrec number := by
  have h : Primrec (fun xs : List Bool => xs.map (fun b => cond b (1 : ℕ) 0)) :=
    list_map Primrec.id (Primrec₂.mk (Primrec.cond snd (const 1) (const 0)))
  have step : Primrec₂ (fun (_ : List Bool) (x : ℕ × ℕ) => x.1 + 2 * x.2) :=
    Primrec₂.mk (nat_add.comp (fst.comp snd) (nat_mul.comp (const 2) (snd.comp snd)))
  exact (list_foldr h (const 0) step).of_eq fun _ => by simp [number, Nat.ofDigits_eq_foldr]

lemma number_binary (n : ℕ) : number (binary n) = n := by
  unfold number binary
  rw [List.map_map]
  have h : (Nat.digits 2 n).map ((fun b => cond b 1 0) ∘ (fun x : ℕ => x == 1)) =
      Nat.digits 2 n := by
    conv_rhs => rw [← List.map_id (Nat.digits 2 n)]
    apply List.map_congr_left
    intro x hx
    have := Nat.digits_lt_base (by decide : 1 < 2) hx
    interval_cases x <;> rfl
  rw [h, Nat.ofDigits_digits]

end Euler376.PR

namespace Euler376.PR
open Primrec OMA.S_mo_376258

abbrev Reader (α : Type) := List Bool → α × List Bool

def readNat : Reader ℕ := fun l =>
  let m := (l.takeWhile id).length
  let t := l.drop (m+1)
  (number (t.take m), t.drop m)

lemma readNatPR : Primrec readNat := by
  have m := list_length.comp (list_takeWhile (Primrec.id (α := Bool)))
  have t := list_drop.comp (succ.comp m) Primrec.id
  exact (numberPR.comp (list_take.comp m t)).pair (list_drop.comp m t)

lemma readNat_spec (n : ℕ) (xs : List Bool) : readNat (encodeNat n ++ xs) = (n,xs) := by
  have pre (k : ℕ) (l : List Bool) :
      (List.replicate k true ++ false :: l).takeWhile id = List.replicate k true := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]
  have dr (k : ℕ) (l : List Bool) :
      (List.replicate k true ++ false :: l).drop (k+1) = l := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]
  change readNat ((List.replicate (binary n).length true ++ [false] ++ binary n) ++ xs) = _
  simp only [readNat, List.append_assoc, List.cons_append, List.nil_append, pre, List.length_replicate,
    dr, List.take_left, List.drop_left, number_binary]

def signed (b : Bool) (n : ℕ) : ℤ := cond b (0 - (n : ℤ)) n

def readInt : Reader ℤ := fun l =>
  let y := readNat l.tail
  (signed (l.head?.getD false) y.1, y.2)

lemma readIntPR : Primrec readInt := by
  have h : Primrec₂ signed :=
    Primrec₂.mk (Primrec.cond fst (zs.comp (const 0) (natInt.comp snd)) (natInt.comp snd))
  have y := readNatPR.comp list_tail
  exact (h.comp (option_getD.comp list_head? (const false)) (fst.comp y)).pair (snd.comp y)

lemma readInt_spec (z : ℤ) (xs : List Bool) : readInt (encodeInt z ++ xs) = (z,xs) := by
  simp only [readInt, encodeInt, List.cons_append, List.tail_cons, readNat_spec, List.head?_cons,
    Option.getD_some, signed]
  by_cases h : z < 0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (le_of_not_gt h)]

def seqRead {α β : Type} (a : Reader α) (b : Reader β) : Reader (α × β) := fun xs =>
  let y := a xs
  let z := b y.2
  ((y.1,z.1),z.2)

lemma seqPR {α β : Type} [Primcodable α] [Primcodable β] {a : Reader α} {b : Reader β}
    (ha : Primrec a) (hb : Primrec b) : Primrec (seqRead a b) :=
  let h := hb.comp (snd.comp ha)
  ((fst.comp ha).pair (fst.comp h)).pair (snd.comp h)

abbrev Fraction := ℤ × ℕ

def readRat : Reader Fraction := seqRead readInt readNat

def raw (q : ℚ) : Fraction := (q.num,q.den)

lemma readRat_spec (q : ℚ) (xs : List Bool) : readRat (encodeRat q ++ xs) = (raw q,xs) := by
  simp only [readRat, seqRead, encodeRat, List.append_assoc, readInt_spec, readNat_spec, raw]

abbrev DataIn := Fraction × Fraction × Fraction × Fraction × Fraction × ℕ

def parse : Reader DataIn :=
  seqRead readRat (seqRead readRat (seqRead readRat (seqRead readRat (seqRead readRat readNat))))

lemma parsePR : Primrec parse := by
  have h : Primrec readRat := seqPR readIntPR readNatPR
  exact seqPR h (seqPR h (seqPR h (seqPR h (seqPR h readNatPR))))

def dataIn (x : Input) : DataIn :=
  (raw x.1.a₁, raw x.1.a₂, raw x.1.a₃, raw x.1.a₄, raw x.1.a₆, x.2)

lemma parse_spec (x : Input) : parse (encodeInput x) = (dataIn x,[]) := by
  have h := readNat_spec x.2 []
  rw [List.append_nil] at h
  simp only [parse, seqRead, encodeInput, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_assoc, List.nil_append, readRat_spec, h, dataIn]

def scaleRaw (n : ℕ) (q : Fraction) (d : ℕ) : ℤ :=
  q.1 * (↑(d / q.2) : ℤ) * (d : ℤ)^n

def make (x : DataIn) : Cubic × ℕ :=
  let a := x.1
  let b := x.2.1
  let c := x.2.2.1
  let e := x.2.2.2.1
  let f := x.2.2.2.2.1
  let d := a.2 * b.2 * c.2 * e.2 * f.2
  (⟨scaleRaw 0 a d,scaleRaw 1 b d,scaleRaw 2 c d,scaleRaw 3 e d,scaleRaw 5 f d⟩,
    x.2.2.2.2.2)

lemma makePR : Primrec make := by
  have scale (n : ℕ) : Primrec₂ (scaleRaw n) :=
    Primrec₂.mk (zm.comp (zm.comp (fst.comp fst)
      (natInt.comp (nat_div.comp snd (snd.comp fst)))) (zp.comp (natInt.comp snd) (const n)))
  have a : Primrec (fun x : DataIn => x.1) := fst
  have b : Primrec (fun x : DataIn => x.2.1) := fst.comp snd
  have c : Primrec (fun x : DataIn => x.2.2.1) := fst.comp (snd.comp snd)
  have e : Primrec (fun x : DataIn => x.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have f : Primrec (fun x : DataIn => x.2.2.2.2.1) := fst.comp (snd.comp (snd.comp (snd.comp snd)))
  have d := nat_mul.comp (nat_mul.comp (nat_mul.comp (nat_mul.comp (snd.comp a)
    (snd.comp b)) (snd.comp c)) (snd.comp e)) (snd.comp f)
  exact (cubic ((scale 0).comp a d) ((scale 1).comp b d) ((scale 2).comp c d)
    ((scale 3).comp e d) ((scale 5).comp f d)).pair
    (snd.comp (snd.comp (snd.comp (snd.comp snd))))

end Euler376.PR

namespace Euler376.PR
open Primrec OMA.S_mo_376258

lemma prime : PrimrecPred Nat.Prime := by
  have h : PrimrecRel (fun a b : ℕ => ¬a ∣ b ∨ a = 1) :=
    (ndvd.comp fst snd).not.or (Primrec.eq.comp fst (const 1))
  refine ((nat_le.comp (const 2) Primrec.id).and
    (h.forall_lt.comp Primrec.id Primrec.id)).of_eq ?_
  intro n
  simp only [Nat.prime_def_lt, imp_iff_not_or, id_eq]

lemma exponent : Primrec₂ (fun n p : ℕ => n.factorization p) := by
  have h : PrimrecRel (fun x : ℕ × ℕ => fun k : ℕ => x.2 ^ k ∣ x.1) :=
    ndvd.comp (np.comp (snd.comp fst) snd) (fst.comp fst)
  apply Primrec₂.mk
  refine (Primrec.ite ((prime.comp snd).and (Primrec.eq.comp fst (const 0)).not)
    (nat_findGreatest fst h) (const 0)).of_eq ?_
  rintro ⟨n,p⟩
  dsimp
  split
  · next e =>
    have hd := (e.1.pow_dvd_iff_le_factorization e.2).mpr (le_refl (n.factorization p))
    have hb := (Nat.lt_pow_self e.1.one_lt).le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero e.2) hd)
    exact le_antisymm ((e.1.pow_dvd_iff_le_factorization e.2).mp (Nat.findGreatest_spec (P := fun k => p^k ∣ n) hb hd))
      (Nat.le_findGreatest (P := fun k => p^k ∣ n) hb hd)
  · next e =>
    by_cases hp : p.Prime
    · have hn : n = 0 := by_contra fun h => e ⟨hp,h⟩
      simp [hn]
    · exact (Nat.factorization_eq_zero_of_not_prime n hp).symm

lemma sumPR {α : Type} [Primcodable α] {f : α → ℕ} {g : α → ℕ → ℕ}
    (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec (fun x => ∑ i ∈ Finset.range (f x), g x i) := by
  have step : Primrec₂ (fun x : α => fun y : ℕ × ℕ => y.2 + g x y.1) :=
    Primrec₂.mk (nat_add.comp (snd.comp snd) (hg.comp fst (fst.comp snd)))
  refine (nat_rec' hf (const 0) step).of_eq ?_
  intro x
  generalize f x = n
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

lemma prodPR {α : Type} [Primcodable α] {f : α → ℕ} {g : α → ℕ → ℤ}
    (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec (fun x => ∏ i ∈ Finset.range (f x), g x i) := by
  have step : Primrec₂ (fun x : α => fun y : ℕ × ℤ => y.2 * g x y.1) :=
    Primrec₂.mk (zm.comp (snd.comp snd) (hg.comp fst (fst.comp snd)))
  refine (nat_rec' hf (const 1) step).of_eq ?_
  intro x
  generalize f x = n
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, ← ih]

lemma residualPR : Primrec₂ (fun x : Cubic × ℤ => residual x.1 x.2) := by
  apply Primrec₂.mk
  have x : Primrec (fun a : (Cubic × ℤ) × ℤ => a.1.2) := snd.comp fst
  have y : Primrec (fun a : (Cubic × ℤ) × ℤ => a.2) := snd
  have a : Primrec (fun a : (Cubic × ℤ) × ℤ => a.1.1) := fst.comp fst
  exact zs.comp (za.comp (za.comp (zp.comp y (const 2)) (zm.comp (zm.comp (c1.comp a) x) y))
    (zm.comp (c3.comp a) y)) (za.comp (za.comp (za.comp (zp.comp x (const 3))
    (zm.comp (c2.comp a) (zp.comp x (const 2)))) (zm.comp (c4.comp a) x)) (c6.comp a))

lemma hits : Primrec₂ (fun p a : ℤ => if p ∣ a then (1 : ℕ) else 0) :=
  Primrec₂.mk (Primrec.ite (zdvd.comp fst snd) (const 1) (const 0))

lemma chooseCorr : Primrec₂ (fun p a : ℤ => if p ∣ a then (0 : ℤ) else p) :=
  Primrec₂.mk (Primrec.ite (zdvd.comp fst snd) (const 0) fst)

lemma residualComp {α : Type} [Primcodable α] {a : α → Cubic} {x y : α → ℤ}
    (ha : Primrec a) (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun z => residual (a z) (x z) (y z)) :=
  (residualPR.comp (ha.pair hx) hy).of_eq (fun _ => rfl)

lemma pointsPR : Primrec₂ points := by
  apply Primrec₂.mk
  unfold points
  apply sumPR snd
  apply Primrec₂.mk
  apply sumPR (snd.comp fst)
  apply Primrec₂.mk
  have h := residualComp (α := ((Cubic × ℕ) × ℕ) × ℕ) (fst.comp (fst.comp fst))
    (natInt.comp (snd.comp fst)) (natInt.comp snd)
  exact (hits.comp (natInt.comp (snd.comp (fst.comp fst))) h).of_eq (fun _ => rfl)

lemma pairPR : Primrec₂ (fun x : ℤ × ℤ => pairRec x.1 x.2) := by
  have step : Primrec₂ (fun x : (ℤ × ℤ) × ℕ => fun y : ℤ × ℤ =>
      (y.2, x.1.1 * y.2 - x.1.2 * y.1)) :=
    Primrec₂.mk ((snd.comp snd).pair (zs.comp
      (zm.comp (fst.comp (fst.comp fst)) (snd.comp snd))
      (zm.comp (snd.comp (fst.comp fst)) (fst.comp snd))))
  apply Primrec₂.mk
  refine (nat_iterate snd ((const 1).pair (fst.comp fst)) step).of_eq ?_
  rintro ⟨⟨t,b⟩,n⟩
  dsimp
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

def term (x : Cubic × ℕ) (p : ℕ) : ℤ :=
  let a := run p x.1 x.1.Δ.natAbs
  let t := (p : ℤ) - points a p
  let b := if (p : ℤ) ∣ a.Δ then 0 else (p : ℤ)
  (pairRec t b (x.2.factorization p)).1

def answer (x : Cubic × ℕ) : ℤ :=
  if x.2 = 0 then 0 else ∏ p ∈ Finset.range (x.2+1), term x p

lemma localComp {α : Type} [Primcodable α] {t b : α → ℤ} {k : α → ℕ}
    (ht : Primrec t) (hb : Primrec b) (hk : Primrec k) :
    Primrec (fun z => (pairRec (t z) (b z) (k z)).1) :=
  (fst.comp (pairPR.comp (ht.pair hb) hk)).of_eq (fun _ => rfl)

lemma evalLocal {α : Type} [Primcodable α] {a : α → Cubic} {p k : α → ℕ}
    (ha : Primrec a) (hp : Primrec p) (hk : Primrec k) :
    Primrec (fun x => (pairRec ((p x : ℤ) - points (a x) (p x))
      (if (p x : ℤ) ∣ (a x).Δ then 0 else (p x : ℤ)) (k x)).1) :=
  localComp (zs.comp (natInt.comp hp) (natInt.comp (pointsPR.comp ha hp)))
    (chooseCorr.comp (natInt.comp hp) (disc.comp ha)) hk

lemma termPR : Primrec₂ term := by
  apply Primrec₂.mk
  unfold term
  dsimp only
  apply evalLocal
  · exact modelPR.comp (fst.comp fst) snd
  · exact snd
  · exact exponent.comp (snd.comp fst) snd

lemma answerPR : Primrec answer :=
  Primrec.ite (Primrec.eq.comp snd (const 0)) (const 0) (prodPR (succ.comp snd) termPR)

lemma answer_eq (x : Input) : answer (clearDen x.1,x.2) = computeA x := by
  unfold answer computeA
  dsimp only
  split
  · rfl
  symm
  apply Finset.prod_subset (f := fun p => localC x.1 p (x.2.factorization p))
  · exact fun p hp => Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors hp))
  · intro p _ hp
    have hz : x.2.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact hp
    rw [hz]
    rfl

end Euler376.PR

namespace Euler376.PR
open OMA.S_mo_376258 Machine

def encoded (n : ℕ) : ℕ :=
  pack (encodeInt (answer (make (parse (unpack n)).1)))

lemma encodedPR : Primrec encoded :=
  packPR.comp (encIntPR.comp (answerPR.comp (makePR.comp (Primrec.fst.comp (parsePR.comp unpackPR)))))

lemma correct (x : Input) : encoded (pack (encodeInput x)) = pack (encodeInt (computeA x)) := by
  unfold encoded
  rw [unpack_pack, parse_spec]
  exact congrArg (fun z => pack (encodeInt z)) (answer_eq x)

lemma computableA : Nonempty (Turing.TM2Computable encodeInput encodeInt computeA) := by
  apply bridge encodedPR.to_comp.partrec
  intro a
  rw [← correct]
  exact Part.mem_some _

end Euler376.PR

theorem OMA.solution : type_of% @OMA.S_mo_376258.main :=
  ⟨Euler376.computeA, Euler376.PR.computableA, Euler376.arithmetic⟩
