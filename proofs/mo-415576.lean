import OMAStatements.S_mo_415576

-- Problem: Smooth fibers in Stein factorization
-- Upstream: formal-conjectures statements/mo-415576.lean:0
-- Credit: @mrcoven94

/-!
The graded coordinate rings use additive monoid algebras. An exponent consists of
a homogeneous degree and two lattice coordinates. In a degree-zero localization,
the chart shift subtracts the homogeneous degree times the denominator's exponent.

This file establishes the coordinate rings, affine charts, and maps of the
counterexample. The Stein condition on all opens and the scheme-theoretic fibers
are still needed to refute the statement.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped BigOperators
open HomogeneousLocalization

noncomputable section

namespace SteinCounterexample

universe u

private abbrev K := ULift.{u} ℂ
private abbrev Lattice := ℤ × ℤ
private abbrev Exponent := ℕ × Lattice

private def generators {ι : Type*} (p : ι → Lattice) : ι → Exponent :=
  fun i => (1, p i)

private def coordinateMonoid {ι : Type*} (p : ι → Lattice) : AddSubmonoid Exponent :=
  AddSubmonoid.closure (Set.range (generators p))

private def generator {ι : Type*} (p : ι → Lattice) (i : ι) : coordinateMonoid p :=
  ⟨generators p i, AddSubmonoid.subset_closure ⟨i, rfl⟩⟩

private abbrev Coord {ι : Type*} (p : ι → Lattice) :=
  AddMonoidAlgebra K.{u} (coordinateMonoid p)

private abbrev degree {ι : Type*} (p : ι → Lattice) : coordinateMonoid p →+ ℕ where
  toFun m := m.val.1
  map_zero' := rfl
  map_add' _ _ := rfl

private abbrev grading {ι : Type*} (p : ι → Lattice) :=
  AddMonoidAlgebra.gradeBy K.{u} (degree p)

private abbrev coordinate {ι : Type*} (p : ι → Lattice) (i : ι) : Coord.{u} p :=
  AddMonoidAlgebra.single (generator p i) 1

private theorem coordinate_homogeneous {ι : Type*} (p : ι → Lattice) (i : ι) :
    coordinate.{u} p i ∈ grading p 1 :=
  AddMonoidAlgebra.single_mem_gradeBy (degree p) (generator p i) 1

private theorem degree_zero {ι : Type*} (p : ι → Lattice) (m : coordinateMonoid p)
    (hm : degree p m = 0) : m = 0 := by
  suffices ∀ m ∈ coordinateMonoid p, (m : Exponent).1 = 0 → m = 0 by
    exact Subtype.ext (this _ m.property hm)
  intro m hm
  induction hm using AddSubmonoid.closure_induction with
  | mem m hm =>
    obtain ⟨i, rfl⟩ := hm
    simp [generators]
  | zero => simp
  | add m n _ _ ih₁ ih₂ =>
    change m.1 + n.1 = 0 → m + n = 0
    intro h
    rw [ih₁ (by omega), ih₂ (by omega), add_zero]

private theorem adjoin_coordinates {ι : Type*} (p : ι → Lattice) :
    Algebra.adjoin K.{u} (Set.range (coordinate.{u} p)) = ⊤ := by
  classical
  let A := Algebra.adjoin K.{u} (Set.range (coordinate.{u} p))
  have hmono : ∀ m : coordinateMonoid p, AddMonoidAlgebra.single m (1 : K.{u}) ∈ A := by
    let S : AddSubmonoid (coordinateMonoid p) :=
      { carrier := {m | AddMonoidAlgebra.single m (1 : K.{u}) ∈ A}
        zero_mem' := by
          change AddMonoidAlgebra.single 0 (1 : K.{u}) ∈ A
          rw [← AddMonoidAlgebra.one_def]
          exact A.one_mem
        add_mem' := by
          intro a b ha hb
          change AddMonoidAlgebra.single (a + b) (1 : K.{u}) ∈ A
          rw [← mul_one (1 : K.{u}), ← AddMonoidAlgebra.single_mul_single]
          exact A.mul_mem ha hb }
    have hin : coordinateMonoid p ≤ S.map (coordinateMonoid p).subtype := by
      apply AddSubmonoid.closure_le.mpr
      rintro _ ⟨i, rfl⟩
      exact ⟨generator p i, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩
    intro m
    obtain ⟨r, hr, he⟩ := hin m.property
    rwa [show r = m from Subtype.ext he] at hr
  rw [← top_le_iff]
  intro f _
  change f ∈ A
  refine AddMonoidAlgebra.induction f A.zero_mem ?_
  intro m c f _ _ hf
  apply A.add_mem _ hf
  have he : AddMonoidAlgebra.single m c =
      AddMonoidAlgebra.single m (1 : K.{u}) * algebraMap K.{u} (Coord.{u} p) c := by
    change _ = AddMonoidAlgebra.single m 1 * AddMonoidAlgebra.single 0 c
    rw [AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
  rw [he]
  exact A.mul_mem (hmono m) (A.algebraMap_mem c)

private def exponentMap {ι : Type*} (p : ι → Lattice) :
    (ι →₀ ℕ) →+ coordinateMonoid p :=
  Finsupp.liftAddHom (fun i => multiplesHom _ (generator p i))

@[simp] private theorem exponentMap_single {ι : Type*} (p : ι → Lattice) (i : ι) :
    exponentMap p (Finsupp.single i 1) = generator p i := by
  simp [exponentMap]

private theorem exponentMap_degree {ι : Type*} (p : ι → Lattice) :
    (degree p).comp (exponentMap p) = Finsupp.degree := by
  ext i
  simp [degree, generator, generators]

private def evalCoordinates {ι : Type*} (p : ι → Lattice) :
    MvPolynomial ι K.{u} →ₐ[K.{u}] Coord.{u} p :=
  MvPolynomial.aeval (coordinate p)

private theorem evalCoordinates_eq_mapDomain {ι : Type*} (p : ι → Lattice) :
    evalCoordinates.{u} p =
      AddMonoidAlgebra.mapDomainAlgHom K.{u} K.{u} (exponentMap p) := by
  ext i : 1
  rw [evalCoordinates, MvPolynomial.aeval_X]
  change coordinate p i =
    AddMonoidAlgebra.mapDomain (exponentMap p) (AddMonoidAlgebra.single _ _)
  rw [AddMonoidAlgebra.mapDomain_single, exponentMap_single]

private def gradedEval {ι : Type*} (p : ι → Lattice) :
    MvPolynomial.homogeneousSubmodule ι K.{u} →+*ᵍ grading.{u} p where
  toRingHom := (evalCoordinates p).toRingHom
  map_mem := by
    classical
    intro i a ha
    rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported] at ha
    change ∀ m, m ∈ ((evalCoordinates.{u} p) a).coeff.support → degree p m = i
    rw [evalCoordinates_eq_mapDomain]
    intro m hm
    change m ∈ (Finsupp.mapDomain (exponentMap p) (AddMonoidAlgebra.coeff a)).support at hm
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hm)
    have hdi : d.degree = i := ha hd
    exact (DFunLike.congr_fun (exponentMap_degree p) d).trans hdi

private theorem evalCoordinates_surjective {ι : Type*} (p : ι → Lattice) :
    Function.Surjective (evalCoordinates.{u} p) := by
  rw [← AlgHom.range_eq_top]
  refine top_unique ?_
  rw [← adjoin_coordinates p, Algebra.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  exact ⟨MvPolynomial.X i, MvPolynomial.aeval_X _ _⟩

section ProjectivePresentation

open HomogeneousIdeal

local instance (ι : Type) : GradedAlgebra (MvPolynomial.homogeneousSubmodule ι K.{u}) :=
  MvPolynomial.gradedAlgebra

private theorem vars_span_irrelevant (ι : Type) :
    (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι K.{u})).toIdeal ≤
      Ideal.span (Set.range MvPolynomial.X) := by
  apply (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr
  intro d hd a ha
  change a ∈ MvPolynomial.idealOfVars ι K.{u}
  rw [← pow_one (MvPolynomial.idealOfVars ι K.{u}), MvPolynomial.mem_pow_idealOfVars_iff]
  intro m hm
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported] at ha
  exact (show 1 ≤ d by omega).trans_eq (ha hm).symm

private theorem lift_coordinate_grade {ι : Type} (p : ι → Lattice) {b : Coord.{u} p} {n : ℕ}
    (hb : b ∈ grading p n) :
    ∃ a ∈ MvPolynomial.homogeneousSubmodule ι K.{u} n, gradedEval p a = b := by
  obtain ⟨a, ha⟩ := evalCoordinates_surjective p b
  refine ⟨(DirectSum.decompose (MvPolynomial.homogeneousSubmodule ι K.{u}) a n).val,
    (DirectSum.decompose (MvPolynomial.homogeneousSubmodule ι K.{u}) a n).property, ?_⟩
  have he : gradedEval p a = b := ha
  rw [(gradedEval p).map_directSumDecompose, he, DirectSum.decompose_of_mem _ hb,
    DirectSum.of_eq_same]

private theorem gradedEval_irrelevant {ι : Type} (p : ι → Lattice) :
    HomogeneousIdeal.irrelevant (grading.{u} p) ≤
      (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι K.{u})).map
        (gradedEval p) := by
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  intro n hn b hb
  obtain ⟨a, ha, rfl⟩ := lift_coordinate_grade p hb
  exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem _ hn ha)

private theorem coords_span_irrelevant {ι : Type} (p : ι → Lattice) :
    (HomogeneousIdeal.irrelevant (grading.{u} p)).toIdeal ≤
      Ideal.span (Set.range (coordinate.{u} p)) := by
  have hi : (HomogeneousIdeal.irrelevant (grading.{u} p)).toIdeal ≤
      ((HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι K.{u})).map
        (gradedEval p)).toIdeal := gradedEval_irrelevant p
  refine hi.trans ?_
  rw [HomogeneousIdeal.toIdeal_map]
  refine (Ideal.map_mono (vars_span_irrelevant ι)).trans ?_
  rw [Ideal.map_span, ← Set.range_comp]
  apply le_of_eq
  congr 1
  ext r
  simp only [Set.mem_range, Function.comp_apply]
  have h (i : ι) : gradedEval.{u} p (MvPolynomial.X i) = coordinate p i :=
    MvPolynomial.aeval_X _ _
  simp only [h]

private abbrev projectiveScheme {ι : Type} (p : ι → Lattice) : Scheme.{u} :=
  Proj (grading.{u} p)

private def structureMap {ι : Type} (p : ι → Lattice) :
    projectiveScheme.{u} p ⟶ OMA.S_mo_415576.complexBase.{u} :=
  Proj.toSpecZero (grading.{u} p) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K.{u} (grading.{u} p 0)))

private def chartInclusion {ι : Type} (p : ι → Lattice) (i : ι) :
    Spec (CommRingCat.of (Away (grading.{u} p) (coordinate p i))) ⟶ projectiveScheme.{u} p :=
  Proj.awayι _ _ (coordinate_homogeneous p i) Nat.one_pos

private def allChartCover {ι : Type} (p : ι → Lattice) :
    (projectiveScheme.{u} p).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan _ _ (coordinate_homogeneous p) (fun _ => Nat.one_pos)
    (coords_span_irrelevant p)

private def projectiveEmbedding {n : ℕ} (p : Fin (n + 1) → Lattice) :
    projectiveScheme.{u} p ⟶ Proj (OMA.S_mo_415576.complexProjectiveGrading.{u} n) :=
  Proj.map (gradedEval p) (gradedEval_irrelevant p)

private theorem awayMap_gradedEval_surjective {ι : Type} (p : ι → Lattice) (i : ι) :
    Function.Surjective (Away.map (gradedEval.{u} p) (MvPolynomial.X i)) := by
  intro b
  have hi : MvPolynomial.X i ∈ MvPolynomial.homogeneousSubmodule ι K.{u} 1 :=
    MvPolynomial.isHomogeneous_X _ _
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective _ ((gradedEval p).map_mem hi) b
  obtain ⟨c, hc, rfl⟩ := lift_coordinate_grade p ha
  exact ⟨Away.mk _ hi n c hc, by rw [Away.map_mk]⟩

private theorem projectiveEmbedding_closed {n : ℕ} (p : Fin (n + 1) → Lattice) :
    IsClosedImmersion (projectiveEmbedding.{u} p) := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K.{u}
  let C := Proj.affineOpenCoverOfIrrelevantLESpan 𝒜 MvPolynomial.X
    (fun i => MvPolynomial.isHomogeneous_X K.{u} i) (fun _ => Nat.one_pos)
    (vars_span_irrelevant (Fin (n + 1)))
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion) C.openCover).mpr
  intro i
  change Fin (n + 1) at i
  let hi : MvPolynomial.X i ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K.{u} 1 :=
    MvPolynomial.isHomogeneous_X _ _
  let d := Spec.map (CommRingCat.ofHom (Away.map (gradedEval.{u} p) (MvPolynomial.X i)))
  let j := Proj.awayι (grading.{u} p) (gradedEval p (MvPolynomial.X i))
    ((gradedEval p).map_mem hi) Nat.one_pos
  let k := Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K.{u})
    (MvPolynomial.X i) hi Nat.one_pos
  have hs : IsPullback d j k (projectiveEmbedding p) := by
    have : IsOpenImmersion k := inferInstanceAs (IsOpenImmersion
      (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K.{u}) _ hi Nat.one_pos))
    refine IsOpenImmersion.isPullback _ _ _ _ ?_ ?_
    · exact Proj.awayι_comp_map (gradedEval p) (gradedEval_irrelevant p) Nat.one_pos _ hi
    · change projectiveEmbedding p ⁻¹ᵁ (Proj.awayι
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K.{u}) _ hi Nat.one_pos).opensRange =
          j.opensRange
      rw [Proj.opensRange_awayι, projectiveEmbedding, Proj.map_preimage_basicOpen]
      exact (Proj.opensRange_awayι _ _ _ _).symm
  show IsClosedImmersion (pullback.snd (projectiveEmbedding p) k)
  have hd : IsClosedImmersion d :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom
      (Away.map (gradedEval.{u} p) (MvPolynomial.X i))) (awayMap_gradedEval_surjective p i)
  exact (MorphismProperty.arrow_mk_iso_iff (P := @IsClosedImmersion)
    (Arrow.isoMk hs.flip.isoPullback (Iso.refl _) (by
      change hs.flip.isoPullback.hom ≫ _ = d ≫ 𝟙 _
      rw [Category.comp_id]
      exact hs.flip.isoPullback_hom_snd))).mp hd

end ProjectivePresentation

private def shift (v : Lattice) : Exponent →+ Lattice where
  toFun a := a.2 - a.1 • v
  map_zero' := by simp
  map_add' a b := by
    change a.2 + b.2 - (a.1 + b.1) • v = _
    rw [add_nsmul]
    abel

private def chartMonoid {ι : Type*} (p : ι → Lattice) (i : ι) : AddSubmonoid Lattice :=
  (coordinateMonoid p).map (shift (p i))

private theorem chartMonoid_eq_closure {ι : Type*} (p : ι → Lattice) (i : ι) :
    chartMonoid p i = AddSubmonoid.closure (Set.range fun j => p j - p i) := by
  rw [chartMonoid, coordinateMonoid, AddMonoidHom.map_mclosure, ← Set.range_comp]
  congr 1
  ext x
  simp [shift, generators, Function.comp_def]

private def chartShift {ι : Type*} (p : ι → Lattice) (i : ι) :
    coordinateMonoid p →+ chartMonoid p i where
  toFun a := ⟨shift (p i) a.val, ⟨a.val, a.property, rfl⟩⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add (shift (p i)) a.val b.val)

@[simp] private theorem chartShift_generator {ι : Type*} (p : ι → Lattice) (i : ι) :
    chartShift p i (generator p i) = 0 := by
  apply Subtype.ext
  change p i - (1 : ℕ) • p i = 0
  rw [one_nsmul, sub_self]

private abbrev Chart {ι : Type*} (p : ι → Lattice) (i : ι) :=
  AddMonoidAlgebra K.{u} (chartMonoid p i)

private def shiftAlg {ι : Type*} (p : ι → Lattice) (i : ι) :
    Coord.{u} p →ₐ[K.{u}] Chart.{u} p i :=
  AddMonoidAlgebra.mapDomainAlgHom K.{u} K.{u} (chartShift p i)

@[simp] private theorem shiftAlg_coordinate {ι : Type*} (p : ι → Lattice) (i : ι) :
    shiftAlg.{u} p i (coordinate p i) = 1 := by
  change AddMonoidAlgebra.mapDomain (chartShift p i) (AddMonoidAlgebra.single _ _) = _
  rw [AddMonoidAlgebra.mapDomain_single, chartShift_generator, ← AddMonoidAlgebra.one_def]

private def awayToChart {ι : Type*} (p : ι → Lattice) (i : ι) :
    Away (grading.{u} p) (coordinate p i) →+* Chart.{u} p i :=
  (Localization.awayLift (shiftAlg p i).toRingHom (coordinate p i)
    (by simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, shiftAlg_coordinate]
      using (isUnit_one : IsUnit (1 : Chart.{u} p i)))).comp (algebraMap _ _)

@[simp] private theorem awayToChart_mk {ι : Type*} (p : ι → Lattice) (i : ι)
    (n : ℕ) (a : Coord.{u} p) (ha : a ∈ grading p (n • (1 : ℕ))) :
    awayToChart p i (Away.mk (grading p) (coordinate_homogeneous p i) n a ha) =
      shiftAlg p i a := by
  unfold awayToChart
  simp only [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply]
  rw [Away.val_mk, Localization.awayLift_mk (v := 1) (hv := by simp), one_pow, mul_one]
  rfl

private theorem awayToChart_injective {ι : Type*} (p : ι → Lattice) (i : ι) :
    Function.Injective (awayToChart.{u} p i) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective _ (coordinate_homogeneous p i) a
  rw [awayToChart_mk] at ha
  suffices b = 0 by
    apply mk_eq_zero_of_num
    exact Subtype.ext this
  apply AddMonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro d
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hd : d ∈ b.coeff.support
  · let S : Set (coordinateMonoid p) := {m | degree p m = n}
    have hS : (b.coeff.support : Set (coordinateMonoid p)) ⊆ S := by
      intro m hm
      exact (hb m hm).trans (by simp)
    have hshift : Set.InjOn (chartShift p i) S := by
      intro x hx y hy he
      apply Subtype.ext
      change x.val.1 = n at hx
      change y.val.1 = n at hy
      have he' := congrArg Subtype.val he
      change x.val.2 - x.val.1 • p i = y.val.2 - y.val.1 • p i at he'
      rw [hx, hy] at he'
      exact Prod.ext (hx.trans hy.symm) (sub_left_injective he')
    have h := Finsupp.mapDomain_apply' S b.coeff hS hshift (hS hd)
    change AddMonoidAlgebra.mapDomain (chartShift p i) b = 0 at ha
    have ha' := congrArg AddMonoidAlgebra.coeff ha
    change Finsupp.mapDomain (chartShift p i) b.coeff = (0 : Chart.{u} p i).coeff at ha'
    rw [ha', AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h
    exact h.symm
  · exact Finsupp.notMem_support_iff.mp hd

private theorem awayToChart_surjective {ι : Type*} (p : ι → Lattice) (i : ι) :
    Function.Surjective (awayToChart.{u} p i) := by
  intro b
  refine AddMonoidAlgebra.induction b ⟨0, map_zero _⟩ ?_
  intro m c f _ _ hf
  obtain ⟨a, ha, he⟩ := m.property
  let r : coordinateMonoid p := ⟨a, ha⟩
  have hmem : AddMonoidAlgebra.single r c ∈ grading.{u} p (a.1 • (1 : ℕ)) := by
    have he' : a.1 • (1 : ℕ) = degree p r := by change a.1 • (1 : ℕ) = a.1; simp
    rw [he']
    exact AddMonoidAlgebra.single_mem_gradeBy (degree p) r c
  obtain ⟨q, rfl⟩ := hf
  refine ⟨Away.mk _ (coordinate_homogeneous p i) a.1 _ hmem + q, ?_⟩
  rw [map_add, awayToChart_mk]
  congr 1
  change AddMonoidAlgebra.mapDomain (chartShift p i) (AddMonoidAlgebra.single r c) = _
  rw [AddMonoidAlgebra.mapDomain_single, show chartShift p i r = m from Subtype.ext he]

private def awayEquivChart {ι : Type*} (p : ι → Lattice) (i : ι) :
    Away (grading.{u} p) (coordinate p i) ≃+* Chart.{u} p i :=
  RingEquiv.ofBijective (awayToChart p i) ⟨awayToChart_injective p i, awayToChart_surjective p i⟩

private abbrev Laurent := AddMonoidAlgebra K.{u} Lattice

private instance (S : AddSubmonoid Lattice) : UniqueSums S :=
  UniqueSums.of_injective_addHom
    ({ toFun := Subtype.val, map_add' := fun _ _ => rfl } : S →ₙ+ Lattice)
    Subtype.val_injective inferInstance

private def includeChart (S : AddSubmonoid Lattice) :
    AddMonoidAlgebra K.{u} S →ₐ[K.{u}] Laurent.{u} :=
  AddMonoidAlgebra.mapDomainAlgHom _ _ S.subtype

private def useChart {ι : Type} (p : ι → Lattice) (i : ι) :
    Spec (CommRingCat.of (Chart.{u} p i)) ⟶ projectiveScheme.{u} p :=
  Spec.map (CommRingCat.ofHom (awayToChart p i)) ≫ chartInclusion p i

private instance {ι : Type} (p : ι → Lattice) (i : ι) :
    IsOpenImmersion (useChart.{u} p i) := by
  have hr : IsIso (CommRingCat.ofHom (awayToChart.{u} p i)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (awayEquivChart p i).bijective
  have hs : IsIso (Spec.map (CommRingCat.ofHom (awayToChart.{u} p i))) :=
    inferInstanceAs (IsIso (Scheme.Spec.map (CommRingCat.ofHom (awayToChart.{u} p i)).op))
  have ht : IsOpenImmersion (chartInclusion.{u} p i) :=
    inferInstanceAs (IsOpenImmersion (Proj.awayι (grading p) (coordinate p i)
      (coordinate_homogeneous p i) Nat.one_pos))
  exact IsOpenImmersion.comp _ _

private theorem useChart_range {ι : Type} (p : ι → Lattice) (i : ι) :
    (useChart.{u} p i).opensRange = Proj.basicOpen (grading p) (coordinate p i) := by
  have hr : IsIso (CommRingCat.ofHom (awayToChart.{u} p i)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (awayEquivChart p i).bijective
  have hs : IsIso (Spec.map (CommRingCat.ofHom (awayToChart.{u} p i))) :=
    inferInstanceAs (IsIso (Scheme.Spec.map (CommRingCat.ofHom (awayToChart.{u} p i)).op))
  have ht : IsOpenImmersion (chartInclusion.{u} p i) :=
    inferInstanceAs (IsOpenImmersion (Proj.awayι (grading p) (coordinate p i)
      (coordinate_homogeneous p i) Nat.one_pos))
  change (Spec.map (CommRingCat.ofHom (awayToChart p i)) ≫
    chartInclusion p i).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  exact Proj.opensRange_awayι _ _ _ _

private abbrev monomial {ι : Type*} (p : ι → Lattice) (a : coordinateMonoid p) : Coord.{u} p :=
  AddMonoidAlgebra.single a 1

private def forgetDegree {ι : Type*} (p : ι → Lattice) : Coord.{u} p →+* Laurent.{u} :=
  (AddMonoidAlgebra.mapDomainAlgHom K.{u} K.{u}
    ((AddMonoidHom.snd ℕ Lattice).comp (coordinateMonoid p).subtype)).toRingHom

@[simp] private theorem forgetDegree_monomial {ι : Type*} (p : ι → Lattice)
    (a : coordinateMonoid p) :
    forgetDegree.{u} p (monomial p a) = AddMonoidAlgebra.single a.val.2 1 :=
  AddMonoidAlgebra.mapDomain_single

private theorem monomial_mul {ι : Type*} (p : ι → Lattice) (a b : coordinateMonoid p) :
    monomial.{u} p (a + b) = monomial p a * monomial p b := by
  simp [monomial, AddMonoidAlgebra.single_mul_single]

private def inverseMonomial (v : Lattice) : Laurent.{u} :=
  AddMonoidAlgebra.single (-v) 1

private theorem inverseMonomial_mul (a b : Lattice) :
    inverseMonomial.{u} (a + b) = inverseMonomial a * inverseMonomial b := by
  simp [inverseMonomial, AddMonoidAlgebra.single_mul_single, add_comm]

private theorem forgetDegree_mul_inv {ι : Type*} (p : ι → Lattice) (a : coordinateMonoid p) :
    forgetDegree.{u} p (monomial p a) * inverseMonomial a.val.2 = 1 := by
  rw [forgetDegree_monomial, inverseMonomial, AddMonoidAlgebra.single_mul_single, add_neg_cancel,
    mul_one, ← AddMonoidAlgebra.one_def]

private def awayToLaurent {ι : Type*} (p : ι → Lattice) (a : coordinateMonoid p) :
    Away (grading.{u} p) (monomial p a) →+* Laurent.{u} :=
  (Localization.awayLift (forgetDegree p) (monomial p a)
    (IsUnit.of_mul_eq_one _ (forgetDegree_mul_inv p a))).comp (algebraMap _ _)

private theorem awayToLaurent_mk {ι : Type*} (p : ι → Lattice) (a : coordinateMonoid p)
    {d : ℕ} (h : monomial.{u} p a ∈ grading p d) (n : ℕ) (b : Coord.{u} p)
    (hb : b ∈ grading p (n • d)) :
    awayToLaurent p a (Away.mk (grading p) h n b hb) =
      forgetDegree p b * inverseMonomial a.val.2 ^ n := by
  simp only [awayToLaurent, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    Away.val_mk]
  exact Localization.awayLift_mk _ _ _ _ (forgetDegree_mul_inv p a) n

private theorem awayToLaurent_transition {ι : Type*} (p : ι → Lattice)
    (a b : coordinateMonoid p) {d e : ℕ}
    (ha : monomial.{u} p a ∈ grading p d) (hb : monomial.{u} p b ∈ grading p e) :
    (awayToLaurent p (a + b)).comp (awayMap (grading p) hb (monomial_mul p a b)) =
      awayToLaurent p a := by
  ext z : 1
  obtain ⟨n, c, hc, rfl⟩ := Away.mk_surjective _ ha z
  rw [RingHom.comp_apply, awayMap_mk, awayToLaurent_mk, awayToLaurent_mk, map_mul, map_pow]
  rw [show (a + b).val.2 = a.val.2 + b.val.2 from rfl, inverseMonomial_mul, mul_pow]
  rw [mul_assoc, mul_left_comm ((forgetDegree p (monomial p b)) ^ n), ← mul_assoc _ _,
    ← mul_pow, forgetDegree_mul_inv, one_pow, mul_one]

private theorem awayToLaurent_coordinate {ι : Type*} (p : ι → Lattice) (i : ι) :
    awayToLaurent.{u} p (generator p i) =
      (includeChart (chartMonoid p i)).toRingHom.comp (awayToChart p i) := by
  ext z : 1
  obtain ⟨n, c, hc, rfl⟩ := Away.mk_surjective _ (coordinate_homogeneous p i) z
  change awayToLaurent p (generator p i) (Away.mk _ (coordinate_homogeneous p i) n c hc) =
    includeChart _ (awayToChart p i (Away.mk _ (coordinate_homogeneous p i) n c hc))
  rw [awayToChart_mk, awayToLaurent_mk]
  have hcoeff : ∀ m ∈ c.coeff.support, m.val.1 = n := by
    intro m hm
    have hh := hc m hm
    change m.val.1 = n • (1 : ℕ) at hh
    simpa using hh
  classical
  let F : Coord.{u} p →+ Laurent.{u} :=
    (AddMonoidAlgebra.mapDomainAlgHom K.{u} K.{u} (chartShift p i)).toAddMonoidHom
      |> (includeChart (chartMonoid p i)).toAddMonoidHom.comp
  have hl : ∀ m ∈ c.coeff.support,
      forgetDegree p (AddMonoidAlgebra.single m (c.coeff m)) * inverseMonomial (p i) ^ n =
        F (AddMonoidAlgebra.single m (c.coeff m)) := by
    intro m hm
    change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single m (c.coeff m)) * _ =
      AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single m _))
    simp only [AddMonoidAlgebra.mapDomain_single]
    have hpow (v : Lattice) (k : ℕ) :
        (inverseMonomial.{u} v) ^ k = AddMonoidAlgebra.single (k • -v) 1 := by
      induction k with
      | zero => rw [pow_zero, zero_nsmul, ← AddMonoidAlgebra.one_def]
      | succ k ih =>
        rw [pow_succ, ih, inverseMonomial, AddMonoidAlgebra.single_mul_single, mul_one, succ_nsmul]
    rw [hpow, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1
    change m.val.2 + n • -(p i) = m.val.2 - m.val.1 • p i
    rw [hcoeff m hm, smul_neg, sub_eq_add_neg]
  change forgetDegree p c * inverseMonomial (p i) ^ n = F c
  conv => enter [1, 1, 2]; rw [← c.sum_coeff_single]
  conv => enter [2, 2]; rw [← c.sum_coeff_single]
  simp only [Finsupp.sum, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl hl

private def torusChart {ι : Type} (p : ι → Lattice) (i : ι) :
    Spec (CommRingCat.of Laurent.{u}) ⟶ Spec (CommRingCat.of (Chart.{u} p i)) :=
  Spec.map (CommRingCat.ofHom (includeChart _).toRingHom)

private theorem torusChart_agrees {ι : Type} (p : ι → Lattice) (i j : ι) :
    torusChart.{u} p i ≫ useChart p i = torusChart p j ≫ useChart p j := by
  let F (a : {m : coordinateMonoid p // degree p m = 2}) :
      Spec (CommRingCat.of Laurent.{u}) ⟶ projectiveScheme.{u} p :=
    Spec.map (CommRingCat.ofHom (awayToLaurent p a.val)) ≫
      Proj.awayι (grading p) (monomial p a.val)
        (by
          have h : monomial.{u} p a.val ∈ grading p (degree p a.val) :=
            AddMonoidAlgebra.single_mem_gradeBy (degree p) a.val 1
          exact Eq.mp (congrArg (fun n => monomial.{u} p a.val ∈ grading p n) a.property) h) (by decide : 0 < 2)
  have eq (a b : ι) :
      torusChart.{u} p a ≫ useChart p a =
        F ⟨generator p a + generator p b, rfl⟩ := by
    unfold F
    rw [torusChart, useChart, ← Category.assoc, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom
      ((includeChart (chartMonoid p a)).toRingHom.comp (awayToChart p a))) ≫ _ = _
    rw [← awayToLaurent_coordinate]
    rw [← Proj.SpecMap_awayMap_awayι (grading p) (coordinate_homogeneous p a) Nat.one_pos
      (coordinate_homogeneous p b) (monomial_mul p _ _)]
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2
    exact congrArg CommRingCat.ofHom
      (awayToLaurent_transition p _ _ (coordinate_homogeneous p a)
        (coordinate_homogeneous p b)).symm
  rw [eq i j, eq j i]
  exact congrArg F (Subtype.ext (add_comm _ _))

private def pointsX : Fin 6 → Lattice := ![(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (1, 3)]
private def pointsZ : Fin 9 → Lattice :=
  ![(0, 0), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4)]
private def pointsY : Fin 8 → Lattice :=
  ![(0, 0), (1, 0), (1, 2), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4)]

private def quadrant (slope : ℤ) (reverseX reverseT : Bool) : AddSubmonoid Lattice where
  carrier := {w | (if reverseX then w.1 ≤ 0 else 0 ≤ w.1) ∧
    (if reverseT then w.2 ≤ slope * w.1 else slope * w.1 ≤ w.2)}
  zero_mem' := by cases reverseX <;> cases reverseT <;> simp
  add_mem' := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h₁ h₂
    change (if reverseX then a ≤ 0 else 0 ≤ a) ∧
      (if reverseT then b ≤ slope * a else slope * a ≤ b) at h₁
    change (if reverseX then c ≤ 0 else 0 ≤ c) ∧
      (if reverseT then d ≤ slope * c else slope * c ≤ d) at h₂
    change (if reverseX then a + c ≤ 0 else 0 ≤ a + c) ∧
      (if reverseT then b + d ≤ slope * (a + c) else slope * (a + c) ≤ b + d)
    cases reverseX <;> cases reverseT <;> simp only [Bool.false_eq_true, if_false, if_true,
      mul_add] at h₁ h₂ ⊢ <;> omega

private instance (w : Lattice) (slope : ℤ) (sx st : Bool) :
    Decidable (w ∈ quadrant slope sx st) := by
  change Decidable ((if sx then w.1 ≤ 0 else 0 ≤ w.1) ∧
    (if st then w.2 ≤ slope * w.1 else slope * w.1 ≤ w.2))
  cases sx <;> cases st <;> infer_instance

private def xBasis (slope : ℤ) (reverseX : Bool) : Lattice :=
  if reverseX then (-1, -slope) else (1, slope)

private def tBasis (reverseT : Bool) : Lattice :=
  if reverseT then (0, -1) else (0, 1)

private theorem quadrant_le (slope : ℤ) (reverseX reverseT : Bool) (S : AddSubmonoid Lattice)
    (hx : xBasis slope reverseX ∈ S) (ht : tBasis reverseT ∈ S) :
    quadrant slope reverseX reverseT ≤ S := by
  rintro ⟨a, b⟩ hm
  let n := (if reverseX then -a else a).toNat
  let m := (if reverseT then slope * a - b else b - slope * a).toNat
  have h := S.add_mem (S.nsmul_mem hx n) (S.nsmul_mem ht m)
  convert h using 1
  change (a, b) = n • xBasis slope reverseX + m • tBasis reverseT
  change (if reverseX then a ≤ 0 else 0 ≤ a) ∧
    (if reverseT then b ≤ slope * a else slope * a ≤ b) at hm
  have hm₁ : 0 ≤ (if reverseX then -a else a) := by cases reverseX <;> simp_all
  have hm₂ : 0 ≤ (if reverseT then slope * a - b else b - slope * a) := by
    cases reverseT <;> simp_all
  have hn : (n : ℤ) = (if reverseX then -a else a) := Int.toNat_of_nonneg hm₁
  have hd : (m : ℤ) = (if reverseT then slope * a - b else b - slope * a) :=
    Int.toNat_of_nonneg hm₂
  cases reverseX <;> cases reverseT <;>
    apply Prod.ext <;>
    simp [xBasis, tBasis, hn, hd, mul_comm]

private theorem chart_eq_quadrant {ι : Type} (p : ι → Lattice) (i : ι)
    (slope : ℤ) (sx st : Bool)
    (h : ∀ j, p j - p i ∈ quadrant slope sx st)
    (a b : ι) (ha : p a - p i = xBasis slope sx) (hb : p b - p i = tBasis st) :
    chartMonoid p i = quadrant slope sx st := by
  rw [chartMonoid_eq_closure]
  apply le_antisymm
  · exact AddSubmonoid.closure_le.mpr (Set.range_subset_iff.mpr h)
  · apply quadrant_le
    · exact AddSubmonoid.subset_closure ⟨a, ha⟩
    · exact AddSubmonoid.subset_closure ⟨b, hb⟩

private theorem chartX0 : chartMonoid pointsX 0 = quadrant 0 false false := by
  refine chart_eq_quadrant _ _ _ _ _ (fun j => ?_) 2 1 (by decide) (by decide)
  fin_cases j <;> decide

private theorem chartX1 : chartMonoid pointsX 1 = quadrant 2 false true := by
  refine chart_eq_quadrant _ _ _ _ _ (fun j => ?_) 5 0 (by decide) (by decide)
  fin_cases j <;> decide

private theorem chartX2 : chartMonoid pointsX 2 = quadrant 0 true false := by
  refine chart_eq_quadrant _ _ _ _ _ (fun j => ?_) 0 3 (by decide) (by decide)
  fin_cases j <;> decide

private theorem chartX5 : chartMonoid pointsX 5 = quadrant 2 true true := by
  refine chart_eq_quadrant _ _ _ _ _ (fun j => ?_) 1 4 (by decide) (by decide)
  fin_cases j <;> decide

private theorem chartZ4 : chartMonoid pointsZ 4 = quadrant 0 true false := by
  refine chart_eq_quadrant _ _ _ _ _ (fun j => ?_) 1 5 (by decide) (by decide)
  fin_cases j <;> decide

private theorem chartZ8 : chartMonoid pointsZ 8 = quadrant 2 true true := by
  refine chart_eq_quadrant _ _ _ _ _ (fun j => ?_) 3 7 (by decide) (by decide)
  fin_cases j <;> decide

private theorem chartY3 : chartMonoid pointsY 3 = quadrant 0 true false := by
  refine chart_eq_quadrant _ _ _ _ _ (fun j => ?_) 1 4 (by decide) (by decide)
  fin_cases j <;> decide

private theorem chartY7 : chartMonoid pointsY 7 = quadrant 2 true true := by
  refine chart_eq_quadrant _ _ _ _ _ (fun j => ?_) 2 6 (by decide) (by decide)
  fin_cases j <;> decide

private def vertexMonoid (pinched : Bool) : AddSubmonoid Lattice where
  carrier := {w | 0 ≤ w.2 ∧ w.2 ≤ 2 * w.1 ∧ (pinched = true → w ≠ (1, 1))}
  zero_mem' := by
    change 0 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ 2 * 0 ∧ (pinched = true → ((0, 0) : Lattice) ≠ (1, 1))
    cases pinched <;> decide
  add_mem' := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨hb, hab, hp⟩ ⟨hd, hcd, hq⟩
    change 0 ≤ b + d ∧ b + d ≤ 2 * (a + c) ∧
      (pinched = true → (a + c, b + d) ≠ (1, 1))
    refine ⟨by omega, by omega, fun hpinch he => ?_⟩
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    change a + c = 1 at h₁
    change b + d = 1 at h₂
    by_cases ha : a = 0
    · exact hq hpinch (Prod.ext (by omega) (by omega))
    · exact hp hpinch (Prod.ext (by omega) (by omega))

private instance (w : Lattice) (pinched : Bool) : Decidable (w ∈ vertexMonoid pinched) :=
  inferInstanceAs (Decidable (0 ≤ w.2 ∧ w.2 ≤ 2 * w.1 ∧ (pinched = true → w ≠ (1, 1))))

private theorem vertexMonoid_le (pinched : Bool) (S : AddSubmonoid Lattice)
    (h10 : (1, 0) ∈ S) (h12 : (1, 2) ∈ S)
    (h11 : pinched = false → (1, 1) ∈ S) (h2 : ∀ b : ℤ, 0 ≤ b → b ≤ 4 → (2, b) ∈ S) :
    vertexMonoid pinched ≤ S := by
  rintro ⟨a, b⟩ h
  change 0 ≤ b ∧ b ≤ 2 * a ∧ (pinched = true → (a, b) ≠ (1, 1)) at h
  obtain ⟨hb, hab, hmiss⟩ := h
  lift a to ℕ using (by omega : 0 ≤ a)
  induction a generalizing b with
  | zero =>
      obtain rfl : b = 0 := by omega
      exact S.zero_mem
  | succ a ih =>
      by_cases ha : a = 0
      · subst a
        obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
        · exact h10
        · exact h11 (by cases pinched <;> simp_all)
        · exact h12
      by_cases ha' : a = 1
      · subst a
        exact h2 b hb (by omega)
      have ha2 : 2 ≤ a := by omega
      by_cases hs : b ≤ 2 * (a : ℤ)
      · have hb' := ih b hb hs (fun _ he => by
          have h := congrArg Prod.fst he
          change (a : ℤ) = 1 at h
          omega)
        convert S.add_mem hb' h10 using 1
        simp [Prod.mk_add_mk]
      · have hb' := ih (b - 2) (by omega) (by omega) (fun _ he => by
          have h := congrArg Prod.fst he
          change (a : ℤ) = 1 at h
          omega)
        convert S.add_mem hb' h12 using 1
        simp [Prod.mk_add_mk]

private theorem chartZ0 : chartMonoid pointsZ 0 = vertexMonoid false := by
  rw [chartMonoid_eq_closure]
  have mem (i : Fin 9) :
      pointsZ i - pointsZ 0 ∈ AddSubmonoid.closure (Set.range fun j => pointsZ j - pointsZ 0) :=
    AddSubmonoid.subset_closure ⟨i, rfl⟩
  apply le_antisymm
  · apply AddSubmonoid.closure_le.mpr
    rintro _ ⟨i, rfl⟩
    change pointsZ i - pointsZ 0 ∈ vertexMonoid false
    fin_cases i <;> decide
  · refine vertexMonoid_le _ _ (mem 1) (mem 3) (fun _ => mem 2) ?_
    intro b h₁ h₂
    obtain rfl | rfl | rfl | rfl | rfl :
        b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
    exacts [mem 4, mem 5, mem 6, mem 7, mem 8]

private theorem chartY0 : chartMonoid pointsY 0 = vertexMonoid true := by
  rw [chartMonoid_eq_closure]
  have mem (i : Fin 8) :
      pointsY i - pointsY 0 ∈ AddSubmonoid.closure (Set.range fun j => pointsY j - pointsY 0) :=
    AddSubmonoid.subset_closure ⟨i, rfl⟩
  apply le_antisymm
  · apply AddSubmonoid.closure_le.mpr
    rintro _ ⟨i, rfl⟩
    change pointsY i - pointsY 0 ∈ vertexMonoid true
    fin_cases i <;> decide
  · refine vertexMonoid_le _ _ (mem 1) (mem 2) (fun he => Bool.noConfusion he) ?_
    intro b h₁ h₂
    obtain rfl | rfl | rfl | rfl | rfl :
        b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
    exacts [mem 3, mem 4, mem 5, mem 6, mem 7]

private abbrev indicesX : Fin 4 → Fin 6 := ![0, 1, 2, 5]
private abbrev indicesZ : Fin 3 → Fin 9 := ![0, 4, 8]
private abbrev indicesY : Fin 3 → Fin 8 := ![0, 3, 7]

private theorem coordinate_sq {ι : Type*} (p : ι → Lattice) (i j k : ι)
    (h : p i + p i = p j + p k) :
    coordinate.{u} p i ^ 2 = coordinate p j * coordinate p k := by
  rw [pow_two, ← monomial_mul p, ← monomial_mul p]
  congr 1
  exact Subtype.ext (Prod.ext rfl h)

private theorem chartCover_eq_top {ι κ : Type} (p : ι → Lattice) (s : κ → ι)
    (hs : ∀ i, ∃ j k, p i + p i = p (s j) + p k) :
    (⨆ i, Proj.basicOpen (grading.{u} p) (coordinate p (s i))) = ⊤ := by
  apply top_unique
  rw [← Proj.iSup_basicOpen_eq_top _ (coordinate p) (coords_span_irrelevant p)]
  refine iSup_le fun i => ?_
  obtain ⟨j, k, h⟩ := hs i
  apply le_iSup_of_le j
  rw [← Proj.basicOpen_pow _ (f := coordinate p i) 2 (by decide), coordinate_sq p i (s j) k h,
    Proj.basicOpen_mul]
  exact inf_le_left

private def selectedCover {ι κ : Type} (p : ι → Lattice) (s : κ → ι)
    (hs : ∀ i, ∃ j k, p i + p i = p (s j) + p k) : (projectiveScheme.{u} p).OpenCover :=
  Scheme.Cover.mkOfCovers κ (fun i => Spec (CommRingCat.of (Chart.{u} p (s i))))
    (fun i => useChart p (s i)) (by
      intro x
      have h : x ∈ (⨆ i, Proj.basicOpen (grading.{u} p) (coordinate p (s i))) := by
        rw [chartCover_eq_top p s hs]
        trivial
      obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp h
      rw [← useChart_range] at hj
      obtain ⟨y, hy⟩ := hj
      exact ⟨j, y, hy⟩)
    (fun i => inferInstanceAs (IsOpenImmersion (useChart p (s i))))

private theorem coverDataX (i : Fin 6) :
    ∃ j k, pointsX i + pointsX i = pointsX (indicesX j) + pointsX k := by
  let j : Fin 6 → Fin 4 := ![0, 1, 2, 2, 3, 3]
  let k : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  refine ⟨j i, k i, ?_⟩
  fin_cases i <;> decide
private def coverX : (projectiveScheme.{u} pointsX).OpenCover :=
  selectedCover pointsX indicesX coverDataX

private theorem coverDataZ (i : Fin 9) :
    ∃ j k, pointsZ i + pointsZ i = pointsZ (indicesZ j) + pointsZ k := by
  let j : Fin 9 → Fin 3 := ![0, 0, 0, 0, 1, 1, 1, 2, 2]
  let k : Fin 9 → Fin 9 := ![0, 4, 6, 8, 4, 6, 8, 6, 8]
  refine ⟨j i, k i, ?_⟩
  fin_cases i <;> decide
private def coverZ : (projectiveScheme.{u} pointsZ).OpenCover :=
  selectedCover pointsZ indicesZ coverDataZ

private theorem coverDataY (i : Fin 8) :
    ∃ j k, pointsY i + pointsY i = pointsY (indicesY j) + pointsY k := by
  let j : Fin 8 → Fin 3 := ![0, 0, 0, 1, 1, 1, 2, 2]
  let k : Fin 8 → Fin 8 := ![0, 3, 7, 3, 5, 7, 5, 7]
  refine ⟨j i, k i, ?_⟩
  fin_cases i <;> decide
private def coverY : (projectiveScheme.{u} pointsY).OpenCover :=
  selectedCover pointsY indicesY coverDataY

private def chartMap {S T : AddSubmonoid Lattice} (h : S ≤ T) :
    AddMonoidAlgebra K.{u} S →ₐ[K.{u}] AddMonoidAlgebra K.{u} T :=
  AddMonoidAlgebra.mapDomainAlgHom _ _ (AddSubmonoid.inclusion h)

private theorem chartMap_comp {S T U : AddSubmonoid Lattice} (h : S ≤ T) (k : T ≤ U) :
    (chartMap.{u} k).comp (chartMap.{u} h) = chartMap.{u} (h.trans k) := by
  apply AddMonoidAlgebra.algHom_ext
  intro m
  change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.mapDomain _
    (AddMonoidAlgebra.single m 1)) = AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single m 1)
  simp only [AddMonoidAlgebra.mapDomain_single]
  · rfl
  · apply Subsingleton.elim

private theorem includeChart_comp {S T : AddSubmonoid Lattice} (h : S ≤ T) :
    (includeChart.{u} T).comp (chartMap.{u} h) = includeChart S := by
  apply AddMonoidAlgebra.algHom_ext
  intro m
  change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.mapDomain _
    (AddMonoidAlgebra.single m 1)) = AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single m 1)
  simp only [AddMonoidAlgebra.mapDomain_single]
  · rfl
  · apply Subsingleton.elim

private def chartMorphism {S T : AddSubmonoid Lattice} (h : S ≤ T) :
    Spec (CommRingCat.of (AddMonoidAlgebra K.{u} T)) ⟶
      Spec (CommRingCat.of (AddMonoidAlgebra K.{u} S)) :=
  Spec.map (CommRingCat.ofHom (chartMap.{u} h).toRingHom)

private theorem torusChart_comp_chartMorphism {ι κ : Type} (p : ι → Lattice) (q : κ → Lattice)
    (i : ι) (j : κ) (h : chartMonoid q j ≤ chartMonoid p i) :
    torusChart.{u} p i ≫ chartMorphism h = torusChart.{u} q j := by
  rw [torusChart, torusChart, chartMorphism, ← Spec.map_comp]
  exact congrArg (Spec.map ∘ CommRingCat.ofHom ∘ AlgHom.toRingHom) (includeChart_comp h)

private instance {ι : Type} (p : ι → Lattice) (i : ι) :
    IsDominant (torusChart.{u} p i) := by
  constructor
  change DenseRange (PrimeSpectrum.comap (includeChart.{u} (chartMonoid p i)).toRingHom)
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
  have h : Function.Injective (includeChart.{u} (chartMonoid p i)).toRingHom :=
    AddMonoidAlgebra.mapDomain_injective Subtype.val_injective
  rw [(RingHom.injective_iff_ker_eq_bot _).mp h]
  exact bot_le

set_option maxHeartbeats 1000000 in
private theorem glueChart_compatibility {ι κ σ : Type} (p : ι → Lattice) (q : κ → Lattice)
    (s : σ → ι) (t : σ → κ)
    (h : ∀ i, chartMonoid q (t i) ≤ chartMonoid p (s i)) (i j : σ) :
    pullback.fst (useChart.{u} p (s i)) (useChart p (s j)) ≫
        chartMorphism (h i) ≫ useChart q (t i) =
      pullback.snd (useChart.{u} p (s i)) (useChart p (s j)) ≫
        chartMorphism (h j) ≫ useChart q (t j) := by
  let a := useChart.{u} p (s i)
  let b := useChart.{u} p (s j)
  let v := pullback.lift (f := a) (g := b) (torusChart p (s i)) (torusChart p (s j))
    (torusChart_agrees p (s i) (s j))
  have hi : IsDominant (v ≫ pullback.fst a b) := by
    dsimp only [v]
    rw [pullback.lift_fst]
    infer_instance
  have : IsDominant v := IsDominant.of_comp_of_isOpenImmersion v (pullback.fst a b)
  have : IsReduced (pullback a b) :=
    isReduced_of_isOpenImmersion (pullback.fst a b)
  apply AlgebraicGeometry.ext_of_isDominant v
  change v ≫ pullback.fst a b ≫ _ = v ≫ pullback.snd a b ≫ _
  rw [← Category.assoc, ← Category.assoc v, show v ≫ pullback.fst a b =
      torusChart p (s i) from pullback.lift_fst ..,
    show v ≫ pullback.snd a b = torusChart p (s j) from pullback.lift_snd ..,
    ← Category.assoc, ← Category.assoc (torusChart p (s j)),
    torusChart_comp_chartMorphism, torusChart_comp_chartMorphism]
  exact torusChart_agrees q _ _

private def glueCharts {ι κ σ : Type} (p : ι → Lattice) (q : κ → Lattice)
    (s : σ → ι) (t : σ → κ) (hs : ∀ i, ∃ j k, p i + p i = p (s j) + p k)
    (h : ∀ i, chartMonoid q (t i) ≤ chartMonoid p (s i)) :
    projectiveScheme.{u} p ⟶ projectiveScheme.{u} q :=
  (selectedCover p s hs).glueMorphisms
    (fun i => chartMorphism (h i) ≫ useChart q (t i))
    (glueChart_compatibility p q s t h)

private theorem useChart_glueCharts {ι κ σ : Type} (p : ι → Lattice) (q : κ → Lattice)
    (s : σ → ι) (t : σ → κ) (hs : ∀ i, ∃ j k, p i + p i = p (s j) + p k)
    (h : ∀ i, chartMonoid q (t i) ≤ chartMonoid p (s i)) (i : σ) :
    useChart.{u} p (s i) ≫ glueCharts p q s t hs h =
      chartMorphism (h i) ≫ useChart q (t i) :=
  (selectedCover p s hs).ι_glueMorphisms _ _ i

private abbrev contractionTargets : Fin 4 → Fin 9 := ![0, 0, 4, 8]

private theorem contractionInclusion (i : Fin 4) :
    chartMonoid pointsZ (contractionTargets i) ≤ chartMonoid pointsX (indicesX i) := by
  fin_cases i
  · change chartMonoid pointsZ 0 ≤ chartMonoid pointsX 0
    rw [chartZ0, chartX0]
    rintro ⟨a, b⟩ ⟨hb, hab, -⟩
    show (a, b) ∈ quadrant 0 false false
    simp only [quadrant, AddSubmonoid.mem_mk, Bool.false_eq_true, if_false, zero_mul]
    exact ⟨by dsimp at *; omega, hb⟩
  · change chartMonoid pointsZ 0 ≤ chartMonoid pointsX 1
    rw [chartZ0, chartX1]
    rintro ⟨a, b⟩ ⟨hb, hab, -⟩
    exact ⟨by dsimp at *; omega, hab⟩
  · change chartMonoid pointsZ 4 ≤ chartMonoid pointsX 2
    rw [chartZ4, chartX2]
  · change chartMonoid pointsZ 8 ≤ chartMonoid pointsX 5
    rw [chartZ8, chartX5]

private theorem pinchInclusion (i : Fin 3) :
    chartMonoid pointsY (indicesY i) ≤ chartMonoid pointsZ (indicesZ i) := by
  fin_cases i
  · change chartMonoid pointsY 0 ≤ chartMonoid pointsZ 0
    rw [chartY0, chartZ0]
    rintro ⟨a, b⟩ ⟨hb, hab, -⟩
    exact ⟨hb, hab, fun he => Bool.noConfusion he⟩
  · change chartMonoid pointsY 3 ≤ chartMonoid pointsZ 4
    rw [chartY3, chartZ4]
  · change chartMonoid pointsY 7 ≤ chartMonoid pointsZ 8
    rw [chartY7, chartZ8]

private def contraction : projectiveScheme.{u} pointsX ⟶ projectiveScheme.{u} pointsZ :=
  glueCharts pointsX pointsZ indicesX contractionTargets coverDataX contractionInclusion

private def pinch : projectiveScheme.{u} pointsZ ⟶ projectiveScheme.{u} pointsY :=
  glueCharts pointsZ pointsY indicesZ indicesY coverDataZ pinchInclusion

private def chartRatioExponent {ι : Type} (p : ι → Lattice) (i j : ι) : chartMonoid p i :=
  chartShift p i (generator p j)

private abbrev chartRatio {ι : Type} (p : ι → Lattice) (i j : ι) : Chart.{u} p i :=
  AddMonoidAlgebra.single (chartRatioExponent p i j) 1

private theorem chartPreimage {ι : Type} (p : ι → Lattice) (i j : ι) :
    useChart.{u} p i ⁻¹ᵁ Proj.basicOpen (grading p) (coordinate p j) =
      PrimeSpectrum.basicOpen (chartRatio.{u} p i j) := by
  change (Spec.map (CommRingCat.ofHom (awayToChart p i)) ≫
    Proj.awayι _ _ (coordinate_homogeneous p i) Nat.one_pos) ⁻¹ᵁ _ = _
  rw [Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen _ _ Nat.one_pos (coordinate_homogeneous p j)
    Nat.one_pos, SpecMap_preimage_basicOpen]
  congr 1
  let e := Away.isLocalizationElem (coordinate_homogeneous.{u} p i) (coordinate_homogeneous p j)
  change awayToChart p i e = _
  unfold e HomogeneousLocalization.Away.isLocalizationElem
  simp only [pow_one, awayToChart_mk]
  exact AddMonoidAlgebra.mapDomain_single

private theorem chartPreimage_map {ι κ : Type} (p : ι → Lattice) (q : κ → Lattice)
    (i : ι) (j k : κ) (h : chartMonoid q j ≤ chartMonoid p i) :
    (chartMorphism.{u} h ≫ useChart q j) ⁻¹ᵁ Proj.basicOpen (grading q) (coordinate q k) =
      PrimeSpectrum.basicOpen
        (AddMonoidAlgebra.single (AddSubmonoid.inclusion h (chartRatioExponent q j k)) 1) := by
  rw [Scheme.Hom.comp_preimage, chartPreimage]
  unfold chartMorphism
  rw [SpecMap_preimage_basicOpen]
  congr 1
  exact AddMonoidAlgebra.mapDomain_single

private theorem opens_ext_from_cover {X : Scheme.{u}} (C : X.OpenCover) (U V : X.Opens)
    (h : ∀ i, C.f i ⁻¹ᵁ U = C.f i ⁻¹ᵁ V) : U = V := by
  ext x
  obtain ⟨i, y, rfl⟩ := C.exists_eq x
  exact SetLike.ext_iff.mp (h i) y

private theorem pinch_preimage (j : Fin 3) :
    pinch.{u} ⁻¹ᵁ Proj.basicOpen (grading pointsY) (coordinate pointsY (indicesY j)) =
      Proj.basicOpen (grading pointsZ) (coordinate pointsZ (indicesZ j)) := by
  apply opens_ext_from_cover coverZ
  intro i
  change Fin 3 at i
  change useChart pointsZ (indicesZ i) ⁻¹ᵁ _ = useChart pointsZ (indicesZ i) ⁻¹ᵁ _
  rw [← Scheme.Hom.comp_preimage, pinch, useChart_glueCharts, chartPreimage_map, chartPreimage]
  congr 2
  apply Subtype.ext
  change pointsY (indicesY j) - (1 : ℕ) • pointsY (indicesY i) =
    pointsZ (indicesZ j) - (1 : ℕ) • pointsZ (indicesZ i)
  have hh (k : Fin 3) : pointsY (indicesY k) = pointsZ (indicesZ k) := by
    fin_cases k <;> decide
  rw [hh i, hh j]

private theorem pinch_chartSquare (i : Fin 3) :
    IsPullback (chartMorphism.{u} (pinchInclusion i)) (useChart pointsZ (indicesZ i))
      (useChart pointsY (indicesY i)) pinch := by
  apply IsOpenImmersion.isPullback
  · exact useChart_glueCharts pointsZ pointsY indicesZ indicesY _ _ i
  · rw [useChart_range, useChart_range, pinch_preimage]

private theorem chartMap_finite_single {S T : AddSubmonoid Lattice} (h : S ≤ T) (m : T)
    (hm : ∀ d : T, d = m ∨ d.val ∈ S) :
    (chartMap.{u} h).toRingHom.Finite := by
  classical
  let R := AddMonoidAlgebra K.{u} S
  let B := AddMonoidAlgebra K.{u} T
  let ψ : R →+* B := (chartMap h).toRingHom
  let : Algebra R B := ψ.toAlgebra
  change Module.Finite R B
  let z : B := AddMonoidAlgebra.single m 1
  let N := Submodule.span R ({1, z} : Set B)
  refine ⟨⟨{1, z}, ?_⟩⟩
  rw [Finset.coe_insert, Finset.coe_singleton]
  change N = ⊤
  rw [← top_le_iff]
  intro f _
  refine AddMonoidAlgebra.induction f N.zero_mem ?_
  intro d c f _ _ hf
  apply N.add_mem _ hf
  rcases hm d with rfl | hd
  · have h1 : z ∈ N := Submodule.subset_span (by simp)
    have hs := N.smul_mem (algebraMap K.{u} R c) h1
    change chartMap.{u} h (algebraMap K.{u} R c) * z ∈ N at hs
    rw [(chartMap.{u} h).commutes c] at hs
    change AddMonoidAlgebra.single (0 : T) c * AddMonoidAlgebra.single d 1 ∈ N at hs
    rwa [AddMonoidAlgebra.single_mul_single, zero_add, mul_one] at hs
  · have hs := N.smul_mem (AddMonoidAlgebra.single ⟨d.val, hd⟩ c)
      (Submodule.subset_span (by simp) : (1 : B) ∈ N)
    change ψ (AddMonoidAlgebra.single ⟨d.val, hd⟩ c) * 1 ∈ N at hs
    rw [mul_one] at hs
    change AddMonoidAlgebra.mapDomain (AddSubmonoid.inclusion h)
      (AddMonoidAlgebra.single ⟨d.val, hd⟩ c) ∈ N at hs
    rwa [AddMonoidAlgebra.mapDomain_single] at hs

private theorem chartMap_bijective {S T : AddSubmonoid Lattice} (h : S ≤ T) (e : S = T) :
    Function.Bijective (chartMap.{u} h).toRingHom := by
  subst T
  suffices chartMap.{u} h = AlgHom.id K.{u} (AddMonoidAlgebra K.{u} S) by
    rw [this]
    exact Function.bijective_id
  apply AddMonoidAlgebra.algHom_ext
  · intro m
    change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single m 1) = _
    rw [AddMonoidAlgebra.mapDomain_single]
    rfl
  · apply Subsingleton.elim

private theorem pinch_chart_finite (i : Fin 3) :
    IsFinite (chartMorphism.{u} (pinchInclusion i)) := by
  rw [chartMorphism, IsFinite.SpecMap_iff]
  fin_cases i
  · change (chartMap.{u} (pinchInclusion 0)).toRingHom.Finite
    let m : chartMonoid pointsZ 0 := ⟨(1, 1), by rw [chartZ0]; decide⟩
    apply chartMap_finite_single _ m
    intro d
    by_cases hd : d.val = (1, 1)
    · exact Or.inl (Subtype.ext hd)
    · right
      have hh := d.property
      change (d.val : Lattice) ∈ chartMonoid pointsY 0
      have hZ := Eq.mp (congrArg (fun S : AddSubmonoid Lattice => d.val ∈ S) chartZ0) hh
      replace hh := hZ
      rw [chartY0]
      exact ⟨hh.1, hh.2.1, fun _ => hd⟩
  · apply RingHom.Finite.of_surjective
    exact (chartMap_bijective (pinchInclusion 1) (chartY3.trans chartZ4.symm)).2
  · apply RingHom.Finite.of_surjective
    exact (chartMap_bijective (pinchInclusion 2) (chartY7.trans chartZ8.symm)).2

private theorem pinch_not_iso : ¬ IsIso pinch.{u} := by
  intro hh
  have hi := pinch_chartSquare.{u} 0
  have he : IsIso (chartMorphism.{u} (pinchInclusion 0)) :=
    (MorphismProperty.isomorphisms Scheme).of_isPullback hi.flip hh
  have hr : IsIso (CommRingCat.ofHom (chartMap.{u} (pinchInclusion 0)).toRingHom) := by
    have : IsIso (Scheme.Spec.map
      (CommRingCat.ofHom (chartMap.{u} (pinchInclusion 0)).toRingHom).op) := he
    have : IsIso (CommRingCat.ofHom (chartMap.{u} (pinchInclusion 0)).toRingHom).op :=
      isIso_of_fully_faithful Scheme.Spec _
    exact isIso_of_op _
  have hs := ((ConcreteCategory.isIso_iff_bijective _).mp hr).2
  let m : chartMonoid pointsZ (indicesZ 0) := ⟨(1, 1), by
    change ((1, 1) : Lattice) ∈ chartMonoid pointsZ 0
    rw [chartZ0]
    decide⟩
  obtain ⟨f, hf⟩ := hs (AddMonoidAlgebra.single m (1 : K.{u}))
  have hc := congrArg (fun (a : Chart.{u} pointsZ 0) => a.coeff m) hf
  change (Finsupp.mapDomain (AddSubmonoid.inclusion (pinchInclusion 0)) f.coeff) m =
    (AddMonoidAlgebra.single m (1 : K.{u})).coeff m at hc
  have hmiss : m ∉ Set.range (AddSubmonoid.inclusion (pinchInclusion 0)) := by
    rintro ⟨a, ha⟩
    have he : a.val = ((1, 1) : Lattice) := congrArg Subtype.val ha
    have h : ((1, 1) : Lattice) ∈ chartMonoid pointsY 0 := he ▸ a.property
    rw [chartY0] at h
    exact h.2.2 rfl rfl
  rw [Finsupp.mapDomain_of_notMem_range _ _ hmiss, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_pos rfl] at hc
  exact zero_ne_one hc

private theorem monomialOpen_le {S : AddSubmonoid Lattice} (a b : S) (n : ℕ)
    (hn : 0 < n) (h : n • a.val - b.val ∈ S) :
    PrimeSpectrum.basicOpen (AddMonoidAlgebra.single a (1 : K.{u})) ≤
      PrimeSpectrum.basicOpen (AddMonoidAlgebra.single b (1 : K.{u})) := by
  rw [← PrimeSpectrum.basicOpen_pow _ n hn, PrimeSpectrum.basicOpen_le_basicOpen_iff]
  apply Ideal.le_radical
  apply Ideal.mem_span_singleton.mpr
  refine ⟨AddMonoidAlgebra.single ⟨n • a.val - b.val, h⟩ 1, ?_⟩
  rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
  congr 1
  apply Subtype.ext
  change n • a.val = b.val + (n • a.val - b.val)
  abel

private theorem monomialOpen_eq {S : AddSubmonoid Lattice} (a b : S)
    (h : (4 : ℕ) • a.val - b.val ∈ S) (k : (4 : ℕ) • b.val - a.val ∈ S) :
    PrimeSpectrum.basicOpen (AddMonoidAlgebra.single a (1 : K.{u})) =
      PrimeSpectrum.basicOpen (AddMonoidAlgebra.single b (1 : K.{u})) :=
  le_antisymm (monomialOpen_le a b 4 (by decide) h) (monomialOpen_le b a 4 (by decide) k)

private theorem chartRatio_self {ι : Type} (p : ι → Lattice) (i : ι) :
    chartRatio.{u} p i i = 1 := by
  change AddMonoidAlgebra.single (chartShift p i (generator p i)) 1 = 1
  rw [chartShift_generator, ← AddMonoidAlgebra.one_def]

private theorem contraction_preimage_outer (j : Bool) :
    contraction.{u} ⁻¹ᵁ Proj.basicOpen (grading pointsZ) (coordinate pointsZ (if j then 8 else 4)) =
      Proj.basicOpen (grading pointsX) (coordinate pointsX (if j then 5 else 2)) := by
  apply opens_ext_from_cover coverX
  intro i
  change Fin 4 at i
  change useChart pointsX (indicesX i) ⁻¹ᵁ _ = useChart pointsX (indicesX i) ⁻¹ᵁ _
  rw [← Scheme.Hom.comp_preimage, contraction, useChart_glueCharts, chartPreimage_map, chartPreimage]
  apply monomialOpen_eq
  all_goals
    cases j <;> fin_cases i
    all_goals
      first
      | change _ ∈ chartMonoid pointsX 0
        rw [chartX0]
        exact of_decide_eq_true rfl
      | change _ ∈ chartMonoid pointsX 1
        rw [chartX1]
        exact of_decide_eq_true rfl
      | change _ ∈ chartMonoid pointsX 2
        rw [chartX2]
        exact of_decide_eq_true rfl
      | change _ ∈ chartMonoid pointsX 5
        rw [chartX5]
        exact of_decide_eq_true rfl

private def quadrantParam (slope : ℤ) (sx st : Bool) : (ℕ × ℕ) →+ quadrant slope sx st where
  toFun n := ⟨n.1 • xBasis slope sx + n.2 • tBasis st, by
    apply AddSubmonoid.add_mem _ (AddSubmonoid.nsmul_mem _ ?_ _) (AddSubmonoid.nsmul_mem _ ?_ _)
    · cases sx <;> cases st <;> simp [quadrant, xBasis]
    · cases sx <;> cases st <;> simp [quadrant, tBasis]⟩
  map_zero' := Subtype.ext (by simp)
  map_add' m n := Subtype.ext (by
    change (m.1 + n.1) • xBasis slope sx + (m.2 + n.2) • tBasis st = _
    rw [add_nsmul, add_nsmul]
    change _ = (m.1 • xBasis slope sx + m.2 • tBasis st) +
      (n.1 • xBasis slope sx + n.2 • tBasis st)
    abel)

private theorem quadrantParam_injective (slope : ℤ) (sx st : Bool) :
    Function.Injective (quadrantParam slope sx st) := by
  intro a b h
  have hx := congrArg (fun d => d.val.1) h
  have ht := congrArg (fun d => d.val.2) h
  cases sx <;> cases st <;> simp [quadrantParam, xBasis, tBasis] at hx ht <;>
    apply Prod.ext <;> (first | exact hx | rw [hx] at ht; omega)

private theorem quadrantParam_surjective (slope : ℤ) (sx st : Bool) :
    Function.Surjective (quadrantParam slope sx st) := by
  rintro ⟨⟨a, b⟩, hm⟩
  let n := (if sx then -a else a).toNat
  let m := (if st then slope * a - b else b - slope * a).toNat
  refine ⟨(n, m), Subtype.ext ?_⟩
  change n • xBasis slope sx + m • tBasis st = (a, b)
  change (if sx then a ≤ 0 else 0 ≤ a) ∧
    (if st then b ≤ slope * a else slope * a ≤ b) at hm
  have hn : (n : ℤ) = (if sx then -a else a) :=
    Int.toNat_of_nonneg (by cases sx <;> simp_all)
  have hm' : (m : ℤ) = (if st then slope * a - b else b - slope * a) :=
    Int.toNat_of_nonneg (by cases st <;> simp_all)
  cases sx <;> cases st <;> apply Prod.ext <;> simp [xBasis, tBasis, hn, hm', mul_comm]

private def finTwoMonoidEquiv : (Fin 2 →₀ ℕ) ≃+ (ℕ × ℕ) where
  toEquiv := finTwoArrowEquiv' ℕ
  map_add' _ _ := rfl

private theorem quadrant_smooth (slope : ℤ) (sx st : Bool) :
    Algebra.Smooth K.{u} (AddMonoidAlgebra K.{u} (quadrant slope sx st)) := by
  have : Algebra.Smooth K.{u} (AddMonoidAlgebra K.{u} (Fin 2 →₀ ℕ)) :=
    (show Algebra.Smooth K.{u} (MvPolynomial (Fin 2) K.{u}) from ⟨inferInstance, inferInstance⟩)
  exact Algebra.Smooth.of_equiv <| AddMonoidAlgebra.domCongr K.{u} K.{u}
    (finTwoMonoidEquiv.trans (AddEquiv.ofBijective (quadrantParam slope sx st)
      ⟨quadrantParam_injective slope sx st, quadrantParam_surjective slope sx st⟩))

private theorem proj_integral {ι σ : Type} (p : ι → Lattice) (s : σ → ι)
    (hs : ∀ i, ∃ j k, p i + p i = p (s j) + p k) (i : ι) :
    IsIntegral (projectiveScheme.{u} p) := by
  let f := AddMonoidAlgebra.mapDomainAlgHom K.{u} K.{u} (coordinateMonoid p).subtype
  have hdom : IsDomain (Coord.{u} p) :=
    Function.Injective.isDomain f (AddMonoidAlgebra.mapDomain_injective Subtype.val_injective)
  have : ∀ i, IsReduced ((selectedCover.{u} p s hs).X i) := by
    intro i
    change IsReduced (Spec (CommRingCat.of (Chart.{u} p (s i))))
    infer_instance
  have hred : IsReduced (projectiveScheme.{u} p) :=
    IsReduced.of_openCover _ (selectedCover p s hs)
  let x : ProjectiveSpectrum (grading.{u} p) :=
    { asHomogeneousIdeal := ⊥
      isPrime := Ideal.isPrime_bot
      not_irrelevant_le := by
        intro he
        have hmem := HomogeneousIdeal.mem_irrelevant_of_mem (grading.{u} p) Nat.one_pos
          (coordinate_homogeneous p i)
        have hh := he hmem
        exact AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero (Ideal.mem_bot.mp hh) }
  have hirr : IrreducibleSpace (projectiveScheme.{u} p) := by
    rw [irreducibleSpace_def]
    have hu : closure ({x} : Set (ProjectiveSpectrum (grading.{u} p))) = Set.univ := by
      refine Set.eq_univ_of_forall fun y => (ProjectiveSpectrum.le_iff_mem_closure _ x y).mp ?_
      change (⊥ : HomogeneousIdeal (grading.{u} p)) ≤ y.asHomogeneousIdeal
      exact bot_le
    change IsIrreducible (Set.univ : Set (ProjectiveSpectrum (grading.{u} p)))
    rw [← hu]
    exact isIrreducible_singleton.closure
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end SteinCounterexample
