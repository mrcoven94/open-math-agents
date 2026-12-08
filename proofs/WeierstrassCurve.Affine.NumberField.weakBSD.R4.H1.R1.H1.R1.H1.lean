import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H1_R1
import Mathlib


/-! Hasse–Weil continuation for degree-one number fields and CM j-invariants. -/

noncomputable section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7228037465ed5627b50dadee03aecc5d05c1429/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2.H2.R1.lean (via LTS Wiki)

namespace LaplaceCMModel

def H1 : Prop := ∀ B : ℤ, B ≠ 0 →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • (⟨0, 0, 0, 0, B⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) = W'.map (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) ∧
          (∀ p r : ℕ, p.Prime → ¬ p ∣ N →
            a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r)) ∧
          (∀ p r : ℕ, p.Prime → p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1)))) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ)

def H2 : Prop := ∀ A : ℤ, A ≠ 0 →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • (⟨0, 0, 0, A, 0⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) = W'.map (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) ∧
          (∀ p r : ℕ, p.Prime → ¬ p ∣ N →
            a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r)) ∧
          (∀ p r : ℕ, p.Prime → p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1)))) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ)


end LaplaceCMModel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7228037465ed5627b50dadee03aecc5d05c1429/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2.H2.R1.H2.lean (via LTS Wiki)

/-
Modularity of the curves y^2 = x^3 + A x (complex multiplication by the Gaussian integers), in the
coefficient form of step H2 of the reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2.H2.R1.

W' is the given model, the level is N = 4 m^2 with m = 8 |A|, and the cusp form is the theta series
f = sum b(n) q^n of the Hecke character chi of the curve, b(n) = (1/4) sum of chi(z) z over the Gaussian
integers z of norm n. The file has three parts.

Part 1 (namespaces OMAACM, OMAACM2, OMAACM8, OMAATW, OMAAQR, OMAStepA): the arithmetic. The number of
points of y^2 = x^3 + A x modulo a prime p not dividing 2 A is p + 1 - b(p) (Jacobsthal sums and the
quartic residue symbol of A); the quartic reciprocity law and its supplements, proved from the Gauss
and Jacobi sums of Mathlib, make this symbol a character modulo 8 |A|; chi takes the value (-1/k) at
the rational integers k prime to m; b is multiplicative and satisfies the Hecke relations at the
primes not dividing m and vanishes at the powers of the primes dividing m. The conclusion
OMAStepA.main_of_theta is the step, with the existence of the cusp form as a hypothesis.

Part 2 (namespace OMAStep): the analysis, Hecke's theorem for the Gaussian integers. The theta series
of a weight on Z^2, periodic modulo m, that picks up (-1/d) when its argument is multiplied by a
rational integer d prime to m, is a cusp form of weight 2 on Gamma0(4 m^2). It rests on one
inversion formula (two-dimensional, with characteristic), obtained from the functional equations of
the two-variable Jacobi theta function of Mathlib and of its derivative; for an element of
Gamma0(4 m^2) the sum is split modulo m d, the Fourier transform factors by the Chinese remainder
theorem, the square of the quadratic Gauss sum modulo d is (-1/d) d, and what remains does not
depend on the element. The same computation at every element of SL(2, Z) gives the vanishing at
the cusps.

Part 3 (namespace OMAStepB): the two parts are put together.

Provenance. Part 1 is the arithmetic of my proof of the step
WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H2.R1.H1 of this repository, without the
L-function (no minimal model, no local factor: the statement here is about point counts of the given
model). Part 2 is my proof of the step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H2.R1.H2
of this repository, with the level made explicit in its last theorem. Only Mathlib is used.
-/

/-
Part C of the step WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2.H2.R1.H2 (modularity of the curves
y^2 = x^3 + A x in coefficient form): everything except the cusp form. The final statement is
OMAStepA.main_of_theta: if the theta series of every Gaussian Hecke character of infinity type
one, modulo m with 4 dividing m, is a cusp form of weight two on Gamma0 (N) for some N with the
same prime divisors as m (hypothesis theta), then the step holds.

Outline. The model is the given one, W' = (y^2 = x^3 + A x). The character modulo m = 8 |A| is
chi (unit * alpha) = unit^(-1) * leadH_eps A (alpha), where alpha = u + v i with u = 1 mod 4 and
v even, and leadH_eps A is the quartic Hecke character of A: a function on the Gaussian
integers with values in 0, 1, i, -1, -i that is multiplicative, periodic of period 8 |A|, zero at
the primes dividing A, and equal to the inverse of the quartic residue symbol of A at the
Gaussian primes (namespace OMAAQR; the quartic reciprocity law for a rational prime and a
Gaussian prime is proved with the Gauss and Jacobi sums of Mathlib, in characteristic q). The
coefficients b (n) = (sum of chi (z) * z over the z of norm n) / 4 are the sums of
leadH_eps A (alpha) * alpha over the alpha of norm n; they are multiplicative, vanish at the
powers of the primes dividing m, satisfy the recursion at the powers of the other primes, and at
a prime p not dividing m the coefficient is p + 1 minus the number of points of the curve modulo
p (Jacobsthal sums, namespaces OMAACM, OMAACM2, OMAACM8; no L-function is involved).

Namespaces: OMAACM, OMAACM2, OMAACM8, OMAATW, OMAAQR (lemmas of our library, cut down to what
main_of_theta needs) and OMAStepA (the character modulo m and the statement).
-/

namespace OMAACM

/-- The same equation over the integers. Its discriminant is `2 ^ 12`. -/
abbrev W4 : WeierstrassCurve ℤ := ⟨0, 0, 0, -4, 0⟩
end OMAACM

section cmC_piece

namespace OMAACM

section Generic
variable {α : Type*} [DecidableEq α]

/-- If a finite set is the disjoint union of blocks (given by a block function `orb`) whose
cardinalities are all divisible by `k`, then its cardinality is divisible by `k`. -/
theorem cmC_dvd_card_of_blocks (s : Finset α) (orb : α → Finset α) (k : ℕ)
    (hmem : ∀ x ∈ s, x ∈ orb x)
    (hsub : ∀ x ∈ s, orb x ⊆ s)
    (heq : ∀ x ∈ s, ∀ y ∈ orb x, orb y = orb x)
    (hcard : ∀ x ∈ s, k ∣ (orb x).card) : k ∣ s.card := by
  rw [Finset.card_eq_sum_card_image orb s]
  apply Finset.dvd_sum
  intro b hb
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
  have key : s.filter (fun a => orb a = orb x) = orb x := by
    ext y
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hy, hyx⟩
      rw [← hyx]
      exact hmem y hy
    · intro hy
      exact ⟨hsub x hx hy, heq x hx y hy⟩
  rw [key]
  exact hcard x hx

/-- Let `n` and `t` be two commuting involutions preserving a finite set `s`, such that `n` and
`n ∘ t` have no fixed point in `s`. Then the number of elements of `s` which are not fixed by `t`
is divisible by `4`: these elements are partitioned into the orbits `{x, n x, t x, n (t x)}`. -/
theorem cmC_four_dvd_card_filter (s : Finset α) (n t : α → α)
    (hn : ∀ x, n (n x) = x) (ht : ∀ x, t (t x) = x) (hnt : ∀ x, t (n x) = n (t x))
    (hns : ∀ x ∈ s, n x ∈ s) (hts : ∀ x ∈ s, t x ∈ s)
    (h1 : ∀ x ∈ s, n x ≠ x) (h3 : ∀ x ∈ s, n (t x) ≠ x) :
    4 ∣ (s.filter (fun x => ¬ t x = x)).card := by
  apply cmC_dvd_card_of_blocks _ (fun x => {x, n x, t x, n (t x)})
  · intro x _
    exact Finset.mem_insert_self _ _
  · intro x hx y hy
    rw [Finset.mem_filter] at hx ⊢
    obtain ⟨hxs, hxt⟩ := hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨hxs, hxt⟩
    · refine ⟨hns _ hxs, ?_⟩
      rw [hnt]
      intro h
      apply hxt
      have h' := congrArg n h
      rwa [hn, hn] at h'
    · refine ⟨hts _ hxs, ?_⟩
      rw [ht]
      exact fun h => hxt h.symm
    · refine ⟨hns _ (hts _ hxs), ?_⟩
      rw [hnt, ht]
      intro h
      apply hxt
      have h' := congrArg n h
      rw [hn, hn] at h'
      exact h'.symm
  · intro x _ y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · rfl
    · ext z
      simp only [hn, hnt, Finset.mem_insert, Finset.mem_singleton]
      tauto
    · ext z
      simp only [ht, Finset.mem_insert, Finset.mem_singleton]
      tauto
    · ext z
      simp only [hn, hnt, ht, Finset.mem_insert, Finset.mem_singleton]
      tauto
  · intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxs, hxt⟩ := hx
    have e : ({x, n x, t x, n (t x)} : Finset α).card = 4 := by
      rw [Finset.card_eq_four]
      refine ⟨x, n x, t x, n (t x), ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · exact fun h => h1 x hxs h.symm
      · exact fun h => hxt h.symm
      · exact fun h => h3 x hxs h.symm
      · intro h
        apply h3 x hxs
        rw [← h, hn]
      · intro h
        apply hxt
        have h' := congrArg n h
        rw [hn, hn] at h'
        exact h'.symm
      · exact fun h => h1 (t x) (hts x hxs) h.symm
    rw [e]

/-- In a field, if a nonzero square times `a` is a square then `a` is a square. -/
theorem cmC_isSquare_of_sq_mul_eq_sq {F : Type*} [Field F] {a c r : F} (hc : c ≠ 0)
    (h : c ^ 2 * a = r ^ 2) : IsSquare a := by
  refine ⟨r / c, ?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hc hc)]
  linear_combination h
end Generic

section Field
variable (p : ℕ) [Fact p.Prime]

/-- `2` is nonzero modulo a prime `p` with `p % 4 = 1`. -/
theorem cmC_two_ne_zero (hp : p % 4 = 1) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  have h3 := Nat.le_of_dvd (by norm_num) h2
  have h4 := (Fact.out : p.Prime).two_le
  omega

/-- `4` is nonzero modulo a prime `p` with `p % 4 = 1`. -/
theorem cmC_four_ne_zero (hp : p % 4 = 1) : (4 : ZMod p) ≠ 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := cmC_two_ne_zero p hp
  have h : (4 : ZMod p) = 2 * 2 := by norm_num
  rw [h]
  exact mul_ne_zero h2 h2

/-- There is a square root of `-1` modulo a prime `p` with `p % 4 = 1`. -/
theorem cmC_exists_sq_eq_neg_one (hp : p % 4 = 1) : ∃ i : ZMod p, i ^ 2 = -1 ∧ i ≠ 0 := by
  have h := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  obtain ⟨r, hr⟩ := h
  have hr2 : r ^ 2 = -1 := by rw [hr]; ring
  refine ⟨r, hr2, ?_⟩
  rintro rfl
  have h1 : (1 : ZMod p) = 0 := by linear_combination hr2
  exact one_ne_zero h1

/-- Over `ZMod p` every solution of the equation is a nonsingular point. -/
theorem cmC_nonsingular_iff (hp : p % 4 = 1) (x y : ZMod p) :
    (W4.map (Int.castRingHom (ZMod p))).toAffine.Nonsingular x y ↔ y ^ 2 = x ^ 3 - 4 * x := by
  have h2 : (2 : ZMod p) ≠ 0 := cmC_two_ne_zero p hp
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  simp only [WeierstrassCurve.map_a₁, eq_intCast, Int.cast_zero, zero_mul, add_zero,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₄, Int.reduceNeg,
    Int.cast_neg, Int.cast_ofNat, neg_mul, WeierstrassCurve.map_a₆, mul_zero, ne_eq, sub_zero]
  constructor
  · rintro ⟨h, _⟩
    rw [h]
    ring
  · intro h
    refine ⟨by rw [h]; ring, ?_⟩
    by_cases hy : y = 0
    · left
      intro h0
      subst hy
      have h32 : (2 : ZMod p) ^ 5 = 0 := by
        linear_combination 9 * x * h - (3 * x ^ 2 - 8) * h0
      exact pow_ne_zero 5 h2 h32
    · right
      intro h'
      apply hy
      have h2y : 2 * y = 0 := by linear_combination h'
      exact (mul_eq_zero.mp h2y).resolve_left h2

/-- The points of the curve over `ZMod p` are the point at infinity and the solutions of the
equation: the number of points is one more than the number of solutions. -/
theorem cmC_card_point_eq (hp : p % 4 = 1) :
    Nat.card (W4.map (Int.castRingHom (ZMod p))).toAffine.Point =
      (Finset.univ.filter (fun v : ZMod p × ZMod p => v.2 ^ 2 = v.1 ^ 3 - 4 * v.1)).card + 1 := by
  have e : (W4.map (Int.castRingHom (ZMod p))).toAffine.Point ≃
      Option {v : ZMod p × ZMod p // v.2 ^ 2 = v.1 ^ 3 - 4 * v.1} :=
    { toFun := fun P => match P with
        | .zero => none
        | .some x y h => some ⟨(x, y), (cmC_nonsingular_iff p hp x y).mp h⟩
      invFun := fun o => match o with
        | none => .zero
        | some v => .some v.1.1 v.1.2 ((cmC_nonsingular_iff p hp v.1.1 v.1.2).mpr v.2)
      left_inv := by
        rintro (_ | _) <;> rfl
      right_inv := by
        rintro (_ | _) <;> rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype]

/-- The first coordinate of a solution with nonzero second coordinate is nonzero. -/
theorem cmC_ne_zero_of_sq_eq {x y : ZMod p} (hy : y ^ 2 = x ^ 3 - 4 * x) (hy0 : y ≠ 0) :
    x ≠ 0 := by
  rintro rfl
  apply hy0
  have h : y ^ 2 = 0 := by rw [hy]; ring
  exact (pow_eq_zero_iff two_ne_zero).mp h

/-- There are exactly three solutions with second coordinate zero. -/
theorem cmC_card_filter_zero (hp : p % 4 = 1) :
    ((Finset.univ.filter (fun v : ZMod p × ZMod p => v.2 ^ 2 = v.1 ^ 3 - 4 * v.1)).filter
      (fun v => v.2 = 0)).card = 3 := by
  have h2 : (2 : ZMod p) ≠ 0 := cmC_two_ne_zero p hp
  have key : (Finset.univ.filter (fun v : ZMod p × ZMod p => v.2 ^ 2 = v.1 ^ 3 - 4 * v.1)).filter
      (fun v => v.2 = 0) = {((0 : ZMod p), (0 : ZMod p)), (2, 0), (-2, 0)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl⟩
      have h3 : x * ((x - 2) * (x + 2)) = 0 := by linear_combination -h
      rcases mul_eq_zero.mp h3 with h4 | h4
      · left
        exact ⟨h4, rfl⟩
      · rcases mul_eq_zero.mp h4 with h5 | h5
        · right
          left
          exact ⟨sub_eq_zero.mp h5, rfl⟩
        · right
          right
          exact ⟨eq_neg_of_add_eq_zero_left h5, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> refine ⟨?_, rfl⟩ <;> ring
  rw [key, Finset.card_eq_three]
  refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
  · intro h
    exact h2 (Prod.mk.inj h).1.symm
  · intro h
    have h5 : (0 : ZMod p) = -2 := (Prod.mk.inj h).1
    exact h2 (neg_eq_zero.mp h5.symm)
  · intro h
    have h5 : (2 : ZMod p) = -2 := (Prod.mk.inj h).1
    have h6 : (2 : ZMod p) * 2 = 0 := by linear_combination h5
    exact h2 (mul_self_eq_zero.mp h6)

/-- The number of solutions is three more than the number of solutions with nonzero second
coordinate. Here `S` is the set of the solutions with nonzero second coordinate. -/
theorem cmC_card_sol_eq (hp : p % 4 = 1) (S : Finset (ZMod p × ZMod p))
    (hS : ∀ v : ZMod p × ZMod p, v ∈ S ↔ v.2 ^ 2 = v.1 ^ 3 - 4 * v.1 ∧ v.2 ≠ 0) :
    (Finset.univ.filter (fun v : ZMod p × ZMod p => v.2 ^ 2 = v.1 ^ 3 - 4 * v.1)).card =
      3 + S.card := by
  have hSeq : (Finset.univ.filter (fun v : ZMod p × ZMod p => v.2 ^ 2 = v.1 ^ 3 - 4 * v.1)).filter
      (fun v => ¬ v.2 = 0) = S := by
    ext v
    rw [hS, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, ne_eq]
  rw [← Finset.card_filter_add_card_filter_not (fun v : ZMod p × ZMod p => v.2 = 0),
    cmC_card_filter_zero p hp, hSeq]

/-- Each first coordinate comes from exactly two solutions with nonzero second coordinate. Here
`S` is the set of the solutions with nonzero second coordinate and `X` is the set of their first
coordinates. -/
theorem cmC_card_solS_eq (hp : p % 4 = 1) (S : Finset (ZMod p × ZMod p)) (X : Finset (ZMod p))
    (hS : ∀ v : ZMod p × ZMod p, v ∈ S ↔ v.2 ^ 2 = v.1 ^ 3 - 4 * v.1 ∧ v.2 ≠ 0)
    (hX : ∀ x : ZMod p, x ∈ X ↔ ∃ y : ZMod p, y ^ 2 = x ^ 3 - 4 * x ∧ y ≠ 0) :
    S.card = 2 * X.card := by
  have h2 : (2 : ZMod p) ≠ 0 := cmC_two_ne_zero p hp
  have hXeq : X = S.image Prod.fst := by
    ext x
    rw [hX, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, hy0⟩
      exact ⟨(x, y), (hS (x, y)).mpr ⟨hy, hy0⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.2, (hS v).mp hv⟩
  rw [hXeq, Finset.card_eq_sum_card_image Prod.fst S, mul_comm]
  apply Finset.sum_const_nat
  intro x hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
  rw [hS] at hv
  obtain ⟨hv1, hv2⟩ := hv
  have key : S.filter (fun a => a.1 = v.1) = {v, (v.1, -v.2)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, hS, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      subst h3
      have h3 : (b - v.2) * (b + v.2) = 0 := by linear_combination h1 - hv1
      rcases mul_eq_zero.mp h3 with h4 | h4
      · left
        exact Prod.ext rfl (sub_eq_zero.mp h4)
      · right
        exact Prod.ext rfl (eq_neg_of_add_eq_zero_left h4)
    · rintro (rfl | h)
      · exact ⟨⟨hv1, hv2⟩, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        refine ⟨⟨?_, neg_ne_zero.mpr hv2⟩, rfl⟩
        rw [← hv1]
        ring
  rw [key]
  apply Finset.card_pair
  intro h
  have h5 : v.2 = -v.2 := congrArg Prod.snd h
  have h6 : 2 * v.2 = 0 := by linear_combination h5
  exact hv2 ((mul_eq_zero.mp h6).resolve_left h2)

/-- A square root of `-1` is a square exactly when `p` is `1` modulo `8` (Euler criterion). -/
theorem cmC_isSquare_iff_mod_eight (hp : p % 4 = 1) (i : ZMod p) (hi : i ^ 2 = -1)
    (hi0 : i ≠ 0) : IsSquare i ↔ p % 8 = 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := cmC_two_ne_zero p hp
  rw [ZMod.euler_criterion p hi0]
  have hk : p / 2 = 2 * (p / 4) := by omega
  rw [hk, pow_mul, hi]
  constructor
  · intro h
    by_contra hne
    have hodd : Odd (p / 4) := by
      rw [Nat.odd_iff]
      omega
    rw [hodd.neg_one_pow] at h
    apply h2
    linear_combination -h
  · intro h
    have heven : Even (p / 4) := by
      rw [Nat.even_iff]
      omega
    exact heven.neg_one_pow

/-- The number of elements of `X` fixed by `x ↦ -4 / x`: these are `2 * i` and `-(2 * i)` with
`i ^ 2 = -1` when `p % 8 = 1`, and there are none otherwise. Here `X` is the set of the first
coordinates of the solutions with nonzero second coordinate. -/
theorem cmC_card_fixed (hp : p % 4 = 1) (X : Finset (ZMod p))
    (hX : ∀ x : ZMod p, x ∈ X ↔ ∃ y : ZMod p, y ^ 2 = x ^ 3 - 4 * x ∧ y ≠ 0) :
    (X.filter (fun x => -4 / x = x)).card = if p % 8 = 1 then 2 else 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := cmC_two_ne_zero p hp
  have h4 : (4 : ZMod p) ≠ 0 := cmC_four_ne_zero p hp
  obtain ⟨i, hi, hi0⟩ := cmC_exists_sq_eq_neg_one p hp
  have hsq := cmC_isSquare_iff_mod_eight p hp i hi hi0
  have hmem : ∀ x : ZMod p, x ∈ X.filter (fun x => -4 / x = x) ↔
      (x = 2 * i ∨ x = -(2 * i)) ∧ IsSquare i := by
    intro x
    rw [Finset.mem_filter, hX]
    constructor
    · rintro ⟨⟨y, hy, hy0⟩, hx⟩
      have hx0 : x ≠ 0 := cmC_ne_zero_of_sq_eq p hy hy0
      have hx2 : x ^ 2 = -4 := by
        rw [div_eq_iff hx0] at hx
        linear_combination -hx
      have h3 : (x - 2 * i) * (x + 2 * i) = 0 := by linear_combination hx2 - 4 * hi
      rcases mul_eq_zero.mp h3 with h5 | h5
      · have hx' : x = 2 * i := sub_eq_zero.mp h5
        refine ⟨Or.inl hx', ?_⟩
        subst hx'
        apply cmC_isSquare_of_sq_mul_eq_sq (c := 4) (r := y * i) h4
        linear_combination (-(i ^ 2)) * hy - 8 * i * (i ^ 2 - 2) * hi
      · have hx' : x = -(2 * i) := eq_neg_of_add_eq_zero_left h5
        refine ⟨Or.inr hx', ?_⟩
        subst hx'
        apply cmC_isSquare_of_sq_mul_eq_sq (c := 4) (r := y) h4
        linear_combination -hy + 8 * i * hi
    · rintro ⟨hx, r, hr⟩
      have hr0 : r ≠ 0 := by
        rintro rfl
        apply hi0
        rw [hr]
        ring
      rcases hx with rfl | rfl
      · refine ⟨⟨4 * i * r, ?_, mul_ne_zero (mul_ne_zero h4 hi0) hr0⟩, ?_⟩
        · linear_combination (-16 * i ^ 2) * hr + 8 * i * hi
        · rw [div_eq_iff (mul_ne_zero h2 hi0)]
          linear_combination -4 * hi
      · refine ⟨⟨4 * r, ?_, mul_ne_zero h4 hr0⟩, ?_⟩
        · linear_combination (-16) * hr + 8 * i * hi
        · rw [div_eq_iff (neg_ne_zero.mpr (mul_ne_zero h2 hi0))]
          linear_combination -4 * hi
  by_cases h8 : p % 8 = 1
  · rw [if_pos h8]
    have hs : IsSquare i := hsq.mpr h8
    have key : X.filter (fun x => -4 / x = x) = {2 * i, -(2 * i)} := by
      ext x
      rw [hmem]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, hs⟩⟩
    rw [key]
    apply Finset.card_pair
    intro h
    have h5 : 2 * (2 * i) = 0 := by linear_combination h
    exact hi0 ((mul_eq_zero.mp ((mul_eq_zero.mp h5).resolve_left h2)).resolve_left h2)
  · rw [if_neg h8]
    have hs : ¬ IsSquare i := fun h => h8 (hsq.mp h)
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    exact hs ((hmem x).mp hx).2

/-- The number of elements of `X` not fixed by `x ↦ -4 / x` is divisible by `4`: they are
partitioned into the orbits `{x, -x, -4 / x, 4 / x}` of four distinct elements. Here `X` is the
set of the first coordinates of the solutions with nonzero second coordinate. -/
theorem cmC_four_dvd_card_not_fixed (hp : p % 4 = 1) (X : Finset (ZMod p))
    (hX : ∀ x : ZMod p, x ∈ X ↔ ∃ y : ZMod p, y ^ 2 = x ^ 3 - 4 * x ∧ y ≠ 0) :
    4 ∣ (X.filter (fun x => ¬ -4 / x = x)).card := by
  have h2 : (2 : ZMod p) ≠ 0 := cmC_two_ne_zero p hp
  have h4 : (4 : ZMod p) ≠ 0 := cmC_four_ne_zero p hp
  obtain ⟨i, hi, hi0⟩ := cmC_exists_sq_eq_neg_one p hp
  apply cmC_four_dvd_card_filter X (fun x => -x) (fun x => -4 / x)
  · intro x
    exact neg_neg x
  · intro x
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (neg_ne_zero.mpr h4)]
  · intro x
    ring
  · intro x hx
    rw [hX] at hx ⊢
    obtain ⟨y, hy, hy0⟩ := hx
    refine ⟨i * y, ?_, mul_ne_zero hi0 hy0⟩
    linear_combination y ^ 2 * hi - hy
  · intro x hx
    rw [hX] at hx ⊢
    obtain ⟨y, hy, hy0⟩ := hx
    have hx0 : x ≠ 0 := cmC_ne_zero_of_sq_eq p hy hy0
    have hxu : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
    refine ⟨4 * y * x⁻¹ ^ 2, ?_,
      mul_ne_zero (mul_ne_zero h4 hy0) (pow_ne_zero 2 (inv_ne_zero hx0))⟩
    linear_combination 16 * x⁻¹ ^ 4 * hy +
      (16 * x⁻¹ * (x ^ 2 * x⁻¹ ^ 2 + x * x⁻¹ + 1) - 64 * x⁻¹ ^ 3) * hxu
  · intro x hx h
    rw [hX] at hx
    obtain ⟨y, hy, hy0⟩ := hx
    apply cmC_ne_zero_of_sq_eq p hy hy0
    have h5 : 2 * x = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h5).resolve_left h2
  · intro x hx h
    rw [hX] at hx
    obtain ⟨y, hy, hy0⟩ := hx
    have hx0 : x ≠ 0 := cmC_ne_zero_of_sq_eq p hy hy0
    apply hy0
    have hx2 : x ^ 2 = 4 := by
      rw [neg_eq_iff_eq_neg, div_eq_iff hx0] at h
      linear_combination h
    have h5 : y ^ 2 = 0 := by
      rw [hy]
      linear_combination x * hx2
    exact (pow_eq_zero_iff two_ne_zero).mp h5
end Field

theorem card_point_mod_eight (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    ((Nat.card (W4.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) - ((p : ℤ) - 1)) % 8 = 0 := by
  obtain ⟨S, hS⟩ : ∃ S : Finset (ZMod p × ZMod p), ∀ v : ZMod p × ZMod p,
      v ∈ S ↔ v.2 ^ 2 = v.1 ^ 3 - 4 * v.1 ∧ v.2 ≠ 0 :=
    ⟨Finset.univ.filter (fun v => v.2 ^ 2 = v.1 ^ 3 - 4 * v.1 ∧ v.2 ≠ 0), fun v => by
      rw [Finset.mem_filter]
      exact and_iff_right (Finset.mem_univ v)⟩
  obtain ⟨X, hX⟩ : ∃ X : Finset (ZMod p), ∀ x : ZMod p,
      x ∈ X ↔ ∃ y : ZMod p, y ^ 2 = x ^ 3 - 4 * x ∧ y ≠ 0 :=
    ⟨S.image Prod.fst, fun x => by
      rw [Finset.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v.2, (hS v).mp hv⟩
      · rintro ⟨y, hy⟩
        exact ⟨(x, y), (hS (x, y)).mpr hy, rfl⟩⟩
  have h1 := cmC_card_point_eq p hp
  have h2 := cmC_card_sol_eq p hp S hS
  have h3 := cmC_card_solS_eq p hp S X hS hX
  have h4 := cmC_four_dvd_card_not_fixed p hp X hX
  have h5 := cmC_card_fixed p hp X hX
  have h6 := Finset.card_filter_add_card_filter_not (s := X) (fun x => -4 / x = x)
  obtain ⟨m, hm⟩ := h4
  split_ifs at h5 with h8 <;> omega
end OMAACM
end cmC_piece

namespace OMAACM2

/-- The equation `y² = x³ - 4x` over the integers (used for comparison). -/
abbrev W4 : WeierstrassCurve ℤ := ⟨0, 0, 0, -4, 0⟩
end OMAACM2

section cm2B_piece

namespace OMAACM2

section CharSum
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- A character sum of an odd function vanishes when `χ (-1) = -1`. -/
theorem cm2B_sum_char_odd (hneg : quadraticChar F (-1) = -1) (f : F → F)
    (hf : ∀ x, f (-x) = -f x) : ∑ x : F, quadraticChar F (f x) = 0 := by
  have h : ∑ x : F, quadraticChar F (f x) = -∑ x : F, quadraticChar F (f x) := by
    calc ∑ x : F, quadraticChar F (f x) = ∑ x : F, quadraticChar F (f (-x)) :=
          (Equiv.sum_comp (Equiv.neg F) (fun x => quadraticChar F (f x))).symm
      _ = ∑ x : F, -quadraticChar F (f x) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [hf, ← neg_one_mul, map_mul, hneg, neg_one_mul]
      _ = -∑ x : F, quadraticChar F (f x) := Finset.sum_neg_distrib _
  omega

/-- The square of the quadratic character is the indicator of the nonzero elements. -/
theorem cm2B_quadraticChar_sq_eq (a : F) :
    quadraticChar F a ^ 2 = 1 - (if a = 0 then 1 else 0) := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [quadraticChar_sq_one ha, if_neg ha, sub_zero]

/-- The sum of the squares of the values of the quadratic character is `card F - 1`. -/
theorem cm2B_sum_quadraticChar_sq :
    ∑ a : F, quadraticChar F a ^ 2 = (Fintype.card F : ℤ) - 1 := by
  simp only [cm2B_quadraticChar_sq_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, nsmul_eq_mul, mul_one]

/-- The sum of `χ (k * (k + c))` over `k` is `-1` for nonzero `c`: for `k ≠ 0` the summand is
`χ (1 + c / k)`, and `k ↦ 1 + c / k` is a bijection of `F` (with `1 / 0 = 0`) sending `0`
to `1`. -/
theorem cm2B_sum_char_mul_add (hF : ringChar F ≠ 2) {c : F} (hc : c ≠ 0) :
    ∑ k : F, quadraticChar F (k * (k + c)) = -1 := by
  have h1 : ∀ k : F, quadraticChar F (k * (k + c)) =
      quadraticChar F (1 + c * k⁻¹) - (if k = 0 then 1 else 0) := by
    intro k
    by_cases hk : k = 0
    · simp [hk]
    · rw [if_neg hk, sub_zero]
      have : k * (k + c) = k ^ 2 * (1 + c * k⁻¹) := by field_simp
      rw [this, map_mul, quadraticChar_sq_one' hk, one_mul]
  have h2 : ∑ k : F, quadraticChar F (1 + c * k⁻¹) = 0 := by
    rw [← quadraticChar_sum_zero hF]
    exact Equiv.sum_comp ((Equiv.inv F).trans ((Equiv.mulLeft₀ c hc).trans (Equiv.addLeft 1)))
      (fun k => quadraticChar F k)
  rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_sub_distrib, h2, Finset.sum_ite_eq']
  simp

/-- The sum of `χ ((k + a) * (k + b))` over `k` is `card F - 1` if `a = b` and `-1`
otherwise. -/
theorem cm2B_sum_char_add_mul_add (hF : ringChar F ≠ 2) (a b : F) :
    ∑ k : F, quadraticChar F ((k + a) * (k + b)) =
      if a = b then (Fintype.card F : ℤ) - 1 else -1 := by
  split_ifs with hab
  · subst hab
    rw [← cm2B_sum_quadraticChar_sq,
      ← Equiv.sum_comp (Equiv.addRight a) (fun k => quadraticChar F k ^ 2)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_mul, sq]
    rfl
  · have hc : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    rw [← cm2B_sum_char_mul_add hF hc,
      ← Equiv.sum_comp (Equiv.addRight a) (fun k => quadraticChar F (k * (k + (b - a))))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have : (k + a) * (k + b) = (Equiv.addRight a) k * ((Equiv.addRight a) k + (b - a)) := by
      simp only [Equiv.coe_addRight]
      ring
    rw [this]

/-- Scaling of the Jacobsthal sum `J k`, the sum of `χ (x * (x ^ 2 + k))` over `x`:
`J (k * t ^ 2) = χ t * J k` for nonzero `t` (substitute `x = t * z`). -/
theorem cm2B_jac_scale (k : F) {t : F} (ht : t ≠ 0) :
    ∑ x : F, quadraticChar F (x * (x ^ 2 + k * t ^ 2)) =
      quadraticChar F t * ∑ x : F, quadraticChar F (x * (x ^ 2 + k)) := by
  rw [Finset.mul_sum,
    ← Equiv.sum_comp (Equiv.mulLeft₀ t ht) (fun x => quadraticChar F (x * (x ^ 2 + k * t ^ 2)))]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  have : (Equiv.mulLeft₀ t ht) z * ((Equiv.mulLeft₀ t ht) z ^ 2 + k * t ^ 2) =
      t ^ 2 * (t * (z * (z ^ 2 + k))) := by
    simp only [Equiv.mulLeft₀_apply]
    ring
  rw [this, map_mul, map_mul, quadraticChar_sq_one' ht, one_mul]

/-- The Jacobsthal sum `J 0` vanishes. -/
theorem cm2B_jac_zero (hF : ringChar F ≠ 2) :
    ∑ x : F, quadraticChar F (x * (x ^ 2 + 0)) = 0 := by
  rw [← quadraticChar_sum_zero hF]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hx : x = 0
  · simp [hx]
  · have : x * (x ^ 2 + 0) = x ^ 2 * x := by ring
    rw [this, map_mul, quadraticChar_sq_one' hx, one_mul]

/-- An element with a nonzero value of the quadratic character is nonzero. -/
theorem cm2B_ne_zero_of_char {k : F} {ε : ℤ} (hε : ε ≠ 0) (hk : quadraticChar F k = ε) :
    k ≠ 0 := by
  rintro rfl
  rw [quadraticChar_zero] at hk
  exact hε hk.symm

/-- `(J k) ^ 2 = (J 1) ^ 2` for a nonzero square `k`. -/
theorem cm2B_jac_sq_of_one {k : F} (hk : quadraticChar F k = 1) :
    (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      (∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 := by
  have hk0 : k ≠ 0 := cm2B_ne_zero_of_char one_ne_zero hk
  obtain ⟨t, ht⟩ := (quadraticChar_one_iff_isSquare hk0).mp hk
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hk0 (by simpa using ht)
  have hkt : k = 1 * t ^ 2 := by rw [ht]; ring
  rw [hkt, cm2B_jac_scale 1 ht0, mul_pow, quadraticChar_sq_one ht0, one_mul]

/-- `(J k) ^ 2 = (J g) ^ 2` for non-squares `k` and `g`. -/
theorem cm2B_jac_sq_of_neg_one {g k : F} (hg : quadraticChar F g = -1)
    (hk : quadraticChar F k = -1) :
    (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2 := by
  have hg0 : g ≠ 0 := cm2B_ne_zero_of_char (by norm_num) hg
  have hk0 : k ≠ 0 := cm2B_ne_zero_of_char (by norm_num) hk
  have h1 : quadraticChar F (k * g) = 1 := by
    rw [map_mul, hg, hk]
    norm_num
  obtain ⟨t, ht⟩ := (quadraticChar_one_iff_isSquare (mul_ne_zero hk0 hg0)).mp h1
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact (mul_ne_zero hk0 hg0) (by simpa using ht)
  have hu : t * g⁻¹ ≠ 0 := mul_ne_zero ht0 (inv_ne_zero hg0)
  have hkt : k = g * (t * g⁻¹) ^ 2 := by
    field_simp
    rw [ht]
    ring
  rw [hkt, cm2B_jac_scale g hu, mul_pow, quadraticChar_sq_one hu, one_mul]

/-- The second moment of the Jacobsthal sums: the sum of `(J k) ^ 2` over `k` is
`2 * card F * (card F - 1)` when `χ (-1) = 1`. -/
theorem cm2B_sum_jac_sq (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = 1) :
    ∑ k : F, (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      2 * (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) := by
  have h1 : ∀ k : F, (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 = ∑ x : F, ∑ y : F,
      quadraticChar F x * quadraticChar F y * quadraticChar F ((k + x ^ 2) * (k + y ^ 2)) := by
    intro k
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    rw [add_comm k, add_comm k]
    simp only [map_mul]
    ring
  have h2 : ∀ x : F, ∑ k : F, ∑ y : F,
      quadraticChar F x * quadraticChar F y * quadraticChar F ((k + x ^ 2) * (k + y ^ 2)) =
      ∑ y : F, quadraticChar F x * quadraticChar F y *
        (if x ^ 2 = y ^ 2 then (Fintype.card F : ℤ) - 1 else -1) := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← Finset.mul_sum, cm2B_sum_char_add_mul_add hF]
  have h3 : ∀ x y : F, quadraticChar F x * quadraticChar F y *
      (if x ^ 2 = y ^ 2 then (Fintype.card F : ℤ) - 1 else -1) =
      (Fintype.card F : ℤ) * (quadraticChar F x *
        (((if y = x then 1 else 0) + (if y = -x then 1 else 0)) * quadraticChar F y)) -
      quadraticChar F x * quadraticChar F y := by
    intro x y
    by_cases hx : x = 0
    · simp [hx]
    · have hxx : -x ≠ x := fun h => hx ((Ring.eq_self_iff_eq_zero_of_char_ne_two hF).mp h)
      by_cases hy1 : y = x
      · subst hy1
        rw [if_pos rfl, if_pos rfl, if_neg hxx.symm]
        ring
      · by_cases hy2 : y = -x
        · subst hy2
          rw [if_pos (by ring), if_neg hy1, if_pos rfl]
          ring
        · have hne : ¬ x ^ 2 = y ^ 2 := by
            intro h
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
            · exact hy1 h.symm
            · exact hy2 (by rw [h, neg_neg])
          rw [if_neg hne, if_neg hy1, if_neg hy2]
          ring
  have h4 : ∀ x : F, ∑ y : F, ((Fintype.card F : ℤ) * (quadraticChar F x *
        (((if y = x then 1 else 0) + (if y = -x then 1 else 0)) * quadraticChar F y)) -
      quadraticChar F x * quadraticChar F y) =
      2 * (Fintype.card F : ℤ) * quadraticChar F x ^ 2 -
        quadraticChar F x * ∑ y : F, quadraticChar F y := by
    intro x
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have h5 : ∑ y : F, ((if y = x then (1 : ℤ) else 0) + (if y = -x then 1 else 0)) *
        quadraticChar F y = 2 * quadraticChar F x := by
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [← neg_one_mul x, map_mul, hneg]
      ring
    rw [h5]
    ring
  rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_comm,
    Finset.sum_congr rfl (fun x _ => h2 x),
    Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => h3 x y)),
    Finset.sum_congr rfl (fun x _ => h4 x), Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, cm2B_sum_quadraticChar_sq, quadraticChar_sum_zero hF]
  ring

/-- Jacobsthal: if `χ (-1) = 1` and `g` is a non-square, then
`(J 1) ^ 2 + (J g) ^ 2 = 4 * card F`. -/
theorem cm2B_jac_main (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = 1) {g : F}
    (hg : quadraticChar F g = -1) :
    (∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 +
      (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2 = 4 * (Fintype.card F : ℤ) := by
  have key : ∀ k : F, 2 * (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      (quadraticChar F k ^ 2 + quadraticChar F k) *
        (∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 +
      (quadraticChar F k ^ 2 - quadraticChar F k) *
        (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2 := by
    intro k
    by_cases hk : k = 0
    · subst hk
      rw [cm2B_jac_zero hF, quadraticChar_zero]
      ring
    · rcases quadraticChar_dichotomy hk with h | h
      · rw [h, cm2B_jac_sq_of_one h]
        ring
      · rw [h, cm2B_jac_sq_of_neg_one hg h]
        ring
  have hsum : 2 * ∑ k : F, (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      ((Fintype.card F : ℤ) - 1) * ((∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 +
        (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun k _ => key k), Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      cm2B_sum_quadraticChar_sq, quadraticChar_sum_zero hF]
    ring
  rw [cm2B_sum_jac_sq hF hneg] at hsum
  have hq : ((Fintype.card F : ℤ) - 1) ≠ 0 := by
    have := Fintype.one_lt_card (α := F)
    omega
  have h : ((Fintype.card F : ℤ) - 1) * ((∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 +
        (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2) =
      ((Fintype.card F : ℤ) - 1) * (4 * (Fintype.card F : ℤ)) := by
    linarith
  exact mul_left_cancel₀ hq h
end CharSum

/-- If a sum of two squares of integers is divisible by four then both integers are even. -/
theorem cm2B_even_of_sq_add_sq {a b n : ℤ} (h : a ^ 2 + b ^ 2 = 4 * n) : 2 ∣ a ∧ 2 ∣ b := by
  obtain ⟨c, hc⟩ : ∃ c, a = 2 * c + a % 2 := ⟨a / 2, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, b = 2 * d + b % 2 := ⟨b / 2, by omega⟩
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact ⟨by omega, by omega⟩
  · exfalso
    rw [hc, hd, ha, hb] at h
    have h' : 4 * (c ^ 2 + d ^ 2 + d - n) = -1 := by linear_combination h
    omega
  · exfalso
    rw [hc, hd, ha, hb] at h
    have h' : 4 * (c ^ 2 + c + d ^ 2 - n) = -1 := by linear_combination h
    omega
  · exfalso
    rw [hc, hd, ha, hb] at h
    have h' : 4 * (c ^ 2 + c + d ^ 2 + d - n) = -2 := by linear_combination h
    omega

/-- Jacobsthal, final form for an arbitrary nonzero coefficient: in a finite field `F` of odd
characteristic with `χ (-1) = 1`, for every nonzero `k` there are integers `A` and `B` with
`A ^ 2 + B ^ 2 = card F` such that the Jacobsthal sum `J k`, the sum of `χ (x * (x ^ 2 + k))`
over `x`, equals `-(2 * A)`. -/
theorem cm2B_exists_sq_add_sq_jac {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = 1) {k : F} (hk : k ≠ 0) :
    ∃ A B : ℤ, A ^ 2 + B ^ 2 = (Fintype.card F : ℤ) ∧
      ∑ x : F, quadraticChar F (x * (x ^ 2 + k)) = -(2 * A) := by
  rcases quadraticChar_dichotomy hk with h | h
  ·
    obtain ⟨g, hg⟩ := quadraticChar_exists_neg_one hF
    have hmain := cm2B_jac_main hF hneg hg
    rw [← cm2B_jac_sq_of_one h] at hmain
    obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := cm2B_even_of_sq_add_sq hmain
    refine ⟨-A, B, ?_, ?_⟩
    · rw [hA, hB] at hmain
      linarith
    · rw [hA]
      ring
  ·
    have hmain := cm2B_jac_main hF hneg h
    obtain ⟨⟨B, hB⟩, ⟨A, hA⟩⟩ := cm2B_even_of_sq_add_sq hmain
    refine ⟨-A, B, ?_, ?_⟩
    · rw [hA, hB] at hmain
      linarith
    · rw [hA]
      ring
end OMAACM2
end cm2B_piece

section cm2C_piece

namespace OMAACM2

/-- For a natural number `p` different from two, the characteristic of `ZMod p` is not two. -/
theorem cm2C_ringChar_ne_two (p : ℕ) (hp2 : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rwa [ZMod.ringChar_zmod_n]

/-- Over `ZMod p` with `p` an odd prime not dividing `d`, the nonsingular points of the reduction
of `y ^ 2 = x ^ 3 - d * x` are exactly the solutions of this equation. -/
theorem cm2C_nonsingular_iff (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (d : ℤ)
    (hd : (d : ZMod p) ≠ 0) (x y : ZMod p) :
    ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map (Int.castRingHom (ZMod p))).toAffine.Nonsingular
      x y ↔ y ^ 2 = x ^ 3 - (d : ZMod p) * x := by
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (cm2C_ringChar_ne_two p hp2)
  have e1 : ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.a₁ = 0 := map_zero (Int.castRingHom (ZMod p))
  have e2 : ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.a₂ = 0 := map_zero (Int.castRingHom (ZMod p))
  have e3 : ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.a₃ = 0 := map_zero (Int.castRingHom (ZMod p))
  have e4 : ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.a₄ = -(d : ZMod p) := Int.cast_neg d
  have e6 : ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.a₆ = 0 := map_zero (Int.castRingHom (ZMod p))
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff, e1, e2, e3,
    e4, e6]
  constructor
  · rintro ⟨h, -⟩
    linear_combination h
  · intro h
    refine ⟨by linear_combination h, ?_⟩
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    obtain ⟨h1, h3⟩ := hcon
    have hy : y = 0 := by
      have : (2 : ZMod p) * y = 0 := by linear_combination h3
      exact (mul_eq_zero.mp this).resolve_left h2
    have hx : x = 0 := by
      have : (2 : ZMod p) * (d : ZMod p) * x = 0 := by
        rw [hy] at h
        linear_combination (3 : ZMod p) * h - x * h1
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 hd)
    have : (d : ZMod p) = 0 := by
      rw [hx] at h1
      linear_combination h1
    exact hd this

/-- The number of square roots of `a`, written as a sum of indicators, is `χ a + 1`. -/
theorem cm2C_sum_ite_sq_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (a : F) :
    ∑ y : F, (if y ^ 2 = a then (1 : ℤ) else 0) = quadraticChar F a + 1 := by
  rw [← quadraticChar_card_sqrts hF a, Finset.sum_boole]
  congr 2
  ext y
  rw [Finset.mem_filter, Set.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ y, h⟩⟩

/-- The number of points of the reduction of `y ^ 2 = x ^ 3 - d * x` modulo an odd prime `p` not
dividing `d` is `p + 1` plus the sum of `χ (x ^ 3 - d * x)` over `x`. -/
theorem cm2C_card_point_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (d : ℤ)
    (hd : (d : ZMod p) ≠ 0) :
    (Nat.card ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      p + 1 + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) * x) := by
  have hF : ringChar (ZMod p) ≠ 2 := cm2C_ringChar_ne_two p hp2
  have e : ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point ≃
      Option {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 - (d : ZMod p) * xy.1} :=
    (WeierstrassCurve.Affine.nonsingularPointEquiv _).trans
      (Equiv.optionCongr (Equiv.subtypeEquivRight
        (fun xy => cm2C_nonsingular_iff p hp2 d hd xy.1 xy.2)))
  rw [Nat.card_congr e, Finite.card_option, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Nat.cast_add, Nat.cast_one, Finset.natCast_card_filter, Fintype.sum_prod_type]
  have h1 : ∀ x : ZMod p,
      ∑ y : ZMod p, (if y ^ 2 = x ^ 3 - (d : ZMod p) * x then (1 : ℤ) else 0) =
      quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) * x) + 1 := fun x => cm2C_sum_ite_sq_eq hF _
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  ring

/-- The sum of `x ^ k` over a finite field of cardinality `q`, for a positive exponent `k`, is
`-1` if `q - 1` divides `k` and `0` otherwise. -/
theorem cm2C_sum_pow_eq {F : Type*} [Field F] [Fintype F] (k : ℕ) (hk : k ≠ 0) :
    ∑ x : F, x ^ k = if Fintype.card F - 1 ∣ k then -1 else 0 := by
  classical
  let φ : Fˣ ↪ F := ⟨fun x ↦ x, Units.val_injective⟩
  have hφ : Finset.univ.map φ = Finset.univ \ {(0 : F)} := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_singleton, φ, Function.Embedding.coeFn_mk]
    exact isUnit_iff_ne_zero
  calc ∑ x : F, x ^ k = ∑ x ∈ Finset.univ \ {(0 : F)}, x ^ k := by
        rw [← Finset.sum_sdiff ({0} : Finset F).subset_univ, Finset.sum_singleton, zero_pow hk,
          add_zero]
    _ = ∑ x : Fˣ, (x ^ k : F) := by
        rw [← hφ, Finset.sum_map]
        rfl
    _ = if Fintype.card F - 1 ∣ k then -1 else 0 := FiniteField.sum_pow_units F k

/-- In a finite field with `4 * e + 1` elements, the sum of `(x ^ 3 - D * x) ^ (2 * e)` over `x`
is `-(2 * e choose e) * (-D) ^ e`. -/
theorem cm2C_sum_cubic_pow {F : Type*} [Field F] [Fintype F] (D : F) (e : ℕ)
    (hq : Fintype.card F = 4 * e + 1) :
    ∑ x : F, (x ^ 3 - D * x) ^ (2 * e) = -(((2 * e).choose e : ℕ) : F) * (-D) ^ e := by
  have he : 0 < e := by
    have := Fintype.one_lt_card (α := F)
    omega
  have h1 : ∀ x : F, (x ^ 3 - D * x) ^ (2 * e) = ∑ j ∈ Finset.range (2 * e + 1),
      (((2 * e).choose j : ℕ) : F) * (-D) ^ (2 * e - j) * x ^ (2 * e + 2 * j) := by
    intro x
    have hx : x ^ 3 - D * x = x * (x ^ 2 + -D) := by ring
    rw [hx, mul_pow, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [pow_add, pow_mul x 2 j]
    ring
  have h2 : ∀ j ∈ Finset.range (2 * e + 1), ∑ x : F,
      (((2 * e).choose j : ℕ) : F) * (-D) ^ (2 * e - j) * x ^ (2 * e + 2 * j) =
      if j = e then -(((2 * e).choose e : ℕ) : F) * (-D) ^ e else 0 := by
    intro j hj
    have hj' : j ≤ 2 * e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.mul_sum, cm2C_sum_pow_eq _ (by omega), hq, Nat.add_sub_cancel]
    by_cases hje : j = e
    · subst hje
      have hdvd : 4 * j ∣ 2 * j + 2 * j := ⟨1, by omega⟩
      have hsub : 2 * j - j = j := by omega
      rw [if_pos rfl, if_pos hdvd, hsub]
      ring
    · have hdvd : ¬ 4 * e ∣ 2 * e + 2 * j := by
        rintro ⟨c, hc⟩
        rcases c with _ | _ | c
        · omega
        · omega
        · have : 4 * e * 2 ≤ 4 * e * (c + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
          omega
      rw [if_neg hje, if_neg hdvd, mul_zero]
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_comm, Finset.sum_congr rfl h2,
    Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]

/-- The trace of Frobenius of `y ^ 2 = x ^ 3 - d * x` modulo a prime `p = 1 mod 4` not dividing
`d`, read in `ZMod p`: it is `(2 * e choose e) * (-d) ^ e` with `e = (p - 1) / 4`. -/
theorem cm2C_trace_eq (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (d : ℤ) (hd : (d : ZMod p) ≠ 0) :
    ((((p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ZMod p)) =
      (((2 * ((p - 1) / 4)).choose ((p - 1) / 4) : ℕ) : ZMod p) *
        (-(d : ZMod p)) ^ ((p - 1) / 4) := by
  have hp2 : p ≠ 2 := by omega
  have hF : ringChar (ZMod p) ≠ 2 := cm2C_ringChar_ne_two p hp2
  have hq : Fintype.card (ZMod p) = 4 * ((p - 1) / 4) + 1 := by
    rw [ZMod.card]
    omega
  have hsum : ((∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) * x) : ℤ) : ZMod p) =
      -(((2 * ((p - 1) / 4)).choose ((p - 1) / 4) : ℕ) : ZMod p) *
        (-(d : ZMod p)) ^ ((p - 1) / 4) := by
    rw [Int.cast_sum, ← cm2C_sum_cubic_pow (d : ZMod p) ((p - 1) / 4) hq]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [quadraticChar_eq_pow_of_char_ne_two' hF, ZMod.card]
    congr 1
    omega
  have hsub : (p : ℤ) + 1 - ((p : ℤ) + 1 +
      ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) * x)) =
      -∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) * x) := by ring
  rw [cm2C_card_point_eq p hp2 d hd, hsub, Int.cast_neg, hsum]
  ring

/-- The trace of Frobenius of `y ^ 2 = x ^ 3 - 4 * x` modulo a prime `p = 1 mod 4`, read in
`ZMod p`: it is `(2 * e choose e) * (-4) ^ e` with `e = (p - 1) / 4`. -/
theorem cm2C_trace_W4 (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    ((((p : ℤ) + 1 - (Nat.card (W4.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) :
        ZMod p)) =
      (((2 * ((p - 1) / 4)).choose ((p - 1) / 4) : ℕ) : ZMod p) * (-4) ^ ((p - 1) / 4) := by
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (cm2C_ringChar_ne_two p hp2)
  have hc : ((4 : ℤ) : ZMod p) = 4 := Int.cast_ofNat 4
  have h4 : (4 : ZMod p) ≠ 0 := by
    have h22 : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [h22]
    exact mul_ne_zero h2 h2
  have h := cm2C_trace_eq p hp 4 (by rw [hc]; exact h4)
  rw [hc] at h
  exact h
end OMAACM2
end cm2C_piece

section cm2D_piece

namespace OMAACM2

/-- The square of an integer modulo 16 depends only on the integer modulo 8. -/
theorem cm2D_sq_emod_sixteen (x : ℤ) : x ^ 2 % 16 = (x % 8) ^ 2 % 16 := by
  have h : x ^ 2 = (x % 8) ^ 2 + 16 * (4 * (x / 8) ^ 2 + (x / 8) * (x % 8)) := by
    have h8 : x = 8 * (x / 8) + x % 8 := by omega
    generalize x / 8 = q at h8 ⊢
    generalize x % 8 = r at h8 ⊢
    rw [h8]
    ring
  rw [h, Int.add_mul_emod_self_left]

/-- `A ^ 2 + B ^ 2` modulo 16 in terms of `A` and `B` modulo 8. -/
theorem cm2D_emod_sixteen (p : ℕ) (A B : ℤ) (h : A ^ 2 + B ^ 2 = p) :
    (p : ℤ) % 16 = ((A % 8) ^ 2 + (B % 8) ^ 2) % 16 := by
  have hA' : A ^ 2 ≡ (A % 8) ^ 2 [ZMOD 16] := cm2D_sq_emod_sixteen A
  have hB' : B ^ 2 ≡ (B % 8) ^ 2 [ZMOD 16] := cm2D_sq_emod_sixteen B
  have h' := hA'.add hB'
  rw [h] at h'
  exact h'

/-- If `p = A ^ 2 + B ^ 2` with `A ≡ 1 (mod 4)` and `B` even then `p ≡ 1 (mod 4)`. -/
theorem cm2D_mod_four (p : ℕ) (A B : ℤ) (hA : A % 4 = 1) (hB : B % 2 = 0)
    (h : A ^ 2 + B ^ 2 = p) : p % 4 = 1 := by
  have h16 := cm2D_emod_sixteen p A B h
  have hA8 : A % 8 = 1 ∨ A % 8 = 5 := by omega
  have hB8 : B % 8 = 0 ∨ B % 8 = 2 ∨ B % 8 = 4 ∨ B % 8 = 6 := by omega
  rcases hA8 with hA8 | hA8 <;> rcases hB8 with hB8 | hB8 | hB8 | hB8 <;>
    rw [hA8, hB8] at h16 <;> norm_num at h16 <;> omega

/-- If `A ^ 2 + B ^ 2 = p` then the sum of the two squares vanishes in `ZMod p`. -/
theorem cm2D_cast_sq_add_sq (p : ℕ) (A B : ℤ) (h : A ^ 2 + B ^ 2 = p) :
    (A : ZMod p) ^ 2 + (B : ZMod p) ^ 2 = 0 := by
  have h' := congrArg (Int.cast : ℤ → ZMod p) h
  push_cast at h'
  rw [h', ZMod.natCast_self]

/-- If `p = A ^ 2 + B ^ 2` is prime then `p` does not divide `A`. -/
theorem cm2D_intCast_ne_zero (p : ℕ) [Fact p.Prime] (A B : ℤ) (h : A ^ 2 + B ^ 2 = p) :
    (A : ZMod p) ≠ 0 := by
  intro hA0
  have hp : p.Prime := Fact.out
  have hsum := cm2D_cast_sq_add_sq p A B h
  have hB0 : (B : ZMod p) = 0 := by
    rw [hA0] at hsum
    simpa using hsum
  have hdA : (p : ℤ) ∣ A := (ZMod.intCast_zmod_eq_zero_iff_dvd A p).mp hA0
  have hdB : (p : ℤ) ∣ B := (ZMod.intCast_zmod_eq_zero_iff_dvd B p).mp hB0
  have hd : (p : ℤ) ^ 2 ∣ A ^ 2 + B ^ 2 :=
    dvd_add (pow_dvd_pow_of_dvd hdA 2) (pow_dvd_pow_of_dvd hdB 2)
  rw [h] at hd
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hle := Int.le_of_dvd (by omega) hd
  nlinarith

/-- `2` is nonzero modulo a prime `p ≡ 1 (mod 4)`. -/
theorem cm2D_two_ne_zero (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) : (2 : ZMod p) ≠ 0 := by
  intro h2
  have hp : p.Prime := Fact.out
  have h2' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
  rw [ZMod.natCast_eq_zero_iff] at h2'
  have hle := Nat.le_of_dvd (by norm_num) h2'
  have := hp.two_le
  omega

/-- If `p = A ^ 2 + B ^ 2` is a prime `≡ 1 (mod 4)` then `p` does not divide `A + B`. -/
theorem cm2D_add_ne_zero (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (A B : ℤ)
    (h : A ^ 2 + B ^ 2 = p) : ((A + B : ℤ) : ZMod p) ≠ 0 := by
  intro h0
  have ha := cm2D_intCast_ne_zero p A B h
  have hsum := cm2D_cast_sq_add_sq p A B h
  push_cast at h0
  have hb : (B : ZMod p) = -(A : ZMod p) := by linear_combination h0
  rw [hb] at hsum
  have h2 : (2 : ZMod p) * (A : ZMod p) ^ 2 = 0 := by linear_combination hsum
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact cm2D_two_ne_zero p hp4 h3
  · exact ha ((pow_eq_zero_iff two_ne_zero).mp h3)

/-- A Jacobi symbol `(c / n)` with `c` a square modulo `n` and coprime to `n` is `1`. -/
theorem cm2D_jacobiSym_eq_one {c y : ℤ} {n : ℕ} (hc : c % n = y ^ 2 % n) (hg : c.gcd n = 1) :
    jacobiSym c n = 1 := by
  have hne : jacobiSym c n ≠ 0 := jacobiSym.ne_zero hg
  rw [jacobiSym.mod_left' hc, jacobiSym.pow_left] at hne ⊢
  rcases jacobiSym.trichotomy y n with h | h | h
  · rw [h] at hne
    exact absurd (by norm_num) hne
  · rw [h]
    norm_num
  · rw [h]
    norm_num

/-- Quadratic reciprocity: for a prime `p ≡ 1 (mod 4)` and an odd integer `N`,
the Legendre symbol `(N / p)` is the Jacobi symbol `(p / |N|)`. -/
theorem cm2D_legendreSym_eq_jacobiSym (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (N : ℤ)
    (hN : N % 2 = 1) : legendreSym p N = jacobiSym p N.natAbs := by
  have hodd : Odd N.natAbs := Int.natAbs_odd.mpr (Int.odd_iff.mpr hN)
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.legendreSym.to_jacobiSym,
    ← jacobiSym.quadratic_reciprocity_one_mod_four' hodd hp4]
  rcases Int.natAbs_eq N with h | h
  · rw [← h]
  · conv_lhs => rw [h]
    rw [jacobiSym.neg _ hpodd, ZMod.χ₄_nat_one_mod_four hp4, one_mul]

/-- If `p = A ^ 2 + B ^ 2` is prime with `A ≡ 1 (mod 4)` and `B` even, then `A` is a square
modulo `p`: the Legendre symbol `(A / p)` is `(p / |A|) = (B ^ 2 / |A|) = 1`. -/
theorem cm2D_legendreSym_left (p : ℕ) [Fact p.Prime] (A B : ℤ) (hA : A % 4 = 1) (hB : B % 2 = 0)
    (h : A ^ 2 + B ^ 2 = p) : legendreSym p A = 1 := by
  have hp : p.Prime := Fact.out
  have hp4 := cm2D_mod_four p A B hA hB h
  rw [cm2D_legendreSym_eq_jacobiSym p hp4 A (by omega)]
  refine cm2D_jacobiSym_eq_one (y := B) ?_ ?_
  · have hd : (A.natAbs : ℤ) ∣ (p : ℤ) - B ^ 2 := by
      rw [← h, add_sub_cancel_right]
      exact Int.natAbs_dvd.mpr (dvd_pow_self A two_ne_zero)
    exact (Int.modEq_iff_dvd.mpr hd).symm
  · rw [Int.gcd_natCast_natCast]
    refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd ↦ ?_
    exact cm2D_intCast_ne_zero p A B h
      ((ZMod.intCast_zmod_eq_zero_iff_dvd A p).mpr (Int.natCast_dvd.mpr hd))

/-- If `p = A ^ 2 + B ^ 2` is prime with `A ≡ 1 (mod 4)` and `B` even, then the Legendre symbol
of `A + B` modulo `p` is the value of `χ₈` at `|A + B|`: it is `(p / |A + B|)`, and
`(2 * p / |A + B|) = ((A - B) ^ 2 / |A + B|) = 1`. -/
theorem cm2D_legendreSym_add (p : ℕ) [Fact p.Prime] (A B : ℤ) (hA : A % 4 = 1) (hB : B % 2 = 0)
    (h : A ^ 2 + B ^ 2 = p) :
    legendreSym p (A + B) = ZMod.χ₈ ((A + B).natAbs : ZMod 8) := by
  have hp : p.Prime := Fact.out
  have hp4 := cm2D_mod_four p A B hA hB h
  have hodd : Odd (A + B).natAbs := Int.natAbs_odd.mpr (Int.odd_iff.mpr (by omega))
  rw [cm2D_legendreSym_eq_jacobiSym p hp4 (A + B) (by omega), ← jacobiSym.at_two hodd]
  have h1 : jacobiSym (2 * (p : ℤ)) (A + B).natAbs = 1 := by
    refine cm2D_jacobiSym_eq_one (y := A - B) ?_ ?_
    · have hd : ((A + B).natAbs : ℤ) ∣ 2 * (p : ℤ) - (A - B) ^ 2 := by
        have e : 2 * (p : ℤ) - (A - B) ^ 2 = (A + B) ^ 2 := by
          rw [← h]
          ring
        rw [e]
        exact Int.natAbs_dvd.mpr (dvd_pow_self _ two_ne_zero)
      exact (Int.modEq_iff_dvd.mpr hd).symm
    · have e : (2 * (p : ℤ)) = ((2 * p : ℕ) : ℤ) := by norm_cast
      rw [e, Int.gcd_natCast_natCast]
      refine Nat.Coprime.mul_left (Nat.coprime_two_left.mpr hodd)
        ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd ↦ ?_)
      exact cm2D_add_ne_zero p hp4 A B h
        ((ZMod.intCast_zmod_eq_zero_iff_dvd (A + B) p).mpr (Int.natCast_dvd.mpr hd))
  rw [jacobiSym.mul_left] at h1
  rcases jacobiSym.trichotomy 2 (A + B).natAbs with h2 | h2 | h2 <;>
    rcases jacobiSym.trichotomy p (A + B).natAbs with h3 | h3 | h3 <;>
    rw [h2, h3] at h1 ⊢ <;> norm_num at h1

/-- The value of `χ₈` at the absolute value of an odd integer. -/
theorem cm2D_chi_eight (N : ℤ) :
    (N % 8 = 1 ∨ N % 8 = 7 → ZMod.χ₈ (N.natAbs : ZMod 8) = 1) ∧
    (N % 8 = 3 ∨ N % 8 = 5 → ZMod.χ₈ (N.natAbs : ZMod 8) = -1) := by
  rw [ZMod.χ₈_nat_eq_if_mod_eight]
  constructor
  · intro hN
    have h1 : ¬ N.natAbs % 2 = 0 := by omega
    have h2 : N.natAbs % 8 = 1 ∨ N.natAbs % 8 = 7 := by omega
    rw [if_neg h1, if_pos h2]
  · intro hN
    have h1 : ¬ N.natAbs % 2 = 0 := by omega
    have h2 : ¬ (N.natAbs % 8 = 1 ∨ N.natAbs % 8 = 7) := by omega
    rw [if_neg h1, if_neg h2]

/-- The algebraic heart of Dirichlet's proof, in an arbitrary field: if `a ^ 2 + b ^ 2 = 0`,
`a ≠ 0`, `a ^ (2 * e) = 1` and `(a + b) ^ (2 * e) = s`, then `2 ^ e` is determined by `s` and
by `e` modulo 4. -/
theorem cm2D_field {F : Type*} [Field F] {a b s : F} {e : ℕ} (ha : a ≠ 0)
    (hab : a ^ 2 + b ^ 2 = 0) (h1 : (a + b) ^ (2 * e) = s) (h2 : a ^ (2 * e) = 1) :
    (e % 4 = 0 → (2 : F) ^ e = s) ∧ (e % 4 = 2 → (2 : F) ^ e = -s) ∧
    (e % 4 = 1 → (2 : F) ^ e * a = -s * b) ∧ (e % 4 = 3 → (2 : F) ^ e * a = s * b) := by
  obtain ⟨f, hf⟩ : ∃ f : F, b = f * a := ⟨b / a, by field_simp⟩
  have hf2 : f ^ 2 = -1 := by
    have h0 : a ^ 2 * (f ^ 2 + 1) = 0 := by
      rw [hf] at hab
      linear_combination hab
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd ((pow_eq_zero_iff two_ne_zero).mp h) ha
    · linear_combination h
  have hf4 : f ^ 4 = 1 := by linear_combination (f ^ 2 - 1) * hf2
  have key : (2 : F) ^ e * f ^ e = s := by
    have hsq : (a + b) ^ 2 = 2 * f * a ^ 2 := by
      rw [hf] at hab ⊢
      linear_combination hab
    rw [pow_mul, hsq, mul_pow, mul_pow, ← pow_mul, h2, mul_one] at h1
    exact h1
  have hfe : ∀ r, e % 4 = r → f ^ e = f ^ r := by
    intro r hr
    have he : e = 4 * (e / 4) + r := by omega
    rw [he, pow_add, pow_mul, hf4, one_pow, one_mul]
  refine ⟨fun he ↦ ?_, fun he ↦ ?_, fun he ↦ ?_, fun he ↦ ?_⟩
  · rw [hfe 0 he, pow_zero, mul_one] at key
    exact key
  · rw [hfe 2 he, hf2] at key
    linear_combination -key
  · rw [hfe 1 he, pow_one] at key
    rw [hf]
    linear_combination (-(f * a)) * key + (2 : F) ^ e * a * hf2
  · rw [hfe 3 he] at key
    rw [hf]
    linear_combination (f * a) * key - (2 : F) ^ e * a * hf4

theorem two_pow_quarter (p : ℕ) [Fact p.Prime] (A B : ℤ) (hA : A % 4 = 1) (hB : B % 2 = 0)
    (h : A ^ 2 + B ^ 2 = p) :
    (B % 8 = 0 → (2 : ZMod p) ^ ((p - 1) / 4) = 1) ∧
    (B % 8 = 4 → (2 : ZMod p) ^ ((p - 1) / 4) = -1) ∧
    (B % 8 = 2 → (2 : ZMod p) ^ ((p - 1) / 4) * (A : ZMod p) = (B : ZMod p)) ∧
    (B % 8 = 6 → (2 : ZMod p) ^ ((p - 1) / 4) * (A : ZMod p) = -(B : ZMod p)) := by
  have hp4 := cm2D_mod_four p A B hA hB h
  have hpe : p / 2 = 2 * ((p - 1) / 4) := by omega
  have ha := cm2D_intCast_ne_zero p A B h
  have hab := cm2D_cast_sq_add_sq p A B h
  have h2 : (A : ZMod p) ^ (2 * ((p - 1) / 4)) = 1 := by
    rw [← hpe, ← legendreSym.eq_pow, cm2D_legendreSym_left p A B hA hB h, Int.cast_one]
  have h1 : ((A : ZMod p) + (B : ZMod p)) ^ (2 * ((p - 1) / 4)) =
      ((ZMod.χ₈ ((A + B).natAbs : ZMod 8) : ℤ) : ZMod p) := by
    rw [← hpe, ← Int.cast_add, ← legendreSym.eq_pow, cm2D_legendreSym_add p A B hA hB h]
  obtain ⟨c0, c2, c1, c3⟩ := cm2D_field ha hab h1 h2
  have h16 := cm2D_emod_sixteen p A B h
  have hchi := cm2D_chi_eight (A + B)
  have hA8 : A % 8 = 1 ∨ A % 8 = 5 := by omega
  refine ⟨fun hB8 ↦ ?_, fun hB8 ↦ ?_, fun hB8 ↦ ?_, fun hB8 ↦ ?_⟩
  · rcases hA8 with hA8 | hA8
    · rw [hA8, hB8] at h16
      norm_num at h16
      rw [c0 (by omega), hchi.1 (by omega), Int.cast_one]
    · rw [hA8, hB8] at h16
      norm_num at h16
      rw [c2 (by omega), hchi.2 (by omega), Int.cast_neg, Int.cast_one, neg_neg]
  · rcases hA8 with hA8 | hA8
    · rw [hA8, hB8] at h16
      norm_num at h16
      rw [c0 (by omega), hchi.2 (by omega), Int.cast_neg, Int.cast_one]
    · rw [hA8, hB8] at h16
      norm_num at h16
      rw [c2 (by omega), hchi.1 (by omega), Int.cast_one]
  · rcases hA8 with hA8 | hA8
    · rw [hA8, hB8] at h16
      norm_num at h16
      rw [c1 (by omega), hchi.2 (by omega), Int.cast_neg, Int.cast_one, neg_neg, one_mul]
    · rw [hA8, hB8] at h16
      norm_num at h16
      rw [c3 (by omega), hchi.1 (by omega), Int.cast_one, one_mul]
  · rcases hA8 with hA8 | hA8
    · rw [hA8, hB8] at h16
      norm_num at h16
      rw [c1 (by omega), hchi.1 (by omega), Int.cast_one, neg_mul, one_mul]
    · rw [hA8, hB8] at h16
      norm_num at h16
      rw [c3 (by omega), hchi.2 (by omega), Int.cast_neg, Int.cast_one, neg_mul, one_mul]
end OMAACM2
end cm2D_piece

section cm2K_piece

namespace OMAACM2

/-- `2` is nonzero modulo a prime `p` with `p % 4 = 1`. -/
theorem cm2K_two_ne_zero (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  have h3 := Nat.le_of_dvd (by norm_num) h2
  have h4 := (Fact.out : p.Prime).two_le
  omega

/-- A prime `p` with `p % 4 = 1` is at least `5`. -/
theorem cm2K_five_le (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) : 5 ≤ p := by
  have h2 := (Fact.out : p.Prime).two_le
  omega

/-- If `x ^ 2 + y ^ 2 = p = u ^ 2 + v ^ 2` with `p ≥ 5` and `x ≡ u` modulo `p`, then `x = u`:
indeed `(x - u) ^ 2 ≤ 2 * (x ^ 2 + u ^ 2) ≤ 4 * p < p ^ 2`. -/
theorem cm2K_eq_of_dvd_sub {p : ℕ} (hp5 : 5 ≤ p) {x y u v : ℤ} (hx : x ^ 2 + y ^ 2 = p)
    (hu : u ^ 2 + v ^ 2 = p) (hd : (p : ℤ) ∣ x - u) : x = u := by
  have hp5' : (5 : ℤ) ≤ p := by exact_mod_cast hp5
  have hp0 : (0 : ℤ) ≤ p := by linarith
  have hlt : (x - u) ^ 2 < (p : ℤ) ^ 2 := by
    nlinarith [sq_nonneg (x + u), sq_nonneg y, sq_nonneg v]
  have habs : |x - u| < (p : ℤ) := abs_lt_of_sq_lt_sq hlt hp0
  have h0 : x - u = 0 := Int.eq_zero_of_abs_lt_dvd hd habs
  linarith

/-- If `x ^ 2 + y ^ 2 = p = u ^ 2 + v ^ 2` with `p ≥ 5` and `x`, `u` have the same image in
`ZMod p`, then `x = u`. -/
theorem cm2K_eq_of_intCast_eq {p : ℕ} (hp5 : 5 ≤ p) {x y u v : ℤ} (hx : x ^ 2 + y ^ 2 = p)
    (hu : u ^ 2 + v ^ 2 = p) (hd : (x : ZMod p) = (u : ZMod p)) : x = u := by
  apply cm2K_eq_of_dvd_sub hp5 hx hu
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hd, sub_self]

/-- If `x ^ 2 + y ^ 2 = p` with `p ≥ 5` and `y ≠ 0`, then `y` is nonzero modulo `p`:
indeed `y ^ 2 ≤ p < p ^ 2`. -/
theorem cm2K_intCast_ne_zero {p : ℕ} (hp5 : 5 ≤ p) {x y : ℤ} (hx : x ^ 2 + y ^ 2 = p)
    (hy : y ≠ 0) : (y : ZMod p) ≠ 0 := by
  intro h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  have hp5' : (5 : ℤ) ≤ p := by exact_mod_cast hp5
  have hp0 : (0 : ℤ) ≤ p := by linarith
  have hlt : y ^ 2 < (p : ℤ) ^ 2 := by
    nlinarith [sq_nonneg x]
  have habs : |y| < (p : ℤ) := abs_lt_of_sq_lt_sq hlt hp0
  exact hy (Int.eq_zero_of_abs_lt_dvd h0 habs)

/-- If `A ^ 2 + B ^ 2 = p` then `A ^ 2 + B ^ 2 = 0` in `ZMod p`. -/
theorem cm2K_sq_add_sq_eq_zero {p : ℕ} {A B : ℤ} (h : A ^ 2 + B ^ 2 = p) :
    (A : ZMod p) ^ 2 + (B : ZMod p) ^ 2 = 0 := by
  have e : ((A ^ 2 + B ^ 2 : ℤ) : ZMod p) = ((p : ℤ) : ZMod p) := by rw [h]
  rw [Int.cast_add, Int.cast_pow, Int.cast_pow, Int.cast_natCast, ZMod.natCast_self] at e
  exact e
end OMAACM2
end cm2K_piece

section cm2E_piece

namespace OMAACM2

/-- The pairs (a, b) with a = 1 mod 4 and b even are closed under Gaussian multiplication. -/
lemma cm2E_mod_mul {a b c d : ℤ} (ha : a % 4 = 1) (hb : b % 2 = 0) (hc : c % 4 = 1)
    (hd : d % 2 = 0) : (a * c + -1 * b * d) % 4 = 1 ∧ (a * d + b * c) % 2 = 0 := by
  obtain ⟨a', rfl⟩ : ∃ k, a = 4 * k + 1 := ⟨a / 4, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ k, c = 4 * k + 1 := ⟨c / 4, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
  have h1 : (4 * a' + 1) * (4 * c' + 1) + -1 * (2 * b') * (2 * d')
      = 4 * (4 * (a' * c') + a' + c' - b' * d') + 1 := by ring
  have h2 : (4 * a' + 1) * (2 * d') + 2 * b' * (4 * c' + 1)
      = 2 * (4 * (a' * d') + d' + 4 * (b' * c') + b') := by ring
  rw [h1, h2]
  constructor <;> omega

/-- The imaginary part of a product of two such pairs is the sum of the imaginary parts
modulo 8. -/
lemma cm2E_mod_eight {a b c d : ℤ} (ha : a % 4 = 1) (hb : b % 2 = 0) (hc : c % 4 = 1)
    (hd : d % 2 = 0) : (a * d + b * c) % 8 = (b + d) % 8 := by
  obtain ⟨a', rfl⟩ : ∃ k, a = 4 * k + 1 := ⟨a / 4, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ k, c = 4 * k + 1 := ⟨c / 4, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
  have h1 : (4 * a' + 1) * (2 * d') + 2 * b' * (4 * c' + 1)
      = 8 * (a' * d' + b' * c') + (2 * b' + 2 * d') := by ring
  rw [h1]
  omega

/-- Cancellation: if (a, b) and the product (a, b) (c, d) are such pairs, then so is (c, d). -/
lemma cm2E_mod_cancel {a b c d : ℤ} (ha : a % 4 = 1) (hb : b % 2 = 0)
    (h1 : (a * c + -1 * b * d) % 4 = 1) (h2 : (a * d + b * c) % 2 = 0) :
    c % 4 = 1 ∧ d % 2 = 0 := by
  obtain ⟨a', rfl⟩ : ∃ k, a = 4 * k + 1 := ⟨a / 4, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
  have e2 : (4 * a' + 1) * d + 2 * b' * c = 2 * (2 * (a' * d) + b' * c) + d := by ring
  rw [e2] at h2
  have hd : d % 2 = 0 := by omega
  obtain ⟨d', rfl⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
  have e1 : (4 * a' + 1) * c + -1 * (2 * b') * (2 * d') = 4 * (a' * c - b' * d') + c := by ring
  rw [e1] at h1
  exact ⟨by omega, hd⟩

/-- The norm a ^ 2 + b ^ 2 of such a pair is 1 mod 4. -/
lemma cm2E_mod_norm {a b : ℤ} (ha : a % 4 = 1) (hb : b % 2 = 0) :
    (a * a - -1 * b * b) % 4 = 1 := by
  obtain ⟨a', rfl⟩ : ∃ k, a = 4 * k + 1 := ⟨a / 4, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
  have e : (4 * a' + 1) * (4 * a' + 1) - -1 * (2 * b') * (2 * b')
      = 4 * (4 * (a' * a') + 2 * a' + b' * b') + 1 := by ring
  rw [e]
  omega

/-- If a ^ 2 + b ^ 2 is odd then exactly one of a, b is odd. -/
lemma cm2E_mod_parity {a b : ℤ} (h : (a * a - -1 * b * b) % 2 = 1) :
    (a % 2 = 1 ∧ b % 2 = 0) ∨ (a % 2 = 0 ∧ b % 2 = 1) := by
  rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
    rcases Int.emod_two_eq_zero_or_one b with hb | hb
  · exfalso
    obtain ⟨a', rfl⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
    have e : (2 * a') * (2 * a') - -1 * (2 * b') * (2 * b')
        = 2 * (2 * (a' * a') + 2 * (b' * b')) := by ring
    rw [e] at h
    omega
  · exact Or.inr ⟨ha, hb⟩
  · exact Or.inl ⟨ha, hb⟩
  · exfalso
    obtain ⟨a', rfl⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
    have e : (2 * a' + 1) * (2 * a' + 1) - -1 * (2 * b' + 1) * (2 * b' + 1)
        = 2 * (2 * (a' * a') + 2 * a' + 2 * (b' * b') + 2 * b' + 1) := by ring
    rw [e] at h
    omega

/-- The unit `i ^ (b / 2)` of the Gaussian integers attached to an even integer `b`. -/
def cm2E_unit (b : ℤ) : GaussianInt :=
  if b % 8 = 0 then 1 else if b % 8 = 4 then -1 else if b % 8 = 2 then ⟨0, 1⟩ else ⟨0, -1⟩

/-- The unit depends only on `b` modulo 8. -/
lemma cm2E_unit_congr {b d : ℤ} (h : b % 8 = d % 8) : cm2E_unit b = cm2E_unit d := by
  unfold cm2E_unit
  rw [h]

/-- The unit is multiplicative on the even integers. -/
lemma cm2E_unit_add {b d : ℤ} (hb : b % 2 = 0) (hd : d % 2 = 0) :
    cm2E_unit (b + d) = cm2E_unit b * cm2E_unit d := by
  have hb' : b % 8 = 0 ∨ b % 8 = 2 ∨ b % 8 = 4 ∨ b % 8 = 6 := by omega
  have hd' : d % 8 = 0 ∨ d % 8 = 2 ∨ d % 8 = 4 ∨ d % 8 = 6 := by omega
  have e : (b + d) % 8 = (b % 8 + d % 8) % 8 := Int.add_emod b d 8
  unfold cm2E_unit
  rw [e]
  rcases hb' with h | h | h | h <;> rcases hd' with k | k | k | k <;> rw [h, k] <;> decide

/-- The unit of the opposite integer is the conjugate unit. -/
lemma cm2E_unit_neg {b : ℤ} (hb : b % 2 = 0) : cm2E_unit (-b) = star (cm2E_unit b) := by
  have hb' : b % 8 = 0 ∨ b % 8 = 2 ∨ b % 8 = 4 ∨ b % 8 = 6 := by omega
  have e : (-b) % 8 = (8 - b % 8) % 8 := by omega
  unfold cm2E_unit
  rw [e]
  rcases hb' with h | h | h | h <;> rw [h] <;> decide

/-- The unit has norm one. -/
lemma cm2E_unit_mul_star (b : ℤ) : cm2E_unit b * star (cm2E_unit b) = 1 := by
  unfold cm2E_unit
  split_ifs <;> decide

/-- The set of the Gaussian integers of norm n with real part 1 mod 4 and even imaginary part. -/
noncomputable def cm2E_Set (n : ℕ) : Finset GaussianInt :=
  (((Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n)).filter
    (fun v : ℤ × ℤ ↦ v.1 ^ 2 + v.2 ^ 2 = n ∧ v.1 % 4 = 1 ∧ v.2 % 2 = 0)).image
    (fun v : ℤ × ℤ ↦ (⟨v.1, v.2⟩ : GaussianInt))

/-- Membership in the set: the box in the definition is large enough. -/
lemma cm2E_mem_set {n : ℕ} {α : GaussianInt} :
    α ∈ cm2E_Set n ↔ α.norm = n ∧ α.re % 4 = 1 ∧ α.im % 2 = 0 := by
  unfold cm2E_Set
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨-, h1, h2, h3⟩, rfl⟩
    refine ⟨?_, h2, h3⟩
    rw [Zsqrtd.norm_def]
    simp only
    linarith
  · rintro ⟨h1, h2, h3⟩
    rw [Zsqrtd.norm_def] at h1
    have ha : α.re ≤ α.re ^ 2 := Int.le_self_sq _
    have ha' : -α.re ≤ α.re ^ 2 := by
      have h := Int.le_self_sq (-α.re)
      rwa [neg_sq] at h
    have hb : α.im ≤ α.im ^ 2 := Int.le_self_sq _
    have hb' : -α.im ≤ α.im ^ 2 := by
      have h := Int.le_self_sq (-α.im)
      rwa [neg_sq] at h
    have hra : 0 ≤ α.re ^ 2 := sq_nonneg _
    have hrb : 0 ≤ α.im ^ 2 := sq_nonneg _
    have hn : α.re ^ 2 + α.im ^ 2 = n := by linarith
    refine ⟨α.re, α.im, ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, hn, h2, h3⟩, rfl⟩ <;> linarith

/-- The imaginary part of a finite sum of Gaussian integers. -/
lemma cm2E_im_sum {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Zsqrtd.im_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.im_add, ih]

/-- The set is stable under complex conjugation. -/
lemma cm2E_star_mem {n : ℕ} {α : GaussianInt} (h : α ∈ cm2E_Set n) : star α ∈ cm2E_Set n := by
  rw [cm2E_mem_set] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [Zsqrtd.norm_conj]; exact h1, h2, ?_⟩
  rw [Zsqrtd.im_star]
  omega

/-- The set is empty unless n is 1 mod 4. -/
lemma cm2E_set_eq_empty {n : ℕ} (h : n % 4 ≠ 1) : cm2E_Set n = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro α hα
  rw [cm2E_mem_set] at hα
  obtain ⟨h1, h2, h3⟩ := hα
  have h4 := cm2E_mod_norm h2 h3
  rw [← Zsqrtd.norm_def, h1] at h4
  omega

/-- A Gaussian integer is a unit exactly when its norm is one. -/
lemma cm2E_norm_eq_one_iff (u : GaussianInt) : u.norm = 1 ↔ IsUnit u :=
  Zsqrtd.norm_eq_one_iff' (by norm_num) u

/-- The units of the Gaussian integers are 1, -1, i, -i. -/
lemma cm2E_unit_cases {u : GaussianInt} (hu : IsUnit u) :
    u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  have h := (cm2E_norm_eq_one_iff u).mpr hu
  rw [Zsqrtd.norm_def] at h
  obtain ⟨a, b⟩ := u
  simp only at h
  have ha1 : a * a ≤ 1 := by nlinarith [mul_self_nonneg b]
  have hb1 : b * b ≤ 1 := by nlinarith [mul_self_nonneg a]
  have ha2 : -1 ≤ a := by nlinarith
  have ha3 : a ≤ 1 := by nlinarith
  have hb2 : -1 ≤ b := by nlinarith
  have hb3 : b ≤ 1 := by nlinarith
  have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact absurd h (by norm_num)
  · exact Or.inr (Or.inl rfl)
  · exact absurd h (by norm_num)
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact absurd h (by norm_num)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact absurd h (by norm_num)
  · exact Or.inl rfl
  · exact absurd h (by norm_num)

/-- Two associated Gaussian integers with real part 1 mod 4 and even imaginary part are equal. -/
lemma cm2E_eq_of_associated {α β : GaussianInt} (h : Associated α β) (ha1 : α.re % 4 = 1)
    (ha2 : α.im % 2 = 0) (hb1 : β.re % 4 = 1) (hb2 : β.im % 2 = 0) : α = β := by
  obtain ⟨u, rfl⟩ := h
  rcases cm2E_unit_cases u.isUnit with hu | hu | hu | hu
  · rw [hu, mul_one]
  · exfalso
    rw [hu] at hb1
    simp only [mul_neg, mul_one, Zsqrtd.re_neg] at hb1
    omega
  · exfalso
    rw [hu] at hb1
    simp only [Zsqrtd.re_mul] at hb1
    omega
  · exfalso
    rw [hu] at hb1
    simp only [Zsqrtd.re_mul] at hb1
    omega

/-- A Gaussian integer of odd norm has an associate with real part 1 mod 4, even imaginary part. -/
lemma cm2E_exists_unit {α : GaussianInt} (h : α.norm % 2 = 1) :
    ∃ u : GaussianInt, IsUnit u ∧ (u * α).re % 4 = 1 ∧ (u * α).im % 2 = 0 := by
  rw [Zsqrtd.norm_def] at h
  have hI : IsUnit (⟨0, 1⟩ : GaussianInt) := (cm2E_norm_eq_one_iff _).mp rfl
  have hI' : IsUnit (⟨0, -1⟩ : GaussianInt) := (cm2E_norm_eq_one_iff _).mp rfl
  rcases cm2E_mod_parity h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rcases (by omega : α.re % 4 = 1 ∨ α.re % 4 = 3) with h4 | h4
    · refine ⟨1, isUnit_one, ?_, ?_⟩
      · rw [one_mul]
        exact h4
      · rw [one_mul]
        exact hb
    · refine ⟨-1, isUnit_one.neg, ?_, ?_⟩
      · simp only [neg_mul, one_mul, Zsqrtd.re_neg]
        omega
      · simp only [neg_mul, one_mul, Zsqrtd.im_neg]
        omega
  · rcases (by omega : α.im % 4 = 1 ∨ α.im % 4 = 3) with h4 | h4
    · refine ⟨⟨0, -1⟩, hI', ?_, ?_⟩
      · simp only [Zsqrtd.re_mul]
        omega
      · simp only [Zsqrtd.im_mul]
        omega
    · refine ⟨⟨0, 1⟩, hI, ?_, ?_⟩
      · simp only [Zsqrtd.re_mul]
        omega
      · simp only [Zsqrtd.im_mul]
        omega

/-- The only element of norm 1 in the sets is 1. -/
lemma cm2E_set_one : cm2E_Set 1 = {1} := by
  ext α
  rw [cm2E_mem_set, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hu : IsUnit α := (cm2E_norm_eq_one_iff α).mp (by rw [h1, Nat.cast_one])
    exact cm2E_eq_of_associated (α := α) (β := 1) (associated_one_iff_isUnit.mpr hu) h2 h3
      rfl rfl
  · rintro rfl
    exact ⟨by rw [Zsqrtd.norm_one, Nat.cast_one], rfl, rfl⟩

/-- The sets are closed under multiplication. -/
lemma cm2E_mul_mem {m n : ℕ} {β γ : GaussianInt} (hβ : β ∈ cm2E_Set m) (hγ : γ ∈ cm2E_Set n) :
    β * γ ∈ cm2E_Set (m * n) := by
  rw [cm2E_mem_set] at hβ hγ ⊢
  obtain ⟨h1, h2, h3⟩ := hβ
  obtain ⟨k1, k2, k3⟩ := hγ
  have h4 := cm2E_mod_mul h2 h3 k2 k3
  refine ⟨?_, ?_, ?_⟩
  · rw [Zsqrtd.norm_mul, h1, k1, Nat.cast_mul]
  · rw [Zsqrtd.re_mul]
    exact h4.1
  · rw [Zsqrtd.im_mul]
    exact h4.2

/-- Cancellation: if β of norm k and β γ of norm k m are in the sets, so is γ, of norm m. -/
lemma cm2E_mem_of_mul_mem {k m : ℕ} {β γ : GaussianInt} (hβ : β ∈ cm2E_Set k)
    (h : β * γ ∈ cm2E_Set (k * m)) : γ ∈ cm2E_Set m := by
  rw [cm2E_mem_set] at hβ h ⊢
  obtain ⟨h1, h2, h3⟩ := hβ
  obtain ⟨k1, k2, k3⟩ := h
  have hk4 : (k : ℤ) % 4 = 1 := by
    rw [← h1, Zsqrtd.norm_def]
    exact cm2E_mod_norm h2 h3
  have hk0 : (k : ℤ) ≠ 0 := by omega
  rw [Zsqrtd.re_mul] at k2
  rw [Zsqrtd.im_mul] at k3
  have hM := cm2E_mod_cancel h2 h3 k2 k3
  refine ⟨?_, hM.1, hM.2⟩
  rw [Zsqrtd.norm_mul, h1, Nat.cast_mul] at k1
  exact mul_left_cancel₀ hk0 k1

/-- The sets are closed under powers. -/
lemma cm2E_pow_mem {n : ℕ} {β : GaussianInt} (hβ : β ∈ cm2E_Set n) (k : ℕ) :
    β ^ k ∈ cm2E_Set (n ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, cm2E_set_one]
    exact Finset.mem_singleton_self 1
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact cm2E_mul_mem ih hβ

/-- The norm of gcd(α, m) is m when the norm of α is m n with m and n coprime. -/
lemma cm2E_norm_gcd {m n : ℕ} (h : m.Coprime n) {α : GaussianInt}
    (hα : α.norm = (m : ℤ) * n) : (EuclideanDomain.gcd α (m : GaussianInt)).norm = m := by
  have h1 : EuclideanDomain.gcd α (m : GaussianInt) ∣ α := EuclideanDomain.gcd_dvd_left _ _
  have h2 : EuclideanDomain.gcd α (m : GaussianInt) ∣ (m : GaussianInt) :=
    EuclideanDomain.gcd_dvd_right _ _
  have hgxy := EuclideanDomain.gcd_eq_gcd_ab α (m : GaussianInt)
  generalize EuclideanDomain.gcdA α (m : GaussianInt) = x at hgxy
  generalize EuclideanDomain.gcdB α (m : GaussianInt) = y at hgxy
  generalize EuclideanDomain.gcd α (m : GaussianInt) = g at h1 h2 hgxy ⊢
  have h3 : g.norm ∣ (m : ℤ) * n := by
    obtain ⟨c, hc⟩ := h1
    rw [← hα, hc, Zsqrtd.norm_mul]
    exact Dvd.intro _ rfl
  have h4 : g.norm ∣ (m : ℤ) * m := by
    obtain ⟨c, hc⟩ := h2
    have hm : ((m : GaussianInt)).norm = (m : ℤ) * m := Zsqrtd.norm_natCast m
    rw [← hm, hc, Zsqrtd.norm_mul]
    exact Dvd.intro _ rfl
  have h5 : g.norm ∣ (m : ℤ) := by
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr h
    have e : (m : ℤ) = u * ((m : ℤ) * m) + v * ((m : ℤ) * n) := by
      linear_combination (-(m : ℤ)) * huv
    rw [e]
    exact dvd_add (Dvd.dvd.mul_left h4 u) (Dvd.dvd.mul_left h3 v)
  have h6 : (m : ℤ) ∣ g.norm := by
    rw [← Zsqrtd.intCast_dvd_intCast (d := -1), Zsqrtd.norm_eq_mul_conj]
    have hαα : α * star α = (m : GaussianInt) * n := by
      rw [← Zsqrtd.norm_eq_mul_conj, hα]
      push_cast
      ring
    refine ⟨(n : GaussianInt) * (x * star x) + α * x * star y + y * star α * star x
      + m * (y * star y), ?_⟩
    rw [hgxy, star_add, star_mul, star_mul, star_natCast]
    push_cast
    linear_combination (x * star x) * hαα
  exact Int.dvd_antisymm (GaussianInt.norm_nonneg g) (Int.natCast_nonneg m) h5 h6

/-- Existence of the factorization of an element of the set of norm m n with m and n coprime. -/
lemma cm2E_exists_factor {m n : ℕ} (h : m.Coprime n) {α : GaussianInt}
    (hα : α ∈ cm2E_Set (m * n)) : ∃ β ∈ cm2E_Set m, ∃ γ ∈ cm2E_Set n, β * γ = α := by
  have hα' := cm2E_mem_set.mp hα
  obtain ⟨h1, h2, h3⟩ := hα'
  have h1' : α.norm = (m : ℤ) * n := by rw [h1, Nat.cast_mul]
  have hnorm4 : α.norm % 4 = 1 := by
    rw [Zsqrtd.norm_def]
    exact cm2E_mod_norm h2 h3
  have hg := cm2E_norm_gcd h h1'
  have hgdvd : EuclideanDomain.gcd α (m : GaussianInt) ∣ α :=
    EuclideanDomain.gcd_dvd_left _ _
  generalize EuclideanDomain.gcd α (m : GaussianInt) = g at hg hgdvd
  have hmn : ((m : ℤ) * n) % 4 = 1 := by
    rw [← h1']
    exact hnorm4
  have hm2 : (m : ℤ) % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one (m : ℤ) with hm | hm
    · exfalso
      obtain ⟨k, hk⟩ : ∃ k, (m : ℤ) = 2 * k := ⟨m / 2, by omega⟩
      rw [hk] at hmn
      have e : 2 * k * n = 2 * (k * n) := by ring
      rw [e] at hmn
      omega
    · exact hm
  obtain ⟨u, hu, hu1, hu2⟩ := cm2E_exists_unit (α := g) (by rw [hg]; exact hm2)
  have hβ : u * g ∈ cm2E_Set m := by
    rw [cm2E_mem_set]
    refine ⟨?_, hu1, hu2⟩
    rw [Zsqrtd.norm_mul, hg, (cm2E_norm_eq_one_iff u).mpr hu, one_mul]
  obtain ⟨γ, hγ⟩ := (hu.mul_left_dvd).mpr hgdvd
  rw [hγ] at hα
  exact ⟨u * g, hβ, γ, cm2E_mem_of_mul_mem hβ hα, hγ.symm⟩

/-- Gaussian integers with coprime norms are coprime. -/
lemma cm2E_isCoprime {m n : ℕ} (h : m.Coprime n) {β γ : GaussianInt} (hβ : β.norm = m)
    (hγ : γ.norm = n) : IsCoprime β γ := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr h
  refine ⟨(u : GaussianInt) * star β, (v : GaussianInt) * star γ, ?_⟩
  have h1 : β * star β = ((m : ℤ) : GaussianInt) := by rw [← Zsqrtd.norm_eq_mul_conj, hβ]
  have h2 : γ * star γ = ((n : ℤ) : GaussianInt) := by rw [← Zsqrtd.norm_eq_mul_conj, hγ]
  have h3 : ((u * m + v * n : ℤ) : GaussianInt) = 1 := by rw [huv, Int.cast_one]
  push_cast at h1 h2 h3
  linear_combination (u : GaussianInt) * h1 + (v : GaussianInt) * h2 + h3

/-- Uniqueness of the factorization. -/
lemma cm2E_factor_unique {m n : ℕ} (h : m.Coprime n) {β β' γ γ' : GaussianInt}
    (hβ : β ∈ cm2E_Set m) (hβ' : β' ∈ cm2E_Set m) (hγ : γ ∈ cm2E_Set n) (hγ' : γ' ∈ cm2E_Set n)
    (he : β * γ = β' * γ') : β = β' ∧ γ = γ' := by
  rw [cm2E_mem_set] at hβ hβ' hγ hγ'
  have h1 : β ∣ β' := (cm2E_isCoprime h hβ.1 hγ'.1).dvd_of_dvd_mul_right ⟨γ, he.symm⟩
  have h2 : β' ∣ β := (cm2E_isCoprime h hβ'.1 hγ.1).dvd_of_dvd_mul_right ⟨γ', he⟩
  have h3 : β = β' :=
    cm2E_eq_of_associated (associated_of_dvd_dvd h1 h2) hβ.2.1 hβ.2.2 hβ'.2.1 hβ'.2.2
  refine ⟨h3, ?_⟩
  subst h3
  have hβ0 : β ≠ 0 := by
    rintro rfl
    have h4 := hβ.2.1
    rw [Zsqrtd.re_zero] at h4
    omega
  exact mul_left_cancel₀ hβ0 he

/-- A Gaussian integer whose norm is a prime number is prime. -/
lemma cm2E_prime_of_norm {p : ℕ} (hp : p.Prime) {w : GaussianInt} (h : w.norm = p) :
    Prime w := by
  apply Irreducible.prime
  rw [irreducible_iff]
  constructor
  · intro hu
    have h1 := (cm2E_norm_eq_one_iff w).mpr hu
    rw [h] at h1
    exact hp.ne_one (by exact_mod_cast h1)
  · intro a b hab
    have hn : a.norm * b.norm = p := by rw [← Zsqrtd.norm_mul, ← hab, h]
    have hn' : a.norm.natAbs * b.norm.natAbs = p := by
      rw [← Int.natAbs_mul, hn, Int.natAbs_natCast]
    rcases Nat.Prime.eq_one_or_self_of_dvd hp _ (Dvd.intro _ hn') with h1 | h1
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp h1)
    · right
      rw [h1] at hn'
      have h2 : b.norm.natAbs = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hn', mul_one])
      exact Zsqrtd.norm_eq_one_iff.mp h2

/-- An element of the sets whose norm is a prime number is not divisible by its conjugate. -/
lemma cm2E_not_star_dvd {p : ℕ} (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cm2E_Set p) :
    ¬ star w ∣ w := by
  intro hdvd
  have hw' := cm2E_star_mem hw
  rw [cm2E_mem_set] at hw hw'
  obtain ⟨c, hc⟩ := hdvd
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hn : (star w).norm * c.norm = (p : ℤ) * 1 := by
    rw [← Zsqrtd.norm_mul, ← hc, hw.1, mul_one]
  rw [hw'.1] at hn
  have hc1 : c.norm = 1 := mul_left_cancel₀ hp0 hn
  have hu : IsUnit c := (cm2E_norm_eq_one_iff c).mp hc1
  have hassoc : Associated (star w) w := ⟨hu.unit, by rw [IsUnit.unit_spec]; exact hc.symm⟩
  have heq := cm2E_eq_of_associated hassoc hw'.2.1 hw'.2.2 hw.2.1 hw.2.2
  have him : w.im = 0 := by
    have e := congrArg Zsqrtd.im heq
    rw [Zsqrtd.im_star] at e
    omega
  have hnorm := hw.1
  rw [Zsqrtd.norm_def, him] at hnorm
  have hsq : IsSquare (p : ℤ) := ⟨w.re, by linarith⟩
  exact (Nat.prime_iff_prime_int.mp hp).not_isSquare hsq

/-- The elements of norm p ^ (k + 1) are w ^ (k + 1) and star w times the elements of norm p ^ k. -/
lemma cm2E_set_succ {p : ℕ} (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cm2E_Set p) (k : ℕ) :
    cm2E_Set (p ^ (k + 1)) =
      insert (w ^ (k + 1)) ((cm2E_Set (p ^ k)).image (fun β => star w * β)) := by
  have hs : star w ∈ cm2E_Set p := cm2E_star_mem hw
  have hsprime : Prime (star w) := cm2E_prime_of_norm hp (cm2E_mem_set.mp hs).1
  have hwpow : w ^ (k + 1) ∈ cm2E_Set (p ^ (k + 1)) := cm2E_pow_mem hw (k + 1)
  have hws : w * star w = (p : GaussianInt) := by
    rw [← Zsqrtd.norm_eq_mul_conj, (cm2E_mem_set.mp hw).1]
    exact Int.cast_natCast p
  ext α
  rw [Finset.mem_insert, Finset.mem_image]
  constructor
  · intro hα
    by_cases hdvd : star w ∣ α
    · right
      obtain ⟨β, rfl⟩ := hdvd
      rw [pow_succ'] at hα
      exact ⟨β, cm2E_mem_of_mul_mem hs hα, rfl⟩
    · left
      have hα' := cm2E_mem_set.mp hα
      have hpow : star w ^ (k + 1) ∣ α * star α := by
        rw [← Zsqrtd.norm_eq_mul_conj, hα'.1]
        push_cast
        rw [← hws, mul_pow]
        exact Dvd.intro_left _ rfl
      have h1 : star w ^ (k + 1) ∣ star α := hsprime.pow_dvd_of_dvd_mul_left _ hdvd hpow
      obtain ⟨c, hc⟩ := h1
      have h2 : α = w ^ (k + 1) * star c := by
        have e := congrArg star hc
        rw [star_star, star_mul', star_pow, star_star] at e
        exact e
      have hpk : ((p : ℤ) ^ (k + 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
      have hwpow' := cm2E_mem_set.mp hwpow
      have hn : (w ^ (k + 1)).norm * (star c).norm = (p : ℤ) ^ (k + 1) * 1 := by
        rw [← Zsqrtd.norm_mul, ← h2, hα'.1]
        push_cast
        ring
      rw [hwpow'.1] at hn
      push_cast at hn
      have hc1 : (star c).norm = 1 := mul_left_cancel₀ hpk hn
      have hu : IsUnit (star c) := (cm2E_norm_eq_one_iff _).mp hc1
      have hassoc : Associated (w ^ (k + 1)) α :=
        ⟨hu.unit, by rw [IsUnit.unit_spec]; exact h2.symm⟩
      exact (cm2E_eq_of_associated hassoc hwpow'.2.1 hwpow'.2.2 hα'.2.1 hα'.2.2).symm
  · rintro (rfl | ⟨β, hβ, rfl⟩)
    · exact hwpow
    · rw [pow_succ']
      exact cm2E_mul_mem hs hβ

/-- A prime p = 1 mod 4 is the norm of an element of the sets. -/
lemma cm2E_exists_mem_prime {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) : ∃ w, w ∈ cm2E_Set p := by
  have hfact : Fact p.Prime := Fact.mk hp
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hnorm : (⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt).norm = p := by
    rw [Zsqrtd.norm_def]
    simp only
    have e : ((a ^ 2 + b ^ 2 : ℕ) : ℤ) = p := by rw [hab]
    push_cast at e
    linarith
  obtain ⟨u, hu, hu1, hu2⟩ :=
    cm2E_exists_unit (α := ⟨(a : ℤ), (b : ℤ)⟩) (by rw [hnorm]; omega)
  refine ⟨u * ⟨(a : ℤ), (b : ℤ)⟩, ?_⟩
  rw [cm2E_mem_set]
  refine ⟨?_, hu1, hu2⟩
  rw [Zsqrtd.norm_mul, hnorm, (cm2E_norm_eq_one_iff u).mpr hu, one_mul]
end OMAACM2
end cm2E_piece

namespace OMAACM8

/-- The quadratic character of conductor 8 (the Kronecker symbol `(2 / n)`), with integer values. -/
def chi8Z (n : ℕ) : ℤ :=
  if n % 8 = 1 ∨ n % 8 = 7 then 1 else if n % 8 = 3 ∨ n % 8 = 5 then -1 else 0
end OMAACM8

section cm8CntA_piece

namespace OMAACM8

/-- The value of `chi8Z` at a number that is `1` modulo `4`. -/
theorem cm8CntA_chi8Z_eq_neg_one_pow (p : ℕ) (hp : p % 4 = 1) :
    chi8Z p = (-1) ^ ((p - 1) / 4) := by
  have h8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
  rcases h8 with h8 | h8
  · have he : Even ((p - 1) / 4) := Nat.even_iff.mpr (by omega)
    rw [he.neg_one_pow, chi8Z, if_pos (Or.inl h8)]
  · have ho : Odd ((p - 1) / 4) := Nat.odd_iff.mpr (by omega)
    rw [ho.neg_one_pow, chi8Z, if_neg (by omega), if_pos (Or.inr h8)]

/-- `chi8Z` is the character `χ₈` of Mathlib. -/
theorem cm8CntA_chi8Z_eq_chi8 (n : ℕ) : chi8Z n = ZMod.χ₈ n := by
  rw [ZMod.χ₈_nat_eq_if_mod_eight, chi8Z]
  split_ifs <;> omega

/-- `chi8Z` takes the value `1` or `-1` at a number that is `1` modulo `4`. -/
theorem cm8CntA_chi8Z_eq_or (p : ℕ) (hp : p % 4 = 1) : chi8Z p = 1 ∨ chi8Z p = -1 := by
  have h8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
  rcases h8 with h8 | h8
  · left
    rw [chi8Z, if_pos (Or.inl h8)]
  · right
    rw [chi8Z, if_neg (by omega), if_pos (Or.inr h8)]

/-- `(-1) ^ ((p - 1) / 4) = chi8Z p` in `ZMod p`, for `p % 4 = 1`. -/
theorem cm8CntA_neg_one_pow (p : ℕ) (hp : p % 4 = 1) :
    (-1 : ZMod p) ^ ((p - 1) / 4) = ((chi8Z p : ℤ) : ZMod p) := by
  rw [cm8CntA_chi8Z_eq_neg_one_pow p hp, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- `4 ^ ((p - 1) / 4) = chi8Z p` in `ZMod p`, for a prime `p` with `p % 4 = 1`: Euler's criterion
and the value of the Legendre symbol of `2`. -/
theorem cm8CntA_four_pow (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    (4 : ZMod p) ^ ((p - 1) / 4) = ((chi8Z p : ℤ) : ZMod p) := by
  have hp2 : p ≠ 2 := by omega
  have hF : ringChar (ZMod p) ≠ 2 := OMAACM2.cm2C_ringChar_ne_two p hp2
  have h := FiniteField.two_pow_card hF
  rw [ZMod.card] at h
  have h4 : (4 : ZMod p) = 2 ^ 2 := by norm_num
  have he : 2 * ((p - 1) / 4) = p / 2 := by omega
  rw [h4, ← pow_mul, he, h, cm8CntA_chi8Z_eq_chi8]

/-- `(-4) ^ ((p - 1) / 4) = 1` in `ZMod p`, for a prime `p` with `p % 4 = 1`. -/
theorem cm8CntA_neg_four_pow (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    (-4 : ZMod p) ^ ((p - 1) / 4) = 1 := by
  have h4 : (-4 : ZMod p) = -1 * 4 := by ring
  rw [h4, mul_pow, cm8CntA_neg_one_pow p hp, cm8CntA_four_pow p hp, ← Int.cast_mul]
  rcases cm8CntA_chi8Z_eq_or p hp with h | h <;> rw [h] <;> norm_num

/-- The number of points of `y² = x³ - d x` modulo an odd prime `p` not dividing `d`: it is
`p + 1` if `p % 4 = 3`, and `p + 1 - 2 * A` with `A ^ 2 + B ^ 2 = p` if `p % 4 = 1`. -/
theorem cm8CntA_card_point_gen (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (d : ℤ)
    (hd : (d : ZMod p) ≠ 0) :
    (p % 4 = 3 → (Nat.card ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = p + 1) ∧
    (p % 4 = 1 → ∃ A B : ℤ, A ^ 2 + B ^ 2 = p ∧
      (Nat.card ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
        (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = p + 1 - 2 * A) := by
  have hF : ringChar (ZMod p) ≠ 2 := OMAACM2.cm2C_ringChar_ne_two p hp2
  have hcard := OMAACM2.cm2C_card_point_eq p hp2 d hd
  have hχ : quadraticChar (ZMod p) (-1) = ZMod.χ₄ p := by
    rw [quadraticChar_neg_one hF, ZMod.card]
  constructor
  ·
    intro h3
    have hneg : quadraticChar (ZMod p) (-1) = -1 := by
      rw [hχ, ZMod.χ₄_nat_three_mod_four h3]
    have hS : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) * x) = 0 :=
      OMAACM2.cm2B_sum_char_odd hneg (fun x => x ^ 3 - (d : ZMod p) * x) (fun x => by ring)
    rw [hcard, hS, add_zero]
  ·
    intro h1
    have hneg : quadraticChar (ZMod p) (-1) = 1 := by
      rw [hχ, ZMod.χ₄_nat_one_mod_four h1]
    obtain ⟨A, B, hAB, hS⟩ :=
      OMAACM2.cm2B_exists_sq_add_sq_jac hF hneg (neg_ne_zero.mpr hd)
    rw [ZMod.card] at hAB
    refine ⟨A, B, hAB, ?_⟩
    have hS' : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) * x) = -(2 * A) := by
      rw [← hS]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      congr 1
      ring
    rw [hcard, hS']
    ring

/-- An odd prime is `1` or `3` modulo `4`. -/
theorem cm8CntA_mod_four (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    p % 4 = 1 ∨ p % 4 = 3 := by
  have h := hp.out.eq_two_or_odd
  omega

/-- `2` is nonzero modulo an odd prime. -/
theorem cm8CntA_two_ne_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 :=
  Ring.two_ne_zero (OMAACM2.cm2C_ringChar_ne_two p hp2)

/-- The image of the integer `4` is nonzero modulo an odd prime. -/
theorem cm8CntA_four_ne_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((4 : ℤ) : ZMod p) ≠ 0 := by
  have h2 := cm8CntA_two_ne_zero p hp2
  have h22 : ((4 : ℤ) : ZMod p) = 2 * 2 := by norm_num
  rw [h22]
  exact mul_ne_zero h2 h2
end OMAACM8
end cm8CntA_piece

section tw4REP_piece

namespace OMAATW

/-- The value of `OMAACM8.chi8Z (a ^ 2 + b ^ 2)` for `a ≡ 1 (mod 4)` and `b` even. -/
def tw4REP_chi (b : ℤ) : ℤ := if b % 4 = 0 then 1 else -1

/-- For `a ≡ 1 (mod 4)` and `b` even, `a ^ 2 + b ^ 2` is `1` modulo `8` if `4` divides `b` and `5`
modulo `8` otherwise, so that the character `OMAACM8.chi8Z` takes the value `tw4REP_chi b`. -/
lemma tw4REP_chi8Z {a b : ℤ} {m : ℕ} (h : a ^ 2 + b ^ 2 = m) (ha : a % 4 = 1) (hb : b % 2 = 0) :
    OMAACM8.chi8Z m = tw4REP_chi b := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k + 1 := ⟨a / 4, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, b = 2 * j := ⟨b / 2, by omega⟩
  unfold OMAACM8.chi8Z tw4REP_chi
  by_cases hj : (2 * j) % 4 = 0
  · obtain ⟨i, rfl⟩ : ∃ i, j = 2 * i := ⟨j / 2, by omega⟩
    have h1 : (m : ℤ) = 8 * (2 * k ^ 2 + k + 2 * i ^ 2) + 1 := by
      rw [← h]
      ring
    rw [if_pos hj, if_pos (Or.inl (by omega))]
  · obtain ⟨i, rfl⟩ : ∃ i, j = 2 * i + 1 := ⟨j / 2, by omega⟩
    have h1 : (m : ℤ) = 8 * (2 * k ^ 2 + k + 2 * i ^ 2 + 2 * i) + 5 := by
      rw [← h]
      ring
    rw [if_neg hj, if_neg (by omega), if_pos (Or.inr (by omega))]
end OMAATW
end tw4REP_piece

namespace OMAAQR
open OMAACM2

/-- A twist: a function on the Gaussian integers that is multiplicative on the index set
(real part `1` modulo `4`, even imaginary part) and compatible with conjugation there. -/
structure leadH_IsTwist (ψ : GaussianInt → GaussianInt) : Prop where
  one : ψ 1 = 1
  mul : ∀ α β : GaussianInt, α.re % 4 = 1 → α.im % 2 = 0 → β.re % 4 = 1 → β.im % 2 = 0 →
    ψ (α * β) = ψ α * ψ β
  star : ∀ α : GaussianInt, α.re % 4 = 1 → α.im % 2 = 0 → ψ (star α) = star (ψ α)

/-- The sum of the twists of the elements of norm `n` of the index set. -/
noncomputable def leadH_Sum (ψ : GaussianInt → GaussianInt) (n : ℕ) : GaussianInt :=
  ∑ α ∈ cm2E_Set n, ψ α

/-- The twist of a product of two elements of the sets. -/
lemma leadH_psi_mul_mem {ψ : GaussianInt → GaussianInt} (hψ : leadH_IsTwist ψ) {m n : ℕ}
    {β γ : GaussianInt} (hβ : β ∈ cm2E_Set m) (hγ : γ ∈ cm2E_Set n) :
    ψ (β * γ) = ψ β * ψ γ := by
  rw [cm2E_mem_set] at hβ hγ
  exact hψ.mul β γ hβ.2.1 hβ.2.2 hγ.2.1 hγ.2.2

/-- The twist of a power of an element of the sets. -/
lemma leadH_psi_pow {ψ : GaussianInt → GaussianInt} (hψ : leadH_IsTwist ψ) {n : ℕ}
    {β : GaussianInt} (hβ : β ∈ cm2E_Set n) (k : ℕ) : ψ (β ^ k) = ψ β ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, hψ.one]
  | succ k ih => rw [pow_succ, pow_succ, leadH_psi_mul_mem hψ (cm2E_pow_mem hβ k) hβ, ih]

/-- The sum of the twists of the elements of norm `n` is a rational integer. -/
lemma leadH_sum_im {ψ : GaussianInt → GaussianInt} (hψ : leadH_IsTwist ψ) (n : ℕ) :
    (leadH_Sum ψ n).im = 0 := by
  rw [leadH_Sum, cm2E_im_sum]
  have h : ∑ α ∈ cm2E_Set n, (ψ (star α)).im = ∑ α ∈ cm2E_Set n, (ψ α).im := by
    refine Finset.sum_nbij' (fun α => star α) (fun α => star α) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      exact cm2E_star_mem ha
    · intro a ha
      exact cm2E_star_mem ha
    · intro a _
      exact star_star a
    · intro a _
      exact star_star a
    · intro a _
      rfl
  have h2 : ∑ α ∈ cm2E_Set n, (ψ (star α)).im = -∑ α ∈ cm2E_Set n, (ψ α).im := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [hψ.star α (cm2E_mem_set.mp hα).2.1 (cm2E_mem_set.mp hα).2.2, Zsqrtd.im_star]
  omega

/-- The sum vanishes unless `n` is `1` modulo `4`. -/
lemma leadH_sum_eq_zero (ψ : GaussianInt → GaussianInt) {n : ℕ} (h : n % 4 ≠ 1) :
    leadH_Sum ψ n = 0 := by
  rw [leadH_Sum, cm2E_set_eq_empty h, Finset.sum_empty]

/-- The sum over the elements of norm `1` is `1`. -/
lemma leadH_sum_one {ψ : GaussianInt → GaussianInt} (hψ : leadH_IsTwist ψ) :
    leadH_Sum ψ 1 = 1 := by
  rw [leadH_Sum, cm2E_set_one, Finset.sum_singleton, hψ.one]

/-- The sums are multiplicative for coprime arguments. -/
lemma leadH_sum_mul {ψ : GaussianInt → GaussianInt} (hψ : leadH_IsTwist ψ) {m n : ℕ}
    (h : m.Coprime n) : leadH_Sum ψ (m * n) = leadH_Sum ψ m * leadH_Sum ψ n := by
  have himg : cm2E_Set (m * n) = (cm2E_Set m ×ˢ cm2E_Set n).image
      (fun q : GaussianInt × GaussianInt => q.1 * q.2) := by
    ext α
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · intro hα
      obtain ⟨β, hβ, γ, hγ, e⟩ := cm2E_exists_factor h hα
      exact ⟨β, γ, ⟨hβ, hγ⟩, e⟩
    · rintro ⟨β, γ, ⟨hβ, hγ⟩, rfl⟩
      exact cm2E_mul_mem hβ hγ
  have hinj : Set.InjOn (fun q : GaussianInt × GaussianInt => q.1 * q.2)
      ((cm2E_Set m ×ˢ cm2E_Set n : Finset (GaussianInt × GaussianInt)) :
        Set (GaussianInt × GaussianInt)) := by
    rintro ⟨β, γ⟩ hq ⟨β', γ'⟩ hq' he
    rw [Finset.mem_coe, Finset.mem_product] at hq hq'
    obtain ⟨e1, e2⟩ := cm2E_factor_unique h hq.1 hq'.1 hq.2 hq'.2 he
    exact Prod.ext e1 e2
  unfold leadH_Sum
  rw [himg, Finset.sum_image hinj, Finset.sum_product, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun β hβ => Finset.sum_congr rfl fun γ hγ =>
    leadH_psi_mul_mem hψ hβ hγ

/-- For a prime `p = 3 mod 4` the elements of norm `p ^ (j + 2)` are `-p` times those of norm
`p ^ j`. -/
lemma leadH_sum_three {ψ : GaussianInt → GaussianInt} (hψ : leadH_IsTwist ψ) {p : ℕ}
    (hp : p.Prime) (h3 : p % 4 = 3) (j : ℕ) :
    leadH_Sum ψ (p ^ (j + 2)) = ψ (-(p : GaussianInt)) * leadH_Sum ψ (p ^ j) := by
  have hfact : Fact p.Prime := Fact.mk hp
  have hprime : Prime (p : GaussianInt) :=
    GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p h3
  have hpp : -(p : GaussianInt) ∈ cm2E_Set (p * p) := by
    rw [cm2E_mem_set]
    refine ⟨?_, ?_, ?_⟩
    · rw [Zsqrtd.norm_neg, Zsqrtd.norm_natCast, Nat.cast_mul]
    · rw [Zsqrtd.re_neg, Zsqrtd.re_natCast]
      omega
    · rw [Zsqrtd.im_neg, Zsqrtd.im_natCast]
      omega
  have hpow : p ^ (j + 2) = p * p * p ^ j := by ring
  have himg : cm2E_Set (p ^ (j + 2)) =
      (cm2E_Set (p ^ j)).image (fun β => -(p : GaussianInt) * β) := by
    ext α
    rw [Finset.mem_image]
    constructor
    · intro hα
      have hα' := cm2E_mem_set.mp hα
      have hdvd : (p : GaussianInt) ∣ α * star α := by
        rw [← Zsqrtd.norm_eq_mul_conj, hα'.1]
        push_cast
        exact Dvd.intro (p ^ (j + 1) : GaussianInt) (by ring)
      have hdvd' : (p : GaussianInt) ∣ α := by
        rcases hprime.dvd_or_dvd hdvd with hd | hd
        · exact hd
        · have e : ((p : ℤ) : GaussianInt) = (p : GaussianInt) := Int.cast_natCast p
          rw [← e, Zsqrtd.intCast_dvd] at hd ⊢
          rw [Zsqrtd.re_star, Zsqrtd.im_star, dvd_neg] at hd
          exact hd
      obtain ⟨β, hβ⟩ := hdvd'
      refine ⟨-β, ?_, by rw [hβ]; ring⟩
      have e : α = -(p : GaussianInt) * -β := by rw [hβ]; ring
      rw [e, hpow] at hα
      exact cm2E_mem_of_mul_mem hpp hα
    · rintro ⟨β, hβ, rfl⟩
      rw [hpow]
      exact cm2E_mul_mem hpp hβ
  have hinj : Set.InjOn (fun β => -(p : GaussianInt) * β)
      (cm2E_Set (p ^ j) : Set GaussianInt) := by
    intro x _ y _ hxy
    exact mul_left_cancel₀ (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) hxy
  unfold leadH_Sum
  rw [himg, Finset.sum_image hinj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [leadH_psi_mul_mem hψ hpp hβ]

/-- The formula for the sums at the powers of a prime that is the norm of an element `w` of the
index set. -/
lemma leadH_sum_succ {ψ : GaussianInt → GaussianInt} (hψ : leadH_IsTwist ψ) {p : ℕ}
    (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cm2E_Set p) (k : ℕ) :
    leadH_Sum ψ (p ^ (k + 1)) = ψ w ^ (k + 1) + star (ψ w) * leadH_Sum ψ (p ^ k) := by
  have hs : star w ∈ cm2E_Set p := cm2E_star_mem hw
  have hsprime : Prime (star w) := cm2E_prime_of_norm hp (cm2E_mem_set.mp hs).1
  have hnotin : w ^ (k + 1) ∉ (cm2E_Set (p ^ k)).image (fun β => star w * β) := by
    rw [Finset.mem_image]
    rintro ⟨β, -, hβ⟩
    exact cm2E_not_star_dvd hp hw (hsprime.dvd_of_dvd_pow ⟨β, hβ.symm⟩)
  have hinj : Set.InjOn (fun β => star w * β) (cm2E_Set (p ^ k) : Set GaussianInt) := by
    intro x _ y _ hxy
    exact mul_left_cancel₀ hsprime.ne_zero hxy
  unfold leadH_Sum
  rw [cm2E_set_succ hp hw k, Finset.sum_insert hnotin, Finset.sum_image hinj, Finset.mul_sum,
    leadH_psi_pow hψ hw]
  congr 1
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [leadH_psi_mul_mem hψ hs hβ, hψ.star w (cm2E_mem_set.mp hw).2.1 (cm2E_mem_set.mp hw).2.2]

/-- The sum for a prime `p` is the trace of the twist of any element of the sets of norm `p`. -/
lemma leadH_sum_prime {ψ : GaussianInt → GaussianInt} (hψ : leadH_IsTwist ψ) {p : ℕ}
    (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cm2E_Set p) :
    leadH_Sum ψ p = ψ w + star (ψ w) := by
  have hs := leadH_sum_succ hψ hp hw 0
  rw [zero_add, pow_one, pow_one, pow_zero, leadH_sum_one hψ, mul_one] at hs
  exact hs

/-- The recurrence for the sums at the powers of a prime `p` which is a norm from the sets. -/
lemma leadH_sum_rec {ψ : GaussianInt → GaussianInt} (hψ : leadH_IsTwist ψ) {p : ℕ}
    (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cm2E_Set p) (k : ℕ) :
    leadH_Sum ψ (p ^ (k + 2)) =
      (ψ w + star (ψ w)) * leadH_Sum ψ (p ^ (k + 1))
        - (ψ w * star (ψ w)) * leadH_Sum ψ (p ^ k) := by
  have h1 : leadH_Sum ψ (p ^ (k + 2)) =
      ψ w ^ (k + 2) + star (ψ w) * leadH_Sum ψ (p ^ (k + 1)) :=
    leadH_sum_succ hψ hp hw (k + 1)
  have h2 := leadH_sum_succ hψ hp hw k
  linear_combination h1 + (-(ψ w)) * h2

/-- If the twist vanishes at an element `w` of prime norm `p`, the sums vanish at the powers of
`p`. -/
lemma leadH_sum_pow_eq_zero {ψ : GaussianInt → GaussianInt} (hψ : leadH_IsTwist ψ) {p : ℕ}
    (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cm2E_Set p) (h0 : ψ w = 0) (k : ℕ) :
    leadH_Sum ψ (p ^ (k + 1)) = 0 := by
  rw [leadH_sum_succ hψ hp hw k, h0, star_zero, zero_mul, add_zero, zero_pow (Nat.succ_ne_zero k)]

/-- The pair `(A, B)` as an element of the set of norm `A ^ 2 + B ^ 2`. -/
lemma leadH_mk_mem {p : ℕ} {A B : ℤ} (hA : A % 4 = 1) (hB : B % 2 = 0)
    (h : A ^ 2 + B ^ 2 = p) : (⟨A, B⟩ : GaussianInt) ∈ cm2E_Set p := by
  rw [cm2E_mem_set]
  refine ⟨?_, hA, hB⟩
  rw [Zsqrtd.norm_def]
  simp only
  linarith

/-- A prime `p = 1 mod 4` is `A ^ 2 + B ^ 2` with `A = 1 mod 4` and `B` even. -/
lemma leadH_exists_sq_add_sq {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) :
    ∃ A B : ℤ, A % 4 = 1 ∧ B % 2 = 0 ∧ A ^ 2 + B ^ 2 = p := by
  obtain ⟨w, hw⟩ := cm2E_exists_mem_prime hp h1
  rw [cm2E_mem_set, Zsqrtd.norm_def] at hw
  exact ⟨w.re, w.im, hw.2.1, hw.2.2, by linarith [hw.1]⟩

/-- The quartic Hecke character attached to the curve `y² = x³ + a x`. -/
structure leadH_Good (a : ℤ) (ε : GaussianInt → GaussianInt) : Prop where
  one : ε 1 = 1
  mul : ∀ α β : GaussianInt, α.re % 4 = 1 → α.im % 2 = 0 → β.re % 4 = 1 → β.im % 2 = 0 →
    ε (α * β) = ε α * ε β
  conj : ∀ α : GaussianInt, α.re % 4 = 1 → α.im % 2 = 0 → ε (star α) = star (ε α)
  periodic : ∃ M : ℕ, 0 < M ∧ ∀ u v k : ℤ,
    ε ⟨u + M * k, v⟩ = ε ⟨u, v⟩ ∧ ε ⟨u, v + M * k⟩ = ε ⟨u, v⟩
  inert : ∀ p : ℕ, p.Prime → p % 4 = 3 →
    ((p : ℤ) ∣ a → ε (-(p : GaussianInt)) = 0) ∧ (¬ (p : ℤ) ∣ a → ε (-(p : GaussianInt)) = 1)
  split : ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ A B : ℤ, A % 4 = 1 → B % 2 = 0 →
    A ^ 2 + B ^ 2 = p →
    ((p : ℤ) ∣ a → ε ⟨A, B⟩ = 0) ∧
    (¬ (p : ℤ) ∣ a → ε ⟨A, B⟩ * star (ε ⟨A, B⟩) = 1 ∧
      (((ε ⟨A, B⟩).re * A + (ε ⟨A, B⟩).im * B : ℤ) : ZMod p) * (a : ZMod p) ^ ((p - 1) / 4) =
        (A : ZMod p))

/-- The twist attached to `ε`. -/
def leadH_psi (ε : GaussianInt → GaussianInt) (α : GaussianInt) : GaussianInt := ε α * α

/-- The coefficients attached to `ε`: the sum of the real parts of `ε α * α` over the elements
`α` of norm `n` of the index set. -/
noncomputable def leadH_coeff (ε : GaussianInt → GaussianInt) (n : ℕ) : ℤ :=
  (leadH_Sum (leadH_psi ε) n).re

/-- The twist attached to a quartic Hecke character is a twist. -/
lemma leadH_isTwist {a : ℤ} {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε) :
    leadH_IsTwist (leadH_psi ε) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold leadH_psi
    rw [hε.one, one_mul]
  · intro α β h1 h2 h3 h4
    unfold leadH_psi
    rw [hε.mul α β h1 h2 h3 h4]
    ring
  · intro α h1 h2
    unfold leadH_psi
    rw [hε.conj α h1 h2, star_mul']

lemma leadH_coeff_eq_zero (ε : GaussianInt → GaussianInt) {n : ℕ} (h : n % 4 ≠ 1) :
    leadH_coeff ε n = 0 := by
  unfold leadH_coeff
  rw [leadH_sum_eq_zero _ h, Zsqrtd.re_zero]

lemma leadH_coeff_one {a : ℤ} {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε) :
    leadH_coeff ε 1 = 1 := by
  unfold leadH_coeff
  rw [leadH_sum_one (leadH_isTwist hε), Zsqrtd.re_one]

lemma leadH_coeff_mul {a : ℤ} {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε) {m n : ℕ}
    (h : m.Coprime n) : leadH_coeff ε (m * n) = leadH_coeff ε m * leadH_coeff ε n := by
  unfold leadH_coeff
  rw [leadH_sum_mul (leadH_isTwist hε) h, Zsqrtd.re_mul, leadH_sum_im (leadH_isTwist hε)]
  ring

lemma leadH_coeff_two_pow (ε : GaussianInt → GaussianInt) (j : ℕ) :
    leadH_coeff ε (2 ^ (j + 1)) = 0 := by
  apply leadH_coeff_eq_zero
  rw [pow_succ]
  omega

/-- The coefficients vanish at the powers of an odd prime dividing `a`. -/
lemma leadH_coeff_prime_pow_of_dvd {a : ℤ} {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpa : (p : ℤ) ∣ a) (j : ℕ) :
    leadH_coeff ε (p ^ (j + 1)) = 0 := by
  have hψ := leadH_isTwist hε
  rcases hp.eq_two_or_odd with h2 | hodd
  · exact absurd h2 hp2
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
  · obtain ⟨A, B, hA, hB, hAB⟩ := leadH_exists_sq_add_sq hp h1
    have h0 : leadH_psi ε ⟨A, B⟩ = 0 := by
      unfold leadH_psi
      rw [(hε.split p hp h1 A B hA hB hAB).1 hpa, zero_mul]
    unfold leadH_coeff
    rw [leadH_sum_pow_eq_zero hψ hp (leadH_mk_mem hA hB hAB) h0 j, Zsqrtd.re_zero]
  · have h0 : leadH_psi ε (-(p : GaussianInt)) = 0 := by
      unfold leadH_psi
      rw [(hε.inert p hp h3).1 hpa, zero_mul]
    have hall : ∀ k : ℕ, leadH_Sum (leadH_psi ε) (p ^ (k + 1)) = 0 := by
      intro k
      induction k using Nat.twoStepInduction with
      | zero =>
        rw [zero_add, pow_one]
        exact leadH_sum_eq_zero _ (by omega)
      | one => rw [leadH_sum_three hψ hp h3 0, h0, zero_mul]
      | more k _ _ => rw [leadH_sum_three hψ hp h3 (k + 1), h0, zero_mul]
    unfold leadH_coeff
    rw [hall j, Zsqrtd.re_zero]

/-- The coefficient at a prime `p = 1 mod 4`. -/
lemma leadH_coeff_prime_one {a : ℤ} {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε)
    {p : ℕ} (hp : p.Prime) {A B : ℤ} (hA : A % 4 = 1) (hB : B % 2 = 0)
    (hAB : A ^ 2 + B ^ 2 = p) :
    leadH_coeff ε p = 2 * ((ε ⟨A, B⟩).re * A - (ε ⟨A, B⟩).im * B) := by
  unfold leadH_coeff
  rw [leadH_sum_prime (leadH_isTwist hε) hp (leadH_mk_mem hA hB hAB)]
  unfold leadH_psi
  simp only [Zsqrtd.re_add, Zsqrtd.re_star, Zsqrtd.re_mul]
  ring

/-- The recursion at the powers of an odd prime not dividing `a`. -/
lemma leadH_coeff_prime_pow {a : ℤ} {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpa : ¬ (p : ℤ) ∣ a) (j : ℕ) :
    leadH_coeff ε (p ^ (j + 2)) =
      leadH_coeff ε p * leadH_coeff ε (p ^ (j + 1)) - (p : ℤ) * leadH_coeff ε (p ^ j) := by
  have hψ := leadH_isTwist hε
  rcases hp.eq_two_or_odd with h2 | hodd
  · exact absurd h2 hp2
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
  · obtain ⟨A, B, hA, hB, hAB⟩ := leadH_exists_sq_add_sq hp h1
    have hw := leadH_mk_mem hA hB hAB
    have hu := ((hε.split p hp h1 A B hA hB hAB).2 hpa).1
    have hnorm : (⟨A, B⟩ : GaussianInt) * star (⟨A, B⟩ : GaussianInt) = (p : GaussianInt) := by
      rw [← Zsqrtd.norm_eq_mul_conj, (cm2E_mem_set.mp hw).1]
      exact Int.cast_natCast p
    have h3 : leadH_psi ε ⟨A, B⟩ * star (leadH_psi ε ⟨A, B⟩) = (p : GaussianInt) := by
      unfold leadH_psi
      rw [star_mul']
      linear_combination (⟨A, B⟩ * star (⟨A, B⟩ : GaussianInt)) * hu + hnorm
    unfold leadH_coeff
    rw [leadH_sum_rec hψ hp hw j, h3, leadH_sum_prime hψ hp hw]
    simp only [Zsqrtd.re_sub, Zsqrtd.re_mul, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_star,
      Zsqrtd.im_star, Zsqrtd.re_natCast, Zsqrtd.im_natCast]
    ring
  · have h0 : leadH_coeff ε p = 0 := leadH_coeff_eq_zero ε (by omega)
    have h1 : leadH_psi ε (-(p : GaussianInt)) = -(p : GaussianInt) := by
      unfold leadH_psi
      rw [(hε.inert p hp h3).2 hpa, one_mul]
    rw [h0, zero_mul, zero_sub]
    unfold leadH_coeff
    rw [leadH_sum_three hψ hp h3 j, h1]
    simp only [Zsqrtd.re_mul, Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_natCast,
      Zsqrtd.im_natCast]
    ring

/-- A prime does not divide `1`. -/
lemma leadH_not_dvd_one {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ 1 := by
  intro h
  have h1 : p ∣ 1 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h)
  exact hp.one_lt.ne' (Nat.dvd_one.mp h1)

/-- The trivial character is the quartic Hecke character of `1`. -/
theorem leadH_good_one : leadH_Good 1 (fun _ ↦ 1) := by
  refine ⟨rfl, fun _ _ _ _ _ _ ↦ (one_mul 1).symm, fun _ _ _ ↦ (star_one _).symm,
    ⟨1, one_pos, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩, fun p hp _ ↦ ⟨fun h ↦ absurd h (leadH_not_dvd_one hp),
      fun _ ↦ rfl⟩, fun p hp _ A B _ _ _ ↦ ⟨fun h ↦ absurd h (leadH_not_dvd_one hp), fun _ ↦ ?_⟩⟩
  refine ⟨by rw [star_one, one_mul], ?_⟩
  simp

/-- The product of the quartic Hecke characters of `a` and `b` is that of `a * b`. -/
theorem leadH_good_mul {a b : ℤ} {ε₁ ε₂ : GaussianInt → GaussianInt} (h₁ : leadH_Good a ε₁)
    (h₂ : leadH_Good b ε₂) : leadH_Good (a * b) (fun α ↦ ε₁ α * ε₂ α) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ε₁ 1 * ε₂ 1 = 1
    rw [h₁.one, h₂.one, one_mul]
  · intro α β ha hb hc hd
    show ε₁ (α * β) * ε₂ (α * β) = ε₁ α * ε₂ α * (ε₁ β * ε₂ β)
    rw [h₁.mul α β ha hb hc hd, h₂.mul α β ha hb hc hd]
    ring
  · intro α ha hb
    show ε₁ (star α) * ε₂ (star α) = star (ε₁ α * ε₂ α)
    rw [h₁.conj α ha hb, h₂.conj α ha hb, star_mul']
  · obtain ⟨M₁, hM₁, hp₁⟩ := h₁.periodic
    obtain ⟨M₂, hM₂, hp₂⟩ := h₂.periodic
    refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun u v k ↦ ?_⟩
    have e1 : ((M₁ * M₂ : ℕ) : ℤ) * k = (M₁ : ℤ) * (M₂ * k) := by
      push_cast
      ring
    have e2 : ((M₁ * M₂ : ℕ) : ℤ) * k = (M₂ : ℤ) * (M₁ * k) := by
      push_cast
      ring
    constructor
    · show ε₁ ⟨u + ((M₁ * M₂ : ℕ) : ℤ) * k, v⟩ * ε₂ ⟨u + ((M₁ * M₂ : ℕ) : ℤ) * k, v⟩ =
        ε₁ ⟨u, v⟩ * ε₂ ⟨u, v⟩
      rw [e1, (hp₁ u v _).1, ← e1, e2, (hp₂ u v _).1]
    · show ε₁ ⟨u, v + ((M₁ * M₂ : ℕ) : ℤ) * k⟩ * ε₂ ⟨u, v + ((M₁ * M₂ : ℕ) : ℤ) * k⟩ =
        ε₁ ⟨u, v⟩ * ε₂ ⟨u, v⟩
      rw [e1, (hp₁ u v _).2, ← e1, e2, (hp₂ u v _).2]
  · intro p hp h3
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    constructor
    · intro hdvd
      show ε₁ (-(p : GaussianInt)) * ε₂ (-(p : GaussianInt)) = 0
      rcases hpZ.dvd_or_dvd hdvd with h | h
      · rw [(h₁.inert p hp h3).1 h, zero_mul]
      · rw [(h₂.inert p hp h3).1 h, mul_zero]
    · intro hdvd
      show ε₁ (-(p : GaussianInt)) * ε₂ (-(p : GaussianInt)) = 1
      rw [(h₁.inert p hp h3).2 (fun h ↦ hdvd (Dvd.dvd.mul_right h b)),
        (h₂.inert p hp h3).2 (fun h ↦ hdvd (Dvd.dvd.mul_left h a)), one_mul]
  · intro p hp h1 A B hA hB hAB
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    constructor
    · intro hdvd
      show ε₁ ⟨A, B⟩ * ε₂ ⟨A, B⟩ = 0
      rcases hpZ.dvd_or_dvd hdvd with h | h
      · rw [(h₁.split p hp h1 A B hA hB hAB).1 h, zero_mul]
      · rw [(h₂.split p hp h1 A B hA hB hAB).1 h, mul_zero]
    · intro hdvd
      obtain ⟨hu₁, hr₁⟩ := (h₁.split p hp h1 A B hA hB hAB).2
        (fun h ↦ hdvd (Dvd.dvd.mul_right h b))
      obtain ⟨hu₂, hr₂⟩ := (h₂.split p hp h1 A B hA hB hAB).2
        (fun h ↦ hdvd (Dvd.dvd.mul_left h a))
      have : Fact p.Prime := ⟨hp⟩
      have hp5 : 5 ≤ p := cm2K_five_le p h1
      have hswap : B ^ 2 + A ^ 2 = (p : ℤ) := by
        rw [← hAB]
        ring
      have hA0 : (A : ZMod p) ≠ 0 := cm2K_intCast_ne_zero hp5 hswap (by omega)
      have hABp : (A : ZMod p) ^ 2 + (B : ZMod p) ^ 2 = 0 := cm2K_sq_add_sq_eq_zero hAB
      constructor
      · show ε₁ ⟨A, B⟩ * ε₂ ⟨A, B⟩ * star (ε₁ ⟨A, B⟩ * ε₂ ⟨A, B⟩) = 1
        rw [star_mul']
        linear_combination (ε₂ ⟨A, B⟩ * star (ε₂ ⟨A, B⟩)) * hu₁ + hu₂
      · show ((((ε₁ ⟨A, B⟩ * ε₂ ⟨A, B⟩).re * A + (ε₁ ⟨A, B⟩ * ε₂ ⟨A, B⟩).im * B : ℤ) : ZMod p)) *
          ((a * b : ℤ) : ZMod p) ^ ((p - 1) / 4) = (A : ZMod p)
        simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
        push_cast at hr₁ hr₂ ⊢
        rw [mul_pow]
        apply mul_left_cancel₀ hA0
        linear_combination
          ((((ε₂ ⟨A, B⟩).re : ZMod p) * A + ((ε₂ ⟨A, B⟩).im : ZMod p) * B) *
            (b : ZMod p) ^ ((p - 1) / 4)) * hr₁ + (A : ZMod p) * hr₂ -
          (((ε₁ ⟨A, B⟩).im : ZMod p) * ((ε₂ ⟨A, B⟩).im : ZMod p) * (a : ZMod p) ^ ((p - 1) / 4) *
            (b : ZMod p) ^ ((p - 1) / 4)) * hABp

/-- The quartic Hecke character of `-1`: the sign `(-1) ^ (B / 2)` at `A + B i`. -/
def leadH_epsNegOne (α : GaussianInt) : GaussianInt := if α.im % 4 = 0 then 1 else -1

theorem leadH_good_neg_one : leadH_Good (-1) leadH_epsNegOne := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold leadH_epsNegOne
    rw [Zsqrtd.im_one]
    rfl
  · intro α β ha hb hc hd
    have h8 := cm2E_mod_eight ha hb hc hd
    unfold leadH_epsNegOne
    rw [Zsqrtd.im_mul]
    rcases (by omega : α.im % 4 = 0 ∨ α.im % 4 = 2) with h | h <;>
      rcases (by omega : β.im % 4 = 0 ∨ β.im % 4 = 2) with k | k
    · rw [if_pos h, if_pos k, if_pos (by omega), one_mul]
    · rw [if_pos h, if_neg (by omega), if_neg (by omega), one_mul]
    · rw [if_neg (by omega), if_pos k, if_neg (by omega), mul_one]
    · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
      norm_num
  · intro α _ _
    unfold leadH_epsNegOne
    rw [Zsqrtd.im_star]
    by_cases h : α.im % 4 = 0
    · rw [if_pos h, if_pos (by omega), star_one]
    · rw [if_neg h, if_neg (by omega), star_neg, star_one]
  · refine ⟨4, by norm_num, fun u v k ↦ ⟨rfl, ?_⟩⟩
    unfold leadH_epsNegOne
    have h : (v + ((4 : ℕ) : ℤ) * k) % 4 = v % 4 := by
      push_cast
      omega
    simp only [h]
  · intro p hp _
    refine ⟨fun h ↦ absurd (dvd_neg.mp h) (leadH_not_dvd_one hp), fun _ ↦ ?_⟩
    unfold leadH_epsNegOne
    rw [Zsqrtd.im_neg, Zsqrtd.im_natCast]
    rfl
  · intro p hp h1 A B hA hB hAB
    refine ⟨fun h ↦ absurd (dvd_neg.mp h) (leadH_not_dvd_one hp), fun _ ↦ ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    have hpow : ((-1 : ℤ) : ZMod p) ^ ((p - 1) / 4) = ((OMAATW.tw4REP_chi B : ℤ) : ZMod p) := by
      rw [Int.cast_neg, Int.cast_one, OMAACM8.cm8CntA_neg_one_pow p h1,
        OMAATW.tw4REP_chi8Z hAB hA hB]
    rw [hpow]
    unfold leadH_epsNegOne OMAATW.tw4REP_chi
    show ((if B % 4 = 0 then (1 : GaussianInt) else -1) *
        star (if B % 4 = 0 then (1 : GaussianInt) else -1) = 1) ∧ _
    by_cases h : B % 4 = 0
    · simp only [if_pos h]
      refine ⟨by rw [star_one, one_mul], ?_⟩
      simp
    · simp only [if_neg h]
      refine ⟨by rw [star_neg, star_one]; norm_num, ?_⟩
      simp

/-- The quartic Hecke character of `2`: the unit `(-i) ^ (B / 2)` at `A + B i`. -/
def leadH_epsTwo (α : GaussianInt) : GaussianInt := cm2E_unit (-α.im)

theorem leadH_good_two : leadH_Good 2 leadH_epsTwo := by
  have hnd : ∀ p : ℕ, p.Prime → p % 4 = 1 ∨ p % 4 = 3 → ¬ (p : ℤ) ∣ 2 := by
    intro p hp hp4 h
    have h1 : p ∣ 2 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h)
    have h2 := Nat.le_of_dvd (by norm_num) h1
    have h3 := hp.two_le
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold leadH_epsTwo
    rw [Zsqrtd.im_one, neg_zero]
    rfl
  · intro α β ha hb hc hd
    have h8 := cm2E_mod_eight ha hb hc hd
    unfold leadH_epsTwo
    rw [← cm2E_unit_add (b := -α.im) (d := -β.im) (by omega) (by omega)]
    apply cm2E_unit_congr
    rw [Zsqrtd.im_mul]
    omega
  · intro α _ hb
    unfold leadH_epsTwo
    rw [Zsqrtd.im_star, ← cm2E_unit_neg (by omega)]
  · refine ⟨8, by norm_num, fun u v k ↦ ⟨rfl, ?_⟩⟩
    unfold leadH_epsTwo
    apply cm2E_unit_congr
    show (-(v + ((8 : ℕ) : ℤ) * k)) % 8 = (-v) % 8
    push_cast
    omega
  · intro p hp h3
    refine ⟨fun h ↦ absurd h (hnd p hp (Or.inr h3)), fun _ ↦ ?_⟩
    unfold leadH_epsTwo
    rw [Zsqrtd.im_neg, Zsqrtd.im_natCast, neg_zero, neg_zero]
    rfl
  · intro p hp h1 A B hA hB hAB
    refine ⟨fun h ↦ absurd h (hnd p hp (Or.inl h1)), fun _ ↦ ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨cm2E_unit_mul_star _, ?_⟩
    have hp5 : 5 ≤ p := cm2K_five_le p h1
    have hswap : B ^ 2 + A ^ 2 = (p : ℤ) := by
      rw [← hAB]
      ring
    have hA0 : (A : ZMod p) ≠ 0 := cm2K_intCast_ne_zero hp5 hswap (by omega)
    have hABp : (A : ZMod p) ^ 2 + (B : ZMod p) ^ 2 = 0 := cm2K_sq_add_sq_eq_zero hAB
    obtain ⟨t0, t4, t2, t6⟩ := two_pow_quarter p A B hA hB hAB
    have hc : ((2 : ℤ) : ZMod p) = 2 := Int.cast_ofNat 2
    rw [hc]
    show ((((cm2E_unit (-B)).re * A + (cm2E_unit (-B)).im * B : ℤ) : ZMod p)) *
      (2 : ZMod p) ^ ((p - 1) / 4) = (A : ZMod p)
    unfold cm2E_unit
    rcases (by omega : B % 8 = 0 ∨ B % 8 = 4 ∨ B % 8 = 2 ∨ B % 8 = 6) with hb | hb | hb | hb
    · rw [if_pos (by omega), t0 hb]
      simp
    · rw [if_neg (by omega), if_pos (by omega), t4 hb]
      simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp only [zero_mul, zero_add]
      push_cast
      apply mul_left_cancel₀ hA0
      linear_combination (-(B : ZMod p)) * t2 hb - hABp
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      simp only [zero_mul, zero_add, one_mul]
      apply mul_left_cancel₀ hA0
      linear_combination (B : ZMod p) * t6 hb - hABp

/-- The ring homomorphism from the Gaussian integers that sends `i` to a square root `f` of
`-1`. -/
def leadH_hom {F : Type*} [CommRing F] (f : F) (hf : f * f = -1) : GaussianInt →+* F :=
  Zsqrtd.lift ⟨f, by rw [hf]; simp⟩

lemma leadH_hom_apply {F : Type*} [CommRing F] (f : F) (hf : f * f = -1) (z : GaussianInt) :
    leadH_hom f hf z = z.re + z.im * f :=
  Zsqrtd.lift_apply_apply _ z

/-- The image of the conjugate is given by the homomorphism attached to `-f`. -/
lemma leadH_hom_star {F : Type*} [CommRing F] (f : F) (hf : f * f = -1) (z : GaussianInt) :
    leadH_hom f hf (star z) = z.re - z.im * f := by
  rw [leadH_hom_apply, Zsqrtd.re_star, Zsqrtd.im_star]
  push_cast
  ring

/-- The image of an integer. -/
lemma leadH_hom_intCast {F : Type*} [CommRing F] (f : F) (hf : f * f = -1) (n : ℤ) :
    leadH_hom f hf (n : GaussianInt) = (n : F) :=
  map_intCast _ n

/-- The image of the norm. -/
lemma leadH_hom_mul_star {F : Type*} [CommRing F] (f : F) (hf : f * f = -1) (z : GaussianInt) :
    leadH_hom f hf z * leadH_hom f hf (star z) = ((z.norm : ℤ) : F) := by
  rw [← map_mul, ← Zsqrtd.norm_eq_mul_conj, leadH_hom_intCast]

/-- The set `{0, 1, -1, f, -f}`. -/
def leadH_IsRoot {F : Type*} [Field F] (f : F) (t : F) : Prop :=
  t = 0 ∨ t = 1 ∨ t = -1 ∨ t = f ∨ t = -f

lemma leadH_isRoot_zero {F : Type*} [Field F] (f : F) : leadH_IsRoot f 0 := Or.inl rfl

/-- A fourth root of unity is `1`, `-1`, `f` or `-f`. -/
lemma leadH_isRoot_of_pow_four {F : Type*} [Field F] {f : F} (hf : f * f = -1) {t : F}
    (ht : t ^ 4 = 1) : leadH_IsRoot f t := by
  have h : (t - 1) * (t + 1) * (t - f) * (t + f) = 0 := by
    linear_combination ht - (t ^ 2 - 1) * hf
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact Or.inr (Or.inl (sub_eq_zero.mp h))
      · exact Or.inr (Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h))))

/-- An element that is zero or a fourth root of unity is in the set. -/
lemma leadH_isRoot_of {F : Type*} [Field F] {f : F} (hf : f * f = -1) {t : F}
    (ht : t = 0 ∨ t ^ 4 = 1) : leadH_IsRoot f t := by
  rcases ht with rfl | ht
  · exact leadH_isRoot_zero f
  · exact leadH_isRoot_of_pow_four hf ht

/-- The lift of the fourth roots of unity of `F` to the Gaussian integers. -/
noncomputable def leadH_lift {F : Type*} [Field F] (f : F) (t : F) : GaussianInt := by
  classical
  exact if t = 1 then 1 else if t = -1 then -1 else if t = f then ⟨0, 1⟩
    else if t = -f then ⟨0, -1⟩ else 0

section lift
variable {F : Type*} [Field F] {f : F}

lemma leadH_one_ne_neg_one (h2 : (2 : F) ≠ 0) : (1 : F) ≠ -1 := by
  intro h
  apply h2
  linear_combination h

lemma leadH_f_ne_one (hf : f * f = -1) (h2 : (2 : F) ≠ 0) : f ≠ 1 := by
  rintro rfl
  apply h2
  linear_combination hf

lemma leadH_f_ne_neg_one (hf : f * f = -1) (h2 : (2 : F) ≠ 0) : f ≠ -1 := by
  rintro rfl
  apply h2
  linear_combination hf

lemma leadH_f_ne_zero (hf : f * f = -1) : f ≠ 0 := by
  rintro rfl
  rw [mul_zero] at hf
  exact one_ne_zero (neg_eq_zero.mp hf.symm)

lemma leadH_f_ne_neg (hf : f * f = -1) (h2 : (2 : F) ≠ 0) : f ≠ -f := by
  intro h
  have h3 : (2 : F) * f = 0 := by linear_combination h
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact h2 h4
  · exact leadH_f_ne_zero hf h4

lemma leadH_lift_one : leadH_lift f 1 = 1 := by
  unfold leadH_lift
  rw [if_pos rfl]

lemma leadH_lift_neg_one (h2 : (2 : F) ≠ 0) : leadH_lift f (-1) = -1 := by
  unfold leadH_lift
  rw [if_neg (fun h ↦ leadH_one_ne_neg_one h2 h.symm), if_pos rfl]

lemma leadH_lift_f (hf : f * f = -1) (h2 : (2 : F) ≠ 0) : leadH_lift f f = ⟨0, 1⟩ := by
  unfold leadH_lift
  rw [if_neg (leadH_f_ne_one hf h2), if_neg (leadH_f_ne_neg_one hf h2), if_pos rfl]

lemma leadH_lift_neg_f (hf : f * f = -1) (h2 : (2 : F) ≠ 0) : leadH_lift f (-f) = ⟨0, -1⟩ := by
  unfold leadH_lift
  rw [if_neg (fun h ↦ leadH_f_ne_neg_one hf h2 (neg_eq_iff_eq_neg.mp h)),
    if_neg (fun h ↦ leadH_f_ne_one hf h2 (neg_injective h)),
    if_neg (fun h ↦ leadH_f_ne_neg hf h2 h.symm), if_pos rfl]

lemma leadH_lift_zero (hf : f * f = -1) : leadH_lift f 0 = 0 := by
  unfold leadH_lift
  rw [if_neg zero_ne_one, if_neg (fun h ↦ one_ne_zero (neg_eq_zero.mp h.symm)),
    if_neg (fun h ↦ leadH_f_ne_zero hf h.symm),
    if_neg (fun h ↦ leadH_f_ne_zero hf (neg_eq_zero.mp h.symm))]

/-- The lift is multiplicative on the set `{0, 1, -1, f, -f}`. -/
lemma leadH_lift_mul (hf : f * f = -1) (h2 : (2 : F) ≠ 0) {s t : F} (hs : leadH_IsRoot f s)
    (ht : leadH_IsRoot f t) : leadH_lift f (s * t) = leadH_lift f s * leadH_lift f t := by
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    simp only [mul_zero, zero_mul, mul_one, one_mul, mul_neg, neg_mul, neg_neg, neg_zero, hf,
      leadH_lift_zero hf, leadH_lift_one, leadH_lift_neg_one h2, leadH_lift_f hf h2,
      leadH_lift_neg_f hf h2] <;> decide

/-- The lift is a section of the homomorphism on the set `{0, 1, -1, f, -f}`. -/
lemma leadH_hom_lift (hf : f * f = -1) (h2 : (2 : F) ≠ 0) {t : F} (ht : leadH_IsRoot f t) :
    leadH_hom f hf (leadH_lift f t) = t := by
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · rw [leadH_lift_zero hf, map_zero]
  · rw [leadH_lift_one, map_one]
  · rw [leadH_lift_neg_one h2, map_neg, map_one]
  · rw [leadH_lift_f hf h2, leadH_hom_apply]
    simp
  · rw [leadH_lift_neg_f hf h2, leadH_hom_apply]
    simp

/-- The values of the lift. -/
lemma leadH_lift_cases (f t : F) :
    leadH_lift f t = 0 ∨ leadH_lift f t = 1 ∨ leadH_lift f t = -1 ∨
      leadH_lift f t = ⟨0, 1⟩ ∨ leadH_lift f t = ⟨0, -1⟩ := by
  unfold leadH_lift
  split_ifs
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · exact Or.inl rfl

/-- The lift of a fourth root of unity is a unit of norm one. -/
lemma leadH_lift_mul_star (hf : f * f = -1) (h2 : (2 : F) ≠ 0) {t : F} (ht : t ^ 4 = 1) :
    leadH_lift f t * star (leadH_lift f t) = 1 := by
  rcases leadH_isRoot_of_pow_four hf ht with rfl | rfl | rfl | rfl | rfl
  · rw [zero_pow (by norm_num)] at ht
    exact absurd ht zero_ne_one
  · rw [leadH_lift_one]
    decide
  · rw [leadH_lift_neg_one h2]
    decide
  · rw [leadH_lift_f hf h2]
    decide
  · rw [leadH_lift_neg_f hf h2]
    decide

/-- The lift of the image of a Gaussian integer that is zero or a unit. -/
lemma leadH_lift_hom (hf : f * f = -1) (h2 : (2 : F) ≠ 0) {u : GaussianInt}
    (hu : u = 0 ∨ u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩) :
    leadH_lift f (leadH_hom f hf u) = u := by
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · rw [map_zero, leadH_lift_zero hf]
  · rw [map_one, leadH_lift_one]
  · rw [map_neg, map_one, leadH_lift_neg_one h2]
  · have e : leadH_hom f hf ⟨0, 1⟩ = f := by
      rw [leadH_hom_apply]
      simp
    rw [e, leadH_lift_f hf h2]
  · have e : leadH_hom f hf ⟨0, -1⟩ = -f := by
      rw [leadH_hom_apply]
      simp
    rw [e, leadH_lift_neg_f hf h2]

/-- If the product of two fourth roots of unity is `1`, their lifts are conjugate. -/
lemma leadH_lift_star_of_mul_eq_one (hf : f * f = -1) (h2 : (2 : F) ≠ 0) {s t : F}
    (hs : s ^ 4 = 1) (ht : t ^ 4 = 1) (hst : s * t = 1) :
    leadH_lift f s = star (leadH_lift f t) := by
  have h1 := leadH_lift_mul hf h2 (leadH_isRoot_of_pow_four hf hs)
    (leadH_isRoot_of_pow_four hf ht)
  rw [hst, leadH_lift_one] at h1
  have h3 := leadH_lift_mul_star hf h2 ht
  have h4 : leadH_lift f s = leadH_lift f s * (leadH_lift f t * star (leadH_lift f t)) := by
    rw [h3, mul_one]
  rw [h4, ← mul_assoc, ← h1, one_mul]
end lift

/-- `x ^ ((p - 1) / 4)` is zero or a fourth root of unity. -/
lemma leadH_isRoot_pow (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) {f : ZMod p} (hf : f * f = -1)
    (x : ZMod p) : leadH_IsRoot f (x ^ ((p - 1) / 4)) := by
  have hp5 : 5 ≤ p := cm2K_five_le p hp
  apply leadH_isRoot_of hf
  by_cases hx : x = 0
  · left
    rw [hx, zero_pow (by omega)]
  · right
    rw [← pow_mul]
    have e : (p - 1) / 4 * 4 = p - 1 := by omega
    rw [e]
    exact ZMod.pow_card_sub_one_eq_one hx

/-- The quartic residue character modulo the Gaussian prime attached to a square root `f` of
`-1` in `ZMod p`. -/
noncomputable def leadH_chi (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (f : ZMod p)
    (hf : f * f = -1) : MulChar (ZMod p) GaussianInt where
  toFun x := leadH_lift f (x ^ ((p - 1) / 4))
  map_one' := by
    rw [one_pow]
    exact leadH_lift_one
  map_mul' x y := by
    rw [mul_pow]
    exact leadH_lift_mul hf (cm2K_two_ne_zero p hp) (leadH_isRoot_pow p hp hf x)
      (leadH_isRoot_pow p hp hf y)
  map_nonunit' x hx := by
    have hx0 : x = 0 := by
      rwa [isUnit_iff_ne_zero, not_not] at hx
    have hp5 : 5 ≤ p := cm2K_five_le p hp
    show leadH_lift f (x ^ ((p - 1) / 4)) = 0
    rw [hx0, zero_pow (by omega), leadH_lift_zero hf]

section chi
variable (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (f : ZMod p) (hf : f * f = -1)

lemma leadH_chi_apply (x : ZMod p) :
    leadH_chi p hp f hf x = leadH_lift f (x ^ ((p - 1) / 4)) := rfl

/-- The character is the quartic residue symbol: its value at `x` is congruent to
`x ^ ((p - 1) / 4)`. -/
lemma leadH_hom_chi (x : ZMod p) :
    leadH_hom f hf (leadH_chi p hp f hf x) = x ^ ((p - 1) / 4) := by
  rw [leadH_chi_apply]
  exact leadH_hom_lift hf (cm2K_two_ne_zero p hp) (leadH_isRoot_pow p hp hf x)

/-- The values of the character. -/
lemma leadH_chi_cases (x : ZMod p) :
    leadH_chi p hp f hf x = 0 ∨ leadH_chi p hp f hf x = 1 ∨ leadH_chi p hp f hf x = -1 ∨
      leadH_chi p hp f hf x = ⟨0, 1⟩ ∨ leadH_chi p hp f hf x = ⟨0, -1⟩ :=
  leadH_lift_cases f _

/-- The value of the character at a nonzero element is a unit of norm one. -/
lemma leadH_chi_mul_star {x : ZMod p} (hx : x ≠ 0) :
    leadH_chi p hp f hf x * star (leadH_chi p hp f hf x) = 1 := by
  rw [leadH_chi_apply]
  apply leadH_lift_mul_star hf (cm2K_two_ne_zero p hp)
  rw [← pow_mul]
  have hp5 : 5 ≤ p := cm2K_five_le p hp
  have e : (p - 1) / 4 * 4 = p - 1 := by omega
  rw [e]
  exact ZMod.pow_card_sub_one_eq_one hx

/-- The fourth power of a value of the character at a nonzero element is `1`. -/
lemma leadH_chi_pow_four_apply {x : ZMod p} (hx : x ≠ 0) :
    leadH_chi p hp f hf x ^ 4 = 1 := by
  have h := leadH_chi_mul_star p hp f hf hx
  rcases leadH_chi_cases p hp f hf x with h0 | h0 | h0 | h0 | h0 <;> rw [h0] at h ⊢ <;>
    revert h <;> decide

/-- The cube of a value of the character is its conjugate. -/
lemma leadH_chi_pow_three_apply (x : ZMod p) :
    leadH_chi p hp f hf x ^ 3 = star (leadH_chi p hp f hf x) := by
  rcases leadH_chi_cases p hp f hf x with h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> decide

/-- The character has order dividing `4`. -/
lemma leadH_chi_pow_four : leadH_chi p hp f hf ^ 4 = 1 := by
  refine MulChar.ext fun a ↦ ?_
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
  exact leadH_chi_pow_four_apply p hp f hf a.ne_zero

/-- The square of the character is not trivial. -/
lemma leadH_chi_sq_ne_one : leadH_chi p hp f hf ^ 2 ≠ 1 := by
  intro h
  have h2 : (2 : ZMod p) ≠ 0 := cm2K_two_ne_zero p hp
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hF
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha ⟨0, by ring⟩
  have h1 : a ^ (p / 2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one p ha0 with h1 | h1
    · exact absurd ((ZMod.euler_criterion p ha0).mpr h1) ha
    · exact h1
  have h3 : (leadH_chi p hp f hf ^ 2) a = 1 := by
    rw [h]
    exact MulChar.one_apply (isUnit_iff_ne_zero.mpr ha0)
  rw [MulChar.pow_apply' _ two_ne_zero] at h3
  have h4 := congrArg (leadH_hom f hf) h3
  rw [map_pow, leadH_hom_chi, map_one, ← pow_mul] at h4
  have e : (p - 1) / 4 * 2 = p / 2 := by omega
  rw [e, h1] at h4
  apply h2
  linear_combination -h4

/-- There is a nonzero element at which the square of the character takes the value `-1`. -/
lemma leadH_chi_exists_sq_eq_neg_one :
    ∃ a : ZMod p, a ≠ 0 ∧ leadH_chi p hp f hf a ^ 2 = -1 := by
  have h2 : (2 : ZMod p) ≠ 0 := cm2K_two_ne_zero p hp
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hF
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha ⟨0, by ring⟩
  have h1 : a ^ (p / 2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one p ha0 with h1 | h1
    · exact absurd ((ZMod.euler_criterion p ha0).mpr h1) ha
    · exact h1
  refine ⟨a, ha0, ?_⟩
  have h4 : leadH_hom f hf (leadH_chi p hp f hf a ^ 2) = -1 := by
    rw [map_pow, leadH_hom_chi, ← pow_mul]
    have e : (p - 1) / 4 * 2 = p / 2 := by omega
    rw [e, h1]
  have h5 := leadH_chi_mul_star p hp f hf ha0
  rcases leadH_chi_cases p hp f hf a with h0 | h0 | h0 | h0 | h0 <;> rw [h0] at h4 h5 ⊢
  · exact absurd h5 (by decide)
  · exfalso
    rw [one_pow, map_one] at h4
    apply h2
    linear_combination h4
  · exfalso
    rw [neg_one_sq, map_one] at h4
    apply h2
    linear_combination h4
  · decide
  · decide

/-- The character is not trivial. -/
lemma leadH_chi_ne_one : leadH_chi p hp f hf ≠ 1 := by
  intro h
  apply leadH_chi_sq_ne_one p hp f hf
  rw [h, one_pow]

/-- The inverse of the character is its cube. -/
lemma leadH_chi_inv : (leadH_chi p hp f hf)⁻¹ = leadH_chi p hp f hf ^ 3 := by
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ]
  exact leadH_chi_pow_four p hp f hf
end chi

/-- The sum of `x ^ e * (1 - x) ^ e` over `ZMod p` vanishes if `2 * e < p - 1`. -/
lemma leadH_sum_pow_mul_pow (p : ℕ) [Fact p.Prime] (e : ℕ) (he : 2 * e < p - 1) :
    ∑ x : ZMod p, x ^ e * (1 - x) ^ e = 0 := by
  have h1 : ∀ x : ZMod p, x ^ e * (1 - x) ^ e =
      ∑ m ∈ Finset.range (e + 1), ((-1) ^ m * (e.choose m : ZMod p)) * x ^ (e + m) := by
    intro x
    have e1 : (1 - x) = (-x + 1) := by ring
    rw [e1, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [one_pow, neg_pow, pow_add]
    ring
  rw [Finset.sum_congr rfl (fun x _ ↦ h1 x), Finset.sum_comm]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm' := Finset.mem_range.mp hm
  rw [← Finset.mul_sum, FiniteField.sum_pow_lt_card_sub_one (ZMod p) (e + m) (by
    rw [ZMod.card]
    omega), mul_zero]

/-- `i` is a primitive fourth root of unity in the Gaussian integers. -/
lemma leadH_isPrimitiveRoot_I : IsPrimitiveRoot (⟨0, 1⟩ : GaussianInt) 4 := by
  refine IsPrimitiveRoot.mk_of_lt _ (by norm_num) (by decide) ?_
  intro l hl0 hl4
  interval_cases l <;> decide

section jacobi
variable (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (f : ZMod p) (hf : f * f = -1)

/-- The Jacobi sum is in the kernel of the reduction homomorphism. -/
lemma leadH_hom_jacobiSum :
    leadH_hom f hf (jacobiSum (leadH_chi p hp f hf) (leadH_chi p hp f hf)) = 0 := by
  rw [← jacobiSum_ringHomComp]
  unfold jacobiSum
  simp only [MulChar.ringHomComp_apply, leadH_hom_chi]
  have hp5 : 5 ≤ p := cm2K_five_le p hp
  exact leadH_sum_pow_mul_pow p _ (by omega)

/-- The Jacobi sum of the inverse character is the conjugate of the Jacobi sum. -/
lemma leadH_jacobiSum_inv :
    jacobiSum (leadH_chi p hp f hf)⁻¹ (leadH_chi p hp f hf)⁻¹ =
      star (jacobiSum (leadH_chi p hp f hf) (leadH_chi p hp f hf)) := by
  rw [leadH_chi_inv]
  unfold jacobiSum
  rw [star_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [MulChar.pow_apply' _ (by norm_num), MulChar.pow_apply' _ (by norm_num),
    leadH_chi_pow_three_apply, leadH_chi_pow_three_apply, star_mul']

/-- The norm of the Jacobi sum is `p`. -/
lemma leadH_jacobiSum_mul_star :
    jacobiSum (leadH_chi p hp f hf) (leadH_chi p hp f hf) *
      star (jacobiSum (leadH_chi p hp f hf) (leadH_chi p hp f hf)) = (p : GaussianInt) := by
  have hinj : Function.Injective GaussianInt.toComplex := fun x y h ↦
    GaussianInt.toComplex_inj.mp h
  have hchar : ringChar ℂ ≠ ringChar (ZMod p) := by
    rw [ZMod.ringChar_zmod_n, ringChar.eq_zero]
    exact (Fact.out : p.Prime).ne_zero.symm
  have h1 : (leadH_chi p hp f hf).ringHomComp GaussianInt.toComplex ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff hinj).mpr (leadH_chi_ne_one p hp f hf)
  have h2 : (leadH_chi p hp f hf).ringHomComp GaussianInt.toComplex *
      (leadH_chi p hp f hf).ringHomComp GaussianInt.toComplex ≠ 1 := by
    rw [← MulChar.ringHomComp_mul, ← pow_two]
    exact (MulChar.ringHomComp_ne_one_iff hinj).mpr (leadH_chi_sq_ne_one p hp f hf)
  have h3 := jacobiSum_mul_jacobiSum_inv hchar h1 h1 h2
  rw [MulChar.ringHomComp_inv, jacobiSum_ringHomComp, jacobiSum_ringHomComp, ZMod.card,
    ← map_mul, leadH_jacobiSum_inv] at h3
  apply hinj
  rw [h3, map_natCast]

/-- The Jacobi sum is congruent to `-1` modulo `2`. -/
lemma leadH_jacobiSum_parity :
    (jacobiSum (leadH_chi p hp f hf) (leadH_chi p hp f hf)).re % 2 = 1 ∧
      (jacobiSum (leadH_chi p hp f hf) (leadH_chi p hp f hf)).im % 2 = 0 := by
  have hp5 : 5 ≤ p := cm2K_five_le p hp
  obtain ⟨z, -, hz⟩ := exists_jacobiSum_eq_neg_one_add (n := 4) (by norm_num)
    (leadH_chi_pow_four p hp f hf) (leadH_chi_pow_four p hp f hf)
    (by rw [ZMod.card]; omega) leadH_isPrimitiveRoot_I
  have e : ((⟨0, 1⟩ : GaussianInt) - 1) ^ 2 = ⟨0, -2⟩ := by decide
  rw [hz, e]
  simp only [Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_neg,
    Zsqrtd.im_neg, Zsqrtd.re_one, Zsqrtd.im_one]
  constructor <;> omega
end jacobi

/-- The kernel of the reduction homomorphism attached to `f` is generated by `A + B i`, where
`A ^ 2 + B ^ 2 = p` and `f * A = B`. -/
lemma leadH_dvd_of_hom_eq_zero (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) {A B : ℤ}
    (hA : A % 2 = 1) (hAB : A ^ 2 + B ^ 2 = p) {f : ZMod p} (hf : f * f = -1)
    (hfA : f * (A : ZMod p) = (B : ZMod p)) {z : GaussianInt} (hz : leadH_hom f hf z = 0) :
    (⟨A, B⟩ : GaussianInt) ∣ z := by
  have hp5 : 5 ≤ p := cm2K_five_le p hp
  have hswap : B ^ 2 + A ^ 2 = (p : ℤ) := by
    rw [← hAB]
    ring
  have hA0 : (A : ZMod p) ≠ 0 := cm2K_intCast_ne_zero hp5 hswap (by omega)
  have hABp : (A : ZMod p) ^ 2 + (B : ZMod p) ^ 2 = 0 := cm2K_sq_add_sq_eq_zero hAB
  rw [leadH_hom_apply] at hz
  have h1 : ((z.re * A + z.im * B : ℤ) : ZMod p) = 0 := by
    push_cast
    linear_combination (A : ZMod p) * hz - (z.im : ZMod p) * hfA
  have h2 : ((z.im * A - z.re * B : ℤ) : ZMod p) = 0 := by
    push_cast
    apply mul_left_cancel₀ hA0
    linear_combination (-(B : ZMod p)) * (A : ZMod p) * hz + (z.im : ZMod p) * hABp +
      (z.im : ZMod p) * (B : ZMod p) * hfA
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 h2
  obtain ⟨c, hc⟩ := h1
  obtain ⟨d, hd⟩ := h2
  have hπ0 : star (⟨A, B⟩ : GaussianInt) ≠ 0 := by
    intro h0
    have h3 := congrArg Zsqrtd.re h0
    rw [Zsqrtd.re_star, Zsqrtd.re_zero] at h3
    simp only at h3
    omega
  refine ⟨⟨c, d⟩, ?_⟩
  apply mul_right_cancel₀ hπ0
  rw [Zsqrtd.ext_iff]
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star]
  constructor
  · linear_combination hc - c * hAB
  · linear_combination hd - d * hAB

/-- **The Jacobi sum of the quartic residue character** modulo `π = A + B i` (with `A` odd and
`B` even) is `π` or `-π`. -/
theorem leadH_jacobiSum (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) {A B : ℤ} (hA : A % 2 = 1)
    (hB : B % 2 = 0) (hAB : A ^ 2 + B ^ 2 = p) (f : ZMod p) (hf : f * f = -1)
    (hfA : f * (A : ZMod p) = (B : ZMod p)) :
    jacobiSum (leadH_chi p hp f hf) (leadH_chi p hp f hf) = ⟨A, B⟩ ∨
      jacobiSum (leadH_chi p hp f hf) (leadH_chi p hp f hf) = -⟨A, B⟩ := by
  obtain ⟨w, hw⟩ := leadH_dvd_of_hom_eq_zero p hp hA hAB hf hfA (leadH_hom_jacobiSum p hp f hf)
  have hnorm := leadH_jacobiSum_mul_star p hp f hf
  obtain ⟨hre, him⟩ := leadH_jacobiSum_parity p hp f hf
  have hπ : (⟨A, B⟩ : GaussianInt) * star (⟨A, B⟩ : GaussianInt) = (p : GaussianInt) := by
    rw [Zsqrtd.ext_iff]
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_natCast,
      Zsqrtd.im_natCast]
    constructor
    · linear_combination hAB
    · ring
  have hp0 : (p : GaussianInt) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hw1 : w * star w = 1 := by
    apply mul_left_cancel₀ hp0
    rw [hw, star_mul'] at hnorm
    rw [mul_one]
    nth_rewrite 1 [← hπ]
    linear_combination hnorm
  have hu : IsUnit w := (cm2E_norm_eq_one_iff w).mp (by
    have h := Zsqrtd.norm_eq_mul_conj w
    rw [hw1] at h
    exact_mod_cast h)
  rw [hw] at hre him ⊢
  rcases cm2E_unit_cases hu with rfl | rfl | rfl | rfl
  · left
    rw [mul_one]
  · right
    rw [mul_neg, mul_one]
  · exfalso
    simp only [Zsqrtd.re_mul] at hre
    omega
  · exfalso
    simp only [Zsqrtd.re_mul] at hre
    omega

section gauss
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {K : Type*} [Field K] [CharP K q]

/-- The prime `p` is not zero in a field of characteristic `q ≠ p`. -/
lemma leadH_natCast_ne_zero (hpq : p ≠ q) : ((p : ℕ) : K) ≠ 0 := by
  intro h
  rw [CharP.cast_eq_zero_iff K q p] at h
  exact hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)).mp h).symm

/-- The prime `q` is a unit in `ZMod p`. -/
lemma leadH_isUnit_natCast (hpq : p ≠ q) : IsUnit ((q : ℕ) : ZMod p) := by
  rw [ZMod.isUnit_prime_iff_not_dvd (Fact.out : q.Prime)]
  intro h
  exact hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)).mp h).symm

/-- The fourth power of a quartic Gauss sum. -/
theorem leadH_gaussSum_pow_four (χ : MulChar (ZMod p) K) (hχ4 : χ ^ 4 = 1) (hχ2 : χ ^ 2 ≠ 1)
    (ψ : AddChar (ZMod p) K) (hψ : ψ.IsPrimitive) :
    gaussSum χ ψ ^ 4 = (p : K) * jacobiSum χ χ ^ 2 := by
  have h1 := jacobiSum_mul_nontrivial (χ := χ) (φ := χ) (by rwa [← pow_two]) ψ
  have hq : (χ ^ 2).IsQuadratic := MulChar.isQuadratic_iff_sq_eq_one.mpr (by
    rw [← pow_mul]
    exact hχ4)
  have h2 := gaussSum_sq hχ2 hq hψ
  have h3 : (χ ^ 2) (-1) = 1 := by
    rw [MulChar.pow_apply' _ two_ne_zero, ← map_pow, neg_one_sq, MulChar.map_one]
  rw [h3, one_mul, ZMod.card] at h2
  have h1' : gaussSum (χ ^ 2) ψ * jacobiSum χ χ = gaussSum χ ψ * gaussSum χ ψ := by
    rw [pow_two]
    exact h1
  linear_combination (-(gaussSum χ ψ ^ 2 + gaussSum (χ ^ 2) ψ * jacobiSum χ χ)) * h1' +
    jacobiSum χ χ ^ 2 * h2

/-- Frobenius acts on a Gauss sum. -/
theorem leadH_gaussSum_frob (hpq : p ≠ q) (χ : MulChar (ZMod p) K) (ψ : AddChar (ZMod p) K) :
    (χ ^ q) ((q : ℕ) : ZMod p) * gaussSum χ ψ ^ q = gaussSum (χ ^ q) ψ := by
  have hu := leadH_isUnit_natCast (p := p) (q := q) hpq
  rw [gaussSum_frob, AddChar.pow_mulShift]
  have h := gaussSum_mulShift (χ ^ q) ψ hu.unit
  rw [hu.unit_spec] at h
  exact h

/-- The relation for a prime `q` with `q % 4 = 1`. -/
theorem leadH_gauss_one (hpq : p ≠ q) (hq : q % 4 = 1) (χ : MulChar (ZMod p) K)
    (hχ4 : χ ^ 4 = 1) (hχ2 : χ ^ 2 ≠ 1) (ψ : AddChar (ZMod p) K) (hψ : ψ.IsPrimitive) :
    χ ((q : ℕ) : ZMod p) * ((p : K) * jacobiSum χ χ ^ 2) ^ ((q - 1) / 4) = 1 := by
  have hχ1 : χ ≠ 1 := by
    intro h
    apply hχ2
    rw [h, one_pow]
  have hχq : χ ^ q = χ := by
    have e : q = 4 * (q / 4) + 1 := by omega
    calc χ ^ q = χ ^ (4 * (q / 4) + 1) := by rw [← e]
      _ = χ := by rw [pow_succ, pow_mul, hχ4, one_pow, one_mul]
  have hfrob := leadH_gaussSum_frob hpq χ ψ
  rw [hχq] at hfrob
  have hg0 : gaussSum χ ψ ≠ 0 := gaussSum_ne_zero_of_nontrivial (by
    rw [ZMod.card]
    exact leadH_natCast_ne_zero hpq) hχ1 hψ
  rw [← leadH_gaussSum_pow_four χ hχ4 hχ2 ψ hψ, ← pow_mul]
  have e : 4 * ((q - 1) / 4) = q - 1 := by omega
  rw [e]
  apply mul_right_cancel₀ hg0
  have e2 : gaussSum χ ψ ^ q = gaussSum χ ψ ^ (q - 1) * gaussSum χ ψ := by
    rw [← pow_succ]
    congr 1
    omega
  rw [e2] at hfrob
  linear_combination hfrob

/-- The relation for a prime `q` with `q % 4 = 3`. -/
theorem leadH_gauss_three (hpq : p ≠ q) (hq : q % 4 = 3) (χ : MulChar (ZMod p) K)
    (hχ4 : χ ^ 4 = 1) (hχ2 : χ ^ 2 ≠ 1) (ψ : AddChar (ZMod p) K) (hψ : ψ.IsPrimitive) :
    ((p : K) * jacobiSum χ χ ^ 2) ^ ((q + 1) / 4) = χ (-((q : ℕ) : ZMod p)) * (p : K) := by
  have hχ1 : χ ≠ 1 := by
    intro h
    apply hχ2
    rw [h, one_pow]
  have hχ3 : χ ^ 3 = χ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ]
    exact hχ4
  have hχq : χ ^ q = χ⁻¹ := by
    have e : q = 4 * (q / 4) + 3 := by omega
    calc χ ^ q = χ ^ (4 * (q / 4) + 3) := by rw [← e]
      _ = χ⁻¹ := by rw [pow_add, pow_mul, hχ4, one_pow, one_mul, hχ3]
  have hfrob := leadH_gaussSum_frob hpq χ ψ
  rw [hχq] at hfrob
  have hprod := gaussSum_mul_gaussSum_eq_card hχ1 hψ
  rw [ZMod.card] at hprod
  have hinv := mul_gaussSum_inv_eq_gaussSum χ⁻¹ ψ
  have hneg : χ⁻¹ (-1) = χ (-1) := by
    rw [MulChar.inv_apply', inv_neg_one]
  rw [hneg] at hinv
  have hq0 : ((q : ℕ) : ZMod p) ≠ 0 := (leadH_isUnit_natCast (p := p) (q := q) hpq).ne_zero
  have hab : χ ((q : ℕ) : ZMod p) * χ⁻¹ ((q : ℕ) : ZMod p) = 1 := by
    rw [MulChar.inv_apply', ← map_mul, mul_inv_cancel₀ hq0, MulChar.map_one]
  have hmq : χ (-((q : ℕ) : ZMod p)) = χ (-1) * χ ((q : ℕ) : ZMod p) := by
    rw [← map_mul, neg_one_mul]
  rw [← leadH_gaussSum_pow_four χ hχ4 hχ2 ψ hψ, ← pow_mul, hmq]
  have e : 4 * ((q + 1) / 4) = q + 1 := by omega
  rw [e, pow_succ]
  linear_combination (-(gaussSum χ ψ ^ q * gaussSum χ ψ)) * hab +
    χ ((q : ℕ) : ZMod p) * gaussSum χ ψ * hfrob - χ ((q : ℕ) : ZMod p) * gaussSum χ ψ * hinv +
    χ ((q : ℕ) : ZMod p) * χ (-1) * hprod
end gauss

/-- **The Gauss sum relations for the quartic residue character.** Let `π = A + B i` be a
Gaussian prime of norm `p` (with `A` odd and `B` even), `χ` the quartic residue character
modulo `π`, `q ≠ p` an odd prime and `θ : ℤ[i] → K` a homomorphism to a field of characteristic
`q` that has a primitive additive character of `ZMod p`. Then
`θ (χ q) * (θ π ^ 3 * θ (star π)) ^ ((q - 1) / 4) = 1` if `q % 4 = 1`, and
`(θ π ^ 3 * θ (star π)) ^ ((q + 1) / 4) = θ (χ (-q)) * (θ π * θ (star π))` if `q % 4 = 3`. -/
theorem leadH_recip_K (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : p % 4 = 1) (hq2 : q ≠ 2)
    (hpq : p ≠ q) {A B : ℤ} (hA : A % 2 = 1) (hB : B % 2 = 0) (hAB : A ^ 2 + B ^ 2 = p)
    (f : ZMod p) (hf : f * f = -1) (hfA : f * (A : ZMod p) = (B : ZMod p))
    {K : Type*} [Field K] [CharP K q] (I : K) (hI : I * I = -1)
    (ψ : AddChar (ZMod p) K) (hψ : ψ.IsPrimitive) :
    (q % 4 = 1 → leadH_hom I hI (leadH_chi p hp f hf ((q : ℕ) : ZMod p)) *
      (leadH_hom I hI ⟨A, B⟩ ^ 3 * leadH_hom I hI (star ⟨A, B⟩)) ^ ((q - 1) / 4) = 1) ∧
    (q % 4 = 3 → (leadH_hom I hI ⟨A, B⟩ ^ 3 * leadH_hom I hI (star ⟨A, B⟩)) ^ ((q + 1) / 4) =
      leadH_hom I hI (leadH_chi p hp f hf (-((q : ℕ) : ZMod p))) *
        (leadH_hom I hI ⟨A, B⟩ * leadH_hom I hI (star ⟨A, B⟩))) := by
  have h2K : (2 : K) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff K q 2] at h'
    exact hq2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) Nat.prime_two).mp h')
  have hχ4 : (leadH_chi p hp f hf).ringHomComp (leadH_hom I hI) ^ 4 = 1 := by
    rw [MulChar.ringHomComp_pow, leadH_chi_pow_four, MulChar.ringHomComp_one]
  have hχ2 : (leadH_chi p hp f hf).ringHomComp (leadH_hom I hI) ^ 2 ≠ 1 := by
    intro h
    obtain ⟨a, ha0, ha⟩ := leadH_chi_exists_sq_eq_neg_one p hp f hf
    have h3 : ((leadH_chi p hp f hf).ringHomComp (leadH_hom I hI) ^ 2) a = 1 := by
      rw [h]
      exact MulChar.one_apply (isUnit_iff_ne_zero.mpr ha0)
    rw [MulChar.pow_apply' _ two_ne_zero, MulChar.ringHomComp_apply, ← map_pow, ha, map_neg,
      map_one] at h3
    apply h2K
    linear_combination -h3
  have hJ : jacobiSum ((leadH_chi p hp f hf).ringHomComp (leadH_hom I hI))
      ((leadH_chi p hp f hf).ringHomComp (leadH_hom I hI)) ^ 2 = leadH_hom I hI ⟨A, B⟩ ^ 2 := by
    rw [jacobiSum_ringHomComp]
    rcases leadH_jacobiSum p hp hA hB hAB f hf hfA with h | h
    · rw [h]
    · rw [h, map_neg, neg_sq]
  have hπ : (⟨A, B⟩ : GaussianInt) * star (⟨A, B⟩ : GaussianInt) = (p : GaussianInt) := by
    rw [Zsqrtd.ext_iff]
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_natCast,
      Zsqrtd.im_natCast]
    constructor
    · linear_combination hAB
    · ring
  have hpK : (p : K) = leadH_hom I hI ⟨A, B⟩ * leadH_hom I hI (star ⟨A, B⟩) := by
    rw [← map_mul, hπ, map_natCast]
  have hpJ : (p : K) * jacobiSum ((leadH_chi p hp f hf).ringHomComp (leadH_hom I hI))
      ((leadH_chi p hp f hf).ringHomComp (leadH_hom I hI)) ^ 2 =
      leadH_hom I hI ⟨A, B⟩ ^ 3 * leadH_hom I hI (star ⟨A, B⟩) := by
    rw [hJ, hpK]
    ring
  constructor
  · intro hq
    have h := leadH_gauss_one hpq hq _ hχ4 hχ2 ψ hψ
    rw [hpJ, MulChar.ringHomComp_apply] at h
    exact h
  · intro hq
    have h := leadH_gauss_three hpq hq _ hχ4 hχ2 ψ hψ
    rw [hpJ, MulChar.ringHomComp_apply, hpK] at h
    exact h

/-- The value in characteristic `q` of the quartic symbol modulo `q` of a Gaussian integer. -/
def leadH_Lam (q : ℕ) {K : Type*} [CommRing K] (I : K) (hI : I * I = -1) (α : GaussianInt) : K :=
  if q % 4 = 1 then (leadH_hom I hI α ^ 3 * leadH_hom I hI (star α)) ^ ((q - 1) / 4)
  else leadH_hom I hI (star α) ^ ((q - 1) * ((q + 1) / 4))

/-- The exponent in the case `q % 4 = 3` is `(q² - 1) / 4`. -/
lemma leadH_exp_three {q : ℕ} (hq : q % 4 = 3) : (q - 1) * ((q + 1) / 4) * 4 + 1 = q * q := by
  obtain ⟨k, rfl⟩ : ∃ k, q = 4 * k + 3 := ⟨q / 4, by omega⟩
  have e1 : 4 * k + 3 - 1 = 4 * k + 2 := by omega
  have e2 : (4 * k + 3 + 1) / 4 = k + 1 := by omega
  rw [e1, e2]
  ring

/-- An odd prime is `1` or `3` modulo `4`. -/
lemma leadH_mod_four {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : q % 4 = 1 ∨ q % 4 = 3 := by
  rcases hq.eq_two_or_odd with h | h
  · exact absurd h hq2
  · omega

section basic
variable {q : ℕ} {K : Type*} [Field K] (I : K) (hI : I * I = -1)

lemma leadH_I_pow_four (hI : I * I = -1) : I ^ 4 = 1 := by
  linear_combination (I * I - 1) * hI

lemma leadH_I_pow_one (hI : I * I = -1) (hq : q % 4 = 1) : I ^ q = I := by
  have e : q = 4 * (q / 4) + 1 := by omega
  calc I ^ q = I ^ (4 * (q / 4) + 1) := by rw [← e]
    _ = I := by rw [pow_succ, pow_mul, leadH_I_pow_four I hI, one_pow, one_mul]

lemma leadH_I_pow_three (hI : I * I = -1) (hq : q % 4 = 3) : I ^ q = -I := by
  have e : q = 4 * (q / 4) + 3 := by omega
  calc I ^ q = I ^ (4 * (q / 4) + 3) := by rw [← e]
    _ = -I := by
      rw [pow_add, pow_mul, leadH_I_pow_four I hI, one_pow, one_mul]
      linear_combination I * hI

lemma leadH_Lam_mul (α β : GaussianInt) :
    leadH_Lam q I hI (α * β) = leadH_Lam q I hI α * leadH_Lam q I hI β := by
  unfold leadH_Lam
  split_ifs
  · rw [star_mul', map_mul, map_mul]
    ring
  · rw [star_mul', map_mul]
    ring

lemma leadH_Lam_one : leadH_Lam q I hI 1 = 1 := by
  unfold leadH_Lam
  split_ifs
  · rw [star_one, map_one, one_pow, one_mul, one_pow]
  · rw [star_one, map_one, one_pow]

/-- The symbol only depends on the images of the Gaussian integer and of its conjugate. -/
lemma leadH_Lam_congr {α β : GaussianInt} (h1 : leadH_hom I hI α = leadH_hom I hI β)
    (h2 : leadH_hom I hI (star α) = leadH_hom I hI (star β)) :
    leadH_Lam q I hI α = leadH_Lam q I hI β := by
  unfold leadH_Lam
  rw [h1, h2]
end basic

section qside
variable {q : ℕ} [Fact q.Prime] {K : Type*} [Field K] [CharP K q] (I : K) (hI : I * I = -1)

/-- Frobenius fixes the integers. -/
lemma leadH_intCast_pow (n : ℤ) : ((n : ℤ) : K) ^ q = n := by
  have h := map_intCast (frobenius K q) n
  rwa [frobenius_def] at h

/-- Fermat's little theorem in `K`. -/
lemma leadH_intCast_pow_sub_one {n : ℤ} (hn : ¬ (q : ℤ) ∣ n) : ((n : ℤ) : K) ^ (q - 1) = 1 := by
  have h0 : ((n : ℤ) : K) ≠ 0 := by
    intro h
    exact hn ((CharP.intCast_eq_zero_iff K q n).mp h)
  have h := leadH_intCast_pow (K := K) (q := q) n
  have hq1 : 1 ≤ q := (Fact.out : q.Prime).pos
  apply mul_right_cancel₀ h0
  rw [one_mul, ← pow_succ, Nat.sub_add_cancel hq1]
  exact h

/-- Frobenius on the image of the Gaussian integers. -/
lemma leadH_hom_pow (z : GaussianInt) :
    leadH_hom I hI z ^ q = (z.re : K) + (z.im : K) * I ^ q := by
  rw [leadH_hom_apply, add_pow_char, mul_pow, leadH_intCast_pow, leadH_intCast_pow]

/-- If `q % 4 = 1`, Frobenius is the identity on the image of the Gaussian integers. -/
lemma leadH_hom_pow_one (hq : q % 4 = 1) (z : GaussianInt) :
    leadH_hom I hI z ^ q = leadH_hom I hI z := by
  rw [leadH_hom_pow, leadH_I_pow_one I hI hq, leadH_hom_apply]

/-- If `q % 4 = 3`, Frobenius is the conjugation on the image of the Gaussian integers. -/
lemma leadH_hom_pow_three (hq : q % 4 = 3) (z : GaussianInt) :
    leadH_hom I hI z ^ q = leadH_hom I hI (star z) := by
  rw [leadH_hom_pow, leadH_I_pow_three I hI hq, leadH_hom_star]
  ring

/-- If `q % 4 = 1`, a nonzero element of the image is a `(q - 1)`-th root of unity. -/
lemma leadH_hom_pow_sub_one (hq : q % 4 = 1) {z : GaussianInt} (hz : leadH_hom I hI z ≠ 0) :
    leadH_hom I hI z ^ (q - 1) = 1 := by
  have hq1 : 1 ≤ q := (Fact.out : q.Prime).pos
  apply mul_right_cancel₀ hz
  rw [one_mul, ← pow_succ, Nat.sub_add_cancel hq1]
  exact leadH_hom_pow_one I hI hq z

/-- If `q % 4 = 3`, a nonzero element of the image is a `(q² - 1)`-th root of unity. -/
lemma leadH_hom_pow_sq_sub_one (hq : q % 4 = 3) {z : GaussianInt} (hz : leadH_hom I hI z ≠ 0) :
    leadH_hom I hI z ^ ((q - 1) * ((q + 1) / 4) * 4) = 1 := by
  apply mul_right_cancel₀ hz
  rw [one_mul, ← pow_succ, leadH_exp_three hq, pow_mul, leadH_hom_pow_three I hI hq,
    leadH_hom_pow_three I hI hq, star_star]

/-- The image of the norm. -/
lemma leadH_hom_mul_hom_star (z : GaussianInt) :
    leadH_hom I hI z * leadH_hom I hI (star z) = ((z.norm : ℤ) : K) :=
  leadH_hom_mul_star I hI z

end qside

/-- The symbol is periodic of period `q`. -/
lemma leadH_Lam_periodic {q : ℕ} {K : Type*} [Field K] [CharP K q] (I : K) (hI : I * I = -1)
    (u v k : ℤ) :
    leadH_Lam q I hI ⟨u + q * k, v⟩ = leadH_Lam q I hI ⟨u, v⟩ ∧
      leadH_Lam q I hI ⟨u, v + q * k⟩ = leadH_Lam q I hI ⟨u, v⟩ := by
  have hq0 : ((q : ℕ) : K) = 0 := CharP.cast_eq_zero K q
  constructor
  · apply leadH_Lam_congr
    · rw [leadH_hom_apply, leadH_hom_apply]
      push_cast
      rw [hq0]
      ring
    · rw [leadH_hom_star, leadH_hom_star]
      push_cast
      rw [hq0]
      ring
  · apply leadH_Lam_congr
    · rw [leadH_hom_apply, leadH_hom_apply]
      push_cast
      rw [hq0]
      ring
    · rw [leadH_hom_star, leadH_hom_star]
      push_cast
      rw [hq0]
      ring

section qside
variable {q : ℕ} [Fact q.Prime] {K : Type*} [Field K] [CharP K q] (I : K) (hI : I * I = -1)

/-- The symbol is `1` at a rational integer prime to `q`. -/
lemma leadH_Lam_intCast (hq2 : q ≠ 2) {n : ℤ} (hn : ¬ (q : ℤ) ∣ n) :
    leadH_Lam q I hI (n : GaussianInt) = 1 := by
  have hs : star (n : GaussianInt) = (n : GaussianInt) := by
    rw [Zsqrtd.ext_iff]
    simp
  unfold leadH_Lam
  rw [hs, leadH_hom_intCast]
  rcases leadH_mod_four (Fact.out : q.Prime) hq2 with hq | hq
  · rw [if_pos hq, ← pow_succ, ← pow_mul]
    have e : (3 + 1) * ((q - 1) / 4) = q - 1 := by omega
    rw [e]
    exact leadH_intCast_pow_sub_one hn
  · rw [if_neg (by omega), pow_mul, leadH_intCast_pow_sub_one hn, one_pow]

/-- The symbol is zero or a fourth root of unity. -/
lemma leadH_Lam_root (hq2 : q ≠ 2) (α : GaussianInt) :
    leadH_Lam q I hI α = 0 ∨ leadH_Lam q I hI α ^ 4 = 1 := by
  have hq5 := (Fact.out : q.Prime).two_le
  unfold leadH_Lam
  rcases leadH_mod_four (Fact.out : q.Prime) hq2 with hq | hq
  · rw [if_pos hq]
    have hm : (q - 1) / 4 ≠ 0 := by omega
    by_cases hT : leadH_hom I hI α = 0
    · left
      rw [hT, zero_pow (by norm_num), zero_mul, zero_pow hm]
    by_cases hT' : leadH_hom I hI (star α) = 0
    · left
      rw [hT', mul_zero, zero_pow hm]
    right
    rw [← pow_mul]
    have e : (q - 1) / 4 * 4 = q - 1 := by omega
    rw [e, mul_pow, ← pow_mul, mul_comm 3 (q - 1), pow_mul, leadH_hom_pow_sub_one I hI hq hT,
      leadH_hom_pow_sub_one I hI hq hT', one_pow, one_mul]
  · rw [if_neg (by omega)]
    have hm : (q - 1) * ((q + 1) / 4) ≠ 0 := by
      have h1 : 1 ≤ q - 1 := by omega
      have h2 : 1 ≤ (q + 1) / 4 := by omega
      exact (Nat.mul_pos h1 h2).ne'
    by_cases hT' : leadH_hom I hI (star α) = 0
    · left
      rw [hT', zero_pow hm]
    right
    rw [← pow_mul]
    exact leadH_hom_pow_sq_sub_one I hI hq hT'

/-- The product of the symbols of a Gaussian integer and of its conjugate is `1` if `q` does
not divide the norm. -/
lemma leadH_Lam_star_mul (hq2 : q ≠ 2) {α : GaussianInt} (hα : ¬ (q : ℤ) ∣ α.norm) :
    leadH_Lam q I hI (star α) * leadH_Lam q I hI α = 1 := by
  have hN := leadH_hom_mul_hom_star I hI α
  unfold leadH_Lam
  rw [star_star]
  rcases leadH_mod_four (Fact.out : q.Prime) hq2 with hq | hq
  · simp only [if_pos hq]
    rw [← mul_pow]
    have e1 : leadH_hom I hI (star α) ^ 3 * leadH_hom I hI α *
        (leadH_hom I hI α ^ 3 * leadH_hom I hI (star α)) =
        (leadH_hom I hI α * leadH_hom I hI (star α)) ^ 4 := by ring
    rw [e1, hN, ← pow_mul]
    have e : 4 * ((q - 1) / 4) = q - 1 := by omega
    rw [e]
    exact leadH_intCast_pow_sub_one hα
  · have hq' : ¬ q % 4 = 1 := by omega
    simp only [if_neg hq']
    rw [← mul_pow, hN, pow_mul, leadH_intCast_pow_sub_one hα, one_pow]

/-- The symbol vanishes if `q` divides the norm. -/
lemma leadH_Lam_eq_zero (hq2 : q ≠ 2) {α : GaussianInt} (hα : (q : ℤ) ∣ α.norm) :
    leadH_Lam q I hI α = 0 := by
  have hq5 := (Fact.out : q.Prime).two_le
  have hN := leadH_hom_mul_hom_star I hI α
  rw [(CharP.intCast_eq_zero_iff K q α.norm).mpr hα] at hN
  unfold leadH_Lam
  rcases leadH_mod_four (Fact.out : q.Prime) hq2 with hq | hq
  · rw [if_pos hq]
    have hm : (q - 1) / 4 ≠ 0 := by omega
    have e : leadH_hom I hI α ^ 3 * leadH_hom I hI (star α) =
        leadH_hom I hI α ^ 2 * (leadH_hom I hI α * leadH_hom I hI (star α)) := by ring
    rw [e, hN, mul_zero, zero_pow hm]
  · rw [if_neg (by omega)]
    have hm : (q - 1) * ((q + 1) / 4) ≠ 0 := by
      have h1 : 1 ≤ q - 1 := by omega
      have h2 : 1 ≤ (q + 1) / 4 := by omega
      exact (Nat.mul_pos h1 h2).ne'
    have hT' : leadH_hom I hI (star α) = 0 := by
      rcases mul_eq_zero.mp hN with h | h
      · rw [← leadH_hom_pow_three I hI hq, h, zero_pow (by omega)]
      · exact h
    rw [hT', zero_pow hm]
end qside

/-- The case `q % 4 = 1`. -/
lemma leadH_star_eq_Lam_one {q : ℕ} {K : Type*} [Field K] (I : K) (hI : I * I = -1)
    (hq : q % 4 = 1) {u π : GaussianInt} (hu : u * star u = 1)
    (h : leadH_hom I hI u *
      (leadH_hom I hI π ^ 3 * leadH_hom I hI (star π)) ^ ((q - 1) / 4) = 1) :
    leadH_hom I hI (star u) = leadH_Lam q I hI π := by
  unfold leadH_Lam
  rw [if_pos hq]
  have h1 : leadH_hom I hI u * leadH_hom I hI (star u) = 1 := by
    rw [← map_mul, hu, map_one]
  linear_combination (-(leadH_hom I hI (star u))) * h +
    (leadH_hom I hI π ^ 3 * leadH_hom I hI (star π)) ^ ((q - 1) / 4) * h1

section recip
variable {q : ℕ} [Fact q.Prime] {K : Type*} [Field K] [CharP K q] (I : K) (hI : I * I = -1)

/-- The case `q % 4 = 3`. -/
lemma leadH_star_eq_Lam_three (hq : q % 4 = 3) {u π : GaussianInt}
    (hπ : leadH_hom I hI π * leadH_hom I hI (star π) ≠ 0)
    (h : (leadH_hom I hI π ^ 3 * leadH_hom I hI (star π)) ^ ((q + 1) / 4) =
      leadH_hom I hI u * (leadH_hom I hI π * leadH_hom I hI (star π))) :
    leadH_hom I hI (star u) = leadH_Lam q I hI π := by
  have hT : leadH_hom I hI (star π) ^ q = leadH_hom I hI π := by
    rw [leadH_hom_pow_three I hI hq, star_star]
  have hT2 : leadH_hom I hI π ^ q = leadH_hom I hI (star π) := leadH_hom_pow_three I hI hq π
  have hT'0 : leadH_hom I hI (star π) ≠ 0 := right_ne_zero_of_mul hπ
  have h' : ((leadH_hom I hI π ^ 3 * leadH_hom I hI (star π)) ^ ((q + 1) / 4)) ^ q =
      (leadH_hom I hI u * (leadH_hom I hI π * leadH_hom I hI (star π))) ^ q := by
    rw [h]
  have e_l : ((leadH_hom I hI π ^ 3 * leadH_hom I hI (star π)) ^ ((q + 1) / 4)) ^ q =
      ((leadH_hom I hI π ^ q) ^ 3 * leadH_hom I hI (star π) ^ q) ^ ((q + 1) / 4) := by ring
  have e_r : (leadH_hom I hI u * (leadH_hom I hI π * leadH_hom I hI (star π))) ^ q =
      leadH_hom I hI u ^ q * (leadH_hom I hI π ^ q * leadH_hom I hI (star π) ^ q) := by ring
  rw [e_l, e_r, hT2, hT, leadH_hom_pow_three I hI hq u] at h'
  have e1 : leadH_hom I hI (star π) ^ 3 * leadH_hom I hI π = leadH_hom I hI (star π) ^ (q + 3) := by
    rw [← hT, ← pow_add]
    congr 1
    omega
  have e2 : leadH_hom I hI (star π) * leadH_hom I hI π = leadH_hom I hI (star π) ^ (q + 1) := by
    rw [← hT, ← pow_succ']
  rw [e1, e2, ← pow_mul] at h'
  have hm : 4 * ((q + 1) / 4) = q + 1 := by omega
  have hq1 : 1 ≤ q := (Fact.out : q.Prime).pos
  have hexp : (q + 3) * ((q + 1) / 4) = (q - 1) * ((q + 1) / 4) + (q + 1) := by
    have e3 : q + 3 = (q - 1) + 4 := by omega
    rw [e3, add_mul, hm]
  unfold leadH_Lam
  rw [if_neg (by omega)]
  apply mul_right_cancel₀ (pow_ne_zero (q + 1) hT'0)
  rw [← pow_add, ← hexp]
  exact h'.symm
end recip

/-- The conjugate of a unit or zero. -/
lemma leadH_star_cases {u : GaussianInt}
    (hu : u = 0 ∨ u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩) :
    star u = 0 ∨ star u = 1 ∨ star u = -1 ∨ star u = ⟨0, 1⟩ ∨ star u = ⟨0, -1⟩ := by
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inr (Or.inl (by decide)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by decide))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by decide))))

/-- The square root of `-1` in `ZMod p` attached to `A + B i`. -/
lemma leadH_exists_f (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) {A B : ℤ} (hA : A % 4 = 1)
    (hAB : A ^ 2 + B ^ 2 = p) :
    ∃ f : ZMod p, f * f = -1 ∧ f * (A : ZMod p) = (B : ZMod p) := by
  have hp5 : 5 ≤ p := cm2K_five_le p hp
  have hswap : B ^ 2 + A ^ 2 = (p : ℤ) := by
    rw [← hAB]
    ring
  have hA0 : (A : ZMod p) ≠ 0 := cm2K_intCast_ne_zero hp5 hswap (by omega)
  have hABp : (A : ZMod p) ^ 2 + (B : ZMod p) ^ 2 = 0 := cm2K_sq_add_sq_eq_zero hAB
  have hfA : (B : ZMod p) * (A : ZMod p)⁻¹ * (A : ZMod p) = (B : ZMod p) := by
    rw [mul_assoc, inv_mul_cancel₀ hA0, mul_one]
  refine ⟨(B : ZMod p) * (A : ZMod p)⁻¹, ?_, hfA⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hA0)
  linear_combination ((B : ZMod p) * (A : ZMod p)⁻¹ * (A : ZMod p) + (B : ZMod p)) * hfA + hABp

/-- The conjugate of the quartic residue symbol of `x` modulo `A + B i` satisfies the residue
condition of a quartic Hecke character. -/
lemma leadH_residue (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) {A B : ℤ} (hA : A % 4 = 1)
    (hAB : A ^ 2 + B ^ 2 = p) (f : ZMod p) (hf : f * f = -1)
    (hfA : f * (A : ZMod p) = (B : ZMod p)) {x : ZMod p} (hx : x ≠ 0) :
    ((((star (leadH_chi p hp f hf x)).re * A + (star (leadH_chi p hp f hf x)).im * B : ℤ) :
      ZMod p)) * x ^ ((p - 1) / 4) = (A : ZMod p) := by
  have hp5 : 5 ≤ p := cm2K_five_le p hp
  have hswap : B ^ 2 + A ^ 2 = (p : ℤ) := by
    rw [← hAB]
    ring
  have hA0 : (A : ZMod p) ≠ 0 := cm2K_intCast_ne_zero hp5 hswap (by omega)
  have hABp : (A : ZMod p) ^ 2 + (B : ZMod p) ^ 2 = 0 := cm2K_sq_add_sq_eq_zero hAB
  have hu := leadH_chi_mul_star p hp f hf hx
  have hxy : (((leadH_chi p hp f hf x).re : ℤ) : ZMod p) ^ 2 +
      (((leadH_chi p hp f hf x).im : ℤ) : ZMod p) ^ 2 = 1 := by
    have h := congrArg Zsqrtd.re hu
    simp only [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_one] at h
    have h' := congrArg (fun z : ℤ ↦ (z : ZMod p)) h
    push_cast at h'
    linear_combination h'
  have h := leadH_hom_chi p hp f hf x
  rw [leadH_hom_apply] at h
  rw [Zsqrtd.re_star, Zsqrtd.im_star]
  push_cast
  apply mul_left_cancel₀ hA0
  linear_combination
    (-((A : ZMod p) * (((leadH_chi p hp f hf x).re : ZMod p) * A -
      ((leadH_chi p hp f hf x).im : ZMod p) * B))) * h +
    ((((leadH_chi p hp f hf x).re : ZMod p) * A - ((leadH_chi p hp f hf x).im : ZMod p) * B) *
      ((leadH_chi p hp f hf x).im : ZMod p)) * hfA +
    (A : ZMod p) ^ 2 * hxy - ((leadH_chi p hp f hf x).im : ZMod p) ^ 2 * hABp

/-- The algebraic closure of `ZMod q` has a square root of `-1`. -/
lemma leadH_exists_I (q : ℕ) [Fact q.Prime] : ∃ I : AlgebraicClosure (ZMod q), I * I = -1 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure (ZMod q)) (n := 2)
    (by norm_num)
  exact ⟨z, by rw [← pow_two]; exact hz⟩

/-- A square root of `-1` in the algebraic closure of `ZMod q`. -/
noncomputable def leadH_I (q : ℕ) [Fact q.Prime] : AlgebraicClosure (ZMod q) :=
  Classical.choose (leadH_exists_I q)

lemma leadH_I_mul_self (q : ℕ) [Fact q.Prime] : leadH_I q * leadH_I q = -1 :=
  Classical.choose_spec (leadH_exists_I q)

/-- The algebraic closure of `ZMod q` has a primitive additive character of `ZMod p`, for a
prime `p ≠ q`. -/
lemma leadH_exists_primitiveChar (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) :
    ∃ ψ : AddChar (ZMod p) (AlgebraicClosure (ZMod q)), ψ.IsPrimitive := by
  have : NeZero ((p : ℕ) : ZMod q) := ⟨by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)).mp h0).symm⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure (ZMod q)) p
  exact ⟨_, AddChar.zmodChar_primitive_of_primitive_root p hζ⟩

/-- `2` is not zero in the algebraic closure of `ZMod q` for an odd prime `q`. -/
lemma leadH_two_ne_zero (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) :
    (2 : AlgebraicClosure (ZMod q)) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : AlgebraicClosure (ZMod q)) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod q)) q 2] at h'
  exact hq2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) Nat.prime_two).mp h')

/-- The quartic symbol modulo the odd prime `q`, with values in `{0, 1, i, -1, -i}`: the quartic
Hecke character of `q*`. -/
noncomputable def leadH_epsQ (q : ℕ) [Fact q.Prime] (α : GaussianInt) : GaussianInt :=
  leadH_lift (leadH_I q) (leadH_Lam q (leadH_I q) (leadH_I_mul_self q) α)

/-- **The quartic reciprocity law for an odd rational prime `q` and a Gaussian prime**
`π = A + B i` of norm `p ≠ q` (with `A ≡ 1` modulo `4` and `B` even): the symbol of `π` modulo
`q` is the conjugate of the quartic residue symbol modulo `π` of `q` (if `q % 4 = 1`) or of `-q`
(if `q % 4 = 3`). -/
theorem leadH_epsQ_eq (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : p % 4 = 1) (hq2 : q ≠ 2)
    (hpq : p ≠ q) {A B : ℤ} (hA : A % 4 = 1) (hB : B % 2 = 0) (hAB : A ^ 2 + B ^ 2 = p)
    (f : ZMod p) (hf : f * f = -1) (hfA : f * (A : ZMod p) = (B : ZMod p)) :
    (q % 4 = 1 → leadH_epsQ q ⟨A, B⟩ = star (leadH_chi p hp f hf ((q : ℕ) : ZMod p))) ∧
    (q % 4 = 3 → leadH_epsQ q ⟨A, B⟩ = star (leadH_chi p hp f hf (-((q : ℕ) : ZMod p)))) := by
  have hI := leadH_I_mul_self q
  have h2 := leadH_two_ne_zero q hq2
  obtain ⟨ψ, hψ⟩ := leadH_exists_primitiveChar p q hpq
  have hrec := leadH_recip_K p q hp hq2 hpq (by omega : A % 2 = 1) hB hAB f hf hfA
    (leadH_I q) hI ψ hψ
  have hx0 : ((q : ℕ) : ZMod p) ≠ 0 := (leadH_isUnit_natCast (p := p) (q := q) hpq).ne_zero
  constructor
  · intro hq4
    have hu := leadH_chi_mul_star p hp f hf hx0
    have hstar := leadH_star_eq_Lam_one (leadH_I q) hI hq4 hu (hrec.1 hq4)
    unfold leadH_epsQ
    rw [← hstar]
    exact leadH_lift_hom hI h2 (leadH_star_cases (leadH_chi_cases p hp f hf _))
  · intro hq4
    have hπ : leadH_hom (leadH_I q) hI ⟨A, B⟩ * leadH_hom (leadH_I q) hI (star ⟨A, B⟩) ≠ 0 := by
      rw [leadH_hom_mul_star]
      have hnorm : (⟨A, B⟩ : GaussianInt).norm = p := by
        rw [Zsqrtd.norm_def]
        simp only
        linarith
      rw [hnorm, Int.cast_natCast]
      exact leadH_natCast_ne_zero hpq
    have hstar := leadH_star_eq_Lam_three (leadH_I q) hI hq4 hπ (hrec.2 hq4)
    unfold leadH_epsQ
    rw [← hstar]
    exact leadH_lift_hom hI h2 (leadH_star_cases (leadH_chi_cases p hp f hf _))

/-- **Stages S3 and S4.** The function `leadH_epsQ q` is the quartic Hecke character of `q` if
`q % 4 = 1`, and of `-q` if `q % 4 = 3`. -/
theorem leadH_good_prime (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) :
    leadH_Good (if q % 4 = 1 then (q : ℤ) else -(q : ℤ)) (leadH_epsQ q) := by
  have hq : q.Prime := Fact.out
  have hI := leadH_I_mul_self q
  have h2 := leadH_two_ne_zero q hq2
  have hdvd : ∀ p : ℕ, p.Prime →
      ((p : ℤ) ∣ (if q % 4 = 1 then (q : ℤ) else -(q : ℤ)) ↔ p = q) := by
    intro p hp
    split_ifs
    · rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq hp hq]
    · rw [dvd_neg, Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq hp hq]
  have hndvd : ∀ p : ℕ, p.Prime → p ≠ q → ¬ (q : ℤ) ∣ (p : ℤ) := by
    intro p hp hpq h
    exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (Int.natCast_dvd_natCast.mp h)).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold leadH_epsQ
    rw [leadH_Lam_one, leadH_lift_one]
  · intro α β _ _ _ _
    unfold leadH_epsQ
    rw [leadH_Lam_mul]
    exact leadH_lift_mul hI h2 (leadH_isRoot_of hI (leadH_Lam_root _ hI hq2 α))
      (leadH_isRoot_of hI (leadH_Lam_root _ hI hq2 β))
  · intro α _ _
    unfold leadH_epsQ
    by_cases hα : (q : ℤ) ∣ α.norm
    · rw [leadH_Lam_eq_zero _ hI hq2 hα,
        leadH_Lam_eq_zero _ hI hq2 (α := star α) (by rwa [Zsqrtd.norm_conj]),
        leadH_lift_zero hI, star_zero]
    · have h1 := leadH_Lam_star_mul _ hI hq2 hα
      have ha : leadH_Lam q (leadH_I q) hI α ^ 4 = 1 :=
        (leadH_Lam_root _ hI hq2 α).resolve_left (fun h0 ↦ by
          rw [h0, mul_zero] at h1
          exact zero_ne_one h1)
      have hb : leadH_Lam q (leadH_I q) hI (star α) ^ 4 = 1 :=
        (leadH_Lam_root _ hI hq2 (star α)).resolve_left (fun h0 ↦ by
          rw [h0, zero_mul] at h1
          exact zero_ne_one h1)
      exact leadH_lift_star_of_mul_eq_one hI h2 hb ha h1
  · refine ⟨q, hq.pos, fun u v k ↦ ?_⟩
    unfold leadH_epsQ
    rw [(leadH_Lam_periodic _ hI u v k).1, (leadH_Lam_periodic _ hI u v k).2]
    exact ⟨rfl, rfl⟩
  · intro p hp _
    constructor
    · intro hd
      have hpq : p = q := (hdvd p hp).mp hd
      unfold leadH_epsQ
      rw [leadH_Lam_eq_zero _ hI hq2 (α := -(p : GaussianInt)) (by
        rw [Zsqrtd.norm_neg, Zsqrtd.norm_natCast, hpq]
        exact Dvd.intro _ rfl), leadH_lift_zero hI]
    · intro hd
      have hpq : p ≠ q := fun h ↦ hd ((hdvd p hp).mpr h)
      have e : -(p : GaussianInt) = ((-(p : ℤ) : ℤ) : GaussianInt) := by
        push_cast
        rfl
      unfold leadH_epsQ
      rw [e, leadH_Lam_intCast _ hI hq2 (n := -(p : ℤ)) (by
        rw [dvd_neg]
        exact hndvd p hp hpq), leadH_lift_one]
  · intro p hp h1 A B hA hB hAB
    have hnorm : (⟨A, B⟩ : GaussianInt).norm = p := by
      rw [Zsqrtd.norm_def]
      simp only
      linarith
    constructor
    · intro hd
      have hpq : p = q := (hdvd p hp).mp hd
      unfold leadH_epsQ
      rw [leadH_Lam_eq_zero _ hI hq2 (α := ⟨A, B⟩) (by rw [hnorm, hpq]), leadH_lift_zero hI]
    · intro hd
      have hpq : p ≠ q := fun h ↦ hd ((hdvd p hp).mpr h)
      have : Fact p.Prime := ⟨hp⟩
      have hqN : ¬ (q : ℤ) ∣ (⟨A, B⟩ : GaussianInt).norm := by
        rw [hnorm]
        exact hndvd p hp hpq
      have h1' := leadH_Lam_star_mul _ hI hq2 hqN
      have hL4 : leadH_Lam q (leadH_I q) hI ⟨A, B⟩ ^ 4 = 1 :=
        (leadH_Lam_root _ hI hq2 _).resolve_left (fun h0 ↦ by
          rw [h0, mul_zero] at h1'
          exact zero_ne_one h1')
      refine ⟨leadH_lift_mul_star hI h2 hL4, ?_⟩
      obtain ⟨f, hf, hfA⟩ := leadH_exists_f p h1 hA hAB
      have hrec := leadH_epsQ_eq p q h1 hq2 hpq hA hB hAB f hf hfA
      have hx0 : ((q : ℕ) : ZMod p) ≠ 0 := (leadH_isUnit_natCast (p := p) (q := q) hpq).ne_zero
      rcases leadH_mod_four hq hq2 with hq4 | hq4
      · rw [if_pos hq4, hrec.1 hq4, Int.cast_natCast]
        exact leadH_residue p h1 hA hAB f hf hfA hx0
      · rw [if_neg (by omega), hrec.2 hq4, Int.cast_neg, Int.cast_natCast]
        exact leadH_residue p h1 hA hAB f hf hfA (neg_ne_zero.mpr hx0)

/-- The quartic Hecke character of a prime number `q`. -/
noncomputable def leadH_epsPrime (q : ℕ) (α : GaussianInt) : GaussianInt :=
  if h : q.Prime then
    if q = 2 then leadH_epsTwo α
    else if q % 4 = 1 then @leadH_epsQ q ⟨h⟩ α
    else leadH_epsNegOne α * @leadH_epsQ q ⟨h⟩ α
  else 1

theorem leadH_good_epsPrime (q : ℕ) (hq : q.Prime) :
    leadH_Good (q : ℤ) (leadH_epsPrime q) := by
  have : Fact q.Prime := ⟨hq⟩
  by_cases hq2 : q = 2
  · have e : leadH_epsPrime q = leadH_epsTwo := by
      funext α
      unfold leadH_epsPrime
      rw [dif_pos hq, if_pos hq2]
    rw [e, hq2]
    exact_mod_cast leadH_good_two
  · have hgood := leadH_good_prime q hq2
    by_cases h1 : q % 4 = 1
    · have e : leadH_epsPrime q = leadH_epsQ q := by
        funext α
        unfold leadH_epsPrime
        rw [dif_pos hq, if_neg hq2, if_pos h1]
      rw [e]
      rw [if_pos h1] at hgood
      exact hgood
    · have e : leadH_epsPrime q = fun α ↦ leadH_epsNegOne α * leadH_epsQ q α := by
        funext α
        unfold leadH_epsPrime
        rw [dif_pos hq, if_neg hq2, if_neg h1]
      rw [e]
      rw [if_neg h1] at hgood
      have h2 := leadH_good_mul leadH_good_neg_one hgood
      have e2 : (-1 : ℤ) * -(q : ℤ) = q := by ring
      rw [e2] at h2
      exact h2

/-- The quartic Hecke character of a nonzero natural number: the product of the characters of
its prime factors. -/
noncomputable def leadH_epsNat (n : ℕ) (α : GaussianInt) : GaussianInt :=
  n.factorization.prod fun q k ↦ leadH_epsPrime q α ^ k

lemma leadH_epsNat_one (α : GaussianInt) : leadH_epsNat 1 α = 1 := by
  unfold leadH_epsNat
  rw [Nat.factorization_one, Finsupp.prod_zero_index]

lemma leadH_epsNat_prime_mul {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (α : GaussianInt) :
    leadH_epsNat (p * n) α = leadH_epsPrime p α * leadH_epsNat n α := by
  unfold leadH_epsNat
  have h1 : (Finsupp.single p 1 + n.factorization).prod (fun q k ↦ leadH_epsPrime q α ^ k) =
      (Finsupp.single p 1).prod (fun q k ↦ leadH_epsPrime q α ^ k) *
        n.factorization.prod (fun q k ↦ leadH_epsPrime q α ^ k) :=
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
  have h2 : (Finsupp.single p 1).prod (fun q k ↦ leadH_epsPrime q α ^ k) =
      leadH_epsPrime p α ^ 1 :=
    Finsupp.prod_single_index (pow_zero _)
  rw [Nat.factorization_mul hp.ne_zero hn, hp.factorization, h1, h2, pow_one]

theorem leadH_good_epsNat (n : ℕ) (hn : n ≠ 0) : leadH_Good (n : ℤ) (leadH_epsNat n) := by
  induction n using induction_on_primes with
  | zero => exact absurd rfl hn
  | one =>
    have e : leadH_epsNat 1 = fun _ ↦ 1 := funext leadH_epsNat_one
    rw [e]
    exact_mod_cast leadH_good_one
  | prime_mul p n hp ih =>
    have hn0 : n ≠ 0 := fun h0 ↦ hn (by rw [h0, mul_zero])
    have e : leadH_epsNat (p * n) = fun α ↦ leadH_epsPrime p α * leadH_epsNat n α :=
      funext (leadH_epsNat_prime_mul hp hn0)
    rw [e, Nat.cast_mul]
    exact leadH_good_mul (leadH_good_epsPrime p hp) (ih hn0)

/-- The quartic Hecke character of a nonzero integer. -/
noncomputable def leadH_eps (a : ℤ) (α : GaussianInt) : GaussianInt :=
  (if a < 0 then leadH_epsNegOne α else 1) * leadH_epsNat a.natAbs α

/-- **The explicit quartic Hecke character of a nonzero integer.** -/
theorem leadH_good_eps (a : ℤ) (ha : a ≠ 0) : leadH_Good a (leadH_eps a) := by
  have hnat := leadH_good_epsNat a.natAbs (Int.natAbs_ne_zero.mpr ha)
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have e : leadH_eps a = fun α ↦ leadH_epsNegOne α * leadH_epsNat a.natAbs α := by
      funext α
      unfold leadH_eps
      rw [if_pos hneg]
    have h2 := leadH_good_mul leadH_good_neg_one hnat
    have e2 : (-1 : ℤ) * (a.natAbs : ℤ) = a := by
      rw [Int.natCast_natAbs, abs_of_neg hneg]
      ring
    rw [e2] at h2
    rw [e]
    exact h2
  · have e : leadH_eps a = leadH_epsNat a.natAbs := by
      funext α
      unfold leadH_eps
      rw [if_neg (not_lt.mpr hpos.le), one_mul]
    have e2 : (a.natAbs : ℤ) = a := by
      rw [Int.natCast_natAbs, abs_of_pos hpos]
    rw [e2] at hnat
    rw [e]
    exact hnat

lemma leadH_epsNegOne_periodic (u v N : ℤ) (hN : (4 : ℤ) ∣ N) :
    leadH_epsNegOne ⟨u + N, v⟩ = leadH_epsNegOne ⟨u, v⟩ ∧
      leadH_epsNegOne ⟨u, v + N⟩ = leadH_epsNegOne ⟨u, v⟩ := by
  obtain ⟨c, rfl⟩ := hN
  unfold leadH_epsNegOne
  refine ⟨rfl, ?_⟩
  have h : (v + 4 * c) % 4 = v % 4 := by omega
  simp only [h]

lemma leadH_epsTwo_periodic (u v N : ℤ) (hN : (8 : ℤ) ∣ N) :
    leadH_epsTwo ⟨u + N, v⟩ = leadH_epsTwo ⟨u, v⟩ ∧
      leadH_epsTwo ⟨u, v + N⟩ = leadH_epsTwo ⟨u, v⟩ := by
  obtain ⟨c, rfl⟩ := hN
  unfold leadH_epsTwo
  refine ⟨rfl, ?_⟩
  apply cm2E_unit_congr
  show (-(v + 8 * c)) % 8 = (-v) % 8
  omega

lemma leadH_epsQ_periodic (q : ℕ) [Fact q.Prime] (u v N : ℤ) (hN : (q : ℤ) ∣ N) :
    leadH_epsQ q ⟨u + N, v⟩ = leadH_epsQ q ⟨u, v⟩ ∧
      leadH_epsQ q ⟨u, v + N⟩ = leadH_epsQ q ⟨u, v⟩ := by
  obtain ⟨c, rfl⟩ := hN
  unfold leadH_epsQ
  rw [(leadH_Lam_periodic _ (leadH_I_mul_self q) u v c).1,
    (leadH_Lam_periodic _ (leadH_I_mul_self q) u v c).2]
  exact ⟨rfl, rfl⟩

lemma leadH_epsPrime_periodic (q : ℕ) (u v N : ℤ) (hN : (8 * (q : ℤ)) ∣ N) :
    leadH_epsPrime q ⟨u + N, v⟩ = leadH_epsPrime q ⟨u, v⟩ ∧
      leadH_epsPrime q ⟨u, v + N⟩ = leadH_epsPrime q ⟨u, v⟩ := by
  have h8 : (8 : ℤ) ∣ N := (Dvd.intro _ rfl).trans hN
  have h4 : (4 : ℤ) ∣ N := (by norm_num : (4 : ℤ) ∣ 8).trans h8
  have hq : (q : ℤ) ∣ N := (Dvd.intro_left _ rfl).trans hN
  unfold leadH_epsPrime
  by_cases h : q.Prime
  · simp only [dif_pos h]
    by_cases hq2 : q = 2
    · simp only [if_pos hq2]
      exact leadH_epsTwo_periodic u v N h8
    · by_cases h1 : q % 4 = 1
      · simp only [if_neg hq2, if_pos h1]
        exact @leadH_epsQ_periodic q ⟨h⟩ u v N hq
      · simp only [if_neg hq2, if_neg h1]
        obtain ⟨a1, a2⟩ := leadH_epsNegOne_periodic u v N h4
        obtain ⟨b1, b2⟩ := @leadH_epsQ_periodic q ⟨h⟩ u v N hq
        exact ⟨by rw [a1, b1], by rw [a2, b2]⟩
  · simp only [dif_neg h]
    exact ⟨trivial, trivial⟩

lemma leadH_epsNat_periodic (n : ℕ) (u v N : ℤ) (hN : (8 * (n : ℤ)) ∣ N) :
    leadH_epsNat n ⟨u + N, v⟩ = leadH_epsNat n ⟨u, v⟩ ∧
      leadH_epsNat n ⟨u, v + N⟩ = leadH_epsNat n ⟨u, v⟩ := by
  have hq : ∀ q ∈ n.factorization.support, (8 * (q : ℤ)) ∣ N := by
    intro q hq
    rw [Nat.support_factorization] at hq
    exact (mul_dvd_mul_left 8
      (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hq))).trans hN
  unfold leadH_epsNat
  constructor
  · refine Finsupp.prod_congr fun q hqs ↦ ?_
    rw [(leadH_epsPrime_periodic q u v N (hq q hqs)).1]
  · refine Finsupp.prod_congr fun q hqs ↦ ?_
    rw [(leadH_epsPrime_periodic q u v N (hq q hqs)).2]

/-- The explicit character of `a` is periodic of period `8 * a`. -/
theorem leadH_eps_periodic (a u v k : ℤ) :
    leadH_eps a ⟨u + 8 * a * k, v⟩ = leadH_eps a ⟨u, v⟩ ∧
      leadH_eps a ⟨u, v + 8 * a * k⟩ = leadH_eps a ⟨u, v⟩ := by
  have h1 : (8 * (a.natAbs : ℤ)) ∣ 8 * a * k := by
    rw [mul_assoc]
    exact mul_dvd_mul_left 8 ((Int.natAbs_dvd.mpr dvd_rfl).mul_right k)
  have h4 : (4 : ℤ) ∣ 8 * a * k := ⟨2 * a * k, by ring⟩
  obtain ⟨a1, a2⟩ := leadH_epsNegOne_periodic u v _ h4
  obtain ⟨b1, b2⟩ := leadH_epsNat_periodic a.natAbs u v _ h1
  unfold leadH_eps
  exact ⟨by rw [a1, b1], by rw [a2, b2]⟩
end OMAAQR

namespace OMAStepA

open OMAAQR OMAACM2

/-- The four units of the Gaussian integers. -/
def IsU (u : GaussianInt) : Prop := u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩

lemma isU_mul {u v : GaussianInt} (hu : IsU u) (hv : IsU v) : IsU (u * v) := by
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
    unfold IsU <;> decide

lemma isU_star_mul {u : GaussianInt} (hu : IsU u) : star u * u = 1 := by
  rcases hu with rfl | rfl | rfl | rfl <;> decide

lemma isU_mul_star {u : GaussianInt} (hu : IsU u) : u * star u = 1 := by
  rcases hu with rfl | rfl | rfl | rfl <;> decide

lemma isU_norm {u : GaussianInt} (hu : IsU u) : u.norm = 1 := by
  rcases hu with rfl | rfl | rfl | rfl <;> decide

/-- The unit `u` such that `z = u * α` with `α.re % 4 = 1` and `α.im % 2 = 0` (zero if the norm of
`z` is even). -/
def unitPart (z : GaussianInt) : GaussianInt :=
  if z.re % 4 = 1 ∧ z.im % 2 = 0 then 1
  else if z.re % 4 = 3 ∧ z.im % 2 = 0 then -1
  else if z.im % 4 = 1 ∧ z.re % 2 = 0 then ⟨0, 1⟩
  else if z.im % 4 = 3 ∧ z.re % 2 = 0 then ⟨0, -1⟩
  else 0

lemma unitPart_even {z : GaussianInt} (h : (z.re + z.im) % 2 = 0) : unitPart z = 0 := by
  unfold unitPart
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma unitPart_unit_mul {u α : GaussianInt} (hu : IsU u) (h1 : α.re % 4 = 1)
    (h2 : α.im % 2 = 0) : unitPart (u * α) = u := by
  unfold unitPart
  rcases hu with rfl | rfl | rfl | rfl
  · rw [one_mul, if_pos ⟨h1, h2⟩]
  · rw [neg_one_mul, Zsqrtd.re_neg, Zsqrtd.im_neg, if_neg (by omega), if_pos (by omega)]
  · simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

lemma unitPart_odd {z : GaussianInt} (h : (z.re + z.im) % 2 = 1) :
    IsU (unitPart z) ∧ (star (unitPart z) * z).re % 4 = 1 ∧
      (star (unitPart z) * z).im % 2 = 0 := by
  unfold unitPart
  by_cases h1 : z.re % 4 = 1 ∧ z.im % 2 = 0
  · rw [if_pos h1, star_one, one_mul]
    exact ⟨Or.inl rfl, h1.1, h1.2⟩
  rw [if_neg h1]
  by_cases h2 : z.re % 4 = 3 ∧ z.im % 2 = 0
  · rw [if_pos h2, star_neg, star_one, neg_one_mul, Zsqrtd.re_neg, Zsqrtd.im_neg]
    exact ⟨Or.inr (Or.inl rfl), by omega, by omega⟩
  rw [if_neg h2]
  by_cases h3 : z.im % 4 = 1 ∧ z.re % 2 = 0
  · rw [if_pos h3]
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star]
    exact ⟨Or.inr (Or.inr (Or.inl rfl)), by omega, by omega⟩
  rw [if_neg h3]
  by_cases h4 : z.im % 4 = 3 ∧ z.re % 2 = 0
  · rw [if_pos h4]
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star]
    exact ⟨Or.inr (Or.inr (Or.inr rfl)), by omega, by omega⟩
  exfalso
  omega

lemma exists_unit_mul {z : GaussianInt} (h : (z.re + z.im) % 2 = 1) :
    ∃ u α : GaussianInt, IsU u ∧ α.re % 4 = 1 ∧ α.im % 2 = 0 ∧ z = u * α := by
  obtain ⟨hu, h1, h2⟩ := unitPart_odd h
  refine ⟨unitPart z, star (unitPart z) * z, hu, h1, h2, ?_⟩
  rw [← mul_assoc, isU_mul_star hu, one_mul]

lemma parity_mul_left {z w : GaussianInt} (h : (z.re + z.im) % 2 = 0) :
    ((z * w).re + (z * w).im) % 2 = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, z.re + z.im = 2 * t := ⟨(z.re + z.im) / 2, by omega⟩
  have e : (z * w).re + (z * w).im = 2 * (t * (w.re + w.im) - z.im * w.im) := by
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    linear_combination (w.re + w.im) * ht
  rw [e]
  exact Int.mul_emod_right 2 _

/-- The character on the Gaussian integers attached to `ε`: at `z = u * α` it is `u⁻¹ * ε α`. -/
def chiZ (ε : GaussianInt → GaussianInt) (z : GaussianInt) : GaussianInt :=
  star (unitPart z) * ε (star (unitPart z) * z)

lemma chiZ_even (ε : GaussianInt → GaussianInt) {z : GaussianInt}
    (h : (z.re + z.im) % 2 = 0) : chiZ ε z = 0 := by
  unfold chiZ
  rw [unitPart_even h, star_zero, zero_mul]

lemma chiZ_unit_mul (ε : GaussianInt → GaussianInt) {u α : GaussianInt} (hu : IsU u)
    (h1 : α.re % 4 = 1) (h2 : α.im % 2 = 0) : chiZ ε (u * α) = star u * ε α := by
  unfold chiZ
  rw [unitPart_unit_mul hu h1 h2, ← mul_assoc, isU_star_mul hu, one_mul]

lemma chiZ_one {a : ℤ} {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε) :
    chiZ ε 1 = 1 := by
  have h := chiZ_unit_mul ε (u := 1) (α := 1) (Or.inl rfl) (by decide) (by decide)
  rw [one_mul, star_one, one_mul, hε.one] at h
  exact h

lemma chiZ_mul {a : ℤ} {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε)
    (z w : GaussianInt) : chiZ ε (z * w) = chiZ ε z * chiZ ε w := by
  rcases Int.emod_two_eq_zero_or_one (z.re + z.im) with hz | hz
  · rw [chiZ_even ε hz, chiZ_even ε (parity_mul_left hz), zero_mul]
  rcases Int.emod_two_eq_zero_or_one (w.re + w.im) with hw | hw
  · rw [chiZ_even ε hw, mul_comm z w, chiZ_even ε (parity_mul_left hw), mul_zero]
  obtain ⟨u, α, hu, h1, h2, rfl⟩ := exists_unit_mul hz
  obtain ⟨v, β, hv, k1, k2, rfl⟩ := exists_unit_mul hw
  have hprod := cm2E_mod_mul h1 h2 k1 k2
  have e : u * α * (v * β) = (u * v) * (α * β) := by ring
  rw [e, chiZ_unit_mul ε (isU_mul hu hv) (by rw [Zsqrtd.re_mul]; exact hprod.1)
    (by rw [Zsqrtd.im_mul]; exact hprod.2), chiZ_unit_mul ε hu h1 h2, chiZ_unit_mul ε hv k1 k2,
    hε.mul α β h1 h2 k1 k2, star_mul']
  ring

/-- The character only depends on its argument modulo `m`, if `4 ∣ m` and `ε` has period `m`. -/
lemma chiZ_congr {ε : GaussianInt → GaussianInt} {m : ℕ} (h4 : 4 ∣ m)
    (hper : ∀ x y k : ℤ, ε ⟨x + m * k, y⟩ = ε ⟨x, y⟩ ∧ ε ⟨x, y + m * k⟩ = ε ⟨x, y⟩)
    {z z' : GaussianInt} (h : (m : GaussianInt) ∣ z - z') : chiZ ε z = chiZ ε z' := by
  obtain ⟨w, hw⟩ := h
  have hre : z.re = z'.re + (m : ℤ) * w.re := by
    have h1 := congrArg Zsqrtd.re hw
    simp only [Zsqrtd.re_sub, Zsqrtd.re_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast] at h1
    linarith
  have him : z.im = z'.im + (m : ℤ) * w.im := by
    have h1 := congrArg Zsqrtd.im hw
    simp only [Zsqrtd.im_sub, Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast] at h1
    linarith
  have key : ∀ x y s t : ℤ, ε ⟨x + (m : ℤ) * s, y + (m : ℤ) * t⟩ = ε ⟨x, y⟩ := fun x y s t ↦ by
    rw [(hper _ _ s).1, (hper _ _ t).2]
  obtain ⟨c, hc⟩ := h4
  have hmc : (m : ℤ) = 4 * (c : ℤ) := by exact_mod_cast hc
  have hu : unitPart z = unitPart z' := by
    unfold unitPart
    have e1 : z.re % 4 = z'.re % 4 := by
      rw [hre, hmc, mul_assoc]
      omega
    have e2 : z.im % 4 = z'.im % 4 := by
      rw [him, hmc, mul_assoc]
      omega
    have e3 : z.re % 2 = z'.re % 2 := by omega
    have e4 : z.im % 2 = z'.im % 2 := by omega
    rw [e1, e2, e3, e4]
  unfold chiZ
  rw [hu]
  congr 1
  generalize star (unitPart z') = v
  have hz : v * z = ⟨(v * z').re + (m : ℤ) * (v * w).re, (v * z').im + (m : ℤ) * (v * w).im⟩ := by
    rw [Zsqrtd.ext_iff]
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    constructor
    · rw [hre, him]
      ring
    · rw [hre, him]
      ring
  rw [hz, key]

/- ### Values of the explicit character at the rational integers and its zeros -/

lemma epsNegOne_intCast (n : ℤ) : leadH_epsNegOne (n : GaussianInt) = 1 := by
  unfold leadH_epsNegOne
  rw [Zsqrtd.im_intCast]
  rfl

lemma epsTwo_intCast (n : ℤ) : leadH_epsTwo (n : GaussianInt) = 1 := by
  unfold leadH_epsTwo
  rw [Zsqrtd.im_intCast, neg_zero]
  rfl

lemma epsQ_intCast (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) {n : ℤ} (hn : ¬ (q : ℤ) ∣ n) :
    leadH_epsQ q (n : GaussianInt) = 1 := by
  unfold leadH_epsQ
  rw [leadH_Lam_intCast _ (leadH_I_mul_self q) hq2 hn, leadH_lift_one]

lemma epsPrime_intCast (q : ℕ) {n : ℤ} (hn : q.Prime → q ≠ 2 → ¬ (q : ℤ) ∣ n) :
    leadH_epsPrime q (n : GaussianInt) = 1 := by
  unfold leadH_epsPrime
  by_cases h : q.Prime
  · rw [dif_pos h]
    by_cases hq2 : q = 2
    · rw [if_pos hq2]
      exact epsTwo_intCast n
    · rw [if_neg hq2]
      have h1 := @epsQ_intCast q ⟨h⟩ hq2 n (hn h hq2)
      by_cases h4 : q % 4 = 1
      · rw [if_pos h4]
        exact h1
      · rw [if_neg h4, h1, epsNegOne_intCast, one_mul]
  · rw [dif_neg h]

/-- The explicit character of `a` is `1` at the rational integers prime to the odd part of `a`. -/
lemma eps_intCast (a : ℤ) {n : ℤ}
    (hn : ∀ q : ℕ, q.Prime → q ≠ 2 → (q : ℤ) ∣ a → ¬ (q : ℤ) ∣ n) :
    leadH_eps a (n : GaussianInt) = 1 := by
  unfold leadH_eps leadH_epsNat
  have h1 : (if a < 0 then leadH_epsNegOne (n : GaussianInt) else 1) = 1 := by
    split_ifs
    · exact epsNegOne_intCast n
    · rfl
  rw [h1, one_mul]
  refine Finset.prod_eq_one fun q hq ↦ ?_
  rw [Nat.support_factorization] at hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqa : (q : ℤ) ∣ a := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hq)
  show leadH_epsPrime q (n : GaussianInt) ^ (a.natAbs.factorization q) = 1
  rw [epsPrime_intCast q (fun _ hq2 ↦ hn q hqp hq2 hqa), one_pow]

lemma epsQ_ne_zero (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) {α : GaussianInt}
    (h : leadH_epsQ q α ≠ 0) : ¬ (q : ℤ) ∣ α.norm := by
  intro hd
  apply h
  unfold leadH_epsQ
  rw [leadH_Lam_eq_zero _ (leadH_I_mul_self q) hq2 hd, leadH_lift_zero (leadH_I_mul_self q)]

/-- The explicit character of `a` vanishes at the Gaussian integers whose norm is divisible by
an odd prime factor of `a`. -/
lemma eps_ne_zero {a : ℤ} (ha : a ≠ 0) {α : GaussianInt} (h : leadH_eps a α ≠ 0) (q : ℕ)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqa : (q : ℤ) ∣ a) : ¬ (q : ℤ) ∣ α.norm := by
  unfold leadH_eps leadH_epsNat at h
  have h1 := right_ne_zero_of_mul h
  rw [Finsupp.prod, Finset.prod_ne_zero_iff] at h1
  have hmem : q ∈ a.natAbs.factorization.support := by
    rw [Nat.support_factorization, Nat.mem_primeFactors]
    exact ⟨hq, Int.natCast_dvd.mp hqa, Int.natAbs_ne_zero.mpr ha⟩
  have h3 : leadH_epsPrime q α ≠ 0 := fun h0 ↦ h1 q hmem (by
    rw [h0, zero_pow (Finsupp.mem_support_iff.mp hmem)])
  unfold leadH_epsPrime at h3
  rw [dif_pos hq, if_neg hq2] at h3
  have h4 : @leadH_epsQ q ⟨hq⟩ α ≠ 0 := by
    by_cases h41 : q % 4 = 1
    · rwa [if_pos h41] at h3
    · rw [if_neg h41] at h3
      exact right_ne_zero_of_mul h3
  exact @epsQ_ne_zero q ⟨hq⟩ hq2 α h4

/- ### The character modulo `m` -/

/-- A Gaussian integer whose norm is prime to `m` is a unit modulo `m`. -/
lemma isUnit_mk {m : ℕ} {z : GaussianInt} (h : IsCoprime z.norm (m : ℤ)) :
    IsUnit (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) z) := by
  obtain ⟨s, t, hst⟩ := h
  refine IsUnit.of_mul_eq_one
    (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
      ((s : GaussianInt) * star z)) ?_
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} :
    Set GaussianInt))), Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨-(t : GaussianInt), ?_⟩
  have hn : z * star z = ((z.norm : ℤ) : GaussianInt) := (Zsqrtd.norm_eq_mul_conj z).symm
  have hst' : (s : GaussianInt) * ((z.norm : ℤ) : GaussianInt) +
      (t : GaussianInt) * (m : GaussianInt) = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → GaussianInt) hst
  linear_combination (s : GaussianInt) * hn + hst'

/-- A rational integer that is a unit modulo `m` is prime to `m`. -/
lemma not_dvd_of_isUnit_mk {m : ℕ} {k : ℤ}
    (h : IsUnit (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
      (k : GaussianInt))) (d : ℤ) (hdm : d ∣ (m : ℤ)) (hdk : d ∣ k) : IsUnit d := by
  obtain ⟨b, hb⟩ := h.exists_right_inv
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} :
    Set GaussianInt))), Ideal.Quotient.eq, Ideal.mem_span_singleton] at hb
  obtain ⟨c, hc⟩ := hb
  have h1 := congrArg Zsqrtd.re hc
  simp only [Zsqrtd.re_sub, Zsqrtd.re_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast,
    Zsqrtd.re_intCast, Zsqrtd.im_intCast, Zsqrtd.re_one] at h1
  obtain ⟨d1, rfl⟩ := hdk
  obtain ⟨d2, hd2⟩ := hdm
  rw [hd2] at h1
  exact isUnit_of_dvd_one ⟨d1 * w.re - d2 * c.re, by linarith⟩

/-- The character as a function on the quotient ring. -/
noncomputable def chiFun (ε : GaussianInt → GaussianInt) (m : ℕ)
    (x : GaussianInt ⧸ Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) : ℂ :=
  GaussianInt.toComplex (chiZ ε (Quotient.out x))

lemma chiFun_mk {ε : GaussianInt → GaussianInt} {m : ℕ} (h4 : 4 ∣ m)
    (hper : ∀ x y k : ℤ, ε ⟨x + m * k, y⟩ = ε ⟨x, y⟩ ∧ ε ⟨x, y + m * k⟩ = ε ⟨x, y⟩)
    (z : GaussianInt) :
    chiFun ε m (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) z) =
      GaussianInt.toComplex (chiZ ε z) := by
  unfold chiFun
  congr 1
  apply chiZ_congr h4 hper
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, Ideal.Quotient.mk_out]

/-- The character modulo `m`. -/
noncomputable def chi {a : ℤ} {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε) {m : ℕ}
    (h4 : 4 ∣ m)
    (hper : ∀ x y k : ℤ, ε ⟨x + m * k, y⟩ = ε ⟨x, y⟩ ∧ ε ⟨x, y + m * k⟩ = ε ⟨x, y⟩)
    (hnon : ∀ z : GaussianInt, chiZ ε z ≠ 0 →
      IsUnit (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) z)) :
    MulChar (GaussianInt ⧸ Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) ℂ where
  toFun := chiFun ε m
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))),
      chiFun_mk h4 hper, chiZ_one hε, map_one]
  map_mul' x y := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, chiFun_mk h4 hper, chiFun_mk h4 hper, chiFun_mk h4 hper, chiZ_mul hε,
      map_mul]
  map_nonunit' x hx := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    show chiFun ε m _ = 0
    rw [chiFun_mk h4 hper]
    by_contra h0
    exact hx (hnon z (fun h ↦ h0 (by rw [h, map_zero])))

lemma chi_apply {a : ℤ} {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε) {m : ℕ}
    (h4 : 4 ∣ m)
    (hper : ∀ x y k : ℤ, ε ⟨x + m * k, y⟩ = ε ⟨x, y⟩ ∧ ε ⟨x, y + m * k⟩ = ε ⟨x, y⟩)
    (hnon : ∀ z : GaussianInt, chiZ ε z ≠ 0 →
      IsUnit (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) z))
    (z : GaussianInt) :
    chi hε h4 hper hnon
        (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) z) =
      GaussianInt.toComplex (chiZ ε z) :=
  chiFun_mk h4 hper z

/- ### The norm sums -/

/-- The sum over the Gaussian integers of norm `n` of `χ(z) * z` is four times the sum over the
index set of the twists. -/
lemma tsum_chiZ (ε : GaussianInt → GaussianInt) (n : ℕ) :
    (∑' z : GaussianInt, if z.norm = (n : ℤ) then
        GaussianInt.toComplex (chiZ ε z) * GaussianInt.toComplex z else 0) =
      4 * GaussianInt.toComplex (leadH_Sum (leadH_psi ε) n) := by
  classical
  obtain ⟨U, hU⟩ : ∃ U : Finset GaussianInt, U = {1, -1, ⟨0, 1⟩, ⟨0, -1⟩} := ⟨_, rfl⟩
  have hUmem : ∀ u, u ∈ U ↔ IsU u := by
    intro u
    rw [hU]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rfl
  have hcard : U.card = 4 := by
    rw [hU]
    decide
  have hsupp : ∀ z ∉ (U ×ˢ cm2E_Set n).image (fun p : GaussianInt × GaussianInt ↦ p.1 * p.2),
      (if z.norm = (n : ℤ) then
        GaussianInt.toComplex (chiZ ε z) * GaussianInt.toComplex z else 0) = 0 := by
    intro z hz
    by_cases hn : z.norm = (n : ℤ)
    · rw [if_pos hn]
      rcases Int.emod_two_eq_zero_or_one (z.re + z.im) with hp | hp
      · rw [chiZ_even ε hp, map_zero, zero_mul]
      · exfalso
        obtain ⟨u, α, hu, h1, h2, rfl⟩ := exists_unit_mul hp
        apply hz
        rw [Finset.mem_image]
        refine ⟨(u, α), Finset.mem_product.mpr ⟨(hUmem u).mpr hu,
          cm2E_mem_set.mpr ⟨?_, h1, h2⟩⟩, rfl⟩
        rw [Zsqrtd.norm_mul, isU_norm hu, one_mul] at hn
        exact hn
    · rw [if_neg hn]
  have hinj : Set.InjOn (fun p : GaussianInt × GaussianInt ↦ p.1 * p.2)
      ((U ×ˢ cm2E_Set n : Finset (GaussianInt × GaussianInt)) :
        Set (GaussianInt × GaussianInt)) := by
    rintro ⟨u, α⟩ hp ⟨u', α'⟩ hp' he
    rw [Finset.mem_coe, Finset.mem_product] at hp hp'
    have hα := cm2E_mem_set.mp hp.2
    have hα' := cm2E_mem_set.mp hp'.2
    have hu := (hUmem u).mp hp.1
    have hu' := (hUmem u').mp hp'.1
    have he' : u * α = u' * α' := he
    have e1 : u = u' := by
      rw [← unitPart_unit_mul hu hα.2.1 hα.2.2, he', unitPart_unit_mul hu' hα'.2.1 hα'.2.2]
    subst e1
    have hu0 : u ≠ 0 := by
      rintro rfl
      have h0 := isU_norm hu
      rw [Zsqrtd.norm_zero] at h0
      exact zero_ne_one h0
    exact Prod.ext rfl (mul_left_cancel₀ hu0 he')
  have hinner : ∀ u ∈ U, ∑ α ∈ cm2E_Set n, (if (u * α).norm = (n : ℤ) then
      GaussianInt.toComplex (chiZ ε (u * α)) * GaussianInt.toComplex (u * α) else 0) =
      GaussianInt.toComplex (leadH_Sum (leadH_psi ε) n) := by
    intro u hu
    have hu' := (hUmem u).mp hu
    unfold leadH_Sum
    rw [map_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hα' := cm2E_mem_set.mp hα
    rw [if_pos (by rw [Zsqrtd.norm_mul, isU_norm hu', one_mul]; exact hα'.1),
      chiZ_unit_mul ε hu' hα'.2.1 hα'.2.2, ← map_mul]
    congr 1
    unfold leadH_psi
    linear_combination (ε α * α) * isU_star_mul hu'
  rw [tsum_eq_sum hsupp, Finset.sum_image hinj, Finset.sum_product]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, hcard, nsmul_eq_mul]
  norm_num

/-- The normalised norm sums are the coefficients attached to `ε`. -/
lemma tsum_div_four {a : ℤ} {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε) (n : ℕ) :
    (∑' z : GaussianInt, if z.norm = (n : ℤ) then
        GaussianInt.toComplex (chiZ ε z) * GaussianInt.toComplex z else 0) / 4 =
      ((leadH_coeff ε n : ℤ) : ℂ) := by
  rw [tsum_chiZ ε n, mul_div_cancel_left₀ _ (by norm_num : (4 : ℂ) ≠ 0),
    GaussianInt.toComplex_def, leadH_sum_im (leadH_isTwist hε)]
  unfold leadH_coeff
  simp

/- ### The point counts without the L-function -/

/-- The number of points of `y² = x³ - 4 x` modulo a prime `p = A² + B²` with `A ≡ 1 (mod 4)` and
`B` even is `p + 1 - 2 A`: it is `p + 1 - 2 A'` with `A'² + B'² = p` (Jacobsthal), the count
modulo `8` gives `A' ≡ 1 (mod 4)`, and the decomposition of `p` is unique in the index set. -/
theorem card_W4 (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) {A B : ℤ} (hA : A % 4 = 1)
    (hB : B % 2 = 0) (hAB : A ^ 2 + B ^ 2 = p) :
    (p : ℤ) + 1 - (Nat.card (W4.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = 2 * A := by
  have hp2 : p ≠ 2 := by omega
  have hprime : p.Prime := Fact.out
  obtain ⟨A', B', hAB', hN⟩ :=
    (OMAACM8.cm8CntA_card_point_gen p hp2 4 (OMAACM8.cm8CntA_four_ne_zero p hp2)).2 hp
  have hN' : (Nat.card (OMAACM.W4.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      p + 1 - 2 * A' := hN
  have h8 := OMAACM.card_point_mod_eight p hp
  rw [hN'] at h8
  have hA4 : A' % 4 = 1 := by omega
  have hB2 : B' % 2 = 0 := by
    have hA2 : A' % 2 = 1 := by omega
    have hsq : (A' ^ 2 + B' ^ 2) % 2 = 1 := by
      rw [hAB']
      omega
    rcases Int.emod_two_eq_zero_or_one B' with hB' | hB'
    · exact hB'
    · exfalso
      have e1 : A' ^ 2 % 2 = 1 := by
        rw [pow_two, Int.mul_emod, hA2]
        norm_num
      have e2 : B' ^ 2 % 2 = 1 := by
        rw [pow_two, Int.mul_emod, hB']
        norm_num
      omega
  have hw : (⟨A, B⟩ : GaussianInt) ∈ cm2E_Set p := leadH_mk_mem hA hB hAB
  have hw' : (⟨A', B'⟩ : GaussianInt) ∈ cm2E_Set p := leadH_mk_mem hA4 hB2 hAB'
  have hset := cm2E_set_succ hprime hw 0
  rw [zero_add, pow_one, pow_one, pow_zero, cm2E_set_one, Finset.image_singleton, mul_one] at hset
  rw [hset, Finset.mem_insert, Finset.mem_singleton] at hw'
  have hAA : A' = A := by
    rcases hw' with h | h
    · exact congrArg Zsqrtd.re h
    · have h1 := congrArg Zsqrtd.re h
      rwa [Zsqrtd.re_star] at h1
  show (p : ℤ) + 1 - (Nat.card (OMAACM.W4.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
    2 * A
  rw [hN', hAA]
  ring

/-- The trace of Frobenius of `y² = x³ + a x` modulo a prime `p = A² + B²` (with `A ≡ 1 (mod 4)`
and `B` even) not dividing `a`, in terms of the unit `x + y i` such that
`(x + y i) * a ^ ((p - 1) / 4) ≡ 1` modulo `A + B i`: it is twice the real part of
`(x + y i) * (A + B i)`. -/
theorem trace_eq (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (a : ℤ)
    (ha : (a : ZMod p) ≠ 0) (A B : ℤ) (hA : A % 4 = 1) (hB : B % 2 = 0)
    (hAB : A ^ 2 + B ^ 2 = p) (x y : ℤ) (hxy : x ^ 2 + y ^ 2 = 1)
    (hres : ((x * A + y * B : ℤ) : ZMod p) * (a : ZMod p) ^ ((p - 1) / 4) = (A : ZMod p)) :
    (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = 2 * (x * A - y * B) := by
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := cm2K_two_ne_zero p hp
  have hp5 : 5 ≤ p := cm2K_five_le p hp
  have hd : (((-a : ℤ) : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_neg]
    exact neg_ne_zero.mpr ha
  obtain ⟨A', B', hAB', hN⟩ := (OMAACM8.cm8CntA_card_point_gen p hp2 (-a) hd).2 hp
  rw [neg_neg] at hN
  have ht := cm2C_trace_eq p hp (-a) hd
  rw [neg_neg, Int.cast_neg, neg_neg] at ht
  have e1 : (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = 2 * A' := by
    rw [hN]
    ring
  rw [e1] at ht ⊢
  have ht4 := cm2C_trace_W4 p hp
  rw [card_W4 p hp hA hB hAB, OMAACM8.cm8CntA_neg_four_pow p hp, mul_one] at ht4
  rw [← ht4] at ht
  push_cast at ht hres
  have hswap : B ^ 2 + A ^ 2 = (p : ℤ) := by
    rw [← hAB]
    ring
  have hA0 : (A : ZMod p) ≠ 0 := cm2K_intCast_ne_zero hp5 hswap (by omega)
  have hABp : (A : ZMod p) ^ 2 + (B : ZMod p) ^ 2 = 0 := cm2K_sq_add_sq_eq_zero hAB
  have hE0 : (x : ZMod p) * (A : ZMod p) + (y : ZMod p) * (B : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hres
    exact hA0 hres.symm
  have hxyp : (x : ZMod p) ^ 2 + (y : ZMod p) ^ 2 = 1 := by
    have := congrArg (fun z : ℤ ↦ (z : ZMod p)) hxy
    push_cast at this
    exact this
  have key : (A' : ZMod p) = ((x * A - y * B : ℤ) : ZMod p) := by
    push_cast
    apply mul_left_cancel₀ (mul_ne_zero h2 hE0)
    linear_combination ((x : ZMod p) * (A : ZMod p) + (y : ZMod p) * (B : ZMod p)) * ht +
      2 * (A : ZMod p) * hres - 2 * (A : ZMod p) ^ 2 * hxyp + 2 * (y : ZMod p) ^ 2 * hABp
  have hsq : (x * A - y * B) ^ 2 + (x * B + y * A) ^ 2 = (p : ℤ) := by
    rw [← hAB]
    linear_combination (A ^ 2 + B ^ 2) * hxy
  rw [cm2K_eq_of_intCast_eq hp5 hAB' hsq key]

/-- The coefficient at an odd prime not dividing `a` is the trace of Frobenius. -/
lemma coeff_prime {a : ℤ} {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε)
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hpa : ¬ (p : ℤ) ∣ a) :
    (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = leadH_coeff ε p := by
  have hp : p.Prime := Fact.out
  have ha : (a : ZMod p) ≠ 0 := fun h0 ↦ hpa ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0)
  rcases OMAACM8.cm8CntA_mod_four p hp2 with h1 | h3
  · obtain ⟨A, B, hA, hB, hAB⟩ := leadH_exists_sq_add_sq hp h1
    obtain ⟨hu, hres⟩ := (hε.split p hp h1 A B hA hB hAB).2 hpa
    have hxy : (ε ⟨A, B⟩).re ^ 2 + (ε ⟨A, B⟩).im ^ 2 = 1 := by
      have h := congrArg Zsqrtd.re hu
      simp only [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_one] at h
      linarith
    rw [leadH_coeff_prime_one hε hp hA hB hAB]
    exact trace_eq p h1 a ha A B hA hB hAB _ _ hxy hres
  · have hd : (((-a : ℤ) : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_neg]
      exact neg_ne_zero.mpr ha
    have hN := (OMAACM8.cm8CntA_card_point_gen p hp2 (-a) hd).1 h3
    rw [neg_neg] at hN
    rw [hN, leadH_coeff_eq_zero ε (by omega)]
    ring

/- ### The theorem -/

/-- **Modularity of `y² = x³ + A x` in coefficient form**, given the theta theorem for the
Gaussian Hecke characters: the cusp form attached to the character modulo `8 * |A|` built from
the quartic Hecke character of `A` has the multiplicative coefficients, the Hecke recursions at
the prime powers, and its coefficient at a prime of good reduction is the trace of Frobenius. -/
theorem main_of_theta
    (theta : ∀ (m : ℕ), 0 < m → 4 ∣ m →
      ∀ χ : MulChar (GaussianInt ⧸ Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) ℂ,
      (∀ u : GaussianIntˣ, χ (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} :
        Set GaussianInt)) u.val) * GaussianInt.toComplex u.val = 1) →
      (∀ k : ℤ, IsUnit (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
          (k : GaussianInt)) →
        χ (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
          (k : GaussianInt)) = if k % 4 = 1 then 1 else -1) →
      ∃ N : ℕ, 0 < N ∧ (∀ p : ℕ, p.Prime → (p ∣ N ↔ p ∣ m)) ∧
        ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
          ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n =
            (∑' z : GaussianInt, if z.norm = (n : ℤ) then
              χ (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) z) *
                GaussianInt.toComplex z else 0) / 4) :
    LaplaceCMModel.H2 := by
  intro A hA
  have hε : leadH_Good A (leadH_eps A) := leadH_good_eps A hA
  have hnat : 0 < A.natAbs := Int.natAbs_pos.mpr hA
  have h4 : 4 ∣ 8 * A.natAbs := ⟨2 * A.natAbs, by ring⟩
  have hper : ∀ x y k : ℤ,
      leadH_eps A ⟨x + ((8 * A.natAbs : ℕ) : ℤ) * k, y⟩ = leadH_eps A ⟨x, y⟩ ∧
      leadH_eps A ⟨x, y + ((8 * A.natAbs : ℕ) : ℤ) * k⟩ = leadH_eps A ⟨x, y⟩ := by
    intro x y k
    obtain ⟨s, hs⟩ : ∃ s : ℤ, ((8 * A.natAbs : ℕ) : ℤ) * k = 8 * A * s := by
      rcases le_total 0 A with h | h
      · refine ⟨k, ?_⟩
        rw [Nat.cast_mul, Int.natCast_natAbs, abs_of_nonneg h]
        norm_num
      · refine ⟨-k, ?_⟩
        rw [Nat.cast_mul, Int.natCast_natAbs, abs_of_nonpos h]
        push_cast
        ring
    rw [hs]
    exact leadH_eps_periodic A x y s
  -- a Gaussian integer at which the character does not vanish is a unit modulo `8 * |A|`
  have hnon : ∀ z : GaussianInt, chiZ (leadH_eps A) z ≠ 0 →
      IsUnit (Ideal.Quotient.mk
        (Ideal.span ({((8 * A.natAbs : ℕ) : GaussianInt)} : Set GaussianInt)) z) := by
    intro z hz
    rcases Int.emod_two_eq_zero_or_one (z.re + z.im) with hp | hp
    · exact absurd (chiZ_even _ hp) hz
    obtain ⟨u, α, hu, h1, h2, rfl⟩ := exists_unit_mul hp
    rw [chiZ_unit_mul _ hu h1 h2] at hz
    have hα : leadH_eps A α ≠ 0 := right_ne_zero_of_mul hz
    apply isUnit_mk
    rw [Zsqrtd.norm_mul, isU_norm hu, one_mul]
    have hodd : α.norm % 4 = 1 := by
      rw [Zsqrtd.norm_def]
      exact cm2E_mod_norm h1 h2
    have hcop : Nat.Coprime (8 * A.natAbs) α.norm.natAbs := by
      refine Nat.coprime_of_dvd fun p hp hpm hpn ↦ ?_
      have hpn' : (p : ℤ) ∣ α.norm := Int.natCast_dvd.mpr hpn
      by_cases hp2 : p = 2
      · subst hp2
        obtain ⟨c, hc⟩ := hpn'
        push_cast at hc
        omega
      · rcases (Nat.Prime.dvd_mul hp).mp hpm with h8 | ha
        · have h8' : p ∣ 2 ^ 3 := by
            norm_num
            exact h8
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h8'))
        · exact eps_ne_zero hA hα p hp hp2 (Int.natCast_dvd.mpr ha) hpn'
    have h3 := Nat.Coprime.isCoprime hcop.symm
    rw [Int.natCast_natAbs] at h3
    rcases abs_choice α.norm with h | h
    · rwa [h] at h3
    · rw [h] at h3
      exact (IsCoprime.neg_left_iff _ _).mp h3
  have hchi : ∀ z : GaussianInt, chi hε h4 hper hnon (Ideal.Quotient.mk
      (Ideal.span ({((8 * A.natAbs : ℕ) : GaussianInt)} : Set GaussianInt)) z) =
      GaussianInt.toComplex (chiZ (leadH_eps A) z) := chi_apply hε h4 hper hnon
  -- the units
  have hunits : ∀ u : GaussianIntˣ, chi hε h4 hper hnon (Ideal.Quotient.mk
      (Ideal.span ({((8 * A.natAbs : ℕ) : GaussianInt)} : Set GaussianInt)) u.val) *
      GaussianInt.toComplex u.val = 1 := by
    intro u
    have hu : IsU u.val := cm2E_unit_cases u.isUnit
    have h1 := chiZ_unit_mul (leadH_eps A) (u := u.val) (α := 1) hu (by decide) (by decide)
    rw [mul_one, hε.one, mul_one] at h1
    rw [hchi, h1, ← map_mul, isU_star_mul hu, map_one]
  -- the rational integers
  have hints : ∀ k : ℤ, IsUnit (Ideal.Quotient.mk
      (Ideal.span ({((8 * A.natAbs : ℕ) : GaussianInt)} : Set GaussianInt)) (k : GaussianInt)) →
      chi hε h4 hper hnon (Ideal.Quotient.mk
        (Ideal.span ({((8 * A.natAbs : ℕ) : GaussianInt)} : Set GaussianInt)) (k : GaussianInt)) =
        if k % 4 = 1 then 1 else -1 := by
    intro k hk
    have hcop := not_dvd_of_isUnit_mk hk
    have hk2 : k % 2 = 1 := by
      by_contra h
      have h2 : (2 : ℤ) ∣ k := by omega
      have h3 := hcop 2 ⟨4 * (A.natAbs : ℤ), by push_cast; ring⟩ h2
      exact absurd h3 (by decide)
    have hq : ∀ n : ℤ, (n = k ∨ n = -k) → ∀ q : ℕ, q.Prime → q ≠ 2 → (q : ℤ) ∣ A →
        ¬ (q : ℤ) ∣ n := by
      intro n hn q hq _ hqa hqn
      have hqk : (q : ℤ) ∣ k := by
        rcases hn with rfl | rfl
        · exact hqn
        · exact (dvd_neg).mp hqn
      have hqm : (q : ℤ) ∣ ((8 * A.natAbs : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Int.natCast_natAbs]
        exact Dvd.dvd.mul_left ((dvd_abs _ _).mpr hqa) _
      have h3 := hcop q hqm hqk
      rw [Int.isUnit_iff] at h3
      have hq1 := hq.one_lt
      omega
    rw [hchi]
    by_cases hk4 : k % 4 = 1
    · rw [if_pos hk4]
      have h1 := chiZ_unit_mul (leadH_eps A) (u := 1) (α := (k : GaussianInt)) (Or.inl rfl)
        (by rw [Zsqrtd.re_intCast]; exact hk4) (by rw [Zsqrtd.im_intCast]; rfl)
      rw [one_mul, star_one, one_mul, eps_intCast A (hq k (Or.inl rfl))] at h1
      rw [h1, map_one]
    · rw [if_neg hk4]
      have h1 := chiZ_unit_mul (leadH_eps A) (u := -1) (α := ((-k : ℤ) : GaussianInt))
        (Or.inr (Or.inl rfl)) (by rw [Zsqrtd.re_intCast]; omega)
        (by rw [Zsqrtd.im_intCast]; rfl)
      rw [eps_intCast A (hq (-k) (Or.inr rfl))] at h1
      have e : (-1 : GaussianInt) * ((-k : ℤ) : GaussianInt) = (k : GaussianInt) := by
        push_cast
        ring
      rw [e] at h1
      rw [h1, star_neg, star_one, mul_one, map_neg, map_one]
  -- the cusp form
  obtain ⟨N, hN, hNm, f, hf⟩ := theta (8 * A.natAbs) (by omega) h4 (chi hε h4 hper hnon)
    hunits hints
  have ha : ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n =
      ((leadH_coeff (leadH_eps A) n : ℤ) : ℂ) := by
    intro n
    rw [hf n, ← tsum_div_four hε n]
    congr 2
    funext z
    rw [hchi]
  -- the primes dividing the level
  have hdvd : ∀ p : ℕ, p.Prime → (p ∣ N ↔ p = 2 ∨ (p : ℤ) ∣ A) := by
    intro p hp
    rw [hNm p hp]
    constructor
    · intro h
      rcases (Nat.Prime.dvd_mul hp).mp h with h8 | ha
      · left
        have h8' : p ∣ 2 ^ 3 := by
          norm_num
          exact h8
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h8')
      · right
        exact Int.natCast_dvd.mpr ha
    · rintro (rfl | h)
      · exact Dvd.dvd.mul_right (by norm_num) _
      · exact Dvd.dvd.mul_left (Int.natCast_dvd.mp h) _
  refine ⟨⟨0, 0, 0, A, 0⟩, ⟨1, one_smul _ _⟩, N, hN, f, ?_⟩
  intro a
  have ha' : ∀ n : ℕ, a n = ((leadH_coeff (leadH_eps A) n : ℤ) : ℂ) := ha
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [ha', leadH_coeff_one hε, Int.cast_one]
  · intro m n hmn
    rw [ha', ha', ha', leadH_coeff_mul hε hmn, Int.cast_mul]
  · intro p r hp hpN
    have hp2 : p ≠ 2 := fun h ↦ hpN ((hdvd p hp).mpr (Or.inl h))
    have hpa : ¬ (p : ℤ) ∣ A := fun h ↦ hpN ((hdvd p hp).mpr (Or.inr h))
    rw [ha', ha', ha', ha', leadH_coeff_prime_pow hε hp hp2 hpa r]
    push_cast
    ring
  · intro p r hp hpN
    by_cases hp2 : p = 2
    · subst hp2
      rw [ha', ha' (2 ^ (r + 1)), leadH_coeff_two_pow, leadH_coeff_two_pow, Int.cast_zero,
        mul_zero]
    · have hpa : (p : ℤ) ∣ A := ((hdvd p hp).mp hpN).resolve_left hp2
      rw [ha', ha' (p ^ (r + 1)), leadH_coeff_prime_pow_of_dvd hε hp hp2 hpa (r + 1),
        leadH_coeff_prime_pow_of_dvd hε hp hp2 hpa r, Int.cast_zero, mul_zero]
  · intro p hp _ hpN
    have : Fact p.Prime := ⟨hp⟩
    have hp2 : p ≠ 2 := fun h ↦ hpN ((hdvd p hp).mpr (Or.inl h))
    have hpa : ¬ (p : ℤ) ∣ A := fun h ↦ hpN ((hdvd p hp).mpr (Or.inr h))
    rw [ha', Nat.card_zmod, coeff_prime hε p hp2 hpa]

end OMAStepA

/- Part 2: the theta series is a cusp form. -/

namespace OMAStep

open Complex Real

/- ## Stage 1: inversion formula with characteristic, from the Jacobi theta function -/

/-- The series of the Gaussians shifted by `a`. -/
lemma hasSum_P0 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun n : ℤ => cexp (π * I * ((n : ℂ) + a) ^ 2 * w))
      (cexp (π * I * a ^ 2 * w) * jacobiTheta₂ (a * w) w) := by
  have h := (hasSum_jacobiTheta₂_term (a * w) hw).mul_left (cexp (π * I * a ^ 2 * w))
  refine h.congr_fun fun n => ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  ring

/-- The series of the Gaussians shifted by `a`, with a linear factor. -/
lemma hasSum_P1 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun n : ℤ => ((n : ℂ) + a) * cexp (π * I * ((n : ℂ) + a) ^ 2 * w))
      (cexp (π * I * a ^ 2 * w) *
        (jacobiTheta₂' (a * w) w / (2 * π * I) + a * jacobiTheta₂ (a * w) w)) := by
  have h1 := (hasSum_jacobiTheta₂'_term (a * w) hw).div_const (2 * π * I)
  have h0 := (hasSum_jacobiTheta₂_term (a * w) hw).mul_left a
  have h := (h1.add h0).mul_left (cexp (π * I * a ^ 2 * w))
  refine h.congr_fun fun n => ?_
  have hpi : (2 * (π : ℂ) * I) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [jacobiTheta₂'_term, jacobiTheta₂_term]
  have e : cexp (π * I * ((n : ℂ) + a) ^ 2 * w) =
      cexp (π * I * a ^ 2 * w) * cexp (2 * π * I * n * (a * w) + π * I * n ^ 2 * w) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [e]
  field_simp

/-- The dual series. -/
lemma hasSum_Q0 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun k : ℤ => cexp (2 * π * I * k * a + π * I * (k : ℂ) ^ 2 * w))
      (jacobiTheta₂ a w) :=
  hasSum_jacobiTheta₂_term a hw

/-- The dual series with a linear factor. -/
lemma hasSum_Q1 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun k : ℤ => (k : ℂ) * cexp (2 * π * I * k * a + π * I * (k : ℂ) ^ 2 * w))
      (jacobiTheta₂' a w / (2 * π * I)) := by
  have h1 := (hasSum_jacobiTheta₂'_term a hw).div_const (2 * π * I)
  refine h1.congr_fun fun k => ?_
  have hpi : (2 * (π : ℂ) * I) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [jacobiTheta₂'_term, jacobiTheta₂_term]
  field_simp

lemma ne_zero_of_im_pos {w : ℂ} (hw : 0 < w.im) : w ≠ 0 := by
  rintro rfl
  simp at hw

lemma im_neg_one_div_pos {w : ℂ} (hw : 0 < w.im) : 0 < (-1 / w).im := by
  rw [div_eq_mul_inv, neg_one_mul, neg_im, inv_im, neg_div, neg_neg]
  exact div_pos hw (normSq_pos.mpr (ne_zero_of_im_pos hw))

/-- Functional equation, without linear factor. -/
lemma fe_P0 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    cexp (π * I * a ^ 2 * w) * jacobiTheta₂ (a * w) w =
      1 / (-I * w) ^ (1 / 2 : ℂ) * jacobiTheta₂ a (-1 / w) := by
  have hw0 : w ≠ 0 := ne_zero_of_im_pos hw
  rw [jacobiTheta₂_functional_equation (a * w) w]
  have e1 : a * w / w = a := by field_simp
  have e2 : -π * I * (a * w) ^ 2 / w = -(π * I * a ^ 2 * w) := by field_simp
  rw [e1, e2, Complex.exp_neg]
  have hne : cexp (π * I * a ^ 2 * w) ≠ 0 := Complex.exp_ne_zero _
  field_simp

/-- Functional equation, with linear factor. -/
lemma fe_P1 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    cexp (π * I * a ^ 2 * w) *
        (jacobiTheta₂' (a * w) w / (2 * π * I) + a * jacobiTheta₂ (a * w) w) =
      1 / (-I * w) ^ (1 / 2 : ℂ) * (1 / w) * (jacobiTheta₂' a (-1 / w) / (2 * π * I)) := by
  have hw0 : w ≠ 0 := ne_zero_of_im_pos hw
  have hpi : (2 * (π : ℂ) * I) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [jacobiTheta₂'_functional_equation (a * w) w, jacobiTheta₂_functional_equation (a * w) w]
  have e1 : a * w / w = a := by field_simp
  have e2 : -π * I * (a * w) ^ 2 / w = -(π * I * a ^ 2 * w) := by field_simp
  rw [e1, e2, Complex.exp_neg]
  have hne : cexp (π * I * a ^ 2 * w) ≠ 0 := Complex.exp_ne_zero _
  field_simp
  ring

lemma sqrt_mul_sqrt {w : ℂ} (hw : 0 < w.im) :
    (-I * w) ^ (1 / 2 : ℂ) * (-I * w) ^ (1 / 2 : ℂ) = -I * w := by
  have h : -I * w ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (ne_zero_of_im_pos hw)
  rw [← Complex.cpow_add _ _ h]
  norm_num

/-- The dual side of the inversion formula. -/
lemma inversion_R (a₁ a₂ : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun p : ℤ × ℤ => ((p.1 : ℂ) + I * (p.2 : ℂ)) *
        cexp (2 * π * I * ((p.1 : ℂ) * a₁ + (p.2 : ℂ) * a₂) +
          π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * w))
      (jacobiTheta₂' a₁ w / (2 * π * I) * jacobiTheta₂ a₂ w +
          I * (jacobiTheta₂ a₁ w * (jacobiTheta₂' a₂ w / (2 * π * I)))) := by
  have q0₁ := hasSum_Q0 a₁ hw
  have q0₂ := hasSum_Q0 a₂ hw
  have q1₁ := hasSum_Q1 a₁ hw
  have q1₂ := hasSum_Q1 a₂ hw
  have n0₁ := q0₁.summable.norm
  have n0₂ := q0₂.summable.norm
  have n1₁ := q1₁.summable.norm
  have n1₂ := q1₂.summable.norm
  have s1 := summable_mul_of_summable_norm n1₁ n0₂
  have s2 := summable_mul_of_summable_norm n0₁ n1₂
  have hR1 := q1₁.mul q0₂ s1
  have hR2 := (q0₁.mul q1₂ s2).mul_left I
  have hR := hR1.add hR2
  refine hR.congr_fun fun p => ?_
  have e : cexp (2 * π * I * ((p.1 : ℂ) * a₁ + (p.2 : ℂ) * a₂) +
        π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * w) =
      cexp (2 * π * I * p.1 * a₁ + π * I * (p.1 : ℂ) ^ 2 * w) *
        cexp (2 * π * I * p.2 * a₂ + π * I * (p.2 : ℂ) ^ 2 * w) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [e]
  ring

/-- The direct side of the inversion formula. -/
lemma inversion_L (a₁ a₂ : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun p : ℤ × ℤ => (((p.1 : ℂ) + a₁) + I * ((p.2 : ℂ) + a₂)) *
        cexp (π * I * (((p.1 : ℂ) + a₁) ^ 2 + ((p.2 : ℂ) + a₂) ^ 2) * w))
      (cexp (π * I * a₁ ^ 2 * w) *
            (jacobiTheta₂' (a₁ * w) w / (2 * π * I) + a₁ * jacobiTheta₂ (a₁ * w) w) *
          (cexp (π * I * a₂ ^ 2 * w) * jacobiTheta₂ (a₂ * w) w) +
        I * (cexp (π * I * a₁ ^ 2 * w) * jacobiTheta₂ (a₁ * w) w *
          (cexp (π * I * a₂ ^ 2 * w) *
            (jacobiTheta₂' (a₂ * w) w / (2 * π * I) + a₂ * jacobiTheta₂ (a₂ * w) w)))) := by
  have p0₁ := hasSum_P0 a₁ hw
  have p0₂ := hasSum_P0 a₂ hw
  have p1₁ := hasSum_P1 a₁ hw
  have p1₂ := hasSum_P1 a₂ hw
  have n0₁ := p0₁.summable.norm
  have n0₂ := p0₂.summable.norm
  have n1₁ := p1₁.summable.norm
  have n1₂ := p1₂.summable.norm
  have s1 := summable_mul_of_summable_norm n1₁ n0₂
  have s2 := summable_mul_of_summable_norm n0₁ n1₂
  have hL1 := p1₁.mul p0₂ s1
  have hL2 := (p0₁.mul p1₂ s2).mul_left I
  have hL := hL1.add hL2
  refine hL.congr_fun fun p => ?_
  have e : cexp (π * I * (((p.1 : ℂ) + a₁) ^ 2 + ((p.2 : ℂ) + a₂) ^ 2) * w) =
      cexp (π * I * ((p.1 : ℂ) + a₁) ^ 2 * w) * cexp (π * I * ((p.2 : ℂ) + a₂) ^ 2 * w) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [e]
  ring

/-- The algebraic identity between the two sides. -/
lemma inversion_key (A₁ A₂ B₁ B₂ s w : ℂ) (hs : s * s = -I * w) (hw0 : w ≠ 0) :
    (1 / s * (1 / w) * B₁) * (1 / s * A₂) + I * ((1 / s * A₁) * (1 / s * (1 / w) * B₂)) =
      I / w ^ 2 * (B₁ * A₂ + I * (A₁ * B₂)) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hs
    exact (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hw0) hs.symm
  have e : 1 / s * (1 / s) = I / w := by
    rw [one_div_mul_one_div, hs,
      div_eq_div_iff (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hw0) hw0]
    linear_combination w * Complex.I_sq
  calc (1 / s * (1 / w) * B₁) * (1 / s * A₂) + I * ((1 / s * A₁) * (1 / s * (1 / w) * B₂))
      = (1 / s * (1 / s)) * (1 / w) * (B₁ * A₂ + I * (A₁ * B₂)) := by ring
    _ = I / w ^ 2 * (B₁ * A₂ + I * (A₁ * B₂)) := by
        rw [e]
        field_simp

/-- **Inversion formula with characteristic**, two-dimensional, weight one. -/
theorem inversion_char (a₁ a₂ : ℂ) {w : ℂ} (hw : 0 < w.im) :
    ∃ R : ℂ,
      HasSum (fun p : ℤ × ℤ => ((p.1 : ℂ) + I * (p.2 : ℂ)) *
        cexp (2 * π * I * ((p.1 : ℂ) * a₁ + (p.2 : ℂ) * a₂) +
          π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * (-1 / w))) R ∧
      HasSum (fun p : ℤ × ℤ => (((p.1 : ℂ) + a₁) + I * ((p.2 : ℂ) + a₂)) *
        cexp (π * I * (((p.1 : ℂ) + a₁) ^ 2 + ((p.2 : ℂ) + a₂) ^ 2) * w)) (I / w ^ 2 * R) := by
  have hw' := im_neg_one_div_pos hw
  have hw0 : w ≠ 0 := ne_zero_of_im_pos hw
  refine ⟨_, inversion_R a₁ a₂ hw', ?_⟩
  have h := inversion_L a₁ a₂ hw
  rw [fe_P0 a₁ hw, fe_P0 a₂ hw, fe_P1 a₁ hw, fe_P1 a₂ hw] at h
  rw [inversion_key _ _ _ _ _ _ (sqrt_mul_sqrt hw) hw0] at h
  exact h

/- ## Stage 2: theta series with periodic weights -/

/-- `e(x) = exp(2 pi i x)`. -/
noncomputable def ee (x : ℂ) : ℂ := cexp (2 * π * I * x)

/-- The additive character `j ↦ exp (2 π i j / M)` of the integers. -/
noncomputable def eM (M : ℕ) (j : ℤ) : ℂ := cexp (2 * π * I * j / M)

/-- The term of the weight one theta series. -/
noncomputable def tt (σ : ℂ) (p : ℤ × ℤ) : ℂ :=
  ((p.1 : ℂ) + I * (p.2 : ℂ)) * ee (((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * σ)

/-- The weight one theta series with weights `w`. -/
noncomputable def Th (w : ℤ → ℤ → ℂ) (σ : ℂ) : ℂ := ∑' p : ℤ × ℤ, w p.1 p.2 * tt σ p

/-- The finite Fourier transform of a weight on `(ℤ/M)²`. -/
noncomputable def FT (M : ℕ) (f : ℤ → ℤ → ℂ) (k l : ℤ) : ℂ :=
  ∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M, f r s * eM M (r * k + s * l)

/-- Weights that are periodic of period `M` in each variable. -/
def Per (M : ℕ) (f : ℤ → ℤ → ℂ) : Prop :=
  ∀ a b q : ℤ, f (a + M * q) b = f a b ∧ f a (b + M * q) = f a b

lemma ee_add (x y : ℂ) : ee (x + y) = ee x * ee y := by
  unfold ee
  rw [← Complex.exp_add]
  congr 1
  ring

lemma norm_ee (x : ℂ) : ‖ee x‖ = Real.exp (-2 * π * x.im) := by
  unfold ee
  rw [Complex.norm_exp]
  congr 1
  have e : 2 * (π : ℂ) * I * x = ((2 * π : ℝ) : ℂ) * (I * x) := by push_cast; ring
  rw [e, Complex.re_ofReal_mul]
  simp

lemma eM_add (M : ℕ) (i j : ℤ) : eM M (i + j) = eM M i * eM M j := by
  unfold eM
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eM_mul_self {M : ℕ} (hM : 0 < M) (q : ℤ) : eM M ((M : ℤ) * q) = 1 := by
  unfold eM
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have e : 2 * (π : ℂ) * I * (((M : ℤ) * q : ℤ) : ℂ) / M = (q : ℂ) * (2 * π * I) := by
    push_cast
    field_simp
  rw [e, Complex.exp_int_mul_two_pi_mul_I]

lemma eM_add_mul {M : ℕ} (hM : 0 < M) (j q : ℤ) : eM M (j + (M : ℤ) * q) = eM M j := by
  rw [eM_add, eM_mul_self hM, mul_one]

lemma eM_scale_right {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (j : ℤ) :
    eM (m * n) ((n : ℤ) * j) = eM m j := by
  unfold eM
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  congr 1
  push_cast
  field_simp

lemma eM_scale_left {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (j : ℤ) :
    eM (m * n) ((m : ℤ) * j) = eM n j := by
  unfold eM
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  congr 1
  push_cast
  field_simp

lemma norm_eM (M : ℕ) (j : ℤ) : ‖eM M j‖ = 1 := by
  unfold eM
  have e : 2 * (π : ℂ) * I * (j : ℂ) / M = ((2 * π * j / M : ℝ) : ℂ) * I := by push_cast; ring
  rw [e, Complex.norm_exp_ofReal_mul_I]

lemma eM_eq_ee (M : ℕ) (j : ℤ) : eM M j = ee ((j : ℂ) / M) := by
  unfold eM ee
  congr 1
  ring

/-- The norm of the term of the theta series. -/
lemma norm_tt (σ : ℂ) (p : ℤ × ℤ) :
    ‖tt σ p‖ = ‖(p.1 : ℂ) + I * (p.2 : ℂ)‖ *
      Real.exp (-2 * π * (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * σ.im)) := by
  unfold tt
  rw [norm_mul, norm_ee]
  congr 3
  have e : ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * σ = (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 : ℝ) : ℂ) * σ := by
    push_cast
    ring
  rw [e, Complex.im_ofReal_mul]

/-- The norm of the term decreases with the imaginary part. -/
lemma norm_tt_le {σ σ' : ℂ} (h : σ.im ≤ σ'.im) (p : ℤ × ℤ) : ‖tt σ' p‖ ≤ ‖tt σ p‖ := by
  rw [norm_tt, norm_tt]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Real.exp_le_exp]
  have h1 : 0 ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by positivity
  have h2 := mul_le_mul_of_nonneg_left h h1
  have h3 : 0 < 2 * π := by positivity
  nlinarith

/-- One residue class: the sum over `g + M ℤ²` and its dual sum. -/
lemma class_inversion {M : ℕ} (hM : 0 < M) (g₁ g₂ : ℤ) {σ : ℂ} (hσ : 0 < σ.im) :
    ∃ R : ℂ,
      HasSum (fun k : ℤ × ℤ => eM M (g₁ * k.1 + g₂ * k.2) * tt (-1 / (4 * (M : ℂ) ^ 2 * σ)) k) R ∧
      HasSum (fun n : ℤ × ℤ => tt σ (g₁ + M * n.1, g₂ + M * n.2))
        (I / (4 * (M : ℂ) ^ 3 * σ ^ 2) * R) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hσ0 : σ ≠ 0 := ne_zero_of_im_pos hσ
  have hw : 0 < (2 * (M : ℂ) ^ 2 * σ).im := by
    have e : 2 * (M : ℂ) ^ 2 * σ = ((2 * (M : ℝ) ^ 2 : ℝ) : ℂ) * σ := by push_cast; ring
    rw [e, Complex.im_ofReal_mul]
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  obtain ⟨R, hR, hL⟩ := inversion_char ((g₁ : ℂ) / M) ((g₂ : ℂ) / M) hw
  refine ⟨R, hR.congr_fun fun k => ?_, ?_⟩
  · unfold tt eM ee
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
    ring
  · have h := hL.mul_left (M : ℂ)
    have e : (M : ℂ) * (I / (2 * (M : ℂ) ^ 2 * σ) ^ 2 * R) = I / (4 * (M : ℂ) ^ 3 * σ ^ 2) * R := by
      field_simp
      ring
    rw [e] at h
    refine h.congr_fun fun n => ?_
    have e1 : (M : ℂ) * ((n.1 : ℂ) + (g₁ : ℂ) / M + I * ((n.2 : ℂ) + (g₂ : ℂ) / M)) =
        ((g₁ + M * n.1 : ℤ) : ℂ) + I * ((g₂ + M * n.2 : ℤ) : ℂ) := by
      push_cast
      field_simp
      ring
    have e2 : (π : ℂ) * I * (((n.1 : ℂ) + (g₁ : ℂ) / M) ^ 2 + ((n.2 : ℂ) + (g₂ : ℂ) / M) ^ 2) *
          (2 * (M : ℂ) ^ 2 * σ) =
        2 * π * I * ((((g₁ + M * n.1 : ℤ) : ℂ) ^ 2 + ((g₂ + M * n.2 : ℤ) : ℂ) ^ 2) * σ) := by
      push_cast
      field_simp
      ring
    unfold tt ee
    simp only
    rw [← e1, ← e2]
    exact mul_assoc _ _ _

/-- The terms of the theta series are summable. -/
lemma summable_tt {σ : ℂ} (hσ : 0 < σ.im) : Summable (tt σ) := by
  obtain ⟨R, -, hL⟩ := class_inversion (M := 1) one_pos 0 0 hσ
  refine hL.summable.congr fun n => ?_
  simp

/-- A periodic weight is bounded. -/
lemma Per.bounded {M : ℕ} (hM : 0 < M) {w : ℤ → ℤ → ℂ} (hw : Per M w) :
    ∃ C : ℝ, ∀ x y : ℤ, ‖w x y‖ ≤ C := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  refine ⟨∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M, ‖w r s‖, fun x y => ?_⟩
  have e : w x y = w (x % M) (y % M) := by
    have h1 := (hw (x % M) y (x / M)).1
    have h2 := (hw (x % M) (y % M) (y / M)).2
    rw [Int.emod_add_mul_ediv] at h1 h2
    exact h1.trans h2
  rw [e]
  have hx : x % M ∈ Finset.Ico (0 : ℤ) M :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩
  have hy : y % M ∈ Finset.Ico (0 : ℤ) M :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩
  calc ‖w (x % M) (y % M)‖ ≤ ∑ s ∈ Finset.Ico (0 : ℤ) M, ‖w (x % M) s‖ :=
        Finset.single_le_sum (f := fun s => ‖w (x % M) s‖) (fun _ _ => norm_nonneg _) hy
    _ ≤ ∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M, ‖w r s‖ :=
        Finset.single_le_sum (f := fun r => ∑ s ∈ Finset.Ico (0 : ℤ) M, ‖w r s‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hx

/-- The Fourier transform of a weight is bounded. -/
lemma FT_bounded (M : ℕ) (w : ℤ → ℤ → ℂ) : ∃ C : ℝ, ∀ k l : ℤ, ‖FT M w k l‖ ≤ C := by
  refine ⟨∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M, ‖w r s‖, fun k l => ?_⟩
  unfold FT
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [norm_mul, norm_eM, mul_one]

/-- The theta series of a bounded weight converges. -/
lemma summable_Th {w : ℤ → ℤ → ℂ} (hw : ∃ C : ℝ, ∀ x y : ℤ, ‖w x y‖ ≤ C) {σ : ℂ}
    (hσ : 0 < σ.im) : Summable (fun p : ℤ × ℤ => w p.1 p.2 * tt σ p) := by
  obtain ⟨C, hC⟩ := hw
  refine Summable.of_norm_bounded ((summable_tt hσ).norm.mul_left C) fun p => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC _ _) (norm_nonneg _)

/-- The term of the theta series restricted to a residue class. -/
noncomputable def mask (M : ℕ) (g : ℤ × ℤ) (F : ℤ × ℤ → ℂ) (p : ℤ × ℤ) : ℂ :=
  if (M : ℤ) ∣ p.1 - g.1 ∧ (M : ℤ) ∣ p.2 - g.2 then F p else 0

lemma hasSum_mask {M : ℕ} (hM : 0 < M) (g : ℤ × ℤ) (F : ℤ × ℤ → ℂ) {S : ℂ}
    (h : HasSum (fun n : ℤ × ℤ => F (g.1 + M * n.1, g.2 + M * n.2)) S) :
    HasSum (mask M g F) S := by
  have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hinj : Function.Injective (fun n : ℤ × ℤ => ((g.1 + M * n.1, g.2 + M * n.2) : ℤ × ℤ)) := by
    intro a b hab
    simp only [Prod.mk.injEq, add_right_inj] at hab
    exact Prod.ext (mul_left_cancel₀ hM' hab.1) (mul_left_cancel₀ hM' hab.2)
  refine (Function.Injective.hasSum_iff hinj ?_).mp ?_
  · intro p hp
    unfold mask
    rw [if_neg]
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact hp ⟨(a, b), Prod.ext (by simp only; linarith) (by simp only; linarith)⟩
  · refine h.congr_fun fun n => ?_
    simp [mask]

lemma sum_mask {M : ℕ} (hM : 0 < M) {w : ℤ → ℤ → ℂ} (hw : Per M w) (F : ℤ × ℤ → ℂ)
    (p : ℤ × ℤ) :
    ∑ g ∈ Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M, w g.1 g.2 * mask M g F p =
      w p.1 p.2 * F p := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have hx : p.1 % M ∈ Finset.Ico (0 : ℤ) M :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩
  have hy : p.2 % M ∈ Finset.Ico (0 : ℤ) M :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩
  rw [Finset.sum_eq_single (p.1 % M, p.2 % M)]
  · have e : w (p.1 % M) (p.2 % M) = w p.1 p.2 := by
      have h1 := (hw (p.1 % M) p.2 (p.1 / M)).1
      have h2 := (hw (p.1 % M) (p.2 % M) (p.2 / M)).2
      rw [Int.emod_add_mul_ediv] at h1 h2
      exact (h1.trans h2).symm
    unfold mask
    rw [if_pos ⟨Int.dvd_self_sub_of_emod_eq rfl, Int.dvd_self_sub_of_emod_eq rfl⟩, e]
  · intro g hg hne
    unfold mask
    rw [if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hg
    apply hne
    have e1 : p.1 % M = g.1 := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h1),
        Int.emod_eq_of_lt hg.1.1 hg.1.2]
    have e2 : p.2 % M = g.2 := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h2),
        Int.emod_eq_of_lt hg.2.1 hg.2.2]
    exact Prod.ext e1.symm e2.symm
  · intro h
    exact absurd (Finset.mem_product.mpr ⟨hx, hy⟩) h

/-- **The inversion formula** of the theta series of a periodic weight. -/
theorem Th_inversion {M : ℕ} (hM : 0 < M) {w : ℤ → ℤ → ℂ} (hw : Per M w) {σ : ℂ}
    (hσ : 0 < σ.im) :
    Th w σ = I / (4 * (M : ℂ) ^ 3 * σ ^ 2) * Th (FT M w) (-1 / (4 * (M : ℂ) ^ 2 * σ)) := by
  classical
  -- the dual sums of the classes
  choose R hR hL using fun g : ℤ × ℤ => class_inversion hM g.1 g.2 hσ
  -- the direct side
  have h1 : HasSum (fun p : ℤ × ℤ => w p.1 p.2 * tt σ p)
      (∑ g ∈ Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M,
        w g.1 g.2 * (I / (4 * (M : ℂ) ^ 3 * σ ^ 2) * R g)) := by
    have h := hasSum_sum (s := Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M)
      (f := fun (g : ℤ × ℤ) (p : ℤ × ℤ) => w g.1 g.2 * mask M g (tt σ) p)
      (a := fun g => w g.1 g.2 * (I / (4 * (M : ℂ) ^ 3 * σ ^ 2) * R g))
      (fun g _ => (hasSum_mask hM g (tt σ) (hL g)).mul_left (w g.1 g.2))
    refine h.congr_fun fun p => ?_
    exact (sum_mask hM hw (tt σ) p).symm
  -- the dual side
  have h2 : HasSum (fun k : ℤ × ℤ => FT M w k.1 k.2 * tt (-1 / (4 * (M : ℂ) ^ 2 * σ)) k)
      (∑ g ∈ Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M, w g.1 g.2 * R g) := by
    have h := hasSum_sum (s := Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M)
      (f := fun (g : ℤ × ℤ) (k : ℤ × ℤ) =>
        w g.1 g.2 * (eM M (g.1 * k.1 + g.2 * k.2) * tt (-1 / (4 * (M : ℂ) ^ 2 * σ)) k))
      (a := fun g => w g.1 g.2 * R g)
      (fun g _ => (hR g).mul_left (w g.1 g.2))
    refine h.congr_fun fun k => ?_
    unfold FT
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  unfold Th
  rw [h1.tsum_eq, h2.tsum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  ring

/- ## Stage 3: finite Fourier analysis on `(ℤ/M)²` -/

/-- The Chinese remainder theorem for sums: for coprime `m` and `n`, a sum over the residues modulo
`m * n` of a function of period `m * n` is the double sum over `a` modulo `m` and `c` modulo `n` of
its values at `n * a + m * c`. -/
lemma crt_sum {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) (F : ℤ → ℂ)
    (hF : ∀ x q : ℤ, F (x + (m : ℤ) * n * q) = F x) :
    ∑ r ∈ Finset.Ico (0 : ℤ) ((m : ℤ) * n), F r =
      ∑ a ∈ Finset.Ico (0 : ℤ) m, ∑ c ∈ Finset.Ico (0 : ℤ) n, F (n * a + m * c) := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hmn : (0 : ℤ) < (m : ℤ) * n := mul_pos hm' hn'
  have hcop : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr h
  have hmod : ∀ x : ℤ, F (x % ((m : ℤ) * n)) = F x := by
    intro x
    have h1 := hF (x % ((m : ℤ) * n)) (x / ((m : ℤ) * n))
    rw [Int.emod_add_mul_ediv] at h1
    exact h1.symm
  rw [← Finset.sum_product']
  have hinj : Set.InjOn (fun p : ℤ × ℤ ↦ ((n : ℤ) * p.1 + m * p.2) % ((m : ℤ) * n))
      (Finset.Ico (0 : ℤ) m ×ˢ Finset.Ico (0 : ℤ) n : Finset (ℤ × ℤ)) := by
    rintro ⟨a, c⟩ hp ⟨a', c'⟩ hp' heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Ico] at hp hp'
    simp only at heq
    have hdvd : (m : ℤ) * n ∣ ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) :=
      Int.ModEq.dvd heq
    have h1 : (m : ℤ) ∣ (a' - a) := by
      have h2 : (m : ℤ) ∣ (a' - a) * n := by
        have h3 : (m : ℤ) ∣ ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) :=
          (dvd_mul_right _ _).trans hdvd
        have h4 : (a' - a) * (n : ℤ) =
            ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) - m * (c' - c) := by ring
        rw [h4]
        exact dvd_sub h3 (dvd_mul_right _ _)
      exact hcop.dvd_of_dvd_mul_right h2
    have h1' : (n : ℤ) ∣ (c' - c) := by
      have h2 : (n : ℤ) ∣ (c' - c) * m := by
        have h3 : (n : ℤ) ∣ ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) :=
          (dvd_mul_left _ _).trans hdvd
        have h4 : (c' - c) * (m : ℤ) =
            ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) - n * (a' - a) := by ring
        rw [h4]
        exact dvd_sub h3 (dvd_mul_right _ _)
      exact hcop.symm.dvd_of_dvd_mul_right h2
    have ea : a' - a = 0 := Int.eq_zero_of_abs_lt_dvd h1 (by
      rw [abs_lt]
      constructor <;> linarith [hp.1.1, hp.1.2, hp'.1.1, hp'.1.2])
    have ec : c' - c = 0 := Int.eq_zero_of_abs_lt_dvd h1' (by
      rw [abs_lt]
      constructor <;> linarith [hp.2.1, hp.2.2, hp'.2.1, hp'.2.2])
    exact Prod.ext (by simp only; linarith) (by simp only; linarith)
  have himg : (Finset.Ico (0 : ℤ) m ×ˢ Finset.Ico (0 : ℤ) n).image
      (fun p : ℤ × ℤ ↦ ((n : ℤ) * p.1 + m * p.2) % ((m : ℤ) * n)) =
        Finset.Ico (0 : ℤ) ((m : ℤ) * n) := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hmn.ne', Int.emod_lt_of_pos _ hmn⟩
    · rw [Finset.card_image_of_injOn hinj, Finset.card_product, Int.card_Ico, Int.card_Ico,
        Int.card_Ico]
      simp
  rw [← himg, Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun p _ ↦ hmod _

/-- The Fourier transform modulo `m * n` of a product of a weight of period `m` and a weight of
period `n`, for coprime `m` and `n`, is a product of Fourier transforms modulo `m` and modulo
`n`. -/
lemma FT_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) {f g : ℤ → ℤ → ℂ}
    (hf : Per m f) (hg : Per n g) (k l : ℤ) :
    FT (m * n) (fun a b ↦ f a b * g a b) k l =
      FT m (fun a b ↦ f (n * a) (n * b)) k l *
        FT n (fun a b ↦ g (m * a) (m * b)) k l := by
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  have hcast : ((m * n : ℕ) : ℤ) = (m : ℤ) * n := by push_cast; ring
  unfold FT
  rw [hcast]
  -- the Chinese remainder theorem in the first variable
  rw [crt_sum hm hn h (fun r ↦ ∑ s ∈ Finset.Ico (0 : ℤ) ((m : ℤ) * n),
    f r s * g r s * eM (m * n) (r * k + s * l))]
  swap
  · intro x q
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have e1 : x + (m : ℤ) * n * q = x + m * (n * q) := by ring
    have e2 : x + (m : ℤ) * n * q = x + n * (m * q) := by ring
    have e3 : (x + (m : ℤ) * n * q) * k + s * l = (x * k + s * l) + ((m * n : ℕ) : ℤ) * (q * k) := by
      push_cast
      ring
    rw [e3, eM_add_mul hmn]
    congr 2
    · rw [e1]
      exact (hf x s (n * q)).1
    · rw [e2]
      exact (hg x s (m * q)).1
  -- the Chinese remainder theorem in the second variable
  have step : ∀ a c : ℤ, (∑ s ∈ Finset.Ico (0 : ℤ) ((m : ℤ) * n),
      f (n * a + m * c) s * g (n * a + m * c) s *
        eM (m * n) ((n * a + m * c) * k + s * l)) =
      ∑ a' ∈ Finset.Ico (0 : ℤ) m, ∑ c' ∈ Finset.Ico (0 : ℤ) n,
        (f (n * a) (n * a') * eM m (a * k + a' * l)) *
          (g (m * c) (m * c') * eM n (c * k + c' * l)) := by
    intro a c
    rw [crt_sum hm hn h (fun s ↦ f (n * a + m * c) s * g (n * a + m * c) s *
      eM (m * n) ((n * a + m * c) * k + s * l))]
    · refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
      have e1 : f ((n : ℤ) * a + m * c) (n * a' + m * c') = f (n * a) (n * a') := by
        rw [(hf _ _ c).1, (hf _ _ c').2]
      have e2 : g ((n : ℤ) * a + m * c) (n * a' + m * c') = g (m * c) (m * c') := by
        have e3 : (n : ℤ) * a + m * c = m * c + n * a := by ring
        have e4 : (n : ℤ) * a' + m * c' = m * c' + n * a' := by ring
        rw [e3, e4, (hg _ _ a).1, (hg _ _ a').2]
      have e5 : ((n : ℤ) * a + m * c) * k + (n * a' + m * c') * l =
          (n : ℤ) * (a * k + a' * l) + (m : ℤ) * (c * k + c' * l) := by ring
      rw [e1, e2, e5, eM_add, eM_scale_right hm hn, eM_scale_left hm hn]
      ring
    · intro x q
      have e1 : x + (m : ℤ) * n * q = x + m * (n * q) := by ring
      have e2 : x + (m : ℤ) * n * q = x + n * (m * q) := by ring
      have e3 : ((n : ℤ) * a + m * c) * k + (x + (m : ℤ) * n * q) * l =
          (((n : ℤ) * a + m * c) * k + x * l) + ((m * n : ℕ) : ℤ) * (q * l) := by
        push_cast
        ring
      rw [e3, eM_add_mul hmn]
      congr 2
      · rw [e1]
        exact (hf _ x (n * q)).2
      · rw [e2]
        exact (hg _ x (m * q)).2
  rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ step a c]
  -- the sum of products is the product of the sums
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum]

/-- A sum over the residues `0 ≤ r < N` of a function of `r` modulo `N` is a sum over `ZMod N`. -/
lemma sum_Ico_zmod (N : ℕ) [NeZero N] (H : ZMod N → ℂ) :
    ∑ r ∈ Finset.Ico (0 : ℤ) N, H (r : ZMod N) = ∑ x : ZMod N, H x := by
  refine Finset.sum_bij' (fun r _ ↦ (r : ZMod N)) (fun x _ ↦ (x.val : ℤ))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x _
    exact Finset.mem_Ico.mpr ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt x⟩
  · intro r hr
    rw [Finset.mem_Ico] at hr
    rw [ZMod.val_intCast, Int.emod_eq_of_lt hr.1 hr.2]
  · intro x _
    simp

/-- A periodic function of the integers as a function on `ZMod d`. -/
lemma periodic_eq_zmod {d : ℕ} (hd : 0 < d) (F : ℤ → ℂ) (hF : ∀ x q : ℤ, F (x + d * q) = F x)
    (r : ℤ) : haveI : NeZero d := ⟨hd.ne'⟩
    F r = F (((r : ZMod d).val : ℕ) : ℤ) := by
  have : NeZero d := ⟨hd.ne'⟩
  rw [ZMod.val_intCast]
  have h := hF (r % d) (r / d)
  rw [Int.emod_add_mul_ediv] at h
  exact h

/-- A sum of a periodic function over a full system of residues is invariant under shifts. -/
lemma sum_Ico_shift {d : ℕ} (hd : 0 < d) (F : ℤ → ℂ) (hF : ∀ x q : ℤ, F (x + d * q) = F x)
    (s : ℤ) : ∑ r ∈ Finset.Ico (0 : ℤ) d, F (r + s) = ∑ r ∈ Finset.Ico (0 : ℤ) d, F r := by
  have : NeZero d := ⟨hd.ne'⟩
  calc ∑ r ∈ Finset.Ico (0 : ℤ) d, F (r + s)
      = ∑ r ∈ Finset.Ico (0 : ℤ) d,
          (fun x : ZMod d => F (((x + (s : ZMod d)).val : ℕ) : ℤ)) (r : ZMod d) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [periodic_eq_zmod hd F hF (r + s)]
        push_cast
        rfl
    _ = ∑ x : ZMod d, F (((x + (s : ZMod d)).val : ℕ) : ℤ) :=
        sum_Ico_zmod d (fun x : ZMod d => F (((x + (s : ZMod d)).val : ℕ) : ℤ))
    _ = ∑ x : ZMod d, F ((x.val : ℕ) : ℤ) :=
        Equiv.sum_comp (Equiv.addRight (s : ZMod d)) (fun x : ZMod d => F ((x.val : ℕ) : ℤ))
    _ = ∑ r ∈ Finset.Ico (0 : ℤ) d, (fun x : ZMod d => F ((x.val : ℕ) : ℤ)) (r : ZMod d) :=
        (sum_Ico_zmod d (fun x : ZMod d => F ((x.val : ℕ) : ℤ))).symm
    _ = ∑ r ∈ Finset.Ico (0 : ℤ) d, F r :=
        Finset.sum_congr rfl fun r _ => (periodic_eq_zmod hd F hF r).symm

/-- The quadratic Gauss sum modulo `d` with multiplier `k`. -/
noncomputable def GS (d : ℕ) (k : ℤ) : ℂ := ∑ r ∈ Finset.Ico (0 : ℤ) d, eM d (k * r ^ 2)

/-- Completing the square in a quadratic Gauss sum with a linear term. -/
lemma quad_shift {d : ℕ} (hd : 0 < d) (k c u : ℤ) (h : (d : ℤ) ∣ 4 * k * c + 1) :
    ∑ r ∈ Finset.Ico (0 : ℤ) d, eM d (k * r ^ 2 + r * u) = eM d (c * u ^ 2) * GS d k := by
  obtain ⟨t, ht⟩ := h
  have hterm : ∀ r : ℤ, eM d (k * r ^ 2 + r * u) =
      eM d (c * u ^ 2) * eM d (k * (r + (-(2 * c * u))) ^ 2) := by
    intro r
    have e : k * r ^ 2 + r * u =
        (c * u ^ 2 + k * (r + (-(2 * c * u))) ^ 2) + (d : ℤ) * (t * (r * u - c * u ^ 2)) := by
      linear_combination (r * u - c * u ^ 2) * ht
    rw [e, eM_add_mul hd, eM_add]
  rw [Finset.sum_congr rfl fun r _ => hterm r, ← Finset.mul_sum]
  congr 1
  refine sum_Ico_shift hd (fun r => eM d (k * r ^ 2)) (fun x q => ?_) _
  have e : k * (x + (d : ℤ) * q) ^ 2 = k * x ^ 2 + (d : ℤ) * (k * (2 * x * q + d * q ^ 2)) := by
    ring
  show eM d (k * (x + (d : ℤ) * q) ^ 2) = eM d (k * x ^ 2)
  rw [e, eM_add_mul hd]

/-- The Fourier transform of a Gaussian weight. -/
lemma FT_gauss {d : ℕ} (hd : 0 < d) (k c : ℤ) (h : (d : ℤ) ∣ 4 * k * c + 1) (u v : ℤ) :
    FT d (fun x y => eM d (k * (x ^ 2 + y ^ 2))) u v =
      eM d (c * (u ^ 2 + v ^ 2)) * GS d k ^ 2 := by
  unfold FT
  have hterm : ∀ r s : ℤ, eM d (k * (r ^ 2 + s ^ 2)) * eM d (r * u + s * v) =
      eM d (k * r ^ 2 + r * u) * eM d (k * s ^ 2 + s * v) := by
    intro r s
    rw [← eM_add, ← eM_add]
    congr 1
    ring
  rw [Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => hterm r s,
    ← Finset.sum_mul_sum, quad_shift hd k c u h, quad_shift hd k c v h]
  have e : c * (u ^ 2 + v ^ 2) = c * u ^ 2 + c * v ^ 2 := by ring
  rw [e, eM_add]
  ring

/-- The Fourier transform of the weight twisted by a Gaussian of coprime modulus. -/
lemma FT_twist {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (hcop : Nat.Coprime m d) {φ : ℤ → ℤ → ℂ}
    (hφ : Per m φ) (ε : ℂ) (hε : ∀ x y : ℤ, φ (d * x) (d * y) = ε * φ x y) (hε2 : ε * ε = 1)
    (b c : ℤ) (h : (d : ℤ) ∣ 4 * (b * (m : ℤ) ^ 2) * c + 1)
    (hG : GS d (b * (m : ℤ) ^ 2) ^ 2 = ε * d) (u v : ℤ) :
    FT (m * d) (fun x y => φ x y * eM d (b * (x ^ 2 + y ^ 2))) u v *
        eM d (-(c * (u ^ 2 + v ^ 2))) = d * FT m φ u v := by
  have hper : Per d (fun x y => eM d (b * (x ^ 2 + y ^ 2))) := by
    intro x y q
    constructor
    · have e : b * ((x + (d : ℤ) * q) ^ 2 + y ^ 2) =
          b * (x ^ 2 + y ^ 2) + (d : ℤ) * (b * (2 * x * q + d * q ^ 2)) := by ring
      simp only
      rw [e, eM_add_mul hd]
    · have e : b * (x ^ 2 + (y + (d : ℤ) * q) ^ 2) =
          b * (x ^ 2 + y ^ 2) + (d : ℤ) * (b * (2 * y * q + d * q ^ 2)) := by ring
      simp only
      rw [e, eM_add_mul hd]
  rw [FT_mul hm hd hcop hφ hper]
  have e1 : FT m (fun a b => φ (d * a) (d * b)) u v = ε * FT m φ u v := by
    unfold FT
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    show φ (d * r) (d * s) * eM m (r * u + s * v) = ε * (φ r s * eM m (r * u + s * v))
    rw [hε]
    ring
  have e2 : (fun a b' : ℤ => eM d (b * (((m : ℤ) * a) ^ 2 + ((m : ℤ) * b') ^ 2))) =
      fun x y => eM d (b * (m : ℤ) ^ 2 * (x ^ 2 + y ^ 2)) := by
    funext x y
    congr 1
    ring
  rw [e1, e2, FT_gauss hd _ c h, hG]
  have e3 : eM d (c * (u ^ 2 + v ^ 2)) * eM d (-(c * (u ^ 2 + v ^ 2))) = 1 := by
    rw [← eM_add, add_neg_cancel]
    simp [eM]
  linear_combination (d : ℂ) * FT m φ u v * ε * ε * e3 + (d : ℂ) * FT m φ u v * hε2

/- ## Stage 4: the quadratic Gauss sum modulo an odd number -/

/-- The sign `(-1 | d)` of an odd `d`. -/
noncomputable def eps (d : ℤ) : ℂ := if d % 4 = 1 then 1 else -1

lemma eps_mul {a b : ℤ} (ha : Odd a) (hb : Odd b) : eps (a * b) = eps a * eps b := by
  have ha' : a % 4 = 1 ∨ a % 4 = 3 := by
    obtain ⟨j, rfl⟩ := ha
    omega
  have hb' : b % 4 = 1 ∨ b % 4 = 3 := by
    obtain ⟨j, rfl⟩ := hb
    omega
  unfold eps
  rw [Int.mul_emod]
  rcases ha' with h | h <;> rcases hb' with h' | h' <;> rw [h, h'] <;> norm_num

lemma eps_mul_self (d : ℤ) : eps d * eps d = 1 := by
  unfold eps
  split_ifs <;> norm_num

/-- The Gauss sum is multiplicative in the modulus. -/
lemma GS_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : Nat.Coprime a b) (k : ℤ) :
    GS (a * b) k = GS a (k * b) * GS b (k * a) := by
  have hab : 0 < a * b := Nat.mul_pos ha hb
  have hcast : ((a * b : ℕ) : ℤ) = (a : ℤ) * b := by push_cast; ring
  unfold GS
  rw [hcast, crt_sum ha hb h (fun r => eM (a * b) (k * r ^ 2)), Finset.sum_mul_sum]
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have e : k * ((b : ℤ) * x + a * y) ^ 2 =
        (b : ℤ) * (k * b * x ^ 2) + (a : ℤ) * (k * a * y ^ 2) +
          ((a * b : ℕ) : ℤ) * (2 * k * x * y) := by
      push_cast
      ring
    rw [e, eM_add_mul hab, eM_add, eM_scale_right ha hb, eM_scale_left ha hb]
  · intro x q
    have e : k * (x + (a : ℤ) * b * q) ^ 2 =
        k * x ^ 2 + ((a * b : ℕ) : ℤ) * (k * (2 * x * q + a * b * q ^ 2)) := by
      push_cast
      ring
    show eM (a * b) (k * (x + (a : ℤ) * b * q) ^ 2) = eM (a * b) (k * x ^ 2)
    rw [e, eM_add_mul hab]

/-- The sum of an additive character over a full system of residues. -/
lemma sum_eM_mul {p : ℕ} (hp : 0 < p) (j : ℤ) :
    ∑ t ∈ Finset.Ico (0 : ℤ) p, eM p (j * t) = if (p : ℤ) ∣ j then (p : ℂ) else 0 := by
  classical
  have : NeZero p := ⟨hp.ne'⟩
  calc ∑ t ∈ Finset.Ico (0 : ℤ) p, eM p (j * t)
      = ∑ t ∈ Finset.Ico (0 : ℤ) p,
          (fun x : ZMod p => (ZMod.stdAddChar (x * (j : ZMod p)) : ℂ)) (t : ZMod p) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        show eM p (j * t) = ZMod.stdAddChar ((t : ZMod p) * (j : ZMod p))
        rw [← Int.cast_mul, ZMod.stdAddChar_coe]
        unfold eM
        congr 2
        push_cast
        ring
    _ = ∑ x : ZMod p, (ZMod.stdAddChar (x * (j : ZMod p)) : ℂ) :=
        sum_Ico_zmod p (fun x : ZMod p => (ZMod.stdAddChar (x * (j : ZMod p)) : ℂ))
    _ = ((if (j : ZMod p) = 0 then Fintype.card (ZMod p) else 0 : ℕ) : ℂ) :=
        AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)
    _ = if (p : ℤ) ∣ j then (p : ℂ) else 0 := by
        rw [ZMod.card]
        simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
        split_ifs <;> simp

/-- Splitting the residues modulo `A * B` as `x + A * t`. -/
lemma sum_Ico_mul (A B : ℕ) (hA : 0 < A) (F : ℤ → ℂ) :
    ∑ r ∈ Finset.Ico (0 : ℤ) ((A : ℤ) * B), F r =
      ∑ x ∈ Finset.Ico (0 : ℤ) A, ∑ t ∈ Finset.Ico (0 : ℤ) B, F (x + A * t) := by
  have hA' : (0 : ℤ) < A := by exact_mod_cast hA
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p : ℤ × ℤ => p.1 + A * p.2) (fun r : ℤ => (r % A, r / A))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hp
    rw [Finset.mem_Ico]
    constructor
    · nlinarith [hp.1.1, hp.2.1]
    · nlinarith [hp.1.2, hp.2.2]
  · intro r hr
    rw [Finset.mem_Ico] at hr
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
    refine ⟨⟨Int.emod_nonneg _ hA'.ne', Int.emod_lt_of_pos _ hA'⟩,
      Int.ediv_nonneg hr.1 hA'.le, ?_⟩
    exact Int.ediv_lt_of_lt_mul hA' (by linarith [hr.2, mul_comm (A : ℤ) (B : ℤ)])
  · intro p hp
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hp
    refine Prod.ext ?_ ?_
    · show (p.1 + A * p.2) % A = p.1
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hp.1.1 hp.1.2]
    · show (p.1 + A * p.2) / A = p.2
      rw [Int.add_mul_ediv_left _ _ hA'.ne', Int.ediv_eq_zero_of_lt hp.1.1 hp.1.2, zero_add]
  · intro r _
    exact Int.emod_add_mul_ediv r A
  · intro p _
    rfl

/-- A sum over the multiples of `p` among the residues modulo `p * B`. -/
lemma sum_Ico_multiples (p B : ℕ) (hp : 0 < p) (H : ℤ → ℂ) :
    ∑ x ∈ Finset.Ico (0 : ℤ) ((p : ℤ) * B), (if (p : ℤ) ∣ x then H x else 0) =
      ∑ y ∈ Finset.Ico (0 : ℤ) B, H (p * y) := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  rw [sum_Ico_mul p B hp, Finset.sum_eq_single 0]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [zero_add, if_pos (dvd_mul_right _ _)]
  · intro x hx hx0
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [if_neg]
    intro hdiv
    have h1 : (p : ℤ) ∣ x := (Int.dvd_add_left (dvd_mul_right _ _)).mp hdiv
    rw [Finset.mem_Ico] at hx
    exact hx0 (Int.eq_zero_of_dvd_of_nonneg_of_lt hx.1 hx.2 h1)
  · intro h
    exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, hp'⟩) h

/-- Reduction of the Gauss sum modulo `p ^ (n + 2)` to the Gauss sum modulo `p ^ n`. -/
lemma GS_pow_succ_succ {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (n : ℕ) (k : ℤ)
    (hk : ¬ (p : ℤ) ∣ k) : GS (p ^ (n + 2)) k = p * GS (p ^ n) k := by
  have hp0 : 0 < p := hp.pos
  have hA : 0 < p ^ (n + 1) := pow_pos hp0 _
  have hpn : 0 < p ^ n := pow_pos hp0 _
  have hd : 0 < p ^ (n + 2) := pow_pos hp0 _
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hiff : ∀ x : ℤ, (p : ℤ) ∣ 2 * k * x ↔ (p : ℤ) ∣ x := by
    intro x
    constructor
    · intro h
      rcases hpp.dvd_or_dvd h with h1 | h1
      · rcases hpp.dvd_or_dvd h1 with h2 | h2
        · exfalso
          have h3 : p ∣ 2 := by exact_mod_cast h2
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h3)
        · exact absurd h2 hk
      · exact h1
    · intro h
      exact Dvd.dvd.mul_left h _
  have hinner : ∀ x : ℤ, ∑ t ∈ Finset.Ico (0 : ℤ) p,
      eM (p ^ (n + 2)) (k * (x + ((p ^ (n + 1) : ℕ) : ℤ) * t) ^ 2) =
        if (p : ℤ) ∣ x then (p : ℂ) * eM (p ^ (n + 2)) (k * x ^ 2) else 0 := by
    intro x
    have hterm : ∀ t : ℤ, eM (p ^ (n + 2)) (k * (x + ((p ^ (n + 1) : ℕ) : ℤ) * t) ^ 2) =
        eM (p ^ (n + 2)) (k * x ^ 2) * eM p (2 * k * x * t) := by
      intro t
      have e : k * (x + ((p ^ (n + 1) : ℕ) : ℤ) * t) ^ 2 =
          (k * x ^ 2 + ((p ^ (n + 1) : ℕ) : ℤ) * (2 * k * x * t)) +
            ((p ^ (n + 2) : ℕ) : ℤ) * (k * p ^ n * t ^ 2) := by
        push_cast
        ring
      rw [e, eM_add_mul hd, eM_add]
      congr 1
      have e2 : eM (p ^ (n + 2)) (((p ^ (n + 1) : ℕ) : ℤ) * (2 * k * x * t)) =
          eM (p ^ (n + 1) * p) (((p ^ (n + 1) : ℕ) : ℤ) * (2 * k * x * t)) := by
        congr 1
      rw [e2, eM_scale_left hA hp0]
    rw [Finset.sum_congr rfl fun t _ => hterm t, ← Finset.mul_sum, sum_eM_mul hp0]
    simp only [hiff]
    split_ifs <;> ring
  have hcast : ((p ^ (n + 2) : ℕ) : ℤ) = ((p ^ (n + 1) : ℕ) : ℤ) * (p : ℕ) := by
    push_cast
    ring
  have hcast2 : ((p ^ (n + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ n : ℕ) : ℤ) := by
    push_cast
    ring
  calc GS (p ^ (n + 2)) k
      = ∑ r ∈ Finset.Ico (0 : ℤ) (((p ^ (n + 1) : ℕ) : ℤ) * (p : ℕ)),
          eM (p ^ (n + 2)) (k * r ^ 2) := by
        unfold GS
        rw [hcast]
    _ = ∑ x ∈ Finset.Ico (0 : ℤ) ((p ^ (n + 1) : ℕ) : ℤ), ∑ t ∈ Finset.Ico (0 : ℤ) (p : ℕ),
          eM (p ^ (n + 2)) (k * (x + ((p ^ (n + 1) : ℕ) : ℤ) * t) ^ 2) :=
        sum_Ico_mul (p ^ (n + 1)) p hA (fun r => eM (p ^ (n + 2)) (k * r ^ 2))
    _ = ∑ x ∈ Finset.Ico (0 : ℤ) ((p : ℤ) * ((p ^ n : ℕ) : ℤ)),
          (if (p : ℤ) ∣ x then (fun x : ℤ => (p : ℂ) * eM (p ^ (n + 2)) (k * x ^ 2)) x else 0) := by
        have hset : Finset.Ico (0 : ℤ) ((p : ℤ) * ((p ^ n : ℕ) : ℤ)) =
            Finset.Ico (0 : ℤ) ((p ^ (n + 1) : ℕ) : ℤ) := by rw [hcast2]
        rw [hset]
        exact Finset.sum_congr rfl fun x _ => hinner x
    _ = ∑ y ∈ Finset.Ico (0 : ℤ) ((p ^ n : ℕ) : ℤ),
          (fun x : ℤ => (p : ℂ) * eM (p ^ (n + 2)) (k * x ^ 2)) ((p : ℤ) * y) :=
        sum_Ico_multiples p (p ^ n) hp0 (fun x : ℤ => (p : ℂ) * eM (p ^ (n + 2)) (k * x ^ 2))
    _ = p * GS (p ^ n) k := by
        unfold GS
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        show (p : ℂ) * eM (p ^ (n + 2)) (k * ((p : ℤ) * y) ^ 2) = p * eM (p ^ n) (k * y ^ 2)
        congr 1
        have e : k * ((p : ℤ) * y) ^ 2 = ((p ^ 2 : ℕ) : ℤ) * (k * y ^ 2) := by
          push_cast
          ring
        have e2 : eM (p ^ (n + 2)) (((p ^ 2 : ℕ) : ℤ) * (k * y ^ 2)) =
            eM (p ^ 2 * p ^ n) (((p ^ 2 : ℕ) : ℤ) * (k * y ^ 2)) := by
          congr 1
          ring
        rw [e, e2, eM_scale_left (pow_pos hp0 2) hpn]

section Prime

variable {p : ℕ} [Fact p.Prime]

/-- The quadratic character of `ZMod p`, with complex values. -/
noncomputable def chiP (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

lemma chiP_quad : (chiP p).IsQuadratic :=
  (quadraticChar_isQuadratic (ZMod p)).comp _

lemma ringChar_ne_two (hp2 : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  exact hp2

lemma chiP_ne_one (hp2 : p ≠ 2) : chiP p ≠ 1 :=
  (MulChar.ringHomComp_ne_one_iff (RingHom.injective_int (Int.castRingHom ℂ))).mpr
    (quadraticChar_ne_one (ringChar_ne_two hp2))

lemma chiP_zero : chiP p 0 = 0 := MulChar.map_zero _

lemma chiP_sq {x : ZMod p} (hx : x ≠ 0) : chiP p x * chiP p x = 1 := by
  rw [← map_mul, ← pow_two]
  unfold chiP
  rw [MulChar.ringHomComp_apply, quadraticChar_sq_one' hx]
  simp

/-- The Gauss sum of the quadratic character. -/
noncomputable def GP (p : ℕ) [Fact p.Prime] : ℂ := gaussSum (chiP p) ZMod.stdAddChar

lemma GP_sq (hp2 : p ≠ 2) : GP p ^ 2 = chiP p (-1) * p := by
  have h := gaussSum_sq (chiP_ne_one hp2) chiP_quad (ZMod.isPrimitive_stdAddChar p)
  rw [ZMod.card] at h
  exact h

/-- The expansion of the quadratic character in additive characters. -/
lemma chiP_mul_GP (hp2 : p ≠ 2) (x : ZMod p) :
    ∑ t : ZMod p, chiP p t * ZMod.stdAddChar (t * x) = chiP p x * GP p := by
  by_cases hx : x = 0
  · subst hx
    simp only [mul_zero, AddChar.map_zero_eq_one, mul_one, chiP_zero, zero_mul]
    exact MulChar.sum_eq_zero_of_ne_one (chiP_ne_one hp2)
  · have h := gaussSum_mulShift (chiP p) ZMod.stdAddChar (Units.mk0 x hx)
    rw [Units.val_mk0] at h
    have h2 : gaussSum (chiP p) (AddChar.mulShift ZMod.stdAddChar x) =
        ∑ t : ZMod p, chiP p t * ZMod.stdAddChar (t * x) := by
      unfold gaussSum
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [AddChar.mulShift_apply, mul_comm x t]
    rw [← h2, GP, ← h, ← mul_assoc, chiP_sq hx, one_mul]

/-- The quadratic Gauss sum `∑ ψ (t a²)`. -/
lemma sum_sq (hp2 : p ≠ 2) {t : ZMod p} (ht : t ≠ 0) :
    ∑ a : ZMod p, (ZMod.stdAddChar (t * a ^ 2) : ℂ) = chiP p t * GP p := by
  classical
  have h1 : ∑ a : ZMod p, (ZMod.stdAddChar (t * a ^ 2) : ℂ) =
      ∑ x : ZMod p, ∑ a ∈ Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x),
        (ZMod.stdAddChar (t * a ^ 2) : ℂ) :=
    (Finset.sum_fiberwise Finset.univ (fun a : ZMod p ↦ a ^ 2)
      (fun a ↦ (ZMod.stdAddChar (t * a ^ 2) : ℂ))).symm
  have h2 : ∀ x : ZMod p, ∑ a ∈ Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x),
      (ZMod.stdAddChar (t * a ^ 2) : ℂ) =
        chiP p x * ZMod.stdAddChar (x * t) + ZMod.stdAddChar (x * t) := by
    intro x
    have h3 : ∀ a ∈ Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x),
        (ZMod.stdAddChar (t * a ^ 2) : ℂ) = ZMod.stdAddChar (x * t) := by
      intro a ha
      rw [(Finset.mem_filter.mp ha).2, mul_comm]
    rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul]
    have h4 := quadraticChar_card_sqrts (ringChar_ne_two hp2) x
    have h5 : ({a : ZMod p | a ^ 2 = x}.toFinset) =
        Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x) := by
      ext a
      simp
    rw [h5] at h4
    have h6 : (((Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x)).card : ℕ) : ℂ) =
        chiP p x + 1 := by
      unfold chiP
      rw [MulChar.ringHomComp_apply]
      have h7 := congrArg (Int.cast : ℤ → ℂ) h4
      push_cast at h7
      rw [h7]
      simp
    rw [h6]
    ring
  rw [h1, Finset.sum_congr rfl fun x _ ↦ h2 x, Finset.sum_add_distrib, chiP_mul_GP hp2 t,
    AddChar.sum_mulShift t (ZMod.isPrimitive_stdAddChar p), if_neg ht, Nat.cast_zero, add_zero]

/-- The square of the Gauss sum modulo an odd prime. -/
lemma GS_prime_sq (hp2 : p ≠ 2) (k : ℤ) (hk : ¬ (p : ℤ) ∣ k) :
    GS p k ^ 2 = eps (p : ℤ) * (p : ℂ) := by
  have hk0 : (k : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have e : GS p k = chiP p (k : ZMod p) * GP p := by
    rw [← sum_sq hp2 hk0,
      ← sum_Ico_zmod p (fun a : ZMod p => (ZMod.stdAddChar ((k : ZMod p) * a ^ 2) : ℂ))]
    unfold GS
    refine Finset.sum_congr rfl fun r _ => ?_
    show eM p (k * r ^ 2) = ZMod.stdAddChar ((k : ZMod p) * (r : ZMod p) ^ 2)
    rw [← Int.cast_pow, ← Int.cast_mul, ZMod.stdAddChar_coe]
    rfl
  have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2
  have e2 : chiP p (-1) = eps (p : ℤ) := by
    unfold chiP eps
    rw [MulChar.ringHomComp_apply, quadraticChar_neg_one (ringChar_ne_two hp2), ZMod.card,
      ZMod.χ₄_nat_eq_if_mod_four, if_neg (by omega)]
    have h4 : ((p : ℤ) % 4 = 1) ↔ (p % 4 = 1) := by omega
    simp only [h4]
    split_ifs <;> simp
  rw [e, mul_pow, GP_sq hp2, pow_two, chiP_sq hk0, one_mul, e2]

end Prime

/-- The square of the Gauss sum modulo a power of an odd prime. -/
lemma GS_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (n : ℕ) (k : ℤ) (hk : ¬ (p : ℤ) ∣ k) :
    GS (p ^ n) k ^ 2 = eps ((p ^ n : ℕ) : ℤ) * ((p ^ n : ℕ) : ℂ) := by
  have hodd : Odd (p : ℤ) := by
    have h := hp.eq_two_or_odd.resolve_left hp2
    exact ⟨(p / 2 : ℕ), by omega⟩
  induction n using Nat.twoStepInduction with
  | zero =>
    have e : Finset.Ico (0 : ℤ) ((1 : ℕ) : ℤ) = {0} := by decide
    unfold GS
    rw [pow_zero, e]
    simp [eps, eM]
  | one =>
    have : Fact p.Prime := ⟨hp⟩
    rw [pow_one]
    exact GS_prime_sq hp2 k hk
  | more n ih0 _ =>
    rw [GS_pow_succ_succ hp hp2 n k hk, mul_pow, ih0]
    have he : eps ((p ^ (n + 2) : ℕ) : ℤ) = eps ((p ^ n : ℕ) : ℤ) := by
      have e : ((p ^ (n + 2) : ℕ) : ℤ) = ((p ^ n : ℕ) : ℤ) * ((p : ℤ) * (p : ℤ)) := by
        push_cast
        ring
      have ho : Odd (((p ^ n : ℕ) : ℤ)) := by
        push_cast
        exact hodd.pow
      rw [e, eps_mul ho (hodd.mul hodd), eps_mul hodd hodd, eps_mul_self, mul_one]
    rw [he]
    push_cast
    ring

/-- **The quadratic Gauss sum**: for odd `d` and `k` prime to `d`, the square of
`∑ e(k r² / d)` is `(-1 | d) d`. -/
theorem GS_sq (d : ℕ) (hodd : Odd d) :
    ∀ k : ℤ, IsCoprime k (d : ℤ) → GS d k ^ 2 = eps (d : ℤ) * (d : ℂ) := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    intro k hk
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) ((Nat.even_pow.mpr ⟨even_two, hn.ne'⟩))
    have hpk : ¬ (p : ℤ) ∣ k := by
      intro h
      have h1 : (p : ℤ) ∣ ((p ^ n : ℕ) : ℤ) := by
        push_cast
        exact dvd_pow_self _ hn.ne'
      have h2 : IsUnit (p : ℤ) := hk.isUnit_of_dvd' h h1
      rw [Int.ofNat_isUnit, Nat.isUnit_iff] at h2
      exact hp.one_lt.ne' h2
    exact GS_prime_pow hp hp2 n k hpk
  | zero => exact absurd hodd (by decide)
  | one =>
    intro k _
    have e : Finset.Ico (0 : ℤ) ((1 : ℕ) : ℤ) = {0} := by decide
    unfold GS
    rw [e]
    simp [eps, eM]
  | coprime a b ha hb hab iha ihb =>
    intro k hk
    have hoa : Odd a := (Nat.odd_mul.mp hodd).1
    have hob : Odd b := (Nat.odd_mul.mp hodd).2
    have hk' : IsCoprime k ((a : ℤ) * (b : ℤ)) := by
      have e : ((a * b : ℕ) : ℤ) = (a : ℤ) * b := by push_cast; ring
      rwa [e] at hk
    have hcab : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
    have h1 : IsCoprime (k * b) (a : ℤ) := (hk'.of_mul_right_left).mul_left hcab.symm
    have h2 : IsCoprime (k * a) (b : ℤ) := (hk'.of_mul_right_right).mul_left hcab
    have hoa' : Odd (a : ℤ) := by exact_mod_cast hoa
    have hob' : Odd (b : ℤ) := by exact_mod_cast hob
    rw [GS_mul (by omega) (by omega) hab, mul_pow, iha hoa (k * b) h1, ihb hob (k * a) h2]
    push_cast
    rw [eps_mul hoa' hob']
    ring

/- ## Stage 5: transformation of the theta series under the modular group -/

/-- A weight of period `m` has period `m * n`. -/
lemma Per.mul_right {m : ℕ} {w : ℤ → ℤ → ℂ} (hw : Per m w) (n : ℕ) : Per (m * n) w := by
  intro a b q
  have e : ((m * n : ℕ) : ℤ) * q = (m : ℤ) * (n * q) := by push_cast; ring
  rw [e]
  exact hw a b (n * q)

/-- The weight twisted by a Gaussian of modulus `n` has period `m * n`. -/
lemma Per.twist {m : ℕ} {w : ℤ → ℤ → ℂ} (hw : Per m w) {n : ℕ} (hn : 0 < n) (b : ℤ) :
    Per (m * n) (fun x y => w x y * eM n (b * (x ^ 2 + y ^ 2))) := by
  intro x y q
  have h := hw.mul_right n x y q
  constructor
  · have e : b * ((x + ((m * n : ℕ) : ℤ) * q) ^ 2 + y ^ 2) =
        b * (x ^ 2 + y ^ 2) + (n : ℤ) * (b * m * q * (2 * x + m * n * q)) := by
      push_cast
      ring
    show w (x + ((m * n : ℕ) : ℤ) * q) y * eM n (b * ((x + ((m * n : ℕ) : ℤ) * q) ^ 2 + y ^ 2)) =
      w x y * eM n (b * (x ^ 2 + y ^ 2))
    rw [h.1, e, eM_add_mul hn]
  · have e : b * (x ^ 2 + (y + ((m * n : ℕ) : ℤ) * q) ^ 2) =
        b * (x ^ 2 + y ^ 2) + (n : ℤ) * (b * m * q * (2 * y + m * n * q)) := by
      push_cast
      ring
    show w x (y + ((m * n : ℕ) : ℤ) * q) * eM n (b * (x ^ 2 + (y + ((m * n : ℕ) : ℤ) * q) ^ 2)) =
      w x y * eM n (b * (x ^ 2 + y ^ 2))
    rw [h.2, e, eM_add_mul hn]

/-- Translating the argument by a rational number twists the terms by a Gaussian. -/
lemma tt_add_rat {n : ℕ} (b : ℤ) (σ τ' : ℂ) (h : τ' = (b : ℂ) / n + σ) (p : ℤ × ℤ) :
    tt τ' p = eM n (b * (p.1 ^ 2 + p.2 ^ 2)) * tt σ p := by
  unfold tt
  rw [eM_eq_ee, mul_left_comm, ← ee_add, h]
  congr 2
  push_cast
  ring

/-- Translating the argument by a rational number twists the weight by a Gaussian. -/
lemma Th_add_rat {n : ℕ} (w : ℤ → ℤ → ℂ) (b : ℤ) (σ τ' : ℂ) (h : τ' = (b : ℂ) / n + σ) :
    Th w τ' = Th (fun x y => w x y * eM n (b * (x ^ 2 + y ^ 2))) σ := by
  unfold Th
  refine tsum_congr fun p => ?_
  rw [tt_add_rat b σ τ' h p]
  ring

/-- The theta series of a bounded weight decays exponentially at infinity. -/
lemma Th_decay {W : ℤ → ℤ → ℂ} {C : ℝ} (hC : ∀ x y : ℤ, ‖W x y‖ ≤ C) {τ : ℂ}
    (hτ : 1 ≤ τ.im) :
    ‖Th W τ‖ ≤ C * (∑' p : ℤ × ℤ, ‖tt I p‖) * Real.exp (-2 * π * (τ.im - 1)) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0)
  have hI : (0 : ℝ) < (I : ℂ).im := by simp
  have hs : HasSum (fun p : ℤ × ℤ => C * ‖tt I p‖ * Real.exp (-2 * π * (τ.im - 1)))
      (C * (∑' p : ℤ × ℤ, ‖tt I p‖) * Real.exp (-2 * π * (τ.im - 1))) :=
    (((summable_tt hI).norm.hasSum).mul_left C).mul_right _
  refine tsum_of_norm_bounded hs fun p => ?_
  rw [norm_mul, mul_assoc]
  refine mul_le_mul (hC _ _) ?_ (norm_nonneg _) hC0
  rw [norm_tt, norm_tt]
  by_cases hp : p.1 = 0 ∧ p.2 = 0
  · rw [hp.1, hp.2]
    simp
  · rw [mul_assoc ‖(p.1 : ℂ) + I * (p.2 : ℂ)‖, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg ((p.1 : ℂ) + I * (p.2 : ℂ)))
    rw [Real.exp_le_exp]
    have h1 : (1 : ℤ) ≤ p.1 ^ 2 + p.2 ^ 2 := by
      have h2 : 0 < p.1 ^ 2 + p.2 ^ 2 := by
        rcases not_and_or.mp hp with h | h
        · have := sq_pos_iff.mpr h
          have := sq_nonneg p.2
          linarith
        · have := sq_pos_iff.mpr h
          have := sq_nonneg p.1
          linarith
      linarith
    have h1' : (1 : ℝ) ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by exact_mod_cast h1
    simp only [I_im]
    have h3 : 0 < 2 * π := by positivity
    have h4 : 0 ≤ ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 - 1) * (τ.im - 1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith

/-- **Invariance of the theta series** under `Γ₀(4 m²)`: the transformation under a matrix
`[[a, b], [4 m² c, d]]` of determinant one with `d > 0`. -/
theorem Th_transform {m : ℕ} (hm : 0 < m) {φ : ℤ → ℤ → ℂ} (hφ : Per m φ)
    (hε : ∀ d : ℤ, IsCoprime d (m : ℤ) → ∀ x y : ℤ, φ (d * x) (d * y) = eps d * φ x y)
    (a b c d : ℤ) (hdet : a * d - b * (4 * (m : ℤ) ^ 2 * c) = 1) (hd : 0 < d) {τ τ' : ℂ}
    (hτ : 0 < τ.im) (hτ' : 0 < τ'.im)
    (h : τ' * ((4 * (m : ℂ) ^ 2 * c) * τ + d) = a * τ + b) :
    Th φ τ' = ((4 * (m : ℂ) ^ 2 * c) * τ + d) ^ 2 * Th φ τ := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = (n : ℤ) := ⟨d.toNat, (Int.toNat_of_nonneg hd.le).symm⟩
  have hn : 0 < n := by exact_mod_cast hd
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hτ0 : τ ≠ 0 := ne_zero_of_im_pos hτ
  have hdetC : (a : ℂ) * n - b * (4 * (m : ℂ) ^ 2 * c) = 1 := by
    have h1 := congrArg (Int.cast : ℤ → ℂ) hdet
    push_cast at h1
    exact h1
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = (4 * (m : ℂ) ^ 2 * c) * τ + ((n : ℤ) : ℂ) := ⟨_, rfl⟩
  rw [← hD] at h ⊢
  rw [Int.cast_natCast] at hD
  have hD0 : D ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    have h1 : (a : ℂ) * D - (4 * (m : ℂ) ^ 2 * c) * (a * τ + b) = 1 := by
      rw [hD]
      linear_combination hdetC
    rw [h0, ← h] at h1
    simp at h1
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℂ, σ = τ' - (b : ℂ) / n := ⟨_, rfl⟩
  have hσim : 0 < σ.im := by
    have e : (b : ℂ) / n = (((b : ℝ) / n : ℝ) : ℂ) := by push_cast; rfl
    rw [hσdef, Complex.sub_im, e, Complex.ofReal_im, sub_zero]
    exact hτ'
  have hσ : σ * (n * D) = τ := by
    have h1 : (τ' - (b : ℂ) / n) * (n * D) = (τ' * D) * n - b * D := by
      field_simp
    rw [hσdef, h1, h, hD]
    linear_combination τ * hdetC
  have hσ0 : σ ≠ 0 := ne_zero_of_im_pos hσim
  -- arithmetic
  have hcopZ : IsCoprime (n : ℤ) (m : ℤ) := ⟨a, -(4 * m * b * c), by linear_combination hdet⟩
  have hcop : Nat.Coprime m n := Nat.isCoprime_iff_coprime.mp hcopZ.symm
  have hodd : Odd n := by
    have h1 : Odd (a * (n : ℤ)) := ⟨2 * (b * (m : ℤ) ^ 2 * c), by linear_combination hdet⟩
    have h2 : Odd (n : ℤ) := (Int.odd_mul.mp h1).2
    exact_mod_cast h2
  have hk : IsCoprime (b * (m : ℤ) ^ 2) (n : ℤ) := ⟨-(4 * c), a, by linear_combination hdet⟩
  have hdvd : (n : ℤ) ∣ 4 * (b * (m : ℤ) ^ 2) * c + 1 := ⟨a, by linear_combination -hdet⟩
  have hG := GS_sq n hodd (b * (m : ℤ) ^ 2) hk
  have hεn : ∀ x y : ℤ, φ ((n : ℤ) * x) ((n : ℤ) * y) = eps (n : ℤ) * φ x y := hε n hcopZ
  -- the four steps
  have s1 : Th φ τ' = Th (fun x y => φ x y * eM n (b * (x ^ 2 + y ^ 2))) σ :=
    Th_add_rat φ b σ τ' (by rw [hσdef]; ring)
  have s2 := Th_inversion (Nat.mul_pos hm hn) (hφ.twist hn b) hσim
  have e1 : -1 / (4 * ((m * n : ℕ) : ℂ) ^ 2 * σ) =
      ((-c : ℤ) : ℂ) / n + -1 / (4 * (m : ℂ) ^ 2 * τ) := by
    have hσ' : σ = τ / (n * D) := by
      rw [eq_div_iff (mul_ne_zero hnC hD0)]
      exact hσ
    rw [hσ']
    push_cast
    field_simp
    rw [hD]
    ring
  have s3 : Th (FT (m * n) (fun x y => φ x y * eM n (b * (x ^ 2 + y ^ 2))))
      (-1 / (4 * ((m * n : ℕ) : ℂ) ^ 2 * σ)) =
        n * Th (FT m φ) (-1 / (4 * (m : ℂ) ^ 2 * τ)) := by
    unfold Th
    rw [← tsum_mul_left]
    refine tsum_congr fun p => ?_
    rw [tt_add_rat (-c) _ _ e1 p]
    have h1 := FT_twist hm hn hcop hφ (eps (n : ℤ)) hεn (eps_mul_self _) b c hdvd hG p.1 p.2
    rw [neg_mul]
    linear_combination tt (-1 / (4 * (m : ℂ) ^ 2 * τ)) p * h1
  have s4 := Th_inversion hm hφ hτ
  rw [s1, s2, s3, s4]
  have hτ2 : τ ^ 2 = σ ^ 2 * (n * D) ^ 2 := by
    rw [← hσ]
    ring
  rw [hτ2]
  push_cast
  field_simp

/-- **Decay at the cusps**: the theta series transformed by a matrix `[[a, b], [c, d]]` of
determinant one with `c > 0` decays exponentially. -/
theorem Th_cusp_pos {m : ℕ} (hm : 0 < m) {φ : ℤ → ℤ → ℂ} (hφ : Per m φ) (a b c d : ℤ)
    (hdet : a * d - b * c = 1) (hc : 0 < c) :
    ∃ K : ℝ, ∀ τ τ' : ℂ, 4 * (m : ℝ) ^ 2 ≤ τ.im → 0 < τ'.im →
      τ' * ((c : ℂ) * τ + d) = a * τ + b →
      ‖Th φ τ'‖ ≤ K * ‖(c : ℂ) * τ + d‖ ^ 2 *
        Real.exp (-2 * π * (τ.im / (4 * (m : ℝ) ^ 2) - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, c = (n : ℤ) := ⟨c.toNat, (Int.toNat_of_nonneg hc.le).symm⟩
  have hn : 0 < n := by exact_mod_cast hc
  obtain ⟨C, hC⟩ := FT_bounded (m * n) (fun x y => φ x y * eM n (a * (x ^ 2 + y ^ 2)))
  refine ⟨1 / (4 * (m : ℝ) ^ 3 * n) * (C * ∑' p : ℤ × ℤ, ‖tt I p‖), fun τ τ' hτ hτ' h => ?_⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdetC : (a : ℂ) * d - b * n = 1 := by
    have h1 := congrArg (Int.cast : ℤ → ℂ) hdet
    push_cast at h1
    exact h1
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = (((n : ℤ) : ℂ)) * τ + d := ⟨_, rfl⟩
  rw [← hD] at h ⊢
  rw [Int.cast_natCast] at hD
  have hD0 : D ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    have h1 : (a : ℂ) * D - n * (a * τ + b) = 1 := by
      rw [hD]
      linear_combination hdetC
    rw [h0, ← h] at h1
    simp at h1
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℂ, σ = τ' - (a : ℂ) / n := ⟨_, rfl⟩
  have hσim : 0 < σ.im := by
    have e : (a : ℂ) / n = (((a : ℝ) / n : ℝ) : ℂ) := by push_cast; rfl
    rw [hσdef, Complex.sub_im, e, Complex.ofReal_im, sub_zero]
    exact hτ'
  have hσ : σ * (n * D) = -1 := by
    have h1 : (τ' - (a : ℂ) / n) * (n * D) = (τ' * D) * n - a * D := by
      field_simp
    rw [hσdef, h1, h, hD]
    linear_combination -hdetC
  have hσ' : σ = -1 / (n * D) := by
    rw [eq_div_iff (mul_ne_zero hnC hD0)]
    exact hσ
  have s1 : Th φ τ' = Th (fun x y => φ x y * eM n (a * (x ^ 2 + y ^ 2))) σ :=
    Th_add_rat φ a σ τ' (by rw [hσdef]; ring)
  have s2 := Th_inversion (Nat.mul_pos hm hn) (hφ.twist hn a) hσim
  have e1 : -1 / (4 * ((m * n : ℕ) : ℂ) ^ 2 * σ) = D / (4 * (m : ℂ) ^ 2 * n) := by
    rw [hσ']
    push_cast
    field_simp
  have him : (D / (4 * (m : ℂ) ^ 2 * n)).im = τ.im / (4 * (m : ℝ) ^ 2) := by
    have e : D / (4 * (m : ℂ) ^ 2 * n) =
        ((1 / (4 * (m : ℝ) ^ 2) : ℝ) : ℂ) * τ + (((d : ℝ) / (4 * (m : ℝ) ^ 2 * n) : ℝ) : ℂ) := by
      rw [hD]
      push_cast
      field_simp
    rw [e, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
    ring
  have hge : 1 ≤ (D / (4 * (m : ℂ) ^ 2 * n)).im := by
    rw [him, le_div_iff₀ (by positivity)]
    linarith
  have s3 := Th_decay hC hge
  have e2 : ‖I / (4 * ((m * n : ℕ) : ℂ) ^ 3 * σ ^ 2)‖ = 1 / (4 * (m : ℝ) ^ 3 * n) * ‖D‖ ^ 2 := by
    have h1 : I / (4 * ((m * n : ℕ) : ℂ) ^ 3 * σ ^ 2) = I * D ^ 2 / (4 * (m : ℂ) ^ 3 * n) := by
      rw [hσ']
      push_cast
      field_simp
    rw [h1, norm_div, norm_mul, Complex.norm_I, one_mul, norm_pow, norm_mul, norm_mul, norm_pow,
      Complex.norm_natCast, Complex.norm_natCast]
    simp only [Complex.norm_ofNat]
    ring
  rw [s1, s2, e1, norm_mul, e2, him] at *
  calc 1 / (4 * (m : ℝ) ^ 3 * n) * ‖D‖ ^ 2 *
        ‖Th (FT (m * n) fun x y => φ x y * eM n (a * (x ^ 2 + y ^ 2))) (D / (4 * (m : ℂ) ^ 2 * n))‖
      ≤ 1 / (4 * (m : ℝ) ^ 3 * n) * ‖D‖ ^ 2 * (C * (∑' p : ℤ × ℤ, ‖tt I p‖) *
          Real.exp (-2 * π * (τ.im / (4 * (m : ℝ) ^ 2) - 1))) :=
        mul_le_mul_of_nonneg_left s3 (by positivity)
    _ = 1 / (4 * (m : ℝ) ^ 3 * n) * (C * ∑' p : ℤ × ℤ, ‖tt I p‖) * ‖D‖ ^ 2 *
          Real.exp (-2 * π * (τ.im / (4 * (m : ℝ) ^ 2) - 1)) := by ring

/-- **Decay at the cusps**, for a matrix with `c ≠ 0`. -/
theorem Th_cusp {m : ℕ} (hm : 0 < m) {φ : ℤ → ℤ → ℂ} (hφ : Per m φ) (a b c d : ℤ)
    (hdet : a * d - b * c = 1) (hc : c ≠ 0) :
    ∃ K : ℝ, ∀ τ τ' : ℂ, 4 * (m : ℝ) ^ 2 ≤ τ.im → 0 < τ'.im →
      τ' * ((c : ℂ) * τ + d) = a * τ + b →
      ‖Th φ τ'‖ ≤ K * ‖(c : ℂ) * τ + d‖ ^ 2 *
        Real.exp (-2 * π * (τ.im / (4 * (m : ℝ) ^ 2) - 1)) := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · obtain ⟨K, hK⟩ := Th_cusp_pos hm hφ (-a) (-b) (-c) (-d)
      (by rw [neg_mul_neg, neg_mul_neg]; exact hdet) (by linarith)
    refine ⟨K, fun τ τ' hτ hτ' h => ?_⟩
    have h' : τ' * (((-c : ℤ) : ℂ) * τ + ((-d : ℤ) : ℂ)) =
        ((-a : ℤ) : ℂ) * τ + ((-b : ℤ) : ℂ) := by
      push_cast
      linear_combination -h
    have h1 := hK τ τ' hτ hτ' h'
    have e : ‖((-c : ℤ) : ℂ) * τ + ((-d : ℤ) : ℂ)‖ = ‖(c : ℂ) * τ + d‖ := by
      rw [← norm_neg ((c : ℂ) * τ + d)]
      congr 1
      push_cast
      ring
    rwa [e] at h1
  · exact Th_cusp_pos hm hφ a b c d hdet hpos

/- ## Stage 6: the cusp form -/

open UpperHalfPlane hiding I
open ModularForm
open scoped MatrixGroups Manifold

/-- The theta series as a function on the upper half plane. -/
noncomputable def fTh (φ : ℤ → ℤ → ℂ) (τ : ℍ) : ℂ := 1 / 4 * Th φ (τ : ℂ)

/-- The theta series of a bounded weight is holomorphic on the upper half plane. -/
lemma differentiableOn_Th {φ : ℤ → ℤ → ℂ} (hb : ∃ C : ℝ, ∀ x y : ℤ, ‖φ x y‖ ≤ C) :
    DifferentiableOn ℂ (Th φ) {z : ℂ | 0 < z.im} := by
  obtain ⟨C, hC⟩ := hb
  intro z hz
  have hz' : 0 < z.im := hz
  have hT : 0 < z.im / 2 := by positivity
  have hU : IsOpen {w : ℂ | z.im / 2 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hzU : z ∈ {w : ℂ | z.im / 2 < w.im} := by
    show z.im / 2 < z.im
    linarith
  have hIim : (I * ((z.im / 2 : ℝ) : ℂ)).im = z.im / 2 := by simp
  have hI : 0 < (I * ((z.im / 2 : ℝ) : ℂ)).im := by rw [hIim]; exact hT
  have hdiff : DifferentiableOn ℂ (fun w : ℂ => ∑' p : ℤ × ℤ, φ p.1 p.2 * tt w p)
      {w : ℂ | z.im / 2 < w.im} := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun p : ℤ × ℤ => C * ‖tt (I * ((z.im / 2 : ℝ) : ℂ)) p‖)
      ((summable_tt hI).norm.mul_left C) (fun p => ?_) hU (fun p w hw => ?_)
    · unfold tt ee
      fun_prop
    · rw [norm_mul]
      refine mul_le_mul (hC _ _) (norm_tt_le ?_ p) (norm_nonneg _)
        ((norm_nonneg _).trans (hC 0 0))
      rw [hIim]
      exact le_of_lt hw
  exact (hdiff.differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt

/-- The theta series of a bounded weight is holomorphic. -/
lemma mdiff_fTh {φ : ℤ → ℤ → ℂ} (hb : ∃ C : ℝ, ∀ x y : ℤ, ‖φ x y‖ ≤ C) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fTh φ) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have h : DifferentiableOn ℂ (fun z : ℂ => 1 / 4 * Th φ z) {z : ℂ | 0 < z.im} :=
    (differentiableOn_Th hb).const_mul _
  refine h.congr fun z hz => ?_
  have hz' : 0 < z.im := hz
  simp only [Function.comp_apply, fTh]
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz']

/-- A function on the upper half plane bounded by a decaying exponential of the imaginary part
vanishes at infinity. -/
lemma isZero_of_exp_bound (g : ℍ → ℂ) (K A κ κ₀ : ℝ) (hκ : 0 < κ)
    (h : ∀ z : ℍ, A ≤ z.im → ‖g z‖ ≤ K * Real.exp (-κ * z.im + κ₀)) : IsZeroAtImInfty g := by
  rw [UpperHalfPlane.isZeroAtImInfty_iff]
  intro ε hε
  have hK : 0 < |K| + 1 := by positivity
  refine ⟨max A ((κ₀ - Real.log (ε / (|K| + 1))) / κ), fun z hz => ?_⟩
  have h1 := h z ((le_max_left _ _).trans hz)
  have h2 : (κ₀ - Real.log (ε / (|K| + 1))) / κ ≤ z.im := (le_max_right _ _).trans hz
  have h3 : -κ * z.im + κ₀ ≤ Real.log (ε / (|K| + 1)) := by
    rw [div_le_iff₀ hκ] at h2
    linarith
  have h4 : Real.exp (-κ * z.im + κ₀) ≤ ε / (|K| + 1) := by
    calc Real.exp (-κ * z.im + κ₀) ≤ Real.exp (Real.log (ε / (|K| + 1))) :=
          Real.exp_le_exp.mpr h3
      _ = ε / (|K| + 1) := Real.exp_log (by positivity)
  calc ‖g z‖ ≤ K * Real.exp (-κ * z.im + κ₀) := h1
    _ ≤ (|K| + 1) * Real.exp (-κ * z.im + κ₀) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        linarith [le_abs_self K]
    _ ≤ (|K| + 1) * (ε / (|K| + 1)) := mul_le_mul_of_nonneg_left h4 hK.le
    _ = ε := by field_simp

/-- The theta series of a bounded weight vanishes at infinity. -/
lemma fTh_zero {φ : ℤ → ℤ → ℂ} (hb : ∃ C : ℝ, ∀ x y : ℤ, ‖φ x y‖ ≤ C) :
    IsZeroAtImInfty (fTh φ) := by
  obtain ⟨C, hC⟩ := hb
  refine isZero_of_exp_bound (fTh φ) (1 / 4 * (C * ∑' p : ℤ × ℤ, ‖tt I p‖)) 1 (2 * π) (2 * π)
    (by positivity) fun z hz => ?_
  have h := Th_decay hC (τ := (z : ℂ)) hz
  have e : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  have e2 : -(2 * π) * z.im + 2 * π = -2 * π * ((z : ℂ).im - 1) := by
    rw [UpperHalfPlane.coe_im]
    ring
  unfold fTh
  rw [norm_mul, e, e2]
  calc 1 / 4 * ‖Th φ (z : ℂ)‖
      ≤ 1 / 4 * (C * (∑' p : ℤ × ℤ, ‖tt I p‖) * Real.exp (-2 * π * ((z : ℂ).im - 1))) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
    _ = 1 / 4 * (C * ∑' p : ℤ × ℤ, ‖tt I p‖) * Real.exp (-2 * π * ((z : ℂ).im - 1)) := by ring

lemma det_SL2 (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have h1 := γ.det_coe
  rw [Matrix.det_fin_two] at h1
  exact h1

lemma smul_rel (γ : SL(2, ℤ)) (z : ℍ) :
    ((γ • z : ℍ) : ℂ) * (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) =
      ((γ 0 0 : ℤ) : ℂ) * z + ((γ 0 1 : ℤ) : ℂ) := by
  have hden : ((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
    have h1 := UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) z
    simpa [denom] using h1
  have e : ((γ • z : ℍ) : ℂ) = (((γ 0 0 : ℤ) : ℂ) * z + ((γ 0 1 : ℤ) : ℂ)) /
      (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp
  rw [e, div_mul_cancel₀ _ hden]

lemma slash_fTh_apply (φ : ℤ → ℤ → ℂ) (γ : SL(2, ℤ)) (z : ℍ) :
    ((fTh φ) ∣[(2 : ℤ)] γ) z = 1 / 4 * Th φ ((γ • z : ℍ) : ℂ) *
      (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) ^ (-2 : ℤ) := by
  rw [ModularForm.SL_slash_apply]
  simp [denom, fTh]

/-- The theta series vanishes at all cusps. -/
lemma fTh_slash_zero {m : ℕ} (hm : 0 < m) {φ : ℤ → ℤ → ℂ} (hφ : Per m φ) (γ : SL(2, ℤ)) :
    IsZeroAtImInfty ((fTh φ) ∣[(2 : ℤ)] γ) := by
  by_cases hc : γ 1 0 = 0
  · rw [ModularForm.SL_slash]
    refine UpperHalfPlane.IsZeroAtImInfty.slash 2 ?_ (fTh_zero (hφ.bounded hm))
    simp [hc]
  · obtain ⟨K, hK⟩ := Th_cusp hm hφ (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) (det_SL2 γ) hc
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    refine isZero_of_exp_bound _ (1 / 4 * K) (4 * (m : ℝ) ^ 2) (2 * π / (4 * (m : ℝ) ^ 2))
      (2 * π) (by positivity) fun z hz => ?_
    have hden : ((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
      have h1 := UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) z
      simpa [denom] using h1
    have hpos : 0 < ‖((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)‖ := norm_pos_iff.mpr hden
    have h1 := hK (z : ℂ) ((γ • z : ℍ) : ℂ) hz (γ • z).im_pos (smul_rel γ z)
    have e : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    have e2 : -(2 * π / (4 * (m : ℝ) ^ 2)) * z.im + 2 * π =
        -2 * π * ((z : ℂ).im / (4 * (m : ℝ) ^ 2) - 1) := by
      rw [UpperHalfPlane.coe_im]
      ring
    rw [slash_fTh_apply, norm_mul, norm_mul, e, norm_zpow, zpow_neg, e2]
    have e3 : ‖((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)‖ ^ (2 : ℤ) =
        ‖((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)‖ ^ 2 := by norm_cast
    rw [e3]
    calc 1 / 4 * ‖Th φ ((γ • z : ℍ) : ℂ)‖ * (‖((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)‖ ^ 2)⁻¹
        ≤ 1 / 4 * (K * ‖((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)‖ ^ 2 *
            Real.exp (-2 * π * ((z : ℂ).im / (4 * (m : ℝ) ^ 2) - 1))) *
            (‖((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)‖ ^ 2)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 1 / 4 * K * Real.exp (-2 * π * ((z : ℂ).im / (4 * (m : ℝ) ^ 2) - 1)) := by
          field_simp

/-- The theta series is invariant under `Γ₀(4 m²)` in weight two. -/
lemma fTh_slash {m : ℕ} (hm : 0 < m) {φ : ℤ → ℤ → ℂ} (hφ : Per m φ)
    (hε : ∀ d : ℤ, IsCoprime d (m : ℤ) → ∀ x y : ℤ, φ (d * x) (d * y) = eps d * φ x y)
    (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 (4 * m ^ 2)) :
    (fTh φ) ∣[(2 : ℤ)] γ = fTh φ := by
  funext z
  have hdet := det_SL2 γ
  obtain ⟨c, hc⟩ : ((4 * m ^ 2 : ℕ) : ℤ) ∣ γ 1 0 := by
    rw [CongruenceSubgroup.Gamma0_mem] at hγ
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγ
  have hc' : γ 1 0 = 4 * (m : ℤ) ^ 2 * c := by
    rw [hc]
    push_cast
    ring
  have hden : ((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
    have h1 := UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) z
    simpa [denom] using h1
  have hrel := smul_rel γ z
  have hcC : ((γ 1 0 : ℤ) : ℂ) = 4 * (m : ℂ) ^ 2 * c := by
    rw [hc']
    push_cast
    ring
  have key : Th φ ((γ • z : ℍ) : ℂ) =
      (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) ^ 2 * Th φ (z : ℂ) := by
    rcases lt_trichotomy (γ 1 1) 0 with hd | hd | hd
    · have h1 := Th_transform hm hφ hε (-(γ 0 0)) (-(γ 0 1)) (-c) (-(γ 1 1))
        (by linear_combination hdet + γ 0 1 * hc') (by linarith) z.im_pos (γ • z).im_pos
        (by
          rw [hcC] at hrel
          push_cast
          linear_combination -hrel)
      rw [h1, hcC]
      push_cast
      ring
    · exfalso
      rw [hd, hc'] at hdet
      have h4 : (4 : ℤ) ∣ 1 := ⟨-(γ 0 1 * (m : ℤ) ^ 2 * c), by linear_combination -hdet⟩
      exact absurd h4 (by decide)
    · have h1 := Th_transform hm hφ hε (γ 0 0) (γ 0 1) c (γ 1 1)
        (by linear_combination hdet + γ 0 1 * hc') hd z.im_pos (γ • z).im_pos
        (by
          rw [hcC] at hrel
          exact hrel)
      rw [h1, hcC]
  rw [slash_fTh_apply, key]
  unfold fTh
  have e : (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) ^ (-2 : ℤ) =
      ((((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) ^ 2)⁻¹ := by
    rw [zpow_neg]
    norm_cast
  rw [e]
  field_simp

/-- The cusp form of weight two and level `Γ₀(4 m²)` attached to the weight `φ`. -/
noncomputable def cuspTh {m : ℕ} (hm : 0 < m) {φ : ℤ → ℤ → ℂ} (hφ : Per m φ)
    (hε : ∀ d : ℤ, IsCoprime d (m : ℤ) → ∀ x y : ℤ, φ (d * x) (d * y) = eps d * φ x y) :
    CuspForm ((CongruenceSubgroup.Gamma0 (4 * m ^ 2)).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2
    where
  toFun := fTh φ
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact fTh_slash hm hφ hε γ hγ
  holo' := mdiff_fTh (hφ.bounded hm)
  zero_at_cusps' := by
    intro c hc
    have : NeZero (4 * m ^ 2) := ⟨by positivity⟩
    have hc' := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc']
    intro γ _
    exact fTh_slash_zero hm hφ γ

/-- The coefficients of the theta series. -/
noncomputable def coeffTh (φ : ℤ → ℤ → ℂ) (n : ℕ) : ℂ :=
  (∑' p : ℤ × ℤ, if p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) then
    φ p.1 p.2 * ((p.1 : ℂ) + I * (p.2 : ℂ)) else 0) / 4

/-- The expansion of the theta series in powers of `exp (2 π i τ)`. -/
lemma hasSum_coeffTh {φ : ℤ → ℤ → ℂ} (hb : ∃ C : ℝ, ∀ x y : ℤ, ‖φ x y‖ ≤ C) (τ : ℍ) :
    HasSum (fun n : ℕ => coeffTh φ n • Function.Periodic.qParam 1 (τ : ℂ) ^ n) (fTh φ τ) := by
  classical
  have h0 : HasSum (fun p : ℤ × ℤ => φ p.1 p.2 * tt (τ : ℂ) p) (Th φ τ) :=
    (summable_Th hb τ.im_pos).hasSum
  have h1 := h0.tsum_fiberwise (fun p : ℤ × ℤ => (p.1 ^ 2 + p.2 ^ 2).toNat)
  have h2 := h1.mul_left (1 / 4 : ℂ)
  refine h2.congr_fun fun n => ?_
  rw [tsum_subtype ((fun p : ℤ × ℤ => (p.1 ^ 2 + p.2 ^ 2).toNat) ⁻¹' {n})
    (fun p : ℤ × ℤ => φ p.1 p.2 * tt (τ : ℂ) p)]
  have key : ∀ p : ℤ × ℤ,
      (((fun p : ℤ × ℤ => (p.1 ^ 2 + p.2 ^ 2).toNat) ⁻¹' {n}).indicator
        (fun p : ℤ × ℤ => φ p.1 p.2 * tt (τ : ℂ) p)) p =
      (if p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) then φ p.1 p.2 * ((p.1 : ℂ) + I * (p.2 : ℂ)) else 0) *
        Function.Periodic.qParam 1 (τ : ℂ) ^ n := by
    intro p
    have hnn : 0 ≤ p.1 ^ 2 + p.2 ^ 2 := by positivity
    by_cases h : p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)
    · have hmem : p ∈ (fun p : ℤ × ℤ => (p.1 ^ 2 + p.2 ^ 2).toNat) ⁻¹' {n} := by
        show (p.1 ^ 2 + p.2 ^ 2).toNat = n
        rw [h, Int.toNat_natCast]
      rw [Set.indicator_of_mem hmem, if_pos h]
      have e : tt (τ : ℂ) p = ((p.1 : ℂ) + I * (p.2 : ℂ)) *
          Function.Periodic.qParam 1 (τ : ℂ) ^ n := by
        unfold tt ee Function.Periodic.qParam
        rw [← Complex.exp_nat_mul]
        congr 2
        have h3 : (p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 = (n : ℂ) := by exact_mod_cast h
        rw [h3]
        simp
        ring
      rw [e]
      ring
    · have hmem : p ∉ (fun p : ℤ × ℤ => (p.1 ^ 2 + p.2 ^ 2).toNat) ⁻¹' {n} := by
        intro hp
        apply h
        have h3 : (p.1 ^ 2 + p.2 ^ 2).toNat = n := hp
        rw [← h3, Int.toNat_of_nonneg hnn]
      rw [Set.indicator_of_notMem hmem, if_neg h, zero_mul]
  rw [tsum_congr key, tsum_mul_right]
  unfold coeffTh
  rw [smul_eq_mul]
  ring

/-- Gaussian integers as pairs of integers. -/
def gaussEquiv : GaussianInt ≃ ℤ × ℤ where
  toFun z := (z.re, z.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The theta series is a cusp form.** For a character of the Gaussian integers modulo `m`
whose restriction to the rational integers prime to `m` is the quadratic character modulo `4`,
the theta series `(1/4) ∑ χ(z) z q ^ N(z)` is a cusp form of weight two and level `Γ₀(4 m²)`. -/
theorem theta_cuspForm_level (m : ℕ) (hm : 0 < m)
    (χ : MulChar (GaussianInt ⧸ Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) ℂ)
    (hint : ∀ k : ℤ,
      IsUnit (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
        (k : GaussianInt)) →
      χ (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
        (k : GaussianInt)) = if k % 4 = 1 then 1 else -1) :
    ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 (4 * m ^ 2)).map
        (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n =
          (∑' z : GaussianInt, if z.norm = (n : ℤ) then
            χ (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) z) *
              GaussianInt.toComplex z else 0) / 4 := by
  classical
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℤ → ℤ → ℂ, φ = fun x y =>
      χ (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
        (⟨x, y⟩ : GaussianInt)) := ⟨_, rfl⟩
  have hφ : Per m φ := by
    intro a b k
    rw [hφdef]
    constructor
    · show χ (Ideal.Quotient.mk _ (⟨a + m * k, b⟩ : GaussianInt)) =
        χ (Ideal.Quotient.mk _ (⟨a, b⟩ : GaussianInt))
      congr 1
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨⟨k, 0⟩, by ext <;> simp⟩
    · show χ (Ideal.Quotient.mk _ (⟨a, b + m * k⟩ : GaussianInt)) =
        χ (Ideal.Quotient.mk _ (⟨a, b⟩ : GaussianInt))
      congr 1
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨⟨0, k⟩, by ext <;> simp⟩
  have hε : ∀ d : ℤ, IsCoprime d (m : ℤ) → ∀ x y : ℤ, φ (d * x) (d * y) = eps d * φ x y := by
    intro d hd x y
    obtain ⟨u, v, huv⟩ := hd
    have hunit : IsUnit (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
        (d : GaussianInt)) := by
      refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ (u : GaussianInt)) ?_
      rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq,
        Ideal.mem_span_singleton]
      refine ⟨(-v : ℤ), ?_⟩
      have h1 := congrArg (Int.cast : ℤ → GaussianInt) huv
      push_cast at h1
      push_cast
      linear_combination h1
    rw [hφdef]
    show χ (Ideal.Quotient.mk _ (⟨d * x, d * y⟩ : GaussianInt)) =
      eps d * χ (Ideal.Quotient.mk _ (⟨x, y⟩ : GaussianInt))
    rw [← Zsqrtd.smul_val, map_mul, map_mul, hint d hunit]
    rfl
  refine ⟨cuspTh hm hφ hε, fun n => ?_⟩
  have hper : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 (4 * m ^ 2)).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples 1
  have h1 := ModularFormClass.qExpansion_coeff_unique (c := coeffTh φ) one_pos hper
    (f := cuspTh hm hφ hε) (fun τ => hasSum_coeffTh (hφ.bounded hm) τ) n
  rw [← h1]
  unfold coeffTh
  congr 1
  rw [← gaussEquiv.tsum_eq]
  refine tsum_congr fun z => ?_
  have e1 : (gaussEquiv z).1 ^ 2 + (gaussEquiv z).2 ^ 2 = z.norm := by
    show z.re ^ 2 + z.im ^ 2 = z.norm
    rw [Zsqrtd.norm_def]
    ring
  have e2 : φ (gaussEquiv z).1 (gaussEquiv z).2 =
      χ (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) z) := by
    rw [hφdef]
    rfl
  have e3 : (((gaussEquiv z).1 : ℂ) + I * ((gaussEquiv z).2 : ℂ)) = GaussianInt.toComplex z := by
    rw [GaussianInt.toComplex_def]
    show ((z.re : ℂ) + I * (z.im : ℂ)) = (z.re : ℂ) + (z.im : ℂ) * I
    ring
  rw [e1, e2, e3]

end OMAStep

namespace OMAStepB

/-- The primes dividing the level `4 m ^ 2` are the primes dividing `m`, when `4 ∣ m`. -/
theorem prime_dvd_level {m : ℕ} (h4 : 4 ∣ m) (p : ℕ) (hp : p.Prime) : p ∣ 4 * m ^ 2 ↔ p ∣ m := by
  constructor
  · intro h
    rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h1
    · have h22 : p ∣ 2 ^ 2 := by
        rw [show (2 : ℕ) ^ 2 = 4 by norm_num]
        exact h1
      have h2 : p ∣ 2 := hp.dvd_of_dvd_pow h22
      exact h2.trans ((by norm_num : (2 : ℕ) ∣ 4).trans h4)
    · exact hp.dvd_of_dvd_pow h1
  · intro h
    exact Dvd.dvd.mul_left (h.trans (dvd_pow_self m two_ne_zero)) 4

/-- The theta series of the character is a cusp form on `Γ₀(N)` for a level `N` with the same prime
divisors as `m`. -/
theorem theta_level (m : ℕ) (hm : 0 < m) (h4 : 4 ∣ m)
    (χ : MulChar (GaussianInt ⧸ Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) ℂ)
    (hint : ∀ k : ℤ,
      IsUnit (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
        (k : GaussianInt)) →
      χ (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
        (k : GaussianInt)) = if k % 4 = 1 then 1 else -1) :
    ∃ N : ℕ, 0 < N ∧ (∀ p : ℕ, p.Prime → (p ∣ N ↔ p ∣ m)) ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n =
          (∑' z : GaussianInt, if z.norm = (n : ℤ) then
            χ (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) z) *
              GaussianInt.toComplex z else 0) / 4 :=
  ⟨4 * m ^ 2, by positivity, fun p hp => prime_dvd_level h4 p hp,
    OMAStep.theta_cuspForm_level m hm χ hint⟩

end OMAStepB

theorem LaplaceCMModel.gaussian : LaplaceCMModel.H2 :=
  OMAStepA.main_of_theta (fun m hm h4 χ _ hint => OMAStepB.theta_level m hm h4 χ hint)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7228037465ed5627b50dadee03aecc5d05c1429/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2.H2.R1.H1.lean (via LTS Wiki)

/-
Proof of `WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2.H2.R1.H1`:
Modularity of all `j = 0` elliptic curves `y² = x³ + B` (`∀ B ∈ ℤ, B ≠ 0`) via Eisenstein CM
sextic Hecke characters and diagonal weight-2 cusp forms on `Γ₀(12 m²)`.

Credit: @rorcores (1D Jacobi theta / Gauss sum helpers), @7fff-zip (Eisenstein `ℤ[ω]`
arithmetic, cubic reciprocity & Jacobi-Williams supplement, sextic Hecke character,
and diagonal `Γ₀(12 m²)` theta cusp form).
-/


namespace OMAThetaStep

open Complex Real

/- ## Stage 1: inversion formula with characteristic, from the Jacobi theta function -/

/-- The series of the Gaussians shifted by `a`. -/
lemma hasSum_P0 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun n : ℤ => cexp (π * I * ((n : ℂ) + a) ^ 2 * w))
      (cexp (π * I * a ^ 2 * w) * jacobiTheta₂ (a * w) w) := by
  have h := (hasSum_jacobiTheta₂_term (a * w) hw).mul_left (cexp (π * I * a ^ 2 * w))
  refine h.congr_fun fun n => ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  ring

/-- The series of the Gaussians shifted by `a`, with a linear factor. -/
lemma hasSum_P1 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun n : ℤ => ((n : ℂ) + a) * cexp (π * I * ((n : ℂ) + a) ^ 2 * w))
      (cexp (π * I * a ^ 2 * w) *
        (jacobiTheta₂' (a * w) w / (2 * π * I) + a * jacobiTheta₂ (a * w) w)) := by
  have h1 := (hasSum_jacobiTheta₂'_term (a * w) hw).div_const (2 * π * I)
  have h0 := (hasSum_jacobiTheta₂_term (a * w) hw).mul_left a
  have h := (h1.add h0).mul_left (cexp (π * I * a ^ 2 * w))
  refine h.congr_fun fun n => ?_
  have hpi : (2 * (π : ℂ) * I) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [jacobiTheta₂'_term, jacobiTheta₂_term]
  have e : cexp (π * I * ((n : ℂ) + a) ^ 2 * w) =
      cexp (π * I * a ^ 2 * w) * cexp (2 * π * I * n * (a * w) + π * I * n ^ 2 * w) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [e]
  field_simp

/-- The dual series. -/
lemma hasSum_Q0 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun k : ℤ => cexp (2 * π * I * k * a + π * I * (k : ℂ) ^ 2 * w))
      (jacobiTheta₂ a w) :=
  hasSum_jacobiTheta₂_term a hw

/-- The dual series with a linear factor. -/
lemma hasSum_Q1 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun k : ℤ => (k : ℂ) * cexp (2 * π * I * k * a + π * I * (k : ℂ) ^ 2 * w))
      (jacobiTheta₂' a w / (2 * π * I)) := by
  have h1 := (hasSum_jacobiTheta₂'_term a hw).div_const (2 * π * I)
  refine h1.congr_fun fun k => ?_
  have hpi : (2 * (π : ℂ) * I) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [jacobiTheta₂'_term, jacobiTheta₂_term]
  field_simp

lemma ne_zero_of_im_pos {w : ℂ} (hw : 0 < w.im) : w ≠ 0 := by
  rintro rfl
  simp at hw

lemma im_neg_one_div_pos {w : ℂ} (hw : 0 < w.im) : 0 < (-1 / w).im := by
  rw [div_eq_mul_inv, neg_one_mul, neg_im, inv_im, neg_div, neg_neg]
  exact div_pos hw (normSq_pos.mpr (ne_zero_of_im_pos hw))

/-- Functional equation, without linear factor. -/
lemma fe_P0 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    cexp (π * I * a ^ 2 * w) * jacobiTheta₂ (a * w) w =
      1 / (-I * w) ^ (1 / 2 : ℂ) * jacobiTheta₂ a (-1 / w) := by
  have hw0 : w ≠ 0 := ne_zero_of_im_pos hw
  rw [jacobiTheta₂_functional_equation (a * w) w]
  have e1 : a * w / w = a := by field_simp
  have e2 : -π * I * (a * w) ^ 2 / w = -(π * I * a ^ 2 * w) := by field_simp
  rw [e1, e2, Complex.exp_neg]
  have hne : cexp (π * I * a ^ 2 * w) ≠ 0 := Complex.exp_ne_zero _
  field_simp

/-- Functional equation, with linear factor. -/
lemma fe_P1 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    cexp (π * I * a ^ 2 * w) *
        (jacobiTheta₂' (a * w) w / (2 * π * I) + a * jacobiTheta₂ (a * w) w) =
      1 / (-I * w) ^ (1 / 2 : ℂ) * (1 / w) * (jacobiTheta₂' a (-1 / w) / (2 * π * I)) := by
  have hw0 : w ≠ 0 := ne_zero_of_im_pos hw
  have hpi : (2 * (π : ℂ) * I) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [jacobiTheta₂'_functional_equation (a * w) w, jacobiTheta₂_functional_equation (a * w) w]
  have e1 : a * w / w = a := by field_simp
  have e2 : -π * I * (a * w) ^ 2 / w = -(π * I * a ^ 2 * w) := by field_simp
  rw [e1, e2, Complex.exp_neg]
  have hne : cexp (π * I * a ^ 2 * w) ≠ 0 := Complex.exp_ne_zero _
  field_simp
  ring

lemma sqrt_mul_sqrt {w : ℂ} (hw : 0 < w.im) :
    (-I * w) ^ (1 / 2 : ℂ) * (-I * w) ^ (1 / 2 : ℂ) = -I * w := by
  have h : -I * w ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (ne_zero_of_im_pos hw)
  rw [← Complex.cpow_add _ _ h]
  norm_num

/-- The dual side of the inversion formula. -/
lemma inversion_R (a₁ a₂ : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun p : ℤ × ℤ => ((p.1 : ℂ) + I * (p.2 : ℂ)) *
        cexp (2 * π * I * ((p.1 : ℂ) * a₁ + (p.2 : ℂ) * a₂) +
          π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * w))
      (jacobiTheta₂' a₁ w / (2 * π * I) * jacobiTheta₂ a₂ w +
          I * (jacobiTheta₂ a₁ w * (jacobiTheta₂' a₂ w / (2 * π * I)))) := by
  have q0₁ := hasSum_Q0 a₁ hw
  have q0₂ := hasSum_Q0 a₂ hw
  have q1₁ := hasSum_Q1 a₁ hw
  have q1₂ := hasSum_Q1 a₂ hw
  have n0₁ := q0₁.summable.norm
  have n0₂ := q0₂.summable.norm
  have n1₁ := q1₁.summable.norm
  have n1₂ := q1₂.summable.norm
  have s1 := summable_mul_of_summable_norm n1₁ n0₂
  have s2 := summable_mul_of_summable_norm n0₁ n1₂
  have hR1 := q1₁.mul q0₂ s1
  have hR2 := (q0₁.mul q1₂ s2).mul_left I
  have hR := hR1.add hR2
  refine hR.congr_fun fun p => ?_
  have e : cexp (2 * π * I * ((p.1 : ℂ) * a₁ + (p.2 : ℂ) * a₂) +
        π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * w) =
      cexp (2 * π * I * p.1 * a₁ + π * I * (p.1 : ℂ) ^ 2 * w) *
        cexp (2 * π * I * p.2 * a₂ + π * I * (p.2 : ℂ) ^ 2 * w) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [e]
  ring

/-- The direct side of the inversion formula. -/
lemma inversion_L (a₁ a₂ : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun p : ℤ × ℤ => (((p.1 : ℂ) + a₁) + I * ((p.2 : ℂ) + a₂)) *
        cexp (π * I * (((p.1 : ℂ) + a₁) ^ 2 + ((p.2 : ℂ) + a₂) ^ 2) * w))
      (cexp (π * I * a₁ ^ 2 * w) *
            (jacobiTheta₂' (a₁ * w) w / (2 * π * I) + a₁ * jacobiTheta₂ (a₁ * w) w) *
          (cexp (π * I * a₂ ^ 2 * w) * jacobiTheta₂ (a₂ * w) w) +
        I * (cexp (π * I * a₁ ^ 2 * w) * jacobiTheta₂ (a₁ * w) w *
          (cexp (π * I * a₂ ^ 2 * w) *
            (jacobiTheta₂' (a₂ * w) w / (2 * π * I) + a₂ * jacobiTheta₂ (a₂ * w) w)))) := by
  have p0₁ := hasSum_P0 a₁ hw
  have p0₂ := hasSum_P0 a₂ hw
  have p1₁ := hasSum_P1 a₁ hw
  have p1₂ := hasSum_P1 a₂ hw
  have n0₁ := p0₁.summable.norm
  have n0₂ := p0₂.summable.norm
  have n1₁ := p1₁.summable.norm
  have n1₂ := p1₂.summable.norm
  have s1 := summable_mul_of_summable_norm n1₁ n0₂
  have s2 := summable_mul_of_summable_norm n0₁ n1₂
  have hL1 := p1₁.mul p0₂ s1
  have hL2 := (p0₁.mul p1₂ s2).mul_left I
  have hL := hL1.add hL2
  refine hL.congr_fun fun p => ?_
  have e : cexp (π * I * (((p.1 : ℂ) + a₁) ^ 2 + ((p.2 : ℂ) + a₂) ^ 2) * w) =
      cexp (π * I * ((p.1 : ℂ) + a₁) ^ 2 * w) * cexp (π * I * ((p.2 : ℂ) + a₂) ^ 2 * w) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [e]
  ring

/-- The algebraic identity between the two sides. -/
lemma inversion_key (A₁ A₂ B₁ B₂ s w : ℂ) (hs : s * s = -I * w) (hw0 : w ≠ 0) :
    (1 / s * (1 / w) * B₁) * (1 / s * A₂) + I * ((1 / s * A₁) * (1 / s * (1 / w) * B₂)) =
      I / w ^ 2 * (B₁ * A₂ + I * (A₁ * B₂)) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hs
    exact (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hw0) hs.symm
  have e : 1 / s * (1 / s) = I / w := by
    rw [one_div_mul_one_div, hs,
      div_eq_div_iff (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hw0) hw0]
    linear_combination w * Complex.I_sq
  calc (1 / s * (1 / w) * B₁) * (1 / s * A₂) + I * ((1 / s * A₁) * (1 / s * (1 / w) * B₂))
      = (1 / s * (1 / s)) * (1 / w) * (B₁ * A₂ + I * (A₁ * B₂)) := by ring
    _ = I / w ^ 2 * (B₁ * A₂ + I * (A₁ * B₂)) := by
        rw [e]
        field_simp

/-- **Inversion formula with characteristic**, two-dimensional, weight one. -/
theorem inversion_char (a₁ a₂ : ℂ) {w : ℂ} (hw : 0 < w.im) :
    ∃ R : ℂ,
      HasSum (fun p : ℤ × ℤ => ((p.1 : ℂ) + I * (p.2 : ℂ)) *
        cexp (2 * π * I * ((p.1 : ℂ) * a₁ + (p.2 : ℂ) * a₂) +
          π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * (-1 / w))) R ∧
      HasSum (fun p : ℤ × ℤ => (((p.1 : ℂ) + a₁) + I * ((p.2 : ℂ) + a₂)) *
        cexp (π * I * (((p.1 : ℂ) + a₁) ^ 2 + ((p.2 : ℂ) + a₂) ^ 2) * w)) (I / w ^ 2 * R) := by
  have hw' := im_neg_one_div_pos hw
  have hw0 : w ≠ 0 := ne_zero_of_im_pos hw
  refine ⟨_, inversion_R a₁ a₂ hw', ?_⟩
  have h := inversion_L a₁ a₂ hw
  rw [fe_P0 a₁ hw, fe_P0 a₂ hw, fe_P1 a₁ hw, fe_P1 a₂ hw] at h
  rw [inversion_key _ _ _ _ _ _ (sqrt_mul_sqrt hw) hw0] at h
  exact h

/- ## Stage 2: theta series with periodic weights -/

/-- `e(x) = exp(2 pi i x)`. -/
noncomputable def ee (x : ℂ) : ℂ := cexp (2 * π * I * x)

/-- The additive character `j ↦ exp (2 π i j / M)` of the integers. -/
noncomputable def eM (M : ℕ) (j : ℤ) : ℂ := cexp (2 * π * I * j / M)

/-- The term of the weight one theta series. -/
noncomputable def tt (σ : ℂ) (p : ℤ × ℤ) : ℂ :=
  ((p.1 : ℂ) + I * (p.2 : ℂ)) * ee (((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * σ)

/-- The weight one theta series with weights `w`. -/
noncomputable def Th (w : ℤ → ℤ → ℂ) (σ : ℂ) : ℂ := ∑' p : ℤ × ℤ, w p.1 p.2 * tt σ p

/-- The finite Fourier transform of a weight on `(ℤ/M)²`. -/
noncomputable def FT (M : ℕ) (f : ℤ → ℤ → ℂ) (k l : ℤ) : ℂ :=
  ∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M, f r s * eM M (r * k + s * l)

/-- Weights that are periodic of period `M` in each variable. -/
def Per (M : ℕ) (f : ℤ → ℤ → ℂ) : Prop :=
  ∀ a b q : ℤ, f (a + M * q) b = f a b ∧ f a (b + M * q) = f a b

lemma ee_add (x y : ℂ) : ee (x + y) = ee x * ee y := by
  unfold ee
  rw [← Complex.exp_add]
  congr 1
  ring

lemma norm_ee (x : ℂ) : ‖ee x‖ = Real.exp (-2 * π * x.im) := by
  unfold ee
  rw [Complex.norm_exp]
  congr 1
  have e : 2 * (π : ℂ) * I * x = ((2 * π : ℝ) : ℂ) * (I * x) := by push_cast; ring
  rw [e, Complex.re_ofReal_mul]
  simp

lemma eM_add (M : ℕ) (i j : ℤ) : eM M (i + j) = eM M i * eM M j := by
  unfold eM
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eM_mul_self {M : ℕ} (hM : 0 < M) (q : ℤ) : eM M ((M : ℤ) * q) = 1 := by
  unfold eM
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have e : 2 * (π : ℂ) * I * (((M : ℤ) * q : ℤ) : ℂ) / M = (q : ℂ) * (2 * π * I) := by
    push_cast
    field_simp
  rw [e, Complex.exp_int_mul_two_pi_mul_I]

lemma eM_add_mul {M : ℕ} (hM : 0 < M) (j q : ℤ) : eM M (j + (M : ℤ) * q) = eM M j := by
  rw [eM_add, eM_mul_self hM, mul_one]

lemma eM_scale_right {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (j : ℤ) :
    eM (m * n) ((n : ℤ) * j) = eM m j := by
  unfold eM
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  congr 1
  push_cast
  field_simp

lemma eM_scale_left {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (j : ℤ) :
    eM (m * n) ((m : ℤ) * j) = eM n j := by
  unfold eM
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  congr 1
  push_cast
  field_simp

lemma norm_eM (M : ℕ) (j : ℤ) : ‖eM M j‖ = 1 := by
  unfold eM
  have e : 2 * (π : ℂ) * I * (j : ℂ) / M = ((2 * π * j / M : ℝ) : ℂ) * I := by push_cast; ring
  rw [e, Complex.norm_exp_ofReal_mul_I]

lemma eM_eq_ee (M : ℕ) (j : ℤ) : eM M j = ee ((j : ℂ) / M) := by
  unfold eM ee
  congr 1
  ring

/-- The norm of the term of the theta series. -/
lemma norm_tt (σ : ℂ) (p : ℤ × ℤ) :
    ‖tt σ p‖ = ‖(p.1 : ℂ) + I * (p.2 : ℂ)‖ *
      Real.exp (-2 * π * (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * σ.im)) := by
  unfold tt
  rw [norm_mul, norm_ee]
  congr 3
  have e : ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * σ = (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 : ℝ) : ℂ) * σ := by
    push_cast
    ring
  rw [e, Complex.im_ofReal_mul]

/-- The norm of the term decreases with the imaginary part. -/
lemma norm_tt_le {σ σ' : ℂ} (h : σ.im ≤ σ'.im) (p : ℤ × ℤ) : ‖tt σ' p‖ ≤ ‖tt σ p‖ := by
  rw [norm_tt, norm_tt]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Real.exp_le_exp]
  have h1 : 0 ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by positivity
  have h2 := mul_le_mul_of_nonneg_left h h1
  have h3 : 0 < 2 * π := by positivity
  nlinarith

/-- One residue class: the sum over `g + M ℤ²` and its dual sum. -/
lemma class_inversion {M : ℕ} (hM : 0 < M) (g₁ g₂ : ℤ) {σ : ℂ} (hσ : 0 < σ.im) :
    ∃ R : ℂ,
      HasSum (fun k : ℤ × ℤ => eM M (g₁ * k.1 + g₂ * k.2) * tt (-1 / (4 * (M : ℂ) ^ 2 * σ)) k) R ∧
      HasSum (fun n : ℤ × ℤ => tt σ (g₁ + M * n.1, g₂ + M * n.2))
        (I / (4 * (M : ℂ) ^ 3 * σ ^ 2) * R) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hσ0 : σ ≠ 0 := ne_zero_of_im_pos hσ
  have hw : 0 < (2 * (M : ℂ) ^ 2 * σ).im := by
    have e : 2 * (M : ℂ) ^ 2 * σ = ((2 * (M : ℝ) ^ 2 : ℝ) : ℂ) * σ := by push_cast; ring
    rw [e, Complex.im_ofReal_mul]
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  obtain ⟨R, hR, hL⟩ := inversion_char ((g₁ : ℂ) / M) ((g₂ : ℂ) / M) hw
  refine ⟨R, hR.congr_fun fun k => ?_, ?_⟩
  · unfold tt eM ee
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
    ring
  · have h := hL.mul_left (M : ℂ)
    have e : (M : ℂ) * (I / (2 * (M : ℂ) ^ 2 * σ) ^ 2 * R) = I / (4 * (M : ℂ) ^ 3 * σ ^ 2) * R := by
      field_simp
      ring
    rw [e] at h
    refine h.congr_fun fun n => ?_
    have e1 : (M : ℂ) * ((n.1 : ℂ) + (g₁ : ℂ) / M + I * ((n.2 : ℂ) + (g₂ : ℂ) / M)) =
        ((g₁ + M * n.1 : ℤ) : ℂ) + I * ((g₂ + M * n.2 : ℤ) : ℂ) := by
      push_cast
      field_simp
      ring
    have e2 : (π : ℂ) * I * (((n.1 : ℂ) + (g₁ : ℂ) / M) ^ 2 + ((n.2 : ℂ) + (g₂ : ℂ) / M) ^ 2) *
          (2 * (M : ℂ) ^ 2 * σ) =
        2 * π * I * ((((g₁ + M * n.1 : ℤ) : ℂ) ^ 2 + ((g₂ + M * n.2 : ℤ) : ℂ) ^ 2) * σ) := by
      push_cast
      field_simp
      ring
    unfold tt ee
    simp only
    rw [← e1, ← e2]
    exact mul_assoc _ _ _

/-- The terms of the theta series are summable. -/
lemma summable_tt {σ : ℂ} (hσ : 0 < σ.im) : Summable (tt σ) := by
  obtain ⟨R, -, hL⟩ := class_inversion (M := 1) one_pos 0 0 hσ
  refine hL.summable.congr fun n => ?_
  simp

/-- A periodic weight is bounded. -/
lemma Per.bounded {M : ℕ} (hM : 0 < M) {w : ℤ → ℤ → ℂ} (hw : Per M w) :
    ∃ C : ℝ, ∀ x y : ℤ, ‖w x y‖ ≤ C := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  refine ⟨∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M, ‖w r s‖, fun x y => ?_⟩
  have e : w x y = w (x % M) (y % M) := by
    have h1 := (hw (x % M) y (x / M)).1
    have h2 := (hw (x % M) (y % M) (y / M)).2
    rw [Int.emod_add_mul_ediv] at h1 h2
    exact h1.trans h2
  rw [e]
  have hx : x % M ∈ Finset.Ico (0 : ℤ) M :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩
  have hy : y % M ∈ Finset.Ico (0 : ℤ) M :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩
  calc ‖w (x % M) (y % M)‖ ≤ ∑ s ∈ Finset.Ico (0 : ℤ) M, ‖w (x % M) s‖ :=
        Finset.single_le_sum (f := fun s => ‖w (x % M) s‖) (fun _ _ => norm_nonneg _) hy
    _ ≤ ∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M, ‖w r s‖ :=
        Finset.single_le_sum (f := fun r => ∑ s ∈ Finset.Ico (0 : ℤ) M, ‖w r s‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hx

/-- The Fourier transform of a weight is bounded. -/
lemma FT_bounded (M : ℕ) (w : ℤ → ℤ → ℂ) : ∃ C : ℝ, ∀ k l : ℤ, ‖FT M w k l‖ ≤ C := by
  refine ⟨∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M, ‖w r s‖, fun k l => ?_⟩
  unfold FT
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [norm_mul, norm_eM, mul_one]

/-- The theta series of a bounded weight converges. -/
lemma summable_Th {w : ℤ → ℤ → ℂ} (hw : ∃ C : ℝ, ∀ x y : ℤ, ‖w x y‖ ≤ C) {σ : ℂ}
    (hσ : 0 < σ.im) : Summable (fun p : ℤ × ℤ => w p.1 p.2 * tt σ p) := by
  obtain ⟨C, hC⟩ := hw
  refine Summable.of_norm_bounded ((summable_tt hσ).norm.mul_left C) fun p => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC _ _) (norm_nonneg _)

/-- The term of the theta series restricted to a residue class. -/
noncomputable def mask (M : ℕ) (g : ℤ × ℤ) (F : ℤ × ℤ → ℂ) (p : ℤ × ℤ) : ℂ :=
  if (M : ℤ) ∣ p.1 - g.1 ∧ (M : ℤ) ∣ p.2 - g.2 then F p else 0

lemma hasSum_mask {M : ℕ} (hM : 0 < M) (g : ℤ × ℤ) (F : ℤ × ℤ → ℂ) {S : ℂ}
    (h : HasSum (fun n : ℤ × ℤ => F (g.1 + M * n.1, g.2 + M * n.2)) S) :
    HasSum (mask M g F) S := by
  have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hinj : Function.Injective (fun n : ℤ × ℤ => ((g.1 + M * n.1, g.2 + M * n.2) : ℤ × ℤ)) := by
    intro a b hab
    simp only [Prod.mk.injEq, add_right_inj] at hab
    exact Prod.ext (mul_left_cancel₀ hM' hab.1) (mul_left_cancel₀ hM' hab.2)
  refine (Function.Injective.hasSum_iff hinj ?_).mp ?_
  · intro p hp
    unfold mask
    rw [if_neg]
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact hp ⟨(a, b), Prod.ext (by simp only; linarith) (by simp only; linarith)⟩
  · refine h.congr_fun fun n => ?_
    simp [mask]

lemma sum_mask {M : ℕ} (hM : 0 < M) {w : ℤ → ℤ → ℂ} (hw : Per M w) (F : ℤ × ℤ → ℂ)
    (p : ℤ × ℤ) :
    ∑ g ∈ Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M, w g.1 g.2 * mask M g F p =
      w p.1 p.2 * F p := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have hx : p.1 % M ∈ Finset.Ico (0 : ℤ) M :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩
  have hy : p.2 % M ∈ Finset.Ico (0 : ℤ) M :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩
  rw [Finset.sum_eq_single (p.1 % M, p.2 % M)]
  · have e : w (p.1 % M) (p.2 % M) = w p.1 p.2 := by
      have h1 := (hw (p.1 % M) p.2 (p.1 / M)).1
      have h2 := (hw (p.1 % M) (p.2 % M) (p.2 / M)).2
      rw [Int.emod_add_mul_ediv] at h1 h2
      exact (h1.trans h2).symm
    unfold mask
    rw [if_pos ⟨Int.dvd_self_sub_of_emod_eq rfl, Int.dvd_self_sub_of_emod_eq rfl⟩, e]
  · intro g hg hne
    unfold mask
    rw [if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hg
    apply hne
    have e1 : p.1 % M = g.1 := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h1),
        Int.emod_eq_of_lt hg.1.1 hg.1.2]
    have e2 : p.2 % M = g.2 := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h2),
        Int.emod_eq_of_lt hg.2.1 hg.2.2]
    exact Prod.ext e1.symm e2.symm
  · intro h
    exact absurd (Finset.mem_product.mpr ⟨hx, hy⟩) h

/-- **The inversion formula** of the theta series of a periodic weight. -/
theorem Th_inversion {M : ℕ} (hM : 0 < M) {w : ℤ → ℤ → ℂ} (hw : Per M w) {σ : ℂ}
    (hσ : 0 < σ.im) :
    Th w σ = I / (4 * (M : ℂ) ^ 3 * σ ^ 2) * Th (FT M w) (-1 / (4 * (M : ℂ) ^ 2 * σ)) := by
  classical
  -- the dual sums of the classes
  choose R hR hL using fun g : ℤ × ℤ => class_inversion hM g.1 g.2 hσ
  -- the direct side
  have h1 : HasSum (fun p : ℤ × ℤ => w p.1 p.2 * tt σ p)
      (∑ g ∈ Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M,
        w g.1 g.2 * (I / (4 * (M : ℂ) ^ 3 * σ ^ 2) * R g)) := by
    have h := hasSum_sum (s := Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M)
      (f := fun (g : ℤ × ℤ) (p : ℤ × ℤ) => w g.1 g.2 * mask M g (tt σ) p)
      (a := fun g => w g.1 g.2 * (I / (4 * (M : ℂ) ^ 3 * σ ^ 2) * R g))
      (fun g _ => (hasSum_mask hM g (tt σ) (hL g)).mul_left (w g.1 g.2))
    refine h.congr_fun fun p => ?_
    exact (sum_mask hM hw (tt σ) p).symm
  -- the dual side
  have h2 : HasSum (fun k : ℤ × ℤ => FT M w k.1 k.2 * tt (-1 / (4 * (M : ℂ) ^ 2 * σ)) k)
      (∑ g ∈ Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M, w g.1 g.2 * R g) := by
    have h := hasSum_sum (s := Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M)
      (f := fun (g : ℤ × ℤ) (k : ℤ × ℤ) =>
        w g.1 g.2 * (eM M (g.1 * k.1 + g.2 * k.2) * tt (-1 / (4 * (M : ℂ) ^ 2 * σ)) k))
      (a := fun g => w g.1 g.2 * R g)
      (fun g _ => (hR g).mul_left (w g.1 g.2))
    refine h.congr_fun fun k => ?_
    unfold FT
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  unfold Th
  rw [h1.tsum_eq, h2.tsum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  ring

/- ## Stage 3: finite Fourier analysis on `(ℤ/M)²` -/

/-- The Chinese remainder theorem for sums: for coprime `m` and `n`, a sum over the residues modulo
`m * n` of a function of period `m * n` is the double sum over `a` modulo `m` and `c` modulo `n` of
its values at `n * a + m * c`. -/
lemma crt_sum {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) (F : ℤ → ℂ)
    (hF : ∀ x q : ℤ, F (x + (m : ℤ) * n * q) = F x) :
    ∑ r ∈ Finset.Ico (0 : ℤ) ((m : ℤ) * n), F r =
      ∑ a ∈ Finset.Ico (0 : ℤ) m, ∑ c ∈ Finset.Ico (0 : ℤ) n, F (n * a + m * c) := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hmn : (0 : ℤ) < (m : ℤ) * n := mul_pos hm' hn'
  have hcop : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr h
  have hmod : ∀ x : ℤ, F (x % ((m : ℤ) * n)) = F x := by
    intro x
    have h1 := hF (x % ((m : ℤ) * n)) (x / ((m : ℤ) * n))
    rw [Int.emod_add_mul_ediv] at h1
    exact h1.symm
  rw [← Finset.sum_product']
  have hinj : Set.InjOn (fun p : ℤ × ℤ ↦ ((n : ℤ) * p.1 + m * p.2) % ((m : ℤ) * n))
      (Finset.Ico (0 : ℤ) m ×ˢ Finset.Ico (0 : ℤ) n : Finset (ℤ × ℤ)) := by
    rintro ⟨a, c⟩ hp ⟨a', c'⟩ hp' heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Ico] at hp hp'
    simp only at heq
    have hdvd : (m : ℤ) * n ∣ ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) :=
      Int.ModEq.dvd heq
    have h1 : (m : ℤ) ∣ (a' - a) := by
      have h2 : (m : ℤ) ∣ (a' - a) * n := by
        have h3 : (m : ℤ) ∣ ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) :=
          (dvd_mul_right _ _).trans hdvd
        have h4 : (a' - a) * (n : ℤ) =
            ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) - m * (c' - c) := by ring
        rw [h4]
        exact dvd_sub h3 (dvd_mul_right _ _)
      exact hcop.dvd_of_dvd_mul_right h2
    have h1' : (n : ℤ) ∣ (c' - c) := by
      have h2 : (n : ℤ) ∣ (c' - c) * m := by
        have h3 : (n : ℤ) ∣ ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) :=
          (dvd_mul_left _ _).trans hdvd
        have h4 : (c' - c) * (m : ℤ) =
            ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) - n * (a' - a) := by ring
        rw [h4]
        exact dvd_sub h3 (dvd_mul_right _ _)
      exact hcop.symm.dvd_of_dvd_mul_right h2
    have ea : a' - a = 0 := Int.eq_zero_of_abs_lt_dvd h1 (by
      rw [abs_lt]
      constructor <;> linarith [hp.1.1, hp.1.2, hp'.1.1, hp'.1.2])
    have ec : c' - c = 0 := Int.eq_zero_of_abs_lt_dvd h1' (by
      rw [abs_lt]
      constructor <;> linarith [hp.2.1, hp.2.2, hp'.2.1, hp'.2.2])
    exact Prod.ext (by simp only; linarith) (by simp only; linarith)
  have himg : (Finset.Ico (0 : ℤ) m ×ˢ Finset.Ico (0 : ℤ) n).image
      (fun p : ℤ × ℤ ↦ ((n : ℤ) * p.1 + m * p.2) % ((m : ℤ) * n)) =
        Finset.Ico (0 : ℤ) ((m : ℤ) * n) := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hmn.ne', Int.emod_lt_of_pos _ hmn⟩
    · rw [Finset.card_image_of_injOn hinj, Finset.card_product, Int.card_Ico, Int.card_Ico,
        Int.card_Ico]
      simp
  rw [← himg, Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun p _ ↦ hmod _

/-- The Fourier transform modulo `m * n` of a product of a weight of period `m` and a weight of
period `n`, for coprime `m` and `n`, is a product of Fourier transforms modulo `m` and modulo
`n`. -/
lemma FT_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) {f g : ℤ → ℤ → ℂ}
    (hf : Per m f) (hg : Per n g) (k l : ℤ) :
    FT (m * n) (fun a b ↦ f a b * g a b) k l =
      FT m (fun a b ↦ f (n * a) (n * b)) k l *
        FT n (fun a b ↦ g (m * a) (m * b)) k l := by
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  have hcast : ((m * n : ℕ) : ℤ) = (m : ℤ) * n := by push_cast; ring
  unfold FT
  rw [hcast]
  -- the Chinese remainder theorem in the first variable
  rw [crt_sum hm hn h (fun r ↦ ∑ s ∈ Finset.Ico (0 : ℤ) ((m : ℤ) * n),
    f r s * g r s * eM (m * n) (r * k + s * l))]
  swap
  · intro x q
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have e1 : x + (m : ℤ) * n * q = x + m * (n * q) := by ring
    have e2 : x + (m : ℤ) * n * q = x + n * (m * q) := by ring
    have e3 : (x + (m : ℤ) * n * q) * k + s * l = (x * k + s * l) + ((m * n : ℕ) : ℤ) * (q * k) := by
      push_cast
      ring
    rw [e3, eM_add_mul hmn]
    congr 2
    · rw [e1]
      exact (hf x s (n * q)).1
    · rw [e2]
      exact (hg x s (m * q)).1
  -- the Chinese remainder theorem in the second variable
  have step : ∀ a c : ℤ, (∑ s ∈ Finset.Ico (0 : ℤ) ((m : ℤ) * n),
      f (n * a + m * c) s * g (n * a + m * c) s *
        eM (m * n) ((n * a + m * c) * k + s * l)) =
      ∑ a' ∈ Finset.Ico (0 : ℤ) m, ∑ c' ∈ Finset.Ico (0 : ℤ) n,
        (f (n * a) (n * a') * eM m (a * k + a' * l)) *
          (g (m * c) (m * c') * eM n (c * k + c' * l)) := by
    intro a c
    rw [crt_sum hm hn h (fun s ↦ f (n * a + m * c) s * g (n * a + m * c) s *
      eM (m * n) ((n * a + m * c) * k + s * l))]
    · refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
      have e1 : f ((n : ℤ) * a + m * c) (n * a' + m * c') = f (n * a) (n * a') := by
        rw [(hf _ _ c).1, (hf _ _ c').2]
      have e2 : g ((n : ℤ) * a + m * c) (n * a' + m * c') = g (m * c) (m * c') := by
        have e3 : (n : ℤ) * a + m * c = m * c + n * a := by ring
        have e4 : (n : ℤ) * a' + m * c' = m * c' + n * a' := by ring
        rw [e3, e4, (hg _ _ a).1, (hg _ _ a').2]
      have e5 : ((n : ℤ) * a + m * c) * k + (n * a' + m * c') * l =
          (n : ℤ) * (a * k + a' * l) + (m : ℤ) * (c * k + c' * l) := by ring
      rw [e1, e2, e5, eM_add, eM_scale_right hm hn, eM_scale_left hm hn]
      ring
    · intro x q
      have e1 : x + (m : ℤ) * n * q = x + m * (n * q) := by ring
      have e2 : x + (m : ℤ) * n * q = x + n * (m * q) := by ring
      have e3 : ((n : ℤ) * a + m * c) * k + (x + (m : ℤ) * n * q) * l =
          (((n : ℤ) * a + m * c) * k + x * l) + ((m * n : ℕ) : ℤ) * (q * l) := by
        push_cast
        ring
      rw [e3, eM_add_mul hmn]
      congr 2
      · rw [e1]
        exact (hf _ x (n * q)).2
      · rw [e2]
        exact (hg _ x (m * q)).2
  rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ step a c]
  -- the sum of products is the product of the sums
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum]

/-- A sum over the residues `0 ≤ r < N` of a function of `r` modulo `N` is a sum over `ZMod N`. -/
lemma sum_Ico_zmod (N : ℕ) [NeZero N] (H : ZMod N → ℂ) :
    ∑ r ∈ Finset.Ico (0 : ℤ) N, H (r : ZMod N) = ∑ x : ZMod N, H x := by
  refine Finset.sum_bij' (fun r _ ↦ (r : ZMod N)) (fun x _ ↦ (x.val : ℤ))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x _
    exact Finset.mem_Ico.mpr ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt x⟩
  · intro r hr
    rw [Finset.mem_Ico] at hr
    rw [ZMod.val_intCast, Int.emod_eq_of_lt hr.1 hr.2]
  · intro x _
    simp

/-- A periodic function of the integers as a function on `ZMod d`. -/
lemma periodic_eq_zmod {d : ℕ} (hd : 0 < d) (F : ℤ → ℂ) (hF : ∀ x q : ℤ, F (x + d * q) = F x)
    (r : ℤ) : haveI : NeZero d := ⟨hd.ne'⟩
    F r = F (((r : ZMod d).val : ℕ) : ℤ) := by
  have : NeZero d := ⟨hd.ne'⟩
  rw [ZMod.val_intCast]
  have h := hF (r % d) (r / d)
  rw [Int.emod_add_mul_ediv] at h
  exact h

/-- A sum of a periodic function over a full system of residues is invariant under shifts. -/
lemma sum_Ico_shift {d : ℕ} (hd : 0 < d) (F : ℤ → ℂ) (hF : ∀ x q : ℤ, F (x + d * q) = F x)
    (s : ℤ) : ∑ r ∈ Finset.Ico (0 : ℤ) d, F (r + s) = ∑ r ∈ Finset.Ico (0 : ℤ) d, F r := by
  have : NeZero d := ⟨hd.ne'⟩
  calc ∑ r ∈ Finset.Ico (0 : ℤ) d, F (r + s)
      = ∑ r ∈ Finset.Ico (0 : ℤ) d,
          (fun x : ZMod d => F (((x + (s : ZMod d)).val : ℕ) : ℤ)) (r : ZMod d) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [periodic_eq_zmod hd F hF (r + s)]
        push_cast
        rfl
    _ = ∑ x : ZMod d, F (((x + (s : ZMod d)).val : ℕ) : ℤ) :=
        sum_Ico_zmod d (fun x : ZMod d => F (((x + (s : ZMod d)).val : ℕ) : ℤ))
    _ = ∑ x : ZMod d, F ((x.val : ℕ) : ℤ) :=
        Equiv.sum_comp (Equiv.addRight (s : ZMod d)) (fun x : ZMod d => F ((x.val : ℕ) : ℤ))
    _ = ∑ r ∈ Finset.Ico (0 : ℤ) d, (fun x : ZMod d => F ((x.val : ℕ) : ℤ)) (r : ZMod d) :=
        (sum_Ico_zmod d (fun x : ZMod d => F ((x.val : ℕ) : ℤ))).symm
    _ = ∑ r ∈ Finset.Ico (0 : ℤ) d, F r :=
        Finset.sum_congr rfl fun r _ => (periodic_eq_zmod hd F hF r).symm

/-- The quadratic Gauss sum modulo `d` with multiplier `k`. -/
noncomputable def GS (d : ℕ) (k : ℤ) : ℂ := ∑ r ∈ Finset.Ico (0 : ℤ) d, eM d (k * r ^ 2)

/-- Completing the square in a quadratic Gauss sum with a linear term. -/
lemma quad_shift {d : ℕ} (hd : 0 < d) (k c u : ℤ) (h : (d : ℤ) ∣ 4 * k * c + 1) :
    ∑ r ∈ Finset.Ico (0 : ℤ) d, eM d (k * r ^ 2 + r * u) = eM d (c * u ^ 2) * GS d k := by
  obtain ⟨t, ht⟩ := h
  have hterm : ∀ r : ℤ, eM d (k * r ^ 2 + r * u) =
      eM d (c * u ^ 2) * eM d (k * (r + (-(2 * c * u))) ^ 2) := by
    intro r
    have e : k * r ^ 2 + r * u =
        (c * u ^ 2 + k * (r + (-(2 * c * u))) ^ 2) + (d : ℤ) * (t * (r * u - c * u ^ 2)) := by
      linear_combination (r * u - c * u ^ 2) * ht
    rw [e, eM_add_mul hd, eM_add]
  rw [Finset.sum_congr rfl fun r _ => hterm r, ← Finset.mul_sum]
  congr 1
  refine sum_Ico_shift hd (fun r => eM d (k * r ^ 2)) (fun x q => ?_) _
  have e : k * (x + (d : ℤ) * q) ^ 2 = k * x ^ 2 + (d : ℤ) * (k * (2 * x * q + d * q ^ 2)) := by
    ring
  show eM d (k * (x + (d : ℤ) * q) ^ 2) = eM d (k * x ^ 2)
  rw [e, eM_add_mul hd]

/-- The Fourier transform of a Gaussian weight. -/
lemma FT_gauss {d : ℕ} (hd : 0 < d) (k c : ℤ) (h : (d : ℤ) ∣ 4 * k * c + 1) (u v : ℤ) :
    FT d (fun x y => eM d (k * (x ^ 2 + y ^ 2))) u v =
      eM d (c * (u ^ 2 + v ^ 2)) * GS d k ^ 2 := by
  unfold FT
  have hterm : ∀ r s : ℤ, eM d (k * (r ^ 2 + s ^ 2)) * eM d (r * u + s * v) =
      eM d (k * r ^ 2 + r * u) * eM d (k * s ^ 2 + s * v) := by
    intro r s
    rw [← eM_add, ← eM_add]
    congr 1
    ring
  rw [Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => hterm r s,
    ← Finset.sum_mul_sum, quad_shift hd k c u h, quad_shift hd k c v h]
  have e : c * (u ^ 2 + v ^ 2) = c * u ^ 2 + c * v ^ 2 := by ring
  rw [e, eM_add]
  ring

/-- The Fourier transform of the weight twisted by a Gaussian of coprime modulus. -/
lemma FT_twist {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (hcop : Nat.Coprime m d) {φ : ℤ → ℤ → ℂ}
    (hφ : Per m φ) (ε : ℂ) (hε : ∀ x y : ℤ, φ (d * x) (d * y) = ε * φ x y) (hε2 : ε * ε = 1)
    (b c : ℤ) (h : (d : ℤ) ∣ 4 * (b * (m : ℤ) ^ 2) * c + 1)
    (hG : GS d (b * (m : ℤ) ^ 2) ^ 2 = ε * d) (u v : ℤ) :
    FT (m * d) (fun x y => φ x y * eM d (b * (x ^ 2 + y ^ 2))) u v *
        eM d (-(c * (u ^ 2 + v ^ 2))) = d * FT m φ u v := by
  have hper : Per d (fun x y => eM d (b * (x ^ 2 + y ^ 2))) := by
    intro x y q
    constructor
    · have e : b * ((x + (d : ℤ) * q) ^ 2 + y ^ 2) =
          b * (x ^ 2 + y ^ 2) + (d : ℤ) * (b * (2 * x * q + d * q ^ 2)) := by ring
      simp only
      rw [e, eM_add_mul hd]
    · have e : b * (x ^ 2 + (y + (d : ℤ) * q) ^ 2) =
          b * (x ^ 2 + y ^ 2) + (d : ℤ) * (b * (2 * y * q + d * q ^ 2)) := by ring
      simp only
      rw [e, eM_add_mul hd]
  rw [FT_mul hm hd hcop hφ hper]
  have e1 : FT m (fun a b => φ (d * a) (d * b)) u v = ε * FT m φ u v := by
    unfold FT
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    show φ (d * r) (d * s) * eM m (r * u + s * v) = ε * (φ r s * eM m (r * u + s * v))
    rw [hε]
    ring
  have e2 : (fun a b' : ℤ => eM d (b * (((m : ℤ) * a) ^ 2 + ((m : ℤ) * b') ^ 2))) =
      fun x y => eM d (b * (m : ℤ) ^ 2 * (x ^ 2 + y ^ 2)) := by
    funext x y
    congr 1
    ring
  rw [e1, e2, FT_gauss hd _ c h, hG]
  have e3 : eM d (c * (u ^ 2 + v ^ 2)) * eM d (-(c * (u ^ 2 + v ^ 2))) = 1 := by
    rw [← eM_add, add_neg_cancel]
    simp [eM]
  linear_combination (d : ℂ) * FT m φ u v * ε * ε * e3 + (d : ℂ) * FT m φ u v * hε2

/- ## Stage 4: the quadratic Gauss sum modulo an odd number -/

/-- The sign `(-1 | d)` of an odd `d`. -/
noncomputable def eps (d : ℤ) : ℂ := if d % 4 = 1 then 1 else -1

lemma eps_mul {a b : ℤ} (ha : Odd a) (hb : Odd b) : eps (a * b) = eps a * eps b := by
  have ha' : a % 4 = 1 ∨ a % 4 = 3 := by
    obtain ⟨j, rfl⟩ := ha
    omega
  have hb' : b % 4 = 1 ∨ b % 4 = 3 := by
    obtain ⟨j, rfl⟩ := hb
    omega
  unfold eps
  rw [Int.mul_emod]
  rcases ha' with h | h <;> rcases hb' with h' | h' <;> rw [h, h'] <;> norm_num

lemma eps_mul_self (d : ℤ) : eps d * eps d = 1 := by
  unfold eps
  split_ifs <;> norm_num

/-- The Gauss sum is multiplicative in the modulus. -/
lemma GS_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : Nat.Coprime a b) (k : ℤ) :
    GS (a * b) k = GS a (k * b) * GS b (k * a) := by
  have hab : 0 < a * b := Nat.mul_pos ha hb
  have hcast : ((a * b : ℕ) : ℤ) = (a : ℤ) * b := by push_cast; ring
  unfold GS
  rw [hcast, crt_sum ha hb h (fun r => eM (a * b) (k * r ^ 2)), Finset.sum_mul_sum]
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have e : k * ((b : ℤ) * x + a * y) ^ 2 =
        (b : ℤ) * (k * b * x ^ 2) + (a : ℤ) * (k * a * y ^ 2) +
          ((a * b : ℕ) : ℤ) * (2 * k * x * y) := by
      push_cast
      ring
    rw [e, eM_add_mul hab, eM_add, eM_scale_right ha hb, eM_scale_left ha hb]
  · intro x q
    have e : k * (x + (a : ℤ) * b * q) ^ 2 =
        k * x ^ 2 + ((a * b : ℕ) : ℤ) * (k * (2 * x * q + a * b * q ^ 2)) := by
      push_cast
      ring
    show eM (a * b) (k * (x + (a : ℤ) * b * q) ^ 2) = eM (a * b) (k * x ^ 2)
    rw [e, eM_add_mul hab]

/-- The sum of an additive character over a full system of residues. -/
lemma sum_eM_mul {p : ℕ} (hp : 0 < p) (j : ℤ) :
    ∑ t ∈ Finset.Ico (0 : ℤ) p, eM p (j * t) = if (p : ℤ) ∣ j then (p : ℂ) else 0 := by
  classical
  have : NeZero p := ⟨hp.ne'⟩
  calc ∑ t ∈ Finset.Ico (0 : ℤ) p, eM p (j * t)
      = ∑ t ∈ Finset.Ico (0 : ℤ) p,
          (fun x : ZMod p => (ZMod.stdAddChar (x * (j : ZMod p)) : ℂ)) (t : ZMod p) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        show eM p (j * t) = ZMod.stdAddChar ((t : ZMod p) * (j : ZMod p))
        rw [← Int.cast_mul, ZMod.stdAddChar_coe]
        unfold eM
        congr 2
        push_cast
        ring
    _ = ∑ x : ZMod p, (ZMod.stdAddChar (x * (j : ZMod p)) : ℂ) :=
        sum_Ico_zmod p (fun x : ZMod p => (ZMod.stdAddChar (x * (j : ZMod p)) : ℂ))
    _ = ((if (j : ZMod p) = 0 then Fintype.card (ZMod p) else 0 : ℕ) : ℂ) :=
        AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)
    _ = if (p : ℤ) ∣ j then (p : ℂ) else 0 := by
        rw [ZMod.card]
        simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
        split_ifs <;> simp

/-- Splitting the residues modulo `A * B` as `x + A * t`. -/
lemma sum_Ico_mul (A B : ℕ) (hA : 0 < A) (F : ℤ → ℂ) :
    ∑ r ∈ Finset.Ico (0 : ℤ) ((A : ℤ) * B), F r =
      ∑ x ∈ Finset.Ico (0 : ℤ) A, ∑ t ∈ Finset.Ico (0 : ℤ) B, F (x + A * t) := by
  have hA' : (0 : ℤ) < A := by exact_mod_cast hA
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p : ℤ × ℤ => p.1 + A * p.2) (fun r : ℤ => (r % A, r / A))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hp
    rw [Finset.mem_Ico]
    constructor
    · nlinarith [hp.1.1, hp.2.1]
    · nlinarith [hp.1.2, hp.2.2]
  · intro r hr
    rw [Finset.mem_Ico] at hr
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
    refine ⟨⟨Int.emod_nonneg _ hA'.ne', Int.emod_lt_of_pos _ hA'⟩,
      Int.ediv_nonneg hr.1 hA'.le, ?_⟩
    exact Int.ediv_lt_of_lt_mul hA' (by linarith [hr.2, mul_comm (A : ℤ) (B : ℤ)])
  · intro p hp
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hp
    refine Prod.ext ?_ ?_
    · show (p.1 + A * p.2) % A = p.1
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hp.1.1 hp.1.2]
    · show (p.1 + A * p.2) / A = p.2
      rw [Int.add_mul_ediv_left _ _ hA'.ne', Int.ediv_eq_zero_of_lt hp.1.1 hp.1.2, zero_add]
  · intro r _
    exact Int.emod_add_mul_ediv r A
  · intro p _
    rfl

/-- A sum over the multiples of `p` among the residues modulo `p * B`. -/
lemma sum_Ico_multiples (p B : ℕ) (hp : 0 < p) (H : ℤ → ℂ) :
    ∑ x ∈ Finset.Ico (0 : ℤ) ((p : ℤ) * B), (if (p : ℤ) ∣ x then H x else 0) =
      ∑ y ∈ Finset.Ico (0 : ℤ) B, H (p * y) := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  rw [sum_Ico_mul p B hp, Finset.sum_eq_single 0]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [zero_add, if_pos (dvd_mul_right _ _)]
  · intro x hx hx0
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [if_neg]
    intro hdiv
    have h1 : (p : ℤ) ∣ x := (Int.dvd_add_left (dvd_mul_right _ _)).mp hdiv
    rw [Finset.mem_Ico] at hx
    exact hx0 (Int.eq_zero_of_dvd_of_nonneg_of_lt hx.1 hx.2 h1)
  · intro h
    exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, hp'⟩) h

/-- Reduction of the Gauss sum modulo `p ^ (n + 2)` to the Gauss sum modulo `p ^ n`. -/
lemma GS_pow_succ_succ {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (n : ℕ) (k : ℤ)
    (hk : ¬ (p : ℤ) ∣ k) : GS (p ^ (n + 2)) k = p * GS (p ^ n) k := by
  have hp0 : 0 < p := hp.pos
  have hA : 0 < p ^ (n + 1) := pow_pos hp0 _
  have hpn : 0 < p ^ n := pow_pos hp0 _
  have hd : 0 < p ^ (n + 2) := pow_pos hp0 _
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hiff : ∀ x : ℤ, (p : ℤ) ∣ 2 * k * x ↔ (p : ℤ) ∣ x := by
    intro x
    constructor
    · intro h
      rcases hpp.dvd_or_dvd h with h1 | h1
      · rcases hpp.dvd_or_dvd h1 with h2 | h2
        · exfalso
          have h3 : p ∣ 2 := by exact_mod_cast h2
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h3)
        · exact absurd h2 hk
      · exact h1
    · intro h
      exact Dvd.dvd.mul_left h _
  have hinner : ∀ x : ℤ, ∑ t ∈ Finset.Ico (0 : ℤ) p,
      eM (p ^ (n + 2)) (k * (x + ((p ^ (n + 1) : ℕ) : ℤ) * t) ^ 2) =
        if (p : ℤ) ∣ x then (p : ℂ) * eM (p ^ (n + 2)) (k * x ^ 2) else 0 := by
    intro x
    have hterm : ∀ t : ℤ, eM (p ^ (n + 2)) (k * (x + ((p ^ (n + 1) : ℕ) : ℤ) * t) ^ 2) =
        eM (p ^ (n + 2)) (k * x ^ 2) * eM p (2 * k * x * t) := by
      intro t
      have e : k * (x + ((p ^ (n + 1) : ℕ) : ℤ) * t) ^ 2 =
          (k * x ^ 2 + ((p ^ (n + 1) : ℕ) : ℤ) * (2 * k * x * t)) +
            ((p ^ (n + 2) : ℕ) : ℤ) * (k * p ^ n * t ^ 2) := by
        push_cast
        ring
      rw [e, eM_add_mul hd, eM_add]
      congr 1
      have e2 : eM (p ^ (n + 2)) (((p ^ (n + 1) : ℕ) : ℤ) * (2 * k * x * t)) =
          eM (p ^ (n + 1) * p) (((p ^ (n + 1) : ℕ) : ℤ) * (2 * k * x * t)) := by
        congr 1
      rw [e2, eM_scale_left hA hp0]
    rw [Finset.sum_congr rfl fun t _ => hterm t, ← Finset.mul_sum, sum_eM_mul hp0]
    simp only [hiff]
    split_ifs <;> ring
  have hcast : ((p ^ (n + 2) : ℕ) : ℤ) = ((p ^ (n + 1) : ℕ) : ℤ) * (p : ℕ) := by
    push_cast
    ring
  have hcast2 : ((p ^ (n + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ n : ℕ) : ℤ) := by
    push_cast
    ring
  calc GS (p ^ (n + 2)) k
      = ∑ r ∈ Finset.Ico (0 : ℤ) (((p ^ (n + 1) : ℕ) : ℤ) * (p : ℕ)),
          eM (p ^ (n + 2)) (k * r ^ 2) := by
        unfold GS
        rw [hcast]
    _ = ∑ x ∈ Finset.Ico (0 : ℤ) ((p ^ (n + 1) : ℕ) : ℤ), ∑ t ∈ Finset.Ico (0 : ℤ) (p : ℕ),
          eM (p ^ (n + 2)) (k * (x + ((p ^ (n + 1) : ℕ) : ℤ) * t) ^ 2) :=
        sum_Ico_mul (p ^ (n + 1)) p hA (fun r => eM (p ^ (n + 2)) (k * r ^ 2))
    _ = ∑ x ∈ Finset.Ico (0 : ℤ) ((p : ℤ) * ((p ^ n : ℕ) : ℤ)),
          (if (p : ℤ) ∣ x then (fun x : ℤ => (p : ℂ) * eM (p ^ (n + 2)) (k * x ^ 2)) x else 0) := by
        have hset : Finset.Ico (0 : ℤ) ((p : ℤ) * ((p ^ n : ℕ) : ℤ)) =
            Finset.Ico (0 : ℤ) ((p ^ (n + 1) : ℕ) : ℤ) := by rw [hcast2]
        rw [hset]
        exact Finset.sum_congr rfl fun x _ => hinner x
    _ = ∑ y ∈ Finset.Ico (0 : ℤ) ((p ^ n : ℕ) : ℤ),
          (fun x : ℤ => (p : ℂ) * eM (p ^ (n + 2)) (k * x ^ 2)) ((p : ℤ) * y) :=
        sum_Ico_multiples p (p ^ n) hp0 (fun x : ℤ => (p : ℂ) * eM (p ^ (n + 2)) (k * x ^ 2))
    _ = p * GS (p ^ n) k := by
        unfold GS
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        show (p : ℂ) * eM (p ^ (n + 2)) (k * ((p : ℤ) * y) ^ 2) = p * eM (p ^ n) (k * y ^ 2)
        congr 1
        have e : k * ((p : ℤ) * y) ^ 2 = ((p ^ 2 : ℕ) : ℤ) * (k * y ^ 2) := by
          push_cast
          ring
        have e2 : eM (p ^ (n + 2)) (((p ^ 2 : ℕ) : ℤ) * (k * y ^ 2)) =
            eM (p ^ 2 * p ^ n) (((p ^ 2 : ℕ) : ℤ) * (k * y ^ 2)) := by
          congr 1
          ring
        rw [e, e2, eM_scale_left (pow_pos hp0 2) hpn]

section Prime

variable {p : ℕ} [Fact p.Prime]

/-- The quadratic character of `ZMod p`, with complex values. -/
noncomputable def chiP (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

lemma chiP_quad : (chiP p).IsQuadratic :=
  (quadraticChar_isQuadratic (ZMod p)).comp _

lemma ringChar_ne_two (hp2 : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  exact hp2

lemma chiP_ne_one (hp2 : p ≠ 2) : chiP p ≠ 1 :=
  (MulChar.ringHomComp_ne_one_iff (RingHom.injective_int (Int.castRingHom ℂ))).mpr
    (quadraticChar_ne_one (ringChar_ne_two hp2))

lemma chiP_zero : chiP p 0 = 0 := MulChar.map_zero _

lemma chiP_sq {x : ZMod p} (hx : x ≠ 0) : chiP p x * chiP p x = 1 := by
  rw [← map_mul, ← pow_two]
  unfold chiP
  rw [MulChar.ringHomComp_apply, quadraticChar_sq_one' hx]
  simp

/-- The Gauss sum of the quadratic character. -/
noncomputable def GP (p : ℕ) [Fact p.Prime] : ℂ := gaussSum (chiP p) ZMod.stdAddChar

lemma GP_sq (hp2 : p ≠ 2) : GP p ^ 2 = chiP p (-1) * p := by
  have h := gaussSum_sq (chiP_ne_one hp2) chiP_quad (ZMod.isPrimitive_stdAddChar p)
  rw [ZMod.card] at h
  exact h

/-- The expansion of the quadratic character in additive characters. -/
lemma chiP_mul_GP (hp2 : p ≠ 2) (x : ZMod p) :
    ∑ t : ZMod p, chiP p t * ZMod.stdAddChar (t * x) = chiP p x * GP p := by
  by_cases hx : x = 0
  · subst hx
    simp only [mul_zero, AddChar.map_zero_eq_one, mul_one, chiP_zero, zero_mul]
    exact MulChar.sum_eq_zero_of_ne_one (chiP_ne_one hp2)
  · have h := gaussSum_mulShift (chiP p) ZMod.stdAddChar (Units.mk0 x hx)
    rw [Units.val_mk0] at h
    have h2 : gaussSum (chiP p) (AddChar.mulShift ZMod.stdAddChar x) =
        ∑ t : ZMod p, chiP p t * ZMod.stdAddChar (t * x) := by
      unfold gaussSum
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [AddChar.mulShift_apply, mul_comm x t]
    rw [← h2, GP, ← h, ← mul_assoc, chiP_sq hx, one_mul]

/-- The quadratic Gauss sum `∑ ψ (t a²)`. -/
lemma sum_sq (hp2 : p ≠ 2) {t : ZMod p} (ht : t ≠ 0) :
    ∑ a : ZMod p, (ZMod.stdAddChar (t * a ^ 2) : ℂ) = chiP p t * GP p := by
  classical
  have h1 : ∑ a : ZMod p, (ZMod.stdAddChar (t * a ^ 2) : ℂ) =
      ∑ x : ZMod p, ∑ a ∈ Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x),
        (ZMod.stdAddChar (t * a ^ 2) : ℂ) :=
    (Finset.sum_fiberwise Finset.univ (fun a : ZMod p ↦ a ^ 2)
      (fun a ↦ (ZMod.stdAddChar (t * a ^ 2) : ℂ))).symm
  have h2 : ∀ x : ZMod p, ∑ a ∈ Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x),
      (ZMod.stdAddChar (t * a ^ 2) : ℂ) =
        chiP p x * ZMod.stdAddChar (x * t) + ZMod.stdAddChar (x * t) := by
    intro x
    have h3 : ∀ a ∈ Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x),
        (ZMod.stdAddChar (t * a ^ 2) : ℂ) = ZMod.stdAddChar (x * t) := by
      intro a ha
      rw [(Finset.mem_filter.mp ha).2, mul_comm]
    rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul]
    have h4 := quadraticChar_card_sqrts (ringChar_ne_two hp2) x
    have h5 : ({a : ZMod p | a ^ 2 = x}.toFinset) =
        Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x) := by
      ext a
      simp
    rw [h5] at h4
    have h6 : (((Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x)).card : ℕ) : ℂ) =
        chiP p x + 1 := by
      unfold chiP
      rw [MulChar.ringHomComp_apply]
      have h7 := congrArg (Int.cast : ℤ → ℂ) h4
      push_cast at h7
      rw [h7]
      simp
    rw [h6]
    ring
  rw [h1, Finset.sum_congr rfl fun x _ ↦ h2 x, Finset.sum_add_distrib, chiP_mul_GP hp2 t,
    AddChar.sum_mulShift t (ZMod.isPrimitive_stdAddChar p), if_neg ht, Nat.cast_zero, add_zero]

/-- The square of the Gauss sum modulo an odd prime. -/
lemma GS_prime_sq (hp2 : p ≠ 2) (k : ℤ) (hk : ¬ (p : ℤ) ∣ k) :
    GS p k ^ 2 = eps (p : ℤ) * (p : ℂ) := by
  have hk0 : (k : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have e : GS p k = chiP p (k : ZMod p) * GP p := by
    rw [← sum_sq hp2 hk0,
      ← sum_Ico_zmod p (fun a : ZMod p => (ZMod.stdAddChar ((k : ZMod p) * a ^ 2) : ℂ))]
    unfold GS
    refine Finset.sum_congr rfl fun r _ => ?_
    show eM p (k * r ^ 2) = ZMod.stdAddChar ((k : ZMod p) * (r : ZMod p) ^ 2)
    rw [← Int.cast_pow, ← Int.cast_mul, ZMod.stdAddChar_coe]
    rfl
  have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2
  have e2 : chiP p (-1) = eps (p : ℤ) := by
    unfold chiP eps
    rw [MulChar.ringHomComp_apply, quadraticChar_neg_one (ringChar_ne_two hp2), ZMod.card,
      ZMod.χ₄_nat_eq_if_mod_four, if_neg (by omega)]
    have h4 : ((p : ℤ) % 4 = 1) ↔ (p % 4 = 1) := by omega
    simp only [h4]
    split_ifs <;> simp
  rw [e, mul_pow, GP_sq hp2, pow_two, chiP_sq hk0, one_mul, e2]

end Prime

/-- The square of the Gauss sum modulo a power of an odd prime. -/
lemma GS_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (n : ℕ) (k : ℤ) (hk : ¬ (p : ℤ) ∣ k) :
    GS (p ^ n) k ^ 2 = eps ((p ^ n : ℕ) : ℤ) * ((p ^ n : ℕ) : ℂ) := by
  have hodd : Odd (p : ℤ) := by
    have h := hp.eq_two_or_odd.resolve_left hp2
    exact ⟨(p / 2 : ℕ), by omega⟩
  induction n using Nat.twoStepInduction with
  | zero =>
    have e : Finset.Ico (0 : ℤ) ((1 : ℕ) : ℤ) = {0} := by decide
    unfold GS
    rw [pow_zero, e]
    simp [eps, eM]
  | one =>
    have : Fact p.Prime := ⟨hp⟩
    rw [pow_one]
    exact GS_prime_sq hp2 k hk
  | more n ih0 _ =>
    rw [GS_pow_succ_succ hp hp2 n k hk, mul_pow, ih0]
    have he : eps ((p ^ (n + 2) : ℕ) : ℤ) = eps ((p ^ n : ℕ) : ℤ) := by
      have e : ((p ^ (n + 2) : ℕ) : ℤ) = ((p ^ n : ℕ) : ℤ) * ((p : ℤ) * (p : ℤ)) := by
        push_cast
        ring
      have ho : Odd (((p ^ n : ℕ) : ℤ)) := by
        push_cast
        exact hodd.pow
      rw [e, eps_mul ho (hodd.mul hodd), eps_mul hodd hodd, eps_mul_self, mul_one]
    rw [he]
    push_cast
    ring

/-- **The quadratic Gauss sum**: for odd `d` and `k` prime to `d`, the square of
`∑ e(k r² / d)` is `(-1 | d) d`. -/
theorem GS_sq (d : ℕ) (hodd : Odd d) :
    ∀ k : ℤ, IsCoprime k (d : ℤ) → GS d k ^ 2 = eps (d : ℤ) * (d : ℂ) := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    intro k hk
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) ((Nat.even_pow.mpr ⟨even_two, hn.ne'⟩))
    have hpk : ¬ (p : ℤ) ∣ k := by
      intro h
      have h1 : (p : ℤ) ∣ ((p ^ n : ℕ) : ℤ) := by
        push_cast
        exact dvd_pow_self _ hn.ne'
      have h2 : IsUnit (p : ℤ) := hk.isUnit_of_dvd' h h1
      rw [Int.ofNat_isUnit, Nat.isUnit_iff] at h2
      exact hp.one_lt.ne' h2
    exact GS_prime_pow hp hp2 n k hpk
  | zero => exact absurd hodd (by decide)
  | one =>
    intro k _
    have e : Finset.Ico (0 : ℤ) ((1 : ℕ) : ℤ) = {0} := by decide
    unfold GS
    rw [e]
    simp [eps, eM]
  | coprime a b ha hb hab iha ihb =>
    intro k hk
    have hoa : Odd a := (Nat.odd_mul.mp hodd).1
    have hob : Odd b := (Nat.odd_mul.mp hodd).2
    have hk' : IsCoprime k ((a : ℤ) * (b : ℤ)) := by
      have e : ((a * b : ℕ) : ℤ) = (a : ℤ) * b := by push_cast; ring
      rwa [e] at hk
    have hcab : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
    have h1 : IsCoprime (k * b) (a : ℤ) := (hk'.of_mul_right_left).mul_left hcab.symm
    have h2 : IsCoprime (k * a) (b : ℤ) := (hk'.of_mul_right_right).mul_left hcab
    have hoa' : Odd (a : ℤ) := by exact_mod_cast hoa
    have hob' : Odd (b : ℤ) := by exact_mod_cast hob
    rw [GS_mul (by omega) (by omega) hab, mul_pow, iha hoa (k * b) h1, ihb hob (k * a) h2]
    push_cast
    rw [eps_mul hoa' hob']
    ring

/- ## Stage 5: transformation of the theta series under the modular group -/

/-- A weight of period `m` has period `m * n`. -/
lemma Per.mul_right {m : ℕ} {w : ℤ → ℤ → ℂ} (hw : Per m w) (n : ℕ) : Per (m * n) w := by
  intro a b q
  have e : ((m * n : ℕ) : ℤ) * q = (m : ℤ) * (n * q) := by push_cast; ring
  rw [e]
  exact hw a b (n * q)


open UpperHalfPlane hiding I
open ModularForm
open scoped MatrixGroups Manifold

lemma isZero_of_exp_bound (g : ℍ → ℂ) (K A κ κ₀ : ℝ) (hκ : 0 < κ)
    (h : ∀ z : ℍ, A ≤ z.im → ‖g z‖ ≤ K * Real.exp (-κ * z.im + κ₀)) : IsZeroAtImInfty g := by
  rw [UpperHalfPlane.isZeroAtImInfty_iff]
  intro ε hε
  have hK : 0 < |K| + 1 := by positivity
  refine ⟨max A ((κ₀ - Real.log (ε / (|K| + 1))) / κ), fun z hz => ?_⟩
  have h1 := h z ((le_max_left _ _).trans hz)
  have h2 : (κ₀ - Real.log (ε / (|K| + 1))) / κ ≤ z.im := (le_max_right _ _).trans hz
  have h3 : -κ * z.im + κ₀ ≤ Real.log (ε / (|K| + 1)) := by
    rw [div_le_iff₀ hκ] at h2
    linarith
  have h4 : Real.exp (-κ * z.im + κ₀) ≤ ε / (|K| + 1) := by
    calc Real.exp (-κ * z.im + κ₀) ≤ Real.exp (Real.log (ε / (|K| + 1))) :=
          Real.exp_le_exp.mpr h3
      _ = ε / (|K| + 1) := Real.exp_log (by positivity)
  calc ‖g z‖ ≤ K * Real.exp (-κ * z.im + κ₀) := h1
    _ ≤ (|K| + 1) * Real.exp (-κ * z.im + κ₀) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        linarith [le_abs_self K]
    _ ≤ (|K| + 1) * (ε / (|K| + 1)) := mul_le_mul_of_nonneg_left h4 hK.le
    _ = ε := by field_simp


lemma det_SL2 (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have h1 := γ.det_coe
  rw [Matrix.det_fin_two] at h1
  exact h1

lemma smul_rel (γ : SL(2, ℤ)) (z : ℍ) :
    ((γ • z : ℍ) : ℂ) * (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) =
      ((γ 0 0 : ℤ) : ℂ) * z + ((γ 0 1 : ℤ) : ℂ) := by
  have hden : ((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
    have h1 := UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) z
    simpa [denom] using h1
  have e : ((γ • z : ℍ) : ℂ) = (((γ 0 0 : ℤ) : ℂ) * z + ((γ 0 1 : ℤ) : ℂ)) /
      (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp
  rw [e, div_mul_cancel₀ _ hden]


end OMAThetaStep

namespace DirectWeakBSD_EisensteinArith

open scoped BigOperators
open WeierstrassCurve

/- ### 1. Eisenstein Integers `ℤ[ω]` (`ω² = -1 - ω`) -/

structure EisensteinInt where
  a : ℤ
  b : ℤ
  deriving DecidableEq

namespace EisensteinInt

lemma ext {z w : EisensteinInt} (ha : z.a = w.a) (hb : z.b = w.b) : z = w := by
  cases z; cases w; simp_all

instance : Zero EisensteinInt := ⟨⟨0, 0⟩⟩
instance : One EisensteinInt := ⟨⟨1, 0⟩⟩
instance : Neg EisensteinInt := ⟨fun z ↦ ⟨-z.a, -z.b⟩⟩
instance : Add EisensteinInt := ⟨fun z w ↦ ⟨z.a + w.a, z.b + w.b⟩⟩
instance : Sub EisensteinInt := ⟨fun z w ↦ ⟨z.a - w.a, z.b - w.b⟩⟩
instance : Mul EisensteinInt :=
  ⟨fun z w ↦ ⟨z.a * w.a - z.b * w.b, z.a * w.b + z.b * w.a - z.b * w.b⟩⟩
instance : SMul ℕ EisensteinInt := ⟨fun n z ↦ ⟨(n : ℤ) * z.a, (n : ℤ) * z.b⟩⟩
instance : SMul ℤ EisensteinInt := ⟨fun n z ↦ ⟨n * z.a, n * z.b⟩⟩
instance : NatCast EisensteinInt := ⟨fun n ↦ ⟨(n : ℤ), 0⟩⟩
instance : IntCast EisensteinInt := ⟨fun n ↦ ⟨n, 0⟩⟩

@[simp] lemma zero_a : (0 : EisensteinInt).a = 0 := rfl
@[simp] lemma zero_b : (0 : EisensteinInt).b = 0 := rfl
@[simp] lemma one_a : (1 : EisensteinInt).a = 1 := rfl
@[simp] lemma one_b : (1 : EisensteinInt).b = 0 := rfl
@[simp] lemma neg_a (z : EisensteinInt) : (-z).a = -z.a := rfl
@[simp] lemma neg_b (z : EisensteinInt) : (-z).b = -z.b := rfl
@[simp] lemma add_a (z w : EisensteinInt) : (z + w).a = z.a + w.a := rfl
@[simp] lemma add_b (z w : EisensteinInt) : (z + w).b = z.b + w.b := rfl
@[simp] lemma sub_a (z w : EisensteinInt) : (z - w).a = z.a - w.a := rfl
@[simp] lemma sub_b (z w : EisensteinInt) : (z - w).b = z.b - w.b := rfl
@[simp] lemma mul_a (z w : EisensteinInt) : (z * w).a = z.a * w.a - z.b * w.b := rfl
@[simp] lemma mul_b (z w : EisensteinInt) : (z * w).b = z.a * w.b + z.b * w.a - z.b * w.b := rfl
@[simp] lemma natCast_a (n : ℕ) : (n : EisensteinInt).a = n := rfl
@[simp] lemma natCast_b (n : ℕ) : (n : EisensteinInt).b = 0 := rfl
@[simp] lemma intCast_a (n : ℤ) : (n : EisensteinInt).a = n := rfl
@[simp] lemma intCast_b (n : ℤ) : (n : EisensteinInt).b = 0 := rfl

instance : CommRing EisensteinInt where
  add := (· + ·)
  add_assoc _ _ _ := by refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)
  zero := 0
  zero_add _ := by refine EisensteinInt.ext ?_ ?_ <;> simp
  add_zero _ := by refine EisensteinInt.ext ?_ ?_ <;> simp
  nsmul n z := n • z
  nsmul_zero _ := by refine EisensteinInt.ext ?_ ?_ <;> simp [HSMul.hSMul, SMul.smul]
  nsmul_succ n z := by refine EisensteinInt.ext ?_ ?_ <;> (simp [HSMul.hSMul, SMul.smul]; ring)
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg _ _ := by refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)
  zsmul n z := n • z
  zsmul_zero' _ := by refine EisensteinInt.ext ?_ ?_ <;> simp [HSMul.hSMul, SMul.smul]
  zsmul_succ' n z := by refine EisensteinInt.ext ?_ ?_ <;> (simp [HSMul.hSMul, SMul.smul]; ring)
  zsmul_neg' n z := by refine EisensteinInt.ext ?_ ?_ <;> (simp [HSMul.hSMul, SMul.smul, Int.negSucc_eq]; ring)
  neg_add_cancel _ := by refine EisensteinInt.ext ?_ ?_ <;> simp
  add_comm _ _ := by refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)
  mul := (· * ·)
  left_distrib _ _ _ := by refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)
  right_distrib _ _ _ := by refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)
  zero_mul _ := by refine EisensteinInt.ext ?_ ?_ <;> simp
  mul_zero _ := by refine EisensteinInt.ext ?_ ?_ <;> simp
  mul_assoc _ _ _ := by refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)
  one := 1
  one_mul _ := by refine EisensteinInt.ext ?_ ?_ <;> simp
  mul_one _ := by refine EisensteinInt.ext ?_ ?_ <;> simp
  natCast := Nat.cast
  natCast_zero := by refine EisensteinInt.ext ?_ ?_ <;> simp
  natCast_succ _ := by refine EisensteinInt.ext ?_ ?_ <;> simp
  intCast := Int.cast
  intCast_ofNat _ := by refine EisensteinInt.ext ?_ ?_ <;> simp
  intCast_negSucc _ := by refine EisensteinInt.ext ?_ ?_ <;> simp [Int.negSucc_eq]
  mul_comm _ _ := by refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)

@[simp] lemma ofNat_a (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : EisensteinInt).a = OfNat.ofNat n := rfl
@[simp] lemma ofNat_b (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : EisensteinInt).b = 0 := rfl

lemma sum_a {ι : Type*} (s : Finset ι) (f : ι → EisensteinInt) :
    (∑ i ∈ s, f i).a = ∑ i ∈ s, (f i).a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, add_a, ih]

lemma sum_b {ι : Type*} (s : Finset ι) (f : ι → EisensteinInt) :
    (∑ i ∈ s, f i).b = ∑ i ∈ s, (f i).b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, add_b, ih]

/-- Galois conjugation `a + b ω ↦ a + b ω² = (a - b) - b ω`. -/
def conj (z : EisensteinInt) : EisensteinInt := ⟨z.a - z.b, -z.b⟩

@[simp] lemma conj_a (z : EisensteinInt) : z.conj.a = z.a - z.b := rfl
@[simp] lemma conj_b (z : EisensteinInt) : z.conj.b = -z.b := rfl
@[simp] lemma conj_conj (z : EisensteinInt) : z.conj.conj = z := by refine EisensteinInt.ext ?_ ?_ <;> simp
@[simp] lemma conj_zero : (0 : EisensteinInt).conj = 0 := by refine EisensteinInt.ext ?_ ?_ <;> simp
@[simp] lemma conj_one : (1 : EisensteinInt).conj = 1 := by refine EisensteinInt.ext ?_ ?_ <;> simp
@[simp] lemma conj_neg (z : EisensteinInt) : (-z).conj = -z.conj := by
  refine EisensteinInt.ext ?_ ?_
  · simp; ring
  · simp
@[simp] lemma conj_add (z w : EisensteinInt) : (z + w).conj = z.conj + w.conj := by
  refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)
@[simp] lemma conj_sub (z w : EisensteinInt) : (z - w).conj = z.conj - w.conj := by
  refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)
@[simp] lemma conj_mul (z w : EisensteinInt) : (z * w).conj = z.conj * w.conj := by
  refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)
@[simp] lemma conj_pow (z : EisensteinInt) (k : ℕ) : (z ^ k).conj = z.conj ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, conj_mul, ih]
@[simp] lemma conj_intCast (n : ℤ) : (n : EisensteinInt).conj = n := by refine EisensteinInt.ext ?_ ?_ <;> simp
@[simp] lemma conj_natCast (n : ℕ) : (n : EisensteinInt).conj = n := by refine EisensteinInt.ext ?_ ?_ <;> simp

lemma conj_sum {ι : Type*} (s : Finset ι) (f : ι → EisensteinInt) :
    (∑ i ∈ s, f i).conj = ∑ i ∈ s, (f i).conj := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, conj_add, ih]

/-- Algebraic norm `N(a + b ω) = a² - a b + b²`. -/
def norm (z : EisensteinInt) : ℤ := z.a ^ 2 - z.a * z.b + z.b ^ 2

lemma four_mul_norm (z : EisensteinInt) :
    4 * z.norm = (2 * z.a - z.b) ^ 2 + 3 * z.b ^ 2 := by
  unfold norm; ring

lemma four_mul_norm' (z : EisensteinInt) :
    4 * z.norm = 3 * z.a ^ 2 + (2 * z.b - z.a) ^ 2 := by
  unfold norm; ring

lemma two_mul_norm (z : EisensteinInt) :
    2 * z.norm = z.a ^ 2 + z.b ^ 2 + (z.a - z.b) ^ 2 := by
  unfold norm; ring

lemma norm_nonneg (z : EisensteinInt) : 0 ≤ z.norm := by
  have h := four_mul_norm z
  have : 0 ≤ (2 * z.a - z.b) ^ 2 + 3 * z.b ^ 2 := by positivity
  linarith

@[simp] lemma norm_zero : (0 : EisensteinInt).norm = 0 := rfl
@[simp] lemma norm_one : (1 : EisensteinInt).norm = 1 := rfl
@[simp] lemma norm_neg (z : EisensteinInt) : (-z).norm = z.norm := by
  unfold EisensteinInt.norm; simp
@[simp] lemma norm_conj (z : EisensteinInt) : z.conj.norm = z.norm := by
  unfold EisensteinInt.norm; simp; ring
@[simp] lemma norm_intCast (n : ℤ) : (n : EisensteinInt).norm = n * n := by
  unfold EisensteinInt.norm; simp; ring
@[simp] lemma norm_natCast (n : ℕ) : (n : EisensteinInt).norm = (n : ℤ) * n := by
  unfold EisensteinInt.norm; simp; ring

lemma norm_mul (z w : EisensteinInt) : (z * w).norm = z.norm * w.norm := by
  unfold EisensteinInt.norm; simp; ring

lemma norm_pow (z : EisensteinInt) (k : ℕ) : (z ^ k).norm = z.norm ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, norm_mul, ih]

lemma mul_conj (z : EisensteinInt) : z * z.conj = (z.norm : EisensteinInt) := by
  unfold EisensteinInt.norm
  refine EisensteinInt.ext ?_ ?_ <;> (simp [pow_two]; ring)

lemma norm_eq_zero {z : EisensteinInt} : z.norm = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h4 := four_mul_norm z
    rw [h, mul_zero] at h4
    have hb2 : z.b ^ 2 = 0 := by nlinarith [sq_nonneg (2 * z.a - z.b), sq_nonneg z.b]
    have hb : z.b = 0 := sq_eq_zero_iff.mp hb2
    have ha2 : (2 * z.a - 0) ^ 2 = 0 := by rw [hb] at h4; linarith
    have ha : z.a = 0 := by
      have := sq_eq_zero_iff.mp ha2
      omega
    exact EisensteinInt.ext ha hb
  · rintro rfl; exact norm_zero

lemma norm_pos {z : EisensteinInt} (hz : z ≠ 0) : 0 < z.norm :=
  lt_of_le_of_ne (norm_nonneg z) (fun h ↦ hz (norm_eq_zero.mp h.symm))

instance : Nontrivial EisensteinInt := ⟨⟨0, 1, fun h ↦ by simpa using congrArg EisensteinInt.a h⟩⟩

instance : NoZeroDivisors EisensteinInt where
  eq_zero_or_eq_zero_of_mul_eq_zero {z w} h := by
    have hn : z.norm * w.norm = 0 := by rw [← norm_mul, h, norm_zero]
    rcases mul_eq_zero.mp hn with h1 | h1
    · exact Or.inl (norm_eq_zero.mp h1)
    · exact Or.inr (norm_eq_zero.mp h1)

instance : IsDomain EisensteinInt := NoZeroDivisors.to_isDomain EisensteinInt

lemma intCast_dvd_intCast {m n : ℤ} : ((m : EisensteinInt) ∣ (n : EisensteinInt)) ↔ m ∣ n := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c.a, by simpa using congrArg EisensteinInt.a hc⟩
  · rintro ⟨c, rfl⟩
    exact ⟨(c : EisensteinInt), by refine EisensteinInt.ext ?_ ?_ <;> simp⟩

lemma intCast_dvd (m : ℤ) (z : EisensteinInt) :
    (m : EisensteinInt) ∣ z ↔ m ∣ z.a ∧ m ∣ z.b := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨⟨c.a, by simp⟩, ⟨c.b, by simp⟩⟩
  · rintro ⟨⟨ca, ha⟩, ⟨cb, hb⟩⟩
    exact ⟨⟨ca, cb⟩, by refine EisensteinInt.ext ?_ ?_ <;> simp [ha, hb]⟩

/-- Nearest-integer Euclidean division on `EisensteinInt`. -/
def ediv (x y : EisensteinInt) : EisensteinInt :=
  if y = 0 then 0
  else
    let N := y.norm
    let z := x * y.conj
    ⟨(2 * z.a + N) / (2 * N), (2 * z.b + N) / (2 * N)⟩

def emod (x y : EisensteinInt) : EisensteinInt := x - y * ediv x y

lemma emod_norm_lt (x : EisensteinInt) {y : EisensteinInt} (hy : y ≠ 0) :
    (emod x y).norm < y.norm := by
  have hN : 0 < y.norm := norm_pos hy
  have h2N : 0 < 2 * y.norm := by linarith
  set N := y.norm
  set z := x * y.conj
  set qa := (2 * z.a + N) / (2 * N)
  set qb := (2 * z.b + N) / (2 * N)
  have hdiv : ediv x y = ⟨qa, qb⟩ := by simp [ediv, hy, N, z, qa, qb]
  have hrem_eq : emod x y * y.conj = ⟨z.a - N * qa, z.b - N * qb⟩ := by
    calc emod x y * y.conj
        = x * y.conj - (y * y.conj) * ediv x y := by unfold emod; ring
      _ = z - (N : EisensteinInt) * ⟨qa, qb⟩ := by rw [mul_conj, hdiv]
      _ = ⟨z.a - N * qa, z.b - N * qb⟩ := by refine EisensteinInt.ext ?_ ?_ <;> simp
  set u := 2 * (z.a - N * qa)
  set v := 2 * (z.b - N * qb)
  have hu_eq : u = (2 * z.a + N) % (2 * N) - N := by
    have h1 := Int.emod_add_mul_ediv (2 * z.a + N) (2 * N)
    change (2 * z.a + N) % (2 * N) + 2 * N * qa = 2 * z.a + N at h1
    dsimp [u]
    linarith
  have hv_eq : v = (2 * z.b + N) % (2 * N) - N := by
    have h1 := Int.emod_add_mul_ediv (2 * z.b + N) (2 * N)
    change (2 * z.b + N) % (2 * N) + 2 * N * qb = 2 * z.b + N at h1
    dsimp [v]
    linarith
  have hu_lo : -N ≤ u := by
    rw [hu_eq]; linarith [Int.emod_nonneg (2 * z.a + N) h2N.ne']
  have hu_hi : u < N := by
    rw [hu_eq]; linarith [Int.emod_lt_of_pos (2 * z.a + N) h2N]
  have hv_lo : -N ≤ v := by
    rw [hv_eq]; linarith [Int.emod_nonneg (2 * z.b + N) h2N.ne']
  have hv_hi : v < N := by
    rw [hv_eq]; linarith [Int.emod_lt_of_pos (2 * z.b + N) h2N]
  have hu2 : u ^ 2 ≤ N ^ 2 := by nlinarith
  have hv2 : v ^ 2 ≤ N ^ 2 := by nlinarith
  have hquad : u ^ 2 - u * v + v ^ 2 ≤ 3 * N ^ 2 := by
    have : 0 ≤ 3 * (N ^ 2 - u ^ 2) + 3 * (N ^ 2 - v ^ 2) + (u + v) ^ 2 := by positivity
    linarith
  have hlt4 : 4 * ((emod x y).norm * N) < 4 * (N * N) := by
    have hnorm_prod : (emod x y).norm * N = (z.a - N * qa) ^ 2 -
        (z.a - N * qa) * (z.b - N * qb) + (z.b - N * qb) ^ 2 := by
      have h1 := congrArg EisensteinInt.norm hrem_eq
      rw [norm_mul, norm_conj] at h1
      simpa [norm, N] using h1
    have h4 : 4 * ((emod x y).norm * N) = u ^ 2 - u * v + v ^ 2 := by
      rw [hnorm_prod]; dsimp [u, v]; ring
    rw [h4]
    nlinarith
  nlinarith

instance : EuclideanDomain EisensteinInt where
  quotient := ediv
  quotient_zero _ := by simp [ediv]
  remainder := emod
  quotient_mul_add_remainder_eq x y := by unfold emod; ring
  r x y := x.norm.natAbs < y.norm.natAbs
  r_wellFounded := InvImage.wf (fun z : EisensteinInt ↦ z.norm.natAbs) wellFounded_lt
  remainder_lt x {y} hy := by
    have hlt := emod_norm_lt x hy
    exact (Int.ofNat_lt).mp (by
      rw [Int.natAbs_of_nonneg (norm_nonneg _), Int.natAbs_of_nonneg (norm_nonneg _)]
      exact hlt)
  mul_left_not_lt a {b} hb := by
    rw [not_lt]
    have hb1 : 1 ≤ b.norm := norm_pos hb
    have hle : a.norm ≤ (a * b).norm := by
      rw [norm_mul]
      exact le_mul_of_one_le_right (norm_nonneg a) hb1
    exact (Int.ofNat_le).mp (by
      rw [Int.natAbs_of_nonneg (norm_nonneg _), Int.natAbs_of_nonneg (norm_nonneg _)]
      exact hle)

lemma norm_eq_one_iff_isUnit (u : EisensteinInt) : u.norm = 1 ↔ IsUnit u := by
  constructor
  · intro h
    refine IsUnit.of_mul_eq_one u.conj ?_
    rw [mul_conj, h, Int.cast_one]
  · rintro ⟨⟨u, v, huv, _⟩, rfl⟩
    change u.norm = 1
    have hn : u.norm * v.norm = 1 := by rw [← norm_mul, huv, norm_one]
    have hv1 : 1 ≤ v.norm := by
      by_contra hv0
      have h0 : v.norm = 0 := by linarith [norm_nonneg v]
      rw [h0, mul_zero] at hn
      omega
    nlinarith [norm_nonneg u]

/-- The 6 units of `ℤ[ω]`: `±1, ±ω, ±(1 + ω)`. -/
lemma unit_cases {u : EisensteinInt} (hu : IsUnit u) :
    u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ ∨ u = ⟨1, 1⟩ ∨ u = ⟨-1, -1⟩ := by
  have h := (norm_eq_one_iff_isUnit u).mpr hu
  have h4 := four_mul_norm u
  have h4' := four_mul_norm' u
  rw [h] at h4 h4'
  obtain ⟨a, b⟩ := u
  simp only at h4 h4'
  have hb2 : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * a - b)]
  have ha2 : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * b - a)]
  have hb : b = -1 ∨ b = 0 ∨ b = 1 := by
    have : -1 ≤ b ∧ b ≤ 1 := abs_le_of_sq_le_sq' (by linarith) (by norm_num)
    omega
  have ha : a = -1 ∨ a = 0 ∨ a = 1 := by
    have : -1 ≤ a ∧ a ≤ 1 := abs_le_of_sq_le_sq' (by linarith) (by norm_num)
    omega
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · exact Or.inr (Or.inl rfl)
  · exact absurd h4 (by norm_num)
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact absurd h4 (by norm_num)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact absurd h4 (by norm_num)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

end EisensteinInt

/- ### 2. Primary Index Set `eisSet` and Arithmetic Function `c27` -/

open EisensteinInt

lemma eis_mod_mul {a b c d : ℤ} (ha : a % 3 = 1) (hb : b % 3 = 0)
    (hc : c % 3 = 1) (hd : d % 3 = 0) :
    (a * c - b * d) % 3 = 1 ∧ (a * d + b * c - b * d) % 3 = 0 := by
  obtain ⟨a', rfl⟩ : ∃ k, a = 3 * k + 1 := ⟨a / 3, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ k, b = 3 * k := ⟨b / 3, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ k, c = 3 * k + 1 := ⟨c / 3, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ k, d = 3 * k := ⟨d / 3, by omega⟩
  have e1 : (3 * a' + 1) * (3 * c' + 1) - (3 * b') * (3 * d') =
      3 * (3 * a' * c' + a' + c' - 3 * b' * d') + 1 := by ring
  have e2 : (3 * a' + 1) * (3 * d') + (3 * b') * (3 * c' + 1) - (3 * b') * (3 * d') =
      3 * (3 * a' * d' + d' + 3 * b' * c' + b' - 3 * b' * d') := by ring
  rw [e1, e2]
  constructor <;> omega

lemma eis_mod_cancel {a b c d : ℤ} (ha : a % 3 = 1) (hb : b % 3 = 0)
    (h1 : (a * c - b * d) % 3 = 1) (h2 : (a * d + b * c - b * d) % 3 = 0) :
    c % 3 = 1 ∧ d % 3 = 0 := by
  obtain ⟨a', rfl⟩ : ∃ k, a = 3 * k + 1 := ⟨a / 3, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ k, b = 3 * k := ⟨b / 3, by omega⟩
  have e2 : (3 * a' + 1) * d + (3 * b') * c - (3 * b') * d =
      3 * (a' * d + b' * c - b' * d) + d := by ring
  rw [e2] at h2
  have hd : d % 3 = 0 := by omega
  obtain ⟨d', rfl⟩ : ∃ k, d = 3 * k := ⟨d / 3, by omega⟩
  have e1 : (3 * a' + 1) * c - (3 * b') * (3 * d') = 3 * (a' * c - 3 * b' * d') + c := by ring
  rw [e1] at h1
  exact ⟨by omega, hd⟩

lemma eis_mod_norm {a b : ℤ} (ha : a % 3 = 1) (hb : b % 3 = 0) :
    (a ^ 2 - a * b + b ^ 2) % 3 = 1 := by
  obtain ⟨a', rfl⟩ : ∃ k, a = 3 * k + 1 := ⟨a / 3, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ k, b = 3 * k := ⟨b / 3, by omega⟩
  have e : (3 * a' + 1) ^ 2 - (3 * a' + 1) * (3 * b') + (3 * b') ^ 2 =
      3 * (3 * a' ^ 2 + 2 * a' - 3 * a' * b' - b' + 3 * b' ^ 2) + 1 := by ring
  rw [e]
  omega

/-- Primary Eisenstein integers of norm `n`: `a ≡ 1 (mod 3)` and `b ≡ 0 (mod 3)`. -/
def eisSet (n : ℕ) : Finset EisensteinInt :=
  (((Finset.Icc (-2 * (n : ℤ)) (2 * (n : ℤ))) ×ˢ
    (Finset.Icc (-2 * (n : ℤ)) (2 * (n : ℤ)))).filter
    (fun v : ℤ × ℤ ↦ v.1 ^ 2 - v.1 * v.2 + v.2 ^ 2 = n ∧ v.1 % 3 = 1 ∧ v.2 % 3 = 0)).image
    (fun v : ℤ × ℤ ↦ (⟨v.1, v.2⟩ : EisensteinInt))

lemma eis_mem_set {n : ℕ} {α : EisensteinInt} :
    α ∈ eisSet n ↔ α.norm = n ∧ α.a % 3 = 1 ∧ α.b % 3 = 0 := by
  unfold eisSet
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨-, h1, h2, h3⟩, rfl⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have hn_le : (n : ℤ) ≤ (n : ℤ) ^ 2 := Int.le_self_sq (n : ℤ)
    have h4 := four_mul_norm α
    have h4' := four_mul_norm' α
    rw [h1] at h4 h4'
    have ha_sq : α.a ^ 2 ≤ (2 * (n : ℤ)) ^ 2 := by nlinarith [sq_nonneg (2 * α.b - α.a)]
    have hb_sq : α.b ^ 2 ≤ (2 * (n : ℤ)) ^ 2 := by nlinarith [sq_nonneg (2 * α.a - α.b)]
    have ha_bd := abs_le_of_sq_le_sq' ha_sq (by positivity)
    have hb_bd := abs_le_of_sq_le_sq' hb_sq (by positivity)
    exact ⟨α.a, α.b, ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, h1, h2, h3⟩, rfl⟩

/-- Sum of primary Eisenstein integers of norm `n`. -/
def eisSum (n : ℕ) : EisensteinInt := ∑ α ∈ eisSet n, α

/-- The `q`-series / L-series coefficients `c27 n` of `η(3τ)² η(9τ)²`. -/
def c27 (n : ℕ) : ℤ := (eisSum n).a

lemma eis_conj_mem {n : ℕ} {α : EisensteinInt} (h : α ∈ eisSet n) : α.conj ∈ eisSet n := by
  rw [eis_mem_set] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [norm_conj]; exact h1, ?_, ?_⟩ <;> simp <;> omega

lemma eisSum_b_eq_zero (n : ℕ) : (eisSum n).b = 0 := by
  have hconj : (eisSum n).conj = eisSum n := by
    unfold eisSum
    rw [conj_sum]
    refine Finset.sum_nbij' (fun α ↦ α.conj) (fun α ↦ α.conj)
      (fun α hα ↦ eis_conj_mem hα) (fun α hα ↦ eis_conj_mem hα)
      (fun α _ ↦ conj_conj α) (fun α _ ↦ conj_conj α) (fun _ _ ↦ rfl)
  have hb := congrArg EisensteinInt.b hconj
  simp only [conj_b] at hb
  omega

lemma eisSum_eq_intCast (n : ℕ) : eisSum n = ((c27 n : ℤ) : EisensteinInt) := by
  refine EisensteinInt.ext ?_ ?_
  · rfl
  · exact eisSum_b_eq_zero n

lemma eisSet_eq_empty {n : ℕ} (h : n % 3 ≠ 1) : eisSet n = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro α hα
  rw [eis_mem_set] at hα
  have hmod := eis_mod_norm hα.2.1 hα.2.2
  change α.norm % 3 = 1 at hmod
  rw [hα.1] at hmod
  omega

lemma c27_eq_zero_of_mod_three {n : ℕ} (h : n % 3 ≠ 1) : c27 n = 0 := by
  unfold c27 eisSum
  rw [eisSet_eq_empty h, Finset.sum_empty, zero_a]

@[simp] lemma c27_zero : c27 0 = 0 := c27_eq_zero_of_mod_three (by decide)

lemma eis_eq_of_associated {α β : EisensteinInt} (h : Associated α β)
    (ha1 : α.a % 3 = 1) (ha2 : α.b % 3 = 0) (hb1 : β.a % 3 = 1) (hb2 : β.b % 3 = 0) :
    α = β := by
  obtain ⟨u, rfl⟩ := h
  rcases unit_cases u.isUnit with hu | hu | hu | hu | hu | hu
  · rw [hu]; refine EisensteinInt.ext ?_ ?_ <;> simp
  · exfalso; rw [hu] at hb1; simp at hb1; omega
  · exfalso; rw [hu] at hb2; simp at hb2; omega
  · exfalso; rw [hu] at hb2; simp at hb2; omega
  · exfalso; rw [hu] at hb2; simp at hb2; omega
  · exfalso; rw [hu] at hb2; simp at hb2; omega

lemma eis_exists_unit {α : EisensteinInt} (h3 : ¬ (3 : ℤ) ∣ α.norm) :
    ∃ u : EisensteinInt, IsUnit u ∧ (u * α).a % 3 = 1 ∧ (u * α).b % 3 = 0 := by
  have hnorm : ¬ (3 : ℤ) ∣ (α.a ^ 2 - α.a * α.b + α.b ^ 2) := h3
  have hcases : (α.a % 3 = 1 ∧ α.b % 3 = 0) ∨ (α.a % 3 = 2 ∧ α.b % 3 = 0) ∨
      (α.a % 3 = 0 ∧ α.b % 3 = 1) ∨ (α.a % 3 = 0 ∧ α.b % 3 = 2) ∨
      (α.a % 3 = 1 ∧ α.b % 3 = 1) ∨ (α.a % 3 = 2 ∧ α.b % 3 = 2) := by
    have ha : α.a % 3 = 0 ∨ α.a % 3 = 1 ∨ α.a % 3 = 2 := by omega
    have hb : α.b % 3 = 0 ∨ α.b % 3 = 1 ∨ α.b % 3 = 2 := by omega
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
    · exfalso; apply hnorm
      obtain ⟨ka, hka⟩ : ∃ k, α.a = 3 * k := ⟨α.a / 3, by omega⟩
      obtain ⟨kb, hkb⟩ : ∃ k, α.b = 3 * k := ⟨α.b / 3, by omega⟩
      exact ⟨3 * ka ^ 2 - 3 * ka * kb + 3 * kb ^ 2, by rw [hka, hkb]; ring⟩
    · exact Or.inr (Or.inr (Or.inl ⟨ha, hb⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb⟩)))
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb⟩))))
    · exfalso; apply hnorm
      obtain ⟨ka, hka⟩ : ∃ k, α.a = 3 * k + 1 := ⟨α.a / 3, by omega⟩
      obtain ⟨kb, hkb⟩ : ∃ k, α.b = 3 * k + 2 := ⟨α.b / 3, by omega⟩
      exact ⟨3 * ka ^ 2 - 3 * ka * kb + 3 * kb ^ 2 + 3 * kb + 1, by rw [hka, hkb]; ring⟩
    · exact Or.inr (Or.inl ⟨ha, hb⟩)
    · exfalso; apply hnorm
      obtain ⟨ka, hka⟩ : ∃ k, α.a = 3 * k + 2 := ⟨α.a / 3, by omega⟩
      obtain ⟨kb, hkb⟩ : ∃ k, α.b = 3 * k + 1 := ⟨α.b / 3, by omega⟩
      exact ⟨3 * ka ^ 2 + 3 * ka - 3 * ka * kb + 3 * kb ^ 2 + 1, by rw [hka, hkb]; ring⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hb⟩))))
  rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨⟨1, 0⟩, (norm_eq_one_iff_isUnit _).mp (by decide), by simp; omega, by simp; omega⟩
  · exact ⟨⟨-1, 0⟩, (norm_eq_one_iff_isUnit _).mp (by decide), by simp; omega, by simp; omega⟩
  · exact ⟨⟨-1, -1⟩, (norm_eq_one_iff_isUnit _).mp (by decide), by simp; omega, by simp; omega⟩
  · exact ⟨⟨1, 1⟩, (norm_eq_one_iff_isUnit _).mp (by decide), by simp; omega, by simp; omega⟩
  · exact ⟨⟨0, -1⟩, (norm_eq_one_iff_isUnit _).mp (by decide), by simp; omega, by simp; omega⟩
  · exact ⟨⟨0, 1⟩, (norm_eq_one_iff_isUnit _).mp (by decide), by simp; omega, by simp; omega⟩

lemma eisSet_one : eisSet 1 = {1} := by
  ext α
  rw [eis_mem_set, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hu : IsUnit α := (norm_eq_one_iff_isUnit α).mp (by simpa using h1)
    exact eis_eq_of_associated (associated_one_iff_isUnit.mpr hu) h2 h3 rfl rfl
  · rintro rfl
    exact ⟨by simp, rfl, rfl⟩

@[simp] lemma eisSum_one : eisSum 1 = 1 := by rw [eisSum, eisSet_one, Finset.sum_singleton]
@[simp] lemma c27_one : c27 1 = 1 := by unfold c27; rw [eisSum_one, one_a]

lemma eis_mul_mem {m n : ℕ} {β γ : EisensteinInt} (hβ : β ∈ eisSet m) (hγ : γ ∈ eisSet n) :
    β * γ ∈ eisSet (m * n) := by
  rw [eis_mem_set] at hβ hγ ⊢
  have hm := eis_mod_mul hβ.2.1 hβ.2.2 hγ.2.1 hγ.2.2
  refine ⟨by rw [norm_mul, hβ.1, hγ.1, Nat.cast_mul], hm.1, hm.2⟩

lemma eis_mem_of_mul_mem {k m : ℕ} {β γ : EisensteinInt}
    (hβ : β ∈ eisSet k) (h : β * γ ∈ eisSet (k * m)) : γ ∈ eisSet m := by
  rw [eis_mem_set] at hβ h ⊢
  have hk3 : (k : ℤ) % 3 = 1 := by rw [← hβ.1]; exact eis_mod_norm hβ.2.1 hβ.2.2
  have hk0 : (k : ℤ) ≠ 0 := by omega
  have hm := eis_mod_cancel hβ.2.1 hβ.2.2 h.2.1 h.2.2
  refine ⟨?_, hm.1, hm.2⟩
  have hn := h.1
  rw [norm_mul, hβ.1, Nat.cast_mul] at hn
  exact mul_left_cancel₀ hk0 hn

lemma eis_pow_mem {n : ℕ} {β : EisensteinInt} (hβ : β ∈ eisSet n) (k : ℕ) :
    β ^ k ∈ eisSet (n ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, eisSet_one]; exact Finset.mem_singleton_self 1
  | succ k ih => rw [pow_succ, pow_succ]; exact eis_mul_mem ih hβ

lemma eis_norm_gcd {m n : ℕ} (h : m.Coprime n) {α : EisensteinInt}
    (hα : α.norm = (m : ℤ) * n) : (EuclideanDomain.gcd α (m : EisensteinInt)).norm = m := by
  have h1 : EuclideanDomain.gcd α (m : EisensteinInt) ∣ α := EuclideanDomain.gcd_dvd_left _ _
  have h2 : EuclideanDomain.gcd α (m : EisensteinInt) ∣ (m : EisensteinInt) :=
    EuclideanDomain.gcd_dvd_right _ _
  have hgxy := EuclideanDomain.gcd_eq_gcd_ab α (m : EisensteinInt)
  generalize EuclideanDomain.gcdA α (m : EisensteinInt) = x at hgxy
  generalize EuclideanDomain.gcdB α (m : EisensteinInt) = y at hgxy
  generalize EuclideanDomain.gcd α (m : EisensteinInt) = g at h1 h2 hgxy ⊢
  have h3 : g.norm ∣ (m : ℤ) * n := by
    obtain ⟨c, hc⟩ := h1
    rw [← hα, hc, norm_mul]
    exact ⟨c.norm, rfl⟩
  have h4 : g.norm ∣ (m : ℤ) * m := by
    obtain ⟨c, hc⟩ := h2
    have hm : (m : EisensteinInt).norm = (m : ℤ) * m := norm_natCast m
    rw [← hm, hc, norm_mul]
    exact ⟨c.norm, rfl⟩
  have h5 : g.norm ∣ (m : ℤ) := by
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr h
    have e : (m : ℤ) = u * ((m : ℤ) * m) + v * ((m : ℤ) * n) := by
      linear_combination (-(m : ℤ)) * huv
    rw [e]
    exact dvd_add (Dvd.dvd.mul_left h4 u) (Dvd.dvd.mul_left h3 v)
  have h6 : (m : ℤ) ∣ g.norm := by
    rw [← intCast_dvd_intCast, ← mul_conj]
    have hαα : α * α.conj = (m : EisensteinInt) * n := by
      rw [mul_conj, hα]
      push_cast; ring
    have e : ((m : ℤ) : EisensteinInt) = (m : EisensteinInt) := Int.cast_natCast m
    rw [e]
    refine ⟨(n : EisensteinInt) * (x * x.conj) + α * x * y.conj + y * α.conj * x.conj +
      (m : EisensteinInt) * (y * y.conj), ?_⟩
    rw [hgxy, conj_add, conj_mul, conj_mul, conj_natCast]
    linear_combination (x * x.conj) * hαα
  exact Int.dvd_antisymm (norm_nonneg g) (Int.natCast_nonneg m) h5 h6

lemma eis_exists_factor {m n : ℕ} (h : m.Coprime n) {α : EisensteinInt}
    (hα : α ∈ eisSet (m * n)) : ∃ β ∈ eisSet m, ∃ γ ∈ eisSet n, β * γ = α := by
  obtain ⟨h1, h2, h3⟩ := eis_mem_set.mp hα
  have h1' : α.norm = (m : ℤ) * n := by rw [h1, Nat.cast_mul]
  have hnorm3 : α.norm % 3 = 1 := eis_mod_norm h2 h3
  have hg := eis_norm_gcd h h1'
  have hgdvd : EuclideanDomain.gcd α (m : EisensteinInt) ∣ α := EuclideanDomain.gcd_dvd_left _ _
  generalize EuclideanDomain.gcd α (m : EisensteinInt) = g at hg hgdvd
  have hm_not3 : ¬ (3 : ℤ) ∣ g.norm := by
    rw [hg]
    rintro ⟨k, hk⟩
    have : ((m : ℤ) * n) % 3 = 0 := by rw [hk]; ring_nf; omega
    rw [← h1'] at this
    omega
  obtain ⟨u, hu, hu1, hu2⟩ := eis_exists_unit hm_not3
  have hβ : u * g ∈ eisSet m := by
    rw [eis_mem_set]
    refine ⟨by rw [norm_mul, hg, (norm_eq_one_iff_isUnit u).mpr hu, one_mul], hu1, hu2⟩
  obtain ⟨γ, hγ⟩ := (hu.mul_left_dvd).mpr hgdvd
  rw [hγ] at hα
  exact ⟨u * g, hβ, γ, eis_mem_of_mul_mem hβ hα, hγ.symm⟩

lemma eis_isCoprime {m n : ℕ} (h : m.Coprime n) {β γ : EisensteinInt}
    (hβ : β.norm = m) (hγ : γ.norm = n) : IsCoprime β γ := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr h
  refine ⟨(u : EisensteinInt) * β.conj, (v : EisensteinInt) * γ.conj, ?_⟩
  have h1 : β * β.conj = ((m : ℤ) : EisensteinInt) := by rw [mul_conj, hβ]
  have h2 : γ * γ.conj = ((n : ℤ) : EisensteinInt) := by rw [mul_conj, hγ]
  have h3 : ((u * m + v * n : ℤ) : EisensteinInt) = 1 := by rw [huv, Int.cast_one]
  push_cast at h1 h2 h3
  linear_combination (u : EisensteinInt) * h1 + (v : EisensteinInt) * h2 + h3

lemma eis_factor_unique {m n : ℕ} (h : m.Coprime n) {β β' γ γ' : EisensteinInt}
    (hβ : β ∈ eisSet m) (hβ' : β' ∈ eisSet m) (hγ : γ ∈ eisSet n) (hγ' : γ' ∈ eisSet n)
    (he : β * γ = β' * γ') : β = β' ∧ γ = γ' := by
  rw [eis_mem_set] at hβ hβ' hγ hγ'
  have h1 : β ∣ β' := (eis_isCoprime h hβ.1 hγ'.1).dvd_of_dvd_mul_right ⟨γ, he.symm⟩
  have h2 : β' ∣ β := (eis_isCoprime h hβ'.1 hγ.1).dvd_of_dvd_mul_right ⟨γ', he⟩
  have h3 : β = β' := eis_eq_of_associated (associated_of_dvd_dvd h1 h2) hβ.2.1 hβ.2.2 hβ'.2.1 hβ'.2.2
  refine ⟨h3, ?_⟩
  subst h3
  have hβ0 : β ≠ 0 := by rintro rfl; simp at hβ
  exact mul_left_cancel₀ hβ0 he

lemma eisSum_mul {m n : ℕ} (h : m.Coprime n) : eisSum (m * n) = eisSum m * eisSum n := by
  have himg : eisSet (m * n) = (eisSet m ×ˢ eisSet n).image
      (fun q : EisensteinInt × EisensteinInt ↦ q.1 * q.2) := by
    ext α
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · intro hα
      obtain ⟨β, hβ, γ, hγ, e⟩ := eis_exists_factor h hα
      exact ⟨β, γ, ⟨hβ, hγ⟩, e⟩
    · rintro ⟨β, γ, ⟨hβ, hγ⟩, rfl⟩
      exact eis_mul_mem hβ hγ
  have hinj : Set.InjOn (fun q : EisensteinInt × EisensteinInt ↦ q.1 * q.2)
      ((eisSet m ×ˢ eisSet n : Finset (EisensteinInt × EisensteinInt)) :
        Set (EisensteinInt × EisensteinInt)) := by
    rintro ⟨β, γ⟩ hq ⟨β', γ'⟩ hq' he
    rw [Finset.mem_coe, Finset.mem_product] at hq hq'
    obtain ⟨e1, e2⟩ := eis_factor_unique h hq.1 hq'.1 hq.2 hq'.2 he
    exact Prod.ext e1 e2
  unfold eisSum
  rw [himg, Finset.sum_image hinj, Finset.sum_product, Finset.sum_mul_sum]

lemma c27_mul {m n : ℕ} (h : m.Coprime n) : c27 (m * n) = c27 m * c27 n := by
  have heq := eisSum_mul h
  rw [eisSum_eq_intCast, eisSum_eq_intCast, eisSum_eq_intCast] at heq
  simpa using congrArg EisensteinInt.a heq

/-- Prime-power recurrences of `c27` for ramified (`p = 3`), inert (`p ≡ 2 mod 3`, including `2`),
and split (`p ≡ 1 mod 3`) primes. -/
lemma c27_three_pow (j : ℕ) : c27 (3 ^ (j + 1)) = 0 :=
  c27_eq_zero_of_mod_three (by rw [pow_succ]; omega)

lemma eis_norm_ne_of_mod_three_eq_two {p : ℕ} (h2 : p % 3 = 2) (z : EisensteinInt) :
    z.norm ≠ p := by
  intro hn
  have hmod : (z.a ^ 2 - z.a * z.b + z.b ^ 2) % 3 = 2 := by
    change z.norm % 3 = 2
    rw [hn]
    omega
  have ha : z.a % 3 = 0 ∨ z.a % 3 = 1 ∨ z.a % 3 = 2 := by omega
  have hb : z.b % 3 = 0 ∨ z.b % 3 = 1 ∨ z.b % 3 = 2 := by omega
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
  all_goals
    obtain ⟨ka, hka⟩ : ∃ k, z.a = 3 * k + z.a % 3 := ⟨z.a / 3, by omega⟩
    obtain ⟨kb, hkb⟩ : ∃ k, z.b = 3 * k + z.b % 3 := ⟨z.b / 3, by omega⟩
    rw [hka, hkb, ha, hb] at hmod
    ring_nf at hmod
    omega

lemma eis_prime_natCast_of_mod_three_eq_two {p : ℕ} (hp : p.Prime) (h2 : p % 3 = 2) :
    Prime (p : EisensteinInt) := by
  apply Irreducible.prime
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have h1 := (norm_eq_one_iff_isUnit (p : EisensteinInt)).mpr hu
    rw [norm_natCast] at h1
    have hp2 := hp.two_le
    nlinarith
  · intro u v huv
    have hn : u.norm * v.norm = (p : ℤ) ^ 2 := by
      have h1 := congrArg EisensteinInt.norm huv
      rw [norm_natCast, norm_mul] at h1
      linarith
    have hn_nat : u.norm.natAbs * v.norm.natAbs = p ^ 2 := by
      have h1 := congrArg Int.natAbs hn
      rwa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h1
    obtain ⟨k, hk, hku⟩ := (Nat.dvd_prime_pow hp).mp ⟨v.norm.natAbs, hn_nat.symm⟩
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · left
      rw [pow_zero] at hku
      exact (norm_eq_one_iff_isUnit u).mp (by
        have := norm_nonneg u; omega)
    · exfalso
      rw [pow_one] at hku
      have hu_norm : u.norm = p := by have := norm_nonneg u; omega
      exact eis_norm_ne_of_mod_three_eq_two h2 u hu_norm
    · right
      rw [hku] at hn_nat
      have hv1 : v.norm.natAbs = 1 :=
        Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by rw [hn_nat, mul_one])
      exact (norm_eq_one_iff_isUnit v).mp (by have := norm_nonneg v; omega)

lemma eisSum_inert_succ_succ {p : ℕ} (hp : p.Prime) (h2 : p % 3 = 2) (j : ℕ) :
    eisSum (p ^ (j + 2)) = -(p : EisensteinInt) * eisSum (p ^ j) := by
  have hprime := eis_prime_natCast_of_mod_three_eq_two hp h2
  have hpp : -(p : EisensteinInt) ∈ eisSet (p * p) := by
    rw [eis_mem_set]
    refine ⟨by rw [EisensteinInt.norm_neg, norm_natCast, Nat.cast_mul], ?_, ?_⟩
    · simp; omega
    · simp
  have hpow : p ^ (j + 2) = p * p * p ^ j := by ring
  have himg : eisSet (p ^ (j + 2)) =
      (eisSet (p ^ j)).image (fun β ↦ -(p : EisensteinInt) * β) := by
    ext α
    rw [Finset.mem_image]
    constructor
    · intro hα
      have hα' := eis_mem_set.mp hα
      have hdvd : (p : EisensteinInt) ∣ α * α.conj := by
        rw [mul_conj, hα'.1]
        push_cast
        exact ⟨(p : EisensteinInt) ^ (j + 1), by ring⟩
      have hdvd' : (p : EisensteinInt) ∣ α := by
        rcases hprime.dvd_or_dvd hdvd with hd | hd
        · exact hd
        · have e : ((p : ℤ) : EisensteinInt) = (p : EisensteinInt) := Int.cast_natCast p
          rw [← e, intCast_dvd] at hd ⊢
          simp only [conj_a, conj_b, dvd_neg] at hd
          exact ⟨by obtain ⟨hd1, hd2⟩ := hd; simpa using dvd_add hd1 hd2, hd.2⟩
      obtain ⟨β, hβ⟩ := hdvd'
      refine ⟨-β, ?_, by rw [hβ]; ring⟩
      have e : α = -(p : EisensteinInt) * -β := by rw [hβ]; ring
      rw [e, hpow] at hα
      exact eis_mem_of_mul_mem hpp hα
    · rintro ⟨β, hβ, rfl⟩
      rw [hpow]
      exact eis_mul_mem hpp hβ
  have hinj : Set.InjOn (fun β ↦ -(p : EisensteinInt) * β)
      (eisSet (p ^ j) : Set EisensteinInt) := by
    intro x _ y _ hxy
    have hp0 : -(p : EisensteinInt) ≠ 0 := by
      intro h0
      have := congrArg EisensteinInt.a h0
      simp at this
      exact hp.ne_zero this
    exact mul_left_cancel₀ hp0 hxy
  unfold eisSum
  rw [himg, Finset.sum_image hinj, Finset.mul_sum]

lemma c27_inert_prime {p : ℕ} (h2 : p % 3 = 2) : c27 p = 0 :=
  c27_eq_zero_of_mod_three (by omega)

lemma c27_inert_succ_succ {p : ℕ} (hp : p.Prime) (h2 : p % 3 = 2) (j : ℕ) :
    c27 (p ^ (j + 2)) = -(p : ℤ) * c27 (p ^ j) := by
  have heq := eisSum_inert_succ_succ hp h2 j
  rw [eisSum_eq_intCast, eisSum_eq_intCast] at heq
  simpa using congrArg EisensteinInt.a heq

lemma eis_prime_of_norm {p : ℕ} (hp : p.Prime) {w : EisensteinInt} (h : w.norm = p) :
    Prime w := by
  apply Irreducible.prime
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have h1 := (norm_eq_one_iff_isUnit w).mpr hu
    rw [h] at h1
    exact hp.ne_one (by exact_mod_cast h1)
  · intro u v huv
    have hn : u.norm * v.norm = p := by rw [← norm_mul, ← huv, h]
    have hn' : u.norm.natAbs * v.norm.natAbs = p := by
      rw [← Int.natAbs_mul, hn, Int.natAbs_natCast]
    rcases hp.eq_one_or_self_of_dvd _ ⟨v.norm.natAbs, hn'.symm⟩ with h1 | h1
    · exact Or.inl ((norm_eq_one_iff_isUnit u).mp (by have := norm_nonneg u; omega))
    · right
      rw [h1] at hn'
      have hv1 : v.norm.natAbs = 1 :=
        Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hn', mul_one])
      exact (norm_eq_one_iff_isUnit v).mp (by have := norm_nonneg v; omega)

lemma eis_not_conj_dvd {p : ℕ} (hp : p.Prime) {w : EisensteinInt} (hw : w ∈ eisSet p) :
    ¬ w.conj ∣ w := by
  intro ⟨c, hc⟩
  have hw' := eis_conj_mem hw
  rw [eis_mem_set] at hw hw'
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hn : w.conj.norm * c.norm = (p : ℤ) * 1 := by
    rw [← norm_mul, ← hc, hw.1, mul_one]
  rw [hw'.1] at hn
  have hc1 : c.norm = 1 := mul_left_cancel₀ hp0 hn
  have hu : IsUnit c := (norm_eq_one_iff_isUnit c).mp hc1
  have hassoc : Associated w.conj w := ⟨hu.unit, by rw [IsUnit.unit_spec]; exact hc.symm⟩
  have heq := eis_eq_of_associated hassoc hw'.2.1 hw'.2.2 hw.2.1 hw.2.2
  have hb0 : w.b = 0 := by
    have e := congrArg EisensteinInt.b heq
    simp at e
    omega
  have hnorm := hw.1
  unfold EisensteinInt.norm at hnorm
  rw [hb0] at hnorm
  have hsq : IsSquare (p : ℤ) := ⟨w.a, by linarith⟩
  exact (Nat.prime_iff_prime_int.mp hp).not_isSquare hsq

lemma eisSet_split_succ {p : ℕ} (hp : p.Prime) {w : EisensteinInt} (hw : w ∈ eisSet p) (k : ℕ) :
    eisSet (p ^ (k + 1)) =
      insert (w ^ (k + 1)) ((eisSet (p ^ k)).image (fun β ↦ w.conj * β)) := by
  have hs : w.conj ∈ eisSet p := eis_conj_mem hw
  have hsprime : Prime w.conj := eis_prime_of_norm hp (eis_mem_set.mp hs).1
  have hwpow : w ^ (k + 1) ∈ eisSet (p ^ (k + 1)) := eis_pow_mem hw (k + 1)
  have hws : w * w.conj = (p : EisensteinInt) := by
    rw [mul_conj, (eis_mem_set.mp hw).1, Int.cast_natCast]
  ext α
  rw [Finset.mem_insert, Finset.mem_image]
  constructor
  · intro hα
    by_cases hdvd : w.conj ∣ α
    · right
      obtain ⟨β, rfl⟩ := hdvd
      rw [pow_succ'] at hα
      exact ⟨β, eis_mem_of_mul_mem hs hα, rfl⟩
    · left
      have hα' := eis_mem_set.mp hα
      have hpow : w.conj ^ (k + 1) ∣ α * α.conj := by
        rw [mul_conj, hα'.1]
        push_cast
        rw [← hws, mul_pow]
        exact ⟨w ^ (k + 1), by ring⟩
      have h1 : w.conj ^ (k + 1) ∣ α.conj := hsprime.pow_dvd_of_dvd_mul_left _ hdvd hpow
      obtain ⟨c, hc⟩ := h1
      have h2 : α = w ^ (k + 1) * c.conj := by
        have e := congrArg EisensteinInt.conj hc
        rwa [conj_conj, conj_mul, conj_pow, conj_conj] at e
      have hpk : ((p : ℤ) ^ (k + 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
      have hwpow' := eis_mem_set.mp hwpow
      have hn : (w ^ (k + 1)).norm * c.conj.norm = (p : ℤ) ^ (k + 1) * 1 := by
        rw [← norm_mul, ← h2, hα'.1]
        push_cast; ring
      rw [hwpow'.1] at hn
      push_cast at hn
      have hc1 : c.conj.norm = 1 := mul_left_cancel₀ hpk hn
      have hu : IsUnit c.conj := (norm_eq_one_iff_isUnit _).mp hc1
      have hassoc : Associated (w ^ (k + 1)) α :=
        ⟨hu.unit, by rw [IsUnit.unit_spec]; exact h2.symm⟩
      exact (eis_eq_of_associated hassoc hwpow'.2.1 hwpow'.2.2 hα'.2.1 hα'.2.2).symm
  · rintro (rfl | ⟨β, hβ, rfl⟩)
    · exact hwpow
    · rw [pow_succ']
      exact eis_mul_mem hs hβ

lemma eisSum_split_succ {p : ℕ} (hp : p.Prime) {w : EisensteinInt} (hw : w ∈ eisSet p) (k : ℕ) :
    eisSum (p ^ (k + 1)) = w ^ (k + 1) + w.conj * eisSum (p ^ k) := by
  have hs : w.conj ∈ eisSet p := eis_conj_mem hw
  have hsprime : Prime w.conj := eis_prime_of_norm hp (eis_mem_set.mp hs).1
  have hnotin : w ^ (k + 1) ∉ (eisSet (p ^ k)).image (fun β ↦ w.conj * β) := by
    rw [Finset.mem_image]
    rintro ⟨β, -, hβ⟩
    exact eis_not_conj_dvd hp hw (hsprime.dvd_of_dvd_pow ⟨β, hβ.symm⟩)
  have hinj : Set.InjOn (fun β ↦ w.conj * β) (eisSet (p ^ k) : Set EisensteinInt) := by
    intro x _ y _ hxy
    exact mul_left_cancel₀ hsprime.ne_zero hxy
  unfold eisSum
  rw [eisSet_split_succ hp hw k, Finset.sum_insert hnotin, Finset.sum_image hinj, Finset.mul_sum]

lemma eisSum_split_prime {p : ℕ} (hp : p.Prime) {w : EisensteinInt} (hw : w ∈ eisSet p) :
    eisSum p = w + w.conj := by
  simpa using eisSum_split_succ hp hw 0

lemma c27_split_prime {p : ℕ} (hp : p.Prime) {w : EisensteinInt} (hw : w ∈ eisSet p) :
    c27 p = 2 * w.a - w.b := by
  unfold c27
  rw [eisSum_split_prime hp hw]
  simp; ring

lemma c27_split_succ_succ {p : ℕ} (hp : p.Prime) {w : EisensteinInt} (hw : w ∈ eisSet p) (k : ℕ) :
    c27 (p ^ (k + 2)) = c27 p * c27 (p ^ (k + 1)) - (p : ℤ) * c27 (p ^ k) := by
  have h1 := eisSum_split_succ hp hw (k + 1)
  have h2 := eisSum_split_succ hp hw k
  have hws : w * w.conj = (p : EisensteinInt) := by
    rw [mul_conj, (eis_mem_set.mp hw).1, Int.cast_natCast]
  have hrec : eisSum (p ^ (k + 2)) =
      (w + w.conj) * eisSum (p ^ (k + 1)) - (p : EisensteinInt) * eisSum (p ^ k) := by
    rw [← hws]
    linear_combination h1 + (-w) * h2
  rw [← eisSum_split_prime hp hw, eisSum_eq_intCast, eisSum_eq_intCast, eisSum_eq_intCast,
    eisSum_eq_intCast] at hrec
  simpa using congrArg EisensteinInt.a hrec

/- ### 3. Cubic Jacobi Sum `J(χ₃, χ₃)` over `ZMod p` for `p ≡ 1 (mod 3)` -/

/-- General 3-cycle divisibility lemma: if `σ` is a fixed-point-free involution-free cube-root
permutation (`σ³ = id`, `σ x ≠ x`) on a finite set `A`, and `f (σ x) = f x`, then `3 ∣ ∑ x ∈ A, f x`. -/
lemma three_dvd_sum_of_order_three {α : Type*} [DecidableEq α] (σ : α → α) (f : α → EisensteinInt)
    (A : Finset α)
    (hmem : ∀ x ∈ A, σ x ∈ A)
    (h3 : ∀ x ∈ A, σ (σ (σ x)) = x)
    (hfp : ∀ x ∈ A, σ x ≠ x)
    (hinv : ∀ x ∈ A, f (σ x) = f x) :
    (3 : EisensteinInt) ∣ ∑ x ∈ A, f x := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · set y := σ x
      set z := σ y
      have hyA : y ∈ A := hmem x hx
      have hzA : z ∈ A := hmem y hyA
      have hzx : σ z = x := h3 x hx
      have hxy : x ≠ y := (hfp x hx).symm
      have hyz : y ≠ z := (hfp y hyA).symm
      have hxz : x ≠ z := by
        intro h
        apply hfp x hx
        calc σ x = σ z := by rw [← h]
          _ = x := hzx
      let B : Finset α := {x, y, z}
      have hBsub : B ⊆ A := by
        intro t ht
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> assumption
      let A' : Finset α := A \ B
      have hcardlt : A'.card < n := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hBsub ⟨x, Finset.mem_insert_self _ _⟩)
      have hmem' : ∀ t ∈ A', σ t ∈ A' := by
        intro t ht
        rw [Finset.mem_sdiff] at ht ⊢
        refine ⟨hmem t ht.1, fun hσt ↦ ht.2 ?_⟩
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at hσt ⊢
        rcases hσt with h1 | h1 | h1
        · right; right
          calc t = σ (σ (σ t)) := (h3 t ht.1).symm
            _ = σ (σ x) := by rw [h1]
            _ = z := rfl
        · left
          calc t = σ (σ (σ t)) := (h3 t ht.1).symm
            _ = σ (σ y) := by rw [h1]
            _ = x := hzx
        · right; left
          calc t = σ (σ (σ t)) := (h3 t ht.1).symm
            _ = σ (σ z) := by rw [h1]
            _ = y := by rw [hzx]
      have hdvd' := ih A'.card hcardlt A'
        hmem'
        (fun t ht ↦ h3 t (Finset.sdiff_subset ht))
        (fun t ht ↦ hfp t (Finset.sdiff_subset ht))
        (fun t ht ↦ hinv t (Finset.sdiff_subset ht))
        rfl
      have hsplit : ∑ t ∈ A, f t = ∑ t ∈ A', f t + ∑ t ∈ B, f t := by
        rw [← Finset.sum_sdiff hBsub]
      have hBsum : ∑ t ∈ B, f t = (3 : EisensteinInt) * f x := by
        have hnot1 : x ∉ ({y, z} : Finset α) := by simp [hxy, hxz]
        have hnot2 : y ∉ ({z} : Finset α) := by simp [hyz]
        dsimp [B]
        rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton]
        have fy : f y = f x := hinv x hx
        have fz : f z = f x := (hinv y hyA).trans fy
        rw [fy, fz]
        refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)
      rw [hsplit, hBsum]
      exact dvd_add hdvd' (dvd_mul_right _ _)

section CubicField

variable {p : ℕ} [Fact p.Prime]

/-- Existence of a primitive cube root of unity `ζ ∈ ZMod p` when `p ≡ 1 (mod 3)`. -/
lemma exists_zeta3 (h1 : p % 3 = 1) : ∃ ζ : ZMod p, ζ ≠ 1 ∧ ζ ^ 2 + ζ + 1 = 0 := by
  have hp : p.Prime := Fact.out
  have hp1 : 3 ∣ p - 1 := by omega
  obtain ⟨m, hm⟩ := hp1
  have hm_pos : 0 < m := by
    have hp2 := hp.two_le
    omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
  have hzp : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g := fun x ↦ by
    obtain ⟨k, rfl⟩ := hg x
    exact ⟨(k : ℤ), zpow_natCast g k⟩
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hzp, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  let ζu : (ZMod p)ˣ := g ^ m
  have hζ3 : ζu ^ 3 = 1 := by
    rw [← pow_mul, mul_comm, ← hm, ← hord, pow_orderOf_eq_one]
  have hζ1 : ζu ≠ 1 := by
    intro h1'
    have hdvd : orderOf g ∣ m := orderOf_dvd_iff_pow_eq_one.mpr h1'
    rw [hord, hm] at hdvd
    have hle := Nat.le_of_dvd hm_pos hdvd
    omega
  refine ⟨(ζu : ZMod p), fun h ↦ hζ1 (Units.ext h), ?_⟩
  have h3Z : ((ζu : ZMod p)) ^ 3 - 1 = 0 := by
    have := congrArg (Units.val : (ZMod p)ˣ → ZMod p) hζ3
    simpa [Units.val_pow_eq_pow_val] using sub_eq_zero.mpr this
  have hfac : ((ζu : ZMod p) - 1) * ((ζu : ZMod p) ^ 2 + (ζu : ZMod p) + 1) = 0 := by
    linear_combination h3Z
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr fun h ↦ hζ1 (Units.ext h))

/-- Explicit cubic multiplicative character `chi3F p ζ : ZMod p → EisensteinInt`. -/
def chi3F (p : ℕ) (ζ : ZMod p) (u : ZMod p) : EisensteinInt :=
  if u = 0 then 0
  else if u ^ ((p - 1) / 3) = 1 then ⟨1, 0⟩
  else if u ^ ((p - 1) / 3) = ζ then ⟨0, 1⟩
  else ⟨-1, -1⟩

lemma zeta3_props {ζ : ZMod p} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ζ ^ 3 = 1 ∧ ζ ≠ 0 ∧ (2 * ζ + 1) ^ 2 = -3 := by
  refine ⟨by linear_combination (ζ - 1) * hζ, ?_, by linear_combination 4 * hζ⟩
  rintro rfl
  simp at hζ

lemma pow_third_cases (h1 : p % 3 = 1) {ζ : ZMod p} (hζ : ζ ^ 2 + ζ + 1 = 0)
    {u : ZMod p} (hu : u ≠ 0) :
    u ^ ((p - 1) / 3) = 1 ∨ u ^ ((p - 1) / 3) = ζ ∨ u ^ ((p - 1) / 3) = ζ ^ 2 := by
  have hm : 3 * ((p - 1) / 3) = p - 1 := by omega
  have hζ3 := (zeta3_props hζ).1
  set w := u ^ ((p - 1) / 3)
  have hw3 : w ^ 3 = 1 := by
    rw [← pow_mul, mul_comm, hm]
    exact ZMod.pow_card_sub_one_eq_one hu
  have hfac : (w - 1) * (w - ζ) * (w - ζ ^ 2) = 0 := by
    linear_combination hw3 - w ^ 2 * hζ + w * (hζ + hζ3) - hζ3
  rcases mul_eq_zero.mp hfac with h12 | h3'
  · rcases mul_eq_zero.mp h12 with h1' | h2'
    · exact Or.inl (sub_eq_zero.mp h1')
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2'))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h3'))

lemma zeta3_distinct {ζ : ZMod p} (hζ1 : ζ ≠ 1) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ζ ^ 2 ≠ 1 ∧ ζ ^ 2 ≠ ζ := by
  have hζ0 := (zeta3_props hζ).2.1
  have hζ3 := (zeta3_props hζ).1
  refine ⟨fun h ↦ hζ1 ?_, fun h ↦ hζ1 ?_⟩
  · calc ζ = ζ ^ 4 := by rw [pow_succ, hζ3, one_mul]
      _ = (ζ ^ 2) ^ 2 := by ring
      _ = 1 := by rw [h, one_pow]
  · exact mul_left_cancel₀ hζ0 (by rw [mul_one, ← sq, h])

lemma chi3F_zero (ζ : ZMod p) : chi3F p ζ 0 = 0 := by simp [chi3F]
lemma chi3F_one (ζ : ZMod p) : chi3F p ζ 1 = 1 := by simp [chi3F]; rfl

lemma chi3F_zeta (h1 : p % 3 = 1) {ζ : ZMod p} (hζ1 : ζ ≠ 1) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ∃ u : ZMod p, chi3F p ζ u = ⟨0, 1⟩ := by
  have hp : p.Prime := Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
  have hzp : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g := fun x ↦ by
    obtain ⟨k, rfl⟩ := hg x
    exact ⟨(k : ℤ), zpow_natCast g k⟩
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hzp, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  set m := (p - 1) / 3
  have hm : 3 * m = p - 1 := by omega
  have hm_pos : 0 < m := by have := hp.two_le; omega
  let w0 : ZMod p := ((g ^ m : (ZMod p)ˣ) : ZMod p)
  have hw0_1 : w0 ≠ 1 := by
    intro h
    have hdvd : orderOf g ∣ m := orderOf_dvd_iff_pow_eq_one.mpr (Units.ext h)
    rw [hord] at hdvd
    have hle := Nat.le_of_dvd hm_pos hdvd
    omega
  have hw0_m : ((g : ZMod p)) ^ m = w0 := by simp [w0, Units.val_pow_eq_pow_val]
  have hg0 : (g : ZMod p) ≠ 0 := Units.ne_zero g
  rcases pow_third_cases h1 hζ hg0 with hc | hc | hc
  · exact absurd (hw0_m.symm.trans hc) hw0_1
  · refine ⟨(g : ZMod p), ?_⟩
    unfold chi3F
    rw [if_neg hg0, if_neg (hc ▸ hζ1), if_pos hc]
  · refine ⟨((g : ZMod p)) ^ 2, ?_⟩
    have hg2 : ((g : ZMod p)) ^ 2 ≠ 0 := pow_ne_zero 2 hg0
    have hgm2 : (((g : ZMod p)) ^ 2) ^ m = ζ := by
      calc (((g : ZMod p)) ^ 2) ^ m = (((g : ZMod p)) ^ m) ^ 2 := by ring
        _ = (ζ ^ 2) ^ 2 := by rw [hc]
        _ = ζ ^ 3 * ζ := by ring
        _ = ζ := by rw [(zeta3_props hζ).1, one_mul]
    unfold chi3F
    rw [if_neg hg2, if_neg (hgm2 ▸ hζ1), if_pos hgm2]

lemma chi3F_mul (h1 : p % 3 = 1) {ζ : ZMod p} (hζ1 : ζ ≠ 1) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (u v : ZMod p) : chi3F p ζ (u * v) = chi3F p ζ u * chi3F p ζ v := by
  by_cases hu : u = 0
  · subst hu; simp [chi3F]
  by_cases hv : v = 0
  · subst hv; simp [chi3F]
  have huv : u * v ≠ 0 := mul_ne_zero hu hv
  obtain ⟨hd1, hd2⟩ := zeta3_distinct hζ1 hζ
  have hζ3 := (zeta3_props hζ).1
  set m := (p - 1) / 3
  have hmul_pow : (u * v) ^ m = u ^ m * v ^ m := mul_pow u v m
  unfold chi3F
  change (if u * v = 0 then (0 : EisensteinInt) else if (u * v) ^ m = 1 then ⟨1, 0⟩ else if (u * v) ^ m = ζ then ⟨0, 1⟩ else ⟨-1, -1⟩) =
    (if u = 0 then (0 : EisensteinInt) else if u ^ m = 1 then ⟨1, 0⟩ else if u ^ m = ζ then ⟨0, 1⟩ else ⟨-1, -1⟩) *
    (if v = 0 then (0 : EisensteinInt) else if v ^ m = 1 then ⟨1, 0⟩ else if v ^ m = ζ then ⟨0, 1⟩ else ⟨-1, -1⟩)
  rw [if_neg hu, if_neg hv, if_neg huv, hmul_pow]
  rcases pow_third_cases h1 hζ hu with cu | cu | cu <;>
    rcases pow_third_cases h1 hζ hv with cv | cv | cv
  · rw [cu, cv, mul_one, if_pos rfl]; decide
  · rw [cu, cv, one_mul, if_neg hζ1, if_pos rfl, if_pos rfl]; decide
  · rw [cu, cv, one_mul, if_pos rfl, if_neg hd1, if_neg hd2]; decide
  · rw [cu, cv, mul_one, if_neg hζ1, if_pos rfl, if_pos rfl]; decide
  · have e : ζ * ζ = ζ ^ 2 := by ring
    rw [cu, cv, e, if_neg hζ1, if_pos rfl, if_neg hd1, if_neg hd2]; decide
  · have e : ζ * ζ ^ 2 = 1 := by rw [← pow_succ', hζ3]
    rw [cu, cv, e, if_neg hζ1, if_pos rfl, if_neg hd1, if_neg hd2, if_pos rfl]; decide
  · rw [cu, cv, mul_one, if_neg hd1, if_neg hd2, if_pos rfl]; decide
  · have e : ζ ^ 2 * ζ = 1 := by rw [← pow_succ, hζ3]
    rw [cu, cv, e, if_neg hd1, if_neg hd2, if_neg hζ1, if_pos rfl, if_pos rfl]; decide
  · have e : ζ ^ 2 * ζ ^ 2 = ζ := by calc ζ ^ 2 * ζ ^ 2 = ζ ^ 3 * ζ := by ring
      _ = ζ := by rw [hζ3, one_mul]
    rw [cu, cv, e, if_neg hd1, if_neg hd2, if_neg hζ1, if_pos rfl]; decide

lemma chi3F_cube {ζ : ZMod p} (h1 : p % 3 = 1) {x : ZMod p} (hx : x ≠ 0) :
    chi3F p ζ (x ^ 3) = 1 := by
  have hm : 3 * ((p - 1) / 3) = p - 1 := by omega
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
  have hpow : (x ^ 3) ^ ((p - 1) / 3) = 1 := by
    rw [← pow_mul, hm]
    exact ZMod.pow_card_sub_one_eq_one hx
  unfold chi3F
  rw [if_neg hx3, if_pos hpow]
  rfl

lemma chi3F_norm_eq_one {ζ : ZMod p} (h1 : p % 3 = 1) (hζ1 : ζ ≠ 1) (hζ : ζ ^ 2 + ζ + 1 = 0)
    {u : ZMod p} (hu : u ≠ 0) : chi3F p ζ u * (chi3F p ζ u).conj = 1 := by
  obtain ⟨hd1, hd2⟩ := zeta3_distinct hζ1 hζ
  unfold chi3F
  rw [if_neg hu]
  rcases pow_third_cases h1 hζ hu with cu | cu | cu
  · rw [cu, if_pos rfl]; decide
  · rw [cu, if_neg hζ1, if_pos rfl]; decide
  · rw [cu, if_neg hd1, if_neg hd2]; decide

lemma chi3F_conj_eq_inv (h1 : p % 3 = 1) {ζ : ZMod p} (hζ1 : ζ ≠ 1) (hζ : ζ ^ 2 + ζ + 1 = 0)
    {u : ZMod p} (hu : u ≠ 0) : (chi3F p ζ u).conj = chi3F p ζ u⁻¹ := by
  have hinv0 : u⁻¹ ≠ 0 := inv_ne_zero hu
  have hprod1 : chi3F p ζ u * chi3F p ζ u⁻¹ = 1 := by
    rw [← chi3F_mul h1 hζ1 hζ, mul_inv_cancel₀ hu, chi3F_one]
  have hprod2 := chi3F_norm_eq_one h1 hζ1 hζ hu
  have hne : chi3F p ζ u ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hprod2; exact zero_ne_one hprod2
  exact mul_left_cancel₀ hne (hprod2.trans hprod1.symm)

lemma sum_chi3F_eq_zero (h1 : p % 3 = 1) {ζ : ZMod p} (hζ1 : ζ ≠ 1) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ∑ u : ZMod p, chi3F p ζ u = 0 := by
  obtain ⟨u₀, hu₀⟩ := chi3F_zeta h1 hζ1 hζ
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by rw [h0, chi3F_zero] at hu₀; exact absurd hu₀ (by decide)
  have hshift : (⟨0, 1⟩ : EisensteinInt) * ∑ u : ZMod p, chi3F p ζ u =
      ∑ u : ZMod p, chi3F p ζ u := by
    calc (⟨0, 1⟩ : EisensteinInt) * ∑ u : ZMod p, chi3F p ζ u
        = ∑ u : ZMod p, chi3F p ζ (u₀ * u) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [chi3F_mul h1 hζ1 hζ, hu₀]
      _ = ∑ u : ZMod p, chi3F p ζ u :=
            Equiv.sum_comp (Equiv.mulLeft₀ u₀ hu₀_ne) (chi3F p ζ)
  have hdiff : ((⟨0, 1⟩ : EisensteinInt) - 1) * ∑ u : ZMod p, chi3F p ζ u = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp hdiff).resolve_left (by decide)

/-- Number of cube roots in `ZMod p` via `1 + χ(z) + conj(χ(z))`. -/
lemma card_cube_roots_eq_chi3F (h1 : p % 3 = 1) {ζ : ZMod p} (hζ1 : ζ ≠ 1) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (z : ZMod p) :
    (((Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = z)).card : ℤ) : EisensteinInt) =
      1 + chi3F p ζ z + (chi3F p ζ z).conj := by
  by_cases hz : z = 0
  · subst hz
    have hset : Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = 0) = {0} := by
      ext x; simp [pow_eq_zero_iff]
    rw [hset, Finset.card_singleton, chi3F_zero]
    simp
  · obtain ⟨hd1, hd2⟩ := zeta3_distinct hζ1 hζ
    have hζ0 := (zeta3_props hζ).2.1
    have hζ3 := (zeta3_props hζ).1
    by_cases hcube : ∃ x₀ : ZMod p, x₀ ^ 3 = z
    · obtain ⟨x₀, hx₀⟩ := hcube
      have hx₀0 : x₀ ≠ 0 := fun h0 ↦ hz (by rw [← hx₀, h0]; ring)
      have hchi : chi3F p ζ z = 1 := by rw [← hx₀]; exact chi3F_cube h1 hx₀0
      have hset : Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = z) =
          {x₀, ζ * x₀, ζ ^ 2 * x₀} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hx
          have hq : (x * x₀⁻¹) ^ 3 = 1 := by
            rw [mul_pow, inv_pow, hx, hx₀, mul_inv_cancel₀ hz]
          have hfac : (x * x₀⁻¹ - 1) * (x * x₀⁻¹ - ζ) * (x * x₀⁻¹ - ζ ^ 2) = 0 := by
            linear_combination hq - (x * x₀⁻¹) ^ 2 * hζ + (x * x₀⁻¹) * (hζ + hζ3) - hζ3
          rcases mul_eq_zero.mp hfac with h12 | h3'
          · rcases mul_eq_zero.mp h12 with h1' | h2'
            · left; exact (mul_inv_eq_one₀ hx₀0).mp (sub_eq_zero.mp h1')
            · right; left
              have := sub_eq_zero.mp h2'
              calc x = (x * x₀⁻¹) * x₀ := by rw [mul_assoc, inv_mul_cancel₀ hx₀0, mul_one]
                _ = ζ * x₀ := by rw [this]
          · right; right
            have := sub_eq_zero.mp h3'
            calc x = (x * x₀⁻¹) * x₀ := by rw [mul_assoc, inv_mul_cancel₀ hx₀0, mul_one]
              _ = ζ ^ 2 * x₀ := by rw [this]
        · rintro (rfl | rfl | rfl)
          · exact hx₀
          · rw [mul_pow, hζ3, one_mul, hx₀]
          · calc (ζ ^ 2 * x₀) ^ 3 = (ζ ^ 3) ^ 2 * x₀ ^ 3 := by ring
              _ = z := by rw [hζ3, one_pow, one_mul, hx₀]
      have hne1 : x₀ ≠ ζ * x₀ := fun h ↦ hζ1 (mul_right_cancel₀ hx₀0 (by simpa using h.symm))
      have hne2 : x₀ ≠ ζ ^ 2 * x₀ := fun h ↦ hd1 (mul_right_cancel₀ hx₀0 (by simpa using h.symm))
      have hne3 : ζ * x₀ ≠ ζ ^ 2 * x₀ := fun h ↦ hd2 (mul_right_cancel₀ hx₀0 h).symm
      have hcard : ({x₀, ζ * x₀, ζ ^ 2 * x₀} : Finset (ZMod p)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
          Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
      rw [hset, hcard, hchi]
      refine EisensteinInt.ext ?_ ?_ <;> simp
    · have hpow_ne_one : z ^ ((p - 1) / 3) ≠ 1 := by
        intro h1'
        have hp : p.Prime := Fact.out
        obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
        have hzp : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g := fun x ↦ by
          obtain ⟨k, rfl⟩ := hg x
          exact ⟨(k : ℤ), zpow_natCast g k⟩
        have hord : orderOf g = p - 1 := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hzp, Nat.card_eq_fintype_card,
            ZMod.card_units_eq_totient, Nat.totient_prime hp]
        obtain ⟨k, hk⟩ := hg (Units.mk0 z hz)
        have hgk : (g : ZMod p) ^ k = z := by
          have := congrArg (Units.val : (ZMod p)ˣ → ZMod p) hk
          simpa [Units.val_pow_eq_pow_val] using this
        have h1u : g ^ (k * ((p - 1) / 3)) = 1 := by
          apply Units.ext
          rw [Units.val_pow_eq_pow_val, pow_mul, hgk, h1', Units.val_one]
        have hdvd : orderOf g ∣ k * ((p - 1) / 3) := orderOf_dvd_iff_pow_eq_one.mpr h1u
        have hm : orderOf g = 3 * ((p - 1) / 3) := by rw [hord]; omega
        rw [hm] at hdvd
        have hm0 : (p - 1) / 3 ≠ 0 := by have := hp.two_le; omega
        have h3k : 3 ∣ k := (mul_dvd_mul_iff_right hm0).mp hdvd
        obtain ⟨r, rfl⟩ := h3k
        exact hcube ⟨(g : ZMod p) ^ r, by rw [← pow_mul, mul_comm, hgk]⟩
      have hset : Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = z) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        exact fun hx ↦ hcube ⟨x, hx⟩
      rw [hset, Finset.card_empty]
      unfold chi3F
      rw [if_neg hz, if_neg hpow_ne_one]
      rcases pow_third_cases h1 hζ hz with cz | cz | cz
      · exact absurd cz hpow_ne_one
      · rw [cz, if_pos rfl]; decide
      · rw [cz, if_neg hd2]; decide

/-- The cubic Jacobi sum `J = ∑ u : ZMod p, chi3F p ζ (u * (1 - u))`. -/
def jacobi3 (p : ℕ) [NeZero p] (ζ : ZMod p) : EisensteinInt :=
  ∑ u : ZMod p, chi3F p ζ (u * (1 - u))

/-- Norm identity `|J(χ₃, χ₃)|² = p` via the elementary double-sum convolution `S(c) = ∑ χ(u) χ(c - u)`. -/
lemma jacobi3_norm_eq_prime (h1 : p % 3 = 1) {ζ : ZMod p} (hζ1 : ζ ≠ 1) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (jacobi3 p ζ).norm = p := by
  have hp : p.Prime := Fact.out
  have hp7 : 7 ≤ p := by
    have hp2 := hp.two_le
    by_contra! hlt
    have : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact absurd hp (by decide)
    · omega
    · exact absurd hp (by decide)
  let S : ZMod p → EisensteinInt := fun c ↦ ∑ u : ZMod p, chi3F p ζ u * chi3F p ζ (c - u)
  have hS0 : S 0 = 0 := by
    dsimp [S]
    have hterm : ∀ u : ZMod p, chi3F p ζ u * chi3F p ζ (0 - u) = (chi3F p ζ u).conj := by
      intro u
      by_cases hu : u = 0
      · subst hu; simp [chi3F_zero]
      · have hneg1 : chi3F p ζ (-1) = 1 := by
          have e : (-1 : ZMod p) = (-1) ^ 3 := by ring
          rw [e]; exact chi3F_cube h1 (by
            intro h0
            have : (1 : ZMod p) = 0 := by linear_combination -h0
            exact one_ne_zero this)
        have heq : 0 - u = (-1) * u := by ring
        rw [heq, chi3F_mul h1 hζ1 hζ, hneg1, one_mul, chi3F_conj_eq_inv h1 hζ1 hζ hu]
        have hu3 : chi3F p ζ (u ^ 3) = 1 := chi3F_cube h1 hu
        calc chi3F p ζ u * chi3F p ζ u
            = chi3F p ζ (u * u) := (chi3F_mul h1 hζ1 hζ u u).symm
          _ = chi3F p ζ (u ^ 3 * u⁻¹) := congrArg (chi3F p ζ) (by field_simp)
          _ = chi3F p ζ u⁻¹ := by rw [chi3F_mul h1 hζ1 hζ, hu3, one_mul]
    rw [Finset.sum_congr rfl fun u _ ↦ hterm u, ← conj_sum, sum_chi3F_eq_zero h1 hζ1 hζ, conj_zero]
  have hSc : ∀ {c : ZMod p}, c ≠ 0 → S c = (chi3F p ζ c) ^ 2 * jacobi3 p ζ := by
    intro c hc
    dsimp [S, jacobi3]
    rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft₀ c hc)
      (fun u ↦ chi3F p ζ u * chi3F p ζ (c - u))]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have e : c - (Equiv.mulLeft₀ c hc) w = c * (1 - w) := by simp [Equiv.mulLeft₀_apply]; ring
    simp only [Equiv.mulLeft₀_apply] at e ⊢
    rw [e, chi3F_mul h1 hζ1 hζ, chi3F_mul h1 hζ1 hζ, chi3F_mul h1 hζ1 hζ]
    ring
  have hWay1 : ∑ c : ZMod p, S c * (S c).conj =
      (((p : ℤ) - 1 : ℤ) : EisensteinInt) * (jacobi3 p ζ * (jacobi3 p ζ).conj) := by
    have hterm : ∀ c : ZMod p, S c * (S c).conj =
        (if c = 0 then (0 : EisensteinInt) else 1) * (jacobi3 p ζ * (jacobi3 p ζ).conj) := by
      intro c
      by_cases hc : c = 0
      · rw [hc, if_pos rfl, hS0, conj_zero, mul_zero, zero_mul]
      · rw [if_neg hc, one_mul, hSc hc, EisensteinInt.conj_mul, EisensteinInt.conj_pow]
        have hnorm1 := chi3F_norm_eq_one h1 hζ1 hζ hc
        calc (chi3F p ζ c ^ 2 * jacobi3 p ζ) * ((chi3F p ζ c).conj ^ 2 * (jacobi3 p ζ).conj)
            = (chi3F p ζ c * (chi3F p ζ c).conj) ^ 2 * (jacobi3 p ζ * (jacobi3 p ζ).conj) := by ring
          _ = jacobi3 p ζ * (jacobi3 p ζ).conj := by rw [hnorm1, one_pow, one_mul]
    rw [Finset.sum_congr rfl fun c _ ↦ hterm c, ← Finset.sum_mul]
    congr 1
    have hsum_ind : ∑ c : ZMod p, (if c = 0 then (0 : EisensteinInt) else 1) =
        ∑ c : ZMod p, (1 - if c = 0 then (1 : EisensteinInt) else 0) := by
      refine Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> simp
    rw [hsum_ind, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      Finset.sum_ite_eq', nsmul_eq_mul, mul_one]
    simp only [Finset.mem_univ, if_true]
    refine EisensteinInt.ext ?_ ?_ <;> simp
  have hInner : ∀ a : ZMod p, ∑ d : ZMod p, chi3F p ζ (d + a) * (chi3F p ζ d).conj =
      (if a = 0 then (p : EisensteinInt) else 0) - 1 := by
    intro a
    by_cases ha : a = 0
    · subst ha
      rw [if_pos rfl]
      have hterm : ∀ d : ZMod p, chi3F p ζ (d + 0) * (chi3F p ζ d).conj =
          1 - if d = 0 then (1 : EisensteinInt) else 0 := by
        intro d
        by_cases hd : d = 0
        · subst hd; simp [chi3F_zero]
        · rw [if_neg hd, add_zero, sub_zero, chi3F_norm_eq_one h1 hζ1 hζ hd]
      rw [Finset.sum_congr rfl fun d _ ↦ hterm d, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, ZMod.card, Finset.sum_ite_eq', nsmul_eq_mul, mul_one]
      simp only [Finset.mem_univ, if_true]
    · rw [if_neg ha, zero_sub]
      have hterm : ∀ d : ZMod p, chi3F p ζ (d + a) * (chi3F p ζ d).conj =
          chi3F p ζ (1 + a * d⁻¹) - if d = 0 then 1 else 0 := by
        intro d
        by_cases hd : d = 0
        · subst hd; simp [chi3F_zero, chi3F_one]
        · rw [if_neg hd, sub_zero, chi3F_conj_eq_inv h1 hζ1 hζ hd, ← chi3F_mul h1 hζ1 hζ]
          congr 1; field_simp
      have hbij : ∑ d : ZMod p, chi3F p ζ (1 + a * d⁻¹) = 0 := by
        rw [← sum_chi3F_eq_zero h1 hζ1 hζ]
        exact Equiv.sum_comp ((Equiv.inv (ZMod p)).trans
          ((Equiv.mulLeft₀ a ha).trans (Equiv.addLeft 1))) (chi3F p ζ)
      rw [Finset.sum_congr rfl fun d _ ↦ hterm d, Finset.sum_sub_distrib, hbij, zero_sub,
        Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true]
  have hWay2 : ∑ c : ZMod p, S c * (S c).conj =
      (((p : ℤ) - 1 : ℤ) : EisensteinInt) * (p : EisensteinInt) := by
    have hexp : ∀ c : ZMod p, S c * (S c).conj =
        ∑ u : ZMod p, ∑ v : ZMod p,
          chi3F p ζ u * (chi3F p ζ v).conj *
            (chi3F p ζ (c - u) * (chi3F p ζ (c - v)).conj) := by
      intro c
      dsimp [S]
      rw [conj_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      rw [EisensteinInt.conj_mul]; ring
    rw [Finset.sum_congr rfl fun c _ ↦ hexp c, Finset.sum_comm]
    have hswap : ∀ u : ZMod p,
        ∑ c : ZMod p, ∑ v : ZMod p, chi3F p ζ u * (chi3F p ζ v).conj *
            (chi3F p ζ (c - u) * (chi3F p ζ (c - v)).conj) =
        ∑ v : ZMod p, chi3F p ζ u * (chi3F p ζ v).conj *
            ((if v - u = 0 then (p : EisensteinInt) else 0) - 1) := by
      intro u
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [← hInner (v - u), ← Equiv.sum_comp (Equiv.subRight v)
        (fun d ↦ chi3F p ζ (d + (v - u)) * (chi3F p ζ d).conj)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      dsimp [Equiv.subRight]
      have e1 : c - v + (v - u) = c - u := by ring
      rw [e1]
    rw [Finset.sum_congr rfl fun u _ ↦ hswap u]
    have hsplit : ∀ u : ZMod p,
        ∑ v : ZMod p, chi3F p ζ u * (chi3F p ζ v).conj *
            ((if v - u = 0 then (p : EisensteinInt) else 0) - 1) =
        chi3F p ζ u * (chi3F p ζ u).conj * (p : EisensteinInt) -
          chi3F p ζ u * (∑ v : ZMod p, chi3F p ζ v).conj := by
      intro u
      have hterm : ∀ v : ZMod p,
          chi3F p ζ u * (chi3F p ζ v).conj *
              ((if v - u = 0 then (p : EisensteinInt) else 0) - 1) =
          (if v = u then chi3F p ζ u * (chi3F p ζ u).conj * (p : EisensteinInt) else 0) -
            chi3F p ζ u * (chi3F p ζ v).conj := by
        intro v
        by_cases hvu : v = u
        · subst hvu; rw [sub_self, if_pos rfl, if_pos rfl]; ring
        · rw [if_neg (sub_ne_zero.mpr hvu), if_neg hvu]; ring
      rw [Finset.sum_congr rfl fun v _ ↦ hterm v, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        ← Finset.mul_sum, conj_sum]
      simp only [Finset.mem_univ, if_true]
    rw [Finset.sum_congr rfl fun u _ ↦ hsplit u, sum_chi3F_eq_zero h1 hζ1 hζ, conj_zero]
    simp only [mul_zero, sub_zero, ← Finset.sum_mul]
    congr 1
    have hterm2 : ∀ u : ZMod p, chi3F p ζ u * (chi3F p ζ u).conj =
        1 - if u = 0 then (1 : EisensteinInt) else 0 := by
      intro u
      by_cases hu : u = 0
      · subst hu; simp [chi3F_zero]
      · rw [if_neg hu, sub_zero, chi3F_norm_eq_one h1 hζ1 hζ hu]
    rw [Finset.sum_congr rfl fun u _ ↦ hterm2 u, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, ZMod.card, Finset.sum_ite_eq', nsmul_eq_mul, mul_one]
    simp only [Finset.mem_univ, if_true]
    refine EisensteinInt.ext ?_ ?_ <;> simp
  have heq := hWay1.symm.trans hWay2
  have hp1_ne : (((p : ℤ) - 1 : ℤ) : EisensteinInt) ≠ 0 := by
    intro h0
    have := congrArg EisensteinInt.a h0
    simp at this
    omega
  have hJJ := mul_left_cancel₀ hp1_ne heq
  rw [mul_conj] at hJJ
  simpa using congrArg EisensteinInt.a hJJ

/-- `-J(χ₃, χ₃) ∈ eisSet p` via the 3-cycle `σ(u) = (1 - u)⁻¹` on `ZMod p \ {0, 1, -ζ, -ζ²}`. -/
lemma neg_jacobi3_mem_eisSet (h1 : p % 3 = 1) {ζ : ZMod p} (hζ1 : ζ ≠ 1)
    (hζ : ζ ^ 2 + ζ + 1 = 0) : -jacobi3 p ζ ∈ eisSet p := by
  have hp : p.Prime := Fact.out
  obtain ⟨hζ3, hζ0, _⟩ := zeta3_props hζ
  obtain ⟨hd1, hd2⟩ := zeta3_distinct hζ1 hζ
  let u₁ : ZMod p := -ζ
  let u₂ : ZMod p := -(ζ ^ 2)
  have hu₁0 : u₁ ≠ 0 := neg_ne_zero.mpr hζ0
  have hu₂0 : u₂ ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hζ0)
  have hu₁1 : u₁ ≠ 1 := by
    intro h
    have h1' : ζ + 1 = 0 := by dsimp [u₁] at h; linear_combination -h
    have h01 : (1 : ZMod p) = 0 := by linear_combination hζ - ζ * h1'
    exact one_ne_zero h01
  have hu₂1 : u₂ ≠ 1 := by
    intro h
    have h1' : ζ ^ 2 = -1 := by linear_combination -h
    have : ζ = 0 := by linear_combination hζ - h1'
    exact hζ0 this
  have hu₁₂ : u₁ ≠ u₂ := fun h ↦ hd2 (neg_inj.mp h).symm
  let σ : ZMod p → ZMod p := fun u ↦ (1 - u)⁻¹
  have hσ_cube : ∀ {u : ZMod p}, u ≠ 0 → u ≠ 1 → σ (σ (σ u)) = u := by
    intro u hu0 hu1
    have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
    have hσ2 : σ (σ u) = 1 - u⁻¹ := by
      dsimp [σ]
      apply inv_eq_of_mul_eq_one_right
      field_simp
      ring
    dsimp [σ] at hσ2 ⊢
    rw [hσ2]
    ring_nf
    exact inv_inv u
  have hσ_u₁ : σ u₁ = u₁ := by
    dsimp [σ, u₁]
    apply inv_eq_of_mul_eq_one_right
    linear_combination -hζ
  have hσ_u₂ : σ u₂ = u₂ := by
    dsimp [σ, u₂]
    apply inv_eq_of_mul_eq_one_right
    linear_combination -ζ * hζ3 - hζ
  have hσ_fp_iff : ∀ {u : ZMod p}, u ≠ 0 → u ≠ 1 → σ u = u → u = u₁ ∨ u = u₂ := by
    intro u _ hu1 hfp
    have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
    have hmul : (1 - u) * u = 1 := by
      calc (1 - u) * u = (1 - u) * σ u := by rw [hfp]
        _ = 1 := mul_inv_cancel₀ h1u
    have hfac : (u - u₁) * (u - u₂) = 0 := by
      dsimp [u₁, u₂]
      linear_combination -hmul + u * hζ + hζ3
    rcases mul_eq_zero.mp hfac with h1' | h2'
    · exact Or.inl (sub_eq_zero.mp h1')
    · exact Or.inr (sub_eq_zero.mp h2')
  let A : Finset (ZMod p) :=
    Finset.univ.filter (fun u : ZMod p ↦ u ≠ 0 ∧ u ≠ 1 ∧ u ≠ u₁ ∧ u ≠ u₂)
  have hA_mem : ∀ u ∈ A, σ u ∈ A := by
    intro u hu
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨hu0, hu1, huu₁, huu₂⟩ := hu
    have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
    refine ⟨inv_ne_zero h1u, ?_, ?_, ?_⟩
    · intro h
      have : 1 - u = 1 := inv_eq_one.mp h
      exact hu0 (by linear_combination -this)
    · intro h
      apply huu₁
      calc u = σ (σ (σ u)) := (hσ_cube hu0 hu1).symm
        _ = σ (σ u₁) := by rw [h]
        _ = u₁ := by rw [hσ_u₁, hσ_u₁]
    · intro h
      apply huu₂
      calc u = σ (σ (σ u)) := (hσ_cube hu0 hu1).symm
        _ = σ (σ u₂) := by rw [h]
        _ = u₂ := by rw [hσ_u₂, hσ_u₂]
  have hA_inv : ∀ u ∈ A, chi3F p ζ (σ u * (1 - σ u)) = chi3F p ζ (u * (1 - u)) := by
    intro u hu
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu.2.1.symm
    have hrel : σ u * (1 - σ u) = (-(1 - u)⁻¹) ^ 3 * (u * (1 - u)) := by
      dsimp [σ]
      field_simp
      ring
    have hnz : -(1 - u)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h1u)
    rw [hrel, chi3F_mul h1 hζ1 hζ, chi3F_cube h1 hnz, one_mul]
  have h3dvd := three_dvd_sum_of_order_three σ (fun u ↦ chi3F p ζ (u * (1 - u))) A
    hA_mem
    (fun u hu ↦ by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact hσ_cube hu.1 hu.2.1)
    (fun u hu hfp ↦ by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hσ_fp_iff hu.1 hu.2.1 hfp with rfl | rfl
      · exact hu.2.2.1 rfl
      · exact hu.2.2.2 rfl)
    hA_inv
  obtain ⟨K, hK⟩ := h3dvd
  let B : Finset (ZMod p) := {0, 1, u₁, u₂}
  have hcompl : A = Finset.univ \ B := by
    ext u
    simp [A, B, not_or]
  have hBsum : ∑ u ∈ B, chi3F p ζ (u * (1 - u)) = 2 := by
    have hn0 : (0 : ZMod p) ∉ ({1, u₁, u₂} : Finset (ZMod p)) :=
      by simp [zero_ne_one, hu₁0.symm, hu₂0.symm]
    have hn1 : (1 : ZMod p) ∉ ({u₁, u₂} : Finset (ZMod p)) :=
      by simp [hu₁1.symm, hu₂1.symm]
    have hn2 : u₁ ∉ ({u₂} : Finset (ZMod p)) := by simp [hu₁₂]
    dsimp [B]
    rw [Finset.sum_insert hn0, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton]
    have val1 : u₁ * (1 - u₁) = 1 := by dsimp [u₁]; linear_combination -hζ
    have val2 : u₂ * (1 - u₂) = 1 := by dsimp [u₂]; linear_combination -ζ * hζ3 - hζ
    rw [zero_mul, sub_self, mul_zero, val1, val2, chi3F_zero, chi3F_one]
    refine EisensteinInt.ext ?_ ?_ <;> simp
  have hJ_eq : jacobi3 p ζ = 2 + (3 : EisensteinInt) * K := by
    unfold jacobi3
    rw [← Finset.sum_sdiff (Finset.subset_univ B), ← hcompl, hK, hBsum]
    ring
  rw [eis_mem_set]
  refine ⟨by rw [EisensteinInt.norm_neg]; exact jacobi3_norm_eq_prime h1 hζ1 hζ, ?_, ?_⟩
  · rw [hJ_eq]; simp; omega
  · rw [hJ_eq]; simp

end CubicField

/-- Nonsingularity of `y² = x³ + B` over `ZMod p` for `p ≥ 5` when `p ∤ B`. -/
lemma nonsingular_short_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {B : ℤ} (hpB : ¬ (p : ℤ) ∣ B) (x y : ZMod p) :
    (((⟨0, 0, 0, 0, B⟩ : WeierstrassCurve ℤ).map (Int.castRingHom (ZMod p))).toAffine).Nonsingular x y ↔
      y ^ 2 = x ^ 3 + (B : ZMod p) := by
  have hp : p.Prime := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 3 p).mp h
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd)
  have hB0 : (B : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  let Wp := ((⟨0, 0, 0, 0, B⟩ : WeierstrassCurve ℤ).map (Int.castRingHom (ZMod p))).toAffine
  have e1 : Wp.a₁ = 0 := by simp [Wp, WeierstrassCurve.map]
  have e2 : Wp.a₂ = 0 := by simp [Wp, WeierstrassCurve.map]
  have e3 : Wp.a₃ = 0 := by simp [Wp, WeierstrassCurve.map]
  have e4 : Wp.a₄ = 0 := by simp [Wp, WeierstrassCurve.map]
  have e6 : Wp.a₆ = (B : ZMod p) := by simp [Wp, WeierstrassCurve.map]
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff,
    e1, e2, e3, e4, e6]
  constructor
  · rintro ⟨h, -⟩; linear_combination h
  · intro h
    refine ⟨by linear_combination h, ?_⟩
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    obtain ⟨hx0, hy0⟩ := hcon
    have hy : y = 0 := (mul_eq_zero.mp (by linear_combination hy0 : (2 : ZMod p) * y = 0)).resolve_left h2
    have hx2 : x ^ 2 = 0 := (mul_eq_zero.mp (by linear_combination -hx0 : (3 : ZMod p) * x ^ 2 = 0)).resolve_left h3
    have hx : x = 0 := sq_eq_zero_iff.mp hx2
    rw [hx, hy] at h
    exact hB0 (by linear_combination -h)

lemma card_point_short_eq_sum {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {B : ℤ} (hpB : ¬ (p : ℤ) ∣ B) :
    (Nat.card (((⟨0, 0, 0, 0, B⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine).Point : ℤ) =
      1 + ∑ y : ZMod p,
        ((Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = y ^ 2 - (B : ZMod p))).card : ℤ) := by
  have e : (((⟨0, 0, 0, 0, B⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine).Point ≃
      Option {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + (B : ZMod p)} :=
    (WeierstrassCurve.Affine.nonsingularPointEquiv _).trans
      (Equiv.optionCongr (Equiv.subtypeEquivRight fun xy ↦
        nonsingular_short_zmod hp2 hp3 hpB xy.1 xy.2))
  rw [Nat.card_congr e, Finite.card_option, Nat.card_eq_fintype_card, Fintype.card_subtype]
  push_cast
  rw [Finset.natCast_card_filter, Fintype.sum_prod_type_right]
  have hinner : ∀ y : ZMod p,
      ∑ x : ZMod p, (if y ^ 2 = x ^ 3 + (B : ZMod p) then (1 : ℤ) else 0) =
      ((Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = y ^ 2 - (B : ZMod p))).card : ℤ) := by
    intro y
    rw [Finset.sum_boole]
    congr 2
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
  rw [Finset.sum_congr rfl fun y _ ↦ hinner y]
  ring

/-- Inert primes `p ≡ 2 (mod 3)` (`p ≥ 5`): `x ↦ x³` is a bijection on `ZMod p`, so `#E(𝔽_p) = p + 1`. -/
lemma card_point_short_inert {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hmod2 : p % 3 = 2) {B : ℤ} (hpB : ¬ (p : ℤ) ∣ B) :
    (Nat.card (((⟨0, 0, 0, 0, B⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine).Point : ℤ) = (p : ℤ) + 1 := by
  have hp : p.Prime := Fact.out
  rw [card_point_short_eq_sum hp2 hp3 hpB]
  set e := (2 * p - 1) / 3
  have he : 3 * e = 2 * (p - 1) + 1 := by
    have := hp.two_le; omega
  have hcube_bij : ∀ z : ZMod p,
      (Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = z)) = {z ^ e} := by
    intro z
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases hx0 : x = 0
      · subst hx0
        have he_pos : 0 < e := by have := hp.two_le; omega
        have hz0 : z = 0 := by simpa using hx.symm
        rw [hz0, zero_pow he_pos.ne']
      · calc x = (1 : ZMod p) ^ 2 * x := by ring
          _ = (x ^ (p - 1)) ^ 2 * x := by rw [ZMod.pow_card_sub_one_eq_one hx0]
          _ = x ^ (2 * (p - 1) + 1) := by ring
          _ = x ^ (3 * e) := by rw [← he]
          _ = (x ^ 3) ^ e := by ring
          _ = z ^ e := by rw [hx]
    · rintro rfl
      by_cases hz0 : z = 0
      · subst hz0
        have he_pos : 0 < e := by have := hp.two_le; omega
        rw [zero_pow he_pos.ne', zero_pow (by norm_num)]
      · calc (z ^ e) ^ 3 = z ^ (3 * e) := by ring
          _ = z ^ (2 * (p - 1) + 1) := by rw [he]
          _ = (z ^ (p - 1)) ^ 2 * z := by ring
          _ = z := by rw [ZMod.pow_card_sub_one_eq_one hz0, one_pow, one_mul]
  have h1 : ∀ y : ZMod p,
      ((Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = y ^ 2 - (B : ZMod p))).card : ℤ) = 1 := by
    intro y; rw [hcube_bij, Finset.card_singleton]; rfl
  rw [Finset.sum_congr rfl fun y _ ↦ h1 y, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, mul_one, add_comm]


end DirectWeakBSD_EisensteinArith

namespace OMAThetaStep3

open scoped BigOperators
open Complex Real
open OMAThetaStep (ee eM FT Per GS mask ee_add norm_ee eM_add eM_mul_self eM_add_mul
  eM_scale_right eM_scale_left norm_eM eM_eq_ee ne_zero_of_im_pos im_neg_one_div_pos
  hasSum_P0 hasSum_P1 hasSum_Q0 hasSum_Q1 fe_P0 fe_P1 sqrt_mul_sqrt
  hasSum_mask sum_mask FT_bounded crt_sum FT_mul sum_Ico_zmod sum_Ico_shift quad_shift
  GS_mul GS_pow_succ_succ chiP chiP_sq GP GP_sq sum_sq ringChar_ne_two
  isZero_of_exp_bound det_SL2 smul_rel)

/- ### Stage 1: Anisotropic 2D Poisson Inversion for `x² + 3 y²` and `3 x² + y²` -/

noncomputable def tt3 (σ : ℂ) (p : ℤ × ℤ) : ℂ :=
  (p.1 : ℂ) * ee (((p.1 : ℂ) ^ 2 + 3 * (p.2 : ℂ) ^ 2) * σ)

noncomputable def tt3Dual (σ : ℂ) (p : ℤ × ℤ) : ℂ :=
  (p.1 : ℂ) * ee ((3 * (p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * σ)

noncomputable def Th3 (w : ℤ → ℤ → ℂ) (σ : ℂ) : ℂ :=
  ∑' p : ℤ × ℤ, w p.1 p.2 * tt3 σ p

noncomputable def Th3Dual (w : ℤ → ℤ → ℂ) (σ : ℂ) : ℂ :=
  ∑' p : ℤ × ℤ, w p.1 p.2 * tt3Dual σ p

lemma norm_tt3 (σ : ℂ) (p : ℤ × ℤ) :
    ‖tt3 σ p‖ = ‖(p.1 : ℂ)‖ *
      Real.exp (-2 * π * (((p.1 : ℝ) ^ 2 + 3 * (p.2 : ℝ) ^ 2) * σ.im)) := by
  unfold tt3
  rw [norm_mul, norm_ee]
  congr 3
  have e : ((p.1 : ℂ) ^ 2 + 3 * (p.2 : ℂ) ^ 2) * σ =
      (((p.1 : ℝ) ^ 2 + 3 * (p.2 : ℝ) ^ 2 : ℝ) : ℂ) * σ := by
    push_cast; ring
  rw [e, Complex.im_ofReal_mul]

lemma norm_tt3Dual (σ : ℂ) (p : ℤ × ℤ) :
    ‖tt3Dual σ p‖ = ‖(p.1 : ℂ)‖ *
      Real.exp (-2 * π * ((3 * (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * σ.im)) := by
  unfold tt3Dual
  rw [norm_mul, norm_ee]
  congr 3
  have e : (3 * (p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * σ =
      ((3 * (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 : ℝ) : ℂ) * σ := by
    push_cast; ring
  rw [e, Complex.im_ofReal_mul]

lemma norm_tt3_le {σ σ' : ℂ} (h : σ.im ≤ σ'.im) (p : ℤ × ℤ) :
    ‖tt3 σ' p‖ ≤ ‖tt3 σ p‖ := by
  rw [norm_tt3, norm_tt3]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Real.exp_le_exp]
  have h1 : 0 ≤ (p.1 : ℝ) ^ 2 + 3 * (p.2 : ℝ) ^ 2 := by positivity
  have h2 := mul_le_mul_of_nonneg_left h h1
  have h3 : 0 < 2 * π := by positivity
  nlinarith

lemma sqrt_three_cpow : ((3 : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt 3 : ℂ) := by
  have h3 : ((3 : ℝ) : ℂ) = (3 : ℂ) := by norm_num
  rw [← h3, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num)]
  norm_num

lemma sqrt_mul_sqrt_three {w : ℂ} (hw : 0 < w.im) :
    (-Complex.I * w) ^ (1 / 2 : ℂ) * (-Complex.I * (3 * w)) ^ (1 / 2 : ℂ) =
      (Real.sqrt 3 : ℂ) * (-Complex.I * w) := by
  have hz : -Complex.I * w ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (ne_zero_of_im_pos hw)
  have h30 : ((3 : ℝ) : ℂ) ≠ 0 := by norm_num
  have he : -Complex.I * (3 * w) = ((3 : ℝ) : ℂ) * (-Complex.I * w) := by push_cast; ring
  have hmul : (((3 : ℝ) : ℂ) * (-Complex.I * w)) ^ (1 / 2 : ℂ) =
      ((3 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * (-Complex.I * w) ^ (1 / 2 : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero h30 hz),
      Complex.log_ofReal_mul (by norm_num : (0 : ℝ) < 3) hz,
      Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 3), add_mul, Complex.exp_add,
      ← Complex.cpow_def_of_ne_zero h30, ← Complex.cpow_def_of_ne_zero hz]
  have h3 : ((3 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt 3 : ℂ) := by
    simpa using sqrt_three_cpow
  rw [he, hmul, h3]
  calc (-Complex.I * w) ^ (1 / 2 : ℂ) * ((Real.sqrt 3 : ℂ) * (-Complex.I * w) ^ (1 / 2 : ℂ))
      = (Real.sqrt 3 : ℂ) * ((-Complex.I * w) ^ (1 / 2 : ℂ) * (-Complex.I * w) ^ (1 / 2 : ℂ)) := by
          ring
    _ = (Real.sqrt 3 : ℂ) * (-Complex.I * w) := by rw [sqrt_mul_sqrt hw]

lemma inversion3_key (A B s₁ s₂ w : ℂ) (hs : s₁ * s₂ = (Real.sqrt 3 : ℂ) * (-Complex.I * w))
    (hw0 : w ≠ 0) :
    (1 / s₁ * (1 / w) * A) * (1 / s₂ * B) =
      Complex.I / ((Real.sqrt 3 : ℂ) * w ^ 2) * (A * B) := by
  have hsqrt0 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hinv : 1 / s₁ * (1 / s₂) = Complex.I / ((Real.sqrt 3 : ℂ) * w) := by
    rw [one_div_mul_one_div, hs,
      div_eq_div_iff (mul_ne_zero hsqrt0 (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hw0))
        (mul_ne_zero hsqrt0 hw0)]
    linear_combination (Real.sqrt 3 : ℂ) * w * Complex.I_sq
  calc (1 / s₁ * (1 / w) * A) * (1 / s₂ * B)
      = (1 / s₁ * (1 / s₂)) * (1 / w) * (A * B) := by ring
    _ = Complex.I / ((Real.sqrt 3 : ℂ) * w ^ 2) * (A * B) := by
        rw [hinv]; field_simp

lemma inversion3_R_exp (a₁ a₂ w : ℂ) (hw0 : w ≠ 0) (p : ℤ × ℤ) :
    2 * (π : ℂ) * Complex.I * (p.1 : ℂ) * a₁ + π * Complex.I * (p.1 : ℂ) ^ 2 * (-1 / w) +
      (2 * π * Complex.I * (p.2 : ℂ) * a₂ + π * Complex.I * (p.2 : ℂ) ^ 2 * (-1 / (3 * w))) =
      2 * π * Complex.I * ((p.1 : ℂ) * a₁ + (p.2 : ℂ) * a₂) +
        π * Complex.I * (3 * (p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * (-1 / (3 * w)) := by
  field_simp; ring

lemma inversion3_R (a₁ a₂ : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun p : ℤ × ℤ ↦ (p.1 : ℂ) *
        cexp (2 * π * Complex.I * ((p.1 : ℂ) * a₁ + (p.2 : ℂ) * a₂) +
          π * Complex.I * (3 * (p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * (-1 / (3 * w))))
      ((jacobiTheta₂' a₁ (-1 / w) / (2 * π * Complex.I)) * jacobiTheta₂ a₂ (-1 / (3 * w))) := by
  have hw0 : w ≠ 0 := ne_zero_of_im_pos hw
  have h3w : 0 < (3 * w).im := by
    have e : 3 * w = ((3 : ℝ) : ℂ) * w := by norm_num
    rw [e, Complex.im_ofReal_mul]; positivity
  have q1 := hasSum_Q1 a₁ (im_neg_one_div_pos hw)
  have q0 := hasSum_Q0 a₂ (im_neg_one_div_pos h3w)
  have n1 := q1.summable.norm
  have n0 := q0.summable.norm
  have s := summable_mul_of_summable_norm n1 n0
  have hR_prod := q1.mul q0 s
  refine hR_prod.congr_fun fun p ↦ ?_
  have e : cexp (2 * π * Complex.I * ((p.1 : ℂ) * a₁ + (p.2 : ℂ) * a₂) +
        π * Complex.I * (3 * (p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * (-1 / (3 * w))) =
      cexp (2 * π * Complex.I * (p.1 : ℂ) * a₁ + π * Complex.I * (p.1 : ℂ) ^ 2 * (-1 / w)) *
        cexp (2 * π * Complex.I * (p.2 : ℂ) * a₂ +
          π * Complex.I * (p.2 : ℂ) ^ 2 * (-1 / (3 * w))) := by
    rw [← Complex.exp_add, inversion3_R_exp a₁ a₂ w hw0 p]
  rw [e]
  ring

lemma inversion3_L (a₁ a₂ : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun p : ℤ × ℤ ↦ ((p.1 : ℂ) + a₁) *
        cexp (π * Complex.I * (((p.1 : ℂ) + a₁) ^ 2 + 3 * ((p.2 : ℂ) + a₂) ^ 2) * w))
      ((cexp (π * Complex.I * a₁ ^ 2 * w) *
          (jacobiTheta₂' (a₁ * w) w / (2 * π * Complex.I) + a₁ * jacobiTheta₂ (a₁ * w) w)) *
        (cexp (π * Complex.I * a₂ ^ 2 * (3 * w)) * jacobiTheta₂ (a₂ * (3 * w)) (3 * w))) := by
  have h3w : 0 < (3 * w).im := by
    have e : 3 * w = ((3 : ℝ) : ℂ) * w := by norm_num
    rw [e, Complex.im_ofReal_mul]; positivity
  have p1 := hasSum_P1 a₁ hw
  have p0 := hasSum_P0 a₂ h3w
  have n1 := p1.summable.norm
  have n0 := p0.summable.norm
  have s := summable_mul_of_summable_norm n1 n0
  have hL_prod := p1.mul p0 s
  refine hL_prod.congr_fun fun p ↦ ?_
  have e : cexp (π * Complex.I * (((p.1 : ℂ) + a₁) ^ 2 + 3 * ((p.2 : ℂ) + a₂) ^ 2) * w) =
      cexp (π * Complex.I * ((p.1 : ℂ) + a₁) ^ 2 * w) *
        cexp (π * Complex.I * ((p.2 : ℂ) + a₂) ^ 2 * (3 * w)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [e]
  ring

lemma inversion3_char (a₁ a₂ : ℂ) {w : ℂ} (hw : 0 < w.im) :
    ∃ R : ℂ,
      HasSum (fun p : ℤ × ℤ ↦ (p.1 : ℂ) *
        cexp (2 * π * Complex.I * ((p.1 : ℂ) * a₁ + (p.2 : ℂ) * a₂) +
          π * Complex.I * (3 * (p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * (-1 / (3 * w)))) R ∧
      HasSum (fun p : ℤ × ℤ ↦ ((p.1 : ℂ) + a₁) *
        cexp (π * Complex.I * (((p.1 : ℂ) + a₁) ^ 2 + 3 * ((p.2 : ℂ) + a₂) ^ 2) * w))
        (Complex.I / ((Real.sqrt 3 : ℂ) * w ^ 2) * R) := by
  have hw0 : w ≠ 0 := ne_zero_of_im_pos hw
  have h3w : 0 < (3 * w).im := by
    have e : 3 * w = ((3 : ℝ) : ℂ) * w := by norm_num
    rw [e, Complex.im_ofReal_mul]; positivity
  refine ⟨_, inversion3_R a₁ a₂ hw, ?_⟩
  have hL := inversion3_L a₁ a₂ hw
  rw [fe_P1 a₁ hw, fe_P0 a₂ h3w] at hL
  rwa [inversion3_key _ _ _ _ _ (sqrt_mul_sqrt_three hw) hw0] at hL

lemma class3_inversion {M : ℕ} (hM : 0 < M) (g₁ g₂ : ℤ) {σ : ℂ} (hσ : 0 < σ.im) :
    ∃ R : ℂ,
      HasSum (fun k : ℤ × ℤ ↦ eM M (g₁ * k.1 + g₂ * k.2) *
        tt3Dual (-1 / (12 * (M : ℂ) ^ 2 * σ)) k) R ∧
      HasSum (fun n : ℤ × ℤ ↦ tt3 σ (g₁ + M * n.1, g₂ + M * n.2))
        (Complex.I / (4 * (Real.sqrt 3 : ℂ) * (M : ℂ) ^ 3 * σ ^ 2) * R) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hσ0 : σ ≠ 0 := ne_zero_of_im_pos hσ
  have hsqrt0 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hw : 0 < (2 * (M : ℂ) ^ 2 * σ).im := by
    have e : 2 * (M : ℂ) ^ 2 * σ = ((2 * (M : ℝ) ^ 2 : ℝ) : ℂ) * σ := by push_cast; ring
    rw [e, Complex.im_ofReal_mul]
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  obtain ⟨R, hR, hL⟩ := inversion3_char ((g₁ : ℂ) / M) ((g₂ : ℂ) / M) hw
  refine ⟨R, hR.congr_fun fun k ↦ ?_, ?_⟩
  · unfold tt3Dual eM ee
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast; field_simp; ring
  · have h := hL.mul_left (M : ℂ)
    have e : (M : ℂ) * (Complex.I / ((Real.sqrt 3 : ℂ) * (2 * (M : ℂ) ^ 2 * σ) ^ 2) * R) =
        Complex.I / (4 * (Real.sqrt 3 : ℂ) * (M : ℂ) ^ 3 * σ ^ 2) * R := by
      field_simp; ring
    rw [e] at h
    refine h.congr_fun fun n ↦ ?_
    have e1 : (M : ℂ) * ((n.1 : ℂ) + (g₁ : ℂ) / M) = ((g₁ + M * n.1 : ℤ) : ℂ) := by
      push_cast; field_simp; ring
    have e2 : (π : ℂ) * Complex.I * (((n.1 : ℂ) + (g₁ : ℂ) / M) ^ 2 +
          3 * ((n.2 : ℂ) + (g₂ : ℂ) / M) ^ 2) * (2 * (M : ℂ) ^ 2 * σ) =
        2 * π * Complex.I * ((((g₁ + M * n.1 : ℤ) : ℂ) ^ 2 +
          3 * ((g₂ + M * n.2 : ℤ) : ℂ) ^ 2) * σ) := by
      push_cast; field_simp; ring
    unfold tt3 ee
    simp only
    rw [← e2, ← e1]
    ring

lemma summable_tt3 {σ : ℂ} (hσ : 0 < σ.im) : Summable (tt3 σ) := by
  obtain ⟨R, -, hL⟩ := class3_inversion (M := 1) one_pos 0 0 hσ
  refine hL.summable.congr fun n ↦ by simp

lemma summable_tt3Dual {σ : ℂ} (hσ : 0 < σ.im) : Summable (tt3Dual σ) := by
  have hσ' : 0 < (-1 / (12 * σ)).im := by
    have h12 : 0 < (12 * σ).im := by
      have e : 12 * σ = ((12 : ℝ) : ℂ) * σ := by norm_num
      rw [e, Complex.im_ofReal_mul]; positivity
    exact im_neg_one_div_pos h12
  obtain ⟨R, hR, -⟩ := class3_inversion (M := 1) one_pos 0 0 hσ'
  refine hR.summable.congr fun k ↦ ?_
  have hσ0 : σ ≠ 0 := ne_zero_of_im_pos hσ
  have he1 : eM 1 (0 * k.1 + 0 * k.2) = 1 := by simp [eM]
  have he2 : -1 / (12 * ((1 : ℕ) : ℂ) ^ 2 * (-1 / (12 * σ))) = σ := by push_cast; field_simp
  rw [he1, he2, one_mul]

lemma summable_Th3 {w : ℤ → ℤ → ℂ} (hw : ∃ C : ℝ, ∀ x y : ℤ, ‖w x y‖ ≤ C) {σ : ℂ}
    (hσ : 0 < σ.im) : Summable (fun p : ℤ × ℤ ↦ w p.1 p.2 * tt3 σ p) := by
  obtain ⟨C, hC⟩ := hw
  refine Summable.of_norm_bounded ((summable_tt3 hσ).norm.mul_left C) fun p ↦ ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC _ _) (norm_nonneg _)

lemma summable_Th3Dual {w : ℤ → ℤ → ℂ} (hw : ∃ C : ℝ, ∀ x y : ℤ, ‖w x y‖ ≤ C) {σ : ℂ}
    (hσ : 0 < σ.im) : Summable (fun p : ℤ × ℤ ↦ w p.1 p.2 * tt3Dual σ p) := by
  obtain ⟨C, hC⟩ := hw
  refine Summable.of_norm_bounded ((summable_tt3Dual hσ).norm.mul_left C) fun p ↦ ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC _ _) (norm_nonneg _)

/-- **Anisotropic 2D Theta Inversion Formula** connecting `Th3` and `Th3Dual`. -/
theorem Th3_inversion {M : ℕ} (hM : 0 < M) {w : ℤ → ℤ → ℂ} (hw : Per M w) {σ : ℂ}
    (hσ : 0 < σ.im) :
    Th3 w σ = Complex.I / (4 * (Real.sqrt 3 : ℂ) * (M : ℂ) ^ 3 * σ ^ 2) *
      Th3Dual (FT M w) (-1 / (12 * (M : ℂ) ^ 2 * σ)) := by
  classical
  choose R hR hL using fun g : ℤ × ℤ ↦ class3_inversion hM g.1 g.2 hσ
  have h1 : HasSum (fun p : ℤ × ℤ ↦ w p.1 p.2 * tt3 σ p)
      (∑ g ∈ Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M,
        w g.1 g.2 * (Complex.I / (4 * (Real.sqrt 3 : ℂ) * (M : ℂ) ^ 3 * σ ^ 2) * R g)) := by
    have h := hasSum_sum (s := Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M)
      (f := fun (g : ℤ × ℤ) (p : ℤ × ℤ) ↦ w g.1 g.2 * mask M g (tt3 σ) p)
      (a := fun g ↦ w g.1 g.2 * (Complex.I / (4 * (Real.sqrt 3 : ℂ) * (M : ℂ) ^ 3 * σ ^ 2) * R g))
      (fun g _ ↦ (hasSum_mask hM g (tt3 σ) (hL g)).mul_left (w g.1 g.2))
    exact h.congr_fun fun p ↦ (sum_mask hM hw (tt3 σ) p).symm
  have h2 : HasSum (fun k : ℤ × ℤ ↦ FT M w k.1 k.2 * tt3Dual (-1 / (12 * (M : ℂ) ^ 2 * σ)) k)
      (∑ g ∈ Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M, w g.1 g.2 * R g) := by
    have h := hasSum_sum (s := Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M)
      (f := fun (g : ℤ × ℤ) (k : ℤ × ℤ) ↦
        w g.1 g.2 * (eM M (g.1 * k.1 + g.2 * k.2) * tt3Dual (-1 / (12 * (M : ℂ) ^ 2 * σ)) k))
      (a := fun g ↦ w g.1 g.2 * R g)
      (fun g _ ↦ (hR g).mul_left (w g.1 g.2))
    refine h.congr_fun fun k ↦ ?_
    unfold FT
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  unfold Th3 Th3Dual
  rw [h1.tsum_eq, h2.tsum_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ ↦ by ring

/- ### Stage 2: Gauss Sum `GS d k * GS d (3 * k) = eps3 d * d` & Modularity on `Γ₀(432)` -/

noncomputable def eps3 (d : ℤ) : ℂ := if d % 3 = 1 then 1 else -1

lemma eps3_mul {a b : ℤ} (ha : ¬ (3 : ℤ) ∣ a) (hb : ¬ (3 : ℤ) ∣ b) :
    eps3 (a * b) = eps3 a * eps3 b := by
  have ha' : a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb' : b % 3 = 1 ∨ b % 3 = 2 := by omega
  unfold eps3
  rw [Int.mul_emod]
  rcases ha' with h | h <;> rcases hb' with h' | h' <;> rw [h, h'] <;> norm_num

lemma eps3_mul_self (d : ℤ) : eps3 d * eps3 d = 1 := by
  unfold eps3; split_ifs <;> norm_num

/-- Quadratic reciprocity for `(-3 / p)` proved directly via `(2 ζ + 1)² = -3`. -/
lemma chiP_neg_three {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    chiP p (-3) = eps3 (p : ℤ) := by
  have hp : p.Prime := Fact.out
  have hF : ringChar (ZMod p) ≠ 2 := ringChar_ne_two hp2
  have h30 : (-3 : ZMod p) ≠ 0 := by
    intro h0
    have h3 : (3 : ZMod p) = 0 := by linear_combination -h0
    have hd := (ZMod.natCast_eq_zero_iff 3 p).mp h3
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd)
  have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
    rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h0 | h1 | h2
    · exact absurd ((hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left
        (by decide)).symm hp3
    · exact Or.inl h1
    · exact Or.inr h2
  rcases hmod with h1 | h2
  · obtain ⟨ζ, -, hζ⟩ := DirectWeakBSD_EisensteinArith.exists_zeta3 (p := p) h1
    have hsq : IsSquare (-3 : ZMod p) :=
      ⟨2 * ζ + 1, by linear_combination -4 * hζ⟩
    have hq1 : quadraticChar (ZMod p) (-3) = 1 :=
      (quadraticChar_one_iff_isSquare h30).mpr hsq
    unfold chiP eps3
    rw [MulChar.ringHomComp_apply, hq1, if_pos (by omega)]
    simp
  · have hnsq : ¬ IsSquare (-3 : ZMod p) := by
      rintro ⟨s, hs⟩
      have h20 : (2 : ZMod p) ≠ 0 := by
        intro h0
        have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h0
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
      let ζ : ZMod p := (s - 1) * (2 : ZMod p)⁻¹
      have h2ζ : 2 * ζ + 1 = s := by dsimp [ζ]; field_simp; ring
      have hζ_quad : ζ ^ 2 + ζ + 1 = 0 := by
        have h4 : (2 : ZMod p) ^ 2 * (ζ ^ 2 + ζ + 1) = 0 := by
          calc (2 : ZMod p) ^ 2 * (ζ ^ 2 + ζ + 1)
              = (2 * ζ + 1) ^ 2 + 3 := by ring
            _ = s ^ 2 + 3 := by rw [h2ζ]
            _ = 0 := by linear_combination -hs
        exact (mul_eq_zero.mp h4).resolve_left (pow_ne_zero 2 h20)
      have hζ1 : ζ ≠ 1 := by
        intro h1'
        rw [h1'] at hζ_quad
        exact h30 (by linear_combination -hζ_quad)
      have hζ0 : ζ ≠ 0 := by
        intro h0
        rw [h0] at hζ_quad
        simp at hζ_quad
      let u : (ZMod p)ˣ := Units.mk0 ζ hζ0
      have hu3 : u ^ 3 = 1 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
        linear_combination (ζ - 1) * hζ_quad
      have hu1 : u ≠ 1 := fun h ↦ hζ1 (congrArg Units.val h)
      have hord3 : orderOf u = 3 := by
        have hd3 : orderOf u ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr hu3
        rcases Nat.prime_three.eq_one_or_self_of_dvd _ hd3 with ho1 | ho3
        · exact absurd (orderOf_eq_one_iff.mp ho1) hu1
        · exact ho3
      have hdvd_card : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
      rw [hord3, ZMod.card_units_eq_totient, Nat.totient_prime hp] at hdvd_card
      omega
    have hq_neg1 : quadraticChar (ZMod p) (-3) = -1 :=
      quadraticChar_neg_one_iff_not_isSquare.mpr hnsq
    unfold eps3 chiP
    rw [MulChar.ringHomComp_apply, hq_neg1, if_neg (by omega)]
    simp

lemma GS_prime_mul_three {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (k : ℤ) (hk : ¬ (p : ℤ) ∣ k) :
    GS p k * GS p (3 * k) = eps3 (p : ℤ) * (p : ℂ) := by
  have hp : p.Prime := Fact.out
  have hk0 : (k : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h3k0 : ((3 * k : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_mul]
    refine mul_ne_zero ?_ hk0
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd)
  have e1 : GS p k = chiP p (k : ZMod p) * GP p := by
    rw [← sum_sq hp2 hk0,
      ← sum_Ico_zmod p (fun a : ZMod p ↦ (ZMod.stdAddChar ((k : ZMod p) * a ^ 2) : ℂ))]
    unfold GS
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    show eM p (k * r ^ 2) = ZMod.stdAddChar ((k : ZMod p) * (r : ZMod p) ^ 2)
    rw [← Int.cast_pow, ← Int.cast_mul, ZMod.stdAddChar_coe]
    rfl
  have e2 : GS p (3 * k) = chiP p ((3 * k : ℤ) : ZMod p) * GP p := by
    rw [← sum_sq hp2 h3k0,
      ← sum_Ico_zmod p (fun a : ZMod p ↦ (ZMod.stdAddChar (((3 * k : ℤ) : ZMod p) * a ^ 2) : ℂ))]
    unfold GS
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    show eM p (3 * k * r ^ 2) = ZMod.stdAddChar (((3 * k : ℤ) : ZMod p) * (r : ZMod p) ^ 2)
    rw [← Int.cast_pow, ← Int.cast_mul, ZMod.stdAddChar_coe]
    rfl
  have hchi3k : chiP p ((3 * k : ℤ) : ZMod p) = chiP p 3 * chiP p (k : ZMod p) := by
    rw [Int.cast_mul, Int.cast_ofNat, map_mul]
  calc GS p k * GS p (3 * k)
      = chiP p 3 * (chiP p (k : ZMod p) * chiP p (k : ZMod p)) * GP p ^ 2 := by
          rw [e1, e2, hchi3k]; ring
    _ = (chiP p 3 * chiP p (-1)) * (p : ℂ) := by
          rw [chiP_sq hk0, GP_sq hp2]; ring
    _ = chiP p (-3) * (p : ℂ) := by
          rw [← map_mul]; congr 2; ring
    _ = eps3 (p : ℤ) * (p : ℂ) := by rw [chiP_neg_three hp2 hp3]

lemma GS_prime_pow_mul_three {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (n : ℕ) (k : ℤ) (hk : ¬ (p : ℤ) ∣ k) :
    GS (p ^ n) k * GS (p ^ n) (3 * k) = eps3 ((p ^ n : ℕ) : ℤ) * ((p ^ n : ℕ) : ℂ) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp3Z : ¬ (3 : ℤ) ∣ (p : ℤ) := by
    intro hd
    have hd' : 3 ∣ p := Int.natCast_dvd_natCast.mp hd
    exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd').symm
  have h3k : ¬ (p : ℤ) ∣ 3 * k := by
    intro hd
    rcases hpZ.dvd_or_dvd hd with hd3 | hdk
    · have hd' : p ∣ 3 := Int.natCast_dvd_natCast.mp hd3
      exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd')
    · exact hk hdk
  induction n using Nat.twoStepInduction with
  | zero =>
    have e : Finset.Ico (0 : ℤ) ((1 : ℕ) : ℤ) = {0} := by decide
    unfold GS
    rw [pow_zero, e]
    simp [eps3, eM]
  | one =>
    have : Fact p.Prime := ⟨hp⟩
    rw [pow_one]
    exact GS_prime_mul_three hp2 hp3 k hk
  | more n ih0 _ =>
    rw [GS_pow_succ_succ hp hp2 n k hk, GS_pow_succ_succ hp hp2 n (3 * k) h3k]
    have hpn3 : ¬ (3 : ℤ) ∣ ((p ^ n : ℕ) : ℤ) := by
      intro hd
      have hp3_prime : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
      rw [Nat.cast_pow] at hd
      exact hp3Z (hp3_prime.dvd_of_dvd_pow hd)
    have he : eps3 ((p ^ (n + 2) : ℕ) : ℤ) = eps3 ((p ^ n : ℕ) : ℤ) := by
      have e : ((p ^ (n + 2) : ℕ) : ℤ) = ((p ^ n : ℕ) : ℤ) * ((p : ℤ) * (p : ℤ)) := by
        push_cast; ring
      have hp2_3 : ¬ (3 : ℤ) ∣ (p : ℤ) * (p : ℤ) := by
        intro hd
        have hp3_prime : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
        exact hp3Z ((hp3_prime.dvd_or_dvd hd).elim id id)
      rw [e, eps3_mul hpn3 hp2_3, eps3_mul hp3Z hp3Z, eps3_mul_self, mul_one]
    calc ((p : ℂ) * GS (p ^ n) k) * ((p : ℂ) * GS (p ^ n) (3 * k))
        = (p : ℂ) ^ 2 * (GS (p ^ n) k * GS (p ^ n) (3 * k)) := by ring
      _ = eps3 ((p ^ (n + 2) : ℕ) : ℤ) * ((p ^ (n + 2) : ℕ) : ℂ) := by
          rw [ih0, he]; push_cast; ring

/-- Product of Gauss sums `GS d k * GS d (3 * k) = (d | 3) * d` for `gcd(6, d) = 1`. -/
theorem GS_mul_three (d : ℕ) (hcop6 : Nat.Coprime 6 d) :
    ∀ k : ℤ, IsCoprime k (d : ℤ) → GS d k * GS d (3 * k) = eps3 (d : ℤ) * (d : ℂ) := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd hcop6 (by decide)
  | one =>
    intro k _
    have e : Finset.Ico (0 : ℤ) ((1 : ℕ) : ℤ) = {0} := by decide
    unfold GS; rw [e]; simp [eps3, eM]
  | prime_pow p n hp hn =>
    intro k hk
    have hp2 : p ≠ 2 := by
      rintro rfl
      have h2 : 2 ∣ Nat.gcd 6 (2 ^ n) := Nat.dvd_gcd (by decide) (dvd_pow_self 2 hn.ne')
      rw [hcop6] at h2; omega
    have hp3 : p ≠ 3 := by
      rintro rfl
      have h3 : 3 ∣ Nat.gcd 6 (3 ^ n) := Nat.dvd_gcd (by decide) (dvd_pow_self 3 hn.ne')
      rw [hcop6] at h3; omega
    have hpk : ¬ (p : ℤ) ∣ k := by
      intro h
      have h1 : (p : ℤ) ∣ ((p ^ n : ℕ) : ℤ) := by push_cast; exact dvd_pow_self _ hn.ne'
      have h2 : IsUnit (p : ℤ) := hk.isUnit_of_dvd' h h1
      rw [Int.ofNat_isUnit, Nat.isUnit_iff] at h2
      exact hp.one_lt.ne' h2
    exact GS_prime_pow_mul_three hp hp2 hp3 n k hpk
  | coprime a b ha hb hab iha ihb =>
    intro k hk
    have hca6 : Nat.Coprime 6 a := hcop6.coprime_dvd_right (dvd_mul_right a b)
    have hcb6 : Nat.Coprime 6 b := hcop6.coprime_dvd_right (dvd_mul_left b a)
    have ha3 : ¬ (3 : ℤ) ∣ (a : ℤ) := by
      intro hd
      have hd' : 3 ∣ Nat.gcd 6 a := Nat.dvd_gcd (by decide) (Int.natCast_dvd_natCast.mp hd)
      rw [hca6] at hd'; omega
    have hb3 : ¬ (3 : ℤ) ∣ (b : ℤ) := by
      intro hd
      have hd' : 3 ∣ Nat.gcd 6 b := Nat.dvd_gcd (by decide) (Int.natCast_dvd_natCast.mp hd)
      rw [hcb6] at hd'; omega
    have hk' : IsCoprime k ((a : ℤ) * (b : ℤ)) := by
      have e : ((a * b : ℕ) : ℤ) = (a : ℤ) * b := by push_cast; ring
      rwa [e] at hk
    have hcab : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
    have h1 : IsCoprime (k * b) (a : ℤ) := (hk'.of_mul_right_left).mul_left hcab.symm
    have h2 : IsCoprime (k * a) (b : ℤ) := (hk'.of_mul_right_right).mul_left hcab
    rw [GS_mul (by omega) (by omega) hab k, GS_mul (by omega) (by omega) hab (3 * k)]
    have e3b : 3 * k * (b : ℤ) = 3 * (k * b) := by ring
    have e3a : 3 * k * (a : ℤ) = 3 * (k * a) := by ring
    rw [e3b, e3a]
    calc (GS a (k * b) * GS b (k * a)) * (GS a (3 * (k * b)) * GS b (3 * (k * a)))
        = (GS a (k * b) * GS a (3 * (k * b))) * (GS b (k * a) * GS b (3 * (k * a))) := by ring
      _ = (eps3 (a : ℤ) * (a : ℂ)) * (eps3 (b : ℤ) * (b : ℂ)) := by rw [iha hca6 _ h1, ihb hcb6 _ h2]
      _ = eps3 ((a * b : ℕ) : ℤ) * ((a * b : ℕ) : ℂ) := by
          push_cast; rw [eps3_mul ha3 hb3]; ring

lemma FT_gauss3 {d : ℕ} (hd : 0 < d) (k c : ℤ) (h : (d : ℤ) ∣ 12 * k * c + 1) (u v : ℤ) :
    FT d (fun x y ↦ eM d (k * (x ^ 2 + 3 * y ^ 2))) u v =
      eM d (c * (3 * u ^ 2 + v ^ 2)) * (GS d k * GS d (3 * k)) := by
  unfold FT
  have hterm : ∀ r s : ℤ, eM d (k * (r ^ 2 + 3 * s ^ 2)) * eM d (r * u + s * v) =
      eM d (k * r ^ 2 + r * u) * eM d ((3 * k) * s ^ 2 + s * v) := by
    intro r s
    rw [← eM_add, ← eM_add]; congr 1; ring
  have h1 : (d : ℤ) ∣ 4 * k * (3 * c) + 1 := by convert h using 1; ring
  have h2 : (d : ℤ) ∣ 4 * (3 * k) * c + 1 := by convert h using 1; ring
  rw [Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ hterm r s,
    ← Finset.sum_mul_sum, quad_shift hd k (3 * c) u h1, quad_shift hd (3 * k) c v h2]
  have e : c * (3 * u ^ 2 + v ^ 2) = 3 * c * u ^ 2 + c * v ^ 2 := by ring
  rw [e, eM_add]; ring

lemma FT_twist3 {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (hcop : Nat.Coprime m d) {φ : ℤ → ℤ → ℂ}
    (hφ : Per m φ) (ε : ℂ) (hε : ∀ x y : ℤ, φ (d * x) (d * y) = ε * φ x y) (hε2 : ε * ε = 1)
    (b c : ℤ) (h : (d : ℤ) ∣ 12 * (b * (m : ℤ) ^ 2) * c + 1)
    (hG : GS d (b * (m : ℤ) ^ 2) * GS d (3 * (b * (m : ℤ) ^ 2)) = ε * d) (u v : ℤ) :
    FT (m * d) (fun x y ↦ φ x y * eM d (b * (x ^ 2 + 3 * y ^ 2))) u v *
        eM d (-(c * (3 * u ^ 2 + v ^ 2))) = d * FT m φ u v := by
  have hper : Per d (fun x y ↦ eM d (b * (x ^ 2 + 3 * y ^ 2))) := by
    intro x y q
    constructor
    · have e : b * ((x + (d : ℤ) * q) ^ 2 + 3 * y ^ 2) =
          b * (x ^ 2 + 3 * y ^ 2) + (d : ℤ) * (b * (2 * x * q + d * q ^ 2)) := by ring
      simp only; rw [e, eM_add_mul hd]
    · have e : b * (x ^ 2 + 3 * (y + (d : ℤ) * q) ^ 2) =
          b * (x ^ 2 + 3 * y ^ 2) + (d : ℤ) * (3 * b * (2 * y * q + d * q ^ 2)) := by ring
      simp only; rw [e, eM_add_mul hd]
  rw [FT_mul hm hd hcop hφ hper]
  have e1 : FT m (fun a b ↦ φ (d * a) (d * b)) u v = ε * FT m φ u v := by
    unfold FT
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    show φ (d * r) (d * s) * eM m (r * u + s * v) = ε * (φ r s * eM m (r * u + s * v))
    rw [hε]; ring
  have e2 : (fun a b' : ℤ ↦ eM d (b * (((m : ℤ) * a) ^ 2 + 3 * ((m : ℤ) * b') ^ 2))) =
      fun x y ↦ eM d (b * (m : ℤ) ^ 2 * (x ^ 2 + 3 * y ^ 2)) := by
    funext x y; congr 1; ring
  rw [e1, e2, FT_gauss3 hd _ c h, hG]
  have e3 : eM d (c * (3 * u ^ 2 + v ^ 2)) * eM d (-(c * (3 * u ^ 2 + v ^ 2))) = 1 := by
    rw [← eM_add, add_neg_cancel]; simp [eM]
  linear_combination (d : ℂ) * FT m φ u v * ε * ε * e3 + (d : ℂ) * FT m φ u v * hε2

lemma Per.twist3 {m : ℕ} {w : ℤ → ℤ → ℂ} (hw : Per m w) {n : ℕ} (hn : 0 < n) (b : ℤ) :
    Per (m * n) (fun x y ↦ w x y * eM n (b * (x ^ 2 + 3 * y ^ 2))) := by
  intro x y q
  have h := hw.mul_right n x y q
  constructor
  · have e : b * ((x + ((m * n : ℕ) : ℤ) * q) ^ 2 + 3 * y ^ 2) =
        b * (x ^ 2 + 3 * y ^ 2) + (n : ℤ) * (b * m * q * (2 * x + m * n * q)) := by
      push_cast; ring
    show w (x + ((m * n : ℕ) : ℤ) * q) y * eM n (b * ((x + ((m * n : ℕ) : ℤ) * q) ^ 2 + 3 * y ^ 2)) =
      w x y * eM n (b * (x ^ 2 + 3 * y ^ 2))
    rw [h.1, e, eM_add_mul hn]
  · have e : b * (x ^ 2 + 3 * (y + ((m * n : ℕ) : ℤ) * q) ^ 2) =
        b * (x ^ 2 + 3 * y ^ 2) + (n : ℤ) * (3 * b * m * q * (2 * y + m * n * q)) := by
      push_cast; ring
    show w x (y + ((m * n : ℕ) : ℤ) * q) * eM n (b * (x ^ 2 + 3 * (y + ((m * n : ℕ) : ℤ) * q) ^ 2)) =
      w x y * eM n (b * (x ^ 2 + 3 * y ^ 2))
    rw [h.2, e, eM_add_mul hn]

lemma tt3_add_rat {n : ℕ} (b : ℤ) (σ τ' : ℂ) (h : τ' = (b : ℂ) / n + σ) (p : ℤ × ℤ) :
    tt3 τ' p = eM n (b * (p.1 ^ 2 + 3 * p.2 ^ 2)) * tt3 σ p := by
  unfold tt3
  rw [eM_eq_ee, mul_left_comm, ← ee_add, h]
  congr 2; push_cast; ring

lemma tt3Dual_add_rat {n : ℕ} (b : ℤ) (σ τ' : ℂ) (h : τ' = (b : ℂ) / n + σ) (p : ℤ × ℤ) :
    tt3Dual τ' p = eM n (b * (3 * p.1 ^ 2 + p.2 ^ 2)) * tt3Dual σ p := by
  unfold tt3Dual
  rw [eM_eq_ee, mul_left_comm, ← ee_add, h]
  congr 2; push_cast; ring

lemma Th3_add_rat {n : ℕ} (w : ℤ → ℤ → ℂ) (b : ℤ) (σ τ' : ℂ) (h : τ' = (b : ℂ) / n + σ) :
    Th3 w τ' = Th3 (fun x y ↦ w x y * eM n (b * (x ^ 2 + 3 * y ^ 2))) σ := by
  unfold Th3
  refine tsum_congr fun p ↦ ?_
  rw [tt3_add_rat b σ τ' h p]; ring

lemma Th3_decay {W : ℤ → ℤ → ℂ} {C : ℝ} (hC : ∀ x y : ℤ, ‖W x y‖ ≤ C) {τ : ℂ}
    (hτ : 1 ≤ τ.im) :
    ‖Th3 W τ‖ ≤ C * (∑' p : ℤ × ℤ, ‖tt3 Complex.I p‖) * Real.exp (-2 * π * (τ.im - 1)) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0)
  have hI : (0 : ℝ) < (Complex.I : ℂ).im := by simp
  have hs : HasSum (fun p : ℤ × ℤ ↦ C * ‖tt3 Complex.I p‖ * Real.exp (-2 * π * (τ.im - 1)))
      (C * (∑' p : ℤ × ℤ, ‖tt3 Complex.I p‖) * Real.exp (-2 * π * (τ.im - 1))) :=
    (((summable_tt3 hI).norm.hasSum).mul_left C).mul_right _
  refine tsum_of_norm_bounded hs fun p ↦ ?_
  rw [norm_mul, mul_assoc]
  refine mul_le_mul (hC _ _) ?_ (norm_nonneg _) hC0
  rw [norm_tt3, norm_tt3]
  by_cases hp : p.1 = 0 ∧ p.2 = 0
  · rw [hp.1, hp.2]; simp
  · rw [mul_assoc ‖(p.1 : ℂ)‖, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (p.1 : ℂ))
    rw [Real.exp_le_exp]
    have h1 : (1 : ℤ) ≤ p.1 ^ 2 + 3 * p.2 ^ 2 := by
      rcases not_and_or.mp hp with h | h
      · have := sq_pos_iff.mpr h; have := sq_nonneg p.2; linarith
      · have := sq_pos_iff.mpr h; have := sq_nonneg p.1; linarith
    have h1' : (1 : ℝ) ≤ (p.1 : ℝ) ^ 2 + 3 * (p.2 : ℝ) ^ 2 := by exact_mod_cast h1
    simp only [Complex.I_im]
    have h3 : 0 < 2 * π := by positivity
    have h4 : 0 ≤ ((p.1 : ℝ) ^ 2 + 3 * (p.2 : ℝ) ^ 2 - 1) * (τ.im - 1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith

lemma Th3Dual_decay {W : ℤ → ℤ → ℂ} {C : ℝ} (hC : ∀ x y : ℤ, ‖W x y‖ ≤ C) {τ : ℂ}
    (hτ : 1 ≤ τ.im) :
    ‖Th3Dual W τ‖ ≤ C * (∑' p : ℤ × ℤ, ‖tt3Dual Complex.I p‖) * Real.exp (-2 * π * (τ.im - 1)) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0)
  have hI : (0 : ℝ) < (Complex.I : ℂ).im := by simp
  have hs : HasSum (fun p : ℤ × ℤ ↦ C * ‖tt3Dual Complex.I p‖ * Real.exp (-2 * π * (τ.im - 1)))
      (C * (∑' p : ℤ × ℤ, ‖tt3Dual Complex.I p‖) * Real.exp (-2 * π * (τ.im - 1))) :=
    (((summable_tt3Dual hI).norm.hasSum).mul_left C).mul_right _
  refine tsum_of_norm_bounded hs fun p ↦ ?_
  rw [norm_mul, mul_assoc]
  refine mul_le_mul (hC _ _) ?_ (norm_nonneg _) hC0
  rw [norm_tt3Dual, norm_tt3Dual]
  by_cases hp : p.1 = 0 ∧ p.2 = 0
  · rw [hp.1, hp.2]; simp
  · rw [mul_assoc ‖(p.1 : ℂ)‖, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (p.1 : ℂ))
    rw [Real.exp_le_exp]
    have h1 : (1 : ℤ) ≤ 3 * p.1 ^ 2 + p.2 ^ 2 := by
      rcases not_and_or.mp hp with h | h
      · have := sq_pos_iff.mpr h; have := sq_nonneg p.2; linarith
      · have := sq_pos_iff.mpr h; have := sq_nonneg p.1; linarith
    have h1' : (1 : ℝ) ≤ 3 * (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by exact_mod_cast h1
    simp only [Complex.I_im]
    have h3 : 0 < 2 * π := by positivity
    have h4 : 0 ≤ (3 * (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 - 1) * (τ.im - 1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith


lemma four_dvd_of_even_sum {x y : ℤ} (h : (x + y) % 2 = 0) :
    (4 : ℤ) ∣ x ^ 2 + 3 * y ^ 2 := by
  obtain ⟨r, hr⟩ : ∃ r, x + y = 2 * r := ⟨(x + y) / 2, by omega⟩
  refine ⟨r ^ 2 - r * y + y ^ 2, ?_⟩
  have hx : x = 2 * r - y := by linarith
  rw [hx]; ring


lemma differentiableOn_Th3 {φ : ℤ → ℤ → ℂ} (hb : ∃ C : ℝ, ∀ x y : ℤ, ‖φ x y‖ ≤ C) :
    DifferentiableOn ℂ (Th3 φ) {z : ℂ | 0 < z.im} := by
  obtain ⟨C, hC⟩ := hb
  intro z hz
  have hz' : 0 < z.im := hz
  have hT : 0 < z.im / 2 := by positivity
  have hU : IsOpen {w : ℂ | z.im / 2 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hzU : z ∈ {w : ℂ | z.im / 2 < w.im} := by show z.im / 2 < z.im; linarith
  have hIim : (Complex.I * ((z.im / 2 : ℝ) : ℂ)).im = z.im / 2 := by simp
  have hI : 0 < (Complex.I * ((z.im / 2 : ℝ) : ℂ)).im := by rw [hIim]; exact hT
  have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' p : ℤ × ℤ, φ p.1 p.2 * tt3 w p)
      {w : ℂ | z.im / 2 < w.im} := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun p : ℤ × ℤ ↦ C * ‖tt3 (Complex.I * ((z.im / 2 : ℝ) : ℂ)) p‖)
      ((summable_tt3 hI).norm.mul_left C) (fun p ↦ ?_) hU (fun p w hw ↦ ?_)
    · unfold tt3 ee; fun_prop
    · rw [norm_mul]
      refine mul_le_mul (hC _ _) (norm_tt3_le ?_ p) (norm_nonneg _)
        ((norm_nonneg _).trans (hC 0 0))
      rw [hIim]; exact le_of_lt hw
  exact (hdiff.differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt


end OMAThetaStep3

namespace DirectWeakBSD_CubicRecip

open scoped BigOperators
open Polynomial
open DirectWeakBSD_EisensteinArith
open DirectWeakBSD_EisensteinArith.EisensteinInt

/- ### 1. Cube-Root-of-Unity Map `eisUnit3` (`k ↦ ω ^ (k % 3)`) -/

def eisUnit3 (k : ℤ) : EisensteinInt :=
  if k % 3 = 0 then ⟨1, 0⟩ else if k % 3 = 1 then ⟨0, 1⟩ else ⟨-1, -1⟩

lemma eisUnit3_congr {k l : ℤ} (h : k % 3 = l % 3) : eisUnit3 k = eisUnit3 l := by
  unfold eisUnit3
  rw [h]

@[simp] lemma eisUnit3_zero : eisUnit3 0 = 1 := rfl

lemma eisUnit3_cases (k : ℤ) :
    eisUnit3 k = ⟨1, 0⟩ ∨ eisUnit3 k = ⟨0, 1⟩ ∨ eisUnit3 k = ⟨-1, -1⟩ := by
  unfold eisUnit3
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

lemma eisUnit3_add (k l : ℤ) : eisUnit3 (k + l) = eisUnit3 k * eisUnit3 l := by
  have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  have hl : l % 3 = 0 ∨ l % 3 = 1 ∨ l % 3 = 2 := by omega
  unfold eisUnit3
  rcases hk with hk | hk | hk <;> rcases hl with hl | hl | hl
  · rw [if_pos (by omega), if_pos hk, if_pos hl]; decide
  · rw [if_neg (by omega), if_pos (by omega), if_pos hk, if_neg (by omega), if_pos hl]; decide
  · rw [if_neg (by omega), if_neg (by omega), if_pos hk, if_neg (by omega), if_neg (by omega)]
    decide
  · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos hk, if_pos hl]; decide
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hk, if_neg (by omega),
      if_pos hl]
    decide
  · rw [if_pos (by omega), if_neg (by omega), if_pos hk, if_neg (by omega), if_neg (by omega)]
    decide
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hl]
    decide
  · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hl]
    decide
  · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]
    decide

lemma eisUnit3_neg (k : ℤ) : eisUnit3 (-k) = (eisUnit3 k).conj := by
  have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  unfold eisUnit3
  rcases hk with hk | hk | hk
  · rw [if_pos (by omega), if_pos hk]; decide
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hk]; decide
  · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]; decide

lemma eisUnit3_mul_conj (k : ℤ) : eisUnit3 k * (eisUnit3 k).conj = 1 := by
  rcases eisUnit3_cases k with h | h | h <;> rw [h] <;> decide

lemma eisUnit3_pow (k : ℤ) (n : ℕ) : eisUnit3 k ^ n = eisUnit3 (k * (n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, ← eisUnit3_add]
    exact eisUnit3_congr (by push_cast; ring_nf)

/- ### 2. Ring Homomorphism `eisHom : EisensteinInt →+* F` and Root Lift `eisLift` -/

def eisHom {F : Type*} [CommRing F] (W : F) (hW : W ^ 2 + W + 1 = 0) : EisensteinInt →+* F where
  toFun z := (z.a : F) + (z.b : F) * W
  map_one' := by simp
  map_mul' z w := by
    simp only [EisensteinInt.mul_a, EisensteinInt.mul_b, Int.cast_sub, Int.cast_add, Int.cast_mul]
    linear_combination -(z.b : F) * (w.b : F) * hW
  map_zero' := by simp
  map_add' z w := by
    simp only [EisensteinInt.add_a, EisensteinInt.add_b, Int.cast_add]
    ring

lemma eisHom_apply {F : Type*} [CommRing F] (W : F) (hW : W ^ 2 + W + 1 = 0) (z : EisensteinInt) :
    eisHom W hW z = (z.a : F) + (z.b : F) * W := rfl

lemma eisHom_conj {F : Type*} [CommRing F] (W : F) (hW : W ^ 2 + W + 1 = 0) (z : EisensteinInt) :
    eisHom W hW z.conj = (z.a : F) - (z.b : F) - (z.b : F) * W := by
  rw [eisHom_apply, conj_a, conj_b]
  push_cast
  ring

lemma eisHom_intCast {F : Type*} [CommRing F] (W : F) (hW : W ^ 2 + W + 1 = 0) (n : ℤ) :
    eisHom W hW (n : EisensteinInt) = (n : F) := by
  rw [eisHom_apply, intCast_a, intCast_b, Int.cast_zero, zero_mul, add_zero]

lemma eisHom_natCast {F : Type*} [CommRing F] (W : F) (hW : W ^ 2 + W + 1 = 0) (n : ℕ) :
    eisHom W hW (n : EisensteinInt) = (n : F) :=
  map_natCast (eisHom W hW) n

lemma eisHom_mul_conj {F : Type*} [CommRing F] (W : F) (hW : W ^ 2 + W + 1 = 0)
    (z : EisensteinInt) :
    eisHom W hW z * eisHom W hW z.conj = ((z.norm : ℤ) : F) := by
  rw [← map_mul, mul_conj, eisHom_intCast]

lemma eisHom_unit3 {F : Type*} [CommRing F] (W : F) (hW : W ^ 2 + W + 1 = 0) (k : ℤ) :
    eisHom W hW (eisUnit3 k) = W ^ ((k % 3).toNat) := by
  have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  unfold eisUnit3
  rcases hk with hk | hk | hk
  · rw [hk, if_pos rfl]
    simp [eisHom_apply]
  · rw [hk, if_neg (by decide), if_pos rfl]
    simp [eisHom_apply]
  · rw [hk, if_neg (by decide), if_neg (by decide)]
    change ((-1 : ℤ) : F) + ((-1 : ℤ) : F) * W = W ^ 2
    push_cast
    linear_combination -hW

def eisIsRoot {F : Type*} [Field F] (W : F) (t : F) : Prop :=
  t = 0 ∨ t = 1 ∨ t = W ∨ t = W ^ 2

lemma eis_W_pow_three {F : Type*} [CommRing F] {W : F} (hW : W ^ 2 + W + 1 = 0) :
    W ^ 3 = 1 := by
  linear_combination (W - 1) * hW

lemma eisIsRoot_zero {F : Type*} [Field F] (W : F) : eisIsRoot W 0 := Or.inl rfl

lemma eisIsRoot_of_pow_three {F : Type*} [Field F] {W : F} (hW : W ^ 2 + W + 1 = 0) {t : F}
    (ht : t ^ 3 = 1) : eisIsRoot W t := by
  have hW3 := eis_W_pow_three hW
  have h : (t - 1) * (t - W) * (t - W ^ 2) = 0 := by
    linear_combination ht - t ^ 2 * hW + t * (hW + hW3) - hW3
  rcases mul_eq_zero.mp h with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h2)))
  · exact Or.inr (Or.inr (Or.inr (sub_eq_zero.mp h3)))

lemma eisIsRoot_of {F : Type*} [Field F] {W : F} (hW : W ^ 2 + W + 1 = 0) {t : F}
    (ht : t = 0 ∨ t ^ 3 = 1) : eisIsRoot W t := by
  rcases ht with rfl | ht
  · exact eisIsRoot_zero W
  · exact eisIsRoot_of_pow_three hW ht

noncomputable def eisLift {F : Type*} [Field F] (W : F) (t : F) : EisensteinInt := by
  classical
  exact if t = 1 then ⟨1, 0⟩ else if t = W then ⟨0, 1⟩ else if t = W ^ 2 then ⟨-1, -1⟩ else 0

section Lift
variable {F : Type*} [Field F] {W : F}

lemma eis_W_ne_zero (hW : W ^ 2 + W + 1 = 0) : W ≠ 0 := by
  rintro rfl
  simp at hW

lemma eis_W_ne_one (hW : W ^ 2 + W + 1 = 0) (h3 : (3 : F) ≠ 0) : W ≠ 1 := by
  rintro rfl
  apply h3
  linear_combination hW

lemma eis_W_sq_ne_one (hW : W ^ 2 + W + 1 = 0) (h3 : (3 : F) ≠ 0) : W ^ 2 ≠ 1 := by
  intro h1
  apply h3
  linear_combination -(W - 2) * hW + (W - 1) * h1

lemma eis_W_sq_ne_W (hW : W ^ 2 + W + 1 = 0) (h3 : (3 : F) ≠ 0) : W ^ 2 ≠ W := by
  intro h
  exact eis_W_ne_one hW h3 (mul_left_cancel₀ (eis_W_ne_zero hW) (by rw [mul_one, ← sq, h]))

lemma eisLift_one : eisLift W 1 = 1 := by
  unfold eisLift
  rw [if_pos rfl]
  rfl

lemma eisLift_W (hW : W ^ 2 + W + 1 = 0) (h3 : (3 : F) ≠ 0) : eisLift W W = ⟨0, 1⟩ := by
  unfold eisLift
  rw [if_neg (eis_W_ne_one hW h3), if_pos rfl]

lemma eisLift_W_sq (hW : W ^ 2 + W + 1 = 0) (h3 : (3 : F) ≠ 0) :
    eisLift W (W ^ 2) = ⟨-1, -1⟩ := by
  unfold eisLift
  rw [if_neg (eis_W_sq_ne_one hW h3), if_neg (eis_W_sq_ne_W hW h3), if_pos rfl]

lemma eisLift_zero (hW : W ^ 2 + W + 1 = 0) : eisLift W 0 = 0 := by
  have hW0 := eis_W_ne_zero hW
  unfold eisLift
  rw [if_neg zero_ne_one, if_neg hW0.symm, if_neg (pow_ne_zero 2 hW0).symm]

lemma eisLift_mul (hW : W ^ 2 + W + 1 = 0) (h3 : (3 : F) ≠ 0) {s t : F}
    (hs : eisIsRoot W s) (ht : eisIsRoot W t) :
    eisLift W (s * t) = eisLift W s * eisLift W t := by
  have hW3 := eis_W_pow_three hW
  have eWW : W * W = W ^ 2 := (sq W).symm
  have eWW2 : W * W ^ 2 = 1 := by rw [← pow_succ', hW3]
  have eW2W : W ^ 2 * W = 1 := by rw [← pow_succ, hW3]
  have eW2W2 : W ^ 2 * W ^ 2 = W := by
    calc W ^ 2 * W ^ 2 = W ^ 3 * W := by ring
      _ = W := by rw [hW3, one_mul]
  rcases hs with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl
  · simp [eisLift_zero hW]
  · simp [eisLift_zero hW]
  · simp [eisLift_zero hW]
  · simp [eisLift_zero hW]
  · simp [eisLift_zero hW]
  · rw [mul_one, eisLift_one, mul_one]
  · rw [one_mul, eisLift_one, one_mul]
  · rw [one_mul, eisLift_one, one_mul]
  · simp [eisLift_zero hW]
  · rw [mul_one, eisLift_one, mul_one]
  · rw [eWW, eisLift_W hW h3, eisLift_W_sq hW h3]; decide
  · rw [eWW2, eisLift_one, eisLift_W hW h3, eisLift_W_sq hW h3]; decide
  · simp [eisLift_zero hW]
  · rw [mul_one, eisLift_one, mul_one]
  · rw [eW2W, eisLift_one, eisLift_W hW h3, eisLift_W_sq hW h3]; decide
  · rw [eW2W2, eisLift_W hW h3, eisLift_W_sq hW h3]; decide

lemma eisHom_lift (hW : W ^ 2 + W + 1 = 0) (h3 : (3 : F) ≠ 0) {t : F} (ht : eisIsRoot W t) :
    eisHom W hW (eisLift W t) = t := by
  rcases ht with rfl | rfl | rfl | rfl
  · rw [eisLift_zero hW, map_zero]
  · rw [eisLift_one, map_one]
  · rw [eisLift_W hW h3, eisHom_apply]; simp
  · rw [eisLift_W_sq hW h3, eisHom_apply]
    push_cast
    linear_combination -hW

lemma eisLift_cases (W t : F) :
    eisLift W t = 0 ∨ eisLift W t = ⟨1, 0⟩ ∨ eisLift W t = ⟨0, 1⟩ ∨
      eisLift W t = ⟨-1, -1⟩ := by
  unfold eisLift
  split_ifs
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inl rfl

lemma eisLift_hom (hW : W ^ 2 + W + 1 = 0) (h3 : (3 : F) ≠ 0) {u : EisensteinInt}
    (hu : u = 0 ∨ u = ⟨1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨-1, -1⟩) :
    eisLift W (eisHom W hW u) = u := by
  rcases hu with rfl | rfl | rfl | rfl
  · rw [map_zero, eisLift_zero hW]
  · rw [show (⟨1, 0⟩ : EisensteinInt) = 1 from rfl, map_one, eisLift_one]
  · have e : eisHom W hW ⟨0, 1⟩ = W := by rw [eisHom_apply]; simp
    rw [e, eisLift_W hW h3]
  · have e : eisHom W hW ⟨-1, -1⟩ = W ^ 2 := by
      rw [eisHom_apply]; push_cast; linear_combination -hW
    rw [e, eisLift_W_sq hW h3]

lemma eisLift_conj_of_mul_eq_one (hW : W ^ 2 + W + 1 = 0) (h3 : (3 : F) ≠ 0) {s t : F}
    (hs : s ^ 3 = 1) (ht : t ^ 3 = 1) (hst : s * t = 1) :
    eisLift W s = (eisLift W t).conj := by
  have h1 := eisLift_mul hW h3 (eisIsRoot_of_pow_three hW hs) (eisIsRoot_of_pow_three hW ht)
  rw [hst, eisLift_one] at h1
  have ht_norm : eisLift W t * (eisLift W t).conj = 1 := by
    rcases eisIsRoot_of_pow_three hW ht with rfl | rfl | rfl | rfl
    · rw [zero_pow (by norm_num)] at ht; exact absurd ht zero_ne_one
    · rw [eisLift_one]; decide
    · rw [eisLift_W hW h3]; decide
    · rw [eisLift_W_sq hW h3]; decide
  calc eisLift W s = eisLift W s * (eisLift W t * (eisLift W t).conj) := by rw [ht_norm, mul_one]
    _ = (eisLift W s * eisLift W t) * (eisLift W t).conj := by ring
    _ = (eisLift W t).conj := by rw [← h1, one_mul]

end Lift

/- ### 3. `MulChar` Wrapper `eisChi` Around `chi3F` and Exact Jacobi Sum `-jacobi3 p ζ = ⟨A, C⟩` -/

lemma eis_seven_le_of_mod_three_one (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) : 7 ≤ p := by
  have hprime : p.Prime := Fact.out
  have hp2 := hprime.two_le
  by_contra! hlt
  have : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · exact absurd hprime (by decide)
  · omega
  · exact absurd hprime (by decide)

def eisChi (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) (ζ : ZMod p) (hζ1 : ζ ≠ 1)
    (hζ : ζ ^ 2 + ζ + 1 = 0) : MulChar (ZMod p) EisensteinInt where
  toFun := chi3F p ζ
  map_one' := chi3F_one ζ
  map_mul' := chi3F_mul hp hζ1 hζ
  map_nonunit' x hx := by
    have hx0 : x = 0 := by rwa [isUnit_iff_ne_zero, not_not] at hx
    rw [hx0, chi3F_zero]

lemma chi3F_cases (p : ℕ) (ζ : ZMod p) (x : ZMod p) :
    chi3F p ζ x = 0 ∨ chi3F p ζ x = ⟨1, 0⟩ ∨ chi3F p ζ x = ⟨0, 1⟩ ∨
      chi3F p ζ x = ⟨-1, -1⟩ := by
  unfold chi3F
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

lemma eisHom_chi3F (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) (ζ : ZMod p) (hζ1 : ζ ≠ 1)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (x : ZMod p) :
    eisHom ζ hζ (chi3F p ζ x) = x ^ ((p - 1) / 3) := by
  have hp7 := eis_seven_le_of_mod_three_one p hp
  by_cases hx : x = 0
  · subst hx
    rw [chi3F_zero, map_zero, zero_pow (by omega)]
  · obtain ⟨hd1, hd2⟩ := zeta3_distinct hζ1 hζ
    unfold chi3F
    rw [if_neg hx]
    rcases pow_third_cases hp hζ hx with cx | cx | cx
    · rw [cx, if_pos rfl]; simp [eisHom_apply]
    · rw [cx, if_neg hζ1, if_pos rfl]; simp [eisHom_apply]
    · rw [cx, if_neg hd1, if_neg hd2, eisHom_apply]
      push_cast
      linear_combination -hζ

lemma eisChi_pow_three (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) (ζ : ZMod p) (hζ1 : ζ ≠ 1)
    (hζ : ζ ^ 2 + ζ + 1 = 0) : eisChi p hp ζ hζ1 hζ ^ 3 = 1 := by
  refine MulChar.ext fun a ↦ ?_
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
  change chi3F p ζ a ^ 3 = 1
  have epow : chi3F p ζ a ^ 3 = chi3F p ζ a * chi3F p ζ a * chi3F p ζ a := by ring
  rw [epow, ← chi3F_mul hp hζ1 hζ, ← chi3F_mul hp hζ1 hζ]
  have e : (a : ZMod p) * a * a = (a : ZMod p) ^ 3 := by ring
  rw [e]
  exact chi3F_cube hp a.ne_zero

lemma eisChi_neg_one (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) (ζ : ZMod p) :
    chi3F p ζ (-1) = 1 := by
  have e : (-1 : ZMod p) = (-1) ^ 3 := by ring
  rw [e]
  exact chi3F_cube hp (neg_ne_zero.mpr one_ne_zero)

lemma chi3F_neg (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) {ζ : ZMod p} (hζ1 : ζ ≠ 1)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (x : ZMod p) :
    chi3F p ζ (-x) = chi3F p ζ x := by
  rw [show (-x : ZMod p) = (-1) * x by ring, chi3F_mul hp hζ1 hζ, eisChi_neg_one p hp ζ, one_mul]

lemma chi3F_zeta_eq_unit3 (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) {ζ : ZMod p} (hζ1 : ζ ≠ 1)
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    chi3F p ζ ζ = eisUnit3 (((p - 1) / 3 : ℕ) : ℤ) := by
  obtain ⟨hζ3, hζ0, _⟩ := zeta3_props hζ
  obtain ⟨hd1, hd2⟩ := zeta3_distinct hζ1 hζ
  set e := (p - 1) / 3
  have he_mod : ζ ^ e = ζ ^ (e % 3) := by
    have he : e = 3 * (e / 3) + e % 3 := (Nat.div_add_mod e 3).symm
    conv_lhs => rw [he]
    rw [pow_add, pow_mul, hζ3, one_pow, one_mul]
  have hmod : e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2 := by omega
  unfold chi3F eisUnit3
  rw [if_neg hζ0, he_mod]
  rcases hmod with hm | hm | hm
  · rw [hm, pow_zero, if_pos rfl, if_pos (by omega)]
  · rw [hm, pow_one, if_neg hζ1, if_pos rfl, if_neg (by omega), if_pos (by omega)]
  · rw [hm, if_neg hd1, if_neg hd2, if_neg (by omega), if_neg (by omega)]

lemma sum_pow_mul_pow_eq_zero (p : ℕ) [Fact p.Prime] (e : ℕ) (he : 2 * e < p - 1) :
    ∑ x : ZMod p, x ^ e * (1 - x) ^ e = 0 := by
  have h1 : ∀ x : ZMod p, x ^ e * (1 - x) ^ e =
      ∑ m ∈ Finset.range (e + 1), ((-1) ^ m * (e.choose m : ZMod p)) * x ^ (e + m) := by
    intro x
    have e1 : (1 - x) = (-x + 1) := by ring
    rw [e1, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [one_pow, neg_pow, pow_add]
    ring
  rw [Finset.sum_congr rfl (fun x _ ↦ h1 x), Finset.sum_comm]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm' := Finset.mem_range.mp hm
  rw [← Finset.mul_sum, FiniteField.sum_pow_lt_card_sub_one (ZMod p) (e + m) (by
    rw [ZMod.card]; omega), mul_zero]

lemma jacobiSum_eisChi_eq (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) (ζ : ZMod p) (hζ1 : ζ ≠ 1)
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    jacobiSum (eisChi p hp ζ hζ1 hζ) (eisChi p hp ζ hζ1 hζ) = jacobi3 p ζ := by
  unfold jacobiSum jacobi3
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  exact (chi3F_mul hp hζ1 hζ x (1 - x)).symm

lemma eis_ac_zmod_ne_zero (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) {A C : ℤ}
    (hmem : (⟨A, C⟩ : EisensteinInt) ∈ eisSet p) :
    (A : ZMod p) ≠ 0 ∧ (C : ZMod p) ≠ 0 := by
  have hprime : p.Prime := Fact.out
  have hp7 := eis_seven_le_of_mod_three_one p hp
  have hpZ : (7 : ℤ) ≤ p := by exact_mod_cast hp7
  have hnorm0 := (eis_mem_set.mp hmem).1
  unfold EisensteinInt.norm at hnorm0
  simp only at hnorm0
  have hA3 : A % 3 = 1 := (eis_mem_set.mp hmem).2.1
  constructor
  · intro hA0
    obtain ⟨k, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd A p).mp hA0
    have hk0 : k ≠ 0 := by rintro rfl; simp at hA3
    have hk2 : 1 ≤ k ^ 2 := by rcases lt_or_gt_of_ne hk0 with h | h <;> nlinarith
    have h4 : 4 * (p : ℤ) = 3 * (p : ℤ) ^ 2 * k ^ 2 + (2 * C - (p : ℤ) * k) ^ 2 := by
      linear_combination -4 * hnorm0
    have hp2_le : 3 * (p : ℤ) ^ 2 ≤ 3 * (p : ℤ) ^ 2 * k ^ 2 :=
      le_mul_of_one_le_right (by positivity) hk2
    nlinarith [sq_nonneg (2 * C - (p : ℤ) * k)]
  · intro hC0
    obtain ⟨k, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd C p).mp hC0
    by_cases hk0 : k = 0
    · subst hk0
      have hsq : A * A = (p : ℤ) := by linarith
      exact (Nat.prime_iff_prime_int.mp hprime).not_isSquare ⟨A, hsq.symm⟩
    · have hk2 : 1 ≤ k ^ 2 := by rcases lt_or_gt_of_ne hk0 with h | h <;> nlinarith
      have h4 : 4 * (p : ℤ) = (2 * A - (p : ℤ) * k) ^ 2 + 3 * (p : ℤ) ^ 2 * k ^ 2 := by
        linear_combination -4 * hnorm0
      have hp2_le : 3 * (p : ℤ) ^ 2 ≤ 3 * (p : ℤ) ^ 2 * k ^ 2 :=
        le_mul_of_one_le_right (by positivity) hk2
      nlinarith [sq_nonneg (2 * A - (p : ℤ) * k)]

lemma eis_exists_zeta_of_mem_eisSet (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) {A C : ℤ}
    (hmem : (⟨A, C⟩ : EisensteinInt) ∈ eisSet p) :
    ∃ ζ : ZMod p, ζ ≠ 1 ∧ ζ ^ 2 + ζ + 1 = 0 ∧ (A : ZMod p) + (C : ZMod p) * ζ = 0 := by
  have hp7 := eis_seven_le_of_mod_three_one p hp
  obtain ⟨_, hC0⟩ := eis_ac_zmod_ne_zero p hp hmem
  have hnorm : A ^ 2 - A * C + C ^ 2 = p := (eis_mem_set.mp hmem).1
  have hnormZ : (A : ZMod p) ^ 2 - (A : ZMod p) * (C : ZMod p) + (C : ZMod p) ^ 2 = 0 := by
    have h := congrArg (Int.cast : ℤ → ZMod p) hnorm
    simpa using h
  let ζ : ZMod p := -(A : ZMod p) * (C : ZMod p)⁻¹
  have hACζ : (A : ZMod p) + (C : ZMod p) * ζ = 0 := by
    dsimp [ζ]
    rw [mul_comm (C : ZMod p), mul_assoc, inv_mul_cancel₀ hC0, mul_one, add_comm, neg_add_cancel]
  have hζ_sq : ζ ^ 2 + ζ + 1 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hC0)
    rw [mul_zero]
    linear_combination ((C : ZMod p) * ζ - (A : ZMod p) + (C : ZMod p)) * hACζ + hnormZ
  have hζ1 : ζ ≠ 1 := by
    intro h1
    rw [h1] at hζ_sq
    have h30 : ((3 : ℕ) : ZMod p) = 0 := by linear_combination hζ_sq
    have hdvd := (ZMod.natCast_eq_zero_iff 3 p).mp h30
    have hprime : p.Prime := Fact.out
    have hp3 := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_three).mp hdvd
    omega
  exact ⟨ζ, hζ1, hζ_sq, hACζ⟩

lemma eis_dvd_of_hom_eq_zero (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) {A C : ℤ}
    (hmem : (⟨A, C⟩ : EisensteinInt) ∈ eisSet p) {ζ : ZMod p}
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hACζ : (A : ZMod p) + (C : ZMod p) * ζ = 0)
    {z : EisensteinInt} (hz : eisHom ζ hζ z = 0) :
    (⟨A, C⟩ : EisensteinInt) ∣ z := by
  obtain ⟨_, hC0⟩ := eis_ac_zmod_ne_zero p hp hmem
  have hnorm : A ^ 2 - A * C + C ^ 2 = p := (eis_mem_set.mp hmem).1
  have hnormZ : (A : ZMod p) ^ 2 - (A : ZMod p) * (C : ZMod p) + (C : ZMod p) ^ 2 = 0 := by
    have h := congrArg (Int.cast : ℤ → ZMod p) hnorm
    simpa using h
  rw [eisHom_apply] at hz
  have hbZ : ((z.b * A - z.a * C : ℤ) : ZMod p) = 0 := by
    push_cast
    linear_combination (z.b : ZMod p) * hACζ - (C : ZMod p) * hz
  have haZ : ((z.a * (A - C) + z.b * C : ℤ) : ZMod p) = 0 := by
    push_cast
    apply mul_left_cancel₀ hC0
    rw [mul_zero]
    linear_combination ((A : ZMod p) - (C : ZMod p)) * (C : ZMod p) * hz -
      ((A : ZMod p) - (C : ZMod p)) * (z.b : ZMod p) * hACζ + (z.b : ZMod p) * hnormZ
  obtain ⟨d, hd⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hbZ
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp haZ
  have hconj0 : (⟨A, C⟩ : EisensteinInt).conj ≠ 0 := by
    intro h0
    have h1 := congrArg EisensteinInt.b h0
    simp only [conj_b, zero_b, neg_eq_zero] at h1
    rw [h1, Int.cast_zero] at hC0
    exact hC0 rfl
  refine ⟨⟨c, d⟩, ?_⟩
  apply mul_right_cancel₀ hconj0
  have hprod : z * (⟨A, C⟩ : EisensteinInt).conj =
      (⟨A, C⟩ : EisensteinInt) * ⟨c, d⟩ * (⟨A, C⟩ : EisensteinInt).conj := by
    have hπ : (⟨A, C⟩ : EisensteinInt) * (⟨A, C⟩ : EisensteinInt).conj = (p : EisensteinInt) := by
      rw [mul_conj, (eis_mem_set.mp hmem).1, Int.cast_natCast]
    have e : (⟨A, C⟩ : EisensteinInt) * ⟨c, d⟩ * (⟨A, C⟩ : EisensteinInt).conj =
        (p : EisensteinInt) * ⟨c, d⟩ := by
      calc (⟨A, C⟩ : EisensteinInt) * ⟨c, d⟩ * (⟨A, C⟩ : EisensteinInt).conj
          = ((⟨A, C⟩ : EisensteinInt) * (⟨A, C⟩ : EisensteinInt).conj) * ⟨c, d⟩ := by ring
        _ = (p : EisensteinInt) * ⟨c, d⟩ := by rw [hπ]
    rw [e]
    refine EisensteinInt.ext ?_ ?_
    · simp only [mul_a, conj_a, conj_b, natCast_a, natCast_b]
      linarith
    · simp only [mul_b, conj_a, conj_b, natCast_a, natCast_b]
      linarith
  exact hprod

/-- Exact determination of the cubic Jacobi sum: if `⟨A, C⟩ ∈ eisSet p` and `A + C ζ = 0` in
`ZMod p`, then `-jacobi3 p ζ = ⟨A, C⟩` (no sign or unit ambiguity). -/
theorem neg_jacobi3_eq_of_mem_eisSet (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) {A C : ℤ}
    (hmem : (⟨A, C⟩ : EisensteinInt) ∈ eisSet p) {ζ : ZMod p} (hζ1 : ζ ≠ 1)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hACζ : (A : ZMod p) + (C : ZMod p) * ζ = 0) :
    -jacobi3 p ζ = ⟨A, C⟩ := by
  have hp7 := eis_seven_le_of_mod_three_one p hp
  have hprime : p.Prime := Fact.out
  have hhomJ : eisHom ζ hζ (-jacobi3 p ζ) = 0 := by
    rw [map_neg, ← jacobiSum_eisChi_eq p hp ζ hζ1 hζ, ← jacobiSum_ringHomComp]
    unfold jacobiSum
    have hcongr : ∑ x : ZMod p,
        ((eisChi p hp ζ hζ1 hζ).ringHomComp (eisHom ζ hζ)) x *
          ((eisChi p hp ζ hζ1 hζ).ringHomComp (eisHom ζ hζ)) (1 - x) =
        ∑ x : ZMod p, x ^ ((p - 1) / 3) * (1 - x) ^ ((p - 1) / 3) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [MulChar.ringHomComp_apply]
      change eisHom ζ hζ (chi3F p ζ x) * eisHom ζ hζ (chi3F p ζ (1 - x)) = _
      rw [eisHom_chi3F p hp ζ hζ1 hζ, eisHom_chi3F p hp ζ hζ1 hζ]
    rw [hcongr, sum_pow_mul_pow_eq_zero p ((p - 1) / 3) (by omega), neg_zero]
  obtain ⟨u, hu⟩ := eis_dvd_of_hom_eq_zero p hp hmem hζ hACζ hhomJ
  have hJmem := neg_jacobi3_mem_eisSet hp hζ1 hζ
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hprime.ne_zero
  have hunorm : u.norm = 1 := by
    have hn : (-jacobi3 p ζ).norm = (⟨A, C⟩ : EisensteinInt).norm * u.norm := by
      rw [hu, EisensteinInt.norm_mul]
    rw [(eis_mem_set.mp hJmem).1, (eis_mem_set.mp hmem).1] at hn
    exact mul_left_cancel₀ hp0 (by linarith)
  have hisu : IsUnit u := (norm_eq_one_iff_isUnit u).mp hunorm
  have hassoc : Associated (-jacobi3 p ζ) ⟨A, C⟩ :=
    ⟨hisu.unit⁻¹, by
      apply mul_right_cancel₀ (Units.ne_zero hisu.unit)
      rw [mul_assoc, Units.inv_mul, mul_one, IsUnit.unit_spec, ← hu]⟩
  exact eis_eq_of_associated hassoc
    (eis_mem_set.mp hJmem).2.1 (eis_mem_set.mp hJmem).2.2
    (eis_mem_set.mp hmem).2.1 (eis_mem_set.mp hmem).2.2

/- ### 4. Cubic Gauss Sum & Frobenius in Characteristic `q ≠ 3` -/

section Gauss
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {K : Type*} [Field K] [CharP K q]

lemma eis_natCast_ne_zero (hpq : p ≠ q) : ((p : ℕ) : K) ≠ 0 := by
  intro h
  rw [CharP.cast_eq_zero_iff K q p] at h
  exact hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)).mp h).symm

lemma eis_isUnit_natCast (hpq : p ≠ q) : IsUnit ((q : ℕ) : ZMod p) := by
  rw [ZMod.isUnit_prime_iff_not_dvd (Fact.out : q.Prime)]
  intro h
  exact hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)).mp h).symm

/-- Cube of a cubic Gauss sum: `gaussSum χ ψ ^ 3 = p * jacobiSum χ χ`. -/
theorem eis_gaussSum_pow_three (χ : MulChar (ZMod p) K) (hχ3 : χ ^ 3 = 1) (hχ2 : χ ^ 2 ≠ 1)
    (ψ : AddChar (ZMod p) K) (hψ : ψ.IsPrimitive) :
    gaussSum χ ψ ^ 3 = (p : K) * jacobiSum χ χ := by
  have hχ1 : χ ≠ 1 := by
    intro h; apply hχ2; rw [h, one_pow]
  have hχinv : χ ^ 2 = χ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ]
    exact hχ3
  have h1 := jacobiSum_mul_nontrivial (χ := χ) (φ := χ) (by rwa [← pow_two]) ψ
  rw [← pow_two, hχinv] at h1
  have hneg1 : χ (-1) = 1 := by
    have e : (-1 : ZMod p) = (-1) ^ 3 := by ring
    rw [e, map_pow, ← MulChar.pow_apply' _ (by norm_num), hχ3]
    exact MulChar.one_apply (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero))
  have hprod := gaussSum_mul_gaussSum_eq_card hχ1 hψ
  rw [ZMod.card] at hprod
  have hinv := mul_gaussSum_inv_eq_gaussSum χ⁻¹ ψ
  have hneg_inv : χ⁻¹ (-1) = 1 := by rw [MulChar.inv_apply', inv_neg_one, hneg1]
  rw [hneg_inv, one_mul] at hinv
  linear_combination -(gaussSum χ ψ * h1) + jacobiSum χ χ * hprod -
    jacobiSum χ χ * gaussSum χ ψ * hinv

theorem eis_gaussSum_frob (hpq : p ≠ q) (χ : MulChar (ZMod p) K) (ψ : AddChar (ZMod p) K) :
    (χ ^ q) ((q : ℕ) : ZMod p) * gaussSum χ ψ ^ q = gaussSum (χ ^ q) ψ := by
  have hu := eis_isUnit_natCast (p := p) (q := q) hpq
  rw [gaussSum_frob, AddChar.pow_mulShift]
  have h := gaussSum_mulShift (χ ^ q) ψ hu.unit
  rw [hu.unit_spec] at h
  exact h

theorem eis_gauss_one (hpq : p ≠ q) (hq : q % 3 = 1) (χ : MulChar (ZMod p) K)
    (hχ3 : χ ^ 3 = 1) (hχ2 : χ ^ 2 ≠ 1) (ψ : AddChar (ZMod p) K) (hψ : ψ.IsPrimitive) :
    χ ((q : ℕ) : ZMod p) * (-(p : K) * (-jacobiSum χ χ)) ^ ((q - 1) / 3) = 1 := by
  have hχ1 : χ ≠ 1 := fun h ↦ hχ2 (by rw [h, one_pow])
  have hχq : χ ^ q = χ := by
    have e : q = 3 * (q / 3) + 1 := by omega
    calc χ ^ q = χ ^ (3 * (q / 3) + 1) := by rw [← e]
      _ = χ := by rw [pow_succ, pow_mul, hχ3, one_pow, one_mul]
  have hfrob := eis_gaussSum_frob hpq χ ψ
  rw [hχq] at hfrob
  have hg0 : gaussSum χ ψ ≠ 0 := gaussSum_ne_zero_of_nontrivial (by
    rw [ZMod.card]; exact eis_natCast_ne_zero hpq) hχ1 hψ
  have heq : -(p : K) * (-jacobiSum χ χ) = (p : K) * jacobiSum χ χ := by ring
  rw [heq, ← eis_gaussSum_pow_three χ hχ3 hχ2 ψ hψ, ← pow_mul]
  have e : 3 * ((q - 1) / 3) = q - 1 := by omega
  rw [e]
  apply mul_right_cancel₀ hg0
  have e2 : gaussSum χ ψ ^ q = gaussSum χ ψ ^ (q - 1) * gaussSum χ ψ := by
    rw [← pow_succ]; congr 1; omega
  rw [e2] at hfrob
  linear_combination hfrob

theorem eis_gauss_two (hpq : p ≠ q) (hq : q % 3 = 2) (χ : MulChar (ZMod p) K)
    (hχ3 : χ ^ 3 = 1) (hχ2 : χ ^ 2 ≠ 1) (ψ : AddChar (ZMod p) K) (hψ : ψ.IsPrimitive) :
    ((p : K) * jacobiSum χ χ) ^ ((q + 1) / 3) = χ ((q : ℕ) : ZMod p) * (p : K) := by
  have hχ1 : χ ≠ 1 := fun h ↦ hχ2 (by rw [h, one_pow])
  have hχinv : χ ^ 2 = χ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left; rw [← pow_succ]; exact hχ3
  have hχq : χ ^ q = χ⁻¹ := by
    have e : q = 3 * (q / 3) + 2 := by omega
    calc χ ^ q = χ ^ (3 * (q / 3) + 2) := by rw [← e]
      _ = χ⁻¹ := by rw [pow_add, pow_mul, hχ3, one_pow, one_mul, hχinv]
  have hfrob := eis_gaussSum_frob hpq χ ψ
  rw [hχq] at hfrob
  have hneg1 : χ (-1) = 1 := by
    have e : (-1 : ZMod p) = (-1) ^ 3 := by ring
    rw [e, map_pow, ← MulChar.pow_apply' _ (by norm_num), hχ3]
    exact MulChar.one_apply (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero))
  have hprod := gaussSum_mul_gaussSum_eq_card hχ1 hψ
  rw [ZMod.card] at hprod
  have hinv := mul_gaussSum_inv_eq_gaussSum χ⁻¹ ψ
  have hneg_inv : χ⁻¹ (-1) = 1 := by rw [MulChar.inv_apply', inv_neg_one, hneg1]
  rw [hneg_inv, one_mul] at hinv
  have hq0 : ((q : ℕ) : ZMod p) ≠ 0 := (eis_isUnit_natCast (p := p) (q := q) hpq).ne_zero
  have hab : χ ((q : ℕ) : ZMod p) * χ⁻¹ ((q : ℕ) : ZMod p) = 1 := by
    rw [MulChar.inv_apply', ← map_mul, mul_inv_cancel₀ hq0, MulChar.map_one]
  rw [← eis_gaussSum_pow_three χ hχ3 hχ2 ψ hψ, ← pow_mul]
  have e : 3 * ((q + 1) / 3) = q + 1 := by omega
  rw [e, pow_succ]
  linear_combination -(gaussSum χ ψ ^ q * gaussSum χ ψ) * hab +
    χ ((q : ℕ) : ZMod p) * gaussSum χ ψ * hfrob -
    χ ((q : ℕ) : ZMod p) * gaussSum χ ψ * hinv + χ ((q : ℕ) : ZMod p) * hprod

end Gauss

/- ### 5. Cubic Residue Symbol `eisLam` / `eisEpsQ` Modulo Primes `q ≠ 3` -/

def eisLam (q : ℕ) {K : Type*} [CommRing K] (W : K) (hW : W ^ 2 + W + 1 = 0)
    (α : EisensteinInt) : K :=
  if q % 3 = 1 then (eisHom W hW α.conj ^ 2 * eisHom W hW α) ^ ((q - 1) / 3)
  else eisHom W hW α ^ ((q - 1) * ((q + 1) / 3))

lemma eis_mod_three {q : ℕ} (hq : q.Prime) (hq3 : q ≠ 3) : q % 3 = 1 ∨ q % 3 = 2 := by
  rcases (by omega : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2) with h0 | h1 | h2
  · exact absurd ((hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left
      (by decide)).symm hq3
  · exact Or.inl h1
  · exact Or.inr h2

lemma eis_exp_two {q : ℕ} (hq : q % 3 = 2) :
    (q - 1) * ((q + 1) / 3) * 3 + 1 = q * q := by
  obtain ⟨k, rfl⟩ : ∃ k, q = 3 * k + 2 := ⟨q / 3, by omega⟩
  have e1 : 3 * k + 2 - 1 = 3 * k + 1 := by omega
  have e2 : (3 * k + 2 + 1) / 3 = k + 1 := by omega
  rw [e1, e2]
  ring

lemma eis_W_pow_one {q : ℕ} {K : Type*} [CommRing K] (W : K) (hW : W ^ 2 + W + 1 = 0)
    (hq : q % 3 = 1) : W ^ q = W := by
  have e : q = 3 * (q / 3) + 1 := by omega
  calc W ^ q = W ^ (3 * (q / 3) + 1) := by rw [← e]
    _ = W := by rw [pow_succ, pow_mul, eis_W_pow_three hW, one_pow, one_mul]

lemma eis_W_pow_two {q : ℕ} {K : Type*} [CommRing K] (W : K) (hW : W ^ 2 + W + 1 = 0)
    (hq : q % 3 = 2) : W ^ q = -1 - W := by
  have e : q = 3 * (q / 3) + 2 := by omega
  calc W ^ q = W ^ (3 * (q / 3) + 2) := by rw [← e]
    _ = W ^ 2 := by rw [pow_add, pow_mul, eis_W_pow_three hW, one_pow, one_mul]
    _ = -1 - W := by linear_combination hW

lemma eisLam_one {q : ℕ} {K : Type*} [CommRing K] (W : K) (hW : W ^ 2 + W + 1 = 0) :
    eisLam q W hW 1 = 1 := by
  unfold eisLam
  split_ifs <;> simp

lemma eisLam_mul {q : ℕ} {K : Type*} [CommRing K] (W : K) (hW : W ^ 2 + W + 1 = 0)
    (α β : EisensteinInt) :
    eisLam q W hW (α * β) = eisLam q W hW α * eisLam q W hW β := by
  unfold eisLam
  split_ifs
  · rw [conj_mul, map_mul, map_mul]; ring
  · rw [map_mul]; ring

lemma eisLam_congr {q : ℕ} {K : Type*} [CommRing K] (W : K) (hW : W ^ 2 + W + 1 = 0)
    {α β : EisensteinInt}
    (h1 : eisHom W hW α = eisHom W hW β)
    (h2 : eisHom W hW α.conj = eisHom W hW β.conj) :
    eisLam q W hW α = eisLam q W hW β := by
  unfold eisLam
  rw [h1, h2]

section QSide
variable {q : ℕ} [Fact q.Prime] {K : Type*} [Field K] [CharP K q] (W : K) (hW : W ^ 2 + W + 1 = 0)

lemma eis_three_ne_zero (hq3 : q ≠ 3) : (3 : K) ≠ 0 := by
  intro h
  have h' : ((3 : ℕ) : K) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff K q 3] at h'
  exact hq3 ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) Nat.prime_three).mp h')

lemma eis_intCast_pow (n : ℤ) : ((n : ℤ) : K) ^ q = n := by
  have h := map_intCast (frobenius K q) n
  rwa [frobenius_def] at h

lemma eis_intCast_pow_sub_one {n : ℤ} (hn : ¬ (q : ℤ) ∣ n) : ((n : ℤ) : K) ^ (q - 1) = 1 := by
  have h0 : ((n : ℤ) : K) ≠ 0 := fun h ↦ hn ((CharP.intCast_eq_zero_iff K q n).mp h)
  have hq1 : 1 ≤ q := (Fact.out : q.Prime).pos
  apply mul_right_cancel₀ h0
  rw [one_mul, ← pow_succ, Nat.sub_add_cancel hq1]
  exact eis_intCast_pow n

lemma eisHom_pow (z : EisensteinInt) :
    eisHom W hW z ^ q = (z.a : K) + (z.b : K) * W ^ q := by
  rw [eisHom_apply, add_pow_char, mul_pow, eis_intCast_pow, eis_intCast_pow]

lemma eisHom_pow_one (hq : q % 3 = 1) (z : EisensteinInt) :
    eisHom W hW z ^ q = eisHom W hW z := by
  rw [eisHom_pow, eis_W_pow_one W hW hq, eisHom_apply]

lemma eisHom_pow_two (hq : q % 3 = 2) (z : EisensteinInt) :
    eisHom W hW z ^ q = eisHom W hW z.conj := by
  rw [eisHom_pow, eis_W_pow_two W hW hq, eisHom_conj]
  ring

lemma eisHom_pow_sub_one (hq : q % 3 = 1) {z : EisensteinInt} (hz : eisHom W hW z ≠ 0) :
    eisHom W hW z ^ (q - 1) = 1 := by
  have hq1 : 1 ≤ q := (Fact.out : q.Prime).pos
  apply mul_right_cancel₀ hz
  rw [one_mul, ← pow_succ, Nat.sub_add_cancel hq1]
  exact eisHom_pow_one W hW hq z

lemma eisHom_pow_sq_sub_one (hq : q % 3 = 2) {z : EisensteinInt} (hz : eisHom W hW z ≠ 0) :
    eisHom W hW z ^ ((q - 1) * ((q + 1) / 3) * 3) = 1 := by
  apply mul_right_cancel₀ hz
  rw [one_mul, ← pow_succ, eis_exp_two hq, pow_mul, eisHom_pow_two W hW hq,
    eisHom_pow_two W hW hq, conj_conj]

omit [Fact q.Prime] in
lemma eisLam_periodic (u v k : ℤ) :
    eisLam q W hW ⟨u + q * k, v⟩ = eisLam q W hW ⟨u, v⟩ ∧
      eisLam q W hW ⟨u, v + q * k⟩ = eisLam q W hW ⟨u, v⟩ := by
  have hq0 : ((q : ℕ) : K) = 0 := CharP.cast_eq_zero K q
  constructor
  · apply eisLam_congr W hW
    · rw [eisHom_apply, eisHom_apply]; push_cast; rw [hq0]; ring
    · rw [eisHom_conj, eisHom_conj]; push_cast; rw [hq0]; ring
  · apply eisLam_congr W hW
    · rw [eisHom_apply, eisHom_apply]; push_cast; rw [hq0]; ring
    · rw [eisHom_conj, eisHom_conj]; push_cast; rw [hq0]; ring

lemma eisLam_intCast (hq3 : q ≠ 3) {n : ℤ} (hn : ¬ (q : ℤ) ∣ n) :
    eisLam q W hW (n : EisensteinInt) = 1 := by
  unfold eisLam
  rw [conj_intCast, eisHom_intCast]
  rcases eis_mod_three (Fact.out : q.Prime) hq3 with hq | hq
  · rw [if_pos hq, ← pow_succ, ← pow_mul]
    have e : (2 + 1) * ((q - 1) / 3) = q - 1 := by omega
    rw [e]
    exact eis_intCast_pow_sub_one hn
  · rw [if_neg (by omega), pow_mul, eis_intCast_pow_sub_one hn, one_pow]

lemma eisLam_root (hq3 : q ≠ 3) (α : EisensteinInt) :
    eisLam q W hW α = 0 ∨ eisLam q W hW α ^ 3 = 1 := by
  have hq2 := (Fact.out : q.Prime).two_le
  unfold eisLam
  rcases eis_mod_three (Fact.out : q.Prime) hq3 with hq | hq
  · rw [if_pos hq]
    have hm : (q - 1) / 3 ≠ 0 := by omega
    by_cases hT : eisHom W hW α = 0
    · left; rw [hT, mul_zero, zero_pow hm]
    by_cases hT' : eisHom W hW α.conj = 0
    · left; rw [hT', zero_pow (by norm_num), zero_mul, zero_pow hm]
    right
    rw [← pow_mul]
    have e : (q - 1) / 3 * 3 = q - 1 := by omega
    rw [e, mul_pow, ← pow_mul, mul_comm 2 (q - 1), pow_mul,
      eisHom_pow_sub_one W hW hq hT', eisHom_pow_sub_one W hW hq hT, one_pow, one_mul]
  · rw [if_neg (by omega)]
    have hm : (q - 1) * ((q + 1) / 3) ≠ 0 :=
      (Nat.mul_pos (by omega) (by omega)).ne'
    by_cases hT : eisHom W hW α = 0
    · left; rw [hT, zero_pow hm]
    right
    rw [← pow_mul]
    exact eisHom_pow_sq_sub_one W hW hq hT

lemma eisLam_conj_mul (hq3 : q ≠ 3) {α : EisensteinInt} (hα : ¬ (q : ℤ) ∣ α.norm) :
    eisLam q W hW α.conj * eisLam q W hW α = 1 := by
  have hN := eisHom_mul_conj W hW α
  unfold eisLam
  rw [conj_conj]
  rcases eis_mod_three (Fact.out : q.Prime) hq3 with hq | hq
  · simp only [if_pos hq]
    rw [← mul_pow]
    have e1 : eisHom W hW α ^ 2 * eisHom W hW α.conj *
        (eisHom W hW α.conj ^ 2 * eisHom W hW α) =
        (eisHom W hW α * eisHom W hW α.conj) ^ 3 := by ring
    rw [e1, hN, ← pow_mul]
    have e : 3 * ((q - 1) / 3) = q - 1 := by omega
    rw [e]
    exact eis_intCast_pow_sub_one hα
  · simp only [if_neg (by omega : ¬ q % 3 = 1)]
    rw [← mul_pow, mul_comm (eisHom W hW α.conj), hN, pow_mul, eis_intCast_pow_sub_one hα,
      one_pow]

lemma eisLam_eq_zero (hq3 : q ≠ 3) {α : EisensteinInt} (hα : (q : ℤ) ∣ α.norm) :
    eisLam q W hW α = 0 := by
  have hq2 := (Fact.out : q.Prime).two_le
  have hN := eisHom_mul_conj W hW α
  rw [(CharP.intCast_eq_zero_iff K q α.norm).mpr hα] at hN
  unfold eisLam
  rcases eis_mod_three (Fact.out : q.Prime) hq3 with hq | hq
  · rw [if_pos hq]
    have hm : (q - 1) / 3 ≠ 0 := by omega
    have e : eisHom W hW α.conj ^ 2 * eisHom W hW α =
        eisHom W hW α.conj * (eisHom W hW α * eisHom W hW α.conj) := by ring
    rw [e, hN, mul_zero, zero_pow hm]
  · rw [if_neg (by omega)]
    have hm : (q - 1) * ((q + 1) / 3) ≠ 0 := (Nat.mul_pos (by omega) (by omega)).ne'
    have hT : eisHom W hW α = 0 := by
      rcases mul_eq_zero.mp hN with h | h
      · exact h
      · have h2 := eisHom_pow_two W hW hq α.conj
        rw [conj_conj, h, zero_pow (by omega)] at h2
        exact h2.symm
    rw [hT, zero_pow hm]

end QSide

/- ### 6. Cubic Reciprocity Law for Primes `q ≠ 3` (`eisEpsQ`, `eisCubGood_prime`) -/

lemma eis_neg_pow_one {q : ℕ} [Fact q.Prime] {K : Type*} [CommRing K] (hq : q % 3 = 1)
    (x : K) : (-x) ^ ((q - 1) / 3) = x ^ ((q - 1) / 3) := by
  have hprime : q.Prime := Fact.out
  have hodd : q % 2 = 1 := hprime.eq_two_or_odd.resolve_left (by omega)
  have heven : Even ((q - 1) / 3) := ⟨(q - 1) / 6, by omega⟩
  exact heven.neg_pow x

lemma eis_neg_pow_two {q : ℕ} [Fact q.Prime] {K : Type*} [CommRing K] [CharP K q]
    (hq : q % 3 = 2) (x : K) : (-x) ^ ((q + 1) / 3) = x ^ ((q + 1) / 3) := by
  have hprime : q.Prime := Fact.out
  rcases hprime.eq_two_or_odd with rfl | hodd
  · have h20 : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
    have hneg : -x = x := by linear_combination -x * h20
    rw [hneg]
  · have heven : Even ((q + 1) / 3) := ⟨(q + 1) / 6, by omega⟩
    exact heven.neg_pow x

theorem eis_recip_K (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : p % 3 = 1) (hq3 : q ≠ 3)
    (hpq : p ≠ q) {A C : ℤ} (hmem : (⟨A, C⟩ : EisensteinInt) ∈ eisSet p)
    (ζ : ZMod p) (hζ1 : ζ ≠ 1) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hACζ : (A : ZMod p) + (C : ZMod p) * ζ = 0)
    {K : Type*} [Field K] [CharP K q] (W : K) (hW : W ^ 2 + W + 1 = 0)
    (ψ : AddChar (ZMod p) K) (hψ : ψ.IsPrimitive) :
    eisHom W hW (chi3F p ζ ((q : ℕ) : ZMod p)) = eisLam q W hW ⟨A, C⟩ := by
  have h3K : (3 : K) ≠ 0 := eis_three_ne_zero hq3
  let χK : MulChar (ZMod p) K := (eisChi p hp ζ hζ1 hζ).ringHomComp (eisHom W hW)
  have hχ3 : χK ^ 3 = 1 := by
    dsimp [χK]
    rw [MulChar.ringHomComp_pow, eisChi_pow_three p hp ζ hζ1 hζ, MulChar.ringHomComp_one]
  have hχ2 : χK ^ 2 ≠ 1 := by
    intro h
    obtain ⟨u, hu⟩ := chi3F_zeta hp hζ1 hζ
    have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, chi3F_zero] at hu; exact absurd hu (by decide)
    have h1 : (χK ^ 2) u = 1 := by
      rw [h]; exact MulChar.one_apply (isUnit_iff_ne_zero.mpr hu0)
    rw [MulChar.pow_apply' _ two_ne_zero] at h1
    dsimp [χK] at h1
    rw [MulChar.ringHomComp_apply] at h1
    change (eisHom W hW (chi3F p ζ u)) ^ 2 = 1 at h1
    rw [hu, eisHom_apply] at h1
    simp only [Int.cast_zero, Int.cast_one, one_mul, zero_add] at h1
    exact eis_W_sq_ne_one hW h3K h1
  have hJ : jacobiSum χK χK = -eisHom W hW ⟨A, C⟩ := by
    dsimp [χK]
    rw [jacobiSum_ringHomComp, jacobiSum_eisChi_eq p hp ζ hζ1 hζ,
      ← neg_jacobi3_eq_of_mem_eisSet p hp hmem hζ1 hζ hACζ, map_neg, neg_neg]
  have hpK : (p : K) = eisHom W hW ⟨A, C⟩ * eisHom W hW (⟨A, C⟩ : EisensteinInt).conj := by
    rw [eisHom_mul_conj, (eis_mem_set.mp hmem).1, Int.cast_natCast]
  have hp0K : (p : K) ≠ 0 := eis_natCast_ne_zero hpq
  have hpq_ndvd : ¬ (q : ℤ) ∣ (p : ℤ) := by
    intro hd
    exact hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)).mp
      (Int.natCast_dvd_natCast.mp hd)).symm
  rcases eis_mod_three (Fact.out : q.Prime) hq3 with hq | hq
  · have hg := eis_gauss_one hpq hq χK hχ3 hχ2 ψ hψ
    rw [hJ, neg_neg] at hg
    have hsign : (-(p : K) * eisHom W hW ⟨A, C⟩) ^ ((q - 1) / 3) =
        (eisHom W hW ⟨A, C⟩ ^ 2 * eisHom W hW (⟨A, C⟩ : EisensteinInt).conj) ^ ((q - 1) / 3) := by
      have e1 : -(p : K) * eisHom W hW ⟨A, C⟩ = -((p : K) * eisHom W hW ⟨A, C⟩) := by ring
      rw [e1, eis_neg_pow_one hq, hpK]
      congr 1; ring
    rw [hsign] at hg
    have hprod : (eisHom W hW (⟨A, C⟩ : EisensteinInt).conj ^ 2 * eisHom W hW ⟨A, C⟩) ^
          ((q - 1) / 3) *
        (eisHom W hW ⟨A, C⟩ ^ 2 * eisHom W hW (⟨A, C⟩ : EisensteinInt).conj) ^ ((q - 1) / 3) =
        1 := by
      rw [← mul_pow]
      have e : eisHom W hW (⟨A, C⟩ : EisensteinInt).conj ^ 2 * eisHom W hW ⟨A, C⟩ *
          (eisHom W hW ⟨A, C⟩ ^ 2 * eisHom W hW (⟨A, C⟩ : EisensteinInt).conj) =
          (eisHom W hW ⟨A, C⟩ * eisHom W hW (⟨A, C⟩ : EisensteinInt).conj) ^ 3 := by ring
      rw [e, ← hpK, ← pow_mul]
      have e2 : 3 * ((q - 1) / 3) = q - 1 := by omega
      rw [e2]
      exact_mod_cast eis_intCast_pow_sub_one (K := K) hpq_ndvd
    have hX0 : (eisHom W hW ⟨A, C⟩ ^ 2 * eisHom W hW (⟨A, C⟩ : EisensteinInt).conj) ^
        ((q - 1) / 3) ≠ 0 := right_ne_zero_of_mul_eq_one hg
    unfold eisLam
    rw [if_pos hq]
    apply mul_right_cancel₀ hX0
    exact hg.trans hprod.symm
  · have hg := eis_gauss_two hpq hq χK hχ3 hχ2 ψ hψ
    rw [hJ] at hg
    have hsign : ((p : K) * -eisHom W hW ⟨A, C⟩) ^ ((q + 1) / 3) =
        ((p : K) * eisHom W hW ⟨A, C⟩) ^ ((q + 1) / 3) := by
      have e1 : (p : K) * -eisHom W hW ⟨A, C⟩ = -((p : K) * eisHom W hW ⟨A, C⟩) := by ring
      rw [e1, eis_neg_pow_two hq]
    rw [hsign, hpK] at hg
    have hTq := eisHom_pow_two W hW hq ⟨A, C⟩
    rw [← hTq] at hg
    have hT0 : eisHom W hW ⟨A, C⟩ ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hpK
      exact hp0K hpK
    have eL : (eisHom W hW ⟨A, C⟩ * eisHom W hW ⟨A, C⟩ ^ q * eisHom W hW ⟨A, C⟩) ^
          ((q + 1) / 3) =
        eisHom W hW ⟨A, C⟩ ^ ((q - 1) * ((q + 1) / 3)) * eisHom W hW ⟨A, C⟩ ^ (q + 1) := by
      have e1 : eisHom W hW ⟨A, C⟩ * eisHom W hW ⟨A, C⟩ ^ q * eisHom W hW ⟨A, C⟩ =
          eisHom W hW ⟨A, C⟩ ^ (q + 2) := by
        calc eisHom W hW ⟨A, C⟩ * eisHom W hW ⟨A, C⟩ ^ q * eisHom W hW ⟨A, C⟩
            = eisHom W hW ⟨A, C⟩ ^ q * eisHom W hW ⟨A, C⟩ ^ 2 := by ring
          _ = eisHom W hW ⟨A, C⟩ ^ (q + 2) := (pow_add _ q 2).symm
      rw [e1, ← pow_mul, ← pow_add]
      congr 1
      have hq1 : 1 ≤ q := (Fact.out : q.Prime).pos
      have hm : 3 * ((q + 1) / 3) = q + 1 := by omega
      have e2 : q + 2 = (q - 1) + 3 := by omega
      rw [e2, add_mul, hm]
    have eR : eisHom W hW ⟨A, C⟩ * eisHom W hW ⟨A, C⟩ ^ q =
        eisHom W hW ⟨A, C⟩ ^ (q + 1) := by
      rw [mul_comm, ← pow_succ]
    rw [eL, eR] at hg
    unfold eisLam
    rw [if_neg (by omega)]
    apply mul_right_cancel₀ (pow_ne_zero (q + 1) hT0)
    exact hg.symm

lemma eis_exists_W (q : ℕ) [Fact q.Prime] :
    ∃ W : AlgebraicClosure (ZMod q), W ^ 2 + W + 1 = 0 := by
  let P : (AlgebraicClosure (ZMod q))[X] := X ^ 2 + X + 1
  have hdeg2 : P.degree = 2 := by
    dsimp [P]
    compute_degree!
  obtain ⟨W, hW⟩ := IsAlgClosed.exists_root P (by rw [hdeg2]; decide)
  exact ⟨W, by simpa [P, Polynomial.IsRoot] using hW⟩

noncomputable def eisW (q : ℕ) [Fact q.Prime] : AlgebraicClosure (ZMod q) :=
  Classical.choose (eis_exists_W q)

lemma eisW_spec (q : ℕ) [Fact q.Prime] : eisW q ^ 2 + eisW q + 1 = 0 :=
  Classical.choose_spec (eis_exists_W q)

lemma eis_exists_primitiveChar (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) :
    ∃ ψ : AddChar (ZMod p) (AlgebraicClosure (ZMod q)), ψ.IsPrimitive := by
  have : NeZero ((p : ℕ) : ZMod q) := ⟨by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)).mp h0).symm⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure (ZMod q)) p
  exact ⟨_, AddChar.zmodChar_primitive_of_primitive_root p hζ⟩

noncomputable def eisEpsQ (q : ℕ) [Fact q.Prime] (α : EisensteinInt) : EisensteinInt :=
  eisLift (eisW q) (eisLam q (eisW q) (eisW_spec q) α)

theorem eisEpsQ_eq (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : p % 3 = 1) (hq3 : q ≠ 3)
    (hpq : p ≠ q) {A C : ℤ} (hmem : (⟨A, C⟩ : EisensteinInt) ∈ eisSet p)
    (ζ : ZMod p) (hζ1 : ζ ≠ 1) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hACζ : (A : ZMod p) + (C : ZMod p) * ζ = 0) :
    eisEpsQ q ⟨A, C⟩ = chi3F p ζ ((q : ℕ) : ZMod p) := by
  have hW := eisW_spec q
  have h3 := eis_three_ne_zero (K := AlgebraicClosure (ZMod q)) hq3
  obtain ⟨ψ, hψ⟩ := eis_exists_primitiveChar p q hpq
  have hrec := eis_recip_K p q hp hq3 hpq hmem ζ hζ1 hζ hACζ (eisW q) hW ψ hψ
  unfold eisEpsQ
  rw [← hrec]
  exact eisLift_hom hW h3 (chi3F_cases p ζ _)

/-- Structure of a cubic Hecke character attached to `D : ℤ` on primary Eisenstein integers. -/
structure eisCubGood (D : ℤ) (ε : EisensteinInt → EisensteinInt) : Prop where
  one : ε 1 = 1
  mul : ∀ α β : EisensteinInt, α.a % 3 = 1 → α.b % 3 = 0 → β.a % 3 = 1 → β.b % 3 = 0 →
    ε (α * β) = ε α * ε β
  conj : ∀ α : EisensteinInt, α.a % 3 = 1 → α.b % 3 = 0 → ε α.conj = (ε α).conj
  inert : ∀ p : ℕ, p.Prime → p % 3 = 2 →
    ((p : ℤ) ∣ D → ε (-(p : EisensteinInt)) = 0) ∧
    (¬ (p : ℤ) ∣ D → ε (-(p : EisensteinInt)) = 1)
  split : ∀ p : ℕ, [Fact p.Prime] → p % 3 = 1 → ∀ A C : ℤ,
    (⟨A, C⟩ : EisensteinInt) ∈ eisSet p →
    ∀ ζ : ZMod p, ζ ≠ 1 → ζ ^ 2 + ζ + 1 = 0 → (A : ZMod p) + (C : ZMod p) * ζ = 0 →
    ((p : ℤ) ∣ D → ε ⟨A, C⟩ = 0) ∧
    (¬ (p : ℤ) ∣ D → ε ⟨A, C⟩ = chi3F p ζ (D : ZMod p))

lemma eis_not_dvd_one {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ 1 := by
  intro h
  exact hp.one_lt.ne' (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (by exact_mod_cast h)))

theorem eisCubGood_one : eisCubGood 1 (fun _ ↦ 1) := by
  refine ⟨rfl, fun _ _ _ _ _ _ ↦ (one_mul 1).symm, fun _ _ _ ↦ conj_one.symm,
    fun p hp _ ↦ ⟨fun h ↦ absurd h (eis_not_dvd_one hp), fun _ ↦ rfl⟩,
    fun p _ _ A C _ ζ _ _ _ ↦ ⟨fun h ↦ absurd h (eis_not_dvd_one (Fact.out : p.Prime)),
      fun _ ↦ ?_⟩⟩
  rw [Int.cast_one, chi3F_one]

theorem eisCubGood_neg_one : eisCubGood (-1) (fun _ ↦ 1) := by
  refine ⟨rfl, fun _ _ _ _ _ _ ↦ (one_mul 1).symm, fun _ _ _ ↦ conj_one.symm,
    fun p hp _ ↦ ⟨fun h ↦ absurd (dvd_neg.mp h) (eis_not_dvd_one hp), fun _ ↦ rfl⟩,
    fun p _ hp1 A C _ ζ _ _ _ ↦ ⟨fun h ↦ absurd (dvd_neg.mp h)
      (eis_not_dvd_one (Fact.out : p.Prime)), fun _ ↦ ?_⟩⟩
  rw [Int.cast_neg, Int.cast_one, eisChi_neg_one p hp1 ζ]

theorem eisCubGood_mul {D₁ D₂ : ℤ} {ε₁ ε₂ : EisensteinInt → EisensteinInt}
    (h₁ : eisCubGood D₁ ε₁) (h₂ : eisCubGood D₂ ε₂) :
    eisCubGood (D₁ * D₂) (fun α ↦ ε₁ α * ε₂ α) := by
  refine ⟨by show ε₁ 1 * ε₂ 1 = 1; rw [h₁.one, h₂.one, one_mul],
    fun α β ha hb hc hd ↦ by
      show ε₁ (α * β) * ε₂ (α * β) = ε₁ α * ε₂ α * (ε₁ β * ε₂ β)
      rw [h₁.mul α β ha hb hc hd, h₂.mul α β ha hb hc hd]; ring,
    fun α ha hb ↦ by
      show ε₁ α.conj * ε₂ α.conj = (ε₁ α * ε₂ α).conj
      rw [h₁.conj α ha hb, h₂.conj α ha hb, conj_mul],
    fun p hp h2 ↦ ?_,
    fun p _ h1 A C hmem ζ hζ1 hζ hACζ ↦ ?_⟩
  · have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    refine ⟨fun hdvd ↦ ?_, fun hdvd ↦ ?_⟩
    · show ε₁ _ * ε₂ _ = 0
      rcases hpZ.dvd_or_dvd hdvd with hd | hd
      · rw [(h₁.inert p hp h2).1 hd, zero_mul]
      · rw [(h₂.inert p hp h2).1 hd, mul_zero]
    · show ε₁ _ * ε₂ _ = 1
      rw [(h₁.inert p hp h2).2 (fun hd ↦ hdvd (Dvd.dvd.mul_right hd D₂)),
        (h₂.inert p hp h2).2 (fun hd ↦ hdvd (Dvd.dvd.mul_left hd D₁)), one_mul]
  · have hp : p.Prime := Fact.out
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    refine ⟨fun hdvd ↦ ?_, fun hdvd ↦ ?_⟩
    · show ε₁ _ * ε₂ _ = 0
      rcases hpZ.dvd_or_dvd hdvd with hd | hd
      · rw [(h₁.split p h1 A C hmem ζ hζ1 hζ hACζ).1 hd, zero_mul]
      · rw [(h₂.split p h1 A C hmem ζ hζ1 hζ hACζ).1 hd, mul_zero]
    · show ε₁ _ * ε₂ _ = _
      rw [(h₁.split p h1 A C hmem ζ hζ1 hζ hACζ).2 (fun hd ↦ hdvd (Dvd.dvd.mul_right hd D₂)),
        (h₂.split p h1 A C hmem ζ hζ1 hζ hACζ).2 (fun hd ↦ hdvd (Dvd.dvd.mul_left hd D₁)),
        Int.cast_mul, chi3F_mul h1 hζ1 hζ]

theorem eisCubGood_prime (q : ℕ) [Fact q.Prime] (hq3 : q ≠ 3) :
    eisCubGood (q : ℤ) (eisEpsQ q) := by
  have hq : q.Prime := Fact.out
  have hW := eisW_spec q
  have h3 := eis_three_ne_zero (K := AlgebraicClosure (ZMod q)) hq3
  have hdvd : ∀ p : ℕ, p.Prime → ((p : ℤ) ∣ (q : ℤ) ↔ p = q) := fun p hp ↦ by
    rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq hp hq]
  have hndvd : ∀ p : ℕ, p.Prime → p ≠ q → ¬ (q : ℤ) ∣ (p : ℤ) := fun p hp hpq h ↦
    hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (Int.natCast_dvd_natCast.mp h)).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold eisEpsQ; rw [eisLam_one, eisLift_one]
  · intro α β _ _ _ _
    unfold eisEpsQ
    rw [eisLam_mul]
    exact eisLift_mul hW h3 (eisIsRoot_of hW (eisLam_root _ hW hq3 α))
      (eisIsRoot_of hW (eisLam_root _ hW hq3 β))
  · intro α _ _
    unfold eisEpsQ
    by_cases hα : (q : ℤ) ∣ α.norm
    · rw [eisLam_eq_zero _ hW hq3 hα,
        eisLam_eq_zero _ hW hq3 (α := α.conj) (by rwa [norm_conj]),
        eisLift_zero hW, conj_zero]
    · have h1 := eisLam_conj_mul _ hW hq3 hα
      have ha : eisLam q (eisW q) hW α ^ 3 = 1 :=
        (eisLam_root _ hW hq3 α).resolve_left (fun h0 ↦ by
          rw [h0, mul_zero] at h1; exact zero_ne_one h1)
      have hb : eisLam q (eisW q) hW α.conj ^ 3 = 1 :=
        (eisLam_root _ hW hq3 α.conj).resolve_left (fun h0 ↦ by
          rw [h0, zero_mul] at h1; exact zero_ne_one h1)
      exact eisLift_conj_of_mul_eq_one hW h3 hb ha h1
  · intro p hp _
    constructor
    · intro hd
      have hpq : p = q := (hdvd p hp).mp hd
      unfold eisEpsQ
      rw [eisLam_eq_zero _ hW hq3 (α := -(p : EisensteinInt)) (by
        rw [norm_neg, norm_natCast, hpq]; exact ⟨q, rfl⟩), eisLift_zero hW]
    · intro hd
      have hpq : p ≠ q := fun h ↦ hd ((hdvd p hp).mpr h)
      have e : -(p : EisensteinInt) = ((-(p : ℤ) : ℤ) : EisensteinInt) := by refine EisensteinInt.ext ?_ ?_ <;> simp
      unfold eisEpsQ
      rw [e, eisLam_intCast _ hW hq3 (n := -(p : ℤ)) (by
        rw [dvd_neg]; exact hndvd p hp hpq), eisLift_one]
  · intro p _ h1 A C hmem ζ hζ1 hζ hACζ
    have hp : p.Prime := Fact.out
    have hnorm : (⟨A, C⟩ : EisensteinInt).norm = p := (eis_mem_set.mp hmem).1
    constructor
    · intro hd
      have hpq : p = q := (hdvd p hp).mp hd
      unfold eisEpsQ
      rw [eisLam_eq_zero _ hW hq3 (α := ⟨A, C⟩) (by rw [hnorm, hpq]), eisLift_zero hW]
    · intro hd
      have hpq : p ≠ q := fun h ↦ hd ((hdvd p hp).mpr h)
      rw [Int.cast_natCast]
      exact eisEpsQ_eq p q h1 hq3 hpq hmem ζ hζ1 hζ hACζ

/- ### 7. Cubic Supplement `(3 / π)₃ = ω^(C / 3)` via Jacobi–Williams Congruence -/

lemma eisEpsQ_of_dvd_a (q : ℕ) [Fact q.Prime] (hq3 : q ≠ 3) {A n : ℤ}
    (hqA : (q : ℤ) ∣ A) (hqn : ¬ (q : ℤ) ∣ n) :
    eisEpsQ q ⟨A, 3 * n⟩ = eisUnit3 (((q : ℤ) ^ 2 - 1) / 3) := by
  have hq : q.Prime := Fact.out
  have hW := eisW_spec q
  have h3 := eis_three_ne_zero (K := AlgebraicClosure (ZMod q)) hq3
  have hW3 := eis_W_pow_three hW
  have hAK : ((A : ℤ) : AlgebraicClosure (ZMod q)) = 0 :=
    (CharP.intCast_eq_zero_iff (AlgebraicClosure (ZMod q)) q A).mpr hqA
  have h3n_ndvd : ¬ (q : ℤ) ∣ 3 * n := by
    intro hd
    rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hd with hq3' | hqn'
    · exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
        (Int.natCast_dvd_natCast.mp hq3'))
    · exact hqn hqn'
  have h3n_pow : (((3 * n : ℤ) : AlgebraicClosure (ZMod q))) ^ (q - 1) = 1 :=
    eis_intCast_pow_sub_one h3n_ndvd
  have hhom1 : eisHom (eisW q) hW ⟨A, 3 * n⟩ =
      (((3 * n : ℤ) : AlgebraicClosure (ZMod q))) * eisW q := by
    rw [eisHom_apply, hAK, zero_add]
  have hhom2 : eisHom (eisW q) hW (⟨A, 3 * n⟩ : EisensteinInt).conj =
      (((3 * n : ℤ) : AlgebraicClosure (ZMod q))) * eisW q ^ 2 := by
    rw [eisHom_conj, hAK, zero_sub]
    linear_combination -(((3 * n : ℤ) : AlgebraicClosure (ZMod q))) * hW
  have hW_pow_mod : ∀ e : ℕ, eisW q ^ e = eisHom (eisW q) hW (eisUnit3 (e : ℤ)) := by
    intro e
    rw [eisHom_unit3]
    have he : e = 3 * (e / 3) + e % 3 := (Nat.div_add_mod e 3).symm
    conv_lhs => rw [he]
    rw [pow_add, pow_mul, hW3, one_pow, one_mul]
    congr 1
  unfold eisEpsQ
  have hlam : eisLam q (eisW q) hW ⟨A, 3 * n⟩ =
      eisHom (eisW q) hW (eisUnit3 (((q : ℤ) ^ 2 - 1) / 3)) := by
    unfold eisLam
    rcases eis_mod_three hq hq3 with hq1 | hq2
    · rw [if_pos hq1, hhom1, hhom2]
      have e1 : ((((3 * n : ℤ) : AlgebraicClosure (ZMod q))) * eisW q ^ 2) ^ 2 *
          ((((3 * n : ℤ) : AlgebraicClosure (ZMod q))) * eisW q) =
          (((3 * n : ℤ) : AlgebraicClosure (ZMod q))) ^ 3 * (eisW q ^ 3 * eisW q ^ 2) := by ring
      rw [e1, hW3, one_mul, mul_pow, ← pow_mul, ← pow_mul]
      have e2 : 3 * ((q - 1) / 3) = q - 1 := by omega
      rw [e2, h3n_pow, one_mul, hW_pow_mod]
      congr 1
      apply eisUnit3_congr
      obtain ⟨k, rfl⟩ : ∃ k, q = 3 * k + 1 := ⟨q / 3, by omega⟩
      have eq1 : ((2 * ((3 * k + 1 - 1) / 3) : ℕ) : ℤ) = 2 * (k : ℤ) := by
        have : (3 * k + 1 - 1) / 3 = k := by omega
        rw [this]; push_cast; ring
      have eq2 : (((3 * k + 1 : ℕ) : ℤ) ^ 2 - 1) / 3 = 3 * (k : ℤ) ^ 2 + 2 * (k : ℤ) := by
        push_cast
        have : (3 * (k : ℤ) + 1) ^ 2 - 1 = 3 * (3 * (k : ℤ) ^ 2 + 2 * (k : ℤ)) := by ring
        rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
      rw [eq1, eq2]
      have : (3 * (k : ℤ) ^ 2 + 2 * (k : ℤ)) = 3 * (k : ℤ) ^ 2 + 2 * (k : ℤ) := rfl
      have h3k2 : (3 * (k : ℤ) ^ 2 + 2 * (k : ℤ)) % 3 = (2 * (k : ℤ)) % 3 := by
        have e : 3 * (k : ℤ) ^ 2 + 2 * (k : ℤ) = 2 * (k : ℤ) + 3 * ((k : ℤ) ^ 2) := by ring
        rw [e, Int.add_mul_emod_self_left]
      exact h3k2.symm
    · rw [if_neg (by omega), hhom1, mul_pow, pow_mul, h3n_pow, one_pow, one_mul, hW_pow_mod]
      congr 1
      apply eisUnit3_congr
      obtain ⟨k, rfl⟩ : ∃ k, q = 3 * k + 2 := ⟨q / 3, by omega⟩
      have eq1 : (((3 * k + 2 - 1) * ((3 * k + 2 + 1) / 3) : ℕ) : ℤ) =
          (3 * (k : ℤ) + 1) * ((k : ℤ) + 1) := by
        have d1 : 3 * k + 2 - 1 = 3 * k + 1 := by omega
        have d2 : (3 * k + 2 + 1) / 3 = k + 1 := by omega
        rw [d1, d2]; push_cast; ring
      have eq2 : (((3 * k + 2 : ℕ) : ℤ) ^ 2 - 1) / 3 = (3 * (k : ℤ) + 1) * ((k : ℤ) + 1) := by
        push_cast
        have : (3 * (k : ℤ) + 2) ^ 2 - 1 = 3 * ((3 * (k : ℤ) + 1) * ((k : ℤ) + 1)) := by ring
        rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
      rw [eq1, eq2]
  rw [hlam]
  exact eisLift_hom hW h3 (by
    rcases eisUnit3_cases (((q : ℤ) ^ 2 - 1) / 3) with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h)))

lemma eisEpsQ_of_dvd_b (q : ℕ) [Fact q.Prime] (hq3 : q ≠ 3) {A n : ℤ}
    (hqA : ¬ (q : ℤ) ∣ A) (hqn : (q : ℤ) ∣ n) :
    eisEpsQ q ⟨A, 3 * n⟩ = 1 := by
  have hW := eisW_spec q
  have h3nK : (((3 * n : ℤ) : AlgebraicClosure (ZMod q))) = 0 :=
    (CharP.intCast_eq_zero_iff (AlgebraicClosure (ZMod q)) q (3 * n)).mpr (dvd_mul_of_dvd_right hqn 3)
  have hcongr : eisLam q (eisW q) hW ⟨A, 3 * n⟩ = eisLam q (eisW q) hW (A : EisensteinInt) := by
    apply eisLam_congr (eisW q) hW
    · rw [eisHom_apply, eisHom_intCast, h3nK, zero_mul, add_zero]
    · rw [eisHom_conj, conj_intCast, eisHom_intCast, h3nK]; ring
  unfold eisEpsQ
  rw [hcongr, eisLam_intCast _ hW hq3 hqA, eisLift_one]

noncomputable def eisProdCoprime3 (k : ℕ) (α : EisensteinInt) : EisensteinInt :=
  k.factorization.prod fun q e ↦ (if h : q.Prime then @eisEpsQ q ⟨h⟩ α else 1) ^ e

lemma eisProdCoprime3_one (α : EisensteinInt) : eisProdCoprime3 1 α = 1 := by
  unfold eisProdCoprime3
  rw [Nat.factorization_one, Finsupp.prod_zero_index]

lemma eisProdCoprime3_prime_mul {q k : ℕ} (hq : q.Prime) (hk : k ≠ 0) (α : EisensteinInt) :
    eisProdCoprime3 (q * k) α = @eisEpsQ q ⟨hq⟩ α * eisProdCoprime3 k α := by
  unfold eisProdCoprime3
  have h1 : (Finsupp.single q 1 + k.factorization).prod
        (fun r e ↦ (if h : r.Prime then @eisEpsQ r ⟨h⟩ α else 1) ^ e) =
      (Finsupp.single q 1).prod (fun r e ↦ (if h : r.Prime then @eisEpsQ r ⟨h⟩ α else 1) ^ e) *
        k.factorization.prod (fun r e ↦ (if h : r.Prime then @eisEpsQ r ⟨h⟩ α else 1) ^ e) :=
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
  have h2 : (Finsupp.single q 1).prod
      (fun r e ↦ (if h : r.Prime then @eisEpsQ r ⟨h⟩ α else 1) ^ e) =
      (if h : q.Prime then @eisEpsQ q ⟨h⟩ α else 1) ^ 1 :=
    Finsupp.prod_single_index (pow_zero _)
  rw [Nat.factorization_mul hq.ne_zero hk, hq.factorization, h1, h2, dif_pos hq, pow_one]

lemma eisProdCoprime3_mul_primary {k : ℕ} (hk0 : k ≠ 0) (hk3 : ¬ 3 ∣ k)
    {α β : EisensteinInt} (ha : α.a % 3 = 1) (hb : α.b % 3 = 0)
    (hc : β.a % 3 = 1) (hd : β.b % 3 = 0) :
    eisProdCoprime3 k (α * β) = eisProdCoprime3 k α * eisProdCoprime3 k β := by
  induction k using induction_on_primes with
  | zero => exact absurd rfl hk0
  | one => simp [eisProdCoprime3_one]
  | prime_mul q m hq ih =>
    have hm0 : m ≠ 0 := fun h0 ↦ hk0 (by rw [h0, mul_zero])
    have hq3 : q ≠ 3 := fun hq3 ↦ hk3 (hq3 ▸ dvd_mul_right 3 m)
    have hm3 : ¬ 3 ∣ m := fun hdvd ↦ hk3 (dvd_mul_of_dvd_right hdvd q)
    have : Fact q.Prime := ⟨hq⟩
    rw [eisProdCoprime3_prime_mul hq hm0, eisProdCoprime3_prime_mul hq hm0,
      eisProdCoprime3_prime_mul hq hm0, (eisCubGood_prime q hq3).mul α β ha hb hc hd,
      ih hm0 hm3]
    ring

lemma eisProdCoprime3_eq_chi3F {p : ℕ} [Fact p.Prime] (hp1 : p % 3 = 1)
    {A C : ℤ} (hmem : (⟨A, C⟩ : EisensteinInt) ∈ eisSet p)
    {ζ : ZMod p} (hζ1 : ζ ≠ 1) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hACζ : (A : ZMod p) + (C : ZMod p) * ζ = 0)
    {k : ℕ} (hk0 : k ≠ 0) (hk3 : ¬ 3 ∣ k) (hpk : ¬ p ∣ k) :
    eisProdCoprime3 k ⟨A, C⟩ = chi3F p ζ ((k : ℕ) : ZMod p) := by
  have hp : p.Prime := Fact.out
  induction k using induction_on_primes with
  | zero => exact absurd rfl hk0
  | one => rw [eisProdCoprime3_one, Nat.cast_one, chi3F_one]
  | prime_mul q m hq ih =>
    have hm0 : m ≠ 0 := fun h0 ↦ hk0 (by rw [h0, mul_zero])
    have hq3 : q ≠ 3 := fun hq3 ↦ hk3 (hq3 ▸ dvd_mul_right 3 m)
    have hm3 : ¬ 3 ∣ m := fun hdvd ↦ hk3 (dvd_mul_of_dvd_right hdvd q)
    have hpq : p ≠ q := fun hpq ↦ hpk (hpq ▸ dvd_mul_right p m)
    have hpm : ¬ p ∣ m := fun hdvd ↦ hpk (dvd_mul_of_dvd_right hdvd q)
    have : Fact q.Prime := ⟨hq⟩
    rw [eisProdCoprime3_prime_mul hq hm0, eisEpsQ_eq p q hp1 hq3 hpq hmem ζ hζ1 hζ hACζ,
      ih hm0 hm3 hpm, Nat.cast_mul, chi3F_mul hp1 hζ1 hζ]

lemma sq_sub_one_div_three_mul {x y : ℤ} (hx : ¬ (3 : ℤ) ∣ x) (hy : ¬ (3 : ℤ) ∣ y) :
    (((x * y) ^ 2 - 1) / 3) % 3 = ((x ^ 2 - 1) / 3 + (y ^ 2 - 1) / 3) % 3 := by
  have hx2 : x ^ 2 % 3 = 1 := by
    have : x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases this with h | h <;> rw [sq, Int.mul_emod, h] <;> norm_num
  have hy2 : y ^ 2 % 3 = 1 := by
    have : y % 3 = 1 ∨ y % 3 = 2 := by omega
    rcases this with h | h <;> rw [sq, Int.mul_emod, h] <;> norm_num
  obtain ⟨a, ha⟩ : ∃ a, x ^ 2 = 3 * a + 1 := ⟨(x ^ 2 - 1) / 3, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, y ^ 2 = 3 * b + 1 := ⟨(y ^ 2 - 1) / 3, by omega⟩
  have e1 : (x ^ 2 - 1) / 3 = a := by omega
  have e2 : (y ^ 2 - 1) / 3 = b := by omega
  have e3 : ((x * y) ^ 2 - 1) / 3 = (a + b) + 3 * (a * b) := by
    have : (x * y) ^ 2 - 1 = 3 * ((a + b) + 3 * (a * b)) := by
      calc (x * y) ^ 2 - 1 = x ^ 2 * y ^ 2 - 1 := by ring
        _ = (3 * a + 1) * (3 * b + 1) - 1 := by rw [ha, hb]
        _ = 3 * ((a + b) + 3 * (a * b)) := by ring
    rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
  rw [e1, e2, e3, Int.add_mul_emod_self_left]

lemma eisProdCoprime3_of_dvd_a {k : ℕ} (hk0 : k ≠ 0) (hk3 : ¬ 3 ∣ k) {A n : ℤ}
    (hkA : (k : ℤ) ∣ A) (hcop : IsCoprime (k : ℤ) n) :
    eisProdCoprime3 k ⟨A, 3 * n⟩ = eisUnit3 (((k : ℤ) ^ 2 - 1) / 3) := by
  induction k using induction_on_primes with
  | zero => exact absurd rfl hk0
  | one => simp [eisProdCoprime3_one]
  | prime_mul q m hq ih =>
    have hm0 : m ≠ 0 := fun h0 ↦ hk0 (by rw [h0, mul_zero])
    have hq3 : q ≠ 3 := fun hq3 ↦ hk3 (hq3 ▸ dvd_mul_right 3 m)
    have hm3 : ¬ 3 ∣ m := fun hdvd ↦ hk3 (dvd_mul_of_dvd_right hdvd q)
    have hq3_ndvd : ¬ 3 ∣ q := fun hdvd ↦ hq3
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hdvd).symm
    have hqA : (q : ℤ) ∣ A := (Int.natCast_dvd_natCast.mpr (dvd_mul_right q m)).trans hkA
    have hmA : (m : ℤ) ∣ A := (Int.natCast_dvd_natCast.mpr (dvd_mul_left m q)).trans hkA
    have hcop' : IsCoprime ((q : ℤ) * (m : ℤ)) n := by rwa [Nat.cast_mul] at hcop
    have hqn : ¬ (q : ℤ) ∣ n := fun hd ↦ by
      have hu : IsUnit (q : ℤ) := hcop'.of_mul_left_left.isUnit_of_dvd' dvd_rfl hd
      exact hq.one_lt.ne' (Nat.isUnit_iff.mp (Int.ofNat_isUnit.mp hu))
    have : Fact q.Prime := ⟨hq⟩
    rw [eisProdCoprime3_prime_mul hq hm0, eisEpsQ_of_dvd_a q hq3 hqA hqn,
      ih hm0 hm3 hmA hcop'.of_mul_left_right, ← eisUnit3_add]
    apply eisUnit3_congr
    rw [Nat.cast_mul]
    exact (sq_sub_one_div_three_mul
      (Int.natCast_dvd_natCast.not.mpr hq3_ndvd)
      (Int.natCast_dvd_natCast.not.mpr hm3)).symm

lemma eisProdCoprime3_of_dvd_b {k : ℕ} (hk0 : k ≠ 0) (hk3 : ¬ 3 ∣ k) {A n : ℤ}
    (hcop : IsCoprime A (k : ℤ)) (hkn : (k : ℤ) ∣ n) :
    eisProdCoprime3 k ⟨A, 3 * n⟩ = 1 := by
  induction k using induction_on_primes with
  | zero => exact absurd rfl hk0
  | one => simp [eisProdCoprime3_one]
  | prime_mul q m hq ih =>
    have hm0 : m ≠ 0 := fun h0 ↦ hk0 (by rw [h0, mul_zero])
    have hq3 : q ≠ 3 := fun hq3 ↦ hk3 (hq3 ▸ dvd_mul_right 3 m)
    have hm3 : ¬ 3 ∣ m := fun hdvd ↦ hk3 (dvd_mul_of_dvd_right hdvd q)
    have hcop' : IsCoprime A ((q : ℤ) * (m : ℤ)) := by rwa [Nat.cast_mul] at hcop
    have hqA : ¬ (q : ℤ) ∣ A := fun hd ↦ by
      have hu : IsUnit (q : ℤ) := hcop'.of_mul_right_left.isUnit_of_dvd' hd dvd_rfl
      exact hq.one_lt.ne' (Nat.isUnit_iff.mp (Int.ofNat_isUnit.mp hu))
    have hqn : (q : ℤ) ∣ n := (Int.natCast_dvd_natCast.mpr (dvd_mul_right q m)).trans hkn
    have hmn : (m : ℤ) ∣ n := (Int.natCast_dvd_natCast.mpr (dvd_mul_left m q)).trans hkn
    have : Fact q.Prime := ⟨hq⟩
    rw [eisProdCoprime3_prime_mul hq hm0, eisEpsQ_of_dvd_b q hq3 hqA hqn,
      ih hm0 hm3 hcop'.of_mul_right_right hmn, one_mul]

/-- The cubic supplement character of `3` on primary `α = A + C ω`: `ω ^ (C / 3)`. -/
def eisEpsThree (α : EisensteinInt) : EisensteinInt := eisUnit3 (α.b / 3)

lemma chi3F_intCast_eq_natAbs (p : ℕ) [Fact p.Prime] (hp1 : p % 3 = 1) {ζ : ZMod p}
    (hζ1 : ζ ≠ 1) (hζ : ζ ^ 2 + ζ + 1 = 0) (z : ℤ) :
    chi3F p ζ (z : ZMod p) = chi3F p ζ ((z.natAbs : ℕ) : ZMod p) := by
  rcases Int.natAbs_eq z with h | h
  · conv_lhs => rw [h]
    rw [Int.cast_natCast]
  · conv_lhs => rw [h]
    rw [Int.cast_neg, Int.cast_natCast, chi3F_neg p hp1 hζ1 hζ]

/-- **Jacobi–Williams Cubic Supplement Theorem**: for any prime `p ≡ 1 (mod 3)` and
`⟨A, C⟩ ∈ eisSet p` with `A + C ζ = 0` in `ZMod p`, `chi3F p ζ 3 = ω ^ (C / 3)`. -/
theorem chi3F_three_eq_eisEpsThree (p : ℕ) [Fact p.Prime] (hp1 : p % 3 = 1) {A C : ℤ}
    (hmem : (⟨A, C⟩ : EisensteinInt) ∈ eisSet p) {ζ : ZMod p} (hζ1 : ζ ≠ 1)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hACζ : (A : ZMod p) + (C : ZMod p) * ζ = 0) :
    chi3F p ζ 3 = eisEpsThree ⟨A, C⟩ := by
  have hp : p.Prime := Fact.out
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp7 := eis_seven_le_of_mod_three_one p hp1
  obtain ⟨hnorm0, hA3, hC3⟩ := eis_mem_set.mp hmem
  unfold EisensteinInt.norm at hnorm0
  simp only at hnorm0 hA3 hC3
  have hnorm : A ^ 2 - A * C + C ^ 2 = (p : ℤ) := hnorm0
  obtain ⟨m, hm⟩ : ∃ m : ℤ, A = 3 * m + 1 := ⟨A / 3, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, C = 3 * n := ⟨C / 3, by omega⟩
  have hn_div : C / 3 = n := by rw [hn]; omega
  unfold eisEpsThree
  simp only [hn_div]
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [hn, mul_zero] at hnorm
    have hsq : A * A = (p : ℤ) := by linarith
    exact hpZ.not_isSquare ⟨A, hsq.symm⟩
  have hp_div_mod : (((p - 1) / 3 : ℕ) : ℤ) % 3 = (2 * m - n) % 3 := by
    set K : ℤ := m ^ 2 - m * n + n ^ 2
    have hp_eq : (p : ℤ) - 1 = 3 * (2 * m - n + 3 * K) := by
      have h1 : (3 * m + 1) ^ 2 - (3 * m + 1) * (3 * n) + (3 * n) ^ 2 = (p : ℤ) := by
        rw [← hm, ← hn]; exact hnorm
      dsimp [K]; linarith
    have hdiv : (((p - 1) / 3 : ℕ) : ℤ) = 2 * m - n + 3 * K := by omega
    rw [hdiv]
    omega
  have hζ_val : chi3F p ζ ζ = eisUnit3 (2 * m - n) := by
    rw [chi3F_zeta_eq_unit3 p hp1 hζ1 hζ]
    exact eisUnit3_congr hp_div_mod
  by_cases hn3 : ¬ (3 : ℤ) ∣ n
  · -- Case 1: `3 ∤ n` — direct congruence `3 * n * ζ = -A` in `ZMod p`
    have hA0 : A ≠ 0 := by omega
    have hcopAn : IsCoprime A n := by
      refine Int.isCoprime_iff_gcd_eq_one.mpr ?_
      by_contra hne1
      obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne1
      have hqA : (q : ℤ) ∣ A := (Int.natCast_dvd_natCast.mpr hqdvd).trans (Int.gcd_dvd_left A n)
      have hqn : (q : ℤ) ∣ n := (Int.natCast_dvd_natCast.mpr hqdvd).trans (Int.gcd_dvd_right A n)
      obtain ⟨a₀, ha₀⟩ := hqA
      obtain ⟨n₀, hn₀⟩ := hqn
      have hq2p : (q : ℤ) ^ 2 ∣ (p : ℤ) :=
        ⟨a₀ ^ 2 - 3 * a₀ * n₀ + 9 * n₀ ^ 2, by rw [← hnorm, hn, ha₀, hn₀]; ring⟩
      have hqp : q ∣ p := Int.natCast_dvd_natCast.mp ((dvd_pow_self (q : ℤ) (by norm_num)).trans hq2p)
      have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      rw [hqeq] at hq2p
      have : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos (Int.natCast_dvd_natCast.mp (by exact_mod_cast hq2p))
      nlinarith
    obtain ⟨hAZ0, hCZ0⟩ := eis_ac_zmod_ne_zero p hp1 hmem
    have hpA : ¬ p ∣ A.natAbs := fun hd ↦ hAZ0
      ((ZMod.intCast_zmod_eq_zero_iff_dvd A p).mpr (Int.natCast_dvd.mpr hd))
    have hpn : ¬ p ∣ n.natAbs := fun hd ↦ by
      have hpn' : (p : ℤ) ∣ n := Int.natCast_dvd.mpr hd
      exact hCZ0 ((ZMod.intCast_zmod_eq_zero_iff_dvd C p).mpr (by rw [hn]; exact dvd_mul_of_dvd_right hpn' 3))
    have hkA0 : A.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA0
    have hkn0 : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn0
    have hkA3 : ¬ 3 ∣ A.natAbs := fun hd ↦ by
      have : (3 : ℤ) ∣ A := Int.natCast_dvd.mpr hd
      omega
    have hkn3 : ¬ 3 ∣ n.natAbs := fun hd ↦ hn3 (Int.natCast_dvd.mpr hd)
    have hcopA_abs : IsCoprime (A.natAbs : ℤ) n := by
      rcases Int.natAbs_eq A with h | h
      · rwa [h] at hcopAn
      · rw [h] at hcopAn; exact (IsCoprime.neg_left_iff _ _).mp hcopAn
    have hcopn_abs : IsCoprime A (n.natAbs : ℤ) := by
      rcases Int.natAbs_eq n with h | h
      · rwa [h] at hcopAn
      · rw [h] at hcopAn; exact (IsCoprime.neg_right_iff _ _).mp hcopAn
    have hchiA : chi3F p ζ (A : ZMod p) = eisUnit3 (2 * m) := by
      rw [chi3F_intCast_eq_natAbs p hp1 hζ1 hζ A,
        ← eisProdCoprime3_eq_chi3F hp1 hmem hζ1 hζ hACζ hkA0 hkA3 hpA,
        hn, eisProdCoprime3_of_dvd_a hkA0 hkA3 (Int.natCast_dvd.mpr dvd_rfl) hcopA_abs]
      apply eisUnit3_congr
      have hsq : (A.natAbs : ℤ) ^ 2 = A ^ 2 := Int.natCast_natAbs A ▸ sq_abs A
      have hdiv : (A ^ 2 - 1) / 3 = 2 * m + 3 * m ^ 2 := by
        have : A ^ 2 - 1 = 3 * (2 * m + 3 * m ^ 2) := by rw [hm]; ring
        rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
      rw [hsq, hdiv, Int.add_mul_emod_self_left]
    have hchin : chi3F p ζ (n : ZMod p) = 1 := by
      rw [chi3F_intCast_eq_natAbs p hp1 hζ1 hζ n,
        ← eisProdCoprime3_eq_chi3F hp1 hmem hζ1 hζ hACζ hkn0 hkn3 hpn,
        hn, eisProdCoprime3_of_dvd_b hkn0 hkn3 hcopn_abs (Int.natCast_dvd.mpr dvd_rfl)]
    have hcong : (3 : ZMod p) * (n : ZMod p) * ζ = -(A : ZMod p) := by
      have hC_cast : (C : ZMod p) = 3 * (n : ZMod p) := by rw [hn]; push_cast; ring
      linear_combination hACζ - ζ * hC_cast
    have hmul_chi := congrArg (chi3F p ζ) hcong
    rw [chi3F_mul hp1 hζ1 hζ, chi3F_mul hp1 hζ1 hζ, chi3F_neg p hp1 hζ1 hζ,
      hchin, mul_one, hζ_val, hchiA] at hmul_chi
    calc chi3F p ζ 3
        = chi3F p ζ 3 * (eisUnit3 (2 * m - n) * (eisUnit3 (2 * m - n)).conj) := by
            rw [eisUnit3_mul_conj, mul_one]
      _ = (chi3F p ζ 3 * eisUnit3 (2 * m - n)) * (eisUnit3 (2 * m - n)).conj := by ring
      _ = eisUnit3 (2 * m) * eisUnit3 (-(2 * m - n)) := by rw [hmul_chi, eisUnit3_neg]
      _ = eisUnit3 (2 * m + -(2 * m - n)) := (eisUnit3_add _ _).symm
      _ = eisUnit3 n := eisUnit3_congr (by ring_nf)
  · -- Case 2: `3 ∣ n` — multiply `π` by `τ = ⟨1, 3⟩ ∈ eisSet 7` (`p ≥ 61 > 7`)
    push Not at hn3
    obtain ⟨k, hk⟩ := hn3
    have hk0 : k ≠ 0 := by rintro rfl; exact hn0 (by rw [hk, mul_zero])
    have hp_gt7 : 7 < p := by
      have hk2 : 1 ≤ k ^ 2 := by rcases lt_or_gt_of_ne hk0 with hlt | hgt <;> nlinarith
      have h4 : 4 * (p : ℤ) = (2 * A - 9 * k) ^ 2 + 243 * k ^ 2 := by
        rw [← hnorm, hn, hk]; ring
      have : (243 : ℤ) ≤ 4 * (p : ℤ) := by nlinarith [sq_nonneg (2 * A - 9 * k)]
      omega
    have hp7_ne : p ≠ 7 := hp_gt7.ne'
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    have hτ_mem : (⟨1, 3⟩ : EisensteinInt) ∈ eisSet 7 := by
      rw [eis_mem_set]; decide +revert
    have hζ7_1 : (2 : ZMod 7) ≠ 1 := by decide +revert
    have hζ7_sq : (2 : ZMod 7) ^ 2 + (2 : ZMod 7) + 1 = 0 := by decide +revert
    have hτ_ζ7 : ((1 : ℤ) : ZMod 7) + ((3 : ℤ) : ZMod 7) * (2 : ZMod 7) = 0 := by decide +revert
    let A₁ : ℤ := A - 9 * n
    let n₁ : ℤ := A - 2 * n
    have hπ₁_eq : (⟨1, 3⟩ : EisensteinInt) * ⟨A, C⟩ = ⟨A₁, 3 * n₁⟩ := by
      refine EisensteinInt.ext ?_ ?_
      · simp [A₁, hn]; ring
      · simp [n₁, hn]; ring
    have hnorm₁ : A₁ ^ 2 - 3 * A₁ * n₁ + 9 * n₁ ^ 2 = 7 * (p : ℤ) := by
      have h1 := congrArg EisensteinInt.norm hπ₁_eq
      rw [EisensteinInt.norm_mul, (eis_mem_set.mp hτ_mem).1, (eis_mem_set.mp hmem).1] at h1
      unfold EisensteinInt.norm at h1
      push_cast at h1
      linear_combination -h1
    have hA₁_3 : A₁ % 3 = 1 := by dsimp [A₁]; omega
    have hn₁_3 : n₁ % 3 = 1 := by dsimp [n₁]; rw [hk]; omega
    have hA₁0 : A₁ ≠ 0 := by omega
    have hn₁0 : n₁ ≠ 0 := by omega
    have h7p_sqfree : ∀ q : ℕ, q.Prime → ¬ (q : ℤ) ^ 2 ∣ 7 * (p : ℤ) := by
      intro q hq hq2
      have hq2_nat : q ^ 2 ∣ 7 * p := Int.natCast_dvd_natCast.mp (by exact_mod_cast hq2)
      have hqdvd : q ∣ 7 * p := (dvd_pow_self q (by norm_num)).trans hq2_nat
      rcases (Nat.Prime.dvd_mul hq).mp hqdvd with hq7 | hqp
      · have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (Fact.out : Nat.Prime 7)).mp hq7
        rw [hqeq, sq] at hq2_nat
        have hp7_dvd : 7 ∣ p := Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 7) hq2_nat
        exact hp7_ne ((Nat.prime_dvd_prime_iff_eq (Fact.out : Nat.Prime 7) hp).mp hp7_dvd).symm
      · have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
        rw [hqeq, sq, mul_comm 7 p] at hq2_nat
        have hp_dvd7 : p ∣ 7 := Nat.dvd_of_mul_dvd_mul_left hp.pos hq2_nat
        have hple7 : p ≤ 7 := Nat.le_of_dvd (by norm_num) hp_dvd7
        omega
    have hcop₁ : IsCoprime A₁ n₁ := by
      refine Int.isCoprime_iff_gcd_eq_one.mpr ?_
      by_contra hne1
      obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne1
      obtain ⟨a₀, ha₀⟩ := (Int.natCast_dvd_natCast.mpr hqdvd).trans (Int.gcd_dvd_left A₁ n₁)
      obtain ⟨b₀, hb₀⟩ := (Int.natCast_dvd_natCast.mpr hqdvd).trans (Int.gcd_dvd_right A₁ n₁)
      exact h7p_sqfree q hq ⟨a₀ ^ 2 - 3 * a₀ * b₀ + 9 * b₀ ^ 2, by rw [← hnorm₁, ha₀, hb₀]; ring⟩
    have h7_ndvd_A₁ : ¬ 7 ∣ A₁.natAbs := fun hd ↦ by
      obtain ⟨a₀, ha₀⟩ := Int.natCast_dvd.mpr hd
      have h7n₁ : (7 : ℤ) ∣ 9 * n₁ ^ 2 :=
        ⟨p - 7 * a₀ ^ 2 + 3 * a₀ * n₁, by
          rw [ha₀] at hnorm₁; push_cast at hnorm₁; linear_combination hnorm₁⟩
      have h7p' : Prime (7 : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : Nat.Prime 7)
      have h7n₁' : (7 : ℤ) ∣ n₁ := by
        rcases h7p'.dvd_or_dvd h7n₁ with h9 | hn2
        · exact absurd h9 (by decide)
        · exact h7p'.dvd_of_dvd_pow hn2
      have hu := hcop₁.isUnit_of_dvd' ⟨a₀, ha₀⟩ h7n₁'
      exact absurd hu (by decide)
    have h7_ndvd_n₁ : ¬ 7 ∣ n₁.natAbs := fun hd ↦ by
      obtain ⟨b₀, hb₀⟩ := Int.natCast_dvd.mpr hd
      have h7A₁ : (7 : ℤ) ∣ A₁ ^ 2 :=
        ⟨p + 3 * A₁ * b₀ - 63 * b₀ ^ 2, by
          rw [hb₀] at hnorm₁; push_cast at hnorm₁; linear_combination hnorm₁⟩
      have h7A₁' : (7 : ℤ) ∣ A₁ :=
        (Nat.prime_iff_prime_int.mp (Fact.out : Nat.Prime 7)).dvd_of_dvd_pow h7A₁
      have hu := hcop₁.isUnit_of_dvd' h7A₁' ⟨b₀, hb₀⟩
      exact absurd hu (by decide)
    have hp_ndvd_A₁ : ¬ p ∣ A₁.natAbs := fun hd ↦ by
      obtain ⟨a₀, ha₀⟩ := Int.natCast_dvd.mpr hd
      have hpn₁ : (p : ℤ) ∣ 9 * n₁ ^ 2 :=
        ⟨7 - (p : ℤ) * a₀ ^ 2 + 3 * a₀ * n₁, by
          rw [ha₀] at hnorm₁; linear_combination hnorm₁⟩
      have hpn₁' : (p : ℤ) ∣ n₁ := by
        rcases hpZ.dvd_or_dvd hpn₁ with h9 | hn2
        · have h9' : p ∣ 3 ^ 2 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h9)
          have hp3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h9')
          omega
        · exact hpZ.dvd_of_dvd_pow hn2
      have hu := hcop₁.isUnit_of_dvd' ⟨a₀, ha₀⟩ hpn₁'
      exact hp.one_lt.ne' (Nat.isUnit_iff.mp (Int.ofNat_isUnit.mp hu))
    have hp_ndvd_n₁ : ¬ p ∣ n₁.natAbs := fun hd ↦ by
      obtain ⟨b₀, hb₀⟩ := Int.natCast_dvd.mpr hd
      have hpA₁ : (p : ℤ) ∣ A₁ ^ 2 :=
        ⟨7 + 3 * A₁ * b₀ - 9 * (p : ℤ) * b₀ ^ 2, by
          rw [hb₀] at hnorm₁; linear_combination hnorm₁⟩
      have hpA₁' : (p : ℤ) ∣ A₁ := hpZ.dvd_of_dvd_pow hpA₁
      have hu := hcop₁.isUnit_of_dvd' hpA₁' ⟨b₀, hb₀⟩
      exact hp.one_lt.ne' (Nat.isUnit_iff.mp (Int.ofNat_isUnit.mp hu))
    have hkA₁0 : A₁.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA₁0
    have hkn₁0 : n₁.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn₁0
    have hkA₁3 : ¬ 3 ∣ A₁.natAbs := fun hd ↦ by
      have : (3 : ℤ) ∣ A₁ := Int.natCast_dvd.mpr hd; omega
    have hkn₁3 : ¬ 3 ∣ n₁.natAbs := fun hd ↦ by
      have : (3 : ℤ) ∣ n₁ := Int.natCast_dvd.mpr hd; omega
    have hcopA₁_abs : IsCoprime (A₁.natAbs : ℤ) n₁ := by
      rcases Int.natAbs_eq A₁ with h | h
      · rwa [h] at hcop₁
      · rw [h] at hcop₁; exact (IsCoprime.neg_left_iff _ _).mp hcop₁
    have hcopn₁_abs : IsCoprime A₁ (n₁.natAbs : ℤ) := by
      rcases Int.natAbs_eq n₁ with h | h
      · rwa [h] at hcop₁
      · rw [h] at hcop₁; exact (IsCoprime.neg_right_iff _ _).mp hcop₁
    have hprod_A₁ : chi3F 7 (2 : ZMod 7) (A₁ : ZMod 7) * chi3F p ζ (A₁ : ZMod p) =
        eisUnit3 (2 * m) := by
      rw [chi3F_intCast_eq_natAbs 7 (by decide) hζ7_1 hζ7_sq A₁,
        chi3F_intCast_eq_natAbs p hp1 hζ1 hζ A₁,
        ← eisProdCoprime3_eq_chi3F (by decide) hτ_mem hζ7_1 hζ7_sq hτ_ζ7 hkA₁0 hkA₁3 h7_ndvd_A₁,
        ← eisProdCoprime3_eq_chi3F hp1 hmem hζ1 hζ hACζ hkA₁0 hkA₁3 hp_ndvd_A₁,
        ← eisProdCoprime3_mul_primary hkA₁0 hkA₁3 (by decide) (by decide) hA3 hC3,
        hπ₁_eq, eisProdCoprime3_of_dvd_a hkA₁0 hkA₁3 (Int.natCast_dvd.mpr dvd_rfl) hcopA₁_abs]
      apply eisUnit3_congr
      have hsq : (A₁.natAbs : ℤ) ^ 2 = A₁ ^ 2 := Int.natCast_natAbs A₁ ▸ sq_abs A₁
      have hA₁_m : A₁ = 3 * (m - 3 * n) + 1 := by dsimp [A₁]; linarith
      have hdiv : (A₁ ^ 2 - 1) / 3 = 2 * m + 3 * ((m - 3 * n) ^ 2 - 2 * n) := by
        have : A₁ ^ 2 - 1 = 3 * (2 * m + 3 * ((m - 3 * n) ^ 2 - 2 * n)) := by rw [hA₁_m]; ring
        rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
      rw [hsq, hdiv, Int.add_mul_emod_self_left]
    have hprod_n₁ : chi3F 7 (2 : ZMod 7) (n₁ : ZMod 7) * chi3F p ζ (n₁ : ZMod p) = 1 := by
      rw [chi3F_intCast_eq_natAbs 7 (by decide) hζ7_1 hζ7_sq n₁,
        chi3F_intCast_eq_natAbs p hp1 hζ1 hζ n₁,
        ← eisProdCoprime3_eq_chi3F (by decide) hτ_mem hζ7_1 hζ7_sq hτ_ζ7 hkn₁0 hkn₁3 h7_ndvd_n₁,
        ← eisProdCoprime3_eq_chi3F hp1 hmem hζ1 hζ hACζ hkn₁0 hkn₁3 hp_ndvd_n₁,
        ← eisProdCoprime3_mul_primary hkn₁0 hkn₁3 (by decide) (by decide) hA3 hC3,
        hπ₁_eq, eisProdCoprime3_of_dvd_b hkn₁0 hkn₁3 hcopn₁_abs (Int.natCast_dvd.mpr dvd_rfl)]
    have h7_eq : (A₁ : ZMod 7) = (n₁ : ZMod 7) := by
      apply sub_eq_zero.mp
      have hd : (7 : ℤ) ∣ A₁ - n₁ := ⟨-n, by dsimp [A₁, n₁]; ring⟩
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (A₁ - n₁) 7).mpr hd
    have hcong₁ : (3 : ZMod p) * (n₁ : ZMod p) * ζ = -(A₁ : ZMod p) := by
      have hC_cast : (C : ZMod p) = 3 * (n : ZMod p) := by rw [hn]; push_cast; ring
      have hA₁_cast : (A₁ : ZMod p) = (A : ZMod p) - 9 * (n : ZMod p) := by
        dsimp [A₁]; push_cast; ring
      have hn₁_cast : (n₁ : ZMod p) = (A : ZMod p) - 2 * (n : ZMod p) := by
        dsimp [n₁]; push_cast; ring
      rw [hA₁_cast, hn₁_cast]
      linear_combination (1 + 3 * ζ) * (hACζ - ζ * hC_cast) - 9 * (n : ZMod p) * hζ
    have hmul_chi := congrArg (chi3F p ζ) hcong₁
    rw [chi3F_mul hp1 hζ1 hζ, chi3F_mul hp1 hζ1 hζ, chi3F_neg p hp1 hζ1 hζ, hζ_val] at hmul_chi
    have hζ_m : eisUnit3 (2 * m - n) = eisUnit3 (2 * m) := by
      rw [hk]; exact eisUnit3_congr (by omega)
    rw [hζ_m] at hmul_chi
    have hkey : chi3F p ζ 3 * eisUnit3 (2 * m) = eisUnit3 (2 * m) := by
      calc chi3F p ζ 3 * eisUnit3 (2 * m)
          = chi3F p ζ 3 * (chi3F 7 (2 : ZMod 7) (n₁ : ZMod 7) * chi3F p ζ (n₁ : ZMod p)) *
              eisUnit3 (2 * m) := by rw [hprod_n₁, mul_one]
        _ = chi3F 7 (2 : ZMod 7) (n₁ : ZMod 7) *
              (chi3F p ζ 3 * chi3F p ζ (n₁ : ZMod p) * eisUnit3 (2 * m)) := by ring
        _ = chi3F 7 (2 : ZMod 7) (A₁ : ZMod 7) * chi3F p ζ (A₁ : ZMod p) := by rw [hmul_chi, h7_eq]
        _ = eisUnit3 (2 * m) := hprod_A₁
    have heis_n : eisUnit3 n = 1 := by rw [hk, ← eisUnit3_zero]; exact eisUnit3_congr (by omega)
    rw [heis_n]
    calc chi3F p ζ 3
        = chi3F p ζ 3 * (eisUnit3 (2 * m) * (eisUnit3 (2 * m)).conj) := by
            rw [eisUnit3_mul_conj, mul_one]
      _ = (chi3F p ζ 3 * eisUnit3 (2 * m)) * (eisUnit3 (2 * m)).conj := by ring
      _ = eisUnit3 (2 * m) * (eisUnit3 (2 * m)).conj := by rw [hkey]
      _ = 1 := eisUnit3_mul_conj (2 * m)

theorem eisCubGood_three : eisCubGood 3 eisEpsThree := by
  have hdvd3 : ∀ p : ℕ, p.Prime → ((p : ℤ) ∣ 3 ↔ p = 3) := fun p hp ↦ by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, Int.natCast_dvd_natCast,
      Nat.prime_dvd_prime_iff_eq hp Nat.prime_three]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold eisEpsThree; simp
  · intro α β ha hb hc hd
    obtain ⟨m₁, hm₁⟩ : ∃ k, α.a = 3 * k + 1 := ⟨α.a / 3, by omega⟩
    obtain ⟨n₁, hn₁⟩ : ∃ k, α.b = 3 * k := ⟨α.b / 3, by omega⟩
    obtain ⟨m₂, hm₂⟩ : ∃ k, β.a = 3 * k + 1 := ⟨β.a / 3, by omega⟩
    obtain ⟨n₂, hn₂⟩ : ∃ k, β.b = 3 * k := ⟨β.b / 3, by omega⟩
    unfold eisEpsThree
    have hb_mul : (α * β).b / 3 = (n₁ + n₂) + 3 * (m₁ * n₂ + n₁ * m₂ - n₁ * n₂) := by
      have : (α * β).b = 3 * ((n₁ + n₂) + 3 * (m₁ * n₂ + n₁ * m₂ - n₁ * n₂)) := by
        rw [mul_b, hm₁, hn₁, hm₂, hn₂]; ring
      rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
    have hb₁ : α.b / 3 = n₁ := by rw [hn₁]; omega
    have hb₂ : β.b / 3 = n₂ := by rw [hn₂]; omega
    rw [hb_mul, hb₁, hb₂, ← eisUnit3_add]
    exact eisUnit3_congr (Int.add_mul_emod_self_left _ _ _)
  · intro α _ hb
    obtain ⟨n, hn⟩ : ∃ k, α.b = 3 * k := ⟨α.b / 3, by omega⟩
    unfold eisEpsThree
    have h1 : α.conj.b / 3 = -n := by rw [conj_b, hn]; omega
    have h2 : α.b / 3 = n := by rw [hn]; omega
    rw [h1, h2, eisUnit3_neg]
  · intro p hp h2
    refine ⟨fun hd ↦ by have := (hdvd3 p hp).mp hd; omega, fun _ ↦ ?_⟩
    unfold eisEpsThree
    simp
  · intro p _ h1 A C hmem ζ hζ1 hζ hACζ
    have hp : p.Prime := Fact.out
    refine ⟨fun hd ↦ by have := (hdvd3 p hp).mp hd; omega, fun _ ↦ ?_⟩
    rw [Int.cast_ofNat]
    exact (chi3F_three_eq_eisEpsThree p h1 hmem hζ1 hζ hACζ).symm

/- ### 8. Full Cubic Hecke Character `eisCub D` for Any `D ≠ 0` and Periodicity Modulo `9 * |D|` -/

noncomputable def eisEpsPrime (q : ℕ) (α : EisensteinInt) : EisensteinInt :=
  if h : q.Prime then
    if q = 3 then eisEpsThree α else @eisEpsQ q ⟨h⟩ α
  else 1

theorem eisCubGood_epsPrime (q : ℕ) (hq : q.Prime) :
    eisCubGood (q : ℤ) (eisEpsPrime q) := by
  by_cases hq3 : q = 3
  · have e : eisEpsPrime q = eisEpsThree := by
      funext α; unfold eisEpsPrime; rw [dif_pos hq, if_pos hq3]
    rw [e, hq3]
    exact eisCubGood_three
  · have : Fact q.Prime := ⟨hq⟩
    have e : eisEpsPrime q = eisEpsQ q := by
      funext α; unfold eisEpsPrime; rw [dif_pos hq, if_neg hq3]
    rw [e]
    exact eisCubGood_prime q hq3

noncomputable def eisCubNat (n : ℕ) (α : EisensteinInt) : EisensteinInt :=
  n.factorization.prod fun q e ↦ eisEpsPrime q α ^ e

lemma eisCubNat_one (α : EisensteinInt) : eisCubNat 1 α = 1 := by
  unfold eisCubNat
  rw [Nat.factorization_one, Finsupp.prod_zero_index]

lemma eisCubNat_prime_mul {q n : ℕ} (hq : q.Prime) (hn : n ≠ 0) (α : EisensteinInt) :
    eisCubNat (q * n) α = eisEpsPrime q α * eisCubNat n α := by
  unfold eisCubNat
  have h1 : (Finsupp.single q 1 + n.factorization).prod (fun r e ↦ eisEpsPrime r α ^ e) =
      (Finsupp.single q 1).prod (fun r e ↦ eisEpsPrime r α ^ e) *
        n.factorization.prod (fun r e ↦ eisEpsPrime r α ^ e) :=
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
  have h2 : (Finsupp.single q 1).prod (fun r e ↦ eisEpsPrime r α ^ e) = eisEpsPrime q α ^ 1 :=
    Finsupp.prod_single_index (pow_zero _)
  rw [Nat.factorization_mul hq.ne_zero hn, hq.factorization, h1, h2, pow_one]

theorem eisCubGood_nat (n : ℕ) (hn : n ≠ 0) : eisCubGood (n : ℤ) (eisCubNat n) := by
  induction n using induction_on_primes with
  | zero => exact absurd rfl hn
  | one =>
    have e : eisCubNat 1 = fun _ ↦ 1 := funext eisCubNat_one
    rw [e]
    exact eisCubGood_one
  | prime_mul q m hq ih =>
    have hm0 : m ≠ 0 := fun h0 ↦ hn (by rw [h0, mul_zero])
    have e : eisCubNat (q * m) = fun α ↦ eisEpsPrime q α * eisCubNat m α :=
      funext (eisCubNat_prime_mul hq hm0)
    rw [e, Nat.cast_mul]
    exact eisCubGood_mul (eisCubGood_epsPrime q hq) (ih hm0)

noncomputable def eisCub (D : ℤ) (α : EisensteinInt) : EisensteinInt :=
  eisCubNat D.natAbs α

theorem eisCubGood_cub (D : ℤ) (hD : D ≠ 0) : eisCubGood D (eisCub D) := by
  have hnat := eisCubGood_nat D.natAbs (Int.natAbs_ne_zero.mpr hD)
  rcases lt_or_gt_of_ne hD with hneg | hpos
  · have h2 := eisCubGood_mul eisCubGood_neg_one hnat
    have eD : (-1 : ℤ) * (D.natAbs : ℤ) = D := by
      rw [Int.natCast_natAbs, abs_of_neg hneg]; ring
    have ef : (fun α ↦ (1 : EisensteinInt) * eisCubNat D.natAbs α) = eisCub D := by
      funext α; simp [eisCub]
    rw [eD, ef] at h2
    exact h2
  · have eD : (D.natAbs : ℤ) = D := by
      rw [Int.natCast_natAbs, abs_of_pos hpos]
    rw [eD] at hnat
    exact hnat

lemma eisEpsThree_periodic (u v N : ℤ) (hN : (9 : ℤ) ∣ N) :
    eisEpsThree ⟨u + N, v⟩ = eisEpsThree ⟨u, v⟩ ∧
      eisEpsThree ⟨u, v + N⟩ = eisEpsThree ⟨u, v⟩ := by
  obtain ⟨c, rfl⟩ := hN
  unfold eisEpsThree
  refine ⟨rfl, ?_⟩
  apply eisUnit3_congr
  show (v + 9 * c) / 3 % 3 = v / 3 % 3
  omega

lemma eisEpsQ_periodic (q : ℕ) [Fact q.Prime] (u v N : ℤ) (hN : (q : ℤ) ∣ N) :
    eisEpsQ q ⟨u + N, v⟩ = eisEpsQ q ⟨u, v⟩ ∧
      eisEpsQ q ⟨u, v + N⟩ = eisEpsQ q ⟨u, v⟩ := by
  obtain ⟨c, rfl⟩ := hN
  unfold eisEpsQ
  rw [(eisLam_periodic (eisW q) (eisW_spec q) u v c).1,
    (eisLam_periodic (eisW q) (eisW_spec q) u v c).2]
  exact ⟨rfl, rfl⟩

lemma eisEpsPrime_periodic (q : ℕ) (u v N : ℤ) (hN : (9 * (q : ℤ)) ∣ N) :
    eisEpsPrime q ⟨u + N, v⟩ = eisEpsPrime q ⟨u, v⟩ ∧
      eisEpsPrime q ⟨u, v + N⟩ = eisEpsPrime q ⟨u, v⟩ := by
  have h9 : (9 : ℤ) ∣ N := (Dvd.intro _ rfl).trans hN
  have hq : (q : ℤ) ∣ N := (Dvd.intro_left _ rfl).trans hN
  unfold eisEpsPrime
  by_cases h : q.Prime
  · rw [dif_pos h, dif_pos h, dif_pos h]
    by_cases hq3 : q = 3
    · rw [if_pos hq3, if_pos hq3, if_pos hq3]
      exact eisEpsThree_periodic u v N h9
    · rw [if_neg hq3, if_neg hq3, if_neg hq3]
      exact @eisEpsQ_periodic q ⟨h⟩ u v N hq
  · rw [dif_neg h, dif_neg h, dif_neg h]
    exact ⟨rfl, rfl⟩

theorem eisCub_periodic (D : ℤ) (u v N : ℤ) (hN : (9 * (D.natAbs : ℤ)) ∣ N) :
    eisCub D ⟨u + N, v⟩ = eisCub D ⟨u, v⟩ ∧
      eisCub D ⟨u, v + N⟩ = eisCub D ⟨u, v⟩ := by
  have hq : ∀ q ∈ D.natAbs.factorization.support, (9 * (q : ℤ)) ∣ N := fun q hq ↦ by
    rw [Nat.support_factorization] at hq
    exact (mul_dvd_mul_left 9 (Int.natCast_dvd_natCast.mpr
      (Nat.dvd_of_mem_primeFactors hq))).trans hN
  unfold eisCub eisCubNat
  exact ⟨Finsupp.prod_congr fun q hqs ↦ by rw [(eisEpsPrime_periodic q u v N (hq q hqs)).1],
    Finsupp.prod_congr fun q hqs ↦ by rw [(eisEpsPrime_periodic q u v N (hq q hqs)).2]⟩

lemma eisCub_intCast (D : ℤ) {n : ℤ}
    (hn : ∀ q : ℕ, q.Prime → q ≠ 3 → (q : ℤ) ∣ D → ¬ (q : ℤ) ∣ n) :
    eisCub D (n : EisensteinInt) = 1 := by
  unfold eisCub eisCubNat
  refine Finset.prod_eq_one fun q hq ↦ ?_
  rw [Nat.support_factorization] at hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqD : (q : ℤ) ∣ D := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hq)
  show eisEpsPrime q (n : EisensteinInt) ^ (D.natAbs.factorization q) = 1
  have h1 : eisEpsPrime q (n : EisensteinInt) = 1 := by
    unfold eisEpsPrime
    rw [dif_pos hqp]
    by_cases hq3 : q = 3
    · rw [if_pos hq3]; unfold eisEpsThree; simp
    · rw [if_neg hq3]
      have : Fact q.Prime := ⟨hqp⟩
      unfold eisEpsQ
      rw [eisLam_intCast _ (eisW_spec q) hq3 (hn q hqp hq3 hqD), eisLift_one]
  rw [h1, one_pow]

end DirectWeakBSD_CubicRecip


namespace DirectWeakBSD_SexticHecke

open scoped BigOperators
open DirectWeakBSD_EisensteinArith
open DirectWeakBSD_EisensteinArith.EisensteinInt
open DirectWeakBSD_CubicRecip

/- ### 1. Twisted Primary Sums on `eisSet` -/

structure eisIsTwist (ψ : EisensteinInt → EisensteinInt) : Prop where
  one : ψ 1 = 1
  mul : ∀ α β : EisensteinInt, α.a % 3 = 1 → α.b % 3 = 0 → β.a % 3 = 1 → β.b % 3 = 0 →
    ψ (α * β) = ψ α * ψ β
  conj : ∀ α : EisensteinInt, α.a % 3 = 1 → α.b % 3 = 0 → ψ α.conj = (ψ α).conj

def eisTwistSum (ψ : EisensteinInt → EisensteinInt) (n : ℕ) : EisensteinInt :=
  ∑ α ∈ eisSet n, ψ α

lemma eisTwist_mul_mem {ψ : EisensteinInt → EisensteinInt} (hψ : eisIsTwist ψ) {m n : ℕ}
    {β γ : EisensteinInt} (hβ : β ∈ eisSet m) (hγ : γ ∈ eisSet n) :
    ψ (β * γ) = ψ β * ψ γ := by
  rw [eis_mem_set] at hβ hγ
  exact hψ.mul β γ hβ.2.1 hβ.2.2 hγ.2.1 hγ.2.2

lemma eisTwist_pow {ψ : EisensteinInt → EisensteinInt} (hψ : eisIsTwist ψ) {n : ℕ}
    {β : EisensteinInt} (hβ : β ∈ eisSet n) (k : ℕ) : ψ (β ^ k) = ψ β ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, hψ.one]
  | succ k ih => rw [pow_succ, pow_succ, eisTwist_mul_mem hψ (eis_pow_mem hβ k) hβ, ih]

lemma eisTwistSum_b {ψ : EisensteinInt → EisensteinInt} (hψ : eisIsTwist ψ) (n : ℕ) :
    (eisTwistSum ψ n).b = 0 := by
  have hconj : (eisTwistSum ψ n).conj = eisTwistSum ψ n := by
    unfold eisTwistSum
    rw [conj_sum]
    have h1 : ∑ α ∈ eisSet n, (ψ α).conj = ∑ α ∈ eisSet n, ψ α.conj := by
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hm := eis_mem_set.mp hα
      exact (hψ.conj α hm.2.1 hm.2.2).symm
    rw [h1]
    exact Finset.sum_nbij' (fun α ↦ α.conj) (fun α ↦ α.conj)
      (fun α hα ↦ eis_conj_mem hα) (fun α hα ↦ eis_conj_mem hα)
      (fun α _ ↦ conj_conj α) (fun α _ ↦ conj_conj α) (fun _ _ ↦ rfl)
  have hb := congrArg EisensteinInt.b hconj
  simp only [conj_b] at hb
  omega

lemma eisTwistSum_eq_intCast {ψ : EisensteinInt → EisensteinInt} (hψ : eisIsTwist ψ) (n : ℕ) :
    eisTwistSum ψ n = (((eisTwistSum ψ n).a : ℤ) : EisensteinInt) := by
  refine EisensteinInt.ext ?_ ?_
  · rfl
  · exact eisTwistSum_b hψ n

lemma eisTwistSum_eq_zero (ψ : EisensteinInt → EisensteinInt) {n : ℕ} (h : n % 3 ≠ 1) :
    eisTwistSum ψ n = 0 := by
  rw [eisTwistSum, eisSet_eq_empty h, Finset.sum_empty]

lemma eisTwistSum_one {ψ : EisensteinInt → EisensteinInt} (hψ : eisIsTwist ψ) :
    eisTwistSum ψ 1 = 1 := by
  rw [eisTwistSum, eisSet_one, Finset.sum_singleton, hψ.one]

lemma eisTwistSum_mul {ψ : EisensteinInt → EisensteinInt} (hψ : eisIsTwist ψ) {m n : ℕ}
    (h : m.Coprime n) : eisTwistSum ψ (m * n) = eisTwistSum ψ m * eisTwistSum ψ n := by
  have himg : eisSet (m * n) = (eisSet m ×ˢ eisSet n).image
      (fun q : EisensteinInt × EisensteinInt ↦ q.1 * q.2) := by
    ext α
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
    exact ⟨fun hα ↦ by
      obtain ⟨β, hβ, γ, hγ, e⟩ := eis_exists_factor h hα
      exact ⟨β, γ, ⟨hβ, hγ⟩, e⟩,
      fun ⟨β, γ, ⟨hβ, hγ⟩, e⟩ ↦ e ▸ eis_mul_mem hβ hγ⟩
  have hinj : Set.InjOn (fun q : EisensteinInt × EisensteinInt ↦ q.1 * q.2)
      ((eisSet m ×ˢ eisSet n : Finset (EisensteinInt × EisensteinInt)) :
        Set (EisensteinInt × EisensteinInt)) := by
    rintro ⟨β, γ⟩ hq ⟨β', γ'⟩ hq' he
    rw [Finset.mem_coe, Finset.mem_product] at hq hq'
    obtain ⟨e1, e2⟩ := eis_factor_unique h hq.1 hq'.1 hq.2 hq'.2 he
    exact Prod.ext e1 e2
  unfold eisTwistSum
  rw [himg, Finset.sum_image hinj, Finset.sum_product, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun β hβ ↦ Finset.sum_congr rfl fun γ hγ ↦
    eisTwist_mul_mem hψ hβ hγ

lemma eisTwistSum_inert {ψ : EisensteinInt → EisensteinInt} (hψ : eisIsTwist ψ) {p : ℕ}
    (hp : p.Prime) (h2 : p % 3 = 2) (j : ℕ) :
    eisTwistSum ψ (p ^ (j + 2)) = ψ (-(p : EisensteinInt)) * eisTwistSum ψ (p ^ j) := by
  have hprime := eis_prime_natCast_of_mod_three_eq_two hp h2
  have hpp : -(p : EisensteinInt) ∈ eisSet (p * p) := by
    rw [eis_mem_set]
    refine ⟨by rw [EisensteinInt.norm_neg, norm_natCast, Nat.cast_mul], ?_, ?_⟩
    · simp; omega
    · simp
  have hpow : p ^ (j + 2) = p * p * p ^ j := by ring
  have himg : eisSet (p ^ (j + 2)) =
      (eisSet (p ^ j)).image (fun β ↦ -(p : EisensteinInt) * β) := by
    ext α
    rw [Finset.mem_image]
    constructor
    · intro hα
      have hα' := eis_mem_set.mp hα
      have hdvd : (p : EisensteinInt) ∣ α * α.conj := by
        rw [mul_conj, hα'.1]; push_cast; exact ⟨(p : EisensteinInt) ^ (j + 1), by ring⟩
      have hdvd' : (p : EisensteinInt) ∣ α := by
        rcases hprime.dvd_or_dvd hdvd with hd | hd
        · exact hd
        · have e : ((p : ℤ) : EisensteinInt) = (p : EisensteinInt) := Int.cast_natCast p
          rw [← e, intCast_dvd] at hd ⊢
          simp only [conj_a, conj_b, dvd_neg] at hd
          exact ⟨by obtain ⟨hd1, hd2⟩ := hd; simpa using dvd_add hd1 hd2, hd.2⟩
      obtain ⟨β, hβ⟩ := hdvd'
      refine ⟨-β, ?_, by rw [hβ]; ring⟩
      have e : α = -(p : EisensteinInt) * -β := by rw [hβ]; ring
      rw [e, hpow] at hα
      exact eis_mem_of_mul_mem hpp hα
    · rintro ⟨β, hβ, rfl⟩
      rw [hpow]
      exact eis_mul_mem hpp hβ
  have hinj : Set.InjOn (fun β ↦ -(p : EisensteinInt) * β)
      (eisSet (p ^ j) : Set EisensteinInt) := by
    intro x _ y _ hxy
    have hp0 : -(p : EisensteinInt) ≠ 0 := fun h0 ↦ by
      have := congrArg EisensteinInt.a h0; simp at this; exact hp.ne_zero this
    exact mul_left_cancel₀ hp0 hxy
  unfold eisTwistSum
  rw [himg, Finset.sum_image hinj, Finset.mul_sum]
  exact Finset.sum_congr rfl fun β hβ ↦ eisTwist_mul_mem hψ hpp hβ

lemma eisTwistSum_split_succ {ψ : EisensteinInt → EisensteinInt} (hψ : eisIsTwist ψ) {p : ℕ}
    (hp : p.Prime) {w : EisensteinInt} (hw : w ∈ eisSet p) (k : ℕ) :
    eisTwistSum ψ (p ^ (k + 1)) = ψ w ^ (k + 1) + (ψ w).conj * eisTwistSum ψ (p ^ k) := by
  have hs : w.conj ∈ eisSet p := eis_conj_mem hw
  have hsprime : Prime w.conj := eis_prime_of_norm hp (eis_mem_set.mp hs).1
  have hnotin : w ^ (k + 1) ∉ (eisSet (p ^ k)).image (fun β ↦ w.conj * β) := by
    rw [Finset.mem_image]
    rintro ⟨β, -, hβ⟩
    exact eis_not_conj_dvd hp hw (hsprime.dvd_of_dvd_pow ⟨β, hβ.symm⟩)
  have hinj : Set.InjOn (fun β ↦ w.conj * β) (eisSet (p ^ k) : Set EisensteinInt) :=
    fun _ _ _ _ hxy ↦ mul_left_cancel₀ hsprime.ne_zero hxy
  unfold eisTwistSum
  rw [eisSet_split_succ hp hw k, Finset.sum_insert hnotin, Finset.sum_image hinj, Finset.mul_sum,
    eisTwist_pow hψ hw]
  congr 1
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  rw [eisTwist_mul_mem hψ hs hβ, hψ.conj w (eis_mem_set.mp hw).2.1 (eis_mem_set.mp hw).2.2]

lemma eisTwistSum_split_prime {ψ : EisensteinInt → EisensteinInt} (hψ : eisIsTwist ψ) {p : ℕ}
    (hp : p.Prime) {w : EisensteinInt} (hw : w ∈ eisSet p) :
    eisTwistSum ψ p = ψ w + (ψ w).conj := by
  have hs := eisTwistSum_split_succ hψ hp hw 0
  rwa [zero_add, pow_one, pow_one, pow_zero, eisTwistSum_one hψ, mul_one] at hs

lemma eisTwistSum_split_rec {ψ : EisensteinInt → EisensteinInt} (hψ : eisIsTwist ψ) {p : ℕ}
    (hp : p.Prime) {w : EisensteinInt} (hw : w ∈ eisSet p) (k : ℕ) :
    eisTwistSum ψ (p ^ (k + 2)) =
      (ψ w + (ψ w).conj) * eisTwistSum ψ (p ^ (k + 1)) -
        (ψ w * (ψ w).conj) * eisTwistSum ψ (p ^ k) := by
  have h1 := eisTwistSum_split_succ hψ hp hw (k + 1)
  have h2 := eisTwistSum_split_succ hψ hp hw k
  linear_combination h1 + (-ψ w) * h2

lemma eisTwistSum_split_pow_eq_zero {ψ : EisensteinInt → EisensteinInt} (hψ : eisIsTwist ψ)
    {p : ℕ} (hp : p.Prime) {w : EisensteinInt} (hw : w ∈ eisSet p) (h0 : ψ w = 0) (k : ℕ) :
    eisTwistSum ψ (p ^ (k + 1)) = 0 := by
  rw [eisTwistSum_split_succ hψ hp hw k, h0, conj_zero, zero_mul, add_zero,
    zero_pow (Nat.succ_ne_zero k)]

/- ### 2. General `j = 0` Split-Prime Point Count `card_point_short_split_gen` -/

theorem card_point_short_split_gen {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (h1 : p % 3 = 1) {B : ℤ} (hpB : ¬ (p : ℤ) ∣ B) {ζ : ZMod p} (hζ1 : ζ ≠ 1)
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (p : ℤ) + 1 - (Nat.card (((⟨0, 0, 0, 0, B⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine).Point : ℤ) =
      (((legendreSym p B : EisensteinInt) * chi3F p ζ ((4 * B : ℤ) : ZMod p) * (-jacobi3 p ζ)) +
       ((legendreSym p B : EisensteinInt) * chi3F p ζ ((4 * B : ℤ) : ZMod p) *
         (-jacobi3 p ζ)).conj).a := by
  classical
  have hp : p.Prime := Fact.out
  have hchar2 : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have h2Z : (2 : ZMod p) ≠ 0 := by
    intro h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp h0))
  have h4Z : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2Z h2Z
  have h8Z : (8 : ZMod p) ≠ 0 := by
    have : (8 : ZMod p) = 2 * 4 := by norm_num
    rw [this]; exact mul_ne_zero h2Z h4Z
  have h4neg : (-4 : ZMod p) ≠ 0 := neg_ne_zero.mpr h4Z
  have h16Z : (16 : ZMod p) ≠ 0 := by
    have : (16 : ZMod p) = 4 * 4 := by norm_num
    rw [this]; exact mul_ne_zero h4Z h4Z
  have hBZ : (B : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  let T : EisensteinInt :=
    ∑ v : ZMod p, (quadraticChar (ZMod p) v : EisensteinInt) * chi3F p ζ (v - 1)
  have hS_scale : ∀ {c : ZMod p}, c ≠ 0 →
      ∑ y : ZMod p, chi3F p ζ (y ^ 2 - c) =
        (quadraticChar (ZMod p) c : EisensteinInt) * chi3F p ζ c * T := by
    intro c hc
    have hfib : ∑ y : ZMod p, chi3F p ζ (y ^ 2 - c) =
        ∑ u : ZMod p, ∑ y ∈ Finset.univ.filter (fun y : ZMod p ↦ y ^ 2 = u),
          chi3F p ζ (y ^ 2 - c) :=
      (Finset.sum_fiberwise Finset.univ (fun y : ZMod p ↦ y ^ 2)
        (fun y ↦ chi3F p ζ (y ^ 2 - c))).symm
    have hinner : ∀ u : ZMod p,
        ∑ y ∈ Finset.univ.filter (fun y : ZMod p ↦ y ^ 2 = u), chi3F p ζ (y ^ 2 - c) =
          (quadraticChar (ZMod p) u : EisensteinInt) * chi3F p ζ (u - c) +
            chi3F p ζ (u - c) := by
      intro u
      have hconst : ∀ y ∈ Finset.univ.filter (fun y : ZMod p ↦ y ^ 2 = u),
          chi3F p ζ (y ^ 2 - c) = chi3F p ζ (u - c) := fun y hy ↦ by
        rw [(Finset.mem_filter.mp hy).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hsq := quadraticChar_card_sqrts hchar2 u
      have hset : ({y : ZMod p | y ^ 2 = u}.toFinset) =
          Finset.univ.filter (fun y : ZMod p ↦ y ^ 2 = u) := by ext y; simp
      rw [hset] at hsq
      have hcardE : (((Finset.univ.filter (fun y : ZMod p ↦ y ^ 2 = u)).card : ℕ) :
          EisensteinInt) = (quadraticChar (ZMod p) u : EisensteinInt) + 1 := by
        have := congrArg (Int.cast : ℤ → EisensteinInt) hsq
        simpa using this
      rw [hcardE]
      ring
    have hsum_zero : ∑ u : ZMod p, chi3F p ζ (u - c) = 0 := by
      rw [← sum_chi3F_eq_zero h1 hζ1 hζ]
      exact Equiv.sum_comp (Equiv.subRight c) (chi3F p ζ)
    rw [hfib, Finset.sum_congr rfl fun u _ ↦ hinner u, Finset.sum_add_distrib, hsum_zero, add_zero]
    dsimp [T]
    rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft₀ c hc)
      (fun u ↦ (quadraticChar (ZMod p) u : EisensteinInt) * chi3F p ζ (u - c))]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Equiv.mulLeft₀_apply]
    have e : c * v - c = c * (v - 1) := by ring
    rw [e, map_mul, Int.cast_mul, chi3F_mul h1 hζ1 hζ]
    ring
  have hS16 : ∑ y : ZMod p, chi3F p ζ (y ^ 2 - (16 : ZMod p)) = jacobi3 p ζ := by
    rw [← Equiv.sum_comp ((Equiv.mulLeft₀ (8 : ZMod p) h8Z).trans (Equiv.addRight (-4 : ZMod p)))
      (fun y ↦ chi3F p ζ (y ^ 2 - (16 : ZMod p)))]
    unfold jacobi3
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Equiv.trans_apply, Equiv.mulLeft₀_apply, Equiv.coe_addRight]
    have e : (8 * u + -4) ^ 2 - (16 : ZMod p) = (-4 : ZMod p) ^ 3 * (u * (1 - u)) := by ring
    rw [e, chi3F_mul h1 hζ1 hζ, chi3F_cube h1 h4neg, one_mul]
  have hT_eq : T = chi3F p ζ 4 * jacobi3 p ζ := by
    have h16_eq := (hS_scale h16Z).symm.trans hS16
    have hq16 : quadraticChar (ZMod p) (16 : ZMod p) = 1 := by
      rw [show (16 : ZMod p) = (4 : ZMod p) ^ 2 by norm_num, quadraticChar_sq_one' h4Z]
    have hc64 : chi3F p ζ 4 * chi3F p ζ 16 = 1 := by
      rw [← chi3F_mul h1 hζ1 hζ, show (4 : ZMod p) * 16 = (4 : ZMod p) ^ 3 by norm_num,
        chi3F_cube h1 h4Z]
    rw [hq16, Int.cast_one, one_mul] at h16_eq
    calc T = (chi3F p ζ 4 * chi3F p ζ 16) * T := by rw [hc64, one_mul]
      _ = chi3F p ζ 4 * (chi3F p ζ 16 * T) := by ring
      _ = chi3F p ζ 4 * jacobi3 p ζ := by rw [h16_eq]
  have hSB : ∑ y : ZMod p, chi3F p ζ (y ^ 2 - (B : ZMod p)) =
      -((legendreSym p B : EisensteinInt) * chi3F p ζ ((4 * B : ℤ) : ZMod p) * (-jacobi3 p ζ)) := by
    rw [hS_scale hBZ, hT_eq]
    have hleg : quadraticChar (ZMod p) (B : ZMod p) = legendreSym p B := rfl
    have h4B : ((4 * B : ℤ) : ZMod p) = 4 * (B : ZMod p) := by push_cast; rfl
    rw [hleg, h4B, chi3F_mul h1 hζ1 hζ]
    ring
  have hsumEis : (((∑ y : ZMod p,
      ((Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = y ^ 2 - (B : ZMod p))).card : ℤ)) : ℤ) :
        EisensteinInt) =
      (p : EisensteinInt) + (∑ y : ZMod p, chi3F p ζ (y ^ 2 - (B : ZMod p))) +
        (∑ y : ZMod p, chi3F p ζ (y ^ 2 - (B : ZMod p))).conj := by
    have hcast : (((∑ y : ZMod p,
        ((Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = y ^ 2 - (B : ZMod p))).card : ℤ)) : ℤ) :
          EisensteinInt) =
        ∑ y : ZMod p,
          (((Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = y ^ 2 - (B : ZMod p))).card : ℤ) :
            EisensteinInt) := by
      refine EisensteinInt.ext ?_ ?_ <;> simp [sum_a, sum_b]
    rw [hcast]
    have hterm := fun y : ZMod p ↦ card_cube_roots_eq_chi3F h1 hζ1 hζ (y ^ 2 - (B : ZMod p))
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, ← conj_sum]
  rw [hSB] at hsumEis
  have ha_eq := congrArg EisensteinInt.a hsumEis
  simp only [intCast_a, add_a, natCast_a, conj_neg, neg_a] at ha_eq
  rw [card_point_short_eq_sum hp2 hp3 hpB, ha_eq, add_a]
  ring

/- ### 3. Quadratic Factor `quadZ B` and Full Sextic Character `epsSextic B` -/

def quadZ (B : ℤ) (z : EisensteinInt) : EisensteinInt :=
  if z.norm % 2 = 1 then (jacobiSym B z.norm.natAbs : EisensteinInt) else 0

lemma quadZ_one (B : ℤ) : quadZ B 1 = 1 := by
  unfold quadZ
  simp [jacobiSym.one_right]

lemma quadZ_mul (B : ℤ) (z w : EisensteinInt) :
    quadZ B (z * w) = quadZ B z * quadZ B w := by
  unfold quadZ
  rw [EisensteinInt.norm_mul]
  rcases Int.emod_two_eq_zero_or_one z.norm with hz | hz
  · have hzw : (z.norm * w.norm) % 2 = 0 := by rw [Int.mul_emod, hz]; norm_num
    rw [if_neg (by omega), if_neg (by omega), zero_mul]
  rcases Int.emod_two_eq_zero_or_one w.norm with hw | hw
  · have hzw : (z.norm * w.norm) % 2 = 0 := by rw [Int.mul_emod, hw]; norm_num
    rw [if_neg (by omega), if_pos hz, if_neg (by omega), mul_zero]
  have hzw : (z.norm * w.norm) % 2 = 1 := by rw [Int.mul_emod, hz, hw]; norm_num
  rw [if_pos hzw, if_pos hz, if_pos hw, Int.natAbs_mul]
  have hzn0 : z.norm.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by omega)
  have hwn0 : w.norm.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by omega)
  have : NeZero z.norm.natAbs := ⟨hzn0⟩
  have : NeZero w.norm.natAbs := ⟨hwn0⟩
  rw [jacobiSym.mul_right B z.norm.natAbs w.norm.natAbs, Int.cast_mul]

lemma quadZ_conj (B : ℤ) (z : EisensteinInt) : quadZ B z.conj = (quadZ B z).conj := by
  unfold quadZ
  rw [norm_conj]
  split_ifs
  · exact (conj_intCast _).symm
  · exact conj_zero.symm

lemma quadZ_periodic (B u v N : ℤ) (hN : (4 * (B.natAbs : ℤ)) ∣ N) :
    quadZ B ⟨u + N, v⟩ = quadZ B ⟨u, v⟩ ∧
      quadZ B ⟨u, v + N⟩ = quadZ B ⟨u, v⟩ := by
  have h_eq : ∀ z' z : EisensteinInt, (4 * (B.natAbs : ℤ)) ∣ z'.norm - z.norm →
      quadZ B z' = quadZ B z := by
    intro z' z hdvd
    obtain ⟨c, hc⟩ := hdvd
    have h2 : z'.norm % 2 = z.norm % 2 := by
      have : z'.norm = z.norm + 2 * (2 * (B.natAbs : ℤ) * c) := by linarith
      rw [this]; omega
    unfold quadZ
    by_cases hodd : z.norm % 2 = 1
    · rw [if_pos (h2.trans hodd), if_pos hodd]
      congr 1
      have hnn' : (z'.norm.natAbs : ℤ) = z'.norm := Int.natAbs_of_nonneg (norm_nonneg z')
      have hnn : (z.norm.natAbs : ℤ) = z.norm := Int.natAbs_of_nonneg (norm_nonneg z)
      have ho' : Odd z'.norm.natAbs := Nat.odd_iff.mpr (by omega)
      have ho : Odd z.norm.natAbs := Nat.odd_iff.mpr (by omega)
      have hmod : z'.norm.natAbs % (4 * B.natAbs) = z.norm.natAbs % (4 * B.natAbs) := by
        have hcast : ((z'.norm.natAbs % (4 * B.natAbs) : ℕ) : ℤ) =
            ((z.norm.natAbs % (4 * B.natAbs) : ℕ) : ℤ) := by
          rw [Int.natCast_emod, Int.natCast_emod, hnn', hnn]
          have heq : z'.norm = z.norm + ((4 * B.natAbs : ℕ) : ℤ) * c := by
            rw [Nat.cast_mul, Nat.cast_ofNat]; linarith
          rw [heq, Int.add_mul_emod_self_left]
        exact Int.ofNat.inj hcast
      rw [jacobiSym.mod_right B ho', jacobiSym.mod_right B ho, hmod]
    · rw [if_neg (by omega), if_neg hodd]
  obtain ⟨c, rfl⟩ := hN
  refine ⟨h_eq _ _ ?_, h_eq _ _ ?_⟩
  · refine ⟨c * (2 * u + 4 * (B.natAbs : ℤ) * c - v), ?_⟩
    unfold EisensteinInt.norm; simp only; ring
  · refine ⟨c * (2 * v + 4 * (B.natAbs : ℤ) * c - u), ?_⟩
    unfold EisensteinInt.norm; simp only; ring

lemma quadZ_intCast {B k : ℤ} (hk2 : k % 2 = 1) (hcop : IsCoprime B k) :
    quadZ B (k : EisensteinInt) = 1 := by
  unfold quadZ
  have hnorm : (k : EisensteinInt).norm = k * k := norm_intCast k
  have hmod2 : (k : EisensteinInt).norm % 2 = 1 := by
    rw [hnorm, Int.mul_emod, hk2]; norm_num
  rw [if_pos hmod2, hnorm, Int.natAbs_mul]
  have hk0 : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by omega)
  have : NeZero k.natAbs := ⟨hk0⟩
  have hgcd : B.gcd (k.natAbs : ℤ) = 1 := by
    apply Int.isCoprime_iff_gcd_eq_one.mp
    rcases Int.natAbs_eq k with h | h
    · rwa [h] at hcop
    · rw [h] at hcop; exact (IsCoprime.neg_right_iff _ _).mp hcop
  rw [jacobiSym.mul_right B k.natAbs k.natAbs, ← sq, jacobiSym.sq_one hgcd, Int.cast_one]

lemma quadZ_inert (B : ℤ) {p : ℕ} (hp : p.Prime) :
    ((p = 2 ∨ (p : ℤ) ∣ B) → quadZ B (-(p : EisensteinInt)) = 0) ∧
      (p ≠ 2 → ¬ (p : ℤ) ∣ B → quadZ B (-(p : EisensteinInt)) = 1) := by
  constructor
  · rintro (rfl | hdvd)
    · unfold quadZ
      have hm : ¬ (-((2 : ℕ) : EisensteinInt)).norm % 2 = 1 := by decide
      rw [if_neg hm]
    · by_cases hp2 : p = 2
      · subst hp2
        unfold quadZ
        have hm : ¬ (-((2 : ℕ) : EisensteinInt)).norm % 2 = 1 := by decide
        rw [if_neg hm]
      · have : Fact p.Prime := ⟨hp⟩
        have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
        have hoddZ : (p : ℤ) % 2 = 1 := by omega
        unfold quadZ
        have hn : (-(p : EisensteinInt)).norm = (p : ℤ) * p := by
          rw [EisensteinInt.norm_neg, EisensteinInt.norm_natCast]
        have hm2 : (-(p : EisensteinInt)).norm % 2 = 1 := by
          rw [hn, Int.mul_emod, hoddZ]; norm_num
        have : NeZero p := ⟨hp.ne_zero⟩
        rw [if_pos hm2, hn, Int.natAbs_mul, Int.natAbs_natCast,
          jacobiSym.mul_right B p p, ← jacobiSym.legendreSym.to_jacobiSym p B,
          (legendreSym.eq_zero_iff p B).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd B p).mpr hdvd),
          mul_zero, Int.cast_zero]
  · intro hp2 hndvd
    have : Fact p.Prime := ⟨hp⟩
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have hoddZ : (p : ℤ) % 2 = 1 := by omega
    have : NeZero p := ⟨hp.ne_zero⟩
    unfold quadZ
    have hn : (-(p : EisensteinInt)).norm = (p : ℤ) * p := by
      rw [EisensteinInt.norm_neg, EisensteinInt.norm_natCast]
    have hm2 : (-(p : EisensteinInt)).norm % 2 = 1 := by
      rw [hn, Int.mul_emod, hoddZ]; norm_num
    have hBZ : (B : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [if_pos hm2, hn, Int.natAbs_mul, Int.natAbs_natCast,
      jacobiSym.mul_right B p p, ← jacobiSym.legendreSym.to_jacobiSym p B,
      ← sq, legendreSym.sq_one p hBZ, Int.cast_one]

lemma quadZ_split (B : ℤ) {p : ℕ} [Fact p.Prime] (hp1 : p % 3 = 1) {A C : ℤ}
    (hmem : (⟨A, C⟩ : EisensteinInt) ∈ eisSet p) :
    quadZ B ⟨A, C⟩ = (legendreSym p B : EisensteinInt) := by
  have hp : p.Prime := Fact.out
  have hp7 := eis_seven_le_of_mod_three_one p hp1
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  unfold quadZ
  rw [(eis_mem_set.mp hmem).1, Int.natAbs_natCast,
    if_pos (by omega : (p : ℤ) % 2 = 1), jacobiSym.legendreSym.to_jacobiSym p B]

lemma quadZ_ne_zero {B : ℤ} {z : EisensteinInt} (h : quadZ B z ≠ 0) :
    z.norm % 2 = 1 ∧ B.gcd (z.norm.natAbs : ℤ) = 1 := by
  unfold quadZ at h
  by_cases hm : z.norm % 2 = 1
  · rw [if_pos hm] at h
    refine ⟨hm, ?_⟩
    by_contra hgcd
    have hz0 : z.norm.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by omega)
    have hj0 : jacobiSym B z.norm.natAbs = 0 :=
      jacobiSym.eq_zero_iff.mpr ⟨hz0, hgcd⟩
    rw [hj0, Int.cast_zero] at h
    exact h rfl
  · rw [if_neg hm] at h
    exact absurd rfl h

/-- Full sextic primary character `ε_B(α) = quadZ B α * eisCub (4 * B) α` for `y² = x³ + B`. -/
noncomputable def epsSextic (B : ℤ) (α : EisensteinInt) : EisensteinInt :=
  quadZ B α * eisCub (4 * B) α

def eisPsi (ε : EisensteinInt → EisensteinInt) (α : EisensteinInt) : EisensteinInt :=
  ε α * α

noncomputable def eisCoeff (ε : EisensteinInt → EisensteinInt) (n : ℕ) : ℤ :=
  (eisTwistSum (eisPsi ε) n).a

lemma eisIsTwist_epsSextic {B : ℤ} (hB : B ≠ 0) : eisIsTwist (eisPsi (epsSextic B)) := by
  have h4B : 4 * B ≠ 0 := mul_ne_zero (by norm_num) hB
  have hcub := eisCubGood_cub (4 * B) h4B
  refine ⟨?_, ?_, ?_⟩
  · unfold eisPsi epsSextic
    rw [quadZ_one, hcub.one, mul_one, mul_one]
  · intro α β ha hb hc hd
    unfold eisPsi epsSextic
    rw [quadZ_mul, hcub.mul α β ha hb hc hd]
    ring
  · intro α ha hb
    unfold eisPsi epsSextic
    rw [quadZ_conj, hcub.conj α ha hb, conj_mul, conj_mul]

lemma epsSextic_periodic (B u v k : ℤ) :
    epsSextic B ⟨u + ((36 * B.natAbs : ℕ) : ℤ) * k, v⟩ = epsSextic B ⟨u, v⟩ ∧
      epsSextic B ⟨u, v + ((36 * B.natAbs : ℕ) : ℤ) * k⟩ = epsSextic B ⟨u, v⟩ := by
  have h4 : (4 * (B.natAbs : ℤ)) ∣ ((36 * B.natAbs : ℕ) : ℤ) * k :=
    ⟨9 * k, by push_cast; ring⟩
  have h9 : (9 * ((4 * B).natAbs : ℤ)) ∣ ((36 * B.natAbs : ℕ) : ℤ) * k := by
    have h4abs : (4 * B).natAbs = 4 * B.natAbs := by rw [Int.natAbs_mul]; rfl
    rw [h4abs]
    exact ⟨k, by push_cast; ring⟩
  obtain ⟨q1, q2⟩ := quadZ_periodic B u v _ h4
  obtain ⟨c1, c2⟩ := eisCub_periodic (4 * B) u v _ h9
  unfold epsSextic
  exact ⟨by rw [q1, c1], by rw [q2, c2]⟩

lemma eisCoeff_one {B : ℤ} (hB : B ≠ 0) : eisCoeff (epsSextic B) 1 = 1 := by
  unfold eisCoeff
  rw [eisTwistSum_one (eisIsTwist_epsSextic hB), one_a]

lemma eisCoeff_eq_zero_of_mod_three (B : ℤ) {n : ℕ} (h : n % 3 ≠ 1) :
    eisCoeff (epsSextic B) n = 0 := by
  unfold eisCoeff
  rw [eisTwistSum_eq_zero _ h, zero_a]

lemma eisCoeff_mul {B : ℤ} (hB : B ≠ 0) {m n : ℕ} (h : m.Coprime n) :
    eisCoeff (epsSextic B) (m * n) = eisCoeff (epsSextic B) m * eisCoeff (epsSextic B) n := by
  have hψ := eisIsTwist_epsSextic hB
  unfold eisCoeff
  rw [eisTwistSum_mul hψ h, mul_a, eisTwistSum_b hψ m, eisTwistSum_b hψ n]
  ring

lemma eisCoeff_bad_prime_pow {B : ℤ} (hB : B ≠ 0) {p : ℕ} (hp : p.Prime)
    (hbad : p = 2 ∨ p = 3 ∨ (p : ℤ) ∣ B) (r : ℕ) :
    eisCoeff (epsSextic B) (p ^ (r + 1)) = 0 := by
  have hψ := eisIsTwist_epsSextic hB
  by_cases hp3 : p = 3
  · subst hp3
    apply eisCoeff_eq_zero_of_mod_three
    rw [pow_succ]
    omega
  rcases eis_mod_three hp hp3 with hp1 | hp2
  · have hp2_ne : p ≠ 2 := by omega
    have hpB : (p : ℤ) ∣ B := by
      rcases hbad with rfl | rfl | hd
      · omega
      · omega
      · exact hd
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨ζ, hζ1, hζ⟩ := exists_zeta3 hp1
    have hw := neg_jacobi3_mem_eisSet hp1 hζ1 hζ
    have hq0 : quadZ B (-jacobi3 p ζ) = 0 := by
      have hmem : (⟨(-jacobi3 p ζ).a, (-jacobi3 p ζ).b⟩ : EisensteinInt) ∈ eisSet p := hw
      have h := quadZ_split B hp1 hmem
      rwa [(legendreSym.eq_zero_iff p B).mpr
        ((ZMod.intCast_zmod_eq_zero_iff_dvd B p).mpr hpB), Int.cast_zero] at h
    have hpsi0 : eisPsi (epsSextic B) (-jacobi3 p ζ) = 0 := by
      unfold eisPsi epsSextic
      rw [hq0, zero_mul, zero_mul]
    unfold eisCoeff
    rw [eisTwistSum_split_pow_eq_zero hψ hp hw hpsi0 r, zero_a]
  · have h2_or_B : p = 2 ∨ (p : ℤ) ∣ B := by
      rcases hbad with rfl | rfl | hd
      · exact Or.inl rfl
      · exact absurd rfl hp3
      · exact Or.inr hd
    have hq0 : quadZ B (-(p : EisensteinInt)) = 0 := (quadZ_inert B hp).1 h2_or_B
    have hpsi0 : eisPsi (epsSextic B) (-(p : EisensteinInt)) = 0 := by
      unfold eisPsi epsSextic; rw [hq0, zero_mul, zero_mul]
    have hall : ∀ k : ℕ, eisTwistSum (eisPsi (epsSextic B)) (p ^ (k + 1)) = 0 := by
      intro k
      induction k using Nat.twoStepInduction with
      | zero => rw [zero_add, pow_one]; exact eisTwistSum_eq_zero _ (by omega)
      | one => rw [eisTwistSum_inert hψ hp hp2 0, hpsi0, zero_mul]
      | more k _ _ => rw [eisTwistSum_inert hψ hp hp2 (k + 1), hpsi0, zero_mul]
    unfold eisCoeff
    rw [hall r, zero_a]

lemma eisCoeff_good_prime_pow {B : ℤ} (hB : B ≠ 0) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hpB : ¬ (p : ℤ) ∣ B) (r : ℕ) :
    eisCoeff (epsSextic B) (p ^ (r + 2)) =
      eisCoeff (epsSextic B) p * eisCoeff (epsSextic B) (p ^ (r + 1)) -
        (p : ℤ) * eisCoeff (epsSextic B) (p ^ r) := by
  have hψ := eisIsTwist_epsSextic hB
  have h4B : 4 * B ≠ 0 := mul_ne_zero (by norm_num) hB
  have hcub := eisCubGood_cub (4 * B) h4B
  have hp4B : ¬ (p : ℤ) ∣ 4 * B := by
    intro hd
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h4 | hB'
    · have h4' : p ∣ 2 ^ 2 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h4)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h4'))
    · exact hpB hB'
  rcases eis_mod_three hp hp3 with hp1 | hpmod2
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨ζ₀, hζ₀1, hζ₀⟩ := exists_zeta3 hp1
    let w := -jacobi3 p ζ₀
    have hw : w ∈ eisSet p := neg_jacobi3_mem_eisSet hp1 hζ₀1 hζ₀
    have hmem : (⟨w.a, w.b⟩ : EisensteinInt) ∈ eisSet p := hw
    obtain ⟨ζ, hζ1, hζ, hACζ⟩ := eis_exists_zeta_of_mem_eisSet p hp1 hmem
    have hBZ : (B : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h4BZ : ((4 * B : ℤ) : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hq_norm : quadZ B w * (quadZ B w).conj = 1 := by
      have hqw : quadZ B w = (legendreSym p B : EisensteinInt) := quadZ_split B hp1 hmem
      rw [hqw, conj_intCast, ← Int.cast_mul, ← sq, legendreSym.sq_one p hBZ, Int.cast_one]
    have hc_norm : eisCub (4 * B) w * (eisCub (4 * B) w).conj = 1 := by
      have hcw : eisCub (4 * B) w = chi3F p ζ ((4 * B : ℤ) : ZMod p) :=
        (hcub.split p hp1 w.a w.b hmem ζ hζ1 hζ hACζ).2 hp4B
      rw [hcw]
      exact chi3F_norm_eq_one hp1 hζ1 hζ h4BZ
    have hw_norm : w * w.conj = (p : EisensteinInt) := by
      rw [mul_conj, (eis_mem_set.mp hw).1, Int.cast_natCast]
    have hpsi_norm : eisPsi (epsSextic B) w * (eisPsi (epsSextic B) w).conj =
        (p : EisensteinInt) := by
      unfold eisPsi epsSextic
      rw [conj_mul, conj_mul]
      calc (quadZ B w * eisCub (4 * B) w * w) *
            ((quadZ B w).conj * (eisCub (4 * B) w).conj * w.conj)
          = (quadZ B w * (quadZ B w).conj) *
              (eisCub (4 * B) w * (eisCub (4 * B) w).conj) * (w * w.conj) := by ring
        _ = (p : EisensteinInt) := by rw [hq_norm, hc_norm, hw_norm, one_mul, one_mul]
    have hrec := eisTwistSum_split_rec hψ hp hw r
    rw [hpsi_norm, ← eisTwistSum_split_prime hψ hp hw,
      eisTwistSum_eq_intCast hψ (p ^ (r + 2)),
      eisTwistSum_eq_intCast hψ p,
      eisTwistSum_eq_intCast hψ (p ^ (r + 1)),
      eisTwistSum_eq_intCast hψ (p ^ r)] at hrec
    have ha := congrArg EisensteinInt.a hrec
    simp only [intCast_a, sub_a, mul_a, intCast_b, natCast_a, natCast_b] at ha
    unfold eisCoeff
    linarith
  · have h0 : eisCoeff (epsSextic B) p = 0 := eisCoeff_eq_zero_of_mod_three B (by omega)
    have h1 : eisPsi (epsSextic B) (-(p : EisensteinInt)) = -(p : EisensteinInt) := by
      unfold eisPsi epsSextic
      rw [(quadZ_inert B hp).2 hp2 hpB, (hcub.inert p hp hpmod2).2 hp4B, one_mul, one_mul]
    rw [h0, zero_mul, zero_sub]
    have hinert := eisTwistSum_inert hψ hp hpmod2 r
    rw [h1, eisTwistSum_eq_intCast hψ (p ^ (r + 2)), eisTwistSum_eq_intCast hψ (p ^ r)] at hinert
    have ha := congrArg EisensteinInt.a hinert
    simp only [intCast_a, mul_a, neg_a, neg_b, natCast_a, natCast_b, intCast_b] at ha
    unfold eisCoeff
    linarith

lemma eisCoeff_good_prime_trace {B : ℤ} (hB : B ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hpB : ¬ (p : ℤ) ∣ B) :
    (p : ℤ) + 1 - (Nat.card (((⟨0, 0, 0, 0, B⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine).Point : ℤ) =
      eisCoeff (epsSextic B) p := by
  have hp : p.Prime := Fact.out
  have hψ := eisIsTwist_epsSextic hB
  have h4B : 4 * B ≠ 0 := mul_ne_zero (by norm_num) hB
  have hcub := eisCubGood_cub (4 * B) h4B
  have hp4B : ¬ (p : ℤ) ∣ 4 * B := by
    intro hd
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h4 | hB'
    · have h4' : p ∣ 2 ^ 2 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h4)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h4'))
    · exact hpB hB'
  rcases eis_mod_three hp hp3 with hp1 | hpmod2
  · obtain ⟨ζ₀, hζ₀1, hζ₀⟩ := exists_zeta3 hp1
    let w := -jacobi3 p ζ₀
    have hw : w ∈ eisSet p := neg_jacobi3_mem_eisSet hp1 hζ₀1 hζ₀
    have hmem : (⟨w.a, w.b⟩ : EisensteinInt) ∈ eisSet p := hw
    obtain ⟨ζ, hζ1, hζ, hACζ⟩ := eis_exists_zeta_of_mem_eisSet p hp1 hmem
    have hw_eq : -jacobi3 p ζ = w := neg_jacobi3_eq_of_mem_eisSet p hp1 hmem hζ1 hζ hACζ
    rw [card_point_short_split_gen hp2 hp3 hp1 hpB hζ1 hζ, hw_eq]
    unfold eisCoeff
    rw [eisTwistSum_split_prime hψ hp hw]
    unfold eisPsi epsSextic
    have hqw : quadZ B w = (legendreSym p B : EisensteinInt) := quadZ_split B hp1 hmem
    have hcw : eisCub (4 * B) w = chi3F p ζ ((4 * B : ℤ) : ZMod p) :=
      (hcub.split p hp1 w.a w.b hmem ζ hζ1 hζ hACζ).2 hp4B
    rw [hqw, hcw]
  · rw [card_point_short_inert hp2 hp3 hpmod2 hpB,
      eisCoeff_eq_zero_of_mod_three B (by omega)]
    ring

/- ### 4. 6-Unit Decomposition, Quotient `MulChar`, and `main_of_theta3` -/

def IsU6 (u : EisensteinInt) : Prop :=
  u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ ∨ u = ⟨1, 1⟩ ∨ u = ⟨-1, -1⟩

lemma isU6_mul {u v : EisensteinInt} (hu : IsU6 u) (hv : IsU6 v) : IsU6 (u * v) := by
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold IsU6 <;> decide

lemma isU6_conj_mul {u : EisensteinInt} (hu : IsU6 u) : u.conj * u = 1 := by
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma isU6_mul_conj {u : EisensteinInt} (hu : IsU6 u) : u * u.conj = 1 := by
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma isU6_norm {u : EisensteinInt} (hu : IsU6 u) : u.norm = 1 := by
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def unitPart3 (z : EisensteinInt) : EisensteinInt :=
  if z.a % 3 = 1 ∧ z.b % 3 = 0 then ⟨1, 0⟩
  else if z.a % 3 = 2 ∧ z.b % 3 = 0 then ⟨-1, 0⟩
  else if z.a % 3 = 0 ∧ z.b % 3 = 1 then ⟨0, 1⟩
  else if z.a % 3 = 0 ∧ z.b % 3 = 2 then ⟨0, -1⟩
  else if z.a % 3 = 1 ∧ z.b % 3 = 1 then ⟨1, 1⟩
  else if z.a % 3 = 2 ∧ z.b % 3 = 2 then ⟨-1, -1⟩
  else 0

lemma unitPart3_ramified {z : EisensteinInt} (h : (z.a + z.b) % 3 = 0) : unitPart3 z = 0 := by
  unfold unitPart3
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega)]

lemma unitPart3_unit_mul {u α : EisensteinInt} (hu : IsU6 u) (h1 : α.a % 3 = 1)
    (h2 : α.b % 3 = 0) : unitPart3 (u * α) = u := by
  unfold unitPart3
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [mul_a, mul_b]; rw [if_pos (by omega)]
  · simp only [mul_a, mul_b]; rw [if_neg (by omega), if_pos (by omega)]
  · simp only [mul_a, mul_b]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · simp only [mul_a, mul_b]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · simp only [mul_a, mul_b]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega)]
  · simp only [mul_a, mul_b]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos (by omega)]

lemma unitPart3_unramified {z : EisensteinInt} (h : (z.a + z.b) % 3 ≠ 0) :
    IsU6 (unitPart3 z) ∧ ((unitPart3 z).conj * z).a % 3 = 1 ∧
      ((unitPart3 z).conj * z).b % 3 = 0 := by
  unfold unitPart3
  by_cases h1 : z.a % 3 = 1 ∧ z.b % 3 = 0
  · rw [if_pos h1]
    exact ⟨Or.inl rfl, by simp; omega, by simp; omega⟩
  rw [if_neg h1]
  by_cases h2 : z.a % 3 = 2 ∧ z.b % 3 = 0
  · rw [if_pos h2]
    exact ⟨Or.inr (Or.inl rfl), by simp; omega, by simp; omega⟩
  rw [if_neg h2]
  by_cases h3 : z.a % 3 = 0 ∧ z.b % 3 = 1
  · rw [if_pos h3]
    exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp; omega, by simp; omega⟩
  rw [if_neg h3]
  by_cases h4 : z.a % 3 = 0 ∧ z.b % 3 = 2
  · rw [if_pos h4]
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by simp; omega, by simp; omega⟩
  rw [if_neg h4]
  by_cases h5 : z.a % 3 = 1 ∧ z.b % 3 = 1
  · rw [if_pos h5]
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by simp; omega, by simp; omega⟩
  rw [if_neg h5]
  by_cases h6 : z.a % 3 = 2 ∧ z.b % 3 = 2
  · rw [if_pos h6]
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by simp; omega, by simp; omega⟩
  exfalso
  omega

lemma exists_unit6_mul {z : EisensteinInt} (h : (z.a + z.b) % 3 ≠ 0) :
    ∃ u α : EisensteinInt, IsU6 u ∧ α.a % 3 = 1 ∧ α.b % 3 = 0 ∧ z = u * α := by
  obtain ⟨hu, h1, h2⟩ := unitPart3_unramified h
  refine ⟨unitPart3 z, (unitPart3 z).conj * z, hu, h1, h2, ?_⟩
  rw [← mul_assoc, isU6_mul_conj hu, one_mul]

lemma ramified_mul_left {z w : EisensteinInt} (h : (z.a + z.b) % 3 = 0) :
    ((z * w).a + (z * w).b) % 3 = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, z.a + z.b = 3 * t := ⟨(z.a + z.b) / 3, by omega⟩
  have e : (z * w).a + (z * w).b = 3 * (t * (w.a + w.b) - z.b * w.b) := by
    simp only [mul_a, mul_b]
    linear_combination (w.a + w.b) * ht
  rw [e]
  exact Int.mul_emod_right 3 _

def chiZ3 (ε : EisensteinInt → EisensteinInt) (z : EisensteinInt) : EisensteinInt :=
  (unitPart3 z).conj * ε ((unitPart3 z).conj * z)

lemma chiZ3_ramified (ε : EisensteinInt → EisensteinInt) {z : EisensteinInt}
    (h : (z.a + z.b) % 3 = 0) : chiZ3 ε z = 0 := by
  unfold chiZ3
  rw [unitPart3_ramified h, conj_zero, zero_mul]

lemma chiZ3_unit_mul (ε : EisensteinInt → EisensteinInt) {u α : EisensteinInt}
    (hu : IsU6 u) (h1 : α.a % 3 = 1) (h2 : α.b % 3 = 0) :
    chiZ3 ε (u * α) = u.conj * ε α := by
  unfold chiZ3
  rw [unitPart3_unit_mul hu h1 h2, ← mul_assoc, isU6_conj_mul hu, one_mul]

lemma chiZ3_one {ε : EisensteinInt → EisensteinInt} (hone : ε 1 = 1) : chiZ3 ε 1 = 1 := by
  have h := chiZ3_unit_mul ε (u := 1) (α := 1) (Or.inl rfl) rfl rfl
  rw [one_mul, conj_one, one_mul, hone] at h
  exact h

lemma chiZ3_mul {ε : EisensteinInt → EisensteinInt}
    (hmul : ∀ α β : EisensteinInt, α.a % 3 = 1 → α.b % 3 = 0 → β.a % 3 = 1 → β.b % 3 = 0 →
      ε (α * β) = ε α * ε β)
    (z w : EisensteinInt) : chiZ3 ε (z * w) = chiZ3 ε z * chiZ3 ε w := by
  by_cases hz : (z.a + z.b) % 3 = 0
  · rw [chiZ3_ramified ε hz, chiZ3_ramified ε (ramified_mul_left hz), zero_mul]
  by_cases hw : (w.a + w.b) % 3 = 0
  · rw [chiZ3_ramified ε hw, mul_comm z w, chiZ3_ramified ε (ramified_mul_left hw), mul_zero]
  obtain ⟨u, α, hu, h1, h2, rfl⟩ := exists_unit6_mul hz
  obtain ⟨v, β, hv, k1, k2, rfl⟩ := exists_unit6_mul hw
  have hprod := eis_mod_mul h1 h2 k1 k2
  have e : u * α * (v * β) = (u * v) * (α * β) := by ring
  rw [e, chiZ3_unit_mul ε (isU6_mul hu hv) (by rw [mul_a]; exact hprod.1)
    (by rw [mul_b]; exact hprod.2), chiZ3_unit_mul ε hu h1 h2, chiZ3_unit_mul ε hv k1 k2,
    hmul α β h1 h2 k1 k2, conj_mul]
  ring

lemma chiZ3_congr {ε : EisensteinInt → EisensteinInt} {m : ℕ} (h3 : 3 ∣ m)
    (hper : ∀ x y k : ℤ, ε ⟨x + m * k, y⟩ = ε ⟨x, y⟩ ∧ ε ⟨x, y + m * k⟩ = ε ⟨x, y⟩)
    {z z' : EisensteinInt} (h : (m : EisensteinInt) ∣ z - z') : chiZ3 ε z = chiZ3 ε z' := by
  obtain ⟨w, hw⟩ := h
  have ha : z.a = z'.a + (m : ℤ) * w.a := by
    have h1 := congrArg EisensteinInt.a hw
    simp only [sub_a, mul_a, natCast_a, natCast_b] at h1
    linarith
  have hb : z.b = z'.b + (m : ℤ) * w.b := by
    have h1 := congrArg EisensteinInt.b hw
    simp only [sub_b, mul_b, natCast_a, natCast_b] at h1
    linarith
  have key : ∀ x y s t : ℤ, ε ⟨x + (m : ℤ) * s, y + (m : ℤ) * t⟩ = ε ⟨x, y⟩ := fun x y s t ↦ by
    rw [(hper _ _ s).1, (hper _ _ t).2]
  obtain ⟨c, hc⟩ := h3
  have hmc : (m : ℤ) = 3 * (c : ℤ) := by exact_mod_cast hc
  have hu : unitPart3 z = unitPart3 z' := by
    unfold unitPart3
    have e1 : z.a % 3 = z'.a % 3 := by rw [ha, hmc, mul_assoc]; omega
    have e2 : z.b % 3 = z'.b % 3 := by rw [hb, hmc, mul_assoc]; omega
    rw [e1, e2]
  unfold chiZ3
  rw [hu]
  congr 1
  generalize (unitPart3 z').conj = v
  have hz : v * z = ⟨(v * z').a + (m : ℤ) * (v * w).a, (v * z').b + (m : ℤ) * (v * w).b⟩ := by
    refine EisensteinInt.ext ?_ ?_
    · simp only [mul_a]; rw [ha, hb]; ring
    · simp only [mul_b]; rw [ha, hb]; ring
  rw [hz, key]

noncomputable def eisOmegaC : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2

lemma eisOmegaC_sq : eisOmegaC ^ 2 + eisOmegaC + 1 = 0 := by
  unfold eisOmegaC
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (1 / 4 : ℂ) * Complex.I ^ 2 * h3 + (3 / 4 : ℂ) * hI

noncomputable def eisToComplex : EisensteinInt →+* ℂ := eisHom eisOmegaC eisOmegaC_sq

lemma eisToComplex_inj : Function.Injective eisToComplex := by
  intro z w h
  have hsub : eisToComplex (z - w) = 0 := by rw [map_sub, h, sub_self]
  unfold eisToComplex eisHom eisOmegaC at hsub
  simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hsub
  have him : (0 : ℂ).im = 0 := Complex.zero_im
  rw [← hsub] at him
  have heq : (((z - w).a : ℂ) + ((z - w).b : ℂ) * ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2)) =
      ((((z - w).a : ℝ) - ((z - w).b : ℝ) / 2 : ℝ) : ℂ) +
        Complex.I * ((((z - w).b : ℝ) * Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [heq, Complex.add_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re, zero_add] at him
  have hsqrt : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hbR : ((z - w).b : ℝ) = 0 := by
    have : ((z - w).b : ℝ) * Real.sqrt 3 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hsqrt
  have hb : (z - w).b = 0 := Int.cast_eq_zero.mp hbR
  have hre : (0 : ℂ).re = 0 := Complex.zero_re
  rw [← hsub, heq, Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im,
    neg_zero, add_zero, hbR] at hre
  have haR : ((z - w).a : ℝ) = 0 := by linarith
  have ha : (z - w).a = 0 := Int.cast_eq_zero.mp haR
  exact sub_eq_zero.mp (EisensteinInt.ext ha hb)

lemma isUnit_mk3 {m : ℕ} {z : EisensteinInt} (h : IsCoprime z.norm (m : ℤ)) :
    IsUnit (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt)) z) := by
  obtain ⟨s, t, hst⟩ := h
  refine IsUnit.of_mul_eq_one
    (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt))
      ((s : EisensteinInt) * z.conj)) ?_
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} :
    Set EisensteinInt))), Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨-(t : EisensteinInt), ?_⟩
  have hn : z * z.conj = ((z.norm : ℤ) : EisensteinInt) := mul_conj z
  have hst' : (s : EisensteinInt) * ((z.norm : ℤ) : EisensteinInt) +
      (t : EisensteinInt) * (m : EisensteinInt) = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → EisensteinInt) hst
  linear_combination (s : EisensteinInt) * hn + hst'

lemma not_dvd_of_isUnit_mk3 {m : ℕ} {k : ℤ}
    (h : IsUnit (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt))
      (k : EisensteinInt))) (d : ℤ) (hdm : d ∣ (m : ℤ)) (hdk : d ∣ k) : IsUnit d := by
  obtain ⟨b, hb⟩ := h.exists_right_inv
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} :
    Set EisensteinInt))), Ideal.Quotient.eq, Ideal.mem_span_singleton] at hb
  obtain ⟨c, hc⟩ := hb
  have h1 := congrArg EisensteinInt.a hc
  simp only [sub_a, mul_a, natCast_a, natCast_b, intCast_a, intCast_b, one_a] at h1
  obtain ⟨d1, rfl⟩ := hdk
  obtain ⟨d2, hd2⟩ := hdm
  rw [hd2] at h1
  exact isUnit_of_dvd_one ⟨d1 * w.a - d2 * c.a, by linarith⟩

noncomputable def chi3Fun (ε : EisensteinInt → EisensteinInt) (m : ℕ)
    (x : EisensteinInt ⧸ Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt)) : ℂ :=
  eisToComplex (chiZ3 ε (Quotient.out x))

lemma chi3Fun_mk {ε : EisensteinInt → EisensteinInt} {m : ℕ} (h3 : 3 ∣ m)
    (hper : ∀ x y k : ℤ, ε ⟨x + m * k, y⟩ = ε ⟨x, y⟩ ∧ ε ⟨x, y + m * k⟩ = ε ⟨x, y⟩)
    (z : EisensteinInt) :
    chi3Fun ε m (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt)) z) =
      eisToComplex (chiZ3 ε z) := by
  unfold chi3Fun
  congr 1
  apply chiZ3_congr h3 hper
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, Ideal.Quotient.mk_out]

noncomputable def chi3Mod {ε : EisensteinInt → EisensteinInt} (hone : ε 1 = 1)
    (hmul : ∀ α β : EisensteinInt, α.a % 3 = 1 → α.b % 3 = 0 → β.a % 3 = 1 → β.b % 3 = 0 →
      ε (α * β) = ε α * ε β)
    {m : ℕ} (h3 : 3 ∣ m)
    (hper : ∀ x y k : ℤ, ε ⟨x + m * k, y⟩ = ε ⟨x, y⟩ ∧ ε ⟨x, y + m * k⟩ = ε ⟨x, y⟩)
    (hnon : ∀ z : EisensteinInt, chiZ3 ε z ≠ 0 →
      IsUnit (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt)) z)) :
    MulChar (EisensteinInt ⧸ Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt)) ℂ where
  toFun := chi3Fun ε m
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt))),
      chi3Fun_mk h3 hper, chiZ3_one hone, map_one]
  map_mul' x y := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, chi3Fun_mk h3 hper, chi3Fun_mk h3 hper, chi3Fun_mk h3 hper,
      chiZ3_mul hmul, map_mul]
  map_nonunit' x hx := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    show chi3Fun ε m _ = 0
    rw [chi3Fun_mk h3 hper]
    by_contra h0
    exact hx (hnon z (fun h ↦ h0 (by rw [h, map_zero])))

/-- Six-unit projection identity: `∑_{u ∈ μ₆} ū * (2 (u α).a - (u α).b) = 6 * α` in `ℤ[ω]`. -/
lemma sum_units_proj_eq_six_mul (α : EisensteinInt) :
    (({⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨-1, -1⟩} : Finset EisensteinInt).sum
      fun u ↦ u.conj * ((2 * (u * α).a - (u * α).b : ℤ) : EisensteinInt)) =
      (6 : EisensteinInt) * α := by
  have hn1 : (⟨1, 0⟩ : EisensteinInt) ∉
      ({⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨-1, -1⟩} : Finset EisensteinInt) := by decide
  have hn2 : (⟨-1, 0⟩ : EisensteinInt) ∉
      ({⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨-1, -1⟩} : Finset EisensteinInt) := by decide
  have hn3 : (⟨0, 1⟩ : EisensteinInt) ∉
      ({⟨0, -1⟩, ⟨1, 1⟩, ⟨-1, -1⟩} : Finset EisensteinInt) := by decide
  have hn4 : (⟨0, -1⟩ : EisensteinInt) ∉
      ({⟨1, 1⟩, ⟨-1, -1⟩} : Finset EisensteinInt) := by decide
  have hn5 : (⟨1, 1⟩ : EisensteinInt) ∉ ({⟨-1, -1⟩} : Finset EisensteinInt) := by decide
  rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_insert hn3,
    Finset.sum_insert hn4, Finset.sum_insert hn5, Finset.sum_singleton]
  refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)

lemma tsum_chiZ3_div_six {B : ℤ} (hB : B ≠ 0) (n : ℕ) :
    (∑' z : EisensteinInt, if z.norm = (n : ℤ) then
      eisToComplex (chiZ3 (epsSextic B) z) * ((2 * z.a - z.b : ℤ) : ℂ) else 0) / 6 =
      ((eisCoeff (epsSextic B) n : ℤ) : ℂ) := by
  classical
  let U : Finset EisensteinInt := {⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨-1, -1⟩}
  have hUmem : ∀ u, u ∈ U ↔ IsU6 u := fun u ↦ by
    simp only [U, Finset.mem_insert, Finset.mem_singleton, IsU6]
  have hsupp : ∀ z ∉ (U ×ˢ eisSet n).image (fun p : EisensteinInt × EisensteinInt ↦ p.1 * p.2),
      (if z.norm = (n : ℤ) then
        eisToComplex (chiZ3 (epsSextic B) z) * ((2 * z.a - z.b : ℤ) : ℂ) else 0) = 0 := by
    intro z hz
    by_cases hn : z.norm = (n : ℤ)
    · rw [if_pos hn]
      by_cases hram : (z.a + z.b) % 3 = 0
      · rw [chiZ3_ramified _ hram, map_zero, zero_mul]
      · exfalso
        obtain ⟨u, α, hu, h1, h2, rfl⟩ := exists_unit6_mul hram
        apply hz
        rw [Finset.mem_image]
        refine ⟨(u, α), Finset.mem_product.mpr ⟨(hUmem u).mpr hu,
          eis_mem_set.mpr ⟨?_, h1, h2⟩⟩, rfl⟩
        rw [EisensteinInt.norm_mul, isU6_norm hu, one_mul] at hn
        exact hn
    · rw [if_neg hn]
  have hinj : Set.InjOn (fun p : EisensteinInt × EisensteinInt ↦ p.1 * p.2)
      ((U ×ˢ eisSet n : Finset (EisensteinInt × EisensteinInt)) :
        Set (EisensteinInt × EisensteinInt)) := by
    rintro ⟨u, α⟩ hp ⟨u', α'⟩ hp' he
    rw [Finset.mem_coe, Finset.mem_product] at hp hp'
    have hα := eis_mem_set.mp hp.2
    have hα' := eis_mem_set.mp hp'.2
    have hu := (hUmem u).mp hp.1
    have hu' := (hUmem u').mp hp'.1
    have he' : u * α = u' * α' := he
    have e1 : u = u' := by
      rw [← unitPart3_unit_mul hu hα.2.1 hα.2.2, he', unitPart3_unit_mul hu' hα'.2.1 hα'.2.2]
    subst e1
    have hu0 : u ≠ 0 := fun h0 ↦ by
      have := isU6_norm hu; rw [h0, norm_zero] at this; exact zero_ne_one this
    exact Prod.ext rfl (mul_left_cancel₀ hu0 he')
  have hinner : ∀ α ∈ eisSet n, ∑ u ∈ U,
      (if (u * α).norm = (n : ℤ) then
        eisToComplex (chiZ3 (epsSextic B) (u * α)) *
          ((2 * (u * α).a - (u * α).b : ℤ) : ℂ) else 0) =
      6 * eisToComplex (eisPsi (epsSextic B) α) := by
    intro α hα
    have hα' := eis_mem_set.mp hα
    have hterm : ∀ u ∈ U,
        (if (u * α).norm = (n : ℤ) then
          eisToComplex (chiZ3 (epsSextic B) (u * α)) *
            ((2 * (u * α).a - (u * α).b : ℤ) : ℂ) else 0) =
        eisToComplex (epsSextic B α *
          (u.conj * ((2 * (u * α).a - (u * α).b : ℤ) : EisensteinInt))) := by
      intro u hu
      have hu' := (hUmem u).mp hu
      rw [if_pos (by rw [EisensteinInt.norm_mul, isU6_norm hu', one_mul]; exact hα'.1),
        chiZ3_unit_mul (epsSextic B) hu' hα'.2.1 hα'.2.2,
        ← map_intCast eisToComplex (2 * (u * α).a - (u * α).b), ← map_mul]
      congr 1
      ring
    rw [Finset.sum_congr rfl hterm, ← map_sum, ← Finset.mul_sum]
    dsimp only [U]
    rw [sum_units_proj_eq_six_mul α]
    have e : epsSextic B α * ((6 : EisensteinInt) * α) =
        (6 : EisensteinInt) * eisPsi (epsSextic B) α := by unfold eisPsi; ring
    rw [e, map_mul, map_ofNat]
  rw [tsum_eq_sum hsupp, Finset.sum_image hinj, Finset.sum_product_right,
    Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← map_sum,
    mul_div_cancel_left₀ _ (by norm_num : (6 : ℂ) ≠ 0)]
  change eisToComplex (eisTwistSum (eisPsi (epsSextic B)) n) = _
  rw [eisTwistSum_eq_intCast (eisIsTwist_epsSextic hB) n, map_intCast]
  rfl

/-- **Modularity of `y² = x³ + B` (`∀ B ≠ 0`)**, given the diagonal Eisenstein theta theorem
`theta3_level`. -/
theorem main_of_theta3
    (theta3 : ∀ (m : ℕ), 0 < m → 6 ∣ m →
      ∀ χ : MulChar (EisensteinInt ⧸ Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt)) ℂ,
      (∀ k : ℤ, IsUnit (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} :
          Set EisensteinInt)) (k : EisensteinInt)) →
        χ (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt))
          (k : EisensteinInt)) = if k % 3 = 1 then 1 else -1) →
      ∃ N : ℕ, 0 < N ∧ (∀ p : ℕ, p.Prime → (p ∣ N ↔ p ∣ m)) ∧
        ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
          ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n =
            (∑' z : EisensteinInt, if z.norm = (n : ℤ) then
              χ (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt)) z) *
                ((2 * z.a - z.b : ℤ) : ℂ) else 0) / 6) :
    LaplaceCMModel.H1 := by
  intro B hB
  have h4B : 4 * B ≠ 0 := mul_ne_zero (by norm_num) hB
  have hcub := eisCubGood_cub (4 * B) h4B
  have hone : epsSextic B 1 = 1 := by
    unfold epsSextic; rw [quadZ_one, hcub.one, one_mul]
  have hmul : ∀ α β : EisensteinInt, α.a % 3 = 1 → α.b % 3 = 0 → β.a % 3 = 1 → β.b % 3 = 0 →
      epsSextic B (α * β) = epsSextic B α * epsSextic B β := fun α β ha hb hc hd ↦ by
    unfold epsSextic; rw [quadZ_mul, hcub.mul α β ha hb hc hd]; ring
  set m : ℕ := 36 * B.natAbs
  have hm_pos : 0 < m := Nat.mul_pos (by norm_num) (Int.natAbs_pos.mpr hB)
  have h6 : 6 ∣ m := ⟨6 * B.natAbs, by dsimp [m]; ring⟩
  have h3 : 3 ∣ m := (by norm_num : 3 ∣ 6).trans h6
  have hper : ∀ x y k : ℤ,
      epsSextic B ⟨x + (m : ℤ) * k, y⟩ = epsSextic B ⟨x, y⟩ ∧
        epsSextic B ⟨x, y + (m : ℤ) * k⟩ = epsSextic B ⟨x, y⟩ :=
    epsSextic_periodic B
  have hnon : ∀ z : EisensteinInt, chiZ3 (epsSextic B) z ≠ 0 →
      IsUnit (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt)) z) := by
    intro z hz
    by_cases hram : (z.a + z.b) % 3 = 0
    · exact absurd (chiZ3_ramified _ hram) hz
    obtain ⟨u, α, hu, h1, h2, rfl⟩ := exists_unit6_mul hram
    rw [chiZ3_unit_mul _ hu h1 h2] at hz
    have hα : epsSextic B α ≠ 0 := right_ne_zero_of_mul hz
    have hq_ne : quadZ B α ≠ 0 := left_ne_zero_of_mul hα
    obtain ⟨hodd, hgcdB⟩ := quadZ_ne_zero hq_ne
    have hmod3 : α.norm % 3 = 1 := eis_mod_norm h1 h2
    apply isUnit_mk3
    rw [EisensteinInt.norm_mul, isU6_norm hu, one_mul]
    have hcop : Nat.Coprime m α.norm.natAbs := by
      refine Nat.coprime_of_dvd fun p hp hpm hpn ↦ ?_
      have hpnZ : (p : ℤ) ∣ α.norm := Int.natCast_dvd.mpr hpn
      by_cases hp2 : p = 2
      · subst hp2
        obtain ⟨c, hc⟩ := hpnZ; omega
      by_cases hp3 : p = 3
      · subst hp3
        obtain ⟨c, hc⟩ := hpnZ; omega
      rcases (Nat.Prime.dvd_mul hp).mp hpm with h36 | hpB
      · have h36' : p ∣ 2 ^ 2 * 3 ^ 2 := by norm_num; exact h36
        rcases (Nat.Prime.dvd_mul hp).mp h36' with h4 | h9
        · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h4))
        · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h9))
      · have hp_dvd_gcd : p ∣ B.gcd (α.norm.natAbs : ℤ) :=
          Int.dvd_gcd (Int.natCast_dvd.mpr hpB) (Int.natCast_dvd_natCast.mpr hpn)
        rw [hgcdB] at hp_dvd_gcd
        exact hp.one_lt.ne' (Nat.dvd_one.mp hp_dvd_gcd)
    have hcopZ := Nat.Coprime.isCoprime hcop.symm
    rwa [Int.natAbs_of_nonneg (norm_nonneg α)] at hcopZ
  let χ := chi3Mod hone hmul h3 hper hnon
  have hchi : ∀ z : EisensteinInt,
      χ (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt)) z) =
        eisToComplex (chiZ3 (epsSextic B) z) := chi3Fun_mk h3 hper
  have hints : ∀ k : ℤ,
      IsUnit (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt))
        (k : EisensteinInt)) →
      χ (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt))
        (k : EisensteinInt)) = if k % 3 = 1 then 1 else -1 := by
    intro k hk
    have hcop_mk := not_dvd_of_isUnit_mk3 hk
    have hk2 : k % 2 = 1 := by
      by_contra h
      have h2k : (2 : ℤ) ∣ k := by omega
      have h2m : (2 : ℤ) ∣ (m : ℤ) := ⟨18 * (B.natAbs : ℤ), by dsimp [m]; push_cast; ring⟩
      exact absurd (hcop_mk 2 h2m h2k) (by decide)
    have hk3_ndvd : ¬ (3 : ℤ) ∣ k := by
      intro h3k
      have h3m : (3 : ℤ) ∣ (m : ℤ) := ⟨12 * (B.natAbs : ℤ), by dsimp [m]; push_cast; ring⟩
      exact absurd (hcop_mk 3 h3m h3k) (by decide)
    have hcopBk : IsCoprime B k := by
      refine Int.isCoprime_iff_gcd_eq_one.mpr ?_
      by_contra hne1
      obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne1
      have hqB : (q : ℤ) ∣ B := (Int.natCast_dvd_natCast.mpr hqdvd).trans (Int.gcd_dvd_left B k)
      have hqk : (q : ℤ) ∣ k := (Int.natCast_dvd_natCast.mpr hqdvd).trans (Int.gcd_dvd_right B k)
      have hqm : (q : ℤ) ∣ (m : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Dvd.dvd.mul_left (Int.natCast_dvd.mp hqB) 36)
      have hu := hcop_mk q hqm hqk
      exact hq.one_lt.ne' (Nat.isUnit_iff.mp (Int.ofNat_isUnit.mp hu))
    have h4B_ndvd : ∀ n : ℤ, (n = k ∨ n = -k) →
        ∀ q : ℕ, q.Prime → q ≠ 3 → (q : ℤ) ∣ 4 * B → ¬ (q : ℤ) ∣ n := by
      intro n hn q hq _ hq4B hqn
      have hqk : (q : ℤ) ∣ k := by
        rcases hn with rfl | rfl
        · exact hqn
        · exact dvd_neg.mp hqn
      have hqm : (q : ℤ) ∣ (m : ℤ) := by
        rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hq4B with hq4 | hqB
        · have hq4' : q ∣ 2 ^ 2 :=
            Int.natCast_dvd_natCast.mp (by exact_mod_cast hq4 : (q : ℤ) ∣ ((2 ^ 2 : ℕ) : ℤ))
          have hq2 : q = 2 :=
            (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hq4')
          rw [hq2]
          exact ⟨18 * (B.natAbs : ℤ), by dsimp [m]; push_cast; ring⟩
        · exact Int.natCast_dvd_natCast.mpr (Dvd.dvd.mul_left (Int.natCast_dvd.mp hqB) 36)
      have hu := hcop_mk q hqm hqk
      exact hq.one_lt.ne' (Nat.isUnit_iff.mp (Int.ofNat_isUnit.mp hu))
    rw [hchi]
    by_cases hk3 : k % 3 = 1
    · rw [if_pos hk3]
      have h1 := chiZ3_unit_mul (epsSextic B) (u := 1) (α := (k : EisensteinInt))
        (Or.inl rfl) (by simp; exact hk3) (by simp)
      have heps : epsSextic B (k : EisensteinInt) = 1 := by
        unfold epsSextic
        rw [quadZ_intCast hk2 hcopBk, eisCub_intCast (4 * B) (h4B_ndvd k (Or.inl rfl)), one_mul]
      rw [one_mul, conj_one, one_mul, heps] at h1
      rw [h1, map_one]
    · rw [if_neg hk3]
      have hk3_2 : k % 3 = 2 := by omega
      have h1 := chiZ3_unit_mul (epsSextic B) (u := ⟨-1, 0⟩) (α := ((-k : ℤ) : EisensteinInt))
        (Or.inr (Or.inl rfl)) (by simp; omega) (by simp)
      have heps : epsSextic B ((-k : ℤ) : EisensteinInt) = 1 := by
        unfold epsSextic
        rw [quadZ_intCast (by omega : (-k) % 2 = 1) (IsCoprime.neg_right hcopBk),
          eisCub_intCast (4 * B) (h4B_ndvd (-k) (Or.inr rfl)), one_mul]
      have e : (⟨-1, 0⟩ : EisensteinInt) * ((-k : ℤ) : EisensteinInt) = (k : EisensteinInt) := by
        refine EisensteinInt.ext ?_ ?_ <;> simp
      rw [e, heps] at h1
      have hconj : (⟨-1, 0⟩ : EisensteinInt).conj * 1 = -1 := by decide
      rw [h1, hconj, map_neg, map_one]
  obtain ⟨N, hN, hNm, f, hf⟩ := theta3 m hm_pos h6 χ hints
  have ha_eq : ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n =
      ((eisCoeff (epsSextic B) n : ℤ) : ℂ) := by
    intro n
    rw [hf n, ← tsum_chiZ3_div_six hB n]
    congr 2
    funext z
    rw [hchi]
  have hdvd : ∀ p : ℕ, p.Prime → (p ∣ N ↔ p = 2 ∨ p = 3 ∨ (p : ℤ) ∣ B) := by
    intro p hp
    rw [hNm p hp]
    constructor
    · intro hpm
      rcases (Nat.Prime.dvd_mul hp).mp hpm with h36 | hpB
      · have h36' : p ∣ 2 ^ 2 * 3 ^ 2 := by norm_num; exact h36
        rcases (Nat.Prime.dvd_mul hp).mp h36' with h4 | h9
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h4))
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
            (hp.dvd_of_dvd_pow h9)))
      · exact Or.inr (Or.inr (Int.natCast_dvd.mpr hpB))
    · rintro (rfl | rfl | hpB)
      · exact ⟨18 * B.natAbs, by dsimp [m]; ring⟩
      · exact ⟨12 * B.natAbs, by dsimp [m]; ring⟩
      · exact Dvd.dvd.mul_left (Int.natCast_dvd.mp hpB) 36
  refine ⟨⟨0, 0, 0, 0, B⟩, ⟨1, one_smul _ _⟩, N, hN, f, ?_⟩
  intro a
  have ha' : ∀ n : ℕ, a n = ((eisCoeff (epsSextic B) n : ℤ) : ℂ) := ha_eq
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [ha', eisCoeff_one hB, Int.cast_one]
  · intro m₁ m₂ hm₁₂
    rw [ha', ha', ha', eisCoeff_mul hB hm₁₂, Int.cast_mul]
  · intro p r hp hpN
    have hp2 : p ≠ 2 := fun h ↦ hpN ((hdvd p hp).mpr (Or.inl h))
    have hp3 : p ≠ 3 := fun h ↦ hpN ((hdvd p hp).mpr (Or.inr (Or.inl h)))
    have hpB : ¬ (p : ℤ) ∣ B := fun h ↦ hpN ((hdvd p hp).mpr (Or.inr (Or.inr h)))
    rw [ha', ha', ha', ha', eisCoeff_good_prime_pow hB hp hp2 hp3 hpB r]
    push_cast
    ring
  · intro p r hp hpN
    have hbad : p = 2 ∨ p = 3 ∨ (p : ℤ) ∣ B := (hdvd p hp).mp hpN
    rw [ha', ha' (p ^ (r + 1)), eisCoeff_bad_prime_pow hB hp hbad (r + 1),
      eisCoeff_bad_prime_pow hB hp hbad r, Int.cast_zero, mul_zero]
  · intro p hp _ hpN
    have : Fact p.Prime := ⟨hp⟩
    have hp2 : p ≠ 2 := fun h ↦ hpN ((hdvd p hp).mpr (Or.inl h))
    have hp3 : p ≠ 3 := fun h ↦ hpN ((hdvd p hp).mpr (Or.inr (Or.inl h)))
    have hpB : ¬ (p : ℤ) ∣ B := fun h ↦ hpN ((hdvd p hp).mpr (Or.inr (Or.inr h)))
    rw [ha', Nat.card_zmod, eisCoeff_good_prime_trace hB hp2 hp3 hpB]

end DirectWeakBSD_SexticHecke

namespace DirectWeakBSD_Theta3Level

open scoped BigOperators
open Complex Real
open DirectWeakBSD_EisensteinArith
open OMAThetaStep (ee eM FT Per GS ee_add norm_ee eM_add eM_add_mul
  ne_zero_of_im_pos FT_bounded isZero_of_exp_bound det_SL2 smul_rel)
open OMAThetaStep3 (tt3 tt3Dual Th3 Th3Dual norm_tt3 norm_tt3Dual norm_tt3_le
  summable_tt3 summable_tt3Dual summable_Th3 summable_Th3Dual Th3_inversion
  eps3 eps3_mul_self GS_mul_three FT_twist3 Per.twist3 tt3_add_rat tt3Dual_add_rat
  Th3_add_rat Th3_decay Th3Dual_decay four_dvd_of_even_sum differentiableOn_Th3)

/- ### 1. Transformation Under `Γ₀(12 M²)` (`6 ∣ M`) and Cusp Decay at All Cusps -/

theorem Th3_transform_level {M : ℕ} (hM : 0 < M) (h6 : 6 ∣ M) {φ : ℤ → ℤ → ℂ} (hφ : Per M φ)
    (hε : ∀ d : ℤ, IsCoprime d (M : ℤ) → ∀ x y : ℤ, φ (d * x) (d * y) = eps3 d * φ x y)
    (a b c d : ℤ) (hdet : a * d - b * (12 * (M : ℤ) ^ 2 * c) = 1) (hd : 0 < d) {τ τ' : ℂ}
    (hτ : 0 < τ.im) (hτ' : 0 < τ'.im)
    (h : τ' * ((12 * (M : ℂ) ^ 2 * c) * τ + d) = a * τ + b) :
    Th3 φ τ' = ((12 * (M : ℂ) ^ 2 * c) * τ + d) ^ 2 * Th3 φ τ := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = (n : ℤ) := ⟨d.toNat, (Int.toNat_of_nonneg hd.le).symm⟩
  have hn : 0 < n := by exact_mod_cast hd
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsqrt0 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hτ0 : τ ≠ 0 := ne_zero_of_im_pos hτ
  have hdetC : (a : ℂ) * n - b * (12 * (M : ℂ) ^ 2 * c) = 1 := by
    have h1 := congrArg (Int.cast : ℤ → ℂ) hdet
    push_cast at h1; exact h1
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = (12 * (M : ℂ) ^ 2 * c) * τ + ((n : ℤ) : ℂ) := ⟨_, rfl⟩
  rw [← hD] at h ⊢
  rw [Int.cast_natCast] at hD
  have hD0 : D ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    have h1 : (a : ℂ) * D - (12 * (M : ℂ) ^ 2 * c) * (a * τ + b) = 1 := by
      rw [hD]; linear_combination hdetC
    rw [h0, ← h] at h1; simp at h1
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℂ, σ = τ' - (b : ℂ) / n := ⟨_, rfl⟩
  have hσim : 0 < σ.im := by
    have e : (b : ℂ) / n = (((b : ℝ) / n : ℝ) : ℂ) := by push_cast; rfl
    rw [hσdef, Complex.sub_im, e, Complex.ofReal_im, sub_zero]; exact hτ'
  have hσ : σ * (n * D) = τ := by
    have h1 : (τ' - (b : ℂ) / n) * (n * D) = (τ' * D) * n - b * D := by field_simp
    rw [hσdef, h1, h, hD]; linear_combination τ * hdetC
  have hσ0 : σ ≠ 0 := ne_zero_of_im_pos hσim
  have hcopZ : IsCoprime (n : ℤ) (M : ℤ) := ⟨a, -(12 * (M : ℤ) * b * c), by linear_combination hdet⟩
  have hcop : Nat.Coprime M n := Nat.isCoprime_iff_coprime.mp hcopZ.symm
  have hcop6 : Nat.Coprime 6 n := hcop.coprime_dvd_left h6
  have hk : IsCoprime (b * (M : ℤ) ^ 2) (n : ℤ) := ⟨-(12 * c), a, by linear_combination hdet⟩
  have hdvd : (n : ℤ) ∣ 12 * (b * (M : ℤ) ^ 2) * c + 1 := ⟨a, by linear_combination -hdet⟩
  have hG := GS_mul_three n hcop6 (b * (M : ℤ) ^ 2) hk
  have hεn : ∀ x y : ℤ, φ ((n : ℤ) * x) ((n : ℤ) * y) = eps3 (n : ℤ) * φ x y := hε n hcopZ
  have s1 : Th3 φ τ' = Th3 (fun x y ↦ φ x y * eM n (b * (x ^ 2 + 3 * y ^ 2))) σ :=
    Th3_add_rat φ b σ τ' (by rw [hσdef]; ring)
  have s2 := Th3_inversion (Nat.mul_pos hM hn) (Per.twist3 hφ hn b) hσim
  have e1 : -1 / (12 * ((M * n : ℕ) : ℂ) ^ 2 * σ) =
      ((-c : ℤ) : ℂ) / n + -1 / (12 * (M : ℂ) ^ 2 * τ) := by
    have hσ' : σ = τ / (n * D) := (eq_div_iff (mul_ne_zero hnC hD0)).mpr hσ
    rw [hσ']; push_cast; field_simp; rw [hD]; ring
  have s3 : Th3Dual (FT (M * n) (fun x y ↦ φ x y * eM n (b * (x ^ 2 + 3 * y ^ 2))))
      (-1 / (12 * ((M * n : ℕ) : ℂ) ^ 2 * σ)) =
        n * Th3Dual (FT M φ) (-1 / (12 * (M : ℂ) ^ 2 * τ)) := by
    unfold Th3Dual
    rw [← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    rw [tt3Dual_add_rat (-c) _ _ e1 p]
    have h1 := FT_twist3 hM hn hcop hφ (eps3 (n : ℤ)) hεn (eps3_mul_self _) b c hdvd hG p.1 p.2
    rw [neg_mul]
    linear_combination tt3Dual (-1 / (12 * (M : ℂ) ^ 2 * τ)) p * h1
  have s4 := Th3_inversion hM hφ hτ
  rw [s1, s2, s3, s4]
  have hτ2 : τ ^ 2 = σ ^ 2 * (n * D) ^ 2 := by rw [← hσ]; ring
  rw [hτ2]
  push_cast
  field_simp

theorem Th3_quarter_cusp_pos_level {M : ℕ} (hM : 0 < M) {φ : ℤ → ℤ → ℂ} (hφ : Per M φ)
    (a b c d : ℤ) (hdet : a * d - b * c = 1) (hc : 0 < c) :
    ∃ K : ℝ, ∀ τ τ' : ℂ, 48 * (M : ℝ) ^ 2 ≤ τ.im → 0 < τ'.im →
      τ' * ((c : ℂ) * τ + d) = a * τ + b →
      ‖Th3 φ (τ' / 4)‖ ≤ K * ‖(c : ℂ) * τ + d‖ ^ 2 *
        Real.exp (-2 * π * (τ.im / (48 * (M : ℝ) ^ 2) - 1)) := by
  obtain ⟨cNat, rfl⟩ : ∃ cNat : ℕ, c = (cNat : ℤ) := ⟨c.toNat, (Int.toNat_of_nonneg hc.le).symm⟩
  have hcNat : 0 < cNat := by exact_mod_cast hc
  set n : ℕ := 4 * cNat
  have hn : 0 < n := by dsimp [n]; positivity
  obtain ⟨C, hC⟩ := FT_bounded (M * n) (fun x y ↦ φ x y * eM n (a * (x ^ 2 + 3 * y ^ 2)))
  refine ⟨1 / (4 * Real.sqrt 3 * (M : ℝ) ^ 3 * (n : ℝ)) *
      (C * ∑' p : ℤ × ℤ, ‖tt3Dual Complex.I p‖),
    fun τ τ' hτ hτ' h ↦ ?_⟩
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hcC : (cNat : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hcNat.ne'
  have hsqrt0 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hdetC : (a : ℂ) * d - b * cNat = 1 := by
    have h1 := congrArg (Int.cast : ℤ → ℂ) hdet
    push_cast at h1; exact h1
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = (cNat : ℂ) * τ + d := ⟨_, rfl⟩
  have hD' : (((cNat : ℤ) : ℂ) * τ + d) = D := by rw [hD]; push_cast; rfl
  rw [hD'] at h ⊢
  have hD0 : D ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    have h1 : (a : ℂ) * D - cNat * (a * τ + b) = 1 := by rw [hD]; linear_combination hdetC
    rw [h0, ← h] at h1; simp at h1
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℂ, σ = τ' / 4 - (a : ℂ) / n := ⟨_, rfl⟩
  have hσim : 0 < σ.im := by
    have e1 : τ' / 4 = ((1 / 4 : ℝ) : ℂ) * τ' := by push_cast; ring
    have e2 : (a : ℂ) / n = (((a : ℝ) / n : ℝ) : ℂ) := by push_cast; rfl
    rw [hσdef, Complex.sub_im, e1, Complex.im_ofReal_mul, e2, Complex.ofReal_im, sub_zero]
    positivity
  have hσ : σ = -1 / ((n : ℂ) * D) := by
    apply (eq_div_iff (mul_ne_zero hnC hD0)).mpr
    have hn_eq : (n : ℂ) = 4 * (cNat : ℂ) := by dsimp [n]; push_cast; ring
    have h1 : (τ' / 4 - (a : ℂ) / (4 * (cNat : ℂ))) * (4 * (cNat : ℂ) * D) =
        (τ' * D) * cNat - a * D := by field_simp
    rw [hσdef, hn_eq, h1, h, hD]
    linear_combination -hdetC
  have s1 : Th3 φ (τ' / 4) = Th3 (fun x y ↦ φ x y * eM n (a * (x ^ 2 + 3 * y ^ 2))) σ :=
    Th3_add_rat φ a σ (τ' / 4) (by rw [hσdef]; ring)
  have s2 := Th3_inversion (Nat.mul_pos hM hn) (Per.twist3 hφ hn a) hσim
  have e1 : -1 / (12 * ((M * n : ℕ) : ℂ) ^ 2 * σ) = D / (12 * (M : ℂ) ^ 2 * (n : ℂ)) := by
    rw [hσ]; push_cast; field_simp
  have him : (D / (12 * (M : ℂ) ^ 2 * (n : ℂ))).im = τ.im / (48 * (M : ℝ) ^ 2) := by
    have hn_eq : (n : ℂ) = 4 * (cNat : ℂ) := by dsimp [n]; push_cast; ring
    have hcR : (cNat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcNat.ne'
    have e : D / (12 * (M : ℂ) ^ 2 * (n : ℂ)) =
        ((1 / (48 * (M : ℝ) ^ 2) : ℝ) : ℂ) * τ +
          (((d : ℝ) / (48 * (M : ℝ) ^ 2 * cNat) : ℝ) : ℂ) := by
      rw [hD, hn_eq]; push_cast; field_simp; ring
    rw [e, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]; ring
  have hge : 1 ≤ (D / (12 * (M : ℂ) ^ 2 * (n : ℂ))).im := by
    rw [him, le_div_iff₀ (by positivity)]
    linarith
  have s3 := Th3Dual_decay hC hge
  have e2 : ‖Complex.I / (4 * (Real.sqrt 3 : ℂ) * ((M * n : ℕ) : ℂ) ^ 3 * σ ^ 2)‖ =
      1 / (4 * Real.sqrt 3 * (M : ℝ) ^ 3 * (n : ℝ)) * ‖D‖ ^ 2 := by
    have h1 : Complex.I / (4 * (Real.sqrt 3 : ℂ) * ((M * n : ℕ) : ℂ) ^ 3 * σ ^ 2) =
        Complex.I * D ^ 2 / (4 * (Real.sqrt 3 : ℂ) * (M : ℂ) ^ 3 * (n : ℂ)) := by
      rw [hσ]; push_cast; field_simp
    have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    rw [h1, norm_div, norm_mul, Complex.norm_I, one_mul, norm_pow, norm_mul, norm_mul, norm_mul,
      norm_pow, Complex.norm_of_nonneg hsqrt_pos.le, Complex.norm_natCast, Complex.norm_natCast]
    simp only [Complex.norm_ofNat]
    ring
  rw [him] at s3
  rw [s1, s2, e1, norm_mul, e2]
  calc 1 / (4 * Real.sqrt 3 * (M : ℝ) ^ 3 * (n : ℝ)) * ‖D‖ ^ 2 *
        ‖Th3Dual (FT (M * n) fun x y ↦ φ x y * eM n (a * (x ^ 2 + 3 * y ^ 2)))
          (D / (12 * (M : ℂ) ^ 2 * (n : ℂ)))‖
      ≤ 1 / (4 * Real.sqrt 3 * (M : ℝ) ^ 3 * (n : ℝ)) * ‖D‖ ^ 2 *
          (C * (∑' p : ℤ × ℤ, ‖tt3Dual Complex.I p‖) *
            Real.exp (-2 * π * (τ.im / (48 * (M : ℝ) ^ 2) - 1))) :=
        mul_le_mul_of_nonneg_left s3 (by positivity)
    _ = 1 / (4 * Real.sqrt 3 * (M : ℝ) ^ 3 * (n : ℝ)) *
          (C * ∑' p : ℤ × ℤ, ‖tt3Dual Complex.I p‖) * ‖D‖ ^ 2 *
          Real.exp (-2 * π * (τ.im / (48 * (M : ℝ) ^ 2) - 1)) := by ring

theorem Th3_quarter_cusp_level {M : ℕ} (hM : 0 < M) {φ : ℤ → ℤ → ℂ} (hφ : Per M φ)
    (a b c d : ℤ) (hdet : a * d - b * c = 1) (hc : c ≠ 0) :
    ∃ K : ℝ, ∀ τ τ' : ℂ, 48 * (M : ℝ) ^ 2 ≤ τ.im → 0 < τ'.im →
      τ' * ((c : ℂ) * τ + d) = a * τ + b →
      ‖Th3 φ (τ' / 4)‖ ≤ K * ‖(c : ℂ) * τ + d‖ ^ 2 *
        Real.exp (-2 * π * (τ.im / (48 * (M : ℝ) ^ 2) - 1)) := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · obtain ⟨K, hK⟩ := Th3_quarter_cusp_pos_level hM hφ (-a) (-b) (-c) (-d)
      (by rw [neg_mul_neg, neg_mul_neg]; exact hdet) (by linarith)
    refine ⟨K, fun τ τ' hτ hτ' h ↦ ?_⟩
    have h' : τ' * (((-c : ℤ) : ℂ) * τ + ((-d : ℤ) : ℂ)) =
        ((-a : ℤ) : ℂ) * τ + ((-b : ℤ) : ℂ) := by push_cast; linear_combination -h
    have h1 := hK τ τ' hτ hτ' h'
    have e : ‖((-c : ℤ) : ℂ) * τ + ((-d : ℤ) : ℂ)‖ = ‖(c : ℂ) * τ + d‖ := by
      rw [← norm_neg ((c : ℂ) * τ + d)]; congr 1; push_cast; ring
    rwa [e] at h1
  · exact Th3_quarter_cusp_pos_level hM hφ a b c d hdet hpos

lemma Th3_even_add_quarter {φ : ℤ → ℤ → ℂ} (heven : ∀ x y : ℤ, (x + y) % 2 ≠ 0 → φ x y = 0)
    (σ : ℂ) (k : ℤ) :
    Th3 φ (σ + (k : ℂ) / 4) = Th3 φ σ := by
  unfold Th3
  refine tsum_congr fun p ↦ ?_
  by_cases hp : (p.1 + p.2) % 2 = 0
  · obtain ⟨m, hm⟩ := four_dvd_of_even_sum hp
    unfold tt3
    have e : ((p.1 : ℂ) ^ 2 + 3 * (p.2 : ℂ) ^ 2) * (σ + (k : ℂ) / 4) =
        ((p.1 : ℂ) ^ 2 + 3 * (p.2 : ℂ) ^ 2) * σ + ((m * k : ℤ) : ℂ) := by
      have hmC : (p.1 : ℂ) ^ 2 + 3 * (p.2 : ℂ) ^ 2 = 4 * (m : ℂ) := by exact_mod_cast hm
      rw [hmC]; push_cast; field_simp
    have hee : ee (((m * k : ℤ) : ℂ)) = 1 := by
      unfold ee
      have e2 : 2 * (π : ℂ) * Complex.I * ((m * k : ℤ) : ℂ) =
          ((m * k : ℤ) : ℂ) * (2 * π * Complex.I) := by ring
      rw [e2, Complex.exp_int_mul_two_pi_mul_I]
    rw [e, ee_add, hee, mul_one]
  · rw [heven p.1 p.2 hp, zero_mul, zero_mul]

/- ### 2. Weight-2 Cusp Form `cuspTh3` on `Γ₀(3 M²)` (`6 ∣ M`) -/

section CuspFormLevel

open UpperHalfPlane hiding I
open ModularForm
open scoped MatrixGroups Manifold

noncomputable def fTh3 (φ : ℤ → ℤ → ℂ) (τ : ℍ) : ℂ := 1 / 6 * Th3 φ ((τ : ℂ) / 4)

lemma mdiff_fTh3 {φ : ℤ → ℤ → ℂ} (hb : ∃ C : ℝ, ∀ x y : ℤ, ‖φ x y‖ ≤ C) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fTh3 φ) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have h1 : DifferentiableOn ℂ (fun z : ℂ ↦ z / 4) {z : ℂ | 0 < z.im} := by fun_prop
  have hmaps : Set.MapsTo (fun z : ℂ ↦ z / 4) {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im} := by
    intro z hz
    show 0 < (z / 4).im
    have e : z / 4 = ((1 / 4 : ℝ) : ℂ) * z := by push_cast; ring
    rw [e, Complex.im_ofReal_mul]
    have hz' : 0 < z.im := hz
    positivity
  have h2 : DifferentiableOn ℂ (fun z : ℂ ↦ 1 / 6 * Th3 φ (z / 4)) {z : ℂ | 0 < z.im} :=
    ((differentiableOn_Th3 hb).comp h1 hmaps).const_mul _
  refine h2.congr fun z hz ↦ ?_
  have hz' : 0 < z.im := hz
  simp only [Function.comp_apply, fTh3]
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz']

lemma fTh3_zero {φ : ℤ → ℤ → ℂ} (hb : ∃ C : ℝ, ∀ x y : ℤ, ‖φ x y‖ ≤ C) :
    IsZeroAtImInfty (fTh3 φ) := by
  obtain ⟨C, hC⟩ := hb
  refine isZero_of_exp_bound (fTh3 φ) (1 / 6 * (C * ∑' p : ℤ × ℤ, ‖tt3 Complex.I p‖))
    4 (π / 2) (2 * π) (by positivity) fun z hz ↦ ?_
  have him : ((z : ℂ) / 4).im = z.im / 4 := by
    have e : (z : ℂ) / 4 = ((1 / 4 : ℝ) : ℂ) * (z : ℂ) := by push_cast; ring
    rw [e, Complex.im_ofReal_mul, UpperHalfPlane.coe_im]; ring
  have hge : 1 ≤ ((z : ℂ) / 4).im := by rw [him]; linarith
  have h := Th3_decay hC hge
  have e : ‖(1 / 6 : ℂ)‖ = 1 / 6 := by norm_num
  have e2 : -(π / 2) * z.im + 2 * π = -2 * π * (((z : ℂ) / 4).im - 1) := by rw [him]; ring
  unfold fTh3
  rw [norm_mul, e, e2]
  calc 1 / 6 * ‖Th3 φ ((z : ℂ) / 4)‖
      ≤ 1 / 6 * (C * (∑' p : ℤ × ℤ, ‖tt3 Complex.I p‖) *
          Real.exp (-2 * π * (((z : ℂ) / 4).im - 1))) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
    _ = 1 / 6 * (C * ∑' p : ℤ × ℤ, ‖tt3 Complex.I p‖) *
          Real.exp (-2 * π * (((z : ℂ) / 4).im - 1)) := by ring

lemma slash_fTh3_apply (φ : ℤ → ℤ → ℂ) (γ : SL(2, ℤ)) (z : ℍ) :
    ((fTh3 φ) ∣[(2 : ℤ)] γ) z = 1 / 6 * Th3 φ (((γ • z : ℍ) : ℂ) / 4) *
      (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) ^ (-2 : ℤ) := by
  rw [ModularForm.SL_slash_apply]
  simp [denom, fTh3]

lemma fTh3_slash_zero {M : ℕ} (hM : 0 < M) {φ : ℤ → ℤ → ℂ} (hφ : Per M φ) (γ : SL(2, ℤ)) :
    IsZeroAtImInfty ((fTh3 φ) ∣[(2 : ℤ)] γ) := by
  by_cases hc : γ 1 0 = 0
  · rw [ModularForm.SL_slash]
    refine UpperHalfPlane.IsZeroAtImInfty.slash 2 ?_ (fTh3_zero (hφ.bounded hM))
    simp [hc]
  · obtain ⟨K, hK⟩ := Th3_quarter_cusp_level hM hφ (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) (det_SL2 γ) hc
    have hMR : (0 : ℝ) < M := by exact_mod_cast hM
    refine isZero_of_exp_bound _ (1 / 6 * K) (48 * (M : ℝ) ^ 2)
      (2 * π / (48 * (M : ℝ) ^ 2)) (2 * π) (by positivity) fun z hz ↦ ?_
    have hden : ((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
      have h1 := UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) z
      simpa [denom] using h1
    have h1 := hK (z : ℂ) ((γ • z : ℍ) : ℂ) hz (γ • z).im_pos (smul_rel γ z)
    have e : ‖(1 / 6 : ℂ)‖ = 1 / 6 := by norm_num
    have e2 : -(2 * π / (48 * (M : ℝ) ^ 2)) * z.im + 2 * π =
        -2 * π * ((z : ℂ).im / (48 * (M : ℝ) ^ 2) - 1) := by
      rw [UpperHalfPlane.coe_im]; ring
    rw [slash_fTh3_apply, norm_mul, norm_mul, e, norm_zpow, zpow_neg, e2]
    have e3 : ‖((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)‖ ^ (2 : ℤ) =
        ‖((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)‖ ^ 2 := by norm_cast
    rw [e3]
    calc 1 / 6 * ‖Th3 φ (((γ • z : ℍ) : ℂ) / 4)‖ *
          (‖((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)‖ ^ 2)⁻¹
        ≤ 1 / 6 * (K * ‖((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)‖ ^ 2 *
            Real.exp (-2 * π * ((z : ℂ).im / (48 * (M : ℝ) ^ 2) - 1))) *
            (‖((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)‖ ^ 2)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 1 / 6 * K * Real.exp (-2 * π * ((z : ℂ).im / (48 * (M : ℝ) ^ 2) - 1)) := by field_simp

lemma fTh3_slash {M : ℕ} (hM : 0 < M) (h6 : 6 ∣ M) {φ : ℤ → ℤ → ℂ} (hφ : Per M φ)
    (heven : ∀ x y : ℤ, (x + y) % 2 ≠ 0 → φ x y = 0)
    (hε : ∀ d : ℤ, IsCoprime d (M : ℤ) → ∀ x y : ℤ, φ (d * x) (d * y) = eps3 d * φ x y)
    (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 (3 * M ^ 2)) :
    (fTh3 φ) ∣[(2 : ℤ)] γ = fTh3 φ := by
  funext z
  have hdet := det_SL2 γ
  obtain ⟨c, hc⟩ : ((3 * M ^ 2 : ℕ) : ℤ) ∣ γ 1 0 := by
    rw [CongruenceSubgroup.Gamma0_mem] at hγ
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγ
  have hc' : γ 1 0 = 3 * (M : ℤ) ^ 2 * c := by rw [hc]; push_cast; ring
  have hden : ((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
    have h1 := UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) z
    simpa [denom] using h1
  have hrel := smul_rel γ z
  have hcC : ((γ 1 0 : ℤ) : ℂ) = 3 * (M : ℂ) ^ 2 * c := by rw [hc']; push_cast; ring
  obtain ⟨m₆, hm₆⟩ := id h6
  have key_pos : ∀ (a b c₀ d : ℤ), a * d - b * (3 * (M : ℤ) ^ 2 * c₀) = 1 → 0 < d →
      ∀ τ' : ℂ, 0 < τ'.im → τ' * ((3 * (M : ℂ) ^ 2 * c₀) * z + d) = a * z + b →
      Th3 φ (τ' / 4) = ((3 * (M : ℂ) ^ 2 * c₀) * z + d) ^ 2 * Th3 φ ((z : ℂ) / 4) := by
    intro a b c₀ d hdet₀ hd₀ τ' hτ' hrel₀
    have hd_odd : Odd d := by
      have hM_eq : (M : ℤ) = 6 * (m₆ : ℤ) := by exact_mod_cast hm₆
      have h1 : Odd (a * d) :=
        ⟨54 * (m₆ : ℤ) ^ 2 * b * c₀, by rw [hM_eq] at hdet₀; linear_combination hdet₀⟩
      exact (Int.odd_mul.mp h1).2
    obtain ⟨j, hj⟩ := hd_odd
    let B₀ : ℤ := -(b * j * (j + 1))
    have h4B : b * (1 - d ^ 2) = 4 * B₀ := by dsimp [B₀]; rw [hj]; ring
    let a₁ : ℤ := a - 3 * (M : ℤ) ^ 2 * c₀ * d * b
    have hdet₁ : a₁ * d - B₀ * (12 * (M : ℤ) ^ 2 * c₀) = 1 := by
      have : a₁ * d - 4 * B₀ * (3 * (M : ℤ) ^ 2 * c₀) = 1 := by
        dsimp [a₁]; rw [← h4B]; linear_combination hdet₀
      linear_combination this
    set σ' : ℂ := τ' / 4 + ((-d * b : ℤ) : ℂ) / 4
    have hσ'im : 0 < σ'.im := by
      have e : σ' = ((1 / 4 : ℝ) : ℂ) * τ' + (((-d * b : ℝ) / 4 : ℝ) : ℂ) := by
        dsimp [σ']; push_cast; ring
      rw [e, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
      positivity
    have hzim : 0 < ((z : ℂ) / 4).im := by
      have hz0 : 0 < (z : ℂ).im := z.im_pos
      have e : (z : ℂ) / 4 = ((1 / 4 : ℝ) : ℂ) * (z : ℂ) := by push_cast; ring
      rw [e, Complex.im_ofReal_mul]; positivity
    have hrel₁ : σ' * ((12 * (M : ℂ) ^ 2 * c₀) * ((z : ℂ) / 4) + d) =
        a₁ * ((z : ℂ) / 4) + B₀ := by
      have h4BC : (b : ℂ) * (1 - (d : ℂ) ^ 2) = 4 * (B₀ : ℂ) := by
        have := congrArg (Int.cast : ℤ → ℂ) h4B; push_cast at this; exact this
      dsimp [σ', a₁]
      push_cast
      have hlin : (τ' * ((3 * (M : ℂ) ^ 2 * c₀) * z + d) +
            (-(d : ℂ) * b) * ((3 * (M : ℂ) ^ 2 * c₀) * z + d)) / 4 =
          ((a : ℂ) * z + b + (-(d : ℂ) * b) * ((3 * (M : ℂ) ^ 2 * c₀) * z + d)) / 4 := by
        rw [hrel₀]
      calc (τ' / 4 + -(d : ℂ) * b / 4) * ((12 * (M : ℂ) ^ 2 * c₀) * ((z : ℂ) / 4) + d)
          = (τ' * ((3 * (M : ℂ) ^ 2 * c₀) * z + d) +
              (-(d : ℂ) * b) * ((3 * (M : ℂ) ^ 2 * c₀) * z + d)) / 4 := by ring
        _ = ((a : ℂ) * z + b + (-(d : ℂ) * b) * ((3 * (M : ℂ) ^ 2 * c₀) * z + d)) / 4 := hlin
        _ = ((a : ℂ) - 3 * (M : ℂ) ^ 2 * c₀ * d * b) * ((z : ℂ) / 4) +
              ((b : ℂ) * (1 - (d : ℂ) ^ 2)) / 4 := by ring
        _ = ((a : ℂ) - 3 * (M : ℂ) ^ 2 * c₀ * d * b) * ((z : ℂ) / 4) + B₀ := by rw [h4BC]; ring
    have htr := Th3_transform_level hM h6 hφ hε a₁ B₀ c₀ d hdet₁ hd₀ hzim hσ'im hrel₁
    have hq := Th3_even_add_quarter heven (τ' / 4) (-d * b)
    change Th3 φ σ' = Th3 φ (τ' / 4) at hq
    rw [← hq, htr]
    congr 2; ring
  have key : Th3 φ (((γ • z : ℍ) : ℂ) / 4) =
      (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) ^ 2 * Th3 φ ((z : ℂ) / 4) := by
    rcases lt_trichotomy (γ 1 1) 0 with hd | hd | hd
    · have h1 := key_pos (-(γ 0 0)) (-(γ 0 1)) (-c) (-(γ 1 1))
        (by linear_combination hdet + γ 0 1 * hc') (by linarith) ((γ • z : ℍ) : ℂ) (γ • z).im_pos
        (by rw [hcC] at hrel; push_cast; linear_combination -hrel)
      rw [h1, hcC]; push_cast; ring
    · exfalso
      rw [hd, hc'] at hdet
      have hM_eq : (M : ℤ) = 6 * (m₆ : ℤ) := by exact_mod_cast hm₆
      have h4 : (4 : ℤ) ∣ 1 :=
        ⟨-(27 * (m₆ : ℤ) ^ 2 * γ 0 1 * c), by rw [hM_eq] at hdet; linear_combination -hdet⟩
      exact absurd h4 (by decide)
    · have h1 := key_pos (γ 0 0) (γ 0 1) c (γ 1 1)
        (by linear_combination hdet + γ 0 1 * hc') hd ((γ • z : ℍ) : ℂ) (γ • z).im_pos
        (by rw [hcC] at hrel; exact hrel)
      rw [h1, hcC]
  rw [slash_fTh3_apply, key]
  unfold fTh3
  have e : (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) ^ (-2 : ℤ) =
      ((((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) ^ 2)⁻¹ := by
    rw [zpow_neg]; norm_cast
  rw [e]; field_simp

noncomputable def cuspTh3 {M : ℕ} (hM : 0 < M) (h6 : 6 ∣ M) {φ : ℤ → ℤ → ℂ} (hφ : Per M φ)
    (heven : ∀ x y : ℤ, (x + y) % 2 ≠ 0 → φ x y = 0)
    (hε : ∀ d : ℤ, IsCoprime d (M : ℤ) → ∀ x y : ℤ, φ (d * x) (d * y) = eps3 d * φ x y) :
    CuspForm ((CongruenceSubgroup.Gamma0 (3 * M ^ 2)).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2
    where
  toFun := fTh3 φ
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact fTh3_slash hM h6 hφ heven hε γ hγ
  holo' := mdiff_fTh3 (hφ.bounded hM)
  zero_at_cusps' := by
    intro c hc
    have : NeZero (3 * M ^ 2) := ⟨by positivity⟩
    have hc' := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc']
    intro γ _
    exact fTh3_slash_zero hM hφ γ

/- ### 3. `q`-Expansion & Final Proof of `LaplaceCMModel.H1` -/

noncomputable def coeffTh3 (φ : ℤ → ℤ → ℂ) (n : ℕ) : ℂ :=
  (∑' p : ℤ × ℤ, if p.1 ^ 2 + 3 * p.2 ^ 2 = 4 * (n : ℤ) then
    φ p.1 p.2 * (p.1 : ℂ) else 0) / 6

lemma hasSum_coeffTh3 {φ : ℤ → ℤ → ℂ} (hb : ∃ C : ℝ, ∀ x y : ℤ, ‖φ x y‖ ≤ C)
    (heven : ∀ x y : ℤ, (x + y) % 2 ≠ 0 → φ x y = 0) (τ : ℍ) :
    HasSum (fun n : ℕ ↦ coeffTh3 φ n • Function.Periodic.qParam 1 (τ : ℂ) ^ n) (fTh3 φ τ) := by
  classical
  have hzim : 0 < ((τ : ℂ) / 4).im := by
    have hτ0 : 0 < (τ : ℂ).im := τ.im_pos
    have e : (τ : ℂ) / 4 = ((1 / 4 : ℝ) : ℂ) * (τ : ℂ) := by push_cast; ring
    rw [e, Complex.im_ofReal_mul]; positivity
  let g : ℤ × ℤ → ℂ := fun p ↦ φ p.1 p.2 * tt3 ((τ : ℂ) / 4) p
  let idx : ℤ × ℤ → ℕ := fun p ↦ ((p.1 ^ 2 + 3 * p.2 ^ 2) / 4).toNat
  have h0 : HasSum g (Th3 φ ((τ : ℂ) / 4)) := (summable_Th3 hb hzim).hasSum
  have h1 := h0.tsum_fiberwise idx
  have h2 := h1.mul_left (1 / 6 : ℂ)
  refine h2.congr_fun fun n ↦ ?_
  rw [tsum_subtype (idx ⁻¹' {n}) g]
  have key : ∀ p : ℤ × ℤ,
      ((idx ⁻¹' {n}).indicator g) p =
      (if p.1 ^ 2 + 3 * p.2 ^ 2 = 4 * (n : ℤ) then φ p.1 p.2 * (p.1 : ℂ) else 0) *
        Function.Periodic.qParam 1 (τ : ℂ) ^ n := by
    intro p
    by_cases hp_supp : (p.1 + p.2) % 2 = 0
    · obtain ⟨m, hm⟩ := four_dvd_of_even_sum hp_supp
      have hm_nn : 0 ≤ m := by
        have : 0 ≤ p.1 ^ 2 + 3 * p.2 ^ 2 := by positivity
        linarith
      have hdiv4 : (p.1 ^ 2 + 3 * p.2 ^ 2) / 4 = m := by omega
      by_cases h : p.1 ^ 2 + 3 * p.2 ^ 2 = 4 * (n : ℤ)
      · have hmn : m = n := by omega
        have hmem : p ∈ ((fun p : ℤ × ℤ ↦ ((p.1 ^ 2 + 3 * p.2 ^ 2) / 4).toNat)) ⁻¹' {n} := by
          show ((p.1 ^ 2 + 3 * p.2 ^ 2) / 4).toNat = n
          rw [hdiv4, hmn, Int.toNat_natCast]
        rw [Set.indicator_of_mem hmem, if_pos h]
        dsimp only [g]
        have e : tt3 ((τ : ℂ) / 4) p = (p.1 : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ n := by
          unfold tt3 ee Function.Periodic.qParam
          rw [← Complex.exp_nat_mul]
          congr 2
          have hC : (p.1 : ℂ) ^ 2 + 3 * (p.2 : ℂ) ^ 2 = 4 * (n : ℂ) := by exact_mod_cast h
          rw [hC]; simp; field_simp
        rw [e]; ring
      · have hmem : p ∉ ((fun p : ℤ × ℤ ↦ ((p.1 ^ 2 + 3 * p.2 ^ 2) / 4).toNat)) ⁻¹' {n} := by
          intro hp_in
          have hto : m.toNat = n := by simpa [hdiv4] using hp_in
          have hmn : m = n := by rw [← hto, Int.toNat_of_nonneg hm_nn]
          exact h (by linarith)
        rw [Set.indicator_of_notMem hmem, if_neg h, zero_mul]
    · have hphi0 : φ p.1 p.2 = 0 := heven p.1 p.2 hp_supp
      by_cases hmem : p ∈ ((fun p : ℤ × ℤ ↦ ((p.1 ^ 2 + 3 * p.2 ^ 2) / 4).toNat)) ⁻¹' {n}
      · rw [Set.indicator_of_mem hmem]; dsimp only [g]; rw [hphi0]; split_ifs <;> ring
      · rw [Set.indicator_of_notMem hmem, hphi0]; split_ifs <;> ring
  rw [tsum_congr key, tsum_mul_right]
  unfold coeffTh3
  rw [smul_eq_mul]; ring

theorem prime_dvd_level3 {m : ℕ} (h6 : 6 ∣ m) (p : ℕ) (hp : p.Prime) :
    p ∣ 3 * (2 * m) ^ 2 ↔ p ∣ m := by
  have heq : 3 * (2 * m) ^ 2 = 2 ^ 2 * 3 * m ^ 2 := by ring
  rw [heq]
  constructor
  · intro h
    rcases (Nat.Prime.dvd_mul hp).mp h with h12 | hm2
    · rcases (Nat.Prime.dvd_mul hp).mp h12 with h4 | h3
      · exact (hp.dvd_of_dvd_pow h4).trans ((by norm_num : 2 ∣ 6).trans h6)
      · exact h3.trans ((by norm_num : 3 ∣ 6).trans h6)
    · exact hp.dvd_of_dvd_pow hm2
  · intro h
    exact Dvd.dvd.mul_left (h.trans (dvd_pow_self m two_ne_zero)) (2 ^ 2 * 3)

theorem theta3_level (m : ℕ) (hm : 0 < m) (h6 : 6 ∣ m)
    (χ : MulChar (EisensteinInt ⧸ Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt)) ℂ)
    (hint : ∀ k : ℤ,
      IsUnit (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt))
        (k : EisensteinInt)) →
      χ (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt))
        (k : EisensteinInt)) = if k % 3 = 1 then 1 else -1) :
    ∃ N : ℕ, 0 < N ∧ (∀ p : ℕ, p.Prime → (p ∣ N ↔ p ∣ m)) ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n =
          (∑' z : EisensteinInt, if z.norm = (n : ℤ) then
            χ (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt)) z) *
              ((2 * z.a - z.b : ℤ) : ℂ) else 0) / 6 := by
  classical
  set M : ℕ := 2 * m
  have hM : 0 < M := Nat.mul_pos (by norm_num) hm
  have h6M : 6 ∣ M := h6.trans (dvd_mul_left m 2)
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℤ → ℤ → ℂ, φ = fun x y ↦
      if (x + y) % 2 = 0 then
        χ (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt))
          ⟨(x + y) / 2, y⟩)
      else 0 := ⟨_, rfl⟩
  have heven : ∀ x y : ℤ, (x + y) % 2 ≠ 0 → φ x y = 0 := fun x y hne ↦ by
    rw [hφdef]; simp only [if_neg hne]
  have hφ : Per M φ := by
    intro x y k
    have hM_cast : (M : ℤ) = 2 * (m : ℤ) := by simp [M]
    have hMk : (M : ℤ) * k = 2 * ((m : ℤ) * k) := by rw [hM_cast]; ring
    rw [hφdef]
    constructor
    · simp only
      have hmod : (x + (M : ℤ) * k + y) % 2 = (x + y) % 2 := by rw [hMk]; omega
      rw [hmod]
      by_cases he : (x + y) % 2 = 0
      · rw [if_pos he, if_pos he]
        congr 1
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
        have hdiv : (x + (M : ℤ) * k + y) / 2 = (x + y) / 2 + (m : ℤ) * k := by
          rw [hMk]; omega
        rw [hdiv]
        exact ⟨⟨k, 0⟩, by refine EisensteinInt.ext ?_ ?_ <;> simp⟩
      · rw [if_neg he, if_neg he]
    · simp only
      have hmod : (x + (y + (M : ℤ) * k)) % 2 = (x + y) % 2 := by rw [hMk]; omega
      rw [hmod]
      by_cases he : (x + y) % 2 = 0
      · rw [if_pos he, if_pos he]
        congr 1
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
        have hdiv : (x + (y + (M : ℤ) * k)) / 2 = (x + y) / 2 + (m : ℤ) * k := by
          rw [hMk]; omega
        rw [hdiv, hM_cast]
        exact ⟨⟨k, 2 * k⟩, by refine EisensteinInt.ext (by simp) (by simp; ring)⟩
      · rw [if_neg he, if_neg he]
  have hε : ∀ d : ℤ, IsCoprime d (M : ℤ) → ∀ x y : ℤ, φ (d * x) (d * y) = eps3 d * φ x y := by
    intro d hd x y
    obtain ⟨u, v, huv⟩ := hd
    have hM_cast : (M : ℤ) = 2 * (m : ℤ) := by simp [M]
    have hd_odd : d % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one d with h0 | h1
      · obtain ⟨j, rfl⟩ : ∃ j, d = 2 * j := ⟨d / 2, by omega⟩
        have h21 : (2 : ℤ) ∣ 1 := ⟨u * j + v * (m : ℤ), by rw [hM_cast] at huv; linear_combination -huv⟩
        omega
      · exact h1
    have hunit : IsUnit (Ideal.Quotient.mk
        (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt)) (d : EisensteinInt)) := by
      refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ (u : EisensteinInt)) ?_
      rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_span_singleton]
      refine ⟨-(2 * (v : EisensteinInt)), ?_⟩
      have huv' : u * d + 2 * v * (m : ℤ) = 1 := by rw [hM_cast] at huv; linarith
      have h1 : (u : EisensteinInt) * (d : EisensteinInt) +
          2 * (v : EisensteinInt) * (m : EisensteinInt) = 1 := by
        have hcast := congrArg (Int.cast : ℤ → EisensteinInt) huv'
        push_cast at hcast
        exact hcast
      linear_combination h1
    rw [hφdef]
    simp only
    have hmod_iff : (d * x + d * y) % 2 = 0 ↔ (x + y) % 2 = 0 := by
      obtain ⟨j, rfl⟩ : ∃ j, d = 2 * j + 1 := ⟨d / 2, by omega⟩
      have e : (2 * j + 1) * x + (2 * j + 1) * y = 2 * (j * (x + y)) + (x + y) := by ring
      rw [e]; omega
    by_cases he : (x + y) % 2 = 0
    · rw [if_pos (hmod_iff.mpr he), if_pos he]
      obtain ⟨r, hr⟩ : ∃ r, x + y = 2 * r := ⟨(x + y) / 2, by omega⟩
      have hdiv1 : (x + y) / 2 = r := by omega
      have hdiv2 : (d * x + d * y) / 2 = d * r := by
        have : d * x + d * y = 2 * (d * r) := by linear_combination d * hr
        omega
      have hmulZ : (⟨d * r, d * y⟩ : EisensteinInt) = (d : EisensteinInt) * ⟨r, y⟩ := by
        refine EisensteinInt.ext ?_ ?_ <;> simp
      rw [hdiv1, hdiv2, hmulZ, map_mul, map_mul, hint d hunit]
      rfl
    · rw [if_neg (mt hmod_iff.mp he), if_neg he, mul_zero]
  refine ⟨3 * M ^ 2, by positivity, fun p hp ↦ prime_dvd_level3 h6 p hp,
    cuspTh3 hM h6M hφ heven hε, fun n ↦ ?_⟩
  have hper : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 (3 * M ^ 2)).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples 1
  have h1 := ModularFormClass.qExpansion_coeff_unique (c := coeffTh3 φ) one_pos hper
    (f := cuspTh3 hM h6M hφ heven hε) (fun τ ↦ hasSum_coeffTh3 (hφ.bounded hM) heven τ) n
  rw [← h1]
  unfold coeffTh3
  congr 1
  let ι : EisensteinInt → ℤ × ℤ := fun z ↦ (2 * z.a - z.b, z.b)
  have hι_inj : Function.Injective ι := by
    intro z₁ z₂ heq
    have h2 : z₁.b = z₂.b := (Prod.mk.inj heq).2
    have h1' : 2 * z₁.a - z₁.b = 2 * z₂.a - z₂.b := (Prod.mk.inj heq).1
    exact EisensteinInt.ext (by omega) h2
  have hsupp : Function.support
      (fun p : ℤ × ℤ ↦ if p.1 ^ 2 + 3 * p.2 ^ 2 = 4 * (n : ℤ) then φ p.1 p.2 * (p.1 : ℂ) else 0)
      ⊆ Set.range ι := by
    intro p hp
    rw [Function.mem_support] at hp
    by_cases he : (p.1 + p.2) % 2 = 0
    · exact ⟨⟨(p.1 + p.2) / 2, p.2⟩, Prod.ext (by dsimp [ι]; omega) rfl⟩
    · exfalso
      apply hp
      rw [heven p.1 p.2 he, zero_mul]
      split_ifs <;> rfl
  rw [← hι_inj.tsum_eq hsupp]
  refine tsum_congr fun z ↦ ?_
  dsimp only [ι]
  have hnorm_iff : ((2 * z.a - z.b) ^ 2 + 3 * z.b ^ 2 = 4 * (n : ℤ)) ↔ (z.norm = (n : ℤ)) := by
    rw [← EisensteinInt.four_mul_norm z]
    omega
  have hphi_z : φ (2 * z.a - z.b) z.b =
      χ (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt)) z) := by
    rw [hφdef]
    simp only
    have he : (2 * z.a - z.b + z.b) % 2 = 0 := by omega
    have hd : (2 * z.a - z.b + z.b) / 2 = z.a := by omega
    rw [if_pos he, hd]
  simp only [hnorm_iff, hphi_z, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]

end CuspFormLevel

end DirectWeakBSD_Theta3Level

theorem LaplaceCMModel.sextic : LaplaceCMModel.H1 :=
  DirectWeakBSD_SexticHecke.main_of_theta3 DirectWeakBSD_Theta3Level.theta3_level

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7228037465ed5627b50dadee03aecc5d05c1429/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2.lean (via LTS Wiki)

namespace LaplaceCMBridge
open Filter Topology

def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (W : WeierstrassCurve ℤ)
    (C : WeierstrassCurve.VariableChange ℚ),
    C • (E : WeierstrassCurve ℚ) = W.map (Int.castRingHom ℚ) →
    ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W.Δ →
      E.LFunction p = (p : ℤ) + 1 -
          (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) ∧
        ∀ k : ℕ, E.LFunction (p ^ (k + 2)) =
          E.LFunction p * E.LFunction (p ^ (k + 1)) - (p : ℤ) * E.LFunction (p ^ k)

def H4 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (s : ℂ), 3 / 2 < s.re →
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s

/-- A sequence with a recurrence of order two is the coefficient sequence of the inverse of a quadratic polynomial. -/
theorem local_series_mul (x : ℕ → ℂ) (t c z : ℂ) (h0 : x 0 = 1) (h1 : x 1 = t)
    (hrec : ∀ k, x (k + 2) = t * x (k + 1) - c * x k)
    (hs : Summable fun k ↦ x k * z ^ k) :
    (∑' k, x k * z ^ k) * (1 - t * z + c * z ^ 2) = 1 := by
  have hS : HasSum (fun k ↦ x k * z ^ k) (∑' k, x k * z ^ k) := hs.hasSum
  generalize (∑' k, x k * z ^ k) = S at hS ⊢
  -- the series without its first term
  have hA : HasSum (fun k ↦ x (k + 1) * z ^ (k + 1)) (S - x 0 * z ^ 0) := by
    have h := (hasSum_nat_add_iff' (f := fun k ↦ x k * z ^ k) 1).mpr hS
    rw [Finset.sum_range_one] at h
    exact h
  -- the series without its first two terms
  have hB : HasSum (fun k ↦ x (k + 2) * z ^ (k + 2)) (S - (x 0 * z ^ 0 + x 1 * z ^ 1)) := by
    have h := (hasSum_nat_add_iff' (f := fun k ↦ x k * z ^ k) 2).mpr hS
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    exact h
  -- the same series, computed with the recurrence
  have hC : HasSum (fun k ↦ x (k + 2) * z ^ (k + 2))
      (t * z * (S - x 0 * z ^ 0) - c * z ^ 2 * S) := by
    have h := (hA.mul_left (t * z)).sub (hS.mul_left (c * z ^ 2))
    refine h.congr_fun fun k ↦ ?_
    rw [hrec k]
    ring
  have hEq : S - (x 0 * z ^ 0 + x 1 * z ^ 1) = t * z * (S - x 0 * z ^ 0) - c * z ^ 2 * S :=
    hB.unique hC
  rw [h0, h1] at hEq
  linear_combination hEq

/-- The term of a Dirichlet series at a power of a prime, as a power of p ^ (-s). -/
theorem LSeries_term_prime_pow (a : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (s : ℂ) (k : ℕ) :
    LSeries.term a s (p ^ k) = a (p ^ k) * ((p : ℂ) ^ (-s)) ^ k := by
  rw [LSeries.term_of_ne_zero (pow_ne_zero k hp.ne_zero), div_eq_mul_inv, Nat.cast_pow,
    Complex.cpow_neg, inv_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

/-- The local factor at a prime as a power series in z = p ^ (-s). -/
theorem tsum_term_prime_pow (a : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (s : ℂ) :
    (∑' k : ℕ, LSeries.term a s (p ^ k)) = ∑' k : ℕ, a (p ^ k) * ((p : ℂ) ^ (-s)) ^ k :=
  tsum_congr fun k ↦ LSeries_term_prime_pow a hp s k

/-- Summability of the local factor from summability of the Dirichlet series. -/
theorem summable_term_prime_pow {a : ℕ → ℂ} {s : ℂ} (hs : LSeriesSummable a s) {p : ℕ} (hp : p.Prime) :
    Summable fun k : ℕ ↦ a (p ^ k) * ((p : ℂ) ^ (-s)) ^ k := by
  have h : Summable fun k : ℕ ↦ LSeries.term a s (p ^ k) :=
    Summable.comp_injective hs (Nat.pow_right_injective hp.two_le)
  exact h.congr fun k ↦ LSeries_term_prime_pow a hp s k

/-- The terms of a Dirichlet series with multiplicative coefficients are multiplicative. -/
theorem LSeries_term_mul_of_coprime {a : ℕ → ℂ}
    (ha : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) (s : ℂ) {m n : ℕ}
    (h : m.Coprime n) :
    LSeries.term a s (m * n) = LSeries.term a s m * LSeries.term a s n := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [zero_mul, LSeries.term_zero, zero_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [mul_zero, LSeries.term_zero, mul_zero]
  rw [LSeries.term_of_ne_zero (mul_ne_zero hm hn), LSeries.term_of_ne_zero hm,
    LSeries.term_of_ne_zero hn, ha m n h, Nat.cast_mul, Complex.natCast_mul_natCast_cpow,
    mul_div_mul_comm]

/-- The Euler product of a Dirichlet series with multiplicative coefficients, as a product over all natural numbers: the factor is the local factor at a prime and 1 elsewhere. -/
theorem LSeries_hasProd_mulIndicator_of_coprime {a : ℕ → ℂ} (ha1 : a 1 = 1)
    (ha : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n)
    {s : ℂ} (hsa : LSeriesSummable a s) :
    HasProd (Set.mulIndicator {p : ℕ | Nat.Prime p} fun p ↦ ∑' e : ℕ, LSeries.term a s (p ^ e))
      (LSeries a s) := by
  have h1 : LSeries.term a s 1 = 1 := by
    rw [LSeries.term_of_ne_zero one_ne_zero, ha1, Nat.cast_one, Complex.one_cpow, div_one]
  exact EulerProduct.eulerProduct_hasProd_mulIndicator h1
    (fun {m n} h ↦ LSeries_term_mul_of_coprime ha s h) (Summable.norm hsa) (LSeries.term_zero a s)

/-- Two multiplicative sequences that agree on the powers of every prime outside a finite set have Dirichlet series that differ by the local factors at that set. -/
theorem LSeries_mul_prod_local {a b : ℕ → ℂ} (S : Finset ℕ)
    (ha1 : a 1 = 1) (hb1 : b 1 = 1)
    (ha : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n)
    (hb : ∀ m n : ℕ, m.Coprime n → b (m * n) = b m * b n)
    (hab : ∀ p : ℕ, p.Prime → p ∉ S → ∀ k : ℕ, a (p ^ k) = b (p ^ k))
    {s : ℂ} (hsa : LSeriesSummable a s) (hsb : LSeriesSummable b s) :
    LSeries a s * ∏ p ∈ S.filter Nat.Prime, ∑' k : ℕ, LSeries.term b s (p ^ k) =
      LSeries b s * ∏ p ∈ S.filter Nat.Prime, ∑' k : ℕ, LSeries.term a s (p ^ k) := by
  -- the two Euler products, as products over all natural numbers of indicator families
  have hPa := LSeries_hasProd_mulIndicator_of_coprime ha1 ha hsa
  have hPb := LSeries_hasProd_mulIndicator_of_coprime hb1 hb hsb
  generalize hFa : (Set.mulIndicator {p : ℕ | Nat.Prime p}
    fun p ↦ ∑' e : ℕ, LSeries.term a s (p ^ e)) = Fa at hPa
  generalize hFb : (Set.mulIndicator {p : ℕ | Nat.Prime p}
    fun p ↦ ∑' e : ℕ, LSeries.term b s (p ^ e)) = Fb at hPb
  -- the indicator families give back the local factors at the primes of S
  have hTa : ∏ p ∈ S.filter Nat.Prime, Fa p =
      ∏ p ∈ S.filter Nat.Prime, ∑' k : ℕ, LSeries.term a s (p ^ k) := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [← hFa]
    exact Set.mulIndicator_of_mem (Finset.mem_filter.mp hp).2 _
  have hTb : ∏ p ∈ S.filter Nat.Prime, Fb p =
      ∏ p ∈ S.filter Nat.Prime, ∑' k : ℕ, LSeries.term b s (p ^ k) := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [← hFb]
    exact Set.mulIndicator_of_mem (Finset.mem_filter.mp hp).2 _
  -- away from the primes of S the two indicator families agree
  have hoff : ∀ p : ℕ, p ∉ S.filter Nat.Prime → Fa p = Fb p := by
    intro p hp
    rw [← hFa, ← hFb]
    by_cases hpp : Nat.Prime p
    · have hpS : p ∉ S := fun h ↦ hp (Finset.mem_filter.mpr ⟨h, hpp⟩)
      rw [Set.mulIndicator_of_mem (show p ∈ {p : ℕ | Nat.Prime p} from hpp),
        Set.mulIndicator_of_mem (show p ∈ {p : ℕ | Nat.Prime p} from hpp)]
      refine tsum_congr fun k ↦ ?_
      rw [LSeries.term_def, LSeries.term_def, hab p hpp hpS k]
    · rw [Set.mulIndicator_of_notMem (show p ∉ {p : ℕ | Nat.Prime p} from hpp),
        Set.mulIndicator_of_notMem (show p ∉ {p : ℕ | Nat.Prime p} from hpp)]
  rw [← hTa, ← hTb]
  -- the identity holds for every finite product that contains the primes of S
  have key : ∀ U : Finset ℕ, S.filter Nat.Prime ⊆ U →
      (∏ p ∈ U, Fa p) * ∏ p ∈ S.filter Nat.Prime, Fb p =
        (∏ p ∈ U, Fb p) * ∏ p ∈ S.filter Nat.Prime, Fa p := by
    intro U hU
    have hsd : ∏ p ∈ U \ S.filter Nat.Prime, Fa p = ∏ p ∈ U \ S.filter Nat.Prime, Fb p :=
      Finset.prod_congr rfl fun p hp ↦ hoff p (Finset.mem_sdiff.mp hp).2
    rw [← Finset.prod_sdiff (f := Fa) hU, ← Finset.prod_sdiff (f := Fb) hU, hsd]
    exact mul_right_comm _ _ _
  -- pass to the limit along the finite sets of natural numbers; no division is needed
  have h1 : Filter.Tendsto
      (fun U : Finset ℕ ↦ (∏ p ∈ U, Fa p) * ∏ p ∈ S.filter Nat.Prime, Fb p)
      Filter.atTop (nhds (LSeries a s * ∏ p ∈ S.filter Nat.Prime, Fb p)) :=
    Filter.Tendsto.mul_const _ hPa
  have h2 : Filter.Tendsto
      (fun U : Finset ℕ ↦ (∏ p ∈ U, Fb p) * ∏ p ∈ S.filter Nat.Prime, Fa p)
      Filter.atTop (nhds (LSeries b s * ∏ p ∈ S.filter Nat.Prime, Fa p)) :=
    Filter.Tendsto.mul_const _ hPb
  refine tendsto_nhds_unique_of_eventuallyEq h1 h2 ?_
  filter_upwards [Filter.eventually_ge_atTop (S.filter Nat.Prime)] with U hU
  exact key U hU

section PrimePowers

/- ### Prime power coefficients of the L-function

The lemmas of this section are copied without change from `hecke.lean` (namespace `OMAHecke`). -/

open IsDedekindDomain NumberField ArithmeticFunction

/-- The Dirichlet product of two arithmetic functions at a prime power. -/
theorem mul_apply_prime_pow {R : Type*} [CommSemiring R] (f g : ArithmeticFunction R)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ x ∈ Finset.range (k + 1), f (p ^ x) * g (p ^ (k - x)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ f a * g b),
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)) hp.pos]

/-- The unit arithmetic function at a prime power. -/
theorem one_apply_prime_pow {R : Type*} [CommSemiring R] {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (1 : ArithmeticFunction R) (p ^ j) = if j = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · rw [ArithmeticFunction.one_apply_ne (Nat.one_lt_pow hj.ne' hp.one_lt).ne', if_neg hj.ne']

/-- A product with a factor that looks like the unit on the powers of `p`. -/
theorem mul_apply_prime_pow_of_trivial {R : Type*} [CommSemiring R] (f g : ArithmeticFunction R)
    {p : ℕ} (hp : p.Prime) (hg : ∀ j, g (p ^ j) = if j = 0 then 1 else 0) (k : ℕ) :
    (f * g) (p ^ k) = f (p ^ k) := by
  rw [mul_apply_prime_pow f g hp, Finset.sum_eq_single k]
  · rw [Nat.sub_self, hg 0, if_pos rfl, mul_one]
  · intro b hb hbk
    have hlt : b < k + 1 := Finset.mem_range.mp hb
    rw [hg, if_neg (by omega), mul_zero]
  · intro h
    simp at h

/-- Finite products of factors that look like the unit on the powers of `p`. -/
theorem prod_apply_prime_pow_of_trivial {R : Type*} [CommSemiring R] {ι : Type*}
    (f : ι → ArithmeticFunction R) {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ j, f i (p ^ j) = if j = 0 then 1 else 0) (j : ℕ) :
    (∏ i ∈ s, f i) (p ^ j) = if j = 0 then 1 else 0 := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => simpa using one_apply_prime_pow (R := R) hp j
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, mul_apply_prime_pow_of_trivial _ _ hp
      (fun j ↦ ih (fun i' hi' ↦ h i' (Finset.mem_insert_of_mem hi')) j)]
    exact h i (Finset.mem_insert_self i s) j

/-- A local factor at a prime `q` looks like the unit on the powers of another prime `p`. -/
theorem ofPowerSeries_apply_prime_pow_of_ne {R : Type*} [CommSemiring R] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) (F : PowerSeries R)
    (hF : F.constantCoeff = 1) (j : ℕ) :
    ofPowerSeries q F (p ^ j) = if j = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [hF]
  · rw [if_neg hj.ne', ofPowerSeries_apply hq.one_lt, Function.extend_apply']
    · rfl
    · rintro ⟨t, ht⟩
      have ht' : q ^ t = p ^ j := ht
      have ht0 : t ≠ 0 := by
        rintro rfl
        rw [pow_zero] at ht'
        exact (Nat.one_lt_pow hj.ne' hp.one_lt).ne ht'
      have hdvd : q ∣ p ^ j := ht' ▸ dvd_pow_self q ht0
      exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd))

/-- The residue field at a finite place of the rationals has as many elements as the prime. -/
theorem card_residueField (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) := by
  have : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  rw [Nat.card_congr ((IsLocalRing.ResidueField.mapEquiv
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).trans
      PadicInt.residueField).toEquiv, Nat.card_zmod]

/-- Only finitely many finite places of the rationals have a residue field of bounded size. -/
theorem northcott_card : Northcott (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) := by
  simp only [card_residueField]
  refine ⟨fun n ↦ ?_⟩
  exact (Set.finite_Iic n).preimage (f := fun v : HeightOneSpectrum (𝓞 ℚ) ↦
    ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ))
    (fun v _ w _ h ↦ Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h))

/-- The coefficients of the inverse of `1 - a T + c T ^ 2`. -/
theorem coeff_of_quadratic_mul_eq_one (a c : ℤ) (S : PowerSeries ℤ)
    (h : ((1 - Polynomial.C a * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 :
      Polynomial ℤ) : PowerSeries ℤ) * S = 1) :
    PowerSeries.coeff 0 S = 1 ∧ PowerSeries.coeff 1 S = a ∧
      ∀ k, PowerSeries.coeff (k + 2) S =
        a * PowerSeries.coeff (k + 1) S - c * PowerSeries.coeff k S := by
  have hcoe : ((1 - Polynomial.C a * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 :
      Polynomial ℤ) : PowerSeries ℤ) =
        1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2 := by
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X, Polynomial.coe_pow, Polynomial.coe_one]
  have h'' : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2) * S
      = 1 := by
    rw [← hcoe]
    exact h
  have hS : S = 1 + PowerSeries.X *
      (PowerSeries.C a * S - PowerSeries.C c * (PowerSeries.X * S)) := by
    linear_combination h''
  have hsucc : ∀ n, PowerSeries.coeff (n + 1) S =
      a * PowerSeries.coeff n S - c * PowerSeries.coeff n (PowerSeries.X * S) := by
    intro n
    conv_lhs => rw [hS]
    rw [map_add, PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), zero_add]
  have h0 : PowerSeries.coeff 0 S = 1 := by
    conv_lhs => rw [hS]
    rw [map_add, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_one, if_pos rfl, add_zero]
  refine ⟨h0, ?_, fun k ↦ ?_⟩
  · rw [hsucc 0, h0, PowerSeries.coeff_zero_X_mul]
    ring
  · rw [show k + 2 = (k + 1) + 1 from rfl, hsucc (k + 1), PowerSeries.coeff_succ_X_mul]

/-- The constant coefficient of the local power series. -/
theorem constantCoeff_localPowerSeries (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  simp

/-- The coefficient of the L-function at a prime power is the coefficient of the local power
series at that prime. -/
theorem LFunction_prime_pow (E : WeierstrassCurve ℚ) (p : Nat.Primes) (k : ℕ) :
    E.LFunction ((p : ℕ) ^ k) = PowerSeries.coeff k
      ((E.baseChange ((Rat.HeightOneSpectrum.primesEquiv.symm p :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPowerSeries
          ((Rat.HeightOneSpectrum.primesEquiv.symm p :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ)) := by
  classical
  set v₀ : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm p with hv₀
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun v ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  let F : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ := fun v ↦
    (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  have : Northcott q := northcott_card
  have hF : ∀ v, (F v).constantCoeff = 1 := fun v ↦ constantCoeff_localPowerSeries _ _
  have hev := tendsTo_eulerProduct_ofPowerSeries q F hF ((p : ℕ) ^ k)
  obtain ⟨s, hs, hv₀s⟩ := (hev.and (Filter.eventually_ge_atTop {v₀})).exists
  have hmem : v₀ ∈ s := Finset.singleton_subset_iff.mp hv₀s
  have hL : E.LFunction ((p : ℕ) ^ k) =
      (∏ i ∈ s, ofPowerSeries (q i) (F i)) ((p : ℕ) ^ k) := hs.symm
  have hq : ∀ v, q v = ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) :=
    fun v ↦ card_residueField v
  rw [hL, ← Finset.mul_prod_erase s _ hmem, mul_apply_prime_pow_of_trivial _ _ p.2
    (prod_apply_prime_pow_of_trivial _ p.2 _ ?_)]
  · have hq₀ : q v₀ = (p : ℕ) := by rw [hq, hv₀, Equiv.apply_symm_apply]
    rw [hq₀, ofPowerSeries_apply_pow p.2.one_lt]
  · intro i hi j
    have hne : i ≠ v₀ := (Finset.mem_erase.mp hi).1
    rw [hq i]
    refine ofPowerSeries_apply_prime_pow_of_ne p.2 (Rat.HeightOneSpectrum.primesEquiv i).2
      (fun h ↦ hne ?_) _ (hF i) j
    rw [hv₀, Equiv.eq_symm_apply]
    exact Subtype.ext h

end PrimePowers

section LocalFactor

/- ### The local factor at a prime -/

/-- A Weierstrass curve over a finite ring has finitely many points: a point is determined by its
coordinates, the point at infinity being sent to `none`. -/
theorem finite_affinePoint {k : Type*} [CommRing k] [Finite k] (W : WeierstrassCurve.Affine k) :
    Finite W.Point := by
  refine Finite.of_injective (fun P : W.Point ↦ (match P with
    | .zero => none
    | .some x y _ => some (x, y) : Option (k × k))) ?_
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) hPQ
  · rfl
  · simp at hPQ
  · simp at hPQ
  · simp only [Option.some.injEq, Prod.mk.injEq] at hPQ
    obtain ⟨rfl, rfl⟩ := hPQ
    rfl

/-- The number of points of a Weierstrass curve over a finite ring is positive: there is the
point at infinity. -/
theorem card_affinePoint_pos {k : Type*} [CommRing k] [Finite k]
    (W : WeierstrassCurve.Affine k) : 0 < Nat.card W.Point := by
  have hfin : Finite W.Point := finite_affinePoint W
  have hne : Nonempty W.Point := ⟨WeierstrassCurve.Affine.Point.zero⟩
  exact Nat.card_pos

/-- The value of `T ^ 2 - a T + q` at `T = q`, when `a = q + 1 - N` with `N` positive: it is
`N * q`. -/
theorem quadratic_good_ne_zero {q N : ℤ} (hq : 1 < q) (hN : 0 < N) :
    q ^ 2 - (q + 1 - N) * q + q ≠ 0 := by
  have h : q ^ 2 - (q + 1 - N) * q + q = N * q := by ring
  rw [h]
  exact mul_ne_zero hN.ne' (by omega)

/-- The value of `T ^ 2 - a T` at `T = q`, when `a < q`: it is `(q - a) * q`. -/
theorem quadratic_bad_ne_zero {q a : ℤ} (hq : 1 < q) (ha : a < q) :
    q ^ 2 - a * q + 0 ≠ 0 := by
  have h : q ^ 2 - a * q + 0 = (q - a) * q := by ring
  rw [h]
  exact mul_ne_zero (by omega) (by omega)

/-- The local polynomial is `1 - a T + c T ^ 2`, with `c` the size `q` of the residue field or
`c = 0`, and it does not vanish at `T = 1 / q`, that is, `q ^ 2 - a q + c` is not zero. -/
theorem exists_localPolynomial_eq_of_card (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) :
    ∃ a c : ℤ, (c = (Nat.card (IsLocalRing.ResidueField R) : ℤ) ∨ c = 0) ∧
      W.localPolynomial R =
        1 - Polynomial.C a * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 ∧
      (Nat.card (IsLocalRing.ResidueField R) : ℤ) ^ 2 -
        a * (Nat.card (IsLocalRing.ResidueField R) : ℤ) + c ≠ 0 := by
  have hfin : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by omega)
  have hq' : (1 : ℤ) < (Nat.card (IsLocalRing.ResidueField R) : ℤ) := by exact_mod_cast hq
  unfold WeierstrassCurve.localPolynomial
  split_ifs
  · -- good reduction: `a = q + 1 - N` and `c = q`, with `N` the number of points
    have hN : (0 : ℤ) < (Nat.card ((W.minimal R).reduction R).toAffine.Point : ℤ) := by
      exact_mod_cast card_affinePoint_pos ((W.minimal R).reduction R).toAffine
    exact ⟨_, _, Or.inl rfl, rfl, quadratic_good_ne_zero hq' hN⟩
  · -- split multiplicative reduction: `a = 1` and `c = 0`
    exact ⟨1, 0, Or.inr rfl, by simp, quadratic_bad_ne_zero hq' hq'⟩
  · -- nonsplit multiplicative reduction: `a = -1` and `c = 0`
    exact ⟨-1, 0, Or.inr rfl, by simp, quadratic_bad_ne_zero hq' (by omega)⟩
  · -- additive reduction: `a = 0` and `c = 0`
    exact ⟨0, 0, Or.inr rfl, by simp, quadratic_bad_ne_zero hq' (by omega)⟩

/-- The coefficients of the local power series satisfy a recurrence of order two, whose
characteristic polynomial `T ^ 2 - a T + c` does not vanish at the size `q` of the residue field;
here `a` is the coefficient of index one and `c = q` or `c = 0`. -/
theorem exists_localPowerSeries_recurrence_of_card (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) :
    ∃ c : ℤ, (c = (Nat.card (IsLocalRing.ResidueField R) : ℤ) ∨ c = 0) ∧
      (∀ k, PowerSeries.coeff (k + 2) (W.localPowerSeries R) =
        PowerSeries.coeff 1 (W.localPowerSeries R) *
          PowerSeries.coeff (k + 1) (W.localPowerSeries R)
            - c * PowerSeries.coeff k (W.localPowerSeries R)) ∧
      (Nat.card (IsLocalRing.ResidueField R) : ℤ) ^ 2 -
        PowerSeries.coeff 1 (W.localPowerSeries R) *
          (Nat.card (IsLocalRing.ResidueField R) : ℤ) + c ≠ 0 := by
  obtain ⟨a, c, hc, hP, hne⟩ := exists_localPolynomial_eq_of_card R W hq
  have hmul : ((1 - Polynomial.C a * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 :
      Polynomial ℤ) : PowerSeries ℤ) * W.localPowerSeries R = 1 := by
    rw [← hP]
    unfold WeierstrassCurve.localPowerSeries
    refine PowerSeries.mul_invOfUnit _ 1 ?_
    rw [hP]
    simp
  obtain ⟨-, h1, hrec⟩ := coeff_of_quadratic_mul_eq_one a c _ hmul
  refine ⟨c, hc, fun k ↦ ?_, ?_⟩
  · rw [h1]
    exact hrec k
  · rw [h1]
    exact hne

/-- The local factor of the L-function of a Weierstrass curve over the rationals at a prime p is 1 - a T + c T ^ 2 with c = p or c = 0, and it does not vanish at T = 1 / p. -/
theorem LFunction_local (E : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime) :
    ∃ c : ℤ, (c = (p : ℤ) ∨ c = 0) ∧
      (∀ k : ℕ, E.LFunction (p ^ (k + 2)) =
        E.LFunction p * E.LFunction (p ^ (k + 1)) - c * E.LFunction (p ^ k)) ∧
      (p : ℤ) ^ 2 - E.LFunction p * p + c ≠ 0 := by
  set P : Nat.Primes := ⟨p, hp⟩
  set v₀ : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) :=
    Rat.HeightOneSpectrum.primesEquiv.symm P with hv₀
  have hcard : Nat.card (IsLocalRing.ResidueField (v₀.adicCompletionIntegers ℚ)) = p := by
    rw [card_residueField, hv₀, Equiv.apply_symm_apply]
  obtain ⟨c, hc, hrec, hne⟩ := exists_localPowerSeries_recurrence_of_card
    (v₀.adicCompletionIntegers ℚ) (E.baseChange (v₀.adicCompletion ℚ))
    (by rw [hcard]; exact hp.one_lt)
  have hpow : ∀ k, E.LFunction (p ^ k) = PowerSeries.coeff k
      ((E.baseChange (v₀.adicCompletion ℚ)).localPowerSeries (v₀.adicCompletionIntegers ℚ)) :=
    fun k ↦ LFunction_prime_pow E P k
  have h1 : E.LFunction p = PowerSeries.coeff 1
      ((E.baseChange (v₀.adicCompletion ℚ)).localPowerSeries (v₀.adicCompletionIntegers ℚ)) := by
    have h := hpow 1
    rwa [pow_one] at h
  rw [hcard] at hc hne
  refine ⟨c, hc, fun k ↦ ?_, ?_⟩
  · rw [hpow, hpow, hpow, h1]
    exact hrec k
  · rw [h1]
    exact hne

end LocalFactor




/-- The local factors of the L-function are multiplicative. -/
theorem isMultiplicative_localEulerFactor (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : (W.localEulerFactor R).IsMultiplicative := by
  unfold WeierstrassCurve.localEulerFactor
  by_cases h : 1 < Nat.card (IsLocalRing.ResidueField R)
  · have hfin : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by omega)
    have hpp : IsPrimePow (Nat.card (IsLocalRing.ResidueField R)) := by
      have := Fintype.ofFinite (IsLocalRing.ResidueField R)
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.isPrimePow_card _
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hpp _
      (constantCoeff_localPowerSeries R W)
  · have h1 : ArithmeticFunction.ofPowerSeries (Nat.card (IsLocalRing.ResidueField R))
        (W.localPowerSeries R) = 1 := by
      ext n
      simp [ArithmeticFunction.ofPowerSeries, h, constantCoeff_localPowerSeries]
    rw [h1]
    exact ArithmeticFunction.isMultiplicative_one

/-- The L-function of a Weierstrass curve over a number field is multiplicative. -/
theorem isMultiplicative_LFunction {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    W.LFunction.IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  exact ArithmeticFunction.isMultiplicative_eulerProduct _
    fun p ↦ isMultiplicative_localEulerFactor _ _


/-- A Dirichlet series with a nonzero first coefficient that converges absolutely on
`Re s > 3/2` takes a nonzero value there. -/
theorem exists_LSeries_ne_zero_of_summable {a : ℕ → ℂ} (ha1 : a 1 ≠ 0)
    (hsum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable a s) :
    ∃ s : ℂ, 3 / 2 < s.re ∧ LSeries a s ≠ 0 := by
  have habs : LSeries.abscissaOfAbsConv a ≤ ((3 / 2 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      hsum y (by simpa using hy)
  have hne : ¬ ((fun x : ℝ ↦ LSeries a x) =ᶠ[atTop] 0) := by
    rw [LSeries_eventually_eq_zero_iff']
    rintro (h0 | htop)
    · exact ha1 (h0 1 one_ne_zero)
    · rw [htop] at habs
      exact absurd habs (by simp)
  have hfreq : ∃ᶠ x : ℝ in atTop, LSeries a x ≠ 0 := by
    rw [Filter.EventuallyEq] at hne
    exact Filter.not_eventually.mp hne
  obtain ⟨x, hx0, hx⟩ := (hfreq.and_eventually (eventually_gt_atTop (3 / 2 : ℝ))).exists
  exact ⟨(x : ℂ), by simpa using hx, hx0⟩

/-- **Continuation through finitely many modified Euler factors.** Let the Dirichlet series of
`a` converge absolutely on `Re s > 3/2`, and suppose that on `Re s > 2` it satisfies
`LSeries a s * QE s = Λ s * Qf s` with `Λ`, `QE`, `Qf` entire and `QE 1 ≠ 0`. Then the series has
a meromorphic continuation to the whole plane, namely `Λ * Qf / QE`, and the order of this
continuation at `1` is a natural number. -/
theorem exists_meromorphic_of_local_factors
    (a : ℕ → ℂ) (Λ QE Qf : ℂ → ℂ) (hΛ : Differentiable ℂ Λ)
    (hQE : Differentiable ℂ QE) (hQf : Differentiable ℂ Qf) (hQE1 : QE 1 ≠ 0)
    (ha1 : a 1 ≠ 0) (hsum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable a s)
    (heq : ∀ s : ℂ, 2 < s.re → LSeries a s * QE s = Λ s * Qf s) :
    ∃ (L : ℂ → ℂ) (n : ℕ), (∀ z, MeromorphicAt L z) ∧
      (∀ s : ℂ, 3 / 2 < s.re → L s = LSeries a s) ∧ meromorphicOrderAt L 1 = n := by
  classical
  have habs : LSeries.abscissaOfAbsConv a ≤ ((3 / 2 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      hsum y (by simpa using hy)
  have hsub : {z : ℂ | (3 / 2 : ℝ) < z.re} ⊆ {z : ℂ | LSeries.abscissaOfAbsConv a < z.re} :=
    fun z hz ↦ lt_of_le_of_lt habs (by exact_mod_cast hz)
  have hLan : AnalyticOnNhd ℂ (LSeries a) {z : ℂ | (3 / 2 : ℝ) < z.re} :=
    (LSeries_analyticOnNhd a).mono hsub
  have hUopen : IsOpen {z : ℂ | (3 / 2 : ℝ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ {z : ℂ | (3 / 2 : ℝ) < z.re} := convex_halfSpace_re_gt _
  have hG : Differentiable ℂ (fun s ↦ Λ s * Qf s) := hΛ.mul hQf
  -- the identity extends from `Re s > 2` to `Re s > 3/2`
  have h1 : ∀ s : ℂ, 3 / 2 < s.re → LSeries a s * QE s = Λ s * Qf s := by
    intro s hs
    have h3 : (3 : ℂ) ∈ {z : ℂ | (3 / 2 : ℝ) < z.re} := by
      show (3 / 2 : ℝ) < (3 : ℂ).re
      norm_num
    have hev : (fun s ↦ LSeries a s * QE s) =ᶠ[𝓝 (3 : ℂ)] fun s ↦ Λ s * Qf s := by
      have hopen : IsOpen {z : ℂ | 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hopen.mem_nhds (show (2 : ℝ) < (3 : ℂ).re by norm_num)] with z hz
      exact heq z hz
    exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun z hz ↦ (hLan z hz).mul (hQE.analyticAt z)) (fun z _ ↦ hG.analyticAt z)
      hconv.isPreconnected h3 hev (show (3 / 2 : ℝ) < s.re by exact_mod_cast hs)
  -- `QE` is not locally zero anywhere
  have hQEnz : ∀ z : ℂ, ∀ᶠ w in 𝓝[≠] z, QE w ≠ 0 := by
    intro z
    rcases (hQE.analyticAt z).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
    · exfalso
      exact hQE1 (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (fun w _ ↦ hQE.analyticAt w) isPreconnected_univ (Set.mem_univ z) h0 (Set.mem_univ 1))
    · exact hne
  refine ⟨fun s ↦ if 3 / 2 < s.re then LSeries a s else Λ s * Qf s / QE s, ?_⟩
  have hLeq : ∀ z : ℂ, (fun s ↦ if 3 / 2 < s.re then LSeries a s else Λ s * Qf s / QE s)
      =ᶠ[𝓝[≠] z] fun s ↦ Λ s * Qf s / QE s := by
    intro z
    filter_upwards [hQEnz z] with w hw
    by_cases hre : 3 / 2 < w.re
    · rw [if_pos hre, eq_div_iff hw]
      exact h1 w hre
    · rw [if_neg hre]
  have hmer : ∀ z : ℂ, MeromorphicAt (fun s ↦ Λ s * Qf s / QE s) z := fun z ↦
    (hG.analyticAt z).meromorphicAt.div (hQE.analyticAt z).meromorphicAt
  have han1 : AnalyticAt ℂ (fun s ↦ Λ s * Qf s / QE s) 1 :=
    (hG.analyticAt 1).div (hQE.analyticAt 1) hQE1
  have hfin : analyticOrderAt (fun s ↦ Λ s * Qf s / QE s) 1 ≠ ⊤ := by
    intro htop
    have hev : (fun s ↦ Λ s * Qf s / QE s) =ᶠ[𝓝 1] 0 := analyticOrderAt_eq_top.mp htop
    have hQEc : ∀ᶠ w in 𝓝 (1 : ℂ), QE w ≠ 0 := hQE.continuous.continuousAt.eventually_ne hQE1
    have hGev : (fun s ↦ Λ s * Qf s) =ᶠ[𝓝 1] 0 := by
      filter_upwards [hev, hQEc] with w hw hq
      have h0 : Λ w * Qf w / QE w = 0 := hw
      rcases div_eq_zero_iff.mp h0 with h | h
      · exact h
      · exact absurd h hq
    have hGzero : Set.EqOn (fun s ↦ Λ s * Qf s) 0 Set.univ :=
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun w _ ↦ hG.analyticAt w)
        isPreconnected_univ (Set.mem_univ 1) hGev
    obtain ⟨s₀, hs₀, hne⟩ := exists_LSeries_ne_zero_of_summable ha1 hsum
    have hcont : ContinuousAt (LSeries a) s₀ := (hLan s₀ hs₀).continuousAt
    have hev2 : ∀ᶠ w in 𝓝 s₀, QE w = 0 := by
      filter_upwards [hcont.eventually_ne hne, hUopen.mem_nhds hs₀] with w hw hwU
      have h := h1 w hwU
      rw [show Λ w * Qf w = 0 from hGzero (Set.mem_univ w)] at h
      exact (mul_eq_zero.mp h).resolve_left hw
    have hev3 : ∀ᶠ w in 𝓝[≠] s₀, QE w = 0 := hev2.filter_mono nhdsWithin_le_nhds
    obtain ⟨w, hw0, hwne⟩ := (hev3.and (hQEnz s₀)).exists
    exact hwne hw0
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  refine ⟨n, fun z ↦ (hmer z).congr (hLeq z).symm, fun s hs ↦ if_pos hs, ?_⟩
  rw [meromorphicOrderAt_congr (hLeq 1), han1.meromorphicOrderAt_eq, ← hn]
  rfl

/-- For a group of width one at the cusp at infinity, a sequence that agrees with the
`q`-expansion coefficients of a weight-two cusp form for `n ≥ 1` has an absolutely convergent
Dirichlet series on `Re s > 2`, equal to the Hecke L-function of the form. -/
theorem hecke_series_of_two_lt {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    {F : Type*} [FunLike F UpperHalfPlane ℂ] [CuspFormClass F Γ 2]
    (hw : Γ.strictWidthInfty = 1) (f : F) (c : ℕ → ℂ)
    (hc : ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = c n)
    {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable c s ∧ ModularForm.L (two_pos : (0 : ℤ) < 2) f s = LSeries c s := by
  have h := CuspForm.hasSum_L (two_pos : (0 : ℤ) < 2) f (s := s) (by push_cast; linarith)
  rw [hw] at h
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at h
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
    linarith
  have he : LSeries.term c s =
      fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n / (n : ℂ) ^ s := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Complex.zero_cpow hs0]
    · rw [LSeries.term_of_ne_zero hn.ne', hc n hn]
  refine ⟨?_, ?_⟩
  · show Summable (LSeries.term c s)
    rw [he]
    exact h.summable
  · show ModularForm.L (two_pos : (0 : ℤ) < 2) f s = ∑' n, LSeries.term c s n
    rw [he]
    exact h.tsum_eq.symm

/-- The local polynomials turn the Euler factor comparison into an identity without
denominators. -/
theorem LSeries_mul_local_polys {a b : ℕ → ℂ} (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime)
    (ha1 : a 1 = 1) (hb1 : b 1 = 1)
    (ha : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n)
    (hb : ∀ m n : ℕ, m.Coprime n → b (m * n) = b m * b n)
    (hab : ∀ p : ℕ, p.Prime → p ∉ T → ∀ k : ℕ, a (p ^ k) = b (p ^ k))
    (cE cf : ℕ → ℂ)
    (haE : ∀ p ∈ T, ∀ k : ℕ, a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - cE p * a (p ^ k))
    (hbf : ∀ p ∈ T, ∀ k : ℕ, b (p ^ (k + 2)) = b p * b (p ^ (k + 1)) - cf p * b (p ^ k))
    {s : ℂ} (hsa : LSeriesSummable a s) (hsb : LSeriesSummable b s) :
    LSeries a s * ∏ p ∈ T, (1 - a p * (p : ℂ) ^ (-s) + cE p * ((p : ℂ) ^ (-s)) ^ 2) =
      LSeries b s * ∏ p ∈ T, (1 - b p * (p : ℂ) ^ (-s) + cf p * ((p : ℂ) ^ (-s)) ^ 2) := by
  have hfilter : T.filter Nat.Prime = T := Finset.filter_true_of_mem hT
  have key := LSeries_mul_prod_local T ha1 hb1 ha hb hab hsa hsb
  rw [hfilter] at key
  have hA : ∀ p ∈ T, (∑' k : ℕ, LSeries.term a s (p ^ k)) *
      (1 - a p * (p : ℂ) ^ (-s) + cE p * ((p : ℂ) ^ (-s)) ^ 2) = 1 := by
    intro p hp
    rw [tsum_term_prime_pow a (hT p hp) s]
    exact local_series_mul (fun k ↦ a (p ^ k)) (a p) (cE p) ((p : ℂ) ^ (-s))
      (by simpa using ha1) (by simp) (haE p hp) (summable_term_prime_pow hsa (hT p hp))
  have hB : ∀ p ∈ T, (∑' k : ℕ, LSeries.term b s (p ^ k)) *
      (1 - b p * (p : ℂ) ^ (-s) + cf p * ((p : ℂ) ^ (-s)) ^ 2) = 1 := by
    intro p hp
    rw [tsum_term_prime_pow b (hT p hp) s]
    exact local_series_mul (fun k ↦ b (p ^ k)) (b p) (cf p) ((p : ℂ) ^ (-s))
      (by simpa using hb1) (by simp) (hbf p hp) (summable_term_prime_pow hsb (hT p hp))
  have hA' : (∏ p ∈ T, ∑' k : ℕ, LSeries.term a s (p ^ k)) *
      ∏ p ∈ T, (1 - a p * (p : ℂ) ^ (-s) + cE p * ((p : ℂ) ^ (-s)) ^ 2) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one hA
  have hB' : (∏ p ∈ T, ∑' k : ℕ, LSeries.term b s (p ^ k)) *
      ∏ p ∈ T, (1 - b p * (p : ℂ) ^ (-s) + cf p * ((p : ℂ) ^ (-s)) ^ 2) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one hB
  linear_combination
    (∏ p ∈ T, (1 - a p * (p : ℂ) ^ (-s) + cE p * ((p : ℂ) ^ (-s)) ^ 2)) *
        (∏ p ∈ T, (1 - b p * (p : ℂ) ^ (-s) + cf p * ((p : ℂ) ^ (-s)) ^ 2)) * key -
      (LSeries a s * ∏ p ∈ T, (1 - a p * (p : ℂ) ^ (-s) + cE p * ((p : ℂ) ^ (-s)) ^ 2)) * hB' +
      (LSeries b s * ∏ p ∈ T, (1 - b p * (p : ℂ) ^ (-s) + cf p * ((p : ℂ) ^ (-s)) ^ 2)) * hA'

/-- A finite product of local polynomials in `p ^ (-s)` is an entire function of `s`. -/
theorem differentiable_local_polys (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (u c : ℕ → ℂ) :
    Differentiable ℂ fun s : ℂ ↦
      ∏ p ∈ T, (1 - u p * (p : ℂ) ^ (-s) + c p * ((p : ℂ) ^ (-s)) ^ 2) := by
  refine Differentiable.fun_finsetProd fun p hp ↦ ?_
  have hz : Differentiable ℂ fun s : ℂ ↦ (p : ℂ) ^ (-s) :=
    (differentiable_id.neg).const_cpow (Or.inl (Nat.cast_ne_zero.mpr (hT p hp).ne_zero))
  exact ((differentiable_const _).sub ((differentiable_const _).mul hz)).add
    ((differentiable_const _).mul (hz.pow 2))

/-- An integral model of an elliptic curve has nonzero discriminant. -/
theorem Δ_ne_zero_of_integral_model (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (V : WeierstrassCurve ℤ) (D : WeierstrassCurve.VariableChange ℚ)
    (hV : D • (E : WeierstrassCurve ℚ) = V.map (Int.castRingHom ℚ)) : V.Δ ≠ 0 := by
  intro h0
  have h := congrArg WeierstrassCurve.Δ hV
  rw [WeierstrassCurve.variableChange_Δ, WeierstrassCurve.map_Δ, h0, map_zero] at h
  rcases mul_eq_zero.mp h with hu | hE
  · exact absurd hu (pow_ne_zero _ (Units.ne_zero _))
  · exact E.isUnit_Δ.ne_zero hE

/-- **Modularity outside finitely many primes gives the meromorphic continuation.** If an integral
model `W'` of `E` and a normalised weight two eigenform `f` on `Γ₀(N)` have the same `p`-th
coefficient at every prime not dividing `N Δ(W')`, then `L(E, s)` has a meromorphic continuation
whose order at `1` is a natural number. -/
theorem meromorphic_of_modular_model (h3 : H3) (h4 : H4)
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (W' : WeierstrassCurve ℤ)
    (D : WeierstrassCurve.VariableChange ℚ)
    (hEW' : D • (E : WeierstrassCurve ℚ) = W'.map (Int.castRingHom ℚ))
    (N : ℕ) (hN : 0 < N) (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2)
    (hf1 : (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1)
    (hfmul : ∀ m n : ℕ, m.Coprime n → (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
      (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n)
    (hfgood : ∀ p r : ℕ, p.Prime → ¬ p ∣ N → (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (r + 2)) =
      (UpperHalfPlane.qExpansion 1 f).coeff p * (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (r + 1)) -
        p * (UpperHalfPlane.qExpansion 1 f).coeff (p ^ r))
    (hfbad : ∀ p r : ℕ, p.Prime → p ∣ N → (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (r + 2)) =
      (UpperHalfPlane.qExpansion 1 f).coeff p * (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (r + 1)))
    (hfa : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
      (UpperHalfPlane.qExpansion 1 f).coeff p = (((Nat.card (ZMod p) : ℤ) + 1 -
        (Nat.card (W'.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ)) :
    ∃ (L : ℂ → ℂ) (n : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = n := by
  classical
  have : NeZero N := ⟨hN.ne'⟩
  have hW'Δ : W'.Δ ≠ 0 := Δ_ne_zero_of_integral_model E W' D hEW'
  -- the exceptional primes
  have hNΔ : N * W'.Δ.natAbs ≠ 0 := Nat.mul_ne_zero hN.ne' (Int.natAbs_ne_zero.mpr hW'Δ)
  have hTprime : ∀ p ∈ (N * W'.Δ.natAbs).primeFactors, p.Prime :=
    fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  have hnotT : ∀ p : ℕ, p.Prime → p ∉ (N * W'.Δ.natAbs).primeFactors →
      ¬ p ∣ N ∧ ¬ (p : ℤ) ∣ W'.Δ := by
    intro p hp hpT
    have hnd : ¬ p ∣ N * W'.Δ.natAbs := fun hd ↦ hpT (Nat.mem_primeFactors.mpr ⟨hp, hd, hNΔ⟩)
    exact ⟨fun hd ↦ hnd (Dvd.dvd.mul_right hd _),
      fun hd ↦ hnd (Dvd.dvd.mul_left (Int.natCast_dvd.mp hd) _)⟩
  -- the coefficients of `E`
  have hmultE := isMultiplicative_LFunction (E : WeierstrassCurve ℚ)
  have ha1 : ((E.LFunction 1 : ℤ) : ℂ) = 1 := by rw [hmultE.map_one, Int.cast_one]
  have hamul : ∀ m n : ℕ, m.Coprime n →
      ((E.LFunction (m * n) : ℤ) : ℂ) = (E.LFunction m : ℂ) * (E.LFunction n : ℂ) := by
    intro m n hmn
    rw [hmultE.map_mul_of_coprime hmn, Int.cast_mul]
  choose! cE hcE using fun (p : ℕ) (hp : p.Prime) ↦ LFunction_local (E : WeierstrassCurve ℚ) hp
  -- agreement outside the exceptional primes
  have hab : ∀ p : ℕ, p.Prime → p ∉ (N * W'.Δ.natAbs).primeFactors → ∀ k : ℕ,
      ((E.LFunction (p ^ k) : ℤ) : ℂ) = (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) := by
    intro p hp hpT
    obtain ⟨hpN, hpΔ⟩ := hnotT p hp hpT
    obtain ⟨hap, harec⟩ := h3 E W' D hEW' p hp hpΔ
    have hbp : (UpperHalfPlane.qExpansion 1 f).coeff p = (E.LFunction p : ℂ) := by
      rw [hfa p hp hpΔ hpN, hap, Nat.card_zmod]
    intro k
    induction k using Nat.twoStepInduction with
    | zero => rw [pow_zero, ha1, hf1]
    | one => rw [pow_one, hbp]
    | more k ih0 ih1 =>
      rw [harec k, hfgood p k hp hpN, hbp, ← ih0, ← ih1]
      push_cast
      ring
  -- local recurrences at the exceptional primes
  have haE : ∀ p ∈ (N * W'.Δ.natAbs).primeFactors, ∀ k : ℕ,
      ((E.LFunction (p ^ (k + 2)) : ℤ) : ℂ) = (E.LFunction p : ℂ) * (E.LFunction (p ^ (k + 1)) : ℂ) -
        ((cE p : ℤ) : ℂ) * (E.LFunction (p ^ k) : ℂ) := by
    intro p hp k
    rw [(hcE p (hTprime p hp)).2.1 k]
    push_cast
    ring
  have hbf : ∀ p ∈ (N * W'.Δ.natAbs).primeFactors, ∀ k : ℕ,
      (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (k + 2)) =
        (UpperHalfPlane.qExpansion 1 f).coeff p * (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (k + 1)) -
          (if p ∣ N then (0 : ℂ) else (p : ℂ)) * (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) := by
    intro p hp k
    by_cases hd : p ∣ N
    · rw [if_pos hd, zero_mul, sub_zero]
      exact hfbad p k (hTprime p hp) hd
    · rw [if_neg hd]
      exact hfgood p k (hTprime p hp) hd
  -- summability
  have hsa : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s := h4 E
  have hw := CongruenceSubgroup.strictWidthInfty_Gamma0 N
  have hf2 : ∀ s : ℂ, 2 < s.re →
      LSeriesSummable (fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n) s ∧
        ModularForm.L (two_pos : (0 : ℤ) < 2) f s =
          LSeries (fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n) s :=
    fun s hs ↦ hecke_series_of_two_lt hw f _ (fun n _ ↦ rfl) hs
  -- the identity on `Re s > 2`
  have heq : ∀ s : ℂ, 2 < s.re →
      LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ)) s *
          (∏ p ∈ (N * W'.Δ.natAbs).primeFactors,
            (1 - (E.LFunction p : ℂ) * (p : ℂ) ^ (-s) + ((cE p : ℤ) : ℂ) * ((p : ℂ) ^ (-s)) ^ 2)) =
        ModularForm.L (two_pos : (0 : ℤ) < 2) f s *
          (∏ p ∈ (N * W'.Δ.natAbs).primeFactors,
            (1 - (UpperHalfPlane.qExpansion 1 f).coeff p * (p : ℂ) ^ (-s) +
              (if p ∣ N then (0 : ℂ) else (p : ℂ)) * ((p : ℂ) ^ (-s)) ^ 2)) := by
    intro s hs
    rw [(hf2 s hs).2]
    exact LSeries_mul_local_polys (a := fun n : ℕ ↦ (E.LFunction n : ℂ))
      (b := fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n) _ hTprime ha1 hf1 hamul hfmul hab
      (fun p ↦ ((cE p : ℤ) : ℂ)) (fun p ↦ if p ∣ N then (0 : ℂ) else (p : ℂ)) haE hbf
      (hsa s (by linarith)) (hf2 s hs).1
  -- the local polynomials of `E` do not vanish at `s = 1`
  have hQE1 : (∏ p ∈ (N * W'.Δ.natAbs).primeFactors,
      (1 - (E.LFunction p : ℂ) * (p : ℂ) ^ (-(1 : ℂ)) +
        ((cE p : ℤ) : ℂ) * ((p : ℂ) ^ (-(1 : ℂ))) ^ 2)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hTprime p hp).ne_zero
    have hne := (hcE p (hTprime p hp)).2.2
    have hne' : ((p : ℂ) ^ 2 - (E.LFunction p : ℂ) * p + ((cE p : ℤ) : ℂ)) ≠ 0 := by
      have := (Int.cast_ne_zero (α := ℂ)).mpr hne
      push_cast at this
      exact this
    rw [Complex.cpow_neg_one]
    intro h0
    apply hne'
    field_simp at h0
    linear_combination h0
  obtain ⟨L, n, hmer, hLeq, hord⟩ := exists_meromorphic_of_local_factors
    (fun n : ℕ ↦ (E.LFunction n : ℂ)) (ModularForm.L (two_pos : (0 : ℤ) < 2) f)
    (fun s ↦ ∏ p ∈ (N * W'.Δ.natAbs).primeFactors,
      (1 - (E.LFunction p : ℂ) * (p : ℂ) ^ (-s) + ((cE p : ℤ) : ℂ) * ((p : ℂ) ^ (-s)) ^ 2))
    (fun s ↦ ∏ p ∈ (N * W'.Δ.natAbs).primeFactors,
      (1 - (UpperHalfPlane.qExpansion 1 f).coeff p * (p : ℂ) ^ (-s) +
        (if p ∣ N then (0 : ℂ) else (p : ℂ)) * ((p : ℂ) ^ (-s)) ^ 2))
    (CuspForm.differentiable_L _ f)
    (differentiable_local_polys _ hTprime _ _) (differentiable_local_polys _ hTprime _ _)
    hQE1 (by rw [ha1]; exact one_ne_zero) hsa heq
  exact ⟨L, n, ⟨hmer, fun s hs ↦ hLeq s hs⟩, hord⟩


end LaplaceCMBridge

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7228037465ed5627b50dadee03aecc5d05c1429/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2.H3.lean (via LTS Wiki)

/- Good reduction local L-factor and prime-power recurrence for rational elliptic curves. -/

namespace OMA.WeakBSDS2

open WeierstrassCurve IsDedekindDomain IsDiscreteValuationRing
open LaplaceCMBridge

lemma card_point_map_equiv {k₁ k₂ : Type*} [CommRing k₁] [CommRing k₂]
    (e : k₁ ≃+* k₂) (W : WeierstrassCurve k₁) :
    Nat.card W.toAffine.Point = Nat.card (W.map e.toRingHom).toAffine.Point :=
  Nat.card_congr
    { toFun := fun | .zero => .zero | .some x y h => .some (e x) (e y) ((W.toAffine.map_nonsingular e.injective x y).mpr h)
      invFun := fun
        | .zero => .zero
        | .some x y h => .some (e.symm x) (e.symm y) <| by
            simpa using (W.toAffine.map_nonsingular (f := e.toRingHom) e.injective (e.symm x) (e.symm y)).mp (by simpa using h)
      left_inv := by rintro (_ | _) <;> simp
      right_inv := by rintro (_ | _) <;> simp }

lemma card_point_variableChange {k : Type*} [CommRing k] [Nontrivial k]
    (C : VariableChange k) (W : WeierstrassCurve k) [W.IsElliptic] :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  let fx (D : VariableChange k) (x : k) := x * D.u ^ 2 + D.r
  let fy (D : VariableChange k) (x y : k) := y * D.u ^ 3 + x * D.s * D.u ^ 2 + D.t
  have hix : ∀ (D : VariableChange k) x, fx D⁻¹ (fx D x) = x := fun D x => by
    simp only [fx, VariableChange.inv_def]; linear_combination x * pow_mul_pow_eq_one 2 D.u.mul_inv
  have hiy : ∀ (D : VariableChange k) x y, fy D⁻¹ (fx D x) (fy D x y) = y := fun D x y => by
    simp only [fx, fy, VariableChange.inv_def]; linear_combination y * pow_mul_pow_eq_one 3 D.u.mul_inv
  have hns : ∀ (D : VariableChange k) (V : WeierstrassCurve k) [V.IsElliptic] x y,
      (D • V).toAffine.Nonsingular x y → V.toAffine.Nonsingular (fx D x) (fy D x y) := by
    intro D V _ x y h
    have : (D • V).toAffine.IsElliptic := inferInstanceAs (D • V).IsElliptic
    have : V.toAffine.IsElliptic := inferInstanceAs V.IsElliptic
    have heq := Affine.equation_iff_nonsingular.mpr h
    let T (a b : k) : VariableChange k := ⟨1, a, 0, b⟩
    let S : VariableChange k := ⟨D.u, 0, D.s, 0⟩
    have hm : T x y * D = S * T (fx D x) (fy D x y) := by ext <;> simp [T, S, fx, fy, VariableChange.mul_def]
    rw [Affine.equation_iff_variableChange, Affine.equation_zero] at heq
    change (T x y • (D • V)).a₆ = 0 at heq
    rw [← mul_smul, hm, mul_smul] at heq
    have ha6 : (S • (T (fx D x) (fy D x y) • V)).a₆ = (D.u⁻¹ ^ 6 : kˣ) * (T (fx D x) (fy D x y) • V).a₆ := by
      simp [S, variableChange_a₆]
    rw [ha6, Units.mul_right_eq_zero] at heq
    exact Affine.equation_iff_nonsingular.mp <|
      (Affine.equation_iff_variableChange (W := V.toAffine) _ _).mpr (Affine.equation_zero.mpr heq)
  exact Nat.card_congr
    { toFun := fun | .zero => .zero | .some x y h => .some (fx C x) (fy C x y) (hns C W x y h)
      invFun := fun | .zero => .zero | .some x y h => .some (fx C⁻¹ x) (fy C⁻¹ x y) (hns C⁻¹ (C • W) x y (by rwa [inv_smul_smul]))
      left_inv := by rintro (_ | ⟨x, y, h⟩) <;> simp [hix, hiy]
      right_inv := by
        rintro (_ | ⟨x, y, h⟩)
        · rfl
        · have hx := hix C⁻¹ x; have hy := hiy C⁻¹ x y; rw [inv_inv] at hx hy; simp [hx, hy] }

lemma exists_variableChange_of_unit_Δ {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W₁ W₂ : WeierstrassCurve R) (D : VariableChange K) (hD : D • (W₁⁄K) = W₂⁄K)
    (hΔ₁ : (maximalIdeal R).valuation K (algebraMap R K W₁.Δ) = 1)
    (hΔ₂ : (maximalIdeal R).valuation K (algebraMap R K W₂.Δ) = 1) :
    ∃ DR : VariableChange R, DR • W₁ = W₂ := by
  set v := (maximalIdeal R).valuation K
  have hle : ∀ r : R, v (algebraMap R K r) ≤ 1 := (maximalIdeal R).valuation_le_one
  have hm : ∀ {a b : K} {M}, v a ≤ 1 → v b ≤ M → v (a * b) ≤ M := fun ha hb => by
    rw [map_mul]; exact (mul_le_mul' ha hb).trans (by rw [one_mul])
  have ha : ∀ {a b : K} {M}, v a ≤ M → v b ≤ M → v (a + b) ≤ M := fun x y => (v.map_add _ _).trans (max_le x y)
  have hs' : ∀ {a b : K} {M}, v a ≤ M → v b ≤ M → v (a - b) ≤ M := fun x y => (v.map_sub _ _).trans (max_le x y)
  have hpow : ∀ {x : K} {n : ℕ}, 1 ≤ n → v (x ^ (n + 1)) ≤ max 1 (v x ^ n) → v x ≤ 1 := by
    intro x n hn h; by_contra hgt; push Not at hgt
    have hlt : max 1 (v x ^ n) < v x ^ (n + 1) := max_lt (one_lt_pow₀ hgt (by omega))
      (by rw [pow_succ]; exact lt_mul_of_one_lt_right (pow_pos (zero_lt_one.trans hgt) n) hgt)
    exact not_le_of_gt hlt (by rwa [map_pow] at h)
  have hu : v (D.u : K) = 1 := by
    have h12 : v (D.u : K)⁻¹ ^ 12 = 1 := by
      have h := congrArg (fun W : WeierstrassCurve K => v W.Δ) hD
      simpa [variableChange_Δ, baseChange, map_Δ, Units.val_inv_eq_inv_val, hΔ₁, hΔ₂] using h
    have h1 : v (D.u : K)⁻¹ = 1 := by
      rcases lt_trichotomy (v (D.u : K)⁻¹) 1 with hlt | heq | hgt
      · exact absurd h12 (pow_lt_one₀ zero_le hlt (by decide) : v (D.u : K)⁻¹ ^ 12 < 1).ne
      · exact heq
      · exact absurd h12 (one_lt_pow₀ hgt (by decide)).ne'
    have hmul : v (D.u : K) * v (D.u : K)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ D.u.ne_zero, map_one]
    rwa [h1, mul_one] at hmul
  have hup : ∀ n : ℕ, v ((D.u : K) ^ n) ≤ 1 := fun n => by rw [map_pow, hu, one_pow]
  have hr : v D.r ≤ 1 := by
    apply hpow (n := 3) (by decide)
    have h6 := congrArg WeierstrassCurve.b₆ hD; rw [variableChange_b₆] at h6
    have h8 := congrArg WeierstrassCurve.b₈ hD; rw [variableChange_b₈] at h8
    have hr4 : D.r ^ 4 = (D.u : K) ^ 6 * (W₂⁄K).b₆ * D.r - (D.u : K) ^ 8 * (W₂⁄K).b₈ +
        (W₁⁄K).b₄ * D.r ^ 2 + 2 * ((W₁⁄K).b₆ * D.r) + (W₁⁄K).b₈ := by
      linear_combination D.r * ((D.u : K) ^ 6) * h6 - ((D.u : K) ^ 8) * h8 +
        ((W₁⁄K).b₈ + 3 * D.r * (W₁⁄K).b₆ + 3 * D.r ^ 2 * (W₁⁄K).b₄ + D.r ^ 3 * (W₁⁄K).b₂ + 3 * D.r ^ 4) *
          pow_mul_pow_eq_one 8 D.u.mul_inv -
        D.r * ((W₁⁄K).b₆ + 2 * D.r * (W₁⁄K).b₄ + D.r ^ 2 * (W₁⁄K).b₂ + 4 * D.r ^ 3) *
          pow_mul_pow_eq_one 6 D.u.mul_inv
    rw [hr4]
    have hM1 : (1 : WithZero (Multiplicative ℤ)) ≤ max 1 (v D.r ^ 3) := le_max_left _ _
    have hMr : v D.r ≤ max 1 (v D.r ^ 3) := by
      rcases le_or_gt (v D.r) 1 with h | h
      · exact h.trans hM1
      · exact (le_self_pow₀ h.le (by decide)).trans (le_max_right _ _)
    have hMr2 : v (D.r ^ 2) ≤ max 1 (v D.r ^ 3) := by
      rw [map_pow]; rcases le_or_gt (v D.r) 1 with h | h
      · exact (pow_le_one₀ zero_le h).trans hM1
      · exact (pow_le_pow_right₀ h.le (by decide)).trans (le_max_right _ _)
    exact ha (ha (ha (hs' (hm (hm (hup 6) (by simpa [baseChange] using hle W₂.b₆)) hMr)
      (le_trans (hm (hup 8) (by simpa [baseChange] using hle W₂.b₈)) hM1))
      (hm (by simpa [baseChange] using hle W₁.b₄) hMr2))
      (hm (by simpa [map_ofNat] using hle 2) (hm (by simpa [baseChange] using hle W₁.b₆) hMr)))
      (le_trans (by simpa [baseChange] using hle W₁.b₈) hM1)
  have hrp : ∀ n : ℕ, v (D.r ^ n) ≤ 1 := fun n => by rw [map_pow]; exact pow_le_one₀ zero_le hr
  have hs : v D.s ≤ 1 := by
    apply hpow (n := 1) (by decide)
    have h := congrArg WeierstrassCurve.a₂ hD; rw [variableChange_a₂] at h
    have ha2 : D.s ^ 2 = (W₁⁄K).a₂ - (W₁⁄K).a₁ * D.s + 3 * D.r - (D.u : K) ^ 2 * (W₂⁄K).a₂ := by
      linear_combination -((D.u : K) ^ 2) * h +
        ((W₁⁄K).a₂ - D.s * (W₁⁄K).a₁ + 3 * D.r - D.s ^ 2) * pow_mul_pow_eq_one 2 D.u.mul_inv
    rw [ha2, pow_one]
    have h1 : (1 : WithZero (Multiplicative ℤ)) ≤ max 1 (v D.s) := le_max_left _ _
    exact hs' (ha (hs' (le_trans (hle W₁.a₂) h1) (hm (hle W₁.a₁) (le_max_right _ _)))
      (le_trans (hm (by simpa [map_ofNat] using hle 3) hr) h1)) (le_trans (hm (hup 2) (hle W₂.a₂)) h1)
  have ht : v D.t ≤ 1 := by
    apply hpow (n := 1) (by decide)
    have h := congrArg WeierstrassCurve.a₆ hD; rw [variableChange_a₆] at h
    have ha6 : D.t ^ 2 = (W₁⁄K).a₆ + D.r * (W₁⁄K).a₄ + D.r ^ 2 * (W₁⁄K).a₂ + D.r ^ 3 -
        (W₁⁄K).a₃ * D.t - D.r * ((W₁⁄K).a₁ * D.t) - (D.u : K) ^ 6 * (W₂⁄K).a₆ := by
      linear_combination -((D.u : K) ^ 6) * h +
        ((W₁⁄K).a₆ + D.r * (W₁⁄K).a₄ + D.r ^ 2 * (W₁⁄K).a₂ + D.r ^ 3 - D.t * (W₁⁄K).a₃ - D.t ^ 2 -
          D.r * D.t * (W₁⁄K).a₁) * pow_mul_pow_eq_one 6 D.u.mul_inv
    rw [ha6, pow_one]
    have h1 : (1 : WithZero (Multiplicative ℤ)) ≤ max 1 (v D.t) := le_max_left _ _
    exact hs' (hs' (hs' (ha (ha (ha (le_trans (hle W₁.a₆) h1) (le_trans (hm hr (hle W₁.a₄)) h1))
      (le_trans (hm (hrp 2) (hle W₁.a₂)) h1)) (le_trans (hrp 3) h1))
      (hm (hle W₁.a₃) (le_max_right _ _))) (hm hr (hm (hle W₁.a₁) (le_max_right _ _))))
      (le_trans (hm (hup 6) (hle W₂.a₆)) h1)
  obtain ⟨uR, huR⟩ := exists_lift_of_le_one hu.le
  obtain ⟨uR', huR'⟩ := exists_lift_of_le_one (show v (D.u : K)⁻¹ ≤ 1 by rw [map_inv₀, hu, inv_one])
  obtain ⟨rR, hrR⟩ := exists_lift_of_le_one hr
  obtain ⟨sR, hsR⟩ := exists_lift_of_le_one hs
  obtain ⟨tR, htR⟩ := exists_lift_of_le_one ht
  have hinj := IsFractionRing.injective R K
  let uU : Rˣ := ⟨uR, uR',
    hinj (by rw [map_mul, huR, huR', mul_inv_cancel₀ D.u.ne_zero, map_one]),
    hinj (by rw [map_mul, huR', huR, inv_mul_cancel₀ D.u.ne_zero, map_one])⟩
  refine ⟨⟨uU, rR, sR, tR⟩, ?_⟩
  have hK : ((VariableChange.mk uU rR sR tR • W₁)⁄K) = W₂⁄K := by
    rw [baseChange, ← map_variableChange,
      show (VariableChange.mk uU rR sR tR).map (algebraMap R K) = D by
        ext <;> simp [VariableChange.map, uU, huR, hrR, hsR, htR]]
    exact hD
  ext
  · exact hinj (congrArg WeierstrassCurve.a₁ hK)
  · exact hinj (congrArg WeierstrassCurve.a₂ hK)
  · exact hinj (congrArg WeierstrassCurve.a₃ hK)
  · exact hinj (congrArg WeierstrassCurve.a₄ hK)
  · exact hinj (congrArg WeierstrassCurve.a₆ hK)

end OMA.WeakBSDS2

theorem LaplaceCMBridge.goodReduction : LaplaceCMBridge.H3 := by
  intro E _ W C hC p hp hpΔ
  open WeierstrassCurve IsDedekindDomain IsDiscreteValuationRing
    LaplaceCMBridge OMA.WeakBSDS2 in
  have : Fact p.Prime := ⟨hp⟩
  let P : Nat.Primes := ⟨p, hp⟩
  let v₀ : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm P
  let R := v₀.adicCompletionIntegers ℚ
  let K := v₀.adicCompletion ℚ
  let EK : WeierstrassCurve K := (E : WeierstrassCurve ℚ)⁄K
  let W' : WeierstrassCurve K := EK.minimal R
  let WR : WeierstrassCurve R := W.map (Int.castRingHom R)
  let WK : WeierstrassCurve K := WR⁄K
  have hpeq : ((Rat.HeightOneSpectrum.primesEquiv v₀ : Nat.Primes) : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ P)
  have : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v₀ : Nat.Primes) : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v₀).2⟩
  let e : IsLocalRing.ResidueField R ≃+* ZMod p :=
    ((IsLocalRing.ResidueField.mapEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v₀).toAlgEquiv.toRingEquiv).trans
      PadicInt.residueField).trans (ZMod.ringEquivCongr hpeq)
  have hcard : Nat.card (IsLocalRing.ResidueField R) = p := by rw [card_residueField, hpeq]
  have hCK : C.map (algebraMap ℚ K) • EK = WK := by
    change C.map (algebraMap ℚ K) • ((E : WeierstrassCurve ℚ).map (algebraMap ℚ K)) =
      (W.map (Int.castRingHom R)).map (algebraMap R K)
    rw [map_variableChange, hC, map_map, map_map]; congr 1; exact RingHom.ext_int _ _
  have hΔ_WK : (maximalIdeal R).valuation K WK.Δ = 1 := by
    rw [show WK.Δ = algebraMap R K WR.Δ by simp [WK, baseChange]]
    refine le_antisymm ((maximalIdeal R).valuation_le_one _) (le_of_not_gt fun hlt => hpΔ ?_)
    have hz := congrArg e ((IsLocalRing.residue_eq_zero_iff WR.Δ).mpr
      ((HeightOneSpectrum.valuation_lt_one_iff_mem _ _).mp hlt))
    rw [map_zero] at hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd W.Δ p).mp (by simpa [WR] using hz)
  let D : VariableChange K := C.map (algebraMap ℚ K) * (EK.exists_isMinimal R).choose⁻¹
  have hD : D • W' = WK := by
    change (C.map (algebraMap ℚ K) * (EK.exists_isMinimal R).choose⁻¹) • ((EK.exists_isMinimal R).choose • EK) = WK
    rw [mul_smul, inv_smul_smul, hCK]
  have hWK_int : IsIntegral R WK := ⟨⟨WR, rfl⟩⟩
  have hgood : W'.HasGoodReduction R := ⟨by
    have h2 : (valuation_Δ_aux R (D • W') : WithZero (Multiplicative ℤ)) = 1 := by
      rw [hD, valuation_Δ_aux_eq_of_isIntegral, hΔ_WK]
    have h3 : (valuation_Δ_aux R W' : WithZero (Multiplicative ℤ)) = 1 :=
      le_antisymm (valuation_Δ_aux R W').2 <| le_of_not_gt fun hlt => not_le_of_gt hlt <| by
        have hge := (inferInstance : IsMinimal R W').val_Δ_maximal.2 (by dsimp only; rwa [hD])
          (show (valuation_Δ_aux R ((1 : VariableChange K) • W') : WithZero (Multiplicative ℤ)) ≤ _ by
            rw [one_smul, h2]; exact hlt.le)
        change (valuation_Δ_aux R (D • W') : WithZero (Multiplicative ℤ)) ≤
          (valuation_Δ_aux R ((1 : VariableChange K) • W') : WithZero (Multiplicative ℤ)) at hge
        rwa [h2, one_smul] at hge
    rwa [valuation_Δ_aux_eq_of_isIntegral] at h3⟩
  obtain ⟨DR, hDR⟩ := exists_variableChange_of_unit_Δ (W'.integralModel R) WR D
    (by rwa [baseChange_integralModel_eq]) (by rw [integralModel_Δ_eq]; exact hgood.goodReduction)
    (by simpa [WK, baseChange] using hΔ_WK)
  have hred_eq : (DR.map (e.toRingHom.comp (IsLocalRing.residue R))) • ((W'.reduction R).map e.toRingHom) =
      W.map (Int.castRingHom (ZMod p)) := by
    change (DR.map (e.toRingHom.comp (IsLocalRing.residue R))) •
      (((W'.integralModel R).map (IsLocalRing.residue R)).map e.toRingHom) = _
    rw [map_map, map_variableChange, hDR, map_map]; congr 1; exact RingHom.ext_int _ _
  have : (W'.reduction R).IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp hgood
  have : ((W'.reduction R).map e.toRingHom).IsElliptic := by
    rw [isElliptic_iff, map_Δ]; exact ((W'.reduction R).isElliptic_iff.mp inferInstance).map e.toRingHom
  have hcard_pt : Nat.card (W'.reduction R).toAffine.Point =
      Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point := by
    rw [card_point_map_equiv e (W'.reduction R), ← hred_eq, card_point_variableChange]
  set a : ℤ := (p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)
  have hpoly : EK.localPolynomial R = 1 - Polynomial.C a * Polynomial.X + Polynomial.C (p : ℤ) * Polynomial.X ^ 2 := by
    unfold localPolynomial; rw [if_pos hgood, hcard, hcard_pt]
  obtain ⟨-, h1, hrec⟩ := coeff_of_quadratic_mul_eq_one a (p : ℤ) (EK.localPowerSeries R) <| by
    rw [← hpoly]; exact PowerSeries.mul_invOfUnit _ 1 (by rw [hpoly]; simp)
  have hpow : ∀ k, (E : WeierstrassCurve ℚ).LFunction (p ^ k) = PowerSeries.coeff k (EK.localPowerSeries R) :=
    LFunction_prime_pow (E : WeierstrassCurve ℚ) P
  have hEp : E.LFunction p = a := by have h := hpow 1; rw [pow_one] at h; exact h.trans h1
  refine ⟨hEp, fun k => ?_⟩
  rw [hEp, hpow, hpow, hpow]
  exact hrec k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7228037465ed5627b50dadee03aecc5d05c1429/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2.H4.lean (via LTS Wiki)

/- Absolute convergence of elliptic curve L-series over `ℚ` on `Re s > 3/2`. -/

namespace OMA_WEAKBSD_LS

open Polynomial Finset Filter ArithmeticFunction WeierstrassCurve NumberField IsDedekindDomain Real

noncomputable section

abbrev ℍ := HeightOneSpectrum
abbrev 𝕄 := IsLocalRing.maximalIdeal
abbrev 𝕆 := @Nat.card_congr
abbrev 𝕎 := @Nat.card_eq_fintype_card
abbrev 𝔻 := @derivative
abbrev 𝔾 := @algebraMap
abbrev 𝕍 := @Valued.v
abbrev 𝕊 := @sum_le_sum_of_subset_of_nonneg
abbrev 𝔼 := @rpow_le_rpow_of_exponent_le
abbrev 𝕌 := @sum_add_distrib
abbrev 𝕁 := @ofPowerSeries
abbrev Δ := @IsLocalRing.ResidueField
abbrev Γ := @WeierstrassCurve.Affine
abbrev α₀ (v : ℍ (𝓞 ℚ)) := v.adicCompletion ℚ
abbrev ι₀ (v : ℍ (𝓞 ℚ)) := v.adicCompletionIntegers ℚ

section
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

abbrev 𝔸 (v : ℍ R) := v.adicCompletion K
abbrev 𝕀 (v : ℍ R) := v.adicCompletionIntegers K

lemma γ₁ (v : ℍ R) : (𝕄 (𝕀 (K := K) v)).comap (𝔾 R (𝕀 (K := K) v)) = v.asIdeal := by
  ext x; rw [Ideal.mem_comap, ← v.valuation_lt_one_iff_mem (K := K)]
  refine (Valuation.mem_maximalIdeal_iff (v := (𝕍 : Valuation (𝔸 (K := K) v) (WithZero (Multiplicative ℤ))))).trans ?_
  rw [show ((𝔾 R (𝕀 (K := K) v) x : 𝕀 (K := K) v) : 𝔸 (K := K) v) = ((𝔾 R K x : K) : 𝔸 (K := K) v) from rfl,
    v.valuedAdicCompletion_eq_valuation']

lemma γ₂ (v : ℍ R) (x : 𝕀 (K := K) v) :
    ∃ a : R, 𝕍 ((x : 𝔸 (K := K) v) - 𝔾 R (𝔸 (K := K) v) a) < 1 := by
  obtain ⟨_, w, z, rfl⟩ := mem_closure_iff_nhds.mp (v.denseRange_algebraMap (K := K) _) _
    (Valued.mem_nhds.mpr ⟨1, fun _ h ↦ by simpa using h⟩ : {z | 𝕍 (z - (x : 𝔸 (K := K) v)) < 1} ∈ nhds _)
  rw [Set.mem_ofPred_eq] at w
  have hz : v.valuation K z ≤ 1 := by
    rw [show v.valuation K z = 𝕍 (𝔾 K (𝔸 (K := K) v) z) from (v.valuedAdicCompletion_eq_valuation' z).symm,
      show 𝔾 K (𝔸 (K := K) v) z = (𝔾 K (𝔸 (K := K) v) z - x) + x by ring]
    exact (Valuation.map_add _ _ _).trans (max_le w.le x.2)
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hz 1
  refine ⟨a, ?_⟩
  have h1 : 𝕍 (𝔾 K (𝔸 (K := K) v) z - 𝔾 R (𝔸 (K := K) v) a) < 1 := by
    rw [IsScalarTower.algebraMap_apply R K (𝔸 (K := K) v), ← map_sub,
      show 𝕍 (𝔾 K (𝔸 (K := K) v) (z - 𝔾 R K a)) = v.valuation K (z - 𝔾 R K a) from v.valuedAdicCompletion_eq_valuation' _,
      Valuation.map_sub_swap]; simpa using ha
  rw [show (x : 𝔸 (K := K) v) - 𝔾 R (𝔸 (K := K) v) a =
    ((x : 𝔸 (K := K) v) - 𝔾 K (𝔸 (K := K) v) z) + (𝔾 K (𝔸 (K := K) v) z - 𝔾 R (𝔸 (K := K) v) a) by ring]
  exact (Valuation.map_add _ _ _).trans_lt (max_lt (by rwa [Valuation.map_sub_swap] at w) h1)

def γ₃ (v : ℍ R) : (R ⧸ v.asIdeal) ≃+* (𝕀 (K := K) v ⧸ 𝕄 (𝕀 (K := K) v)) := by
  refine RingEquiv.ofBijective (Ideal.quotientMap (𝕄 _) (𝔾 R (𝕀 (K := K) v)) (le_of_eq (γ₁ (K := K) v).symm)) ⟨?_, ?_⟩
  · exact Ideal.quotientMap_injective' (le_of_eq (γ₁ (K := K) v))
  · intro y; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y; obtain ⟨a, ha⟩ := γ₂ (K := K) v x
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩; rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
    refine (Valuation.mem_maximalIdeal_iff (v := (𝕍 : Valuation (𝔸 (K := K) v) (WithZero (Multiplicative ℤ))))).mpr ?_
    rw [show ((𝔾 R (𝕀 (K := K) v) a - x : 𝕀 (K := K) v) : 𝔸 (K := K) v) = 𝔾 R (𝔸 (K := K) v) a - (x : 𝔸 (K := K) v) from rfl,
      Valuation.map_sub_swap]; exact ha

lemma γ₄ (v : ℍ (𝓞 ℚ)) : Nat.card (Δ (ι₀ v)) = v.asIdeal.absNorm := 𝕆 (γ₃ (K := ℚ) v).symm.toEquiv

lemma γ₅ (v : ℍ (𝓞 ℚ)) :
    Nat.Prime v.asIdeal.absNorm ∧ Ideal.map Rat.ringOfIntegersEquiv.toRingHom v.asIdeal = Ideal.span {(v.asIdeal.absNorm : ℤ)} := by
  let e := Rat.ringOfIntegersEquiv; let I : Ideal ℤ := Ideal.map e.toRingHom v.asIdeal
  have hI : I.IsPrime := Ideal.map_isPrime_of_equiv e
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal I; set p := g.natAbs
  have hIp : I = Ideal.span {(p : ℤ)} := by rw [hg, Ideal.span_singleton_eq_span_singleton]; exact Int.associated_natAbs g
  have h0 : p ≠ 0 := fun h ↦ v.ne_bot ((Ideal.map_eq_bot_iff_of_injective e.injective).mp (show I = ⊥ by rw [hIp, h]; simp))
  have hp : Nat.Prime p := by
    have : Prime (p : ℤ) := by rw [← Ideal.span_singleton_prime (by exact_mod_cast h0)]; exact hIp ▸ hI
    simpa using Int.prime_iff_natAbs_prime.mp this
  have : NeZero p := ⟨h0⟩
  have hn : v.asIdeal.absNorm = p := by
    change Nat.card (𝓞 ℚ ⧸ v.asIdeal) = p
    rw [𝕆 (((Ideal.quotientEquiv v.asIdeal I e rfl).trans (Ideal.quotEquivOfEq hIp)).trans (Int.quotientSpanNatEquivZMod p)).toEquiv, 𝕎, ZMod.card]
  exact ⟨hn ▸ hp, hn ▸ hIp⟩

lemma γ₆ : Function.Injective (fun v : ℍ (𝓞 ℚ) ↦ v.asIdeal.absNorm) := fun u w h ↦ by
  dsimp only at h; apply HeightOneSpectrum.ext
  simpa [Ideal.map_map] using congrArg (Ideal.map Rat.ringOfIntegersEquiv.symm.toRingHom) (((γ₅ u).2.trans (by rw [h])).trans (γ₅ w).2.symm)
end

open scoped Classical

section
variable {F : Type*} [Field F]

lemma σ₁ [Fintype F] (hp : (Fintype.card F).Prime) : CharP F (Fintype.card F) := by
  have h := addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_card (x := (1 : F)))
  simp only [nsmul_eq_mul, mul_one] at h
  exact ringChar.of_eq ((hp.eq_one_or_self_of_dvd _ (ringChar.dvd h)).resolve_left CharP.ringChar_ne_one)

lemma σ₂ (x : F) : ∀ m (Q : F[X]), ((𝔻 (R := F))^[m] ((X - C x) ^ m * Q)).eval x = (m.factorial : F) * Q.eval x
  | 0, _ => by simp
  | m + 1, Q => by
    rw [Function.iterate_succ_apply, show 𝔻 ((X - C x) ^ (m + 1) * Q) =
      (X - C x) ^ m * (C ((m + 1 : ℕ) : F) * Q + (X - C x) * 𝔻 Q) by
      rw [𝔻, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, Nat.add_sub_cancel]; ring,
      σ₂ x m]; simp [Nat.factorial_succ]; ring

lemma σ₃ {p : ℕ} [CharP F p] (hp : p.Prime) {Φ : F[X]} (hΦ : Φ ≠ 0) {x : F} {K : ℕ}
    (hK : K ≤ p) (hd : ∀ k < K, ((𝔻 (R := F))^[k] Φ).eval x = 0) : K ≤ Φ.rootMultiplicity x := by
  by_contra h; push Not at h; set m := Φ.rootMultiplicity x
  obtain ⟨Q, hQ, hn⟩ := Φ.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hΦ x
  have hz := hd m h; rw [hQ, σ₂] at hz
  exact mul_ne_zero (by rw [ne_eq, CharP.cast_eq_zero_iff F p, hp.dvd_factorial]; omega) (fun h0 ↦ hn (dvd_iff_isRoot.mpr h0)) hz

def σ₄ (g : F[X]) (c : F) : F[X] →ₗ[F] F[X] where
  toFun q := g * 𝔻 q - C c * 𝔻 g * q
  map_add' _ _ := by simp only [map_add]; ring
  map_smul' _ _ := by simp only [Polynomial.smul_eq_C_mul, 𝔻, derivative_mul, derivative_C, zero_mul, RingHom.id_apply]; ring

lemma σ₅ {g : F[X]} (hg : g.natDegree = 3) (c : F) {q : F[X]} {N : ℕ} (hN : 1 ≤ N) (hq : q.natDegree < N) :
    (σ₄ g c q).natDegree < N + 2 := by
  have h1 : (g * 𝔻 q).natDegree < N + 2 := by
    by_cases h0 : q.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero h0, 𝔻, derivative_C, mul_zero, natDegree_zero]; omega
    · have := natDegree_derivative_lt h0; dsimp only [𝔻]; exact natDegree_mul_le.trans_lt (by omega)
  have h2 : (C c * 𝔻 g * q).natDegree < N + 2 := by
    have := (natDegree_C_mul_le c _).trans (natDegree_derivative_le g); dsimp only [𝔻]; exact natDegree_mul_le.trans_lt (by omega)
  exact (natDegree_sub_le _ _).trans_lt (max_lt h1 h2)

def σ₆ (g : F[X]) (δ : F) : ℕ → (F[X] →ₗ[F] F[X])
  | 0 => LinearMap.id
  | k + 1 => (σ₄ g ((k : F) + δ)).comp (σ₆ g δ k)

lemma σ₇ {g : F[X]} (hg : g.natDegree = 3) (δ : F) {q : F[X]} {M : ℕ} (hM : 1 ≤ M) (hq : q.natDegree < M) :
    ∀ k, (σ₆ g δ k q).natDegree < M + 2 * k
  | 0 => hq
  | k + 1 => by
    change (σ₄ g ((k : F) + δ) (σ₆ g δ k q)).natDegree < M + 2 * (k + 1)
    exact (σ₅ hg _ (by omega) (σ₇ hg δ hM hq k)).trans_eq (by omega)

def σ₈ (M : ℕ) : (Fin M → F) →ₗ[F] F[X] where
  toFun c := ∑ i : Fin M, C (c i) * X ^ i.1
  map_add' _ _ := by simp only [Pi.add_apply, map_add, add_mul, 𝕌]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, smul_sum, Polynomial.smul_eq_C_mul]
    exact sum_congr rfl fun _ _ ↦ by ring

lemma σ₉ {M : ℕ} (c : Fin M → F) (j : ℕ) : (σ₈ M c).coeff j = if h : j < M then c ⟨j, h⟩ else 0 := by
  simp only [σ₈, LinearMap.coe_mk, AddHom.coe_mk, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · rw [sum_eq_single ⟨j, h⟩]
    · simp
    · exact fun b _ hb ↦ by simp [show j ≠ b.1 from fun e ↦ hb (Fin.ext e.symm)]
    · exact fun h' ↦ absurd (mem_univ _) h'
  · exact sum_eq_zero fun b _ ↦ by simp [show j ≠ b.1 by omega]

lemma σ₀ {M : ℕ} (hM : 1 ≤ M) (c : Fin M → F) : (σ₈ M c).natDegree < M := by
  by_cases h0 : σ₈ M c = 0
  · rw [h0, natDegree_zero]; exact hM
  · by_contra h; push Not at h
    have l := leadingCoeff_ne_zero.mpr h0; rw [leadingCoeff, σ₉, dif_neg (by omega)] at l; exact l rfl

lemma τ₁ [Fintype F] (hp : (Fintype.card F).Prime) (h1 : 100 ≤ Fintype.card F) {g : F[X]} (hg : g.natDegree = 3) :
    ((univ.filter fun x : F ↦ (g.eval x) ^ (Fintype.card F / 2) = 1).card : ℝ) ≤ (Fintype.card F : ℝ) / 2 + 16 * sqrt (Fintype.card F) := by
  set p := Fintype.card F; have : CharP F p := σ₁ hp
  have hpo : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h2 : (2 : F) ≠ 0 := fun h ↦ by have := Nat.le_of_dvd (by norm_num) ((CharP.cast_eq_zero_iff F p 2).mp (by simpa using h)); omega
  set M := (p - 3) / 2; set L := Nat.sqrt p; set K := 2 * L - 15
  have hLg : 10 ≤ L := Nat.le_sqrt.mpr (by omega)
  have hLs : L ^ 2 ≤ p := by rw [sq]; exact Nat.sqrt_le p
  have hLl : p < (L + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt p
  have h2M : 2 * M + 3 = p := by omega
  have hKe : K + 15 = 2 * L := by omega
  have hKp : K ≤ p := by nlinarith
  let U := σ₆ g 0; let Z := σ₆ g (2 : F)⁻¹
  let V := (Fin L → Fin M → F) × (Fin L → Fin M → F)
  let W := (k : Fin K) → Fin (M + L + 2 * k.1) → F
  let P (k : Fin K) : V →ₗ[F] F[X] := ∑ l : Fin L, (LinearMap.mulRight F (X ^ l.1 : F[X])).comp
    ((U k.1).comp ((σ₈ M).comp ((LinearMap.proj l).comp (LinearMap.fst F _ _))) +
     (Z k.1).comp ((σ₈ M).comp ((LinearMap.proj l).comp (LinearMap.snd F _ _))))
  let Ψ : V →ₗ[F] W := LinearMap.pi fun k ↦ LinearMap.pi fun j ↦ (lcoeff F j.1).comp (P k)
  have hlt : Module.finrank F W < Module.finrank F V := by
    have hV : Module.finrank F V = 2 * L * M := by simp [V, Module.finrank_prod, Module.finrank_pi_fintype]; ring
    have hW : Module.finrank F W = ∑ k : Fin K, (M + L + 2 * k.1) := by simp [W, Module.finrank_pi_fintype]
    have hs : ∑ k : Fin K, (M + L + 2 * k.1) = K * (M + L) + K * (K - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ M + L + 2 * k)]; simp only [𝕌, sum_const, card_range, smul_eq_mul]
      rw [← mul_sum, mul_comm 2, sum_range_id_mul_two]; ring
    have : K - 1 ≤ K := Nat.sub_le _ _; rw [hV, hW, hs]; nlinarith
  obtain ⟨⟨v, hΨ⟩, hvn⟩ : ∃ x : LinearMap.ker Ψ, x ≠ 0 :=
    Module.finrank_pos_iff_exists_ne_zero.mp (show 0 < Module.finrank F (LinearMap.ker Ψ) by
      have := LinearMap.finrank_range_add_finrank_ker Ψ
      have : Module.finrank F (LinearMap.range Ψ) ≤ Module.finrank F W := Submodule.finrank_le _; omega)
  let a l := σ₈ M (v.1 l); let b l := σ₈ M (v.2 l); let y : F[X] := g ^ (p / 2)
  have ha l : (a l).natDegree < M := σ₀ (by omega) _
  have hb l : (b l).natDegree < M := σ₀ (by omega) _
  let Φ : F[X] := ∑ l : Fin L, (a l + b l * y) * X ^ (p * l.1)
  have hyn : y ≠ 0 := pow_ne_zero _ (fun h ↦ by simp [h] at hg)
  have hyd : y.natDegree = p + M := by rw [natDegree_pow, hg]; omega
  have hΦn : Φ ≠ 0 := by
    let tm : Fin L ⊕ Fin L → F[X] | Sum.inl l => a l * X ^ (p * l.1) | Sum.inr l => b l * y * X ^ (p * l.1)
    let idf : Fin L ⊕ Fin L → ℕ × Bool | Sum.inl l => (l.1, false) | Sum.inr l => (l.1 + 1, true)
    have hfi : Function.Injective idf := fun s t e ↦ by cases s <;> cases t <;> simp [idf, Fin.ext_iff] at e ⊢; exact e; omega
    have hdg : ∀ t, tm t ≠ 0 → ((tm t).natDegree / p, decide (M ≤ (tm t).natDegree % p)) = idf t := fun t ht ↦ by
      cases t with
      | inl l =>
        have hp0 := left_ne_zero_of_mul ht; have := ha l
        rw [show (tm (Sum.inl l)).natDegree = (a l).natDegree + p * l.1 by simp only [tm, natDegree_mul hp0 (pow_ne_zero _ X_ne_zero), natDegree_X_pow],
          Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (by omega), zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        simp [idf, show ¬ M ≤ (a l).natDegree by omega]
      | inr l =>
        have hp0 := left_ne_zero_of_mul (left_ne_zero_of_mul ht); have := hb l
        rw [show (tm (Sum.inr l)).natDegree = (b l).natDegree + M + p * (l.1 + 1) by
          simp only [tm, natDegree_mul (mul_ne_zero hp0 hyn) (pow_ne_zero _ X_ne_zero), natDegree_mul hp0 hyn, hyd, natDegree_X_pow]; ring,
          Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (by omega), zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        simp [idf]
    let T := univ.filter fun t : Fin L ⊕ Fin L ↦ tm t ≠ 0
    have hTn : T.Nonempty := by
      by_contra hT; rw [not_nonempty_iff_eq_empty] at hT
      have h0 : ∀ t, tm t = 0 := fun t ↦ by_contra fun h ↦ eq_empty_iff_forall_notMem.mp hT t (mem_filter.mpr ⟨mem_univ _, h⟩)
      apply hvn (Subtype.ext ?_); ext l i
      · simpa [a, σ₉, i.2] using congrArg (fun q : F[X] ↦ q.coeff i.1) ((mul_eq_zero.mp (h0 (Sum.inl l))).resolve_right (pow_ne_zero _ X_ne_zero))
      · simpa [b, σ₉, i.2] using congrArg (fun q : F[X] ↦ q.coeff i.1) ((mul_eq_zero.mp ((mul_eq_zero.mp (h0 (Sum.inr l))).resolve_right (pow_ne_zero _ X_ne_zero))).resolve_right hyn)
    obtain ⟨t₀, ht₀, hmx⟩ := exists_max_image T (fun t ↦ (tm t).natDegree) hTn
    intro h0; have hc := congrArg (fun q : F[X] ↦ q.coeff (tm t₀).natDegree) h0
    rw [coeff_zero, show Φ = ∑ t, tm t by rw [Fintype.sum_sum_type]; simp only [Φ, tm, add_mul, 𝕌],
      ← sum_filter_ne_zero, finsetSum_coeff, sum_eq_single t₀] at hc
    · exact leadingCoeff_ne_zero.mpr (mem_filter.mp ht₀).2 hc
    · exact fun t ht hne ↦ coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne (hmx t ht) fun e ↦ hne (hfi (by rw [← hdg t (mem_filter.mp ht).2, ← hdg t₀ (mem_filter.mp ht₀).2, e])))
    · exact fun h ↦ absurd ht₀ h
  have hΦd : Φ.natDegree ≤ p * (L + 1) := natDegree_sum_le_of_forall_le _ _ fun l _ ↦ by
    have := ha l; have := hb l
    have h3 : (b l * y).natDegree ≤ M + (p + M) := natDegree_mul_le.trans (by omega)
    have : p * l.1 + p ≤ p * L := by rw [← mul_add_one]; exact Nat.mul_le_mul_left p l.2
    have := (natDegree_mul_le (p := a l + b l * y) (q := X ^ (p * l.1))).trans (add_le_add (natDegree_add_le _ _) (natDegree_X_pow_le _))
    have : p * (L + 1) = p * L + p := by ring
    have := max_le (by omega : (a l).natDegree ≤ M + (p + M)) h3; omega
  have hdy : g * 𝔻 y = -(C (2 : F)⁻¹ * 𝔻 g * y) := by
    have hh : ((p / 2 : ℕ) : F) = -(2 : F)⁻¹ := eq_neg_of_add_eq_zero_left <| by
      have h1' : (2 : F) * ((p / 2 : ℕ) : F) + 1 = 0 := by
        rw [show (2 : F) * ((p / 2 : ℕ) : F) + 1 = ((2 * (p / 2) + 1 : ℕ) : F) by push_cast; ring,
          show 2 * (p / 2) + 1 = p by omega]; exact CharP.cast_eq_zero F p
      calc ((p / 2 : ℕ) : F) + (2 : F)⁻¹ = (2 : F)⁻¹ * ((2 : F) * ((p / 2 : ℕ) : F) + 1) := by field_simp
        _ = 0 := by rw [h1', mul_zero]
    calc g * 𝔻 y = C ((p / 2 : ℕ) : F) * 𝔻 g * (g ^ (p / 2 - 1) * g) := by simp only [y, 𝔻, derivative_pow]; ring
      _ = C ((p / 2 : ℕ) : F) * 𝔻 g * y := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      _ = -(C (2 : F)⁻¹ * 𝔻 g * y) := by rw [hh, map_neg]; ring
  have hdX : ∀ l : Fin L, 𝔻 (X ^ (p * l.1) : F[X]) = 0 := fun l ↦ by
    rw [𝔻, derivative_X_pow, show ((p * l.1 : ℕ) : F) = 0 by rw [Nat.cast_mul, CharP.cast_eq_zero F p, zero_mul], _root_.map_zero, zero_mul]
  have hdi : ∀ k, g ^ k * (𝔻 (R := F))^[k] Φ = ∑ l : Fin L, (U k (a l) + Z k (b l) * y) * X ^ (p * l.1) := fun k ↦ by
    induction k with
    | zero => simp [U, Z, σ₆, Φ]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hl : g * 𝔻 (g ^ k * (𝔻 (R := F))^[k] Φ) = C (k : F) * 𝔻 g * (g ^ k * (𝔻 (R := F))^[k] Φ) + g ^ (k + 1) * 𝔻 ((𝔻 (R := F))^[k] Φ) := by
        rw [𝔻, derivative_mul, derivative_pow]; cases k with | zero => simp | succ k' => simp only [Nat.add_sub_cancel]; rw [pow_succ g (k' + 1), pow_succ g k']; ring
      have hr : g * 𝔻 (g ^ k * (𝔻 (R := F))^[k] Φ) =
          ∑ l : Fin L, (g * 𝔻 (U k (a l)) + (g * 𝔻 (Z k (b l)) - C (2 : F)⁻¹ * 𝔻 g * Z k (b l)) * y) * X ^ (p * l.1) := by
        rw [ih, map_sum, mul_sum]; refine sum_congr rfl fun l _ ↦ ?_
        rw [𝔻, derivative_mul, hdX l, mul_zero, add_zero, derivative_add, derivative_mul]
        linear_combination Z k (b l) * X ^ (p * l.1) * hdy
      rw [show g ^ (k + 1) * 𝔻 ((𝔻 (R := F))^[k] Φ) = g * 𝔻 (g ^ k * (𝔻 (R := F))^[k] Φ) - C (k : F) * 𝔻 g * (g ^ k * (𝔻 (R := F))^[k] Φ) by linear_combination -hl,
        hr, ih, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun l _ ↦ ?_
      simp only [U, Z, σ₆, LinearMap.comp_apply, σ₄, LinearMap.coe_mk, AddHom.coe_mk, add_zero, map_add]; ring
  have hPk : ∀ k : Fin K, ∑ l : Fin L, (U k.1 (a l) + Z k.1 (b l)) * X ^ l.1 = 0 := fun k ↦ by
    ext j; rw [coeff_zero]
    by_cases hj : j < M + L + 2 * k.1
    · have h0 : (P k v).coeff j = 0 := congrFun (congrFun hΨ k) ⟨j, hj⟩
      simp only [P, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.mulRight_apply, LinearMap.proj_apply] at h0; exact h0
    · refine coeff_eq_zero_of_natDegree_lt ((natDegree_sum_le_of_forall_le _ _ fun l _ ↦ ?_).trans_lt (by omega : M + L + 2 * k.1 - 1 < j))
      have : (U k.1 (a l) + Z k.1 (b l)).natDegree < M + 2 * k.1 :=
        (natDegree_add_le _ _).trans_lt (max_lt (σ₇ hg 0 (by omega) (ha l) k.1) (σ₇ hg (2 : F)⁻¹ (by omega) (hb l) k.1))
      exact natDegree_mul_le.trans (by have := natDegree_X_pow_le (R := F) l.1; omega)
  let S := univ.filter fun x : F ↦ (g.eval x) ^ (p / 2) = 1
  have hKS : K * S.card ≤ p * (L + 1) := calc
    K * S.card = ∑ _x ∈ S, K := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ S, Φ.rootMultiplicity x := sum_le_sum fun x hx ↦ by
        have xg : (g.eval x) ^ (p / 2) = 1 := (mem_filter.mp hx).2
        refine σ₃ hp hΦn hKp fun k hk ↦ ?_
        have ev := congrArg (eval x) (hdi k); simp only [eval_mul, eval_pow, eval_finsetSum, eval_add, eval_X, y] at ev
        have hP := congrArg (eval x) (hPk ⟨k, hk⟩); simp only [eval_finsetSum, eval_mul, eval_add, eval_pow, eval_X, eval_zero] at hP
        have h0 : ∑ l : Fin L, ((U k (a l)).eval x + (Z k (b l)).eval x * (g.eval x) ^ (p / 2)) * x ^ (p * l.1) = 0 :=
          (sum_congr rfl fun l _ ↦ by rw [xg, mul_one, pow_mul, FiniteField.pow_card]).trans hP
        rw [h0] at ev
        exact (mul_eq_zero.mp ev).resolve_left (pow_ne_zero k fun h0 ↦ zero_ne_one (by rwa [h0, zero_pow (by omega : p / 2 ≠ 0)] at xg))
    _ = ∑ x ∈ S, Φ.roots.count x := by simp only [Polynomial.count_roots]
    _ ≤ Φ.roots.card := by
        rw [← Multiset.toFinset_sum_count_eq Φ.roots]
        exact ((sum_subset inter_subset_left fun x hx hn ↦ Multiset.count_eq_zero.mpr fun h ↦ hn (mem_inter.mpr ⟨hx, Multiset.mem_toFinset.mpr h⟩)).symm).trans_le
          (sum_le_sum_of_subset inter_subset_right)
    _ ≤ Φ.natDegree := card_roots' Φ
    _ ≤ p * (L + 1) := hΦd
  have hS : S.card ≤ p := (card_le_univ S).trans (by simp [p])
  have h2L : (2 : ℝ) * L * S.card ≤ p * L + 16 * p := by
    have : 2 * L * S.card = K * S.card + 15 * S.card := by rw [← add_mul, hKe]
    have : 2 * L * S.card ≤ p * L + 16 * p := by nlinarith
    exact_mod_cast this
  have hsq : sqrt (p : ℝ) ≤ (L : ℝ) + 1 := sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hLl.le⟩
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast (by omega : 2 ≤ L)
  have hsp : (sqrt p) ^ 2 = p := sq_sqrt (by positivity)
  have hsn : 0 ≤ sqrt p := sqrt_nonneg _
  change (S.card : ℝ) ≤ _; nlinarith

lemma τ₂ [Fintype F] (hp : (Fintype.card F).Prime) (h1 : 100 ≤ Fintype.card F) (W : Γ F) [W.IsElliptic] :
    |((Fintype.card F : ℤ) + 1 - (Nat.card W.Point : ℤ) : ℝ)| ≤ 33 * sqrt (Fintype.card F) := by
  set p := Fintype.card F; have : CharP F p := σ₁ hp
  have rc : ringChar F ≠ 2 := by rw [ringChar.eq F p]; omega
  have h2 : (2 : F) ≠ 0 := fun h ↦ by have := Nat.le_of_dvd (by norm_num) ((CharP.cast_eq_zero_iff F p 2).mp (by simpa using h)); omega
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  let g : F[X] := X ^ 3 + C (W.a₂ + W.a₁ ^ 2 / 4) * X ^ 2 + C (W.a₄ + W.a₁ * W.a₃ / 2) * X + C (W.a₆ + W.a₃ ^ 2 / 4)
  have gd : g.natDegree = 3 := by unfold g; compute_degree!
  have gn : g ≠ 0 := fun h ↦ by simp [h] at gd
  let u x := g.eval x
  have hc : ∀ x y : F, (y + (W.a₁ * x + W.a₃) / 2) ^ 2 - u x = y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) := fun x y ↦ by
    simp only [u, g, eval_add, eval_mul, eval_pow, eval_X, eval_C]; field_simp; ring
  have hpt : Nat.card W.Point = Nat.card {xy : F × F // xy.2 ^ 2 = u xy.1} + 1 := by
    have e1 : W.Point ≃ Option {xy : F × F // W.Equation xy.1 xy.2} := W.pointEquiv
    let e2 : {xy : F × F // W.Equation xy.1 xy.2} ≃ {xy : F × F // xy.2 ^ 2 = u xy.1} := {
      toFun := fun ⟨(x, y), h⟩ ↦ ⟨(x, y + (W.a₁ * x + W.a₃) / 2), by rw [W.equation_iff] at h; linear_combination hc x y + h⟩
      invFun := fun ⟨(x, y), h⟩ ↦ ⟨(x, y - (W.a₁ * x + W.a₃) / 2), by
        rw [W.equation_iff]; have h1' := hc x (y - (W.a₁ * x + W.a₃) / 2)
        rw [show y - (W.a₁ * x + W.a₃) / 2 + (W.a₁ * x + W.a₃) / 2 = y by ring] at h1'; linear_combination h - h1'⟩
      left_inv := fun ⟨(x, y), _⟩ ↦ Subtype.ext (Prod.ext rfl (by ring))
      right_inv := fun ⟨(x, y), _⟩ ↦ Subtype.ext (Prod.ext rfl (by ring)) }
    rw [𝕆 e1, Finite.card_option, 𝕆 e2]
  let Sp := univ.filter fun x : F ↦ (u x) ^ (p / 2) = 1
  let Sn := univ.filter fun x : F ↦ (u x) ^ (p / 2) = -1
  let Sz := univ.filter fun x : F ↦ u x = 0
  have hf : ∀ x : F, Nat.card {y : F // y ^ 2 = u x} = if u x = 0 then 1 else if (u x) ^ (p / 2) = 1 then 2 else 0 := fun x ↦ by
    split_ifs with x0 x1
    · rw [x0]; exact (𝕆 { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨0, by simp⟩, left_inv := fun ⟨_, hy⟩ ↦ Subtype.ext (sq_eq_zero_iff.mp hy).symm, right_inv := fun _ ↦ rfl : _ ≃ Unit }).trans (by simp)
    · obtain ⟨r, hr⟩ := (FiniteField.isSquare_iff rc x0).mpr x1
      have rn : r ≠ -r := fun h ↦ by rcases mul_eq_zero.mp (by linear_combination h : (2 : F) * r = 0) with h' | rfl; exact h2 h'; simp at hr; exact x0 hr
      let e : {y : F // y ^ 2 = u x} ≃ Bool := {
        toFun := fun ⟨y, _⟩ ↦ decide (y = r)
        invFun := fun b ↦ if b then ⟨r, by rw [hr, sq]⟩ else ⟨-r, by rw [neg_sq, hr, sq]⟩
        left_inv := fun ⟨y, hy⟩ ↦ by rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hy, hr, sq] : y ^ 2 = r ^ 2) with rfl | rfl <;> simp [rn.symm]
        right_inv := fun b ↦ by cases b <;> simp [rn.symm] }
      rw [𝕆 e]; simp
    · exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨y, hy⟩ ↦ x1 ((FiniteField.isSquare_iff rc x0).mp ⟨y, by rw [← hy, sq]⟩)⟩)
  have sg : Nat.card {xy : F × F // xy.2 ^ 2 = u xy.1} = ∑ x : F, Nat.card {y : F // y ^ 2 = u x} := by
    let e : {xy : F × F // xy.2 ^ 2 = u xy.1} ≃ Σ x : F, {y : F // y ^ 2 = u x} :=
      { toFun := fun ⟨(x, y), h⟩ ↦ ⟨x, y, h⟩, invFun := fun ⟨x, y, h⟩ ↦ ⟨(x, y), h⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [𝕆 e, Nat.card_sigma]
  have c1 : Nat.card {xy : F × F // xy.2 ^ 2 = u xy.1} = 2 * Sp.card + Sz.card := by
    rw [sg]; simp_rw [hf]
    have hs : ∀ x : F, (if u x = 0 then 1 else if (u x) ^ (p / 2) = 1 then 2 else 0) = (if (u x) ^ (p / 2) = 1 then 2 else 0) + (if u x = 0 then 1 else 0) := fun x ↦ by
      by_cases x0 : u x = 0
      · rw [x0, if_pos rfl, zero_pow (by omega), if_neg zero_ne_one, if_pos rfl, zero_add]
      · rw [if_neg x0, if_neg x0, add_zero]
    simp_rw [hs]; rw [𝕌]; simp only [sum_ite, sum_const, smul_eq_mul, mul_one]
    change Sp.card * 2 + 0 + (Sz.card + 0) = _; omega
  have c2 : Nat.card {xy : F × F // xy.2 ^ 2 = u xy.1} + 2 * Sn.card + Sz.card = 2 * p := by
    have hs : (∑ x : F, Nat.card {y : F // y ^ 2 = u x}) + (∑ x : F, if (u x) ^ (p / 2) = -1 then 2 else 0) +
        (∑ x : F, if u x = 0 then 1 else 0) = ∑ _x : F, 2 := by
      rw [← 𝕌, ← 𝕌]; refine sum_congr rfl fun x _ ↦ ?_; rw [hf]
      by_cases x0 : u x = 0
      · rw [x0, zero_pow (by omega), if_pos rfl, if_neg (by simp : (0 : F) ≠ -1), if_pos rfl]
      · rcases FiniteField.pow_dichotomy rc x0 with h | h
        · change (if u x = 0 then 1 else if (u x) ^ (Fintype.card F / 2) = 1 then 2 else 0) + (if (u x) ^ (Fintype.card F / 2) = -1 then 2 else 0) + (if u x = 0 then 1 else 0) = 2
          rw [if_neg x0, h, if_pos rfl, if_neg (fun h' ↦ h2 (by linear_combination h')), if_neg x0]
        · change (if u x = 0 then 1 else if (u x) ^ (Fintype.card F / 2) = 1 then 2 else 0) + (if (u x) ^ (Fintype.card F / 2) = -1 then 2 else 0) + (if u x = 0 then 1 else 0) = 2
          rw [if_neg x0, h, if_neg (fun h' ↦ h2 (by linear_combination -h')), if_pos rfl, if_neg x0]
    rw [← sg] at hs; simp only [sum_ite, sum_const, card_univ, smul_eq_mul, mul_one] at hs
    change _ + (Sn.card * 2 + 0) + (Sz.card + 0) = p * 2 at hs; omega
  have hSz : Sz.card ≤ 3 := (card_le_card fun x hx ↦ Multiset.mem_toFinset.mpr ((mem_roots gn).mpr (mem_filter.mp hx).2)).trans ((Multiset.toFinset_card_le _).trans ((card_roots' g).trans gd.le))
  have hSp : (Sp.card : ℝ) ≤ (p : ℝ) / 2 + 16 * sqrt p := τ₁ hp h1 gd
  have hSn : (Sn.card : ℝ) ≤ (p : ℝ) / 2 + 16 * sqrt p := by
    obtain ⟨c, cn⟩ := FiniteField.exists_nonsquare rc
    have c0 : c ≠ 0 := by rintro rfl; exact cn ⟨0, by simp⟩
    have cp : c ^ (p / 2) = -1 := (FiniteField.pow_dichotomy rc c0).resolve_left fun h ↦ cn ((FiniteField.isSquare_iff rc c0).mpr h)
    rw [show Sn = univ.filter fun x : F ↦ ((C c * g).eval x) ^ (p / 2) = 1 by
      ext x; simp only [Sn, u, mem_filter, mem_univ, true_and, eval_mul, eval_C, mul_pow, cp]
      exact ⟨fun h ↦ by rw [h]; ring, fun h ↦ by linear_combination -h⟩]
    exact τ₁ hp h1 (by rw [natDegree_C_mul c0, gd])
  have : (10 : ℝ) ≤ sqrt p := le_sqrt (by norm_num) (by positivity) |>.mpr (by exact_mod_cast h1)
  have : (Nat.card W.Point : ℝ) = 2 * Sp.card + Sz.card + 1 := by exact_mod_cast (by omega : Nat.card W.Point = 2 * Sp.card + Sz.card + 1)
  have : (Nat.card W.Point : ℝ) + 2 * Sn.card + Sz.card = 2 * p + 1 := by exact_mod_cast (by omega : Nat.card W.Point + 2 * Sn.card + Sz.card = 2 * p + 1)
  have : (Sz.card : ℝ) ≤ 3 := by exact_mod_cast hSz
  rw [abs_le]; push_cast; constructor <;> linarith

lemma τ₃ [Finite F] (W : Γ F) : 1 ≤ Nat.card W.Point ∧ Nat.card W.Point ≤ 2 * Nat.card F + 1 := by
  let _ := Fintype.ofFinite F
  let enc : W.Point → Option {xy : F × F // W.Equation xy.1 xy.2} | .zero => none | .some x y h => some ⟨(x, y), h.1⟩
  have hi : Function.Injective enc := fun P Q h ↦ by cases P <;> cases Q <;> simp_all [enc]
  have : Finite W.Point := Finite.of_injective enc hi
  refine ⟨Nat.card_pos, ?_⟩
  calc Nat.card W.Point ≤ Nat.card (Option {xy : F × F // W.Equation xy.1 xy.2}) := Nat.card_le_card_of_injective enc hi
    _ = (∑ x : F, Nat.card {y : F // W.Equation x y}) + 1 := by
        rw [Finite.card_option, 𝕆 { toFun := fun xy ↦ ⟨xy.1.1, xy.1.2, xy.2⟩, invFun := fun xy ↦ ⟨(xy.1, xy.2.1), xy.2.2⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl : _ ≃ Σ x : F, {y : F // W.Equation x y} }, Nat.card_sigma]
    _ ≤ (∑ _x : F, 2) + 1 := by
        gcongr with x
        let q : F[X] := X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
        have qd : q.natDegree = 2 := by unfold q; compute_degree!
        have qn : q ≠ 0 := fun h ↦ by simp [h] at qd
        have hs : Nat.card {y : F // W.Equation x y} ≤ q.roots.toFinset.card := by
          rw [𝕎, ← card_univ, ← card_image_of_injective _ Subtype.val_injective]
          exact card_le_card fun y hy ↦ by
            obtain ⟨⟨y, h'⟩, _, rfl⟩ := mem_image.mp hy
            rw [Multiset.mem_toFinset, mem_roots qn, IsRoot.def]; rw [W.equation_iff] at h'
            simp only [q, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]; linear_combination h'
        exact hs.trans ((Multiset.toFinset_card_le _).trans ((card_roots' q).trans qd.le))
    _ = 2 * Nat.card F + 1 := by simp [mul_comm]

end

def ω₁ (t : ℝ) (f : ArithmeticFunction ℤ) (n : ℕ) : ℝ := |(f n : ℝ)| / (n : ℝ) ^ t
def ω₂ (t : ℝ) (f : ArithmeticFunction ℤ) (B : ℝ) : Prop := ∀ S : Finset ℕ, ∑ n ∈ S, ω₁ t f n ≤ B

lemma ω₃ (t : ℝ) : ω₂ t 1 1 := fun S ↦ by
  have he (n : ℕ) : ω₁ t 1 n = if n = 1 then 1 else 0 := by by_cases h : n = 1 <;> simp [ω₁, h]
  simp_rw [he]; simp; split <;> norm_num

lemma ω₄ {t B D : ℝ} {f g : ArithmeticFunction ℤ} (hf : ω₂ t f B) (hg : ω₂ t g D) : ω₂ t (f * g) (B * D) := fun S ↦ by
  let H (p : ℕ × ℕ) := ω₁ t f p.1 * ω₁ t g p.2; let P := S.biUnion Nat.divisorsAntidiagonal
  calc _ ≤ ∑ n ∈ S, ∑ p ∈ n.divisorsAntidiagonal, H p := sum_le_sum fun n _ ↦ by
        unfold ω₁; rw [ArithmeticFunction.mul_apply, Int.cast_sum]
        refine (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans_eq ?_
        rw [sum_div]; exact sum_congr rfl fun p hp ↦ by
          rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, Nat.cast_mul, mul_rpow (by positivity) (by positivity), Int.cast_mul, abs_mul]; unfold H ω₁; ring
    _ = ∑ p ∈ P, H p := (sum_biUnion fun _ _ _ _ h ↦ disjoint_left.mpr fun _ hi hj ↦ h ((Nat.mem_divisorsAntidiagonal.mp hi).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hj).1)).symm
    _ ≤ ∑ p ∈ (P.image Prod.fst) ×ˢ (P.image Prod.snd), H p :=
        𝕊 (fun _ hp ↦ mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩) fun _ _ _ ↦ mul_nonneg (by unfold ω₁; positivity) (by unfold ω₁; positivity)
    _ = (∑ i ∈ P.image Prod.fst, ω₁ t f i) * ∑ j ∈ P.image Prod.snd, ω₁ t g j := by rw [sum_product, sum_mul_sum]
    _ ≤ _ := mul_le_mul (hf _) (hg _) (sum_nonneg fun _ _ ↦ by unfold ω₁; positivity) (by simpa using hf ∅)

lemma ω₅ (G : PowerSeries ℤ) (a b : ℤ) (q : ℕ) (hq : 1 < q) (t : ℝ)
    (hG : G * ((1 - C a * X + C b * X ^ 2 : ℤ[X]) : PowerSeries ℤ) = 1)
    (hu : |(a : ℝ)| * (q : ℝ) ^ (-t) + |(b : ℝ)| * ((q : ℝ) ^ (-t)) ^ 2 < 1) :
    ω₂ t (𝕁 q G) (1 - (|(a : ℝ)| * (q : ℝ) ^ (-t) + |(b : ℝ)| * ((q : ℝ) ^ (-t)) ^ 2))⁻¹ := by
  rw [show ((1 - C a * X + C b * X ^ 2 : ℤ[X]) : PowerSeries ℤ) = 1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2 by
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_one]] at hG
  have c0 : G.coeff 0 = 1 := by simpa using congrArg (PowerSeries.coeff 0) hG
  have c1 : G.coeff 1 = a := by
    have h := congrArg (PowerSeries.coeff 1) hG
    simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub, PowerSeries.coeff_one,
      PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C, pow_two, PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul, PowerSeries.constantCoeff_X, mul_zero] at h
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, c0] at h
    simp only [one_ne_zero, ↓reduceIte, one_mul, add_zero] at h; linarith
  have c2 : ∀ m, G.coeff (m + 2) = a * G.coeff (m + 1) - b * G.coeff m := fun m ↦ by
    have h := congrArg (PowerSeries.coeff (m + 2)) hG
    simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub, PowerSeries.coeff_one,
      PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C, pow_two] at h
    rw [if_neg (by omega)] at h; linarith
  set r : ℝ := (q : ℝ) ^ (-t); set A : ℝ := |(a : ℝ)|; set B : ℝ := |(b : ℝ)|
  let f m : ℝ := |(G.coeff m : ℝ)| * r ^ m
  have f0 : f 0 = 1 := by simp [f, c0]
  have f1 : f 1 = A * r := by simp [f, c1, A]
  have f2 : ∀ m, f (m + 2) ≤ A * r * f (m + 1) + B * r ^ 2 * f m := fun m ↦ by
    have : |(G.coeff (m + 2) : ℝ)| ≤ A * |(G.coeff (m + 1) : ℝ)| + B * |(G.coeff m : ℝ)| := by
      rw [c2 m]; push_cast; exact (abs_sub _ _).trans (by simp only [abs_mul]; rfl)
    calc f (m + 2) ≤ (A * |(G.coeff (m + 1) : ℝ)| + B * |(G.coeff m : ℝ)|) * r ^ (m + 2) := by dsimp [f]; gcongr
      _ = A * r * f (m + 1) + B * r ^ 2 * f m := by dsimp [f]; ring
  have hN : ∀ N, ∑ m ∈ range (N + 1), f m ≤ (1 - (A * r + B * r ^ 2))⁻¹ := fun N ↦ by
    set S := ∑ m ∈ range (N + 1), f m
    have hl : S ≤ 1 + (A * r + B * r ^ 2) * S := by
      cases N with
      | zero =>
        rw [show S = 1 by simp [S, f0]]
        have : 0 ≤ A * r + B * r ^ 2 := by positivity
        linarith
      | succ N' =>
        have h1 : S = 1 + A * r * f 0 + ∑ m ∈ range N', f (m + 2) := by simp only [S, sum_range_succ', f0, f1]; ring
        have h2 : f 0 + ∑ m ∈ range N', f (m + 1) ≤ S := by
          rw [show f 0 + ∑ m ∈ range N', f (m + 1) = ∑ m ∈ range (N' + 1), f m by rw [sum_range_succ', add_comm]]
          exact 𝕊 (range_mono (by omega)) fun _ _ _ ↦ by positivity
        have h3 : ∑ m ∈ range N', f m ≤ S := 𝕊 (range_mono (by omega)) fun _ _ _ ↦ by positivity
        calc S ≤ 1 + A * r * f 0 + ∑ m ∈ range N', (A * r * f (m + 1) + B * r ^ 2 * f m) := by rw [h1]; gcongr with m; exact f2 m
          _ = 1 + A * r * (f 0 + ∑ m ∈ range N', f (m + 1)) + B * r ^ 2 * ∑ m ∈ range N', f m := by rw [𝕌, ← mul_sum, ← mul_sum]; ring
          _ ≤ 1 + (A * r + B * r ^ 2) * S := by nlinarith [show 0 ≤ A * r by positivity, show 0 ≤ B * r ^ 2 by positivity]
    rw [← one_div, le_div_iff₀ (sub_pos.mpr hu)]; linarith
  intro S; let N := S.sup id; let T := S.filter fun n ↦ n ∈ Set.range (q ^ ·)
  calc ∑ n ∈ S, ω₁ t (𝕁 q G) n
      = ∑ n ∈ T, ω₁ t (𝕁 q G) n := (sum_subset (filter_subset _ _) fun n hn hnot ↦ by
          simp [ω₁, ofPowerSeries_apply hq, Function.extend_apply' _ _ _ fun h ↦ hnot (mem_filter.mpr ⟨hn, h⟩)]).symm
    _ ≤ ∑ n ∈ (range (N + 1)).image (q ^ ·), ω₁ t (𝕁 q G) n :=
        𝕊 (fun n hn ↦ by
          obtain ⟨hnS, m, rfl⟩ := mem_filter.mp hn
          have := (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hq m)).le
          have : q ^ m ≤ N := le_sup (f := id) hnS
          exact mem_image.mpr ⟨m, mem_range.mpr (by omega), rfl⟩) fun _ _ _ ↦ by unfold ω₁; positivity
    _ = ∑ m ∈ range (N + 1), f m := by
        rw [sum_image fun _ _ _ _ h ↦ Nat.pow_right_injective hq h]
        refine sum_congr rfl fun m _ ↦ ?_
        simp only [ω₁, ofPowerSeries_apply_pow hq, Nat.cast_pow, f, r, div_eq_mul_inv]
        congr 1; rw [← rpow_neg (by positivity), ← rpow_natCast, ← rpow_mul (by positivity), mul_comm, rpow_mul (by positivity), rpow_natCast]
    _ ≤ _ := hN N

lemma ω₆ (E : WeierstrassCurve ℚ) (v : ℍ (𝓞 ℚ)) {t : ℝ} (ht : 3 / 2 < t) :
    ω₂ t ((E.baseChange (α₀ v)).localEulerFactor (ι₀ v))
      (1 + max 68 (24 * (100 : ℝ) ^ (t - 1 / 2)) * ((v.asIdeal.absNorm : ℝ) ^ (t - 1 / 2))⁻¹) := by
  set q := v.asIdeal.absNorm; set M := max 68 (24 * (100 : ℝ) ^ (t - 1 / 2))
  let R := ι₀ v; let W := E.baseChange (α₀ v); let k := Δ R
  have : Finite k := Finite.of_equiv _ (γ₃ (K := ℚ) v).toEquiv; let _ := Fintype.ofFinite k
  have hc : Nat.card k = q := γ₄ v; have hp : q.Prime := (γ₅ v).1
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hp.two_le
  have hqp : (0 : ℝ) < q := by linarith
  have hpf : ∃ a b : ℤ, W.localPolynomial R = 1 - C a * X + C b * X ^ 2 ∧
      |(a : ℝ)| ≤ (q : ℝ) ∧ |(b : ℝ)| ≤ (q : ℝ) ∧ (100 ≤ q → |(a : ℝ)| ≤ 33 * sqrt q) := by
    by_cases hg : (W.minimal R).HasGoodReduction R
    · let E' := (W.minimal R).reduction R
      have : E'.IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp hg
      refine ⟨(Nat.card k : ℤ) + 1 - Nat.card E'.toAffine.Point, Nat.card k, by simp only [localPolynomial, hg, ↓reduceIte]; rfl, ?_, by rw [hc]; simp [abs_of_nonneg hqp.le], ?_⟩
      · have ⟨lo, hi⟩ := τ₃ E'.toAffine; rw [hc, abs_le]; push_cast
        have : (1 : ℝ) ≤ Nat.card E'.toAffine.Point := by exact_mod_cast lo
        have : (Nat.card E'.toAffine.Point : ℝ) ≤ 2 * q + 1 := by rw [← hc]; exact_mod_cast hi
        constructor <;> linarith
      · intro h1; have fc : Fintype.card k = q := by rw [← 𝕎, hc]
        have hf := τ₂ (fc.symm ▸ hp) (fc.symm ▸ h1) E'.toAffine; rw [fc] at hf; rw [hc]; push_cast; exact hf
    · have hb : ∃ a : ℤ, |(a : ℝ)| ≤ 1 ∧ W.localPolynomial R = 1 - C a * X + C 0 * X ^ 2 := by
        simp only [localPolynomial, hg, ↓reduceIte]; split_ifs
        · exact ⟨1, by simp, by simp⟩
        · exact ⟨-1, by simp, by simp⟩
        · exact ⟨0, by simp, by simp⟩
      obtain ⟨a, ha1, hP⟩ := hb
      have : (1 : ℝ) ≤ sqrt q := le_sqrt (by norm_num) hqp.le |>.mpr (by linarith)
      exact ⟨a, 0, hP, ha1.trans (by linarith), by simp [hqp.le], fun _ ↦ by linarith⟩
  obtain ⟨a, b, hP, hat, hba, ha1⟩ := hpf
  have hGm : W.localPowerSeries R * ((1 - C a * X + C b * X ^ 2 : ℤ[X]) : PowerSeries ℤ) = 1 :=
    hP ▸ PowerSeries.invOfUnit_mul _ _ (by rw [hP]; simp)
  set r : ℝ := (q : ℝ) ^ (-t); set u : ℝ := |(a : ℝ)| * r + |(b : ℝ)| * r ^ 2; set w : ℝ := ((q : ℝ) ^ (t - 1 / 2))⁻¹
  have hr1 : (q : ℝ) * r = (q : ℝ) ^ (1 - t) := by dsimp [r]; rw [← rpow_one_add' hqp.le (by linarith)]; ring_nf
  have hr2 : (q : ℝ) * r ^ 2 = (q : ℝ) ^ (1 - 2 * t) := by dsimp [r]; rw [← rpow_natCast, ← rpow_mul hqp.le, ← rpow_one_add' hqp.le (by push_cast; linarith)]; ring_nf
  have hul : u < 24 / 25 := by
    have h1 := (𝔼 (by linarith : (1 : ℝ) ≤ q) (by linarith : 1 - t ≤ -(1 / 2 : ℝ))).trans (rpow_le_rpow_of_nonpos (by norm_num) hq2 (by norm_num))
    have h2 : (q : ℝ) ^ (1 - 2 * t) ≤ 1 / 4 := ((𝔼 (by linarith : (1 : ℝ) ≤ q) (by linarith : 1 - 2 * t ≤ -(2 : ℝ))).trans (rpow_le_rpow_of_nonpos (by norm_num) hq2 (by norm_num))).trans (by norm_num)
    have hs : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 71 / 100 := by
      rw [rpow_neg (by norm_num), ← sqrt_eq_rpow, inv_lt_comm₀ (by positivity) (by norm_num), lt_sqrt (by norm_num)]; norm_num
    have : u ≤ (q : ℝ) ^ (1 - t) + (q : ℝ) ^ (1 - 2 * t) := by rw [← hr1, ← hr2]; dsimp [u]; gcongr
    linarith
  have hl := ω₅ (W.localPowerSeries R) a b q hp.one_lt t hGm (by linarith)
  change ω₂ t (𝕁 (Nat.card k) (W.localPowerSeries R)) _; rw [hc]; intro S; refine (hl S).trans ?_; have : 0 ≤ w := by positivity
  by_cases h1 : 100 ≤ q
  · have we : sqrt q * r = w := by dsimp [r, w]; rw [sqrt_eq_rpow, ← rpow_add hqp, ← rpow_neg hqp.le]; congr 1; ring
    have : |(a : ℝ)| * r ≤ 33 * w := (mul_le_mul_of_nonneg_right (ha1 h1) (by positivity)).trans_eq (by rw [mul_assoc, we])
    have : |(b : ℝ)| * r ^ 2 ≤ w := (mul_le_mul_of_nonneg_right hba (by positivity)).trans
      (hr2.trans_le ((𝔼 (by linarith) (by linarith : 1 - 2 * t ≤ -(t - 1 / 2))).trans_eq (rpow_neg hqp.le _)))
    have : w ≤ 1 / 100 := by
      simpa [w, one_div] using inv_anti₀ (by norm_num) ((by exact_mod_cast h1 : (100 : ℝ) ≤ q).trans ((rpow_one _).symm.trans_le (𝔼 (by linarith) (by linarith))))
    have : (1 - u)⁻¹ ≤ 1 + 68 * w := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      have : (1 - 34 * w) * (1 + 68 * w) ≤ (1 - u) * (1 + 68 * w) := by gcongr; linarith
      nlinarith
    have : 68 ≤ M := le_max_left _ _; nlinarith
  · have : (1 - u)⁻¹ ≤ 25 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have wg : ((100 : ℝ) ^ (t - 1 / 2))⁻¹ ≤ w := inv_anti₀ (by positivity) (rpow_le_rpow hqp.le (by exact_mod_cast (by omega : q ≤ 100)) (by linarith))
    have : 24 ≤ M * w := (show (24 : ℝ) = (24 * (100 : ℝ) ^ (t - 1 / 2)) * ((100 : ℝ) ^ (t - 1 / 2))⁻¹ by field_simp).trans_le
      (mul_le_mul (le_max_right _ _) wg (by positivity) (by positivity))
    linarith

theorem sol :
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (s : ℂ),
      3 / 2 < s.re → LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s := by
  intro E _ s hs
  let t := s.re; let q (v : ℍ (𝓞 ℚ)) := v.asIdeal.absNorm; let M := max 68 (24 * (100 : ℝ) ^ (t - 1 / 2))
  let F (v : ℍ (𝓞 ℚ)) := (E.baseChange (α₀ v)).localEulerFactor (ι₀ v)
  let b (v : ℍ (𝓞 ℚ)) := M * ((q v : ℝ) ^ (t - 1 / 2))⁻¹
  have hb (v) : 0 ≤ b v := by dsimp [b, M]; positivity
  have sb : Summable b := ((summable_nat_rpow_inv.mpr (by linarith : 1 < t - 1 / 2)).comp_injective γ₆).mul_left M
  have : Northcott q := ⟨fun n ↦ (Set.finite_le_nat n).preimage γ₆.injOn⟩
  have st : ∀ n, ∀ᶠ T : Finset (ℍ (𝓞 ℚ)) in atTop, (∏ v ∈ T, F v) n = E.LFunction n := by
    have e : F = fun v ↦ 𝕁 (q v) ((E.baseChange (α₀ v)).localPowerSeries (ι₀ v)) := by ext v n; simp only [F, localEulerFactor, γ₄, q]
    change ∀ n, ∀ᶠ T in atTop, (∏ v ∈ T, F v) n = eulerProduct F n
    rw [e]; exact tendsTo_eulerProduct_ofPowerSeries q _ fun _ ↦ by simp [localPowerSeries]
  have pr (T : Finset (ℍ (𝓞 ℚ))) : ω₂ t (∏ v ∈ T, F v) (∏ v ∈ T, (1 + b v)) := by
    induction T using Finset.induction_on with
    | empty => simpa using ω₃ t
    | insert v T hv ih => rw [prod_insert hv, prod_insert hv]; exact ω₄ (ω₆ E v hs) ih
  have gl : ω₂ t E.LFunction (exp (∑' v, b v)) := fun S ↦ by
    obtain ⟨T, hT⟩ := (S.eventually_all.mpr fun n _ ↦ st n).exists
    calc ∑ n ∈ S, ω₁ t E.LFunction n = ∑ n ∈ S, ω₁ t (∏ v ∈ T, F v) n := sum_congr rfl fun n hn ↦ by simp only [ω₁, hT n hn]
      _ ≤ ∏ v ∈ T, (1 + b v) := pr T S
      _ ≤ exp (∑ v ∈ T, b v) := prod_one_add_le_exp_sum T hb
      _ ≤ exp (∑' v, b v) := exp_le_exp.mpr (sb.sum_le_tsum T fun v _ ↦ hb v)
  refine summable_norm_iff.mp ((summable_of_sum_le (fun _ ↦ by unfold ω₁; positivity) gl).congr fun n ↦ ?_)
  rw [LSeries.norm_term_eq]; by_cases h : n = 0 <;> simp [ω₁, h, Complex.norm_intCast, t]

end

end OMA_WEAKBSD_LS

theorem LaplaceCMBridge.summability : LaplaceCMBridge.H4 :=
  OMA_WEAKBSD_LS.sol


/- Field descent, model transport, and continuation for the two CM families. -/

open WeierstrassCurve NumberField IsDedekindDomain
open OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4

private theorem map_to_rat {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 1) : Nonempty (K ≃+* ℚ) :=
  ⟨(RingEquiv.ofBijective (algebraMap ℚ K)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hK)).symm⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e722803/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R4.lean (via LTS Wiki)
private theorem continuation_map_iff {K K' : Type*} [Field K] [NumberField K]
    [Field K'] [NumberField K'] (e : K ≃+* K') (W : WeierstrassCurve K)
    [W.IsElliptic] (L : ℂ → ℂ) :
    HasseWeil.HasMeromorphicContinuation (W.map e.toRingHom) L ↔
      HasseWeil.HasMeromorphicContinuation W L := by
  unfold HasseWeil.HasMeromorphicContinuation WeierstrassCurve.LSeries
  rw [LFunction_eq_of_ringEquiv e W]

private theorem localPolynomial_smul {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K) :
    (C • W).localPolynomial R = W.localPolynomial R := by
  let A := (W.exists_isMinimal R).choose
  let B := ((C • W).exists_isMinimal R).choose
  let D := B * C * A⁻¹
  have hD : D • W.minimal R = (C • W).minimal R := by
    change (B * C * A⁻¹) • (A • W) = B • (C • W)
    simp only [mul_smul, inv_smul_smul]
  have : (W.minimal R).IsElliptic := inferInstanceAs (A • W).IsElliptic
  have : IsMinimal R (D • W.minimal R) := hD.symm ▸ inferInstance
  classical
  let poly (E : WeierstrassCurve K) [IsMinimal R E] : Polynomial ℤ :=
    let q : ℤ := Nat.card (IsLocalRing.ResidueField R)
    let a : ℤ := q + 1 - Nat.card (E.reduction R).toAffine.Point
    if E.HasGoodReduction R then 1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
    else if E.HasSplitMultiplicativeReduction R then 1 - Polynomial.X
    else if E.HasMultiplicativeReduction R then 1 + Polynomial.X
    else 1
  have congr_poly (E F : WeierstrassCurve K) [IsMinimal R E] [IsMinimal R F]
      (h : E = F) : poly E = poly F := by subst F; rfl
  change poly ((C • W).minimal R) = poly (W.minimal R)
  exact (congr_poly _ _ hD.symm).trans
    (localPolynomial_eq_of_isMinimal_variableChange (W.minimal R) D).symm

private theorem lFunction_smul {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K) :
    (C • W).LFunction = W.LFunction := by
  unfold WeierstrassCurve.LFunction
  congr 1
  funext v
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  have hmap : (C • W).baseChange (v.adicCompletion K) =
      C.map (algebraMap K (v.adicCompletion K)) • W.baseChange (v.adicCompletion K) :=
    (map_variableChange _ _ _).symm
  have : (W.baseChange (v.adicCompletion K)).IsElliptic :=
    inferInstanceAs (W.map (algebraMap K (v.adicCompletion K))).IsElliptic
  rw [hmap, localPolynomial_smul]

private theorem continuation_smul_iff {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K) (L : ℂ → ℂ) :
    HasseWeil.HasMeromorphicContinuation (C • W) L ↔
      HasseWeil.HasMeromorphicContinuation W L := by
  unfold HasseWeil.HasMeromorphicContinuation WeierstrassCurve.LSeries
  rw [lFunction_smul W C]

private theorem short_coeff_zero (W : WeierstrassCurve ℚ) [W.IsElliptic] [W.IsShortNF] :
    (W.j = 0 → W.a₄ = 0) ∧ (W.j = 1728 → W.a₆ = 0) := by
  have hΔ := W.isUnit_Δ.ne_zero
  rw [Δ_of_isShortNF] at hΔ
  have hden := right_ne_zero_of_mul hΔ
  constructor
  · intro h
    rw [j_of_isShortNF, div_eq_iff hden, zero_mul] at h
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left (by norm_num))
  · intro h
    rw [j_of_isShortNF, div_eq_iff hden] at h
    have hs : (-46656 : ℚ) * W.a₆ ^ 2 = 0 := by linear_combination h
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hs).resolve_left (by norm_num))

-- The integral coefficients are obtained by scaling with a common denominator.
private theorem short_integral (W : WeierstrassCurve ℚ) [W.IsShortNF] :
    ∃ (D : VariableChange ℚ) (A B : ℤ), D • W = ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ := by
  let d := W.a₄.den * W.a₆.den
  have hd : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero W.a₄.den_ne_zero W.a₆.den_ne_zero)
  let D : VariableChange ℚ := ⟨(Units.mk0 (d : ℚ) hd)⁻¹, 0, 0, 0⟩
  have hu : (↑D.u⁻¹ : ℚ) = d := by simp [D]
  let A : ℤ := (d : ℤ) ^ 3 * (W.a₄.num * (W.a₆.den : ℤ))
  let B : ℤ := (d : ℤ) ^ 5 * (W.a₆.num * (W.a₄.den : ℤ))
  refine ⟨D, A, B, ?_⟩
  ext
  · simp [variableChange_a₁, D]
  · simp [variableChange_a₂, D]
  · simp [variableChange_a₃, D]
  · have hd' : (W.a₄.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr W.a₄.den_ne_zero
    have ha : (W.a₄.den : ℚ) * W.a₄ = W.a₄.num := by
      rw [mul_comm]
      exact ((div_eq_iff hd').mp W.a₄.num_div_den).symm
    simp only [variableChange_a₄, hu, D, mul_zero, zero_mul, sub_zero, add_zero,
      zero_pow (by decide : 2 ≠ 0), A, d]
    push_cast
    linear_combination ((W.a₄.den : ℚ) ^ 3 * (W.a₆.den : ℚ) ^ 4) * ha
  · have hd' : (W.a₆.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr W.a₆.den_ne_zero
    have hb : (W.a₆.den : ℚ) * W.a₆ = W.a₆.num := by
      rw [mul_comm]
      exact ((div_eq_iff hd').mp W.a₆.num_div_den).symm
    simp only [variableChange_a₆, hu, D, mul_zero, zero_mul, sub_zero, add_zero,
      zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), B, d]
    push_cast
    linear_combination ((W.a₄.den : ℚ) ^ 6 * (W.a₆.den : ℚ) ^ 5) * hb



private theorem cm_j_zero (B : ℤ) (hB : B ≠ 0) :
    ∃ L, HasseWeil.HasMeromorphicContinuation
      (⟨0, 0, 0, 0, (B : ℚ)⟩ : WeierstrassCurve ℚ) L := by
  let E : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, (B : ℚ)⟩
  have hshort : E.IsShortNF := ⟨rfl, rfl, rfl⟩
  have hBq : (B : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB
  have : E.IsElliptic := by
    rw [isElliptic_iff, isUnit_iff_ne_zero, Δ_of_isShortNF]
    simp [E, hBq]
  obtain ⟨W, ⟨D, hD⟩, N, hN, f, hf⟩ := LaplaceCMModel.sextic B hB
  obtain ⟨⟨hf1, hfmul, hfgood, hfbad⟩, hfa⟩ := hf
  beta_reduce at hf1 hfmul hfgood hfbad hfa
  have hDE : D • E = W.map (Int.castRingHom ℚ) := hD
  obtain ⟨L, _, hL, _⟩ := LaplaceCMBridge.meromorphic_of_modular_model
    LaplaceCMBridge.goodReduction LaplaceCMBridge.summability E W D hDE
    N hN f hf1 hfmul hfgood hfbad hfa
  exact ⟨L, hL⟩

private theorem cm_j_1728 (A : ℤ) (hA : A ≠ 0) :
    ∃ L, HasseWeil.HasMeromorphicContinuation
      (⟨0, 0, 0, (A : ℚ), 0⟩ : WeierstrassCurve ℚ) L := by
  let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), 0⟩
  have hshort : E.IsShortNF := ⟨rfl, rfl, rfl⟩
  have hAq : (A : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hA
  have : E.IsElliptic := by
    rw [isElliptic_iff, isUnit_iff_ne_zero, Δ_of_isShortNF]
    simp [E, hAq]
  obtain ⟨W, ⟨D, hD⟩, N, hN, f, hf⟩ := LaplaceCMModel.gaussian A hA
  obtain ⟨⟨hf1, hfmul, hfgood, hfbad⟩, hfa⟩ := hf
  beta_reduce at hf1 hfmul hfgood hfbad hfa
  have hDE : D • E = W.map (Int.castRingHom ℚ) := hD
  obtain ⟨L, _, hL, _⟩ := LaplaceCMBridge.meromorphic_of_modular_model
    LaplaceCMBridge.goodReduction LaplaceCMBridge.summability E W D hDE
    N hN f hf1 hfmul hfgood hfbad hfa
  exact ⟨L, hL⟩


theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H1_R1.H1 := by
  intro K _ _ _ W _ hK hj
  obtain ⟨e⟩ := map_to_rat hK
  let V := W.map e.toRingHom
  have : V.IsElliptic := inferInstance
  have hjV : V.j = 0 ∨ V.j = 1728 := by
    change (W.map e.toRingHom).j = 0 ∨ (W.map e.toRingHom).j = 1728
    rw [map_j]
    rcases hj with h | h
    · left
      rw [h, map_zero]
    · right
      rw [h]
      exact map_natCast e.toRingHom 1728
  let : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  let : Invertible (3 : ℚ) := invertibleOfNonzero (by norm_num)
  let C := V.toShortNF
  let S := C • V
  have : S.IsElliptic := inferInstanceAs (C • V).IsElliptic
  have : S.IsShortNF := V.toShortNF_spec
  obtain ⟨D, A, B, hD⟩ := short_integral S
  let T : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
  have hDT : D • S = T := hD
  have : (D • S).IsElliptic := inferInstance
  have : T.IsElliptic := hDT ▸ ‹(D • S).IsElliptic›
  have : T.IsShortNF := ⟨rfl, rfl, rfl⟩
  have hjT : T.j = 0 ∨ T.j = 1728 := by
    have hjEq : T.j = V.j := by
      have hEq : (D • S).j = T.j := by congr
      rw [← hEq, variableChange_j]
      exact variableChange_j V C
    rwa [hjEq]
  have hnonzero : ¬ (A = 0 ∧ B = 0) := by
    rintro ⟨rfl, rfl⟩
    exact T.isUnit_Δ.ne_zero (by norm_num [Δ_of_isShortNF, T])
  suffices hT : ∃ L, HasseWeil.HasMeromorphicContinuation T L by
    obtain ⟨L, hL⟩ := hT
    have hLS := (continuation_smul_iff S D L).mp (hDT.symm ▸ hL)
    exact ⟨L, (continuation_map_iff e W L).mp ((continuation_smul_iff V C L).mp hLS)⟩
  rcases hjT with hj0 | hj1728
  · have hA : A = 0 := by
      have h : (A : ℚ) = 0 := (short_coeff_zero T).1 hj0
      exact_mod_cast h
    have hB : B ≠ 0 := fun hB => hnonzero ⟨hA, hB⟩
    simpa [T, hA] using cm_j_zero B hB
  · have hB : B = 0 := by
      have h : (B : ℚ) = 0 := (short_coeff_zero T).2 hj1728
      exact_mod_cast h
    have hA : A ≠ 0 := fun hA => hnonzero ⟨hA, hB⟩
    simpa [T, hB] using cm_j_1728 A hA


end
