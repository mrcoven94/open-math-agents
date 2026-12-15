import OMAStatements.S_mo_381253

open Matrix Module OMA.S_mo_381253
open scoped Kronecker
noncomputable section
namespace RH381253

abbrev Mat (ι : Type) := Matrix ι ι ℝ

variable {ι κ α β : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

structure Frame (A : α → Mat ι) : Prop where
  sq : ∀ i, A i * A i = -1
  anti : ∀ i j, i ≠ j → A i * A j = -(A j * A i)

def swap (A : Mat ι) : Mat (ι ⊕ ι) := fromBlocks 0 A A 0

def splitSign (A : Mat ι) : Mat (ι ⊕ ι) := fromBlocks A 0 0 (-A)

def twist (ι : Type) [DecidableEq ι] : Mat (ι ⊕ ι) := fromBlocks 0 1 (-1) 0

def extend (A : α → Mat ι) (B : β → Mat ι) : Option (α ⊕ β) → Mat (ι ⊕ ι)
  | none => twist ι
  | some (.inl i) => swap (A i)
  | some (.inr j) => splitSign (B j)

omit [Fintype ι] in
lemma negId : (-1 : Mat (ι ⊕ ι)) = fromBlocks (-1) 0 0 (-1) := by
  rw [← fromBlocks_one, fromBlocks_neg, neg_zero]

lemma extend_frame {A : α → Mat ι} {B : β → Mat ι}
    (hA : Frame A) (hB : Frame B) (h : ∀ i j, A i * B j = B j * A i) :
    Frame (extend A B) := by
  constructor
  · rintro (_ | (i | j)) <;>
      simp [extend, twist, swap, splitSign, fromBlocks_multiply, hA.sq, hB.sq, negId]
  · rintro (_ | (i | j)) (_ | (k | l)) hne <;> simp at hne
    all_goals
      simp [extend, twist, swap, splitSign, fromBlocks_multiply, fromBlocks_neg, h]
    · rw [hA.anti i k hne]
    · rw [hB.anti j l hne]

def empty (ι : Type) : Fin 0 → Mat ι := Fin.elim0

lemma empty_frame : Frame (empty ι) := by
  constructor <;> intro i <;> exact Fin.elim0 i

abbrev Two := Unit ⊕ Unit
abbrev Four := Two ⊕ Two
abbrev Eight := Four ⊕ Four

def left : Fin 3 → Mat Four := ![twist Two, swap (twist Unit), splitSign (twist Unit)]

def right : Fin 3 → Mat Four :=
  ![fromBlocks (twist Unit) 0 0 (twist Unit),
    fromBlocks 0 (swap 1) (-(swap 1)) 0,
    fromBlocks 0 (splitSign 1) (-(splitSign 1)) 0]

lemma left_frame : Frame left := by
  constructor
  · intro i
    fin_cases i <;> simp [left, twist, swap, splitSign, fromBlocks_multiply, negId]
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [negId, left, twist, swap, splitSign, fromBlocks_multiply, fromBlocks_neg]

lemma right_frame : Frame right := by
  constructor
  · intro i
    fin_cases i <;> simp [right, twist, swap, splitSign, fromBlocks_multiply, negId, fromBlocks_one]
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [right, twist, swap, splitSign, fromBlocks_multiply, fromBlocks_neg]

lemma commute_lr (i j : Fin 3) : left i * right j = right j * left i := by
  fin_cases i <;> fin_cases j <;>
    simp [left, right, twist, swap, splitSign, fromBlocks_multiply, fromBlocks_neg]

lemma seven_frame : Frame (extend left right) :=
  extend_frame left_frame right_frame commute_lr

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma neg_kron (X : Mat ι) (Y : Mat κ) : (-X) ⊗ₖ Y = -(X ⊗ₖ Y) := by
  ext
  simp

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma kron_neg (X : Mat ι) (Y : Mat κ) : X ⊗ₖ (-Y) = -(X ⊗ₖ Y) := by
  ext
  simp

lemma frame_kron {A : α → Mat ι} (h : Frame A) :
    Frame (fun i => A i ⊗ₖ (1 : Mat κ)) := by
  constructor
  · intro i
    rw [← mul_kronecker_mul, h.sq, one_mul, neg_kron, one_kronecker_one]
  · intro i j hij
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, h.anti i j hij, neg_kron]

lemma kron_frame {A : α → Mat ι} (h : Frame A) :
    Frame (fun i => (1 : Mat κ) ⊗ₖ A i) := by
  constructor
  · intro i
    rw [← mul_kronecker_mul, h.sq, one_mul, kron_neg, one_kronecker_one]
  · intro i j hij
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, h.anti i j hij, kron_neg]

set_option synthInstance.maxSize 4096 in
lemma bott {A : α → Mat ι} (h : Frame A) :
    Frame (extend (fun i => extend left right i ⊗ₖ (1 : Mat ι))
      (fun i => (1 : Mat Eight) ⊗ₖ A i)) := by
  apply extend_frame (frame_kron seven_frame) (kron_frame h)
  intro i j
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, one_mul, mul_one]

end RH381253
end

open Matrix Module OMA.S_mo_381253
noncomputable section
namespace RH381253

variable {α ι : Type} [Fintype ι] [DecidableEq ι]

lemma sum_square {A : α → Mat ι} (h : Frame A) (x : α → ℝ) (s : Finset α) :
    (∑ i ∈ s, x i • A i) * (∑ i ∈ s, x i • A i) =
      -(∑ i ∈ s, x i ^ 2) • (1 : Mat ι) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have cross : (x i • A i) * (∑ j ∈ s, x j • A j) =
        -((∑ j ∈ s, x j • A j) * (x i • A i)) := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
        h.anti i j (by rintro rfl; contradiction), smul_neg, smul_neg]
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_mul, mul_add, mul_add, cross, ih,
      Matrix.smul_mul, Matrix.mul_smul, h.sq, smul_smul, ← sq, smul_neg, neg_smul, neg_smul,
      add_smul]
    abel

variable [Fintype α]

def pencil (A : α → Mat ι) : (ℝ × (α → ℝ)) →ₗ[ℝ] Mat ι where
  toFun x := x.1 • 1 + ∑ i, x.2 i • A i
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' r x := by
    simp [smul_add, Finset.smul_sum, smul_smul]

lemma pencil_det {A : α → Mat ι} (h : Frame A) (x : ℝ × (α → ℝ)) (hx : x ≠ 0) :
    (pencil A x).det ≠ 0 := by
  have hq : x.1 ^ 2 + ∑ i, x.2 i ^ 2 ≠ 0 := by
    intro hz
    have hsum : 0 ≤ ∑ i, x.2 i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have z : ∑ i, x.2 i ^ 2 = 0 := by nlinarith [sq_nonneg x.1]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (f := fun i => x.2 i ^ 2) (fun i _ => sq_nonneg _)).mp z
    apply hx
    ext i
    · change x.1 = 0
      nlinarith
    · exact sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))
  let S := ∑ i, x.2 i • A i
  have hmul : pencil A x * (x.1 • 1 - S) =
      (x.1 ^ 2 + ∑ i, x.2 i ^ 2) • (1 : Mat ι) := by
    change (x.1 • 1 + S) * _ = _
    rw [add_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul,
      smul_smul, ← sq, Matrix.smul_mul, one_mul, Matrix.mul_smul, mul_one,
      show S * S = _ from sum_square h x.2 Finset.univ, neg_smul, add_smul]
    abel
  apply_fun Matrix.det at hmul
  rw [det_mul, det_smul, det_one, mul_one] at hmul
  intro hz
  rw [hz, zero_mul] at hmul
  exact pow_ne_zero _ hq hmul.symm

lemma lower_frame {n : ℕ} (hn : 0 < n) {A : α → Mat (Fin n)} (h : Frame A) :
    1 + Fintype.card α ≤ rho n := by
  have : NeZero n := ⟨hn.ne'⟩
  have hinj : Function.Injective (pencil A) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    exact pencil_det h x hne (by rw [hx, det_zero])
  apply le_csSup
  · refine ⟨finrank ℝ (Mat (Fin n)), ?_⟩
    rintro d ⟨W, _, rfl⟩
    exact W.finrank_le
  refine ⟨LinearMap.range (pencil A), ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ hx
    exact pencil_det h x (by rintro rfl; simp at hx)
  · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_self,
      Module.finrank_pi]

end RH381253
end

open Matrix Module OMA.S_mo_381253
open scoped Kronecker
noncomputable section
namespace RH381253

def Realizes (n d : ℕ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (A : α → Mat (Fin n)), Frame A ∧ 1 + Fintype.card α = d

lemma realize {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    {A : α → Mat ι} (h : Frame A) {n d : ℕ}
    (hn : Fintype.card ι = n) (hd : 1 + Fintype.card α = d) : Realizes n d := by
  let e := Matrix.reindexAlgEquiv ℝ ℝ (Fintype.equivFinOfCardEq hn)
  refine ⟨α, inferInstance, fun i => e (A i), ⟨?_, ?_⟩, hd⟩
  · intro i
    rw [← map_mul, h.sq, map_neg, map_one]
  · intro i j hij
    rw [← map_mul, ← map_mul, h.anti i j hij, map_neg]

lemma Realizes.lower {n d : ℕ} (h : Realizes n d) (hn : 0 < n) : d ≤ rho n := by
  obtain ⟨α, _, A, hA, rfl⟩ := h
  exact lower_frame hn hA

lemma Realizes.scale {n d : ℕ} (h : Realizes n d) (k : ℕ) : Realizes (n * k) d := by
  obtain ⟨α, _, A, hA, rfl⟩ := h
  exact realize (frame_kron (κ := Fin k) hA) (by simp) rfl

set_option synthInstance.maxSize 4096 in
lemma Realizes.period {n d : ℕ} (h : Realizes n d) : Realizes (16 * n) (d + 8) := by
  obtain ⟨α, _, A, hA, rfl⟩ := h
  apply realize (bott hA)
  · simp [Four, Two]
    omega
  · simp
    omega

set_option synthInstance.maxSize 4096 in
lemma initial (b : ℕ) (hb : b < 4) : Realizes (2 ^ b) (2 ^ b) := by
  interval_cases b
  · exact realize (empty_frame (ι := Unit)) (by simp) (by simp)
  · exact realize (extend_frame (empty_frame (ι := Unit)) (empty_frame (ι := Unit))
      (by intro i; exact Fin.elim0 i)) (by simp) (by simp)
  · exact realize left_frame (by simp [Four, Two]) (by simp)
  · exact realize seven_frame (by simp [Four, Two]) (by simp)

lemma period_size (a b : ℕ) :
    2 ^ (4 * (a + 1) + b) = 16 * (2 : ℕ) ^ (4 * a + b) := by
  rw [show 4 * (a + 1) + b = 4 + (4 * a + b) by omega, pow_add]
  rfl

lemma realize_all (a b : ℕ) (hb : b < 4) :
    Realizes (2 ^ (4 * a + b)) (8 * a + 2 ^ b) := by
  induction a with
  | zero => simpa using initial b hb
  | succ a ih =>
    rw [period_size, show 8 * (a + 1) + 2 ^ b = 8 * a + 2 ^ b + 8 by omega]
    exact ih.period

theorem lower (a b k : ℕ) (hb : b < 4) (hk : 0 < k) :
    8 * a + 2 ^ b ≤ rho (2 ^ (4 * a + b) * k) :=
  ((realize_all a b hb).scale k).lower (by positivity)

lemma decompose {n : ℕ} (hn : 1 ≤ n) :
    ∃ a b k : ℕ, b < 4 ∧ Odd k ∧ n = 2 ^ (4 * a + b) * k := by
  obtain ⟨v, k, hk, he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  exact ⟨v / 4, v % 4, k, by omega, hk, by rw [Nat.div_add_mod, he]⟩

def rh (n : ℕ) : ℕ := 8 * (n.factorization 2 / 4) + 2 ^ (n.factorization 2 % 4)

lemma odd_ne_zero {k : ℕ} (h : Odd k) : k ≠ 0 := by
  obtain ⟨j, rfl⟩ := h
  omega

lemma rh_eval (a b k : ℕ) (hb : b < 4) (hk : Odd k) :
    rh (2 ^ (4 * a + b) * k) = 8 * a + 2 ^ b := by
  have hfac : (2 ^ (4 * a + b) * k).factorization 2 = 4 * a + b := by
    rw [Nat.factorization_mul (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) (odd_ne_zero hk), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hk.not_two_dvd_nat, add_zero,
      Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self Nat.prime_two]
    simp
  unfold rh
  rw [hfac, show (4 * a + b) / 4 = a by omega, show (4 * a + b) % 4 = b by omega]

theorem rh_le_rho (n : ℕ) (hn : 1 ≤ n) : rh n ≤ rho n := by
  obtain ⟨a, b, k, hb, hk, rfl⟩ := decompose hn
  rw [rh_eval a b k hb hk]
  exact lower a b k hb (Nat.pos_of_ne_zero (odd_ne_zero hk))

theorem rh_period (n : ℕ) (hn : 1 ≤ n) : rh (16 * n) = rh n + 8 := by
  obtain ⟨a, b, k, hb, hk, rfl⟩ := decompose hn
  rw [rh_eval a b k hb hk, ← mul_assoc, ← period_size, rh_eval (a + 1) b k hb hk]
  omega

end RH381253
end

open Matrix Module OMA.S_mo_381253
noncomputable section
namespace RH381253

abbrev Vec (n : ℕ) := Fin n → ℝ

structure OddFamily (m n : ℕ) where
  f : Vec (m + 1) → Mat (Fin n)
  cont : Continuous f
  odd : ∀ x, f (-x) = -f x
  regular : ∀ x, x ≠ 0 → (f x).det ≠ 0

variable {n m : ℕ}

lemma family_of_space {W : Submodule ℝ (Mat (Fin n))}
    (h : Nonsingular n W) (hd : m < finrank ℝ W) : Nonempty (OddFamily m n) := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (Nat.succ_le_of_lt hd)
  let L : Vec (m + 1) →ₗ[ℝ] W :=
    { toFun := fun x => ∑ i, x i • v i
      map_add' := by intro x y; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro r x; simp [Finset.smul_sum, smul_smul] }
  refine ⟨⟨W.subtype.comp L, (W.subtype.comp L).continuous_of_finiteDimensional,
    fun x => map_neg _ x, ?_⟩⟩
  intro x hx
  apply h _ (L x).property
  intro hz
  have hz' : L x = 0 := Subtype.ext hz
  exact hx (funext ((Fintype.linearIndependent_iff.mp hv) x hz'))

lemma rho_le_of_no_family (h : IsEmpty (OddFamily m n)) : rho n ≤ m := by
  apply csSup_le'
  rintro _ ⟨W, hW, rfl⟩
  by_contra! hd
  exact h.false (family_of_space hW hd).some

lemma dim_le_size (hn : 1 ≤ n) {W : Submodule ℝ (Mat (Fin n))}
    (h : Nonsingular n W) : finrank ℝ W ≤ n := by
  let v : Vec n := fun _ => 1
  have hv : v ≠ 0 := by
    intro hz
    have := congrFun hz ⟨0, hn⟩
    exact one_ne_zero (α := ℝ) this
  let L : W →ₗ[ℝ] Vec n :=
    { toFun := fun A => A.val *ᵥ v
      map_add' := by intro A B; exact Matrix.add_mulVec _ _ _
      map_smul' := by intro r A; exact Matrix.smul_mulVec _ _ _ }
  have hi : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro A hz
    by_contra hne
    have hu := (Matrix.isUnit_iff_isUnit_det A.val).mpr
      (isUnit_iff_ne_zero.mpr (h _ A.property (fun he => hne (Subtype.ext he))))
    apply hv
    apply Matrix.mulVec_injective_iff_isUnit.mpr hu
    rw [Matrix.mulVec_zero]
    exact hz
  simpa [Vec] using LinearMap.finrank_le_finrank_of_injective hi

theorem rho_le_size (hn : 1 ≤ n) : rho n ≤ n := by
  apply csSup_le'
  rintro _ ⟨W, hW, rfl⟩
  exact dim_le_size hn hW

lemma OddFamily.even (M : OddFamily 1 n) : Even n := by
  by_contra ho
  have hodd : Odd n := Nat.not_even_iff_odd.mp ho
  let x : ℝ → Vec 2 := fun t => ![Real.cos t, Real.sin t]
  have hc : Continuous x := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact Real.continuous_cos
    · exact Real.continuous_sin
  have hn : ∀ t, x t ≠ 0 := by
    intro t ht
    have hc' : Real.cos t = 0 := congrFun ht 0
    have hs' : Real.sin t = 0 := congrFun ht 1
    have := Real.sin_sq_add_cos_sq t
    simp [hc', hs'] at this
  have hx : x Real.pi = -x 0 := by
    funext i
    fin_cases i <;> simp [x]
  let g := fun t => (M.f (x t)).det
  have hg : Continuous g := (M.cont.comp hc).matrix_det
  have he : g Real.pi = -g 0 := by
    dsimp [g]
    rw [hx, M.odd, Matrix.det_neg, Fintype.card_fin, hodd.neg_one_pow, neg_one_mul]
  have hz : (0 : ℝ) ∈ Set.range g := by
    rcases le_total (g 0) 0 with h | h
    · exact intermediate_value_univ 0 Real.pi hg ⟨h, by linarith⟩
    · exact intermediate_value_univ Real.pi 0 hg ⟨by linarith, h⟩
  obtain ⟨t, ht⟩ := hz
  exact M.regular (x t) (hn t) ht

theorem rho_le_one (h : Odd n) : rho n ≤ 1 :=
  rho_le_of_no_family ⟨fun M => (Nat.not_even_iff_odd.mpr h) M.even⟩

end RH381253
end

open Matrix
noncomputable section
namespace RH381253

abbrev Sphere (m : ℕ) := {x : Vec (m + 1) // ∑ i, x i ^ 2 = 1}
abbrev RP (m : ℕ) := Quot (fun x y : Sphere m => x.val = -y.val)
abbrev Rows (m n : ℕ) := Fin (m + 1) × Fin n

variable {m n : ℕ}

lemma sphere_ne (x : Sphere m) : x.val ≠ 0 := by
  intro hz
  have := x.property
  simp [hz] at this

def projAt (n : ℕ) (x : Sphere m) : Mat (Rows m n) :=
  Matrix.of fun i j => x.val i.1 * x.val j.1 * (1 : Mat (Fin n)) i.2 j.2

def proj (m n : ℕ) : RP m → Mat (Rows m n) :=
  Quot.lift (projAt n) (by
    intro x y h
    ext
    change x.val = -y.val at h
    simp [projAt, h])

lemma proj_cont (m n : ℕ) : Continuous (proj m n) := by
  apply continuous_quot_lift
  apply continuous_matrix
  intro i j
  exact (((continuous_apply i.1).comp continuous_subtype_val).mul
    ((continuous_apply j.1).comp continuous_subtype_val)).mul continuous_const

def Trivial (m n : ℕ) : Prop :=
  ∃ (B : RP m → Matrix (Rows m n) (Fin n) ℝ)
    (C : RP m → Matrix (Fin n) (Rows m n) ℝ),
    Continuous B ∧ Continuous C ∧ (∀ p, B p * C p = proj m n p) ∧ (∀ p, C p * B p = 1)

namespace OddFamily

variable (M : OddFamily m n)

lemma unit_det (x : Sphere m) : IsUnit (M.f x.val).det :=
  isUnit_iff_ne_zero.mpr (M.regular _ (sphere_ne x))

lemma inv_cont : Continuous (fun x : Sphere m => (M.f x.val)⁻¹) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hi : ContinuousAt Inv.inv (M.f x.val) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (M.regular _ (sphere_ne x))
  exact (hi.comp (M.cont.continuousAt (x := x.val))).comp
    (continuous_subtype_val.continuousAt (x := x))

def forwardAt (x : Sphere m) : Matrix (Rows m n) (Fin n) ℝ :=
  Matrix.of fun i j => x.val i.1 * M.f x.val i.2 j

def reverseAt (x : Sphere m) : Matrix (Fin n) (Rows m n) ℝ :=
  Matrix.of fun i j => x.val j.1 * (M.f x.val)⁻¹ i j.2

def forward : RP m → Matrix (Rows m n) (Fin n) ℝ :=
  Quot.lift M.forwardAt (by
    intro x y h
    change x.val = -y.val at h
    ext
    simp [forwardAt, h, M.odd])

def reverse : RP m → Matrix (Fin n) (Rows m n) ℝ :=
  Quot.lift M.reverseAt (by
    intro x y h
    change x.val = -y.val at h
    have hi : (-M.f y.val)⁻¹ = -(M.f y.val)⁻¹ :=
      Matrix.inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul _ (M.unit_det y)])
    ext
    simp [reverseAt, h, M.odd, hi])

lemma forward_cont : Continuous M.forward := by
  apply continuous_quot_lift
  apply continuous_matrix
  intro i j
  exact ((continuous_apply i.1).comp continuous_subtype_val).mul
    ((M.cont.comp continuous_subtype_val).matrix_elem i.2 j)

lemma reverse_cont : Continuous M.reverse := by
  apply continuous_quot_lift
  apply continuous_matrix
  intro i j
  exact ((continuous_apply j.1).comp continuous_subtype_val).mul (M.inv_cont.matrix_elem i j.2)

lemma forward_reverse (p : RP m) : M.forward p * M.reverse p = proj m n p := by
  induction p using Quot.ind with
  | _ x =>
    change M.forwardAt x * M.reverseAt x = projAt n x
    ext i j
    simp only [Matrix.mul_apply, forwardAt, reverseAt, projAt, Matrix.of_apply]
    rw [← Matrix.mul_nonsing_inv (M.f x.val) (M.unit_det x), Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring

lemma reverse_forward (p : RP m) : M.reverse p * M.forward p = 1 := by
  induction p using Quot.ind with
  | _ x =>
    change M.reverseAt x * M.forwardAt x = 1
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    calc
      _ = ∑ a, x.val a ^ 2 * ((M.f x.val)⁻¹ * M.f x.val) i j := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Matrix.mul_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        simp only [reverseAt, forwardAt, Matrix.of_apply]
        ring
      _ = _ := by rw [← Finset.sum_mul, x.property, one_mul, nonsing_inv_mul _ (M.unit_det x)]

include M in
theorem trivialization : Trivial m n :=
  ⟨M.forward, M.reverse, M.forward_cont, M.reverse_cont, M.forward_reverse, M.reverse_forward⟩

end OddFamily
end RH381253
end

open OMA.S_mo_381253
noncomputable section
namespace RH381253

def Thresholds : Prop :=
  ∀ a b n : ℕ, 0 < a → b < 4 → 0 < n →
    Trivial (8 * a + 2 ^ b) n → 2 ^ (4 * a + b + 1) ∣ n

lemma exact_valuation (e k : ℕ) (hk : Odd k) :
    ¬2 ^ (e + 1) ∣ 2 ^ e * k := by
  rw [pow_succ, Nat.mul_dvd_mul_iff_left (by positivity : 0 < (2 : ℕ) ^ e)]
  exact hk.not_two_dvd_nat

lemma upper_at_threshold (ht : Thresholds) (a b k : ℕ)
    (ha : 0 < a) (hb : b < 4) (hk : Odd k) :
    rho (2 ^ (4 * a + b) * k) ≤ 8 * a + 2 ^ b := by
  apply rho_le_of_no_family
  constructor
  intro M
  have hk' := Nat.pos_of_ne_zero (odd_ne_zero hk)
  exact exact_valuation (4 * a + b) k hk
    (ht a b _ ha hb (by positivity) M.trivialization)

theorem upper_multiple (ht : Thresholds) (n : ℕ) (hn : 1 ≤ n) :
    rho (16 * n) ≤ rh (16 * n) := by
  obtain ⟨a, b, k, hb, hk, rfl⟩ := decompose hn
  rw [← mul_assoc, ← period_size, rh_eval (a + 1) b k hb hk]
  exact upper_at_threshold ht _ _ _ (by omega) hb hk

theorem conditional (ht : Thresholds) : type_of% @OMA.S_mo_381253.main := by
  intro n hn
  calc
    rho (16 * n) ≤ rh (16 * n) := upper_multiple ht n hn
    _ = rh n + 8 := rh_period n hn
    _ ≤ rho n + 8 := Nat.add_le_add_right (rh_le_rho n hn) 8

theorem rho_odd {n : ℕ} (hn : Odd n) : rho n = 1 := by
  apply le_antisymm (rho_le_one hn)
  simpa using lower 0 0 n (by decide) (Nat.pos_of_ne_zero (odd_ne_zero hn))

theorem small (b : ℕ) (hb : b < 4) : rho (2 ^ b) = 2 ^ b :=
  le_antisymm (rho_le_size (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero b (by decide : (2 : ℕ) ≠ 0)))) ((initial b hb).lower (by positivity))

end RH381253
end

open Matrix
open scoped Kronecker
noncomputable section
namespace RH381253

variable {ι κ α β γ : Type} [Fintype ι] [DecidableEq ι]

structure SkewFrame (A : α → Mat ι) : Prop extends Frame A where
  skew : ∀ i, (A i)ᵀ = -(A i)

lemma left_skew : SkewFrame left := by
  refine ⟨left_frame, ?_⟩
  intro i
  fin_cases i <;> simp [left, twist, swap, splitSign, fromBlocks_transpose, fromBlocks_neg]

lemma right_skew : SkewFrame right := by
  refine ⟨right_frame, ?_⟩
  intro i
  fin_cases i <;> simp [right, twist, swap, splitSign, fromBlocks_transpose, fromBlocks_neg]

lemma empty_skew : SkewFrame (empty ι) := ⟨empty_frame, fun i => Fin.elim0 i⟩

lemma extend_skew {A : α → Mat ι} {B : β → Mat ι}
    (hA : SkewFrame A) (hB : SkewFrame B) (h : ∀ i j, A i * B j = B j * A i) :
    SkewFrame (extend A B) := by
  refine ⟨extend_frame hA.toFrame hB.toFrame h, ?_⟩
  rintro (_ | (i | j)) <;>
    simp [extend, twist, swap, splitSign, fromBlocks_transpose, fromBlocks_neg, hA.skew, hB.skew]

lemma seven_skew : SkewFrame (extend left right) :=
  extend_skew left_skew right_skew commute_lr

omit [Fintype ι] [DecidableEq ι] in
lemma transp_kron (A : Mat ι) (B : Mat κ) : (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := rfl

variable [Fintype κ] [DecidableEq κ]

lemma skew_kron {A : α → Mat ι} (h : SkewFrame A) :
    SkewFrame (fun i => A i ⊗ₖ (1 : Mat κ)) := by
  refine ⟨frame_kron h.toFrame, fun i => ?_⟩
  rw [transp_kron, h.skew, transpose_one, neg_kron]

lemma kron_skew {A : α → Mat ι} (h : SkewFrame A) :
    SkewFrame (fun i => (1 : Mat κ) ⊗ₖ A i) := by
  refine ⟨kron_frame h.toFrame, fun i => ?_⟩
  rw [transp_kron, h.skew, transpose_one, kron_neg]

def twice (A : Mat ι) : Mat (ι ⊕ ι) := fromBlocks A 0 0 A

lemma twice_skew {A : α → Mat ι} (h : SkewFrame A) :
    SkewFrame (fun i => twice (A i)) := by
  refine ⟨⟨fun i => ?_, fun i j hij => ?_⟩, fun i => ?_⟩
  · simp [twice, fromBlocks_multiply, h.sq, negId]
  · simp [twice, fromBlocks_multiply, h.anti i j hij, fromBlocks_neg]
  · simp [twice, fromBlocks_transpose, h.skew, fromBlocks_neg]

lemma twice_commute (A : α → Mat ι) (B : β → Mat ι) (C : Mat ι)
    (ha : ∀ i, A i * C = C * A i) (hb : ∀ i, B i * C = C * B i) :
    ∀ i, extend A B i * twice C = twice C * extend A B i := by
  rintro (_ | (i | j)) <;>
    simp [twice, extend, twist, swap, splitSign, fromBlocks_multiply, ha, hb]

lemma separate (A : Mat ι) (B : Mat κ) :
    (A ⊗ₖ (1 : Mat κ)) * ((1 : Mat ι) ⊗ₖ B) =
      ((1 : Mat ι) ⊗ₖ B) * (A ⊗ₖ (1 : Mat κ)) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, one_mul, mul_one]

def Paired (β : Type) (t s : ℕ) : Prop :=
  ∃ (ι α : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Fintype α)
    (A : α → Mat ι) (B : β → Mat ι), SkewFrame A ∧ SkewFrame B ∧
    (∀ i j, A i * B j = B j * A i) ∧ Fintype.card α = t ∧ Fintype.card ι = s

set_option synthInstance.maxSize 4096 in
lemma Paired.step {t s : ℕ} (h : Paired β t s) : Paired β (t + 8) (16 * s) := by
  obtain ⟨ι, α, _, _, _, A, B, ha, hb, hc, rfl, rfl⟩ := h
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, _, _,
    extend_skew (skew_kron seven_skew) (kron_skew ha) (fun i j => separate _ _),
    twice_skew (kron_skew hb), ?_, ?_, ?_⟩
  · intro i j
    refine twice_commute _ _ _ (fun k => separate _ _) (fun k => ?_) i
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hc]
  · simp
    omega
  · simp [Four, Two]
    omega

lemma Paired.iterate {t s : ℕ} (h : Paired β t s) (a : ℕ) :
    Paired β (8 * a + t) (16 ^ a * s) := by
  induction a with
  | zero => simpa using h
  | succ a ih =>
    rw [show 8 * (a + 1) + t = 8 * a + t + 8 by omega, pow_succ', mul_assoc]
    exact ih.step

structure Spinor (G : α → Mat ι) (U : Mat ι) (B : β → Mat ι) : Prop where
  gen : SkewFrame G
  symm : Uᵀ = U
  sq : U * U = 1
  tr : U.trace = 0
  anti : ∀ i, G i * U = -(U * G i)
  aux : SkewFrame B
  central : ∀ i j, G i * B j = B j * G i
  even : ∀ j, U * B j = B j * U

def HasSpin (β : Type) (t s : ℕ) : Prop :=
  ∃ (ι α : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Fintype α)
    (G : α → Mat ι) (U : Mat ι) (B : β → Mat ι),
    Spinor G U B ∧ Fintype.card α = t ∧ Fintype.card ι = s

lemma Paired.grade {t s : ℕ} (h : Paired β t s) : HasSpin β (t + 1) (2 * s) := by
  obtain ⟨ι, α, _, _, _, A, B, ha, hb, hc, rfl, rfl⟩ := h
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, extend A (empty ι),
    splitSign 1, fun j => twice (B j), ⟨extend_skew ha empty_skew (fun _ j => Fin.elim0 j),
    ?_, ?_, ?_, ?_, twice_skew hb, ?_, ?_⟩, by simp, by simp [two_mul]⟩
  · simp [splitSign, fromBlocks_transpose]
  · simp [splitSign, fromBlocks_multiply, fromBlocks_one]
  · simp [trace, diag, splitSign, Fintype.sum_sum_type]
  · rintro (_ | (i | j))
    · simp [extend, twist, splitSign, fromBlocks_multiply, fromBlocks_neg]
    · simp [extend, swap, splitSign, fromBlocks_multiply, fromBlocks_neg]
    · exact Fin.elim0 j
  · intro i j
    exact twice_commute _ _ _ (fun k => hc k j) (fun k => Fin.elim0 k) i
  · intro j
    simp [twice, splitSign, fromBlocks_multiply]

set_option synthInstance.maxSize 4096 in
theorem spin_eight (a : ℕ) : HasSpin (Fin 0) (8 * (a + 1)) (16 ^ (a + 1)) := by
  have h : Paired (Fin 0) 7 8 :=
    ⟨_, _, inferInstance, inferInstance, inferInstance, _, _, seven_skew, empty_skew,
      fun _ j => Fin.elim0 j, by simp, by simp [Four, Two]⟩
  convert (h.iterate a).grade using 1 <;> ring

theorem spin_four (a : ℕ) : HasSpin (Fin 3) (8 * a + 4) (8 * 16 ^ a) := by
  have h : Paired (Fin 3) 3 4 :=
    ⟨_, _, inferInstance, inferInstance, inferInstance, _, _, left_skew, right_skew,
      commute_lr, by simp, by simp [Four, Two]⟩
  convert (h.iterate a).grade using 1; ring

end RH381253
end

open Matrix Module
noncomputable section
namespace RH381253

variable {E : Type} [AddCommGroup E] [Module ℝ E]

lemma four_dvd_rank (I J : End ℝ E) (hi : I * I = -1) (hj : J * J = -1)
    (hij : J * I = -(I * J)) : 4 ∣ finrank ℝ E := by
  let b : QuaternionAlgebra.Basis (End ℝ E) (-1 : ℝ) 0 (-1) :=
    ⟨I, J, I * J, by simp [hi], by simp [hj], rfl, by simp [hij]⟩
  let f : Quaternion ℝ →ₐ[ℝ] End ℝ E := b.liftHom
  let : Module (Quaternion ℝ) E := Module.compHom E f.toRingHom
  let : IsScalarTower ℝ (Quaternion ℝ) E := ⟨by
    intro r q v
    change f (r • q) v = r • f q v
    rw [map_smul]
    rfl⟩
  have hd := Module.finrank_dvd_finrank_right ℝ (Quaternion ℝ) E
  rwa [Quaternion.finrank_eq_four] at hd

lemma four_dvd_stable (I J : End ℝ E) (hi : I * I = -1) (hj : J * J = -1)
    (hij : J * I = -(I * J)) (W : Submodule ℝ E)
    (si : ∀ x ∈ W, I x ∈ W) (sj : ∀ x ∈ W, J x ∈ W) : 4 ∣ finrank ℝ W := by
  apply four_dvd_rank (I.restrict si) (J.restrict sj)
  · ext x
    exact DFunLike.congr_fun hi x.val
  · ext x
    exact DFunLike.congr_fun hj x.val
  · ext x
    exact DFunLike.congr_fun hij x.val

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma Frame.rank {B : Fin 3 → Mat ι} (h : Frame B) (W : Submodule ℝ (ι → ℝ))
    (hw : ∀ i x, x ∈ W → B i *ᵥ x ∈ W) : 4 ∣ finrank ℝ W := by
  let e : Mat ι ≃ₐ[ℝ] End ℝ (ι → ℝ) := Matrix.toLinAlgEquiv'
  apply four_dvd_stable (e (B 0)) (e (B 1)) _ _ _ W (hw 0) (hw 1)
  · rw [← map_mul, h.sq, map_neg, map_one]
  · rw [← map_mul, h.sq, map_neg, map_one]
  · rw [← map_mul, ← map_mul, h.anti 1 0 (by decide), map_neg]

def negativePart (P T : Mat ι) : Submodule ℝ (ι → ℝ) :=
  LinearMap.ker (P - 1).mulVecLin ⊓ LinearMap.ker (T + 1).mulVecLin

lemma mem_negativePart (P T : Mat ι) (x : ι → ℝ) :
    x ∈ negativePart P T ↔ P *ᵥ x = x ∧ T *ᵥ x = -x := by
  simp [negativePart, LinearMap.mem_ker, sub_eq_zero, eq_neg_iff_add_eq_zero]

lemma negative_stable (P T C : Mat ι) (hp : P * C = C * P) (ht : T * C = C * T)
    (x : ι → ℝ) (hx : x ∈ negativePart P T) : C *ᵥ x ∈ negativePart P T := by
  rw [mem_negativePart] at hx ⊢
  rw [mulVec_mulVec, mulVec_mulVec, hp, ht, ← mulVec_mulVec, ← mulVec_mulVec,
    hx.1, hx.2, mulVec_neg]
  exact ⟨rfl, rfl⟩

def negRank (P T : Mat ι) := finrank ℝ (negativePart P T)

lemma negRank_four {B : Fin 3 → Mat ι} (h : Frame B) (P T : Mat ι)
    (hp : ∀ i, P * B i = B i * P) (ht : ∀ i, T * B i = B i * T) :
    4 ∣ negRank P T :=
  h.rank _ (fun i => negative_stable P T _ (hp i) (ht i))

def indexDiff (Q T P R : Mat ι) : ℤ := (negRank Q T : ℤ) - (negRank P R : ℤ)

lemma indexDiff_four {B : Fin 3 → Mat ι} (h : Frame B) (Q T P R : Mat ι)
    (hq : ∀ i, Q * B i = B i * Q) (ht : ∀ i, T * B i = B i * T)
    (hp : ∀ i, P * B i = B i * P) (hr : ∀ i, R * B i = B i * R) :
    4 ∣ indexDiff Q T P R := by
  apply dvd_sub
  · exact_mod_cast negRank_four h Q T hq ht
  · exact_mod_cast negRank_four h P R hp hr

open scoped Kronecker

variable {α β κ : Type} [Fintype κ] [DecidableEq κ]

lemma Spinor.tensor {G : α → Mat ι} {U : Mat ι} {B : β → Mat ι} (h : Spinor G U B) :
    Spinor (fun i => G i ⊗ₖ (1 : Mat κ)) (U ⊗ₖ (1 : Mat κ))
      (fun i => B i ⊗ₖ (1 : Mat κ)) := by
  refine ⟨skew_kron h.gen, ?_, ?_, ?_, ?_, skew_kron h.aux, ?_, ?_⟩
  · rw [transp_kron, h.symm, transpose_one]
  · rw [← mul_kronecker_mul, h.sq, one_mul, one_kronecker_one]
  · rw [trace_kronecker, h.tr, zero_mul]
  · intro i
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, h.anti, neg_kron]
  · intro i j
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, h.central]
  · intro j
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, h.even]

lemma HasSpin.tensor {t s : ℕ} (h : HasSpin β t s) (n : ℕ) :
    HasSpin β t (s * n) := by
  obtain ⟨ι, α, _, _, _, G, U, B, H, rfl, rfl⟩ := h
  exact ⟨_, _, inferInstance, inferInstance, inferInstance, _, _, _, H.tensor (κ := Fin n),
    rfl, by simp⟩

end RH381253
end

open Matrix
open scoped Kronecker
noncomputable section
namespace RH381253

variable {X Y α β : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype α]

structure Lattice (R Q : Mat X) (Z : α → Mat X) : Prop where
  refl : R * R = 1
  sym : Rᵀ = R
  mass : Qᵀ = Q
  skew : ∀ i, (Z i)ᵀ = -(Z i)
  even : R * Q = Q * R
  odd : ∀ i, R * Z i = -(Z i * R)
  commute : ∀ i, Q * Z i = Z i * Q
  pair : ∀ i j, Z i * Z j = Z j * Z i
  square : ∑ i, Z i * Z i = Q * Q - Q
  tr : R.trace = 2 ^ Fintype.card α
  weighted : (R * Q).trace = 1

structure Axis (r q z h : Mat Y) : Prop where
  refl : r * r = 1
  sym : rᵀ = r
  mass : qᵀ = q
  skew : zᵀ = -z
  even : r * q = q * r
  odd : r * z = -(z * r)
  commute : q * z = z * q
  square : z * z = q * q - q
  tr : r.trace = 2
  weighted : (r * q).trace = 1
  root : h * h = q
  rsym : hᵀ = h
  reven : r * h = h * r
  rcomm : q * h = h * q
  rz : z * h = h * z

def stepZ (Q : Mat X) (Z : α → Mat X) (z h : Mat Y) : Option α → Mat (X × Y)
  | none => Q ⊗ₖ z
  | some i => Z i ⊗ₖ h

omit [Fintype α] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
lemma sum_kron (A : α → Mat X) (B : Mat Y) (s : Finset α) :
    ∑ i ∈ s, A i ⊗ₖ B = (∑ i ∈ s, A i) ⊗ₖ B := by
  ext
  simp [Matrix.sum_apply, Finset.sum_mul]

omit [Fintype α] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
lemma kron_sum (A : Mat X) (B : α → Mat Y) (s : Finset α) :
    ∑ i ∈ s, A ⊗ₖ B i = A ⊗ₖ (∑ i ∈ s, B i) := by
  ext
  simp [Matrix.sum_apply, Finset.mul_sum]

lemma Lattice.step {R Q : Mat X} {Z : α → Mat X} {r q z h : Mat Y}
    (a : Lattice R Q Z) (b : Axis r q z h) :
    Lattice (R ⊗ₖ r) (Q ⊗ₖ q) (stepZ Q Z z h) := by
  constructor
  · rw [← mul_kronecker_mul, a.refl, b.refl, one_kronecker_one]
  · rw [transp_kron, a.sym, b.sym]
  · rw [transp_kron, a.mass, b.mass]
  · rintro (_ | i)
    · rw [stepZ, transp_kron, a.mass, b.skew, kron_neg]
    · rw [stepZ, transp_kron, a.skew, b.rsym, neg_kron]
  · rw [← mul_kronecker_mul, ← mul_kronecker_mul, a.even, b.even]
  · rintro (_ | i)
    · rw [stepZ, ← mul_kronecker_mul, ← mul_kronecker_mul, a.even, b.odd, kron_neg]
    · rw [stepZ, ← mul_kronecker_mul, ← mul_kronecker_mul, a.odd, b.reven, neg_kron]
  · rintro (_ | i)
    · rw [stepZ, ← mul_kronecker_mul, ← mul_kronecker_mul, b.commute]
    · rw [stepZ, ← mul_kronecker_mul, ← mul_kronecker_mul, a.commute, b.rcomm]
  · rintro (_ | i) (_ | j)
    · rfl
    · rw [stepZ, stepZ, ← mul_kronecker_mul, ← mul_kronecker_mul, a.commute, b.rz]
    · rw [stepZ, stepZ, ← mul_kronecker_mul, ← mul_kronecker_mul, a.commute, b.rz]
    · rw [stepZ, stepZ, ← mul_kronecker_mul, ← mul_kronecker_mul, a.pair i j]
  · rw [Fintype.sum_option]
    simp only [stepZ, ← mul_kronecker_mul, b.square, b.root]
    rw [sum_kron, a.square]
    simp only [sub_eq_add_neg, add_kronecker, kronecker_add, neg_kron, kron_neg]
    abel
  · rw [trace_kronecker, a.tr, b.tr, Fintype.card_option, pow_succ]
  · rw [← mul_kronecker_mul, trace_kronecker, a.weighted, b.weighted, one_mul]

lemma lattice_unit : Lattice (1 : Mat Unit) 1 (empty Unit) := by
  constructor <;> simp

abbrev Cube (Y : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => Cube Y n × Y

abbrev Directions : ℕ → Type
  | 0 => Fin 0
  | n + 1 => Option (Directions n)

instance cubeFinite (n : ℕ) : Fintype (Cube Y n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => exact inferInstanceAs (Fintype (Cube Y n × Y))

instance cubeEq (n : ℕ) : DecidableEq (Cube Y n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ n ih => exact inferInstanceAs (DecidableEq (Cube Y n × Y))

instance dirFinite (n : ℕ) : Fintype (Directions n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype (Fin 0))
  | succ n ih => exact inferInstanceAs (Fintype (Option (Directions n)))

lemma card_dir (n : ℕ) : Fintype.card (Directions n) = n := by
  induction n with
  | zero => exact Fintype.card_fin 0
  | succ n ih =>
    change Fintype.card (Option (Directions n)) = _
    rw [Fintype.card_option, ih]

def powerGrid (A : Mat Y) : (n : ℕ) → Mat (Cube Y n)
  | 0 => (1 : Mat Unit)
  | n+1 => powerGrid A n ⊗ₖ A

def gradGrid (q z h : Mat Y) : (n : ℕ) → Directions n → Mat (Cube Y n)
  | 0 => empty Unit
  | n+1 => stepZ (powerGrid q n) (gradGrid q z h n) z h

theorem Axis.grid {r q z h : Mat Y} (b : Axis r q z h) (n : ℕ) :
    Lattice (powerGrid r n) (powerGrid q n) (gradGrid q z h n) := by
  induction n with
  | zero => exact lattice_unit
  | succ n ih => exact ih.step b

end RH381253
end

open Matrix
open scoped MatrixOrder
noncomputable section
namespace RH381253

variable {Y : Type} [Fintype Y] [DecidableEq Y]

def avg (V : Mat Y) := (1/4 : ℝ) • (1 + 1 + V + Vᵀ)
def diff (V : Mat Y) := (1/4 : ℝ) • (V - Vᵀ)

lemma avg_nonneg (V : Mat Y) (hv : Vᵀ * V = 1) : 0 ≤ avg V := by
  have h : star (1 + V) * (1 + V) = 1 + 1 + V + Vᵀ := by
    rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_add,
      transpose_one, add_mul, mul_add Vᵀ, one_mul, mul_one, hv]
    abel
  rw [avg, ← h]
  exact smul_nonneg (by norm_num) (star_mul_self_nonneg _)

lemma root_comm (A B : Mat Y) (ha : 0 ≤ A) (h : B * A = A * B) :
    B * CFC.sqrt A = CFC.sqrt A * B := by
  have hc : Commute A B := h.symm
  have hs : star A = A := IsSelfAdjoint.of_nonneg ha
  rw [CFC.sqrt_eq_real_sqrt A ha]
  exact (hc.cfcₙ (by rw [hs]; exact hc) Real.sqrt).symm.eq

set_option maxHeartbeats 800000 in
theorem axis_of_shift (R V : Mat Y) (hr : R * R = 1) (hs : Rᵀ = R)
    (hv : Vᵀ * V = 1) (hw : V * Vᵀ = 1) (he : R * V = Vᵀ * R)
    (he' : R * Vᵀ = V * R) (ht : R.trace = 2) (hu : (R * V).trace = 0) :
    Axis R (avg V) (diff V) (CFC.sqrt (avg V)) := by
  have hp := avg_nonneg V hv
  have hq : R * avg V = avg V * R := by
    simp only [avg, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, one_mul, mul_one, he, he']
    abel
  have hz : avg V * diff V = diff V * avg V := by
    simp only [avg, diff, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, sub_mul, mul_sub,
      one_mul, mul_one, hv, hw]
    module
  refine ⟨hr, hs, ?_, ?_, hq, ?_, hz, ?_, ht, ?_, CFC.sqrt_mul_sqrt_self _ hp,
    ?_, root_comm _ _ hp hq, root_comm _ _ hp rfl, root_comm _ _ hp hz.symm⟩
  · simp only [avg, transpose_smul, transpose_add, transpose_one, transpose_transpose]
    abel
  · rw [diff, transpose_smul, transpose_sub, transpose_transpose, ← smul_neg, neg_sub]
  · simp only [diff, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, he, he']
    module
  · simp only [avg, diff, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, sub_mul, mul_sub,
      one_mul, mul_one, hv, hw]
    module
  · have hu' : (R * Vᵀ).trace = 0 := by rw [he', trace_mul_comm, hu]
    rw [avg, Matrix.mul_smul, mul_add, mul_add, mul_add, mul_one, trace_smul,
      trace_add, trace_add, trace_add, ht, hu, hu']
    norm_num
  · rw [← conjTranspose_eq_transpose_of_trivial]
    exact (CFC.sqrt_nonneg _).posSemidef.isHermitian

def act (f : Y → Y) : Mat Y := Matrix.of fun i j => if f i = j then 1 else 0

lemma act_mul (f g : Y → Y) : act f * act g = act (g ∘ f) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (f i)]
  · simp [act]
  · intro k _ hk
    simp [act, Ne.symm hk]
  · simp

omit [Fintype Y] in
lemma act_id : act (id : Y → Y) = 1 := by
  ext
  simp [act, Matrix.one_apply]

omit [Fintype Y] in
lemma act_inv (f g : Y → Y) (h : Function.LeftInverse g f) (h' : Function.RightInverse g f) :
    (act f)ᵀ = act g := by
  ext i j
  have e : f j = i ↔ g i = j := by
    constructor
    · rintro rfl
      exact h _
    · rintro rfl
      exact h' _
  simp [act, e]

abbrev CircleGrid (L : ℕ) := ZMod (2 * L)

variable (L : ℕ) [NeZero L]

def flipGrid : Mat (CircleGrid L) := act Neg.neg
def shiftGrid : Mat (CircleGrid L) := act (· + 1)

lemma flip_trace : (flipGrid L).trace = 2 := by
  have hl : (L : CircleGrid L).val = L := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := NeZero.pos L; omega)]
  have hh : (L : CircleGrid L) ≠ 0 := by
    intro h
    rw [h, ZMod.val_zero] at hl
    exact NeZero.ne L hl.symm
  have e (i : CircleGrid L) : (flipGrid L) i i =
      (if i = 0 then 1 else 0) + (if i = L then 1 else 0) := by
    have hp : 2 * i.val = 2 * L ↔ i = L := by
      rw [Nat.mul_right_inj (by decide : (2 : ℕ) ≠ 0)]
      exact ⟨fun hi => ZMod.val_injective _ (hi.trans hl.symm), by rintro rfl; exact hl⟩
    simp only [flipGrid, act, of_apply, ZMod.neg_eq_self_iff, hp]
    split_ifs <;> grind
  simp [trace, diag, e, Finset.sum_add_distrib, show (1 : ℝ) + 1 = 2 by norm_num]

lemma flip_shift_trace : (flipGrid L * shiftGrid L).trace = 0 := by
  rw [flipGrid, shiftGrid, act_mul]
  have h (i : CircleGrid L) : -i + 1 ≠ i := by
    intro he
    let f := ZMod.castHom (dvd_mul_right 2 L) (ZMod 2)
    have hf := congrArg f he
    rw [map_add, map_neg, map_one, ZMod.neg_eq_self_mod_two] at hf
    exact one_ne_zero (add_left_cancel (hf.trans (add_zero _).symm))
  simp [trace, diag, act, h]

theorem circle_axis : Axis (flipGrid L) (avg (shiftGrid L)) (diff (shiftGrid L))
    (CFC.sqrt (avg (shiftGrid L))) := by
  have hv : (shiftGrid L)ᵀ = act (fun i : CircleGrid L => i - 1) :=
    act_inv _ _ (fun i => add_sub_cancel_right i 1) (fun i => sub_add_cancel i 1)
  have hr : (flipGrid L)ᵀ = flipGrid L :=
    act_inv Neg.neg Neg.neg neg_neg neg_neg
  refine axis_of_shift _ _ ?_ hr ?_ ?_ ?_ ?_ (flip_trace L) (flip_shift_trace L)
  · rw [flipGrid, act_mul, ← act_id]
    exact congrArg act (funext neg_neg)
  · rw [hv, shiftGrid, act_mul, ← act_id]
    exact congrArg act (funext fun i => sub_add_cancel i 1)
  · rw [hv, shiftGrid, act_mul, ← act_id]
    exact congrArg act (funext fun i => add_sub_cancel_right i 1)
  · rw [hv, shiftGrid, flipGrid, act_mul, act_mul]
    apply congrArg act
    funext i
    simp [sub_eq_add_neg, add_comm]
  · rw [hv, shiftGrid, flipGrid, act_mul, act_mul]
    apply congrArg act
    funext i
    simp [sub_eq_add_neg, add_comm]

end RH381253
end

open Matrix
open scoped Kronecker
noncomputable section
namespace RH381253

variable {ι X α β : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
  [Fintype α] {R Q : Mat X} {Z : α → Mat X} {G : α → Mat ι} {U : Mat ι} {B : β → Mat ι}

def velocity (G : α → Mat ι) (Z : α → Mat X) := ∑ i, G i ⊗ₖ Z i

omit [Fintype α] [DecidableEq ι] in
lemma anti_sum_sq (A : α → Mat ι) (h : ∀ i j, i ≠ j → A i * A j = -(A j * A i))
    (s : Finset α) : (∑ i ∈ s, A i) * (∑ i ∈ s, A i) = ∑ i ∈ s, A i * A i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have cross : A i * (∑ j ∈ s, A j) = -((∑ j ∈ s, A j) * A i) := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j hj => h i j (by rintro rfl; contradiction)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_mul, mul_add, mul_add, cross, ih]
    abel

lemma velocity_sq (a : Spinor G U B) (b : Lattice R Q Z) :
    velocity G Z * velocity G Z = (1 : Mat ι) ⊗ₖ (Q - Q * Q) := by
  have h (i j : α) (hij : i ≠ j) :
      (G i ⊗ₖ Z i) * (G j ⊗ₖ Z j) = -((G j ⊗ₖ Z j) * (G i ⊗ₖ Z i)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, a.gen.anti i j hij, b.pair i j, neg_kron]
  rw [velocity, anti_sum_sq _ h]
  simp only [← mul_kronecker_mul, a.gen.sq]
  rw [kron_sum, b.square, neg_kron, ← kron_neg, neg_sub]

omit [DecidableEq X] in
lemma velocity_anti (a : Spinor G U B) (A : Mat X) (h : ∀ i, A * Z i = Z i * A) :
    velocity G Z * (U ⊗ₖ A) = -((U ⊗ₖ A) * velocity G Z) := by
  rw [velocity, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, a.anti, h, neg_kron]

def massTerm (Q : Mat X) := Q + Q - 1

def dirac (G : α → Mat ι) (U : Mat ι) (Q : Mat X) (Z : α → Mat X) :=
  U ⊗ₖ massTerm Q + (velocity G Z + velocity G Z)

lemma dirac_sq (a : Spinor G U B) (b : Lattice R Q Z) :
    dirac G U Q Z * dirac G U Q Z = 1 := by
  have ha := velocity_anti a (massTerm Q) (Z := Z) (fun i => by
    simp only [massTerm, sub_mul, add_mul, mul_sub, mul_add, one_mul, mul_one, b.commute])
  have hm : (U ⊗ₖ massTerm Q) * (U ⊗ₖ massTerm Q) =
      (1 : Mat ι) ⊗ₖ (massTerm Q * massTerm Q) := by
    rw [← mul_kronecker_mul, a.sq]
  simp only [dirac, add_mul, mul_add, ha, hm, velocity_sq a b]
  simp only [massTerm, sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one]
  simp only [sub_eq_add_neg, kronecker_add, kron_neg, one_kronecker_one]
  abel

lemma dirac_symm (a : Spinor G U B) (b : Lattice R Q Z) :
    (dirac G U Q Z)ᵀ = dirac G U Q Z := by
  simp only [dirac, massTerm, velocity, transpose_add, transpose_sub, transp_kron,
    transpose_sum, a.symm, b.mass, transpose_one, a.gen.skew, b.skew, neg_kron, kron_neg, neg_neg]

lemma dirac_reflect (a : Spinor G U B) (b : Lattice R Q Z) :
    dirac G U Q Z * (U ⊗ₖ R) = (U ⊗ₖ R) * dirac G U Q Z := by
  have h : velocity G Z * (U ⊗ₖ R) = (U ⊗ₖ R) * velocity G Z := by
    rw [velocity, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, a.anti, b.odd, neg_kron, kron_neg]
  simp only [dirac, add_mul, mul_add, h, ← mul_kronecker_mul, massTerm,
    mul_sub, sub_mul, one_mul, mul_one, b.even]

lemma dirac_trace (a : Spinor G U B) (b : Lattice R Q Z) :
    ((U ⊗ₖ R) * dirac G U Q Z).trace =
      (Fintype.card ι : ℝ) * (2 - 2 ^ Fintype.card α) := by
  have h : ((U ⊗ₖ R) * velocity G Z).trace = 0 := by
    rw [velocity, Finset.mul_sum, trace_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have ht : (G i * U).trace = -(U * G i).trace := by rw [a.anti, trace_neg]
    rw [trace_mul_comm] at ht
    rw [← mul_kronecker_mul, trace_kronecker, show (U * G i).trace = 0 by linarith, zero_mul]
  rw [dirac, mul_add, mul_add, trace_add, trace_add, h, add_zero, add_zero,
    ← mul_kronecker_mul, trace_kronecker, a.sq, trace_one, massTerm, mul_sub, mul_add,
    mul_one, trace_sub, trace_add, b.tr, b.weighted]
  ring

def positive (D : Mat ι) := (1/2 : ℝ) • (1 + D)

lemma positive_sq (D : Mat ι) (h : D * D = 1) : positive D * positive D = positive D := by
  rw [positive, Matrix.smul_mul, Matrix.mul_smul, add_mul, one_mul, mul_add, mul_one, h]
  module

structure Reflected (P T : Mat ι) : Prop where
  proj : P * P = P
  symm : Pᵀ = P
  invol : T * T = 1
  orth : Tᵀ = T
  comm : P * T = T * P

theorem projected (a : Spinor G U B) (b : Lattice R Q Z) :
    Reflected (positive (dirac G U Q Z)) (U ⊗ₖ R) := by
  refine ⟨positive_sq _ (dirac_sq a b), ?_, ?_, ?_, ?_⟩
  · rw [positive, transpose_smul, transpose_add, transpose_one, dirac_symm a b]
  · rw [← mul_kronecker_mul, a.sq, b.refl, one_kronecker_one]
  · rw [transp_kron, a.symm, b.sym]
  · rw [positive, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, one_mul, mul_one,
      dirac_reflect a b]

theorem projected_trace (a : Spinor G U B) (b : Lattice R Q Z) :
    ((U ⊗ₖ R) * positive (dirac G U Q Z)).trace =
      (1 - 2 ^ Fintype.card α / 2) * (Fintype.card ι : ℝ) := by
  rw [positive, Matrix.mul_smul, mul_add, mul_one, trace_smul, trace_add, dirac_trace a b,
    trace_kronecker, a.tr, smul_eq_mul]
  ring

lemma projected_central (a : Spinor G U B) (Q : Mat X) (Z : α → Mat X) (j : β) :
    positive (dirac G U Q Z) * (B j ⊗ₖ (1 : Mat X)) =
      (B j ⊗ₖ (1 : Mat X)) * positive (dirac G U Q Z) := by
  simp only [positive, dirac, velocity, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
    one_mul, mul_one, Finset.sum_mul, Finset.mul_sum, ← mul_kronecker_mul, a.central, a.even]

end RH381253
end

open Matrix Module
open scoped Kronecker MatrixOrder
noncomputable section
namespace RH381253

variable {ι α β γ : Type} [Fintype ι] [DecidableEq ι]
  {P T : Mat ι} {G : α → Mat ι} {U : Mat ι} {B : β → Mat ι}

def negProjection (P T : Mat ι) := (1/2 : ℝ) • (P - T * P)

lemma Reflected.negative (a : Reflected P T) :
    LinearMap.IsProj (negativePart P T) (negProjection P T).toLin' := by
  have hP : P * negProjection P T = negProjection P T := by
    rw [negProjection, Matrix.mul_smul, mul_sub, a.proj, ← mul_assoc, a.comm,
      mul_assoc, a.proj]
  have hT : T * negProjection P T = -negProjection P T := by
    rw [negProjection, Matrix.mul_smul, mul_sub, ← mul_assoc, a.invol, one_mul,
      ← smul_neg, neg_sub]
  constructor
  · intro x
    rw [mem_negativePart]
    change P *ᵥ (negProjection P T *ᵥ x) = _ ∧ T *ᵥ (negProjection P T *ᵥ x) = _
    rw [mulVec_mulVec, mulVec_mulVec, hP, hT, neg_mulVec]
    exact ⟨rfl, rfl⟩
  · intro x hx
    rw [mem_negativePart] at hx
    change negProjection P T *ᵥ x = x
    rw [negProjection, smul_mulVec, sub_mulVec, ← mulVec_mulVec, hx.1, hx.2]
    module

lemma Reflected.neg_trace (a : Reflected P T) :
    (negRank P T : ℝ) = (P.trace - (T * P).trace) / 2 := by
  have h := a.negative.trace
  rw [trace_toLin'_eq, negProjection, trace_smul, trace_sub, smul_eq_mul] at h
  rw [negRank, ← h]
  ring

lemma Reflected.negate (a : Reflected P T) : Reflected P (-T) := by
  refine ⟨a.proj, a.symm, ?_, ?_, ?_⟩
  · rw [neg_mul_neg, a.invol]
  · rw [transpose_neg, a.orth]
  · rw [Matrix.mul_neg, Matrix.neg_mul, a.comm]

lemma Reflected.index_trace (a : Reflected P T) :
    (indexDiff P (-T) P T : ℝ) = (T * P).trace := by
  rw [indexDiff, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, a.negate.neg_trace,
    a.neg_trace, Matrix.neg_mul, trace_neg]
  ring

lemma Spinor.relabel (a : Spinor G U B) (e : γ ≃ α) : Spinor (G ∘ e) U B := by
  refine ⟨⟨⟨fun i => a.gen.sq _, ?_⟩, fun i => a.gen.skew _⟩, a.symm, a.sq, a.tr,
    fun i => a.anti _, a.aux, fun i j => a.central _ _, a.even⟩
  exact fun i j hij => a.gen.anti _ _ (e.injective.ne hij)

lemma HasSpin.directions {t s : ℕ} (h : HasSpin β t s) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (G : Directions t → Mat ι) (U : Mat ι) (B : β → Mat ι),
      Spinor G U B ∧ Fintype.card ι = s := by
  obtain ⟨ι, α, _, _, _, G, U, B, a, rfl, rfl⟩ := h
  exact ⟨_, inferInstance, inferInstance, _, _, _, a.relabel
    (Fintype.equivOfCardEq (card_dir (Fintype.card α))), rfl⟩

variable {t : ℕ} (L : ℕ) [NeZero L]

abbrev Grid (t L : ℕ) := Cube (CircleGrid L) t

def gridP (G : Directions t → Mat ι) (U : Mat ι) : Mat (ι × Grid t L) :=
  positive (dirac G U (powerGrid (avg (shiftGrid L)) t)
    (gradGrid (avg (shiftGrid L)) (diff (shiftGrid L)) (CFC.sqrt (avg (shiftGrid L))) t))

def gridR (t : ℕ) (U : Mat ι) : Mat (ι × Grid t L) :=
  U ⊗ₖ powerGrid (flipGrid L) t

variable {A : Directions t → Mat ι}

lemma grid_reflected (a : Spinor A U B) :
    Reflected (gridP L A U) (gridR L t U) := projected a ((circle_axis L).grid t)

theorem grid_trace (a : Spinor A U B) :
    ((gridR L t U) * gridP L A U).trace =
      (1 - 2 ^ t / 2) * (Fintype.card ι : ℝ) := by
  have h := projected_trace a ((circle_axis L).grid t)
  rw [card_dir] at h
  exact h

theorem grid_index (a : Spinor A U B) (ht : 0 < t) :
    indexDiff (gridP L A U) (-gridR L t U) (gridP L A U) (gridR L t U) =
      (1 - 2 ^ (t - 1)) * (Fintype.card ι : ℤ) := by
  apply Int.cast_injective (α := ℝ)
  rw [(grid_reflected L a).index_trace, grid_trace L a]
  push_cast
  rw [show (2 : ℝ) ^ t / 2 = 2 ^ (t - 1) by
    conv => lhs; arg 1; arg 2; rw [← Nat.sub_add_cancel ht]
    rw [pow_succ, mul_div_cancel_right₀ _ (by norm_num)]]

lemma grid_central (a : Spinor A U B) (j : β) :
    let C := B j ⊗ₖ (1 : Mat (Grid t L))
    gridP L A U * C = C * gridP L A U ∧ gridR L t U * C = C * gridR L t U := by
  refine ⟨projected_central a _ _ j, ?_⟩
  dsimp only [gridR]
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, a.even, one_mul, mul_one]

end RH381253
end

open Matrix Module OMA.S_mo_381253
open scoped Kronecker
noncomputable section
namespace RH381253

lemma odd_index {s v t r k : ℕ} (ht : 2 ≤ t) (he : t + r = s + v + 1)
    (hk : Odd k) (d : ℤ) (hd : 2 ^ r ∣ d)
    (hi : 2 ^ t * d = (1 - 2 ^ (t - 1)) * ((2 : ℤ) ^ s * (2 ^ v * k))) : False := by
  obtain ⟨c, rfl⟩ := hd
  have hz : 2 * c = (1 - (2 : ℤ) ^ (t - 1)) * k := by
    apply mul_left_cancel₀ (by positivity : (2 : ℤ) ^ (s + v) ≠ 0)
    rw [← mul_assoc, ← pow_succ, ← he, pow_add, mul_assoc, hi, pow_add]
    ring
  have ho : Odd ((1 - (2 : ℤ) ^ (t - 1)) * k) := by
    apply Odd.mul _ hk.natCast
    apply Odd.sub_even odd_one
    rw [even_iff_two_dvd]
    exact dvd_pow_self 2 (by omega)
  obtain ⟨m, hm⟩ := ho
  omega

variable {ι : Type} [Fintype ι] [DecidableEq ι] {j t : ℕ}

def Lifted (A : Mat ι) (n : ℕ) : Mat (ι × Fin n) := A ⊗ₖ (1 : Mat (Fin n))

def PatchIndex (A : Directions t → Mat ι) (U : Mat ι) (B : Fin j → Mat ι)
    (n L r : ℕ) [NeZero L] : Prop :=
  let P := gridP L (fun i => Lifted (A i) n) (Lifted U n)
  let R := gridR L t (Lifted U n)
  let C := fun i => Lifted (B i) n ⊗ₖ (1 : Mat (Grid t L))
  ∃ Q T, Reflected Q T ∧
    (∀ i, Q * C i = C i * Q) ∧ (∀ i, T * C i = C i * T) ∧
    2 ^ t * indexDiff Q T P R = indexDiff P (-R) P R ∧
    2 ^ r ∣ indexDiff Q T P R

def PatchLaw : Prop :=
  ∀ (t r n j : ℕ), 2 ≤ t → r ≤ 2 → 0 < n → OddFamily (t + r) n →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Directions t → Mat ι) (U : Mat ι)
      (B : Fin j → Mat ι), Spinor A U B → ∃ (L : ℕ) (_ : NeZero L), PatchIndex A U B n L r

lemma patch_number {A : Directions t → Mat ι} {U : Mat ι} {B : Fin j → Mat ι}
    {n L r : ℕ} [NeZero L] (a : Spinor A U B) (ht : 2 ≤ t)
    (h : PatchIndex A U B n L r) :
    ∃ d : ℤ, 2 ^ r ∣ d ∧ (j = 3 → 4 ∣ d) ∧
      2 ^ t * d = (1 - 2 ^ (t - 1)) * ((Fintype.card ι : ℤ) * n) := by
  obtain ⟨Q, T, _, hq, ht', he, hd⟩ := h
  have a' := a.tensor (κ := Fin n)
  refine ⟨_, hd, ?_, he.trans ?_⟩
  · rintro rfl
    exact indexDiff_four (frame_kron (κ := Grid t L) a'.aux.toFrame) Q T _ _ hq ht'
      (fun i => (grid_central L a' i).1) (fun i => (grid_central L a' i).2)
  · have hh := grid_index L a' (by omega)
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hh
    exact hh

lemma no_family_of_patch (h : PatchLaw) {r e s v k : ℕ} (ht : 2 ≤ t) (hr : r ≤ 2)
    (hk : Odd k) (hs : HasSpin (Fin j) t (2 ^ s))
    (he : t + e = s + v + 1) (hj : e = r ∨ (e = 2 ∧ j = 3)) :
    IsEmpty (OddFamily (t + r) (2 ^ v * k)) := by
  constructor
  intro F
  obtain ⟨ι, _, _, A, U, B, a, hc⟩ := hs.directions
  have hk' := Nat.pos_of_ne_zero (odd_ne_zero hk)
  obtain ⟨L, _, p⟩ := h t r _ j ht hr (by positivity) F ι A U B a
  obtain ⟨d, hd, hq, hi⟩ := patch_number a ht p
  rw [hc] at hi
  push_cast at hi
  refine odd_index ht he hk d ?_ hi
  rcases hj with rfl | ⟨rfl, hj⟩
  · exact hd
  · exact hq hj

lemma no_family_cases (h : PatchLaw) (a b k : ℕ)
    (ha : 0 < a) (hb : b < 4) (hk : Odd k) :
    IsEmpty (OddFamily (8 * a + 2 ^ b) (2 ^ (4 * a + b) * k)) := by
  have h8 (m : ℕ) (hm : 0 < m) : HasSpin (Fin 0) (8 * m) (2 ^ (4 * m)) := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [pow_mul]
    exact spin_eight l
  have h4 : HasSpin (Fin 3) (8 * a + 4) (2 ^ (3 + 4 * a)) := by
    rw [pow_add, pow_mul]
    exact spin_four a
  interval_cases b
  · exact no_family_of_patch h (r := 1) (e := 1) (by omega) (by decide) hk (h8 a ha)
      (by omega) (.inl rfl)
  · exact no_family_of_patch h (r := 2) (e := 2) (by omega) (by decide) hk (h8 a ha)
      (by omega) (.inl rfl)
  · exact no_family_of_patch h (t := 8 * a + 4) (r := 0) (e := 2) (by omega) (by decide) hk h4
      (by omega) (.inr ⟨rfl, rfl⟩)
  · rw [show 8 * a + 2 ^ 3 = 8 * (a + 1) + 0 by omega]
    exact no_family_of_patch h (r := 0) (e := 0) (by omega) (by decide) hk (h8 (a+1) (by omega))
      (by omega) (.inl rfl)

theorem via_grid (h : PatchLaw) : type_of% @OMA.S_mo_381253.main := by
  intro n hn
  refine le_trans (b := rh (16 * n)) ?_ ?_
  · obtain ⟨a, b, k, hb, hk, rfl⟩ := decompose hn
    rw [← mul_assoc, ← period_size, rh_eval (a + 1) b k hb hk]
    exact rho_le_of_no_family (no_family_cases h _ _ _ (by omega) hb hk)
  · rw [rh_period n hn]
    exact Nat.add_le_add_right (rh_le_rho n hn) 8

end RH381253
end

open Matrix Polynomial
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace RH381253

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def bracket (A B : Mat ι) := A * B - B * A

omit [DecidableEq ι] in
lemma bracket_add (A B C : Mat ι) : bracket (A + B) C = bracket A C + bracket B C := by
  simp only [bracket, add_mul, mul_add]
  abel

omit [DecidableEq ι] in
lemma bracket_mul (A B C : Mat ι) :
    bracket (A * B) C = A * bracket B C + bracket A C * B := by
  simp only [bracket, mul_sub, sub_mul, mul_assoc]
  abel

lemma bracket_mul_norm (A B C : Mat ι) :
    ‖bracket (A * B) C‖ ≤ ‖A‖ * ‖bracket B C‖ + ‖bracket A C‖ * ‖B‖ := by
  rw [bracket_mul]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

lemma bracket_norm (A B : Mat ι) : ‖bracket A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  calc
    _ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ = _ := by ring

lemma poly_bracket (p : ℝ[X]) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (A B : Mat ι), ‖A‖ ≤ 1 →
      ‖aeval A p‖ ≤ K ∧ ‖bracket (aeval A p) B‖ ≤ K * ‖bracket A B‖ := by
  induction p using Polynomial.induction_on with
  | C r =>
    refine ⟨‖r‖, norm_nonneg _, ?_⟩
    intro ι _ _ _ A B _
    rw [aeval_C, Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, mul_one, bracket,
      Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, sub_self, norm_zero]
    exact ⟨le_rfl, by positivity⟩
  | add p q hp hq =>
    obtain ⟨K, hK, hk⟩ := hp
    obtain ⟨J, hJ, hj⟩ := hq
    refine ⟨K + J, by positivity, ?_⟩
    intro ι _ _ _ A B ha
    obtain ⟨hp, hp'⟩ := hk ι A B ha
    obtain ⟨hq, hq'⟩ := hj ι A B ha
    rw [map_add, bracket_add, add_mul]
    exact ⟨(norm_add_le _ _).trans (add_le_add hp hq),
      (norm_add_le _ _).trans (add_le_add hp' hq')⟩
  | monomial n r ih =>
    obtain ⟨K, hK, hk⟩ := ih
    refine ⟨K + K, by positivity, ?_⟩
    intro ι _ _ _ A B ha
    obtain ⟨hp, hp'⟩ := hk ι A B ha
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    constructor
    · refine (norm_mul_le _ _).trans ?_
      exact (mul_le_mul hp ha (norm_nonneg _) hK).trans (by linarith)
    · refine (bracket_mul_norm _ _ _).trans ?_
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
        ((mul_le_mul hp' ha (norm_nonneg _) (by positivity)).trans (by simp))

lemma sqrt_approx {ε : ℝ} (he : 0 < ε) :
    ∃ p : ℝ[X], ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (A : Mat ι), 0 ≤ A → ‖A‖ ≤ 1 → ‖CFC.sqrt A - aeval A p‖ ≤ ε := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 Real.sqrt
    Real.continuous_sqrt.continuousOn ε he
  refine ⟨p, ?_⟩
  intro ι _ _ _ A ha hA
  have hs := IsSelfAdjoint.of_nonneg ha
  rw [CFC.sqrt_eq_real_sqrt A ha, cfcₙ_eq_cfc, ← cfc_polynomial p A hs,
    ← cfc_sub Real.sqrt (fun x => p.eval x) A Real.continuous_sqrt.continuousOn
      p.continuous.continuousOn]
  refine norm_cfc_le he.le fun x hx => ?_
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact (hp x ⟨spectrum_nonneg_of_nonneg ha hx,
    (Real.le_norm_self x).trans ((spectrum.norm_le_norm_of_mem hx).trans hA)⟩).le

theorem sqrt_bracket {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (A B : Mat ι), 0 ≤ A → ‖A‖ ≤ 1 →
      ‖bracket (CFC.sqrt A) B‖ ≤ ε * ‖B‖ + K * ‖bracket A B‖ := by
  obtain ⟨p, hp⟩ := sqrt_approx (half_pos he)
  obtain ⟨K, hk, h⟩ := poly_bracket p
  refine ⟨K, hk, ?_⟩
  intro ι _ _ _ A B ha hA
  have hd : bracket (CFC.sqrt A) B =
      bracket (CFC.sqrt A - aeval A p) B + bracket (aeval A p) B := by
    rw [← bracket_add, sub_add_cancel]
  rw [hd]
  refine (norm_add_le _ _).trans (add_le_add ((bracket_norm _ _).trans ?_) (h ι A B hA).2)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  linarith [hp ι A ha hA]

theorem sqrt_slow {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (A B : Mat ι), 0 ≤ A → ‖A‖ ≤ 1 → ‖B‖ ≤ 1 →
      ‖bracket A B‖ < δ → ‖bracket (CFC.sqrt A) B‖ < ε := by
  obtain ⟨K, hk, h⟩ := sqrt_bracket (half_pos he)
  refine ⟨ε / 2 / (K + 1), by positivity, ?_⟩
  intro ι _ _ _ A B ha hA hB hb
  have hh := (lt_div_iff₀ (by positivity : 0 < K + 1)).mp hb
  refine (h ι A B ha hA).trans_lt ?_
  nlinarith [norm_nonneg (bracket A B)]

end RH381253
end

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace RH381253

def cutoff (x : ℝ) := max 0 (min 1 (2 * x - 1/2))

lemma cutoff_cont : Continuous cutoff := by unfold cutoff; fun_prop

lemma cutoff_gap {x : ℝ} (hx : |x * x - x| ≤ 1/64) :
    cutoff x * cutoff x = cutoff x ∧ |cutoff x - x| ≤ 1/16 := by
  rw [abs_le] at hx
  rcases le_total x (1/2) with h | h
  · have a : -(1/16) ≤ x := by nlinarith [sq_nonneg x]
    have b : x ≤ 1/16 := by nlinarith
    rw [cutoff, max_eq_left (min_le_of_right_le (by linarith)), zero_mul, abs_le]
    exact ⟨rfl, by constructor <;> linarith⟩
  · have a : 15/16 ≤ x := by nlinarith
    have b : x ≤ 17/16 := by nlinarith [sq_nonneg (x - 1)]
    rw [cutoff, min_eq_left (by linarith), max_eq_right zero_le_one, one_mul, abs_le]
    exact ⟨rfl, by constructor <;> linarith⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P T A : Mat ι}

omit [Fintype ι] [DecidableEq ι] in
lemma symm_sa (h : Aᵀ = A) : IsSelfAdjoint A := by
  change Aᴴ = A
  rw [conjTranspose_eq_transpose_of_trivial, h]

lemma cutoff_projection (ha : Aᵀ = A) (he : ‖A * A - A‖ ≤ 1/64) :
    cfc cutoff A * cfc cutoff A = cfc cutoff A ∧ ‖cfc cutoff A - A‖ ≤ 1/16 := by
  have hs := symm_sa ha
  have hx (x : ℝ) (h : x ∈ spectrum ℝ A) : |x * x - x| ≤ 1/64 := by
    rw [← Real.norm_eq_abs]
    refine (norm_apply_le_norm_cfc (fun y : ℝ => y * y - y) A h).trans ?_
    rw [cfc_sub (fun y : ℝ => y * y) (fun y => y), cfc_mul (fun y : ℝ => y) (fun y => y),
      cfc_id' ℝ A hs]
    exact he
  constructor
  · rw [← cfc_mul cutoff cutoff A cutoff_cont.continuousOn cutoff_cont.continuousOn]
    exact cfc_congr fun x h => (cutoff_gap (hx x h)).1
  · have hid : cfc (fun x : ℝ => x) A = A := cfc_id' ℝ A hs
    have hc : cfc cutoff A - A = cfc (fun x => cutoff x - x) A := by
      rw [cfc_sub cutoff (fun x => x) A cutoff_cont.continuousOn, hid]
    rw [hc]
    refine norm_cfc_le (by norm_num) fun x h => ?_
    rw [Real.norm_eq_abs]
    exact (cutoff_gap (hx x h)).2

def midpoint (P T : Mat ι) := (1/2 : ℝ) • (P + T * P * T)

def rounded (P T : Mat ι) := cfc cutoff (midpoint P T)

omit [DecidableEq ι] in
lemma midpoint_symm (hp : Pᵀ = P) (ht : Tᵀ = T) : (midpoint P T)ᵀ = midpoint P T := by
  rw [midpoint, transpose_smul, transpose_add, transpose_mul, transpose_mul, hp, ht, mul_assoc]

lemma midpoint_close (P T : Mat ι) (ht : T * T = 1) (hn : ‖T‖ ≤ 1)
    (he : ‖bracket T P‖ ≤ 1/4) : ‖midpoint P T - P‖ ≤ 1/8 := by
  have hx : midpoint P T - P = (1/2 : ℝ) • (bracket T P * T) := by
    rw [midpoint, bracket, sub_mul, mul_assoc P, ht, mul_one]
    module
  rw [hx, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have h := (norm_mul_le (bracket T P) T).trans (mul_le_mul he hn (norm_nonneg _) (by norm_num))
  linarith

lemma midpoint_error (hp : P * P = P) (ht : T * T = 1) :
    midpoint P T * midpoint P T - midpoint P T =
      -((midpoint P T - P) * (midpoint P T - P)) := by
  have h : (T * P * T) * (T * P * T) = T * P * T := by
    rw [← mul_assoc, ← mul_assoc, mul_assoc (T * P), ht, mul_one, mul_assoc T P P, hp]
  simp only [midpoint, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, mul_add, add_mul, hp, h]
  module

omit [DecidableEq ι] in
lemma midpoint_commute {C : Mat ι} (hp : P * C = C * P) (ht : T * C = C * T) :
    midpoint P T * C = C * midpoint P T := by
  rw [midpoint, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, hp, mul_assoc _ T C, ht,
    ← mul_assoc _ C T, mul_assoc T P C, hp, ← mul_assoc T C P, ht, mul_assoc C T, mul_assoc C]

lemma cutoff_commute {C : Mat ι} (ha : Aᵀ = A) (hc : A * C = C * A) :
    cfc cutoff A * C = C * cfc cutoff A := by
  have hs : star A = A := symm_sa ha
  exact (Commute.cfc (show Commute A C from hc) (by rw [hs]; exact hc) cutoff).eq

lemma rounded_commute {C : Mat ι} (hp : Pᵀ = P) (ht : Tᵀ = T)
    (hpc : P * C = C * P) (htc : T * C = C * T) :
    rounded P T * C = C * rounded P T :=
  cutoff_commute (midpoint_symm hp ht) (midpoint_commute hpc htc)

theorem rounding (hp : P * P = P) (hs : Pᵀ = P) (ht : T * T = 1) (hu : Tᵀ = T)
    (hn : ‖T‖ ≤ 1) (he : ‖bracket T P‖ ≤ 1/4) :
    Reflected (rounded P T) T ∧ ‖rounded P T - P‖ ≤ 3/16 := by
  have hd := midpoint_close P T ht hn he
  have hh := midpoint_symm hs hu
  obtain ⟨hq, hdist⟩ := cutoff_projection hh (by
    rw [midpoint_error hp ht, norm_neg]
    exact (norm_mul_le _ _).trans ((mul_le_mul hd hd (norm_nonneg _) (by norm_num)).trans
      (by norm_num)))
  refine ⟨⟨hq, ?_, ht, hu, cutoff_commute hh ?_⟩, ?_⟩
  · rw [← conjTranspose_eq_transpose_of_trivial]
    exact cfc_predicate cutoff (midpoint P T)
  · rw [midpoint, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, mul_assoc _ T T,
      ht, mul_one, ← mul_assoc T (T * P), ← mul_assoc T T, ht, one_mul, add_comm]
  · exact (norm_sub_le_norm_sub_add_norm_sub _ (midpoint P T) _).trans
      ((add_le_add hdist hd).trans (by norm_num))

end RH381253
end

open Matrix Module
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace RH381253

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q T R H : Mat ι}

lemma transpose_norm (H : Mat ι) : ‖Hᵀ‖ = ‖H‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose, norm_star]

lemma orth_norm [Nonempty ι] (ho : Hᵀ * H = 1) : ‖H‖ = 1 := by
  have h : ‖star H * H‖ = ‖H‖ * ‖H‖ := CStarRing.norm_star_mul_self
  rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ho, norm_one] at h
  nlinarith [norm_nonneg H]

lemma near_compress (P Q W H : Mat ι) (hP : ‖P - W‖ ≤ 3/16) (hQ : ‖Q - W‖ ≤ 3/16)
    (hn : ‖H‖ ≤ 1) (hc : ‖bracket W H‖ ≤ 1/4) : ‖Q * H - H * P‖ < 1 := by
  have he : Q * H - H * P = (Q - W) * H + bracket W H - H * (P - W) := by
    rw [sub_mul, mul_sub, bracket]
    abel
  rw [he]
  have a := (norm_mul_le (Q - W) H).trans (mul_le_mul hQ hn (norm_nonneg _) (by norm_num))
  have b := (norm_mul_le H (P - W)).trans (mul_le_mul hn hP (norm_nonneg _) (by norm_num))
  refine (norm_sub_le _ _).trans_lt ?_
  linarith [norm_add_le ((Q - W) * H) (bracket W H)]

lemma compressed_inj (ho : Hᵀ * H = 1) (hn : ‖H‖ ≤ 1) (he : ‖Q * H - H * P‖ < 1)
    {x : ι → ℝ} (hx : P *ᵥ x = x) (hz : (Q * H) *ᵥ x = 0) : x = 0 := by
  let D := Hᵀ * (H * P - Q * H)
  have hd : ‖D‖ < 1 := by
    refine (norm_mul_le _ _).trans_lt ?_
    rw [transpose_norm, norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) hn).trans_lt he
  have hi : IsUnit (1 - D) := (Units.oneSub D hd).isUnit
  apply Matrix.mulVec_injective_iff_isUnit.mpr hi
  rw [mulVec_zero, sub_mulVec, one_mulVec]
  dsimp only [D]
  rw [← mulVec_mulVec, sub_mulVec, hz, sub_zero, ← mulVec_mulVec, hx, mulVec_mulVec, ho,
    one_mulVec, sub_self]

lemma negRank_le (_a : Reflected P T) (b : Reflected Q R)
    (ho : Hᵀ * H = 1) (hn : ‖H‖ ≤ 1) (he : ‖Q * H - H * P‖ < 1)
    (hi : H * T = R * H) : negRank P T ≤ negRank Q R := by
  have hm (x : ι → ℝ) (hx : x ∈ negativePart P T) : (Q * H) *ᵥ x ∈ negativePart Q R := by
    rw [mem_negativePart] at hx ⊢
    rw [mulVec_mulVec, mulVec_mulVec, ← mul_assoc, b.proj, ← mul_assoc, ← b.comm,
      mul_assoc, ← hi, ← mul_assoc, ← mulVec_mulVec x (Q * H) T, hx.2, mulVec_neg]
    exact ⟨rfl, rfl⟩
  let f : negativePart P T →ₗ[ℝ] negativePart Q R :=
    (Q * H).mulVecLin.restrict (p := negativePart P T) (q := negativePart Q R) hm
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  apply Subtype.ext
  exact compressed_inj ho hn he ((mem_negativePart P T x).mp x.property).1 (congrArg Subtype.val hx)

lemma negRank_eq [Nonempty ι] (a : Reflected P T) (b : Reflected Q R)
    (ho : Hᵀ * H = 1) (he : ‖Q * H - H * P‖ < 1) (hi : H * T = R * H) :
    negRank P T = negRank Q R := by
  have hh : H * Hᵀ = 1 := mul_eq_one_comm.mp ho
  apply le_antisymm (negRank_le a b ho (orth_norm ho).le he hi)
  have ht : (Hᵀ)ᵀ * Hᵀ = 1 := by rwa [transpose_transpose]
  refine negRank_le b a ht (orth_norm ht).le ?_ ?_
  · rw [← transpose_norm, transpose_sub, transpose_mul, transpose_mul, a.symm, b.symm,
      transpose_transpose, norm_sub_rev]
    exact he
  · have h := congrArg Matrix.transpose hi
    rw [transpose_mul, transpose_mul, a.orth, b.orth] at h
    exact h.symm

theorem rounded_negRank [Nonempty ι] {W : Mat ι} (hp : W * W = W) (hs : Wᵀ = W)
    (ht : T * T = 1) (hu : Tᵀ = T) (hr : R * R = 1) (hv : Rᵀ = R)
    (hc : ‖bracket T W‖ ≤ 1/4) (hd : ‖bracket R W‖ ≤ 1/4)
    (ho : Hᵀ * H = 1) (he : ‖bracket W H‖ ≤ 1/4) (hi : H * T = R * H) :
    negRank (rounded W T) T = negRank (rounded W R) R := by
  have nt := orth_norm (H := T) (by rw [hu, ht])
  have nr := orth_norm (H := R) (by rw [hv, hr])
  obtain ⟨a, ha⟩ := rounding hp hs ht hu nt.le hc
  obtain ⟨b, hb⟩ := rounding hp hs hr hv nr.le hd
  exact negRank_eq a b ho (near_compress _ _ _ _ ha hb (orth_norm ho).le he) hi

end RH381253
end

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace RH381253

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def modulus (A : Mat ι) := CFC.sqrt (Aᵀ * A)
def polar (A : Mat ι) := A * (modulus A)⁻¹

omit [DecidableEq ι] in
lemma gram_nonneg (A : Mat ι) : 0 ≤ Aᵀ * A := by
  rw [← conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
  exact star_mul_self_nonneg _

lemma modulus_sq (A : Mat ι) : modulus A * modulus A = Aᵀ * A :=
  CFC.sqrt_mul_sqrt_self _ (gram_nonneg A)

lemma modulus_inv {A : Mat ι} (ha : A.det ≠ 0) : IsUnit (modulus A).det := by
  have h := congrArg Matrix.det (modulus_sq A)
  rw [det_mul, det_mul, det_transpose] at h
  apply isUnit_iff_ne_zero.mpr
  intro hz
  rw [hz, zero_mul] at h
  exact mul_ne_zero ha ha h.symm

theorem polar_orth {A : Mat ι} (ha : A.det ≠ 0) : (polar A)ᵀ * polar A = 1 := by
  have hs : (modulus A)ᵀ = modulus A := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (CFC.sqrt_nonneg _).posSemidef.isHermitian
  rw [polar, transpose_mul, Matrix.transpose_nonsing_inv, hs, mul_assoc, ← mul_assoc Aᵀ,
    ← modulus_sq, mul_assoc (modulus A), mul_nonsing_inv _ (modulus_inv ha), mul_one,
    nonsing_inv_mul _ (modulus_inv ha)]

lemma polar_neg (A : Mat ι) : polar (-A) = -polar A := by
  rw [polar, polar, modulus, transpose_neg, neg_mul_neg, Matrix.neg_mul]
  rfl

lemma modulus_cont : Continuous (modulus (ι := ι)) := by
  exact CFC.continuousOn_sqrt.comp_continuous
    (show Continuous fun A : Mat ι => Aᵀ * A by fun_prop) (fun A => gram_nonneg A)

lemma polar_cont {A : Mat ι} (ha : A.det ≠ 0) : ContinuousAt polar A := by
  have hi : ContinuousAt Inv.inv (modulus A) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (modulus_inv ha).ne_zero
  exact continuousAt_id.mul (hi.comp modulus_cont.continuousAt)

variable {m n : ℕ} (F : OddFamily m n)

def OddFamily.orthogonal (x : Vec (m + 1)) := polar (F.f x)

lemma OddFamily.orthogonal_odd (x : Vec (m + 1)) :
    F.orthogonal (-x) = -F.orthogonal x := by
  rw [orthogonal, F.odd, polar_neg, orthogonal]

lemma OddFamily.orthogonal_cont {X : Type} [TopologicalSpace X]
    {g : X → Vec (m + 1)} (hc : Continuous g) (hn : ∀ x, g x ≠ 0) :
    Continuous (fun x => F.orthogonal (g x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact ((polar_cont (F.regular _ (hn x))).comp F.cont.continuousAt).comp hc.continuousAt

lemma OddFamily.orthogonal_mul {x : Vec (m + 1)} (hx : x ≠ 0) :
    (F.orthogonal x)ᵀ * F.orthogonal x = 1 := polar_orth (F.regular _ hx)

def seamFactor (s : Fin m → Bool) (u : ℝ) (i : Fin m) :=
  if s i then 1 - 2*u + u*(1-u)*(i.val : ℝ) else 1

def seam (s : Fin m → Bool) (u : ℝ) (x : Vec m) : Vec m × ℝ :=
  (fun i => seamFactor s u i * x i, u*(1-u)*(∑ i, x i))

lemma seam_odd (s : Fin m → Bool) (u : ℝ) (x : Vec m) :
    seam s u (-x) = -seam s u x := by simp [seam, Finset.sum_neg_distrib, Pi.neg_def]

lemma seam_cont (s : Fin m → Bool) : Continuous (fun p : ℝ × Vec m => seam s p.1 p.2) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    simp only [seamFactor]
    split <;> fun_prop
  · fun_prop

lemma seam_start (s : Fin m → Bool) (x : Vec m) : seam s 0 x = (x, 0) := by
  simp [seam, seamFactor]

lemma seam_end (s : Fin m → Bool) (x : Vec m) :
    seam s 1 x = (fun i => if s i then -x i else x i, 0) := by
  refine Prod.ext (funext fun i => ?_) ?_
  · simp only [seam, seamFactor]
    split <;> ring
  · simp [seam]

lemma seam_ne (s : Fin m → Bool) (u : ℝ) {x : Vec m} (hx : x ≠ 0) :
    seam s u x ≠ 0 := by
  intro h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  have zero (j : Fin m) (hj : x j ≠ 0) :
      1 - 2*u + u*(1-u)*(j.val : ℝ) = 0 := by
    have h' : seamFactor s u j * x j = 0 := congrFun (congrArg Prod.fst h) j
    have he := (mul_eq_zero.mp h').resolve_right hj
    unfold seamFactor at he
    split at he
    · exact he
    · exact absurd he one_ne_zero
  have hu : u*(1-u) ≠ 0 := by
    intro hz
    have ha := zero i hi
    rw [hz, zero_mul, add_zero] at ha
    rcases mul_eq_zero.mp hz with h' | h' <;> linarith
  have hs : ∑ j, x j = x i := by
    refine Finset.sum_eq_single i ?_ (by simp)
    intro j _ hj
    by_contra hn
    have he := mul_left_cancel₀ hu (add_left_cancel ((zero j hn).trans (zero i hi).symm))
    exact hj (Fin.ext (by exact_mod_cast he))
  have he : u*(1-u)*(∑ i, x i) = 0 := congrArg Prod.snd h
  rw [hs] at he
  exact mul_ne_zero hu hi he

end RH381253
end

open Matrix Module
noncomputable section
namespace RH381253

variable {t r n : ℕ}

def splitVec (t r : ℕ) : (Vec t × Vec (r + 1)) ≃ₗ[ℝ] Vec (t + r + 1) :=
  LinearEquiv.ofFinrankEq _ _ (by simp [Vec, Module.finrank_prod, add_assoc])

def patchArg (u : Vec t) (d : ℝ) (y v : Vec (r + 1)) :=
  ((max (2-d) 0) • u, (max (1-d) 0) • y + (max (d-1) 0) • v)

lemma patchArg_ne {u : Vec t} {d : ℝ} {y v : Vec (r + 1)} (hy : y ≠ 0)
    (hv : v ≠ 0) (hu : d = 1 → u ≠ 0) : patchArg u d y v ≠ 0 := by
  intro h
  rcases lt_trichotomy d 1 with hd | hd | hd
  · have hh := congrArg Prod.snd h
    simp only [patchArg, max_eq_right (sub_nonpos.mpr hd.le), zero_smul, add_zero,
      max_eq_left (sub_nonneg.mpr hd.le), Prod.snd_zero] at hh
    exact smul_ne_zero (sub_ne_zero.mpr hd.ne') hy hh
  · have hh := congrArg Prod.fst h
    apply hu hd
    subst d
    norm_num [patchArg] at hh
    exact hh
  · have hh := congrArg Prod.snd h
    simp only [patchArg, max_eq_right (sub_nonpos.mpr hd.le), zero_smul, zero_add,
      max_eq_left (sub_nonneg.mpr hd.le), Prod.snd_zero] at hh
    exact smul_ne_zero (sub_ne_zero.mpr hd.ne') hv hh

variable (F : OddFamily (t + r) n)

def patchG (u : Vec t) (d : ℝ) (y v : Vec (r + 1)) :=
  F.orthogonal (splitVec t r (patchArg u d y v))

lemma patch_orth {u : Vec t} {d : ℝ} {y v : Vec (r + 1)} (hy : y ≠ 0)
    (hv : v ≠ 0) (hu : d = 1 → u ≠ 0) :
    (patchG F u d y v)ᵀ * patchG F u d y v = 1 :=
  F.orthogonal_mul ((map_ne_zero_iff _ (splitVec t r).injective).mpr (patchArg_ne hy hv hu))

lemma patch_cont {X : Type} [TopologicalSpace X] {u : X → Vec t} {d : X → ℝ}
    {y : X → Vec (r + 1)} {v : Vec (r + 1)}
    (cu : Continuous u) (cd : Continuous d) (cy : Continuous y)
    (hy : ∀ x, y x ≠ 0) (hv : v ≠ 0) (hu : ∀ x, d x = 1 → u x ≠ 0) :
    Continuous (fun x => patchG F (u x) (d x) (y x) v) := by
  apply F.orthogonal_cont
  · apply (splitVec t r).continuous_of_finiteDimensional.comp
    unfold patchArg
    fun_prop
  · intro x
    exact (map_ne_zero_iff _ (splitVec t r).injective).mpr (patchArg_ne (hy x) hv (hu x))

lemma patch_inner (u : Vec t) (d : ℝ) (y v : Vec (r + 1)) (hd : d ≤ 1) :
    patchG F (-u) d (-y) v = -patchG F u d y v := by
  have h : patchArg (-u) d (-y) v = -patchArg u d y v := by
    simp [patchArg, max_eq_right (sub_nonpos.mpr hd)]
  rw [patchG, h, map_neg, F.orthogonal_odd, patchG]

lemma patch_outer (u : Vec t) (d : ℝ) (y y' v : Vec (r + 1)) (hd : 1 ≤ d) :
    patchG F u d y v = patchG F u d y' v := by
  simp [patchG, patchArg, max_eq_right (sub_nonpos.mpr hd)]

def twistAt (u : Vec t) (d : ℝ) (v : Vec (r + 1)) :=
  (patchG F u d (-v) v)ᵀ * patchG F (-u) d v v

lemma twist_inner (u : Vec t) (d : ℝ) {v : Vec (r + 1)}
    (hd : d ≤ 1) (hv : v ≠ 0) (hu : d = 1 → u ≠ 0) : twistAt F u d v = -1 := by
  have h := patch_inner F u d (-v) v hd
  rw [neg_neg] at h
  rw [twistAt, h, Matrix.mul_neg, patch_orth F (neg_ne_zero.mpr hv) hv hu]

lemma twist_outer (u : Vec t) (d : ℝ) (v : Vec (r + 1)) (hd : 1 ≤ d) :
    twistAt F u d v = (patchG F u d v v)ᵀ * patchG F (-u) d v v := by
  rw [twistAt, patch_outer F u d (-v) v v hd]

lemma twist_intertwine (u : Vec t) (d : ℝ) (y : Vec (r + 1)) {v : Vec (r + 1)}
    (hv : v ≠ 0) (hu : d = 1 → u ≠ 0) :
    patchG F u d (-y) v * twistAt F u d v = patchG F (-u) d y v := by
  rcases le_total d 1 with hd | hd
  · rw [twist_inner F u d hd hv hu, Matrix.mul_neg, mul_one,
      ← patch_inner F u d (-y) v hd, neg_neg]
  · rw [twist_outer F u d v hd, patch_outer F u d (-y) v v hd,
      patch_outer F (-u) d y v v hd, ← mul_assoc, mul_eq_one_comm.mp (patch_orth F hv hv hu),
      one_mul]

lemma twist_reverse (u : Vec t) (d : ℝ) {v : Vec (r + 1)}
    (hv : v ≠ 0) (hu : d = 1 → u ≠ 0) : twistAt F (-u) d v = (twistAt F u d v)ᵀ := by
  rcases le_total d 1 with hd | hd
  · rw [twist_inner F u d hd hv hu, twist_inner F (-u) d hd hv
      (fun he => neg_ne_zero.mpr (hu he)), transpose_neg, transpose_one]
  · rw [twist_outer F u d v hd, twist_outer F (-u) d v hd, neg_neg,
      transpose_mul, transpose_transpose]

lemma twist_cancel (u : Vec t) (d : ℝ) {v : Vec (r + 1)}
    (hv : v ≠ 0) (hu : d = 1 → u ≠ 0) :
    twistAt F u d v * twistAt F (-u) d v = 1 := by
  rw [twist_reverse F u d hv hu, twistAt, transpose_mul, transpose_transpose,
    mul_assoc, ← mul_assoc (patchG F (-u) d v v),
    mul_eq_one_comm.mp (patch_orth F hv hv (fun he => neg_ne_zero.mpr (hu he))), one_mul,
    patch_orth F (neg_ne_zero.mpr hv) hv hu]

lemma twist_outside (u : Vec t) (d : ℝ) {v : Vec (r + 1)}
    (hv : v ≠ 0) (hd : 2 ≤ d) : twistAt F u d v = 1 := by
  have he : patchG F (-u) d v v = patchG F u d v v := by
    simp [patchG, patchArg, max_eq_right (sub_nonpos.mpr hd)]
  rw [twist_outer F u d v (by linarith), he, patch_orth F hv hv (by intro h; linarith)]

end RH381253
end

open Matrix
noncomputable section
namespace RH381253

variable {t r n : ℕ} (F : OddFamily (t + r) n) (s : Fin t → Bool)

def transitionArg (u : Vec t) (d : ℝ) (v : Vec (r+1)) :=
  ((seam s (d-1) u).1, (seam s (d-1) u).2 • v)

lemma transition_ne {u : Vec t} (d : ℝ) {v : Vec (r+1)} (hu : u ≠ 0) (hv : v ≠ 0) :
    transitionArg s u d v ≠ 0 := by
  intro h
  apply seam_ne s (d-1) hu
  have h₁ := congrArg Prod.fst h
  refine Prod.ext h₁ ?_
  have hs : (seam s (d-1) u).2 • v = 0 := congrArg Prod.snd h
  exact (smul_eq_zero.mp hs).resolve_right hv

def transitionO (u : Vec t) (d : ℝ) (v : Vec (r+1)) :=
  F.orthogonal (splitVec t r (transitionArg s u d v))

lemma transition_orth {u : Vec t} (d : ℝ) {v : Vec (r+1)} (hu : u ≠ 0) (hv : v ≠ 0) :
    (transitionO F s u d v)ᵀ * transitionO F s u d v = 1 :=
  F.orthogonal_mul ((map_ne_zero_iff _ (splitVec t r).injective).mpr
    (transition_ne s d hu hv))

lemma transition_odd (u : Vec t) (d : ℝ) (v : Vec (r+1)) :
    transitionO F s (-u) d v = -transitionO F s u d v := by
  have h : transitionArg s (-u) d v = -transitionArg s u d v := by
    simp [transitionArg, seam_odd]
  rw [transitionO, h, map_neg, F.orthogonal_odd, transitionO]

lemma transition_cont {X : Type} [TopologicalSpace X] {u : X → Vec t} {d : X → ℝ}
    {v : Vec (r+1)} (cu : Continuous u) (cd : Continuous d)
    (hv : v ≠ 0) (hu : ∀ x, u x ≠ 0) :
    Continuous (fun x => transitionO F s (u x) (d x) v) := by
  apply F.orthogonal_cont
  · apply (splitVec t r).continuous_of_finiteDimensional.comp
    have h : Continuous (fun x => seam s (d x - 1) (u x)) :=
      (seam_cont s).comp ((cd.sub continuous_const).prodMk cu)
    exact h.fst.prodMk (h.snd.smul continuous_const)
  · intro x
    exact (map_ne_zero_iff _ (splitVec t r).injective).mpr (transition_ne s _ (hu x) hv)

def patchK (u : Vec t) (d : ℝ) (v : Vec (r+1)) :=
  if d ≤ 1 then (1 : Mat (Fin n)) else (transitionO F s u d v)ᵀ * patchG F u d v v

lemma patchK_boundary {u : Vec t} {v : Vec (r+1)} (hu : u ≠ 0) (hv : v ≠ 0) :
    (transitionO F s u 1 v)ᵀ * patchG F u 1 v v = 1 := by
  have h : transitionO F s u 1 v = patchG F u 1 v v := by
    norm_num [transitionO, patchG, transitionArg, patchArg, seam_start]
  rw [h, patch_orth F hv hv (fun _ => hu)]

lemma patchK_cont {X : Type} [TopologicalSpace X] {u : X → Vec t} {d : X → ℝ}
    {v : Vec (r+1)} (cu : Continuous u) (cd : Continuous d)
    (hv : v ≠ 0) (hu : ∀ x, 1 ≤ d x → u x ≠ 0) :
    Continuous (fun x => patchK F s (u x) (d x) v) := by
  have hg := patch_cont F cu cd (continuous_const (y := v)) (fun _ => hv) hv
    (fun x h => hu x h.ge)
  unfold patchK
  apply continuous_if_le cd continuous_const continuousOn_const
  · apply continuousOn_iff_continuous_domRestrict.mpr
    have h := transition_cont F s (cu.comp continuous_subtype_val) (cd.comp continuous_subtype_val)
      hv (fun x : {x | 1 ≤ d x} => hu x.val x.property)
    exact h.matrix_transpose.mul (hg.comp continuous_subtype_val)
  · intro x hx
    rw [hx]
    exact (patchK_boundary F s (hu x hx.ge) hv).symm

lemma patchK_intertwine (u : Vec t) (d : ℝ) {v : Vec (r+1)}
    (hv : v ≠ 0) (hu : d = 1 → u ≠ 0) :
    patchK F s u d v * twistAt F u d v = -patchK F s (-u) d v := by
  unfold patchK
  split
  · rename_i hd
    rw [one_mul, twist_inner F u d hd hv hu]
  · rename_i hd
    rw [twist_outer F u d v (le_of_not_ge hd), mul_assoc, ← mul_assoc (patchG F u d v v),
      mul_eq_one_comm.mp (patch_orth F hv hv hu), one_mul, transition_odd,
      transpose_neg, Matrix.neg_mul, neg_neg]

lemma patchK_orth (u : Vec t) (d : ℝ) {v : Vec (r+1)}
    (hv : v ≠ 0) (hu : 1 ≤ d → u ≠ 0) :
    (patchK F s u d v)ᵀ * patchK F s u d v = 1 := by
  unfold patchK
  split
  · simp
  · rename_i hd
    rw [transpose_mul, transpose_transpose, mul_assoc,
      ← mul_assoc (transitionO F s u d v), mul_eq_one_comm.mp
        (transition_orth F s d (hu (le_of_not_ge hd)) hv), one_mul,
      patch_orth F hv hv (fun he => hu he.ge)]

lemma patchK_exterior (u : Vec t) (v : Vec (r+1)) :
    patchK F s u 2 v =
      (F.orthogonal (splitVec t r ((fun i => if s i then -u i else u i), 0)))ᵀ *
        F.orthogonal (splitVec t r (0, v)) := by
  norm_num [patchK, transitionO, transitionArg, seam_end, patchG, patchArg]

end RH381253
end

open Matrix Module
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace RH381253

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P T Q R H : Mat ι}

def onRange (P T : Mat ι) := 1 - P + T * P

lemma det_reflection {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (W : Submodule ℝ E) (f : End ℝ E) (h : LinearMap.IsProj W f) :
    LinearMap.det (LinearMap.id - (2 : ℝ) • f) = (-1 : ℝ) ^ finrank ℝ W := by
  let e := W.prodEquivOfIsCompl (LinearMap.ker f) h.isCompl
  have he : LinearMap.id - (2 : ℝ) • f =
      e.conj (LinearMap.prodMap ((-1 : ℝ) • LinearMap.id) LinearMap.id) := by
    have hx : LinearMap.prodMap ((-1 : ℝ) • (LinearMap.id : End ℝ W))
        (LinearMap.id : End ℝ (LinearMap.ker f)) =
        LinearMap.id - (2 : ℝ) • LinearMap.prodMap LinearMap.id 0 := by
      ext x <;> simp; module
    rw [hx, map_sub, map_smul, LinearEquiv.conj_id, ← h.eq_conj_prodMap]
  rw [he, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj, LinearMap.det_prodMap,
    LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id, mul_one, mul_one]

lemma Reflected.onRange_det (a : Reflected P T) :
    (onRange P T).det = (-1 : ℝ) ^ negRank P T := by
  have h : onRange P T = 1 - (2 : ℝ) • negProjection P T := by
    rw [onRange, negProjection]
    module
  rw [h, ← LinearMap.det_toLin', map_sub, map_smul, Matrix.toLin'_one]
  exact det_reflection _ _ a.negative

lemma det_path {W : ℝ → Mat ι} (hc : Continuous W) (hu : ∀ x, (W x).det ≠ 0)
    (a : Reflected P T) (b : Reflected Q R) {x y : ℝ}
    (he : W y * onRange P T = onRange Q R * W x) :
    2 ∣ indexDiff P T Q R := by
  have hd := congrArg Matrix.det he
  rw [det_mul, det_mul, a.onRange_det, b.onRange_det] at hd
  have hn : (W y).det ≠ -(W x).det := by
    intro hz
    have hm : (0 : ℝ) ∈ Set.range (fun t => (W t).det) := by
      rcases le_total (W x).det 0 with h | h
      · exact intermediate_value_univ x y hc.matrix_det ⟨h, by linarith⟩
      · exact intermediate_value_univ y x hc.matrix_det ⟨by linarith, h⟩
    obtain ⟨t, ht⟩ := hm
    exact hu t ht
  unfold indexDiff
  rcases Nat.even_or_odd (negRank P T) with h₁ | h₁ <;>
    rcases Nat.even_or_odd (negRank Q R) with h₂ | h₂
  · obtain ⟨i, hi⟩ := h₁
    obtain ⟨j, hj⟩ := h₂
    omega
  · rw [h₁.neg_one_pow, h₂.neg_one_pow, mul_one, neg_one_mul] at hd
    exact (hn hd).elim
  · rw [h₁.neg_one_pow, h₂.neg_one_pow, mul_neg_one, one_mul] at hd
    exact (hn (neg_eq_iff_eq_neg.mp hd)).elim
  · obtain ⟨i, hi⟩ := h₁
    obtain ⟨j, hj⟩ := h₂
    omega

def transport (P Q K H : Mat ι) := Q * H * P + (1 - Q) * K * (1 - P)

lemma transport_inj [Nonempty ι] {K : Mat ι} (hp : P * P = P) (hq : Q * Q = Q)
    (hh : Hᵀ * H = 1) (hk : Kᵀ * K = 1)
    (he : ‖Q * H - H * P‖ < 1) (hf : ‖Q * K - K * P‖ < 1) :
    (transport P Q K H).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective (transport P Q K H).mulVecLin
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  change transport P Q K H *ᵥ x = 0 at hx
  have ha : Q * transport P Q K H = Q * H * P := by
    rw [transport, mul_add, ← mul_assoc, ← mul_assoc, hq, ← mul_assoc, ← mul_assoc,
      mul_sub Q, mul_one, hq, sub_self, zero_mul, zero_mul, add_zero]
  have hz := congrArg (fun v => Q *ᵥ v) hx
  rw [mulVec_mulVec, ha, mulVec_zero, ← mulVec_mulVec] at hz
  have hx' := compressed_inj hh (orth_norm hh).le he (x := P *ᵥ x)
    (by rw [mulVec_mulVec, hp]) hz
  have ht : ‖(1 - Q) * K - K * (1 - P)‖ < 1 := by
    rw [sub_mul, mul_sub, one_mul, mul_one, sub_sub_sub_cancel_left, norm_sub_rev]
    exact hf
  apply compressed_inj hk (orth_norm hk).le ht
  · rw [sub_mulVec, one_mulVec, hx', sub_zero]
  · rw [transport, add_mulVec, ← mulVec_mulVec, hx', mulVec_zero, zero_add, ← mulVec_mulVec,
      sub_mulVec, one_mulVec, hx', sub_zero] at hx
    exact hx

lemma Reflected.left_range (a : Reflected P T) : P * onRange P T = T * P := by
  rw [onRange, mul_add, mul_sub, mul_one, a.proj, sub_self, zero_add,
    ← mul_assoc, a.comm, mul_assoc, a.proj]

lemma Reflected.right_range (a : Reflected P T) : onRange P T * P = T * P := by
  rw [onRange, add_mul, sub_mul, one_mul, a.proj, sub_self, zero_add, mul_assoc, a.proj]

lemma transport_eq (a : Reflected P T) (b : Reflected Q R) (K : Mat ι)
    {J : Mat ι} (h : J * T = R * H) :
    transport P Q K J * onRange P T = onRange Q R * transport P Q K H := by
  have hc : (1 - P) * onRange P T = 1 - P := by
    rw [sub_mul, one_mul, a.left_range, onRange, add_sub_cancel_right]
  have hd : onRange Q R * (1 - Q) = 1 - Q := by
    rw [mul_sub, mul_one, b.right_range, onRange, add_sub_cancel_right]
  rw [transport, transport, add_mul, mul_add, mul_assoc _ P, a.left_range,
    mul_assoc _ (1 - P), hc, ← mul_assoc (onRange Q R), ← mul_assoc (onRange Q R),
    b.right_range, ← mul_assoc (onRange Q R), ← mul_assoc (onRange Q R), hd,
    ← mul_assoc _ T, mul_assoc Q J, h, ← mul_assoc Q R, b.comm]

theorem path_even [Nonempty ι] (a : Reflected P T) (b : Reflected Q R) (g : ℝ → Mat ι)
    (hc : Continuous g) (ho : ∀ x, (g x)ᵀ * g x = 1)
    (he : ∀ x, ‖Q * g x - g x * P‖ < 1)
    {x y : ℝ} (hi : g y * T = R * g x) : 2 ∣ indexDiff P T Q R := by
  refine det_path (W := fun t => transport P Q (g x) (g t)) ?_ ?_ a b
    (transport_eq a b (g x) hi)
  · unfold transport
    fun_prop
  · exact fun t => transport_inj a.proj b.proj (ho t) (ho x) (he t) (he x)

end RH381253
end

open Matrix
noncomputable section
namespace RH381253

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

structure PinFrame (G : ι → Mat κ) (D : ι → Mat κ) extends SkewFrame G where
  auxSymm : ∀ i, (D i)ᵀ = D i
  cross : ∀ i j, G i * D j = -(D j * G i)
  scalar : ∀ X : Mat κ, (∀ i, X * G i = G i * X) → (∀ i, X * D i = D i * X) →
    ∃ c : ℝ, X = c • (1 : Mat κ)

def moreG (G : ι → Mat κ) : Option ι → Mat (κ ⊕ κ)
  | none => twist κ
  | some i => splitSign (G i)

def moreD (D : ι → Mat κ) : Option ι → Mat (κ ⊕ κ)
  | none => swap 1
  | some i => splitSign (D i)

lemma scalar_step (X : Mat (κ ⊕ κ)) (ha : X * twist κ = twist κ * X)
    (hb : X * swap 1 = swap 1 * X) : ∃ A : Mat κ, X = twice A := by
  let A := X.toBlocks₁₁
  let B := X.toBlocks₁₂
  let C := X.toBlocks₂₁
  let E := X.toBlocks₂₂
  have hx : X = fromBlocks A B C E := (fromBlocks_toBlocks X).symm
  rw [hx, twist, fromBlocks_multiply, fromBlocks_multiply] at ha
  rw [hx, swap, fromBlocks_multiply, fromBlocks_multiply] at hb
  have h₁ := congrArg Matrix.toBlocks₁₁ ha
  have h₂ := congrArg Matrix.toBlocks₁₁ hb
  have h₃ := congrArg Matrix.toBlocks₁₂ hb
  simp at h₁ h₂ h₃
  have hz : B = 0 := by
    rw [← h₂] at h₁
    ext i j
    exact neg_eq_self.mp (congrArg (fun M : Mat κ => M i j) h₁)
  exact ⟨A, by rw [hx, twice, ← h₃, ← h₂, hz]⟩

variable {G D : ι → Mat κ}
omit [Fintype ι] [DecidableEq ι] in
lemma PinFrame.step (a : PinFrame G D) : PinFrame (moreG G) (moreD D) := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · rintro (_ | i) <;> simp [moreG, twist, splitSign, fromBlocks_multiply, a.sq, negId]
  · rintro (_ | i) (_ | j) h <;> simp at h
    all_goals simp [moreG, twist, splitSign, fromBlocks_multiply, fromBlocks_neg]
    rw [a.anti _ _ h]
  · rintro (_ | i) <;> simp [moreG, twist, splitSign, fromBlocks_transpose, a.skew, fromBlocks_neg]
  · rintro (_ | i) <;> simp [moreD, swap, splitSign, fromBlocks_transpose, a.auxSymm]
  · rintro (_ | i) (_ | j) <;>
      simp [moreG, moreD, twist, swap, splitSign, fromBlocks_multiply, fromBlocks_neg, a.cross]
  · intro X h k
    obtain ⟨A, rfl⟩ := scalar_step X (h none) (k none)
    have hc (B : Mat κ) (he : twice A * splitSign B = splitSign B * twice A) :
        A * B = B * A := by
      simpa [twice, splitSign, fromBlocks_multiply] using congrArg Matrix.toBlocks₁₁ he
    obtain ⟨c, rfl⟩ := a.scalar A (fun i => hc _ (h (some i))) (fun i => hc _ (k (some i)))
    refine ⟨c, ?_⟩
    ext (i | i) (j | j) <;> simp [twice, Matrix.one_apply]

theorem pin_exists (α : Type) [f : Fintype α] :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (_ : Nonempty κ)
      (G D : α → Mat κ), PinFrame G D := by
  classical
  refine Fintype.induction_empty_option (P := fun t =>
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (_ : Nonempty κ)
      (G D : t → Mat κ), PinFrame G D) ?_ ?_ ?_ α
  · intro α β _ e ih
    obtain ⟨κ, _, _, _, G, D, a⟩ := ih
    refine ⟨κ, inferInstance, inferInstance, inferInstance, G ∘ e.symm, D ∘ e.symm,
      ⟨⟨⟨fun i => a.sq _, fun i j h => a.anti _ _ (e.symm.injective.ne h)⟩,
        fun i => a.skew _⟩, fun i => a.auxSymm _, fun i j => a.cross _ _, ?_⟩⟩
    intro X h k
    exact a.scalar X (fun i => by simpa using h (e i)) (fun i => by simpa using k (e i))
  · refine ⟨Unit, inferInstance, inferInstance, inferInstance, isEmptyElim, isEmptyElim,
      ⟨⟨⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩, fun i => isEmptyElim i⟩,
        fun i => isEmptyElim i, fun i => isEmptyElim i, ?_⟩⟩
    intro X _ _
    exact ⟨X () (), by ext i j; cases i; cases j; simp⟩
  · intro α _ ih
    obtain ⟨κ, _, _, _, G, D, a⟩ := ih
    exact ⟨κ ⊕ κ, inferInstance, inferInstance, inferInstance, _, _, a.step⟩

def blade (G : ι → Mat κ) (A : Mat ι) (i : ι) := ∑ j, A j i • G j

omit [Fintype κ] [DecidableEq κ] in
lemma blade_one (G : ι → Mat κ) (i : ι) : blade G 1 i = G i := by
  simp [blade, Matrix.one_apply]

omit [DecidableEq ι] [DecidableEq κ] [Fintype κ] in
lemma blade_mul (G : ι → Mat κ) (A B : Mat ι) (i : ι) :
    blade G (A * B) i = blade (blade G A) B i := by
  simp only [blade, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

omit [DecidableEq ι] in
lemma PinFrame.blade_cross (a : PinFrame G D) (A : Mat ι) (i j : ι) :
    blade G A i * D j = -(D j * blade G A i) := by
  simp [blade, Finset.sum_mul, Finset.mul_sum, a.cross,
    Finset.sum_neg_distrib]

end RH381253
end

open Matrix
noncomputable section
namespace RH381253

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {G D : ι → Mat κ} {A B : Mat ι}

lemma PinFrame.transform (a : PinFrame G D) (ha : Aᵀ * A = 1) :
    PinFrame (blade G A) D := by
  have h (i j : ι) : blade G A i * blade G A j + blade G A j * blade G A i =
      (1 : Mat ι) i j • (-1 + -1 : Mat κ) := by
    unfold blade
    rw [← ha, Matrix.mul_apply, Finset.sum_smul, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      Finset.sum_eq_single x]
    · simp [smul_smul, mul_comm, a.sq, smul_add]
    · intro y _ hy
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
        a.anti _ _ hy.symm, smul_neg, smul_neg, neg_add_cancel]
    · simp
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, a.auxSymm, a.blade_cross A, ?_⟩
  · intro i
    have hh := h i i
    rw [Matrix.one_apply_eq, one_smul] at hh
    ext x y
    have he := congrArg (fun M : Mat κ => M x y) hh
    simp only [Matrix.add_apply] at he
    linarith
  · intro i j hij
    have hh := h i j
    rw [Matrix.one_apply_ne hij, zero_smul] at hh
    exact eq_neg_of_add_eq_zero_left hh
  · intro i
    simp [blade, Matrix.transpose_sum, a.skew, Finset.sum_neg_distrib]
  · intro X hx hd
    refine a.scalar X (fun i => ?_) hd
    have hi : blade (blade G A) Aᵀ i = G i := by
      rw [← blade_mul, mul_eq_one_comm.mp ha, blade_one]
    rw [← hi]
    change X * (∑ j, Aᵀ j i • blade G A j) = (∑ j, Aᵀ j i • blade G A j) * X
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hx]

def Carries (G D : ι → Mat κ) (A : Mat ι) (X : Mat κ) : Prop :=
  (∀ i, X * G i = blade G A i * X) ∧ (∀ i, X * D i = D i * X)

omit [DecidableEq ι] [DecidableEq κ] in
lemma blade_push {X : Mat κ} (h : ∀ i, X * G i = blade G A i * X) (B : Mat ι) (i : ι) :
    X * blade G B i = blade G (A * B) i * X := by
  rw [blade_mul]
  unfold blade at *
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h]

omit [DecidableEq ι] [DecidableEq κ] in
lemma Carries.mul {X Y : Mat κ} (h : Carries G D A X) (k : Carries G D B Y) :
    Carries G D (A * B) (X * Y) := by
  constructor
  · intro i
    rw [mul_assoc, k.1, ← mul_assoc, blade_push h.1, mul_assoc]
  · intro i
    rw [mul_assoc, k.2, ← mul_assoc, h.2, mul_assoc]

def pinStep (G : ι → Mat κ) (A : Mat ι) (i : ι) (X : Mat κ) :=
  (1/2 : ℝ) • (X - blade G A i * X * G i)

def pinAvg (G : ι → Mat κ) (A : Mat ι) (s : List ι) :=
  s.foldr (pinStep G A) 1

omit [DecidableEq ι] in
lemma pinAvg_cont (G : ι → Mat κ) (s : List ι) :
    Continuous fun A => pinAvg G A s := by
  induction s with
  | nil => exact continuous_const
  | cons i s ih =>
    change Continuous fun A => pinStep G A i (pinAvg G A s)
    unfold pinStep blade
    fun_prop

lemma pinAvg_one (a : PinFrame G D) (s : List ι) : pinAvg G 1 s = 1 := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    change pinStep G 1 i (pinAvg G 1 s) = _
    rw [pinStep, ih, blade_one, mul_one, a.sq]
    module

lemma pinAvg_spec (a : PinFrame G D) (ha : Aᵀ * A = 1) (s : List ι) :
    (∀ i ∈ s, pinAvg G A s * G i = blade G A i * pinAvg G A s) ∧
    (∀ i, pinAvg G A s * D i = D i * pinAvg G A s) := by
  have b := a.transform ha
  induction s with
  | nil => simp [pinAvg]
  | cons i s ih =>
    let X := pinAvg G A s
    have step (U V : Mat κ) (h : X * U = V * X)
        (h₁ : G i * U = -(U * G i)) (h₂ : blade G A i * V = -(V * blade G A i)) :
        pinStep G A i X * U = V * pinStep G A i X := by
      rw [pinStep, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, h, mul_assoc _ (G i),
        h₁, Matrix.mul_neg, ← mul_assoc _ U, mul_assoc _ X U, h, ← mul_assoc _ V, h₂,
        Matrix.neg_mul, Matrix.neg_mul, neg_neg, mul_assoc V, mul_assoc V]
    constructor
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · change pinStep G A j X * _ = _ * pinStep G A j X
        rw [pinStep, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub,
          mul_assoc _ (G j), a.sq, Matrix.mul_neg, mul_one,
          ← mul_assoc (blade G A j), ← mul_assoc (blade G A j), b.sq,
          Matrix.neg_mul, one_mul, Matrix.neg_mul, sub_neg_eq_add, sub_neg_eq_add, add_comm]
      · by_cases e : i = j
        · subst j
          change pinStep G A i X * _ = _ * pinStep G A i X
          rw [pinStep, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub,
            mul_assoc _ (G i), a.sq, Matrix.mul_neg, mul_one,
            ← mul_assoc (blade G A i), ← mul_assoc (blade G A i), b.sq,
            Matrix.neg_mul, one_mul, Matrix.neg_mul, sub_neg_eq_add, sub_neg_eq_add, add_comm]
        · exact step _ _ (ih.1 j hj) (a.anti _ _ e) (b.anti _ _ e)
    · exact fun j => step _ _ (ih.2 j) (a.cross i j) (b.cross i j)

end RH381253
end

open Matrix
noncomputable section
namespace RH381253
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P T : Mat ι}

lemma Reflected.range_symm (a : Reflected P T) : (onRange P T)ᵀ = onRange P T := by
  rw [onRange, transpose_add, transpose_sub, transpose_one, transpose_mul, a.symm, a.orth, a.comm]

lemma Reflected.range_sq (a : Reflected P T) : onRange P T * onRange P T = 1 := by
  calc
    _ = (1 - P + T * P) * onRange P T := rfl
    _ = 1 := by
      rw [add_mul, sub_mul, one_mul, a.left_range, mul_assoc, a.left_range, ← mul_assoc,
        a.invol, one_mul, onRange]
      abel

lemma Reflected.range_tr (a : Reflected P T) :
    (onRange P T).trace = (Fintype.card ι : ℝ) - 2 * negRank P T := by
  rw [onRange, trace_add, trace_sub, trace_one, a.neg_trace]
  ring

lemma invol_basis {T : Mat ι} (hs : Tᵀ = T) (ht : T * T = 1) :
    ∃ (V : Mat ι) (d : ι → ℝ), Vᵀ * V = 1 ∧ T * V = V * diagonal d ∧
      (∀ i, d i = -1 ∨ d i = 1) ∧ T.trace = ∑ i, d i := by
  have h : T.IsHermitian := isHermitian_iff_isSymm.mpr hs
  let V : Mat ι := h.eigenvectorUnitary
  let d : ι → ℝ := h.eigenvalues
  have hv : Vᵀ * V = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact h.eigenvectorUnitary.property.1
  have he : T = V * diagonal d * Vᵀ := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact h.spectral_theorem
  have hu : T * V = V * diagonal d := by
    rw [he, mul_assoc, hv, mul_one]
  refine ⟨V, d, hv, hu, ?_, ?_⟩
  · have hd : diagonal d * diagonal d = 1 := by
      calc
        _ = Vᵀ * (T * (T * V)) := by rw [hu, ← mul_assoc T, hu, ← mul_assoc, ← mul_assoc, hv, one_mul]
        _ = 1 := by rw [← mul_assoc T, ht, one_mul, hv]
    rw [diagonal_mul_diagonal] at hd
    intro i
    have hi := congrArg (fun M : Mat ι => M i i) hd
    simp only [diagonal_apply_eq, Matrix.one_apply_eq] at hi
    rcases mul_eq_zero.mp (show (d i - 1) * (d i + 1) = 0 by nlinarith) with e | e
    · exact .inr (by linarith)
    · exact .inl (by linarith)
  · rw [he, trace_mul_cycle, hv, one_mul, trace_diagonal]

def signOn (s : Finset ι) (i : ι) : ℝ := if i ∈ s then -1 else 1

lemma invol_neg_set {k : ℕ} (hs : Tᵀ = T) (ht : T * T = 1)
    (hk : T.trace = (Fintype.card ι : ℝ) - 2 * k) :
    ∃ (V : Mat ι) (s : Finset ι), Vᵀ * V = 1 ∧ T * V = V * diagonal (signOn s) ∧ s.card = k := by
  obtain ⟨V, d, hv, he, hd, htr⟩ := invol_basis hs ht
  let s := Finset.univ.filter (fun i => d i = -1)
  have h (i : ι) : d i = signOn s i := by
    rcases hd i with hi | hi <;> norm_num [signOn, s, hi]
  refine ⟨V, s, hv, by rw [← funext h, he], ?_⟩
  have hx : ∑ i, d i = (Fintype.card ι : ℝ) - 2 * s.card := by
    have hh (i : ι) : d i = 1 - 2 * (if i ∈ s then (1 : ℝ) else 0) := by
      rw [h, signOn]
      split <;> norm_num
    simp_rw [hh]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
    simp
  exact_mod_cast (show (s.card : ℝ) = k by linarith)

def pinSign (k : ℕ) : ℝ := (-1) ^ (k * (k + 1) / 2)

lemma pinSign_step (k : ℕ) : pinSign (k+1) = (-1 : ℝ) ^ (k+1) * pinSign k := by
  have h : (k+1) * (k+1+1) / 2 = k+1 + k * (k+1) / 2 := by
    rw [show (k+1) * (k+1+1) = 2 * (k+1) + k * (k+1) by ring]
    omega
  rw [pinSign, h, pow_add, pinSign]

lemma pinSign_two (k : ℕ) : pinSign (k+2) = -pinSign k := by
  rw [pinSign_step, pinSign_step, ← mul_assoc, ← pow_add,
    show k + 1 + 1 + (k + 1) = 2 * (k+1) + 1 by omega, pow_succ, pow_mul]
  norm_num

lemma pinSign_four (k : ℕ) : pinSign (k+4) = pinSign k := by
  rw [pinSign_two (k+2), pinSign_two, neg_neg]

lemma pinSign_mod (k : ℕ) : pinSign k = pinSign (k % 4) := by
  induction k using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 4
    · rw [Nat.mod_eq_of_lt hn]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
    rw [add_comm, pinSign_four, ih m (by omega), Nat.add_mod_right]

lemma pinSign_dvd {k l : ℕ} (he : (2 : ℤ) ∣ (k : ℤ) - l) (hs : pinSign k = pinSign l) :
    (4 : ℤ) ∣ (k : ℤ) - l := by
  rw [pinSign_mod k, pinSign_mod l] at hs
  by_contra hn
  have h : k % 4 = l % 4 + 2 ∨ l % 4 = k % 4 + 2 := by omega
  rcases h with h | h
  · rw [h, pinSign_two] at hs
    exact (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)) (neg_eq_self.mp hs)
  · rw [h, pinSign_two] at hs
    exact (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)) (neg_eq_self.mp hs.symm)

end RH381253
end

open Matrix Filter Topology
noncomputable section
namespace RH381253

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {G D : ι → Mat κ} {A B : Mat ι}

omit [Fintype ι] in
lemma pin_word (a : PinFrame G D) (s : Finset ι) :
    ∃ X : Mat κ, Xᵀ * X = 1 ∧ X * X = pinSign s.card • (1 : Mat κ) ∧
      (∀ i, X * G i = ((-1 : ℝ)^s.card * signOn s i) • (G i * X)) ∧
      (∀ i, X * D i = (-1 : ℝ)^s.card • (D i * X)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp [pinSign, signOn]⟩
  | @insert i s hi ih =>
    obtain ⟨X, hx, hxx, hg, hd⟩ := ih
    refine ⟨G i * X, ?_, ?_, ?_, ?_⟩
    · rw [transpose_mul, a.skew, mul_assoc, ← mul_assoc _ (G i), Matrix.neg_mul, a.sq,
        neg_neg, one_mul, hx]
    · have h := hg i
      rw [signOn, if_neg hi, mul_one] at h
      rw [← mul_assoc, mul_assoc _ X, h, Matrix.mul_smul, ← mul_assoc (G i), a.sq,
        Matrix.neg_mul, one_mul, Matrix.smul_mul, Matrix.neg_mul, hxx, smul_neg, smul_smul,
        Finset.card_insert_of_notMem hi, pinSign_step, pow_succ, mul_neg_one, neg_mul, neg_smul]
    · intro j
      rw [mul_assoc, hg, Matrix.mul_smul, Finset.card_insert_of_notMem hi, pow_succ,
        ← mul_assoc, ← mul_assoc]
      by_cases e : i = j
      · subst j
        simp [signOn, hi]
      · rw [a.anti i j e, Matrix.neg_mul, smul_neg]
        by_cases hj : j ∈ s <;> simp [signOn, Ne.symm e, hj]
    · intro j
      rw [mul_assoc, hd, Matrix.mul_smul, ← mul_assoc, a.cross, Matrix.neg_mul,
        smul_neg, mul_assoc, Finset.card_insert_of_notMem hi, pow_succ, mul_neg_one, neg_smul]

omit [Fintype κ] [DecidableEq κ] in
lemma blade_diag (G : ι → Mat κ) (V : Mat ι) (d : ι → ℝ) (i : ι) :
    blade G (V * diagonal d) i = d i • blade G V i := by
  rw [blade_mul]
  simp [blade, diagonal_apply]

lemma pin_involution (a : PinFrame G D) (hs : Aᵀ = A) (ht : A * A = 1) {k : ℕ}
    (hk : A.trace = (Fintype.card ι : ℝ) - 2 * k) :
    ∃ X : Mat κ, Xᵀ * X = 1 ∧ X * X = pinSign k • (1 : Mat κ) ∧
      (∀ i, X * G i = (-1 : ℝ)^k • (blade G A i * X)) ∧
      (∀ i, X * D i = (-1 : ℝ)^k • (D i * X)) := by
  obtain ⟨V, s, hv, he, rfl⟩ := invol_neg_set hs ht hk
  obtain ⟨X, hx, hxx, hg, hd⟩ := pin_word (a.transform hv) s
  refine ⟨X, hx, hxx, ?_, hd⟩
  have h (i : ι) : X * blade G V i = (-1 : ℝ)^s.card • (blade (blade G A) V i * X) := by
    rw [← blade_mul, he, blade_diag, Matrix.smul_mul, smul_smul, hg]
  intro i
  have eq (F : ι → Mat κ) : blade (blade F V) Vᵀ i = F i := by
    rw [← blade_mul, mul_eq_one_comm.mp hv, blade_one]
  rw [← eq G, ← eq (blade G A)]
  simp only [blade, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul] at h ⊢
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h, smul_comm]

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y]

lemma tube_eventually {Z : Type} [TopologicalSpace Z] (z : Z) {p : Z → Y → Prop}
    (ho : IsOpen {q : Z × Y | p q.1 q.2}) (hp : ∀ y, p z y) :
    ∀ᶠ w in 𝓝 z, ∀ y, p w y := by
  have hc := isClosedMap_fst_of_compactSpace _ ho.isClosed_compl
  have he : z ∉ Prod.fst '' {q : Z × Y | p q.1 q.2}ᶜ := by
    rintro ⟨⟨x,y⟩, h, rfl⟩
    exact h (hp y)
  filter_upwards [hc.isOpen_compl.mem_nhds he] with w hw y
  by_contra h
  exact hw ⟨(w,y), h, rfl⟩

def SliceLift (G D : ι → Mat κ) (A : Y → Mat ι) : Prop :=
  ∃ X : Y → Mat κ, Continuous X ∧ ∀ y, (X y).det ≠ 0 ∧ Carries G D (A y) (X y)

omit [CompactSpace Y] in
lemma slice_step (a : PinFrame G D) {F H : Y → Mat ι}
    (hf : Continuous F) (hh : Continuous H)
    (of' : ∀ y, (F y)ᵀ * F y = 1) (oh : ∀ y, (H y)ᵀ * H y = 1)
    (hn : ∀ y, (pinAvg G (H y * (F y)ᵀ) Finset.univ.toList).det ≠ 0)
    (h : SliceLift G D F) : SliceLift G D H := by
  obtain ⟨X, hx, hu⟩ := h
  refine ⟨fun y => pinAvg G (H y * (F y)ᵀ) Finset.univ.toList * X y,
    ((pinAvg_cont G _).comp (hh.mul hf.matrix_transpose)).mul hx, fun y => ⟨?_, ?_⟩⟩
  · rw [det_mul]
    exact mul_ne_zero (hn y) (hu y).1
  · have he : (H y * (F y)ᵀ)ᵀ * (H y * (F y)ᵀ) = 1 := by
      rw [transpose_mul, transpose_transpose, mul_assoc, ← mul_assoc (H y)ᵀ, oh,
        one_mul, mul_eq_one_comm.mp (of' y)]
    have hb := pinAvg_spec a he Finset.univ.toList
    have hc : Carries G D (H y * (F y)ᵀ) (pinAvg G (H y * (F y)ᵀ) Finset.univ.toList) :=
      ⟨fun i => hb.1 i (by simp), hb.2⟩
    simpa only [mul_assoc, of' y, mul_one] using hc.mul (hu y).2

theorem pin_lift (a : PinFrame G D) (F : ℝ → Y → Mat ι)
    (hf : Continuous (Function.uncurry F)) (ho : ∀ x y, (F x y)ᵀ * F x y = 1)
    (h0 : ∀ y, F 0 y = 1) : SliceLift G D (F 1) := by
  let S := {x | SliceLift G D (F x)}
  have hc (x : ℝ) : Continuous (F x) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have loc (x : ℝ) : ∀ᶠ z in 𝓝 x, z ∈ S ↔ x ∈ S := by
    have aux (g h : ℝ × Y → Mat ι) (cg : Continuous g) (ch : Continuous h)
        (he : ∀ y, g (x,y) * (h (x,y))ᵀ = 1) :
        ∀ᶠ z in 𝓝 x, ∀ y, (pinAvg G (g (z,y) * (h (z,y))ᵀ) Finset.univ.toList).det ≠ 0 := by
      refine tube_eventually x (isOpen_ne_fun
        ((pinAvg_cont G _).comp (cg.mul ch.matrix_transpose)).matrix_det continuous_const) ?_
      intro y
      rw [he, pinAvg_one a, det_one]
      exact one_ne_zero
    have cp := (hc x).comp (continuous_snd (X := ℝ))
    filter_upwards [aux _ _ hf cp (fun y => mul_eq_one_comm.mp (ho x y)),
      aux _ _ cp hf (fun y => mul_eq_one_comm.mp (ho x y))] with z hz hz'
    exact ⟨slice_step a (hc z) (hc x) (ho z) (ho x) hz',
      slice_step a (hc x) (hc z) (ho x) (ho z) hz⟩
  have cl : IsClopen S := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      exact fun x hx => (loc x).mono fun _ h he => hx (h.mp he)
    · exact isOpen_iff_mem_nhds.mpr fun x hx => (loc x).mono fun _ h => h.mpr hx
  have hz : 0 ∈ S := ⟨fun _ => 1, continuous_const, fun y => by simp [h0, Carries, blade_one]⟩
  change (1 : ℝ) ∈ S
  rw [(isClopen_iff.mp cl).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨_, hz⟩)]
  trivial

end RH381253
end

open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace RH381253

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {G D : ι → Mat κ} {A B T R : Mat ι} {X Y U V : Mat κ}

lemma inverse_cont {Z : Type} [TopologicalSpace Z] {F : Z → Mat κ}
    (hc : Continuous F) (hu : ∀ z, (F z).det ≠ 0) : Continuous fun z => (F z)⁻¹ := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hi : ContinuousAt Inv.inv (F z) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hu z)
  exact hi.comp hc.continuousAt

lemma ratio_comm {P Q : Mat κ} (hu : IsUnit X.det) (h : X * P = Q * X)
    (k : Y * P = Q * Y) : X⁻¹ * Y * P = P * (X⁻¹ * Y) := by
  have eq : X⁻¹ * Q = P * X⁻¹ := by
    calc
      _ = X⁻¹ * (Q * X) * X⁻¹ := by rw [mul_assoc, mul_assoc, mul_nonsing_inv _ hu, mul_one]
      _ = _ := by rw [← h, ← mul_assoc, nonsing_inv_mul _ hu, one_mul]
  rw [mul_assoc, k, ← mul_assoc, eq, mul_assoc]

omit [DecidableEq ι] [DecidableEq κ] in
lemma signed_push {e : ℝ} (h : ∀ i, V * G i = e • (blade G R i * V)) (A : Mat ι) (i : ι) :
    V * blade G A i = e • (blade G (R * A) i * V) := by
  rw [blade_mul]
  change V * (∑ j, A j i • G j) = e • ((∑ j, A j i • blade G R j) * V)
  rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, h, smul_comm, Matrix.smul_mul]

omit [DecidableEq ι] in
lemma pin_ratio (a : PinFrame G D) {e : ℝ} (hx : Carries G D A X) (hy : Carries G D B Y)
    (hu : ∀ i, U * G i = e • (blade G T i * U)) (hu' : ∀ i, U * D i = e • (D i * U))
    (hv : ∀ i, V * G i = e • (blade G R i * V)) (hv' : ∀ i, V * D i = e • (D i * V))
    (he : B * T = R * A) (hn : IsUnit (V * X).det) :
    ∃ c : ℝ, (V * X)⁻¹ * (Y * U) = c • (1 : Mat κ) := by
  apply a.scalar
  · intro i
    refine ratio_comm (Q := e • blade G (R * A) i) hn ?_ ?_
    · rw [mul_assoc, hx.1, ← mul_assoc, signed_push hv, Matrix.smul_mul, mul_assoc, Matrix.smul_mul]
    · rw [mul_assoc, hu, Matrix.mul_smul, ← mul_assoc, blade_push hy.1, he,
        mul_assoc, Matrix.smul_mul]
  · intro i
    refine ratio_comm (Q := e • D i) hn ?_ ?_
    · rw [mul_assoc, hx.2, ← mul_assoc, hv', Matrix.smul_mul, mul_assoc, Matrix.smul_mul]
    · rw [mul_assoc, hu', Matrix.mul_smul, ← mul_assoc, hy.2, mul_assoc, Matrix.smul_mul]

lemma pinSign_abs (k : ℕ) : |pinSign k| = 1 := by simp [pinSign]

lemma compare_signs [Nonempty κ] {k l : ℕ} {F : Circle → Mat κ}
    (hc : Continuous F) (hn : ∀ z, (F z).det ≠ 0)
    (hu : U * U = pinSign k • (1 : Mat κ)) (hv : V * V = pinSign l • (1 : Mat κ))
    (ho : Vᵀ * V = 1)
    (hr : ∀ z, ∃ c : ℝ, (V * F z)⁻¹ * (F (-z) * U) = c • (1 : Mat κ)) :
    pinSign k = pinSign l := by
  let i := Classical.arbitrary κ
  let c := fun z => ((V * F z)⁻¹ * (F (-z) * U)) i i
  have hunit (z : Circle) : (V * F z).det ≠ 0 := by
    rw [det_mul]
    exact mul_ne_zero (det_ne_zero_of_left_inverse ho) (hn z)
  have cc : Continuous c := by
    have hi := inverse_cont (continuous_const.mul hc) hunit
    exact ((hi.mul ((hc.comp continuous_neg).mul continuous_const)).matrix_elem i i)
  have rel (z : Circle) : F (-z) * U = c z • (V * F z) := by
    obtain ⟨b, hb⟩ := hr z
    have eq : c z = b := by simp [c, hb]
    rw [eq]
    have h := congrArg (fun M => (V * F z) * M) hb
    rw [← mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hunit z)), one_mul,
      Matrix.mul_smul, mul_one] at h
    exact h
  have prod (z : Circle) : pinSign k = c (-z) * c z * pinSign l := by
    have q := rel (-z)
    rw [neg_neg] at q
    have p := congrArg (fun M => M * U) q
    rw [mul_assoc, hu, Matrix.mul_smul, mul_one, Matrix.smul_mul, mul_assoc, rel,
      Matrix.mul_smul, ← mul_assoc, hv, Matrix.smul_mul, one_mul, smul_smul, smul_smul] at p
    exact (smul_left_injective ℝ (show F z ≠ 0 from fun h => hn z (by rw [h, det_zero]))) p
  have nz (z : Circle) : c z ≠ 0 := by
    intro h
    have := prod z
    rw [h, mul_zero, zero_mul] at this
    exact (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)) this
  have pos : 0 ≤ c (-1) * c 1 := by
    rcases le_total 0 (c (-1)) with h | h <;> rcases le_total 0 (c 1) with g | g
    · exact mul_nonneg h g
    · obtain ⟨z, hz⟩ := intermediate_value_univ 1 (-1) cc (show 0 ∈ Set.Icc _ _ from ⟨g,h⟩)
      exact (nz z hz).elim
    · obtain ⟨z, hz⟩ := intermediate_value_univ (-1) 1 cc (show 0 ∈ Set.Icc _ _ from ⟨h,g⟩)
      exact (nz z hz).elim
    · exact mul_nonneg_of_nonpos_of_nonpos h g
  have eq := congrArg abs (prod 1)
  rw [abs_mul, abs_of_nonneg pos, pinSign_abs, pinSign_abs, mul_one] at eq
  rw [prod 1, ← eq, one_mul]

end RH381253
end

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace RH381253

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B T R P Q : Mat ι}

lemma polar_action (ht : Tᵀ = T) (ht' : T * T = 1) (hr : Rᵀ = R) (hr' : R * R = 1)
    (he : B * T = R * A) : polar B * T = R * polar A := by
  have hm : modulus A = T * modulus B * T := by
    have hp : 0 ≤ T * modulus B * T := by
      have hh := star_left_conjugate_nonneg (show 0 ≤ modulus B from CFC.sqrt_nonneg _) T
      rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ht] at hh
    refine (CFC.sqrt_eq_iff _ _ (gram_nonneg A) hp).mpr ?_
    calc
      _ = T * (modulus B * modulus B) * T := by
        simp only [mul_assoc, show T * (T * (modulus B * T)) = modulus B * T by
          rw [← mul_assoc, ht', one_mul]]
      _ = (B * T)ᵀ * (B * T) := by rw [modulus_sq, transpose_mul, ht]; simp only [mul_assoc]
      _ = _ := by rw [he, transpose_mul, hr, mul_assoc, ← mul_assoc R, hr', one_mul]
  rw [polar, polar, hm, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv ht',
    ← mul_assoc R, ← he]
  simp only [mul_assoc, show T * (T * ((modulus B)⁻¹ * T)) = (modulus B)⁻¹ * T by
    rw [← mul_assoc, ht', one_mul]]

lemma conjugate_involution (ht : Tᵀ = T) (ht' : T * T = 1) (ha : Aᵀ * A = 1) :
    (A * T * Aᵀ)ᵀ = A * T * Aᵀ ∧ (A * T * Aᵀ) * (A * T * Aᵀ) = 1 ∧
    (A * T * Aᵀ).trace = T.trace := by
  refine ⟨by rw [transpose_mul, transpose_transpose, transpose_mul, ht, mul_assoc], ?_, ?_⟩
  · rw [mul_assoc, ← mul_assoc Aᵀ, ← mul_assoc Aᵀ, ha, one_mul, mul_assoc A,
      ← mul_assoc T, ht', one_mul, mul_eq_one_comm.mp ha]
  · rw [trace_mul_cycle, ha, one_mul]

def equator (z : Circle) : Vec 2 := ![(z : ℂ).re, (z : ℂ).im]

lemma equator_cont : Continuous equator := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact Complex.continuous_re.comp continuous_subtype_val
  · exact Complex.continuous_im.comp continuous_subtype_val

lemma equator_ne (z : Circle) : equator z ≠ 0 := by
  intro h
  exact Circle.coe_ne_zero z (Complex.ext (congrFun h 0) (congrFun h 1))

lemma equator_neg (z : Circle) : equator (-z) = -equator z := by
  funext i
  fin_cases i <;> simp [equator]

def cap (x : ℝ) (z : Circle) : Vec 3 :=
  ![x * (z : ℂ).re, x * (z : ℂ).im, 1 - x]

lemma cap_cont : Continuous (Function.uncurry cap) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [Function.uncurry, cap] <;> fun_prop

lemma cap_ne (x : ℝ) (z : Circle) : cap x z ≠ 0 := by
  intro h
  have hx : 1 - x = 0 := congrFun h 2
  have he := (sub_eq_zero.mp hx).symm
  subst x
  apply Circle.coe_ne_zero z
  exact Complex.ext (by simpa [cap] using congrFun h 0) (by simpa [cap] using congrFun h 1)

lemma cap_neg (z : Circle) : cap 1 (-z) = -cap 1 z := by
  funext i
  fin_cases i <;> simp [cap]

lemma cap_zero (z : Circle) : cap 0 z = cap 0 1 := by simp [cap]

lemma circle_even {Z : Type} [TopologicalSpace Z] [PreconnectedSpace Z] [Neg Z] [Nonempty Z]
    [Nonempty ι] (a : Reflected P T) (b : Reflected Q R) (g : Z → Mat ι)
    (hc : Continuous g) (ho : ∀ x, (g x)ᵀ * g x = 1)
    (he : ∀ x, ‖Q * g x - g x * P‖ < 1)
    (hi : ∀ x, g (-x) * T = R * g x) : 2 ∣ indexDiff P T Q R := by
  let z := Classical.arbitrary Z
  let W := fun x => transport P Q (g z) (g x)
  have hw : Continuous W := by unfold W transport; fun_prop
  have hn (x) : (W x).det ≠ 0 :=
    transport_inj a.proj b.proj (ho x) (ho z) (he x) (he z)
  have hd := congrArg Matrix.det (transport_eq a b (g z) (hi z))
  change (W (-z) * _).det = (_ * W z).det at hd
  rw [det_mul, det_mul, a.onRange_det, b.onRange_det] at hd
  have hn' : (W (-z)).det ≠ -(W z).det := by
    intro hz
    have hm : (0 : ℝ) ∈ Set.range (fun t => (W t).det) := by
      rcases le_total (W z).det 0 with h | h
      · exact intermediate_value_univ z (-z) hw.matrix_det ⟨h, by linarith⟩
      · exact intermediate_value_univ (-z) z hw.matrix_det ⟨by linarith, h⟩
    obtain ⟨t, ht⟩ := hm
    exact hn t ht
  unfold indexDiff
  rcases Nat.even_or_odd (negRank P T) with h₁ | h₁ <;>
    rcases Nat.even_or_odd (negRank Q R) with h₂ | h₂
  · obtain ⟨i, hi⟩ := h₁
    obtain ⟨j, hj⟩ := h₂
    omega
  · rw [h₁.neg_one_pow, h₂.neg_one_pow, mul_one, neg_one_mul] at hd
    exact (hn' hd).elim
  · rw [h₁.neg_one_pow, h₂.neg_one_pow, mul_neg_one, one_mul] at hd
    exact (hn' (neg_eq_iff_eq_neg.mp hd)).elim
  · obtain ⟨i, hi⟩ := h₁
    obtain ⟨j, hj⟩ := h₂
    omega

end RH381253
end

open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace RH381253

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q T R : Mat ι}

theorem cap_four (a : Reflected P T) (b : Reflected Q R) (F : ℝ → Circle → Mat ι)
    (hf : Continuous (Function.uncurry F)) (ho : ∀ x z, (F x z)ᵀ * F x z = 1)
    (hz : ∀ z, F 0 z = F 0 1)
    (he : ∀ z, F 1 (-z) * onRange P T = onRange Q R * F 1 z)
    (hd : 2 ∣ indexDiff P T Q R) : 4 ∣ indexDiff P T Q R := by
  obtain ⟨κ, _, _, _, G, D, c⟩ := pin_exists ι
  let K := F 0 1
  have hk : Kᵀ * K = 1 := ho 0 1
  let A := fun x z => F x z * Kᵀ
  have ha (x z) : (A x z)ᵀ * A x z = 1 := by
    unfold A
    rw [transpose_mul, transpose_transpose, mul_assoc, ← mul_assoc (F x z)ᵀ, ho,
      one_mul, mul_eq_one_comm.mp hk]
  have h0 (z) : A 0 z = 1 := by
    rw [show A 0 z = F 0 z * Kᵀ from rfl, hz]
    exact mul_eq_one_comm.mp hk
  obtain ⟨X, hx, hu⟩ := pin_lift c A (hf.mul continuous_const) ha h0
  obtain ⟨hs, ht, htr⟩ := conjugate_involution a.range_symm a.range_sq hk
  obtain ⟨U, _, u, ug, ud⟩ := pin_involution c hs ht (htr.trans a.range_tr)
  obtain ⟨V, hv, v, vg, vd⟩ := pin_involution c b.range_symm b.range_sq b.range_tr
  have ep : (-1 : ℝ)^negRank P T = (-1 : ℝ)^negRank Q R := by
    unfold indexDiff at hd
    rcases Nat.even_or_odd (negRank P T) with h | h <;>
      rcases Nat.even_or_odd (negRank Q R) with k | k <;>
      rw [h.neg_one_pow, k.neg_one_pow]
    all_goals obtain ⟨i, hi⟩ := h; obtain ⟨j, hj⟩ := k; omega
  rw [ep] at ug ud
  refine pinSign_dvd hd (compare_signs hx (fun z => (hu z).1) u v hv ?_)
  intro z
  have eq : A 1 (-z) * (K * onRange P T * Kᵀ) = onRange Q R * A 1 z := by
    unfold A
    rw [mul_assoc, ← mul_assoc Kᵀ, ← mul_assoc Kᵀ, hk, one_mul, ← mul_assoc, he, mul_assoc]
  refine pin_ratio c (hu z).2 (hu (-z)).2 ug ud vg vd eq ?_
  rw [det_mul]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (det_ne_zero_of_left_inverse hv) (hu z).1)

variable [Nonempty ι]

lemma sphere_four (a : Reflected P T) (b : Reflected Q R) (g : ℝ → Circle → Mat ι)
    (hc : Continuous (Function.uncurry g)) (ho : ∀ x z, (g x z)ᵀ * g x z = 1)
    (hn : ∀ x z, ‖Q * g x z - g x z * P‖ < 1)
    (hz : ∀ z, g 0 z = g 0 1)
    (he : ∀ z, g 1 (-z) * T = R * g 1 z) : 4 ∣ indexDiff P T Q R := by
  let W := fun x z => transport P Q (g 0 1) (g x z)
  have hw : Continuous (Function.uncurry W) := by
    change Continuous fun p : ℝ × Circle => transport P Q (g 0 1) (Function.uncurry g p)
    unfold transport
    fun_prop
  have hu (x z) : (W x z).det ≠ 0 :=
    transport_inj a.proj b.proj (ho x z) (ho 0 1) (hn x z) (hn 0 1)
  refine cap_four a b (fun x z => polar (W x z)) ?_ (fun x z => polar_orth (hu x z))
    ?_ ?_ (circle_even a b (g 1) (hc.comp (continuous_const.prodMk continuous_id))
      (ho 1) (hn 1) he)
  · exact continuous_iff_continuousAt.mpr fun p => (polar_cont (hu p.1 p.2)).comp (f := Function.uncurry W) hw.continuousAt
  · intro z
    unfold W
    rw [hz z]
  · intro z
    exact polar_action a.range_symm a.range_sq b.range_symm b.range_sq
      (transport_eq a b (g 0 1) (he z))

def sweep (x : ℝ) (z : Circle) := cap (min 1 (max 0 x)) z

lemma sweep_cont : Continuous (Function.uncurry sweep) :=
  cap_cont.comp ((continuous_const.min (continuous_const.max continuous_fst)).prodMk continuous_snd)

lemma sweep_range : IsCompact (Set.range (Function.uncurry sweep)) := by
  have eq : Set.range (Function.uncurry sweep) =
      Function.uncurry cap '' (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set Circle)) := by
    ext v
    constructor
    · rintro ⟨⟨x,z⟩, rfl⟩
      exact ⟨(min 1 (max 0 x), z), ⟨⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩,
        trivial⟩, rfl⟩
    · rintro ⟨⟨x,z⟩, ⟨⟨h,k⟩,_⟩, rfl⟩
      exact ⟨(x,z), by simp [Function.uncurry, sweep, max_eq_right (show 0 ≤ x from h),
        min_eq_right (show x ≤ 1 from k)]⟩
  rw [eq]
  exact (isCompact_Icc.prod isCompact_univ).image cap_cont

theorem sphere_test (r : ℕ) (hr : r ≤ 2) :
    ∃ S : Set (Vec (r+1)), IsCompact S ∧ (∀ y ∈ S, y ≠ 0) ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (P T Q R : Mat ι), Reflected P T → Reflected Q R → ∀ g : Vec (r+1) → Mat ι,
      ContinuousOn g S → (∀ y ∈ S, (g y)ᵀ * g y = 1) →
      (∀ y ∈ S, ‖Q * g y - g y * P‖ < 1) →
      (∀ y ∈ S, g (-y) * T = R * g y) → 2 ^ r ∣ indexDiff P T Q R := by
  interval_cases r
  · exact ⟨∅, isCompact_empty, by simp, by simp⟩
  · refine ⟨Set.range equator, isCompact_range equator_cont, ?_, ?_⟩
    · rintro _ ⟨z,rfl⟩
      exact equator_ne z
    intro ι _ _ _ P T Q R a b g hc ho hn hi
    rw [pow_one]
    refine circle_even a b (g ∘ equator) (hc.comp_continuous equator_cont
      (fun z => Set.mem_range_self z)) (fun z => ho _ (Set.mem_range_self z))
      (fun z => hn _ (Set.mem_range_self z)) ?_
    intro z
    rw [Function.comp_apply, equator_neg]
    exact hi _ (Set.mem_range_self z)
  · refine ⟨_, sweep_range, ?_, ?_⟩
    · rintro _ ⟨⟨x,z⟩,rfl⟩
      exact cap_ne _ _
    intro ι _ _ _ P T Q R a b g hc ho hn hi
    rw [show (2 : ℤ)^2 = 4 by norm_num]
    refine sphere_four a b (fun x z => g (sweep x z))
      (hc.comp_continuous sweep_cont (fun p => Set.mem_range_self p))
      (fun x z => ho _ (Set.mem_range_self (x,z)))
      (fun x z => hn _ (Set.mem_range_self (x,z))) ?_ ?_
    · intro z
      simp only [sweep, max_self, min_eq_right zero_le_one, cap_zero z]
    · intro z
      simpa [Function.uncurry, sweep, cap_neg] using hi _ (Set.mem_range_self (1,z))

end RH381253
end

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace RH381253

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {A B : Mat ι} {r : ℝ}

lemma gram_bound [Nonempty ι] (A : Mat ι) (hr : 0 ≤ r) :
    ‖A‖ ≤ r ↔ 0 ≤ r^2 • (1 : Mat ι) - Aᵀ * A := by
  have ha := gram_nonneg A
  have hs := IsSelfAdjoint.of_nonneg ha
  have hn : ‖Aᵀ * A‖ = ‖A‖^2 := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose,
      CStarRing.norm_star_mul_self, sq]
  rw [← sq_le_sq₀ (norm_nonneg _) hr, ← hn, sub_nonneg, ← Algebra.algebraMap_eq_smul_one,
    le_algebraMap_iff_spectrum_le hs]
  constructor
  · exact fun h x hx => (Real.le_norm_self x).trans ((spectrum.norm_le_norm_of_mem hx).trans h)
  · intro h
    nth_rw 1 [← cfc_id' ℝ (Aᵀ * A) hs]
    refine norm_cfc_le (sq_nonneg _) fun x hx => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (spectrum_nonneg_of_nonneg ha hx)]
    exact h x hx

lemma factor_pos {A : Mat ι} (ha : 0 ≤ A) : ∃ B, Bᵀ * B = A := by
  have hs : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (CFC.sqrt_nonneg _).posSemidef.isHermitian
  exact ⟨CFC.sqrt A, by rw [hs, CFC.sqrt_mul_sqrt_self _ ha]⟩

lemma block_norm [Nonempty ι] [Nonempty κ] (M : κ → Mat ι) (hr : 0 ≤ r) (hm : ∀ i, ‖M i‖ ≤ r) :
    ‖blockDiagonal M‖ ≤ r := by
  choose B hb using fun i => factor_pos ((gram_bound _ hr).mp (hm i))
  rw [gram_bound _ hr]
  convert gram_nonneg (blockDiagonal B) using 1
  rw [blockDiagonal_transpose, ← blockDiagonal_mul, blockDiagonal_transpose,
    ← blockDiagonal_mul, ← blockDiagonal_one, ← blockDiagonal_smul, ← blockDiagonal_sub]
  exact congrArg blockDiagonal (funext fun i => (hb i).symm)

lemma pair_norm [Nonempty ι] (ha : ‖A‖ ≤ r) (hb : ‖B‖ ≤ r) (hr : 0 ≤ r) :
    ‖fromBlocks A 0 0 B‖ ≤ r := by
  obtain ⟨X, hx⟩ := factor_pos ((gram_bound _ hr).mp ha)
  obtain ⟨Y, hy⟩ := factor_pos ((gram_bound _ hr).mp hb)
  rw [gram_bound _ hr]
  convert gram_nonneg (fromBlocks X 0 0 Y) using 1
  simp only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, zero_mul, mul_zero,
    add_zero, hx, hy]
  ext (i|i) (j|j) <;> simp [Matrix.one_apply]

omit [DecidableEq ι] in
lemma pair_trace (A B : Mat ι) : (fromBlocks A 0 0 B).trace = A.trace + B.trace := by
  simp [trace, Fintype.sum_sum_type]

lemma pair_reflected {P Q T R : Mat ι} (a : Reflected P T) (b : Reflected Q R) :
    Reflected (fromBlocks P 0 0 Q) (fromBlocks T 0 0 R) := by
  constructor <;> simp [fromBlocks_multiply, fromBlocks_transpose, a.proj, b.proj, a.symm,
    b.symm, a.invol, b.invol, a.orth, b.orth, a.comm, b.comm, fromBlocks_one]

lemma pair_rank {P Q T R : Mat ι} (a : Reflected P T) (b : Reflected Q R) :
    negRank (fromBlocks P 0 0 Q) (fromBlocks T 0 0 R) = negRank P T + negRank Q R := by
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_add, (pair_reflected a b).neg_trace, a.neg_trace, b.neg_trace]
  simp only [fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add, pair_trace]
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma pair_sub (A B C D : Mat ι) :
    fromBlocks A 0 0 B - fromBlocks C 0 0 D = fromBlocks (A-C) 0 0 (B-D) := by
  ext (_|_) (_|_) <;> simp

def turn (A B : Mat ι) := fromBlocks A (-B) B A

lemma turn_orth (h : Aᵀ * A + Bᵀ * B = 1) (he : Aᵀ * B = Bᵀ * A) :
    (turn A B)ᵀ * turn A B = 1 := by
  simp [turn, fromBlocks_transpose, fromBlocks_multiply, he, h, add_comm (Bᵀ * B),
    fromBlocks_one]

lemma turn_norm (ha : ‖A‖ ≤ r) (hb : ‖B‖ ≤ r) (hr : 0 ≤ r) : ‖turn A B‖ ≤ r+r := by
  have h : turn A B = twice A + twice B * (-twist ι) := by
    simp only [turn, twice, twist, fromBlocks_neg, fromBlocks_multiply]
    ext (_|_) (_|_) <;> simp
  have ho : (-twist ι)ᵀ * (-twist ι) = 1 := by
    simp [twist, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_one]
  cases isEmpty_or_nonempty ι with
  | inl hi =>
    have hz : turn A B = 0 := Subsingleton.elim _ _
    rw [hz, norm_zero]
    positivity
  | inr hi =>
    rw [h]
    exact (norm_add_le _ _).trans (add_le_add (pair_norm ha ha hr)
      ((norm_mul_le _ _).trans (by rw [orth_norm ho, mul_one]; exact pair_norm hb hb hr)))

lemma turn_bracket (P A B : Mat ι) :
    bracket (twice P) (turn A B) = turn (bracket P A) (bracket P B) := by
  simp only [bracket, twice, turn, fromBlocks_multiply]
  ext (_|_) (_|_) <;> simp
  ring

lemma pair_close [Nonempty ι] {P Q W : Mat ι} (hp : ‖P - W‖ ≤ 3/16) (hq : ‖Q - W‖ ≤ 3/16) :
    ‖fromBlocks P 0 0 Q - twice W‖ ≤ 3/16 := by
  rw [twice, pair_sub]
  exact pair_norm hp hq (by norm_num)

end RH381253
end

open Matrix
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace RH381253

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z]

structure Emb (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] where
  f : Mat X → Mat Y
  one : f 1 = 1
  mul : ∀ A B, f (A * B) = f A * f B
  add : ∀ A B, f (A + B) = f A + f B
  smul : ∀ (c : ℝ) A, f (c • A) = c • f A
  tr : ∀ A, f Aᵀ = (f A)ᵀ

def embL (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] :
    Emb X (X × Y) where
  f A := A ⊗ₖ (1 : Mat Y)
  one := one_kronecker_one
  mul A B := by rw [← mul_kronecker_mul, one_mul]
  add A B := add_kronecker _ _ _
  smul c A := smul_kronecker _ _ _
  tr A := by rw [transp_kron, transpose_one]

def embR (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] :
    Emb Y (X × Y) where
  f A := (1 : Mat X) ⊗ₖ A
  one := one_kronecker_one
  mul A B := by rw [← mul_kronecker_mul, one_mul]
  add A B := kronecker_add _ _ _
  smul c A := kronecker_smul _ _ _
  tr A := by rw [transp_kron, transpose_one]

def Emb.comp (E : Emb Y Z) (F : Emb X Y) : Emb X Z where
  f A := E.f (F.f A)
  one := by rw [F.one, E.one]
  mul A B := by rw [F.mul, E.mul]
  add A B := by rw [F.add, E.add]
  smul c A := by rw [F.smul, E.smul]
  tr A := by rw [F.tr, E.tr]

lemma Emb.positive (E : Emb X Y) {A : Mat X} (ha : 0 ≤ A) : 0 ≤ E.f A := by
  have hs : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have h := gram_nonneg (E.f (CFC.sqrt A))
  rwa [← E.tr, hs, ← E.mul, CFC.sqrt_mul_sqrt_self _ ha] at h

lemma Emb.root (E : Emb X Y) {A : Mat X} (ha : 0 ≤ A) :
    E.f (CFC.sqrt A) = CFC.sqrt (E.f A) := by
  symm
  apply (CFC.sqrt_eq_iff _ _ (E.positive ha) (E.positive (CFC.sqrt_nonneg _))).mpr
  rw [← E.mul, CFC.sqrt_mul_sqrt_self _ ha]

lemma Emb.avg (E : Emb X Y) (V : Mat X) :
    E.f (RH381253.avg V) = RH381253.avg (E.f V) := by
  simp only [RH381253.avg, E.smul, E.add, E.one, E.tr]

lemma Emb.diff (E : Emb X Y) (V : Mat X) :
    E.f (RH381253.diff V) = RH381253.diff (E.f V) := by
  unfold RH381253.diff
  rw [sub_eq_add_neg, ← neg_one_smul ℝ, E.smul, E.add, E.smul, E.tr, neg_one_smul,
    sub_eq_add_neg]

variable {A B M : Mat Y} {ε δ : ℝ}

def Slow (M A : Mat Y) (ε : ℝ) : Prop := ‖A‖ ≤ 1 ∧ ‖bracket A M‖ ≤ ε

lemma Slow.mul (ha : Slow M A ε) (hb : Slow M B δ) : Slow M (A * B) (ε + δ) := by
  refine ⟨(norm_mul_le _ _).trans (mul_le_one₀ ha.1 (norm_nonneg _) hb.1),
    (bracket_mul_norm _ _ _).trans ?_⟩
  rw [add_comm ε]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) ha.1).trans hb.2)
    ((mul_le_of_le_one_right (norm_nonneg _) hb.1).trans ha.2)

lemma Slow.mono (ha : Slow M A ε) (h : ε ≤ δ) : Slow M A δ := ⟨ha.1, ha.2.trans h⟩

lemma Slow.add_bound (ha : Slow M A ε) (hb : Slow M B ε) :
    Slow M ((1/2 : ℝ) • (A+B)) ε := by
  constructor
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    linarith [norm_add_le A B, ha.1, hb.1]
  · have he : bracket ((1/2 : ℝ) • (A+B)) M = (1/2 : ℝ) • (bracket A M + bracket B M) := by
      rw [← bracket_add, bracket, bracket, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    linarith [norm_add_le (bracket A M) (bracket B M), ha.2, hb.2]

lemma Slow.neg (ha : Slow M A ε) : Slow M (-A) ε := by
  have he : bracket (-A) M = -bracket A M := by simp [bracket]; abel
  exact ⟨by rw [norm_neg]; exact ha.1, by rw [he, norm_neg]; exact ha.2⟩

variable [Nonempty Y]

lemma slow_one (M : Mat Y) (h : 0 ≤ ε) : Slow M 1 ε := by simp [Slow, bracket, h]

omit [Nonempty Y] in
lemma Slow.root (ha : Slow M A δ) (hp : 0 ≤ A) (h : ‖bracket (CFC.sqrt A) M‖ ≤ ε) :
    Slow M (CFC.sqrt A) ε := by
  have hs : star (CFC.sqrt A) = CFC.sqrt A := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
  have he : ‖star (CFC.sqrt A) * CFC.sqrt A‖ = ‖CFC.sqrt A‖ * ‖CFC.sqrt A‖ := CStarRing.norm_star_mul_self
  rw [hs, CFC.sqrt_mul_sqrt_self _ hp] at he
  exact ⟨by nlinarith [ha.1], h⟩

theorem axis_bound (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (X Y : Type) [Fintype X] [DecidableEq X]
      [Fintype Y] [DecidableEq Y] [Nonempty Y] (E : Emb X Y) (M : Mat Y) (V : Mat X),
      ‖M‖ ≤ 1 → Vᵀ * V = 1 → ‖bracket (E.f V) M‖ ≤ δ → ‖bracket (E.f Vᵀ) M‖ ≤ δ →
      Slow M (E.f (avg V)) ε ∧ Slow M (E.f (diff V)) ε ∧
      Slow M (E.f (CFC.sqrt (avg V))) ε := by
  obtain ⟨d, hd, h⟩ := sqrt_slow he
  let δ := min ε (d/2)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hδ, ?_⟩
  intro X Y _ _ _ _ _ E M V hm hv h₁ h₂
  have ho : (E.f V)ᵀ * E.f V = 1 := by rw [← E.tr, ← E.mul, hv, E.one]
  have a : Slow M (E.f V) δ := ⟨(orth_norm ho).le, h₁⟩
  have b : Slow M (E.f Vᵀ) δ := ⟨by rw [E.tr, transpose_norm]; exact a.1, h₂⟩
  have o := slow_one M hδ.le
  have q : Slow M (E.f (avg V)) δ := by
    rw [E.avg, avg, ← E.tr, show (1/4 : ℝ) • (1 + 1 + E.f V + E.f Vᵀ) =
      (1/2 : ℝ) • ((1/2 : ℝ) • (1 + 1 : Mat Y) + (1/2 : ℝ) • (E.f V + E.f Vᵀ)) by module]
    exact (o.add_bound o).add_bound (a.add_bound b)
  have p := avg_nonneg V hv
  refine ⟨q.mono (min_le_left _ _), ?_, ?_⟩
  · rw [E.diff, diff, ← E.tr, sub_eq_add_neg, show (1/4 : ℝ) • (E.f V + -E.f Vᵀ) =
      (1/2 : ℝ) • ((1/2 : ℝ) • (E.f V + -E.f Vᵀ) + (1/2 : ℝ) • (1 + -1 : Mat Y)) by module]
    exact ((a.add_bound b.neg).add_bound (o.add_bound o.neg)).mono (min_le_left _ _)
  · rw [E.root p]
    exact q.root (E.positive p) (h Y _ _ (E.positive p) q.1 hm
      (q.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hd)))).le

end RH381253
end

open Matrix
open scoped Kronecker
noncomputable section
namespace RH381253

variable {X Y : Type}

instance cubeInhabited [Nonempty Y] (t : ℕ) : Nonempty (Cube Y t) := by
  induction t with
  | zero => exact ⟨()⟩
  | succ t ih => exact inferInstanceAs (Nonempty (Cube Y t × Y))

def coord : (t : ℕ) → Cube Y t → Directions t → Y
  | 0, _, i => Fin.elim0 i
  | _+1, (_,y), none => y
  | t+1, (x,_), some i => coord t x i

def coordMap : (t : ℕ) → (Directions t → Y → Y) → Cube Y t → Cube Y t
  | 0, _, x => x
  | t+1, f, (x,y) => (coordMap t (fun i => f (some i)) x, f none y)

lemma coord_map (t : ℕ) (f : Directions t → Y → Y) (x : Cube Y t) (i : Directions t) :
    coord t (coordMap t f x) i = f i (coord t x i) := by
  induction t with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    rcases x with ⟨x,y⟩
    cases i with
    | none => rfl
    | some i => exact ih _ _ _

lemma coord_ext (t : ℕ) {x y : Cube Y t} (he : ∀ i, coord t x i = coord t y i) : x = y := by
  induction t with
  | zero => exact Subsingleton.elim (α := Unit) x y
  | succ t ih =>
    rcases x with ⟨x,u⟩
    rcases y with ⟨y,v⟩
    exact Prod.ext (ih (fun i => he (some i))) (he none)

def walk (f : Y → Y) : (t : ℕ) → Directions t → Cube Y t → Cube Y t
  | 0, i, _ => Fin.elim0 i
  | _+1, none, (x,y) => (x,f y)
  | t+1, some i, (x,y) => (walk f t i x,y)

lemma coord_walk (f : Y → Y) (t : ℕ) (i j : Directions t) (x : Cube Y t) :
    coord t (walk f t i x) j = coord t x j ∨
    coord t (walk f t i x) j = f (coord t x j) := by
  induction t with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    rcases x with ⟨x,y⟩
    cases i <;> cases j
    · exact .inr rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact ih _ _ _

lemma walk_inv (f g : Y → Y) (h : Function.LeftInverse g f) (t : ℕ) (i : Directions t) :
    Function.LeftInverse (walk g t i) (walk f t i) := by
  induction t with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    rintro ⟨x,y⟩
    cases i with
    | none => exact Prod.ext rfl (h y)
    | some i => exact Prod.ext (ih i x) rfl

variable [DecidableEq X] [DecidableEq Y]

lemma act_prod (f : X → X) (g : Y → Y) :
    act (Prod.map f g) = act f ⊗ₖ act g := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [act, Prod.mk.injEq, ite_and]
  split_ifs <;> rfl

lemma act_walk_none (f : Y → Y) (t : ℕ) :
    act (walk f (t+1) none) = (1 : Mat (Cube Y t)) ⊗ₖ act f := by
  change act (Prod.map (id : Cube Y t → Cube Y t) f) = _
  rw [act_prod, act_id]

lemma act_walk_some (f : Y → Y) (t : ℕ) (i : Directions t) :
    act (walk f (t+1) (some i)) = act (walk f t i) ⊗ₖ (1 : Mat Y) := by
  change act (Prod.map (walk f t i) (id : Y → Y)) = _
  rw [act_prod, act_id]

lemma act_power (f : Y → Y) (t : ℕ) :
    act (coordMap t (fun _ => f)) = powerGrid (act f) t := by
  induction t with
  | zero =>
    change act (id : Unit → Unit) = 1
    rw [act_id]
  | succ t ih =>
    change act (Prod.map (coordMap t (fun _ => f)) f) = powerGrid (act f) t ⊗ₖ act f
    rw [act_prod, ih]

variable {L : ℕ} [NeZero L] {t : ℕ}

def nextAt (L t : ℕ) [NeZero L] (i : Directions t) := walk (fun x : CircleGrid L => x + 1) t i
def prevAt (L t : ℕ) [NeZero L] (i : Directions t) := walk (fun x : CircleGrid L => x - 1) t i

lemma next_inv (i : Directions t) :
    (act (nextAt L t i))ᵀ = act (prevAt L t i) :=
  act_inv _ _ (walk_inv _ _ (fun x => add_sub_cancel_right x 1) t i)
    (walk_inv _ _ (fun x => sub_add_cancel x 1) t i)

lemma next_orth (i : Directions t) :
    (act (nextAt L t i))ᵀ * act (nextAt L t i) = 1 := by
  rw [next_inv, act_mul, ← act_id]
  exact congrArg act (funext (walk_inv _ _ (fun x : CircleGrid L => sub_add_cancel x 1) t i))

lemma shift_orth (L : ℕ) [NeZero L] : (shiftGrid L)ᵀ * shiftGrid L = 1 := by
  have h : (shiftGrid L)ᵀ = act (fun i : CircleGrid L => i - 1) :=
    act_inv _ _ (fun i => add_sub_cancel_right i 1) (fun i => sub_add_cancel i 1)
  rw [h, shiftGrid, act_mul, ← act_id]
  exact congrArg act (funext fun i => sub_add_cancel i 1)

end RH381253
end

open Matrix
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace RH381253
variable {Y : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y]
  {L t : ℕ} [NeZero L] {ε δ : ℝ}

def Steps (L t : ℕ) [NeZero L] (E : Emb (Grid t L) Y) (M : Mat Y) (δ : ℝ) : Prop :=
  ∀ i, ‖bracket (E.f (act (nextAt L t i))) M‖ ≤ δ ∧
    ‖bracket (E.f (act (nextAt L t i))ᵀ) M‖ ≤ δ

omit [Nonempty Y] in
lemma emb_tensor {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (E : Emb (X × Z) Y) (A : Mat X) (B : Mat Z) :
    E.f (A ⊗ₖ B) = (E.comp (embL X Z)).f A * (E.comp (embR X Z)).f B := by
  change _ = E.f (A ⊗ₖ (1 : Mat Z)) * E.f ((1 : Mat X) ⊗ₖ B)
  rw [← E.mul, ← mul_kronecker_mul, mul_one, one_mul]

set_option maxHeartbeats 800000 in
theorem grid_slow (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (Y : Type) [Fintype Y] [DecidableEq Y] [Nonempty Y] (L : ℕ) [NeZero L] (t : ℕ)
      (E : Emb (Grid t L) Y) (M : Mat Y), ‖M‖ ≤ 1 → Steps L t E M δ →
      Slow M (E.f (powerGrid (avg (shiftGrid L)) t)) (t * ε) ∧
      ∀ i, Slow M (E.f (gradGrid (avg (shiftGrid L)) (diff (shiftGrid L))
        (CFC.sqrt (avg (shiftGrid L))) t i)) (t * ε) := by
  obtain ⟨δ, hd, h⟩ := axis_bound he
  refine ⟨δ, hd, ?_⟩
  intro Y _ _ _ L _ t
  induction t with
  | zero =>
    intro E M _ _
    refine ⟨?_, fun i => Fin.elim0 i⟩
    change Slow M (E.f 1) _
    rw [E.one]
    exact slow_one M (by simp)
  | succ t ih =>
    intro E M hm hs
    let l := E.comp (embL (Grid t L) (CircleGrid L))
    let r := E.comp (embR (Grid t L) (CircleGrid L))
    have hl : Steps L t l M δ := by
      intro i
      have hh := hs (some i)
      unfold nextAt at hh
      rw [act_walk_some, transp_kron, transpose_one] at hh
      exact hh
    have hh := hs none
    unfold nextAt at hh
    rw [act_walk_none, transp_kron, transpose_one] at hh
    obtain ⟨a,b,c⟩ := h _ _ r M _ hm (shift_orth L) hh.1 hh.2
    obtain ⟨p,z⟩ := ih l M hm hl
    rw [Nat.cast_succ, add_mul, one_mul]
    constructor
    · rw [powerGrid, emb_tensor]
      exact p.mul a
    · rintro (_|i)
      · rw [gradGrid, stepZ, emb_tensor]
        exact p.mul b
      · rw [gradGrid, stepZ, emb_tensor]
        exact (z i).mul c

variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {A : Directions t → Mat ι} {U : Mat ι} {B : β → Mat ι}

lemma bracket_tensor {M : Mat (ι × Y)} {G : Mat ι} {Z : Mat Y}
    (ho : Gᵀ * G = 1) (hc : (G ⊗ₖ (1 : Mat Y)) * M = M * (G ⊗ₖ 1))
    (hz : Slow M ((1 : Mat ι) ⊗ₖ Z) ε) : ‖bracket (G ⊗ₖ Z) M‖ ≤ ε := by
  have h : Slow M (G ⊗ₖ (1 : Mat Y)) 0 := by
    refine ⟨(orth_norm ?_).le, by simp [bracket, hc]⟩
    rw [transp_kron, ← mul_kronecker_mul, ho, transpose_one, one_mul, one_kronecker_one]
  have hh := (h.mul hz).2
  rwa [← mul_kronecker_mul, mul_one, one_mul, zero_add] at hh

omit [Nonempty Y] in
lemma bracket_sum {α : Type} (M : Mat Y) (G : α → Mat Y) (s : Finset α)
    (h : ∀ i, ‖bracket (G i) M‖ ≤ ε) : ‖bracket (∑ i ∈ s, G i) M‖ ≤ s.card * ε := by
  have he : bracket (∑ i ∈ s, G i) M = ∑ i ∈ s, bracket (G i) M := by
    simp [bracket, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  rw [he]
  exact (norm_sum_le _ _).trans (by simpa using Finset.sum_le_sum (s := s) (fun i _ => h i))

lemma projected_bound (a : Spinor A U B) {M : Mat (ι × Y)} {Q : Mat Y} {Z : Directions t → Mat Y}
    (hc : (U ⊗ₖ (1 : Mat Y)) * M = M * (U ⊗ₖ 1))
    (hg : ∀ i, (A i ⊗ₖ (1 : Mat Y)) * M = M * (A i ⊗ₖ 1))
    (hq : Slow M ((1 : Mat ι) ⊗ₖ Q) ε) (hz : ∀ i, Slow M ((1 : Mat ι) ⊗ₖ Z i) ε) :
    ‖bracket (positive (dirac A U Q Z)) M‖ ≤ (1 + t) * ε := by
  have hp := bracket_tensor (show Uᵀ * U = 1 by rw [a.symm, a.sq]) hc hq
  have hv : ‖bracket (velocity A Z) M‖ ≤ t * ε := by
    unfold velocity
    conv => rhs; lhs; arg 1; rw [← card_dir t]
    rw [← Finset.card_univ]
    exact bracket_sum M _ _ (fun i => bracket_tensor
      (show (A i)ᵀ * A i = 1 by rw [a.gen.skew, Matrix.neg_mul, a.gen.sq, neg_neg])
      (hg _) (hz i))
  have he : bracket (positive (dirac A U Q Z)) M =
      bracket (U ⊗ₖ Q) M + bracket (velocity A Z) M := by
    simp only [positive, dirac, massTerm, sub_eq_add_neg, kronecker_add, kron_neg,
      bracket, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, one_mul, mul_one,
      Matrix.neg_mul, Matrix.mul_neg, hc]
    module
  rw [he, add_mul, one_mul]
  exact (norm_add_le _ _).trans (add_le_add hp hv)

end RH381253
end

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace RH381253

variable {ι X Y : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y]

def multGrid (ι : Type) [DecidableEq ι] (f : X → Mat Y) : Mat ((ι × Y) × X) :=
  blockDiagonal (fun x => (1 : Mat ι) ⊗ₖ f x)

omit [Fintype ι] [Fintype X] [Fintype Y] in
lemma mult_one : multGrid ι (fun _ : X => (1 : Mat Y)) = 1 := by
  unfold multGrid
  simp only [one_kronecker_one]
  exact blockDiagonal_one

omit [Fintype ι] [Fintype X] [Fintype Y] [DecidableEq Y] in
lemma mult_tr (f : X → Mat Y) :
    (multGrid ι f)ᵀ = multGrid ι (fun x => (f x)ᵀ) := by
  simp only [multGrid, blockDiagonal_transpose, transp_kron, transpose_one]

omit [DecidableEq Y] in
lemma mult_mul (f g : X → Mat Y) :
    multGrid ι f * multGrid ι g = multGrid ι (fun x => f x * g x) := by
  simp only [multGrid, ← blockDiagonal_mul, ← mul_kronecker_mul, one_mul]

omit [Fintype ι] [Fintype X] [Fintype Y] [DecidableEq Y] in
lemma mult_add (f g : X → Mat Y) :
    multGrid ι f + multGrid ι g = multGrid ι (fun x => f x + g x) := by
  unfold multGrid
  rw [← blockDiagonal_add]
  exact congrArg blockDiagonal (funext fun i => (kronecker_add _ _ _).symm)

omit [Fintype ι] [Fintype X] [Fintype Y] [DecidableEq Y] in
lemma mult_sub (f g : X → Mat Y) :
    multGrid ι f - multGrid ι g = multGrid ι (fun x => f x - g x) := by
  unfold multGrid
  rw [← blockDiagonal_sub]
  apply congrArg blockDiagonal
  funext i
  simp [sub_eq_add_neg, kronecker_add, kron_neg]

omit [Fintype ι] [Fintype X] [Fintype Y] [DecidableEq Y] in
lemma mult_cont {Z : Type} [TopologicalSpace Z] (f : Z → X → Mat Y)
    (hc : ∀ x, Continuous fun z => f z x) : Continuous fun z => multGrid ι (f z) := by
  apply continuous_matrix
  intro i j
  simp only [multGrid, blockDiagonal_apply, kroneckerMap_apply]
  split
  · exact continuous_const.mul ((hc _).matrix_elem _ _)
  · exact continuous_const

lemma mult_act (f : X → Mat Y) (g : X → X) :
    ((1 : Mat (ι × Y)) ⊗ₖ act g) * multGrid ι f =
      multGrid ι (fun x => f (g x)) * ((1 : Mat (ι × Y)) ⊗ₖ act g) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (i,g x)]
  · rw [Finset.sum_eq_single (j,x)]
    · simp [Matrix.one_apply, multGrid, act, blockDiagonal_apply]
    · rintro ⟨k,z⟩ _ h
      by_cases he : x = z
      · subst z
        have hn : k ≠ j := fun e => h (by rw [e])
        simp [hn]
      · simp [multGrid, blockDiagonal_apply, he]
    · simp
  · rintro ⟨k,z⟩ _ h
    by_cases he : i = k
    · subst k
      have hn : g x ≠ z := fun e => h (by rw [e])
      simp [act, hn]
    · simp [he]
  · simp

lemma mult_spin (f : X → Mat Y) (A : Mat ι) :
    (A ⊗ₖ (1 : Mat Y) ⊗ₖ (1 : Mat X)) * multGrid ι f =
      multGrid ι f * (A ⊗ₖ (1 : Mat Y) ⊗ₖ (1 : Mat X)) := by
  have h (B : Mat (ι × Y)) : B ⊗ₖ (1 : Mat X) = blockDiagonal (fun _ => B) := by
    ext
    simp [Matrix.one_apply, blockDiagonal_apply]
  rw [h]
  unfold multGrid
  rw [← blockDiagonal_mul, ← blockDiagonal_mul]
  exact congrArg blockDiagonal (funext fun i => separate _ _)

lemma mult_move (f : X → Mat Y) (g : X → X) (A : Mat ι) :
    (A ⊗ₖ (1 : Mat Y) ⊗ₖ act g) * multGrid ι f =
      multGrid ι (fun x => f (g x)) * (A ⊗ₖ (1 : Mat Y) ⊗ₖ act g) := by
  have e : A ⊗ₖ (1 : Mat Y) ⊗ₖ act g =
      (A ⊗ₖ (1 : Mat Y) ⊗ₖ (1 : Mat X)) * ((1 : Mat (ι × Y)) ⊗ₖ act g) := by
    rw [← mul_kronecker_mul, mul_one, one_mul]
  rw [e, mul_assoc, mult_act, ← mul_assoc, mult_spin, mul_assoc]

variable [Nonempty ι] [Nonempty X] [Nonempty Y]

lemma mult_bound (f : X → Mat Y) {r : ℝ} (hr : 0 ≤ r) (hf : ∀ x, ‖f x‖ ≤ r) :
    ‖multGrid ι f‖ ≤ r := by
  apply block_norm _ hr
  intro i
  obtain ⟨B, hb⟩ := factor_pos ((gram_bound _ hr).mp (hf i))
  rw [gram_bound _ hr]
  convert gram_nonneg ((1 : Mat ι) ⊗ₖ B) using 1
  simp only [transp_kron, transpose_one, ← mul_kronecker_mul, one_mul, hb,
    sub_eq_add_neg, kronecker_add, kron_neg, kronecker_smul, one_kronecker_one]

lemma mult_bracket (f : X → Mat Y) (g : X → X) (ho : (act g)ᵀ * act g = 1) {δ : ℝ}
    (hd : 0 ≤ δ) (hf : ∀ x, ‖f (g x) - f x‖ ≤ δ) :
    ‖bracket ((1 : Mat (ι × Y)) ⊗ₖ act g) (multGrid ι f)‖ ≤ δ := by
  rw [bracket, mult_act, ← sub_mul, mult_sub]
  refine (norm_mul_le _ _).trans ?_
  have h : ((1 : Mat (ι × Y)) ⊗ₖ act g)ᵀ * ((1 : Mat (ι × Y)) ⊗ₖ act g) = 1 := by
    rw [transp_kron, transpose_one, ← mul_kronecker_mul, ho, one_mul, one_kronecker_one]
  rw [orth_norm h, mul_one]
  exact mult_bound _ hd hf

end RH381253
end

open Matrix Filter Topology
noncomputable section
namespace RH381253

abbrev Torus (t : ℕ) := Fin t → Circle
abbrev Center (t : ℕ) := Fin t → Bool

variable {t L : ℕ} [NeZero L]

def dirEquiv (t : ℕ) : Fin t ≃ Directions t :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_dir])

def sample (x : Grid t L) : Torus t := fun i => ZMod.toCircle (coord t x (dirEquiv t i))

def changeSign (s : Center t) (x : Torus t) : Torus t := fun i => if s i then -x i else x i

def origin (t : ℕ) : Center t := fun _ => false

def halfStep (s : Center t) (i : Directions t) : CircleGrid L :=
  if s ((dirEquiv t).symm i) then L else 0

def translate (s : Center t) : Grid t L → Grid t L :=
  coordMap t (fun i x => x + halfStep s i)

def reflectGrid (t L : ℕ) [NeZero L] : Grid t L → Grid t L :=
  coordMap t (fun _ => Neg.neg)

omit [NeZero L] in
lemma half_neg (s : Center t) (i : Directions t) :
    -halfStep (L := L) s i = halfStep s i := by
  rw [neg_eq_iff_add_eq_zero]
  unfold halfStep
  split
  · rw [← two_mul]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using ZMod.natCast_self (2*L)
  · simp

omit [NeZero L] in
lemma translate_inv (s : Center t) : Function.Involutive (translate (L := L) s) := by
  intro x
  apply coord_ext
  intro i
  unfold translate
  rw [coord_map, coord_map, add_assoc, show halfStep (L := L) s i + halfStep s i = 0 by
    exact neg_eq_iff_add_eq_zero.mp (half_neg s i), add_zero]

lemma sample_translate (s : Center t) (x : Grid t L) :
    sample (translate s x) = changeSign s (sample x) := by
  have h : ZMod.toCircle (L : CircleGrid L) = -1 := by
    apply Subtype.ext
    rw [ZMod.toCircle_natCast, Circle.coe_neg, Circle.coe_one]
    have hl : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
    push_cast
    rw [show 2 * (Real.pi : ℂ) * Complex.I * L / (2 * L) = Real.pi * Complex.I by
      field_simp, Complex.exp_pi_mul_I]
  funext i
  simp only [sample, translate, coord_map, AddChar.map_add_eq_mul, halfStep,
    Equiv.symm_apply_apply, changeSign]
  split <;> simp [h, AddChar.map_zero_eq_one]

lemma sample_reflect (x : Grid t L) : sample (reflectGrid t L x) = (sample x)⁻¹ := by
  funext i
  simp [sample, reflectGrid, coord_map, AddChar.map_neg_eq_inv]

lemma translate_reflect (s : Center t) : Function.Commute (translate (L := L) s) (reflectGrid t L) := by
  intro x
  apply coord_ext
  intro i
  simp [translate, reflectGrid, coord_map, half_neg, add_comm]

lemma walk_add (t : ℕ) (f : Directions t → CircleGrid L) (i : Directions t) :
    Function.Commute (coordMap t (fun j x => x + f j)) (nextAt L t i) := by
  induction t with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    rintro ⟨x,y⟩
    cases i with
    | none => exact Prod.ext rfl (add_right_comm y 1 (f none))
    | some i => exact Prod.ext (ih (fun j => f (some j)) i x) rfl

lemma mesh_small :
    Tendsto (fun l : ℕ => ZMod.toCircle (1 : CircleGrid (l+1))) atTop (𝓝 1) := by
  have h : Tendsto (fun l : ℕ => ((2 * (l+1) : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop_mono (fun l => by simp only [id]; omega) tendsto_id
  have hz := (tendsto_const_nhds (x := 2 * Real.pi)).mul
    (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop h)
  have hc : Continuous Circle.exp := by fun_prop
  have hh := (hc.tendsto _).comp hz
  have ho (l : ℕ) : (1 : CircleGrid (l+1)).val = 1 := ZMod.val_one'' (by omega)
  simp only [ZMod.toCircle_eq_circleExp, ho, Nat.cast_one]
  simpa [Function.comp_def] using hh

lemma sample_bound (f : CircleGrid L → CircleGrid L) (u : Circle)
    (h : ∀ x, ZMod.toCircle (f x) = ZMod.toCircle x * u)
    (x : Grid t L) (i : Directions t) :
    dist (sample (walk f t i x)) (sample x) ≤ dist u 1 := by
  rw [dist_pi_le_iff (dist_nonneg)]
  intro j
  unfold sample
  rcases coord_walk f t i (dirEquiv t j) x with e | e
  · rw [e, dist_self]
    exact dist_nonneg
  · rw [e, h]
    generalize ZMod.toCircle (coord t x (dirEquiv t j)) = a
    change dist ((a*u : Circle) : ℂ) (a : ℂ) ≤ dist (u : ℂ) ((1 : Circle) : ℂ)
    rw [Circle.coe_mul, Circle.coe_one, dist_eq_norm, dist_eq_norm, ← mul_sub_one,
      norm_mul, Circle.norm_coe, one_mul]

lemma mesh_neighbors (t : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ (x : Grid t (l+1)) (i : Directions t),
      dist (sample (nextAt (l+1) t i x)) (sample x) < ε ∧
      dist (sample (prevAt (l+1) t i x)) (sample x) < ε := by
  have h : Tendsto (fun l : ℕ => (ZMod.toCircle (1 : CircleGrid (l+1)))⁻¹) atTop (𝓝 1) :=
    by simpa using mesh_small.inv
  filter_upwards [mesh_small.eventually (Metric.ball_mem_nhds _ he),
    h.eventually (Metric.ball_mem_nhds _ he)] with l hl hk x i
  exact ⟨(sample_bound (fun a => a + 1) _ (fun a => AddChar.map_add_eq_mul _ a 1) x i).trans_lt hl,
    (sample_bound (fun a => a - 1) _ (fun a => by
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]) x i).trans_lt hk⟩

end RH381253
end

open Matrix
noncomputable section
namespace RH381253
variable {t : ℕ}

def localCos (s : Center t) (x : Torus t) (i : Fin t) := (changeSign s x i : ℂ).re
def localSin (s : Center t) (x : Torus t) : Vec t := fun i => (changeSign s x i : ℂ).im
def radius (s : Center t) (x : Torus t) := 4 * ∑ i, (1 - localCos s x i)
def depth (s : Center t) (x : Torus t) := min 2 (radius s x)

lemma localCos_cont (s : Center t) (i : Fin t) : Continuous fun x => localCos s x i := by
  unfold localCos changeSign
  split <;> fun_prop

lemma localSin_cont (s : Center t) : Continuous (localSin s) := by
  apply continuous_pi
  intro i
  unfold localSin changeSign
  split <;> fun_prop

lemma radius_cont (s : Center t) : Continuous (radius s) := by
  unfold radius
  exact continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_const.sub (localCos_cont s i))

lemma depth_cont (s : Center t) : Continuous (depth s) := continuous_const.min (radius_cont s)

lemma cos_inv (s : Center t) (x : Torus t) (i : Fin t) :
    localCos s x⁻¹ i = localCos s x i := by
  unfold localCos changeSign
  split <;> simp

lemma sin_inv (s : Center t) (x : Torus t) : localSin s x⁻¹ = -localSin s x := by
  funext i
  simp only [localSin, changeSign, Pi.neg_apply]
  split <;> simp

lemma radius_inv (s : Center t) (x : Torus t) : radius s x⁻¹ = radius s x := by
  simp only [radius, cos_inv]

lemma depth_inv (s : Center t) (x : Torus t) : depth s x⁻¹ = depth s x := by
  rw [depth, radius_inv, depth]

lemma cos_sin_sq (s : Center t) (x : Torus t) (i : Fin t) :
    localCos s x i ^ 2 + localSin s x i ^ 2 = 1 := by
  simpa only [localCos, localSin, Complex.normSq_apply, sq] using
    Circle.normSq_coe (changeSign s x i)

lemma radius_le_coord (s : Center t) (x : Torus t) (i : Fin t) :
    4 * (1 - localCos s x i) ≤ radius s x := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine Finset.single_le_sum (f := fun j => 1 - localCos s x j) ?_ (Finset.mem_univ i)
  intro j _
  nlinarith [cos_sin_sq s x j, sq_nonneg (localSin s x j)]

def region (s : Center t) := {x : Torus t | ∀ i, 0 ≤ localCos s x i}

lemma region_closed (s : Center t) : IsClosed (region s) := by
  rw [region, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const (localCos_cont s i)

lemma in_region (s : Center t) (x : Torus t) (h : radius s x < 4) : x ∈ region s := by
  intro i
  linarith [radius_le_coord s x i]

lemma region_cover (x : Torus t) : ∃ s, x ∈ region s := by
  refine ⟨fun i => decide ((x i : ℂ).re < 0), fun i => ?_⟩
  simp only [localCos, changeSign, decide_eq_true_eq]
  split
  · rw [Circle.coe_neg, Complex.neg_re]; linarith
  · linarith

def nearest (x : Torus t) := (region_cover x).choose

lemma nearest_mem (x : Torus t) : x ∈ region (nearest x) := (region_cover x).choose_spec

lemma region_far {s u : Center t} (hu : s ≠ u) {x : Torus t} (hx : x ∈ region u) :
    4 ≤ radius s x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  have e : localCos s x i = -localCos u x i := by
    unfold localCos changeSign
    cases hs : s i <;> cases hv : u i <;> simp_all
  linarith [hx i, radius_le_coord s x i]

lemma radius_disjoint {s u : Center t} (hu : s ≠ u) {x : Torus t} (h : radius u x < 4) :
    4 ≤ radius s x := region_far hu (in_region u x h)

lemma sin_ne {s : Center t} {x : Torus t} (hx : x ∈ region s) (h : 1 ≤ depth s x) :
    localSin s x ≠ 0 := by
  intro he
  have hh (i : Fin t) : localCos s x i = 1 := by
    have hz : localSin s x i = 0 := congrFun he i
    nlinarith [cos_sin_sq s x i, hx i]
  norm_num [depth, radius, hh] at h

lemma depth_one (s : Center t) (x : Torus t) (h : depth s x = 1) : localSin s x ≠ 0 := by
  refine sin_ne (in_region s x ?_) h.ge
  unfold depth at h
  grind

lemma depth_two {s : Center t} {x : Torus t} (h : 2 ≤ radius s x) : depth s x = 2 :=
  min_eq_left h

lemma sin_mask (s : Center t) (x : Torus t) :
    (fun i => if s i then -localSin s x i else localSin s x i) = localSin (origin t) x := by
  funext i
  simp only [localSin, changeSign, origin]
  cases s i <;> simp

lemma region_paste {Z : Type} [TopologicalSpace Z] (f : Torus t → Z)
    (h : ∀ s, ContinuousOn f (region s)) : Continuous f := by
  apply continuous_iff_isClosed.mpr
  intro S hs
  have he : f ⁻¹' S = ⋃ s, region s ∩ f ⁻¹' S := by
    ext x
    exact ⟨fun hx => Set.mem_iUnion.mpr ⟨nearest x, nearest_mem x, hx⟩,
      fun hx => (Set.mem_iUnion.mp hx).choose_spec.2⟩
  rw [he]
  exact isClosed_iUnion_of_finite fun s =>
    (h s).preimage_isClosed_of_isClosed (region_closed s) hs

end RH381253
end


open Matrix
noncomputable section
namespace RH381253
variable {t r n : ℕ} (F : OddFamily (t+r) n) {v : Vec (r+1)}

def gluing (v : Vec (r+1)) (y : Vec (r+1)) (x : Torus t) :=
  patchG F (localSin (origin t) x) (depth (origin t) x) y v

def localTwist (v : Vec (r+1)) (s : Center t) (x : Torus t) :=
  twistAt F (localSin s x) (depth s x) v

def bundle (v : Vec (r+1)) (S : Finset (Center t)) (x : Torus t) :=
  if nearest x ∈ S then localTwist F v (nearest x) x else 1

def glueK (v : Vec (r+1)) (x : Torus t) :=
  patchK F (nearest x) (localSin (nearest x) x) (depth (nearest x) x) v

lemma gluing_cont (hv : v ≠ 0) {Z : Type} [TopologicalSpace Z] (g : Z → Vec (r+1))
    (hg : Continuous g) (hn : ∀ z, g z ≠ 0) (x : Z → Torus t) (hx : Continuous x) :
    Continuous fun z => gluing F v (g z) (x z) :=
  patch_cont F ((localSin_cont _).comp hx) ((depth_cont _).comp hx) hg hn hv
    (fun _ => depth_one _ _)

lemma gluing_orth (hv : v ≠ 0) {y : Vec (r+1)} (hy : y ≠ 0) (x : Torus t) :
    (gluing F v y x)ᵀ * gluing F v y x = 1 := patch_orth F hy hv (depth_one _ _)

lemma localTwist_cont (hv : v ≠ 0) (s : Center t) : Continuous (localTwist F v s) := by
  have h := patch_cont F (localSin_cont s) (depth_cont s) (continuous_const (y := -v))
    (fun _ => neg_ne_zero.mpr hv) hv (depth_one s)
  have k := patch_cont F (localSin_cont s).neg (depth_cont s) (continuous_const (y := v))
    (fun _ => hv) hv (fun x he => neg_ne_zero.mpr (depth_one s x he))
  exact h.matrix_transpose.mul k

lemma localTwist_far (hv : v ≠ 0) {s : Center t} {x : Torus t} (h : 2 ≤ radius s x) :
    localTwist F v s x = 1 := twist_outside F _ _ hv (depth_two h).ge

lemma bundle_at (hv : v ≠ 0) (S : Finset (Center t)) {s : Center t} {x : Torus t}
    (hx : x ∈ region s) : bundle F v S x = if s ∈ S then localTwist F v s x else 1 := by
  unfold bundle
  by_cases h : nearest x = s
  · rw [h]
  rw [localTwist_far F hv (le_trans (by norm_num) (region_far h hx)),
    localTwist_far F hv (le_trans (by norm_num) (region_far (Ne.symm h) (nearest_mem x)))]
  simp

lemma bundle_cont (hv : v ≠ 0) (S : Finset (Center t)) : Continuous (bundle F v S) := by
  apply region_paste
  intro s
  by_cases hs : s ∈ S
  · exact (localTwist_cont F hv s).continuousOn.congr fun x hx => by rw [bundle_at F hv S hx, if_pos hs]
  · exact (continuousOn_const (c := 1)).congr fun x hx => by rw [bundle_at F hv S hx, if_neg hs]

lemma bundle_single (hv : v ≠ 0) (s : Center t) : bundle F v {s} = localTwist F v s := by
  funext x
  unfold bundle
  simp only [Finset.mem_singleton]
  split
  · rename_i h
    rw [h]
  · rename_i h
    exact (localTwist_far F hv (le_trans (by norm_num) (region_far (Ne.symm h) (nearest_mem x)))).symm

lemma bundle_symm (hv : v ≠ 0) (S : Finset (Center t)) (x : Torus t) :
    bundle F v S x⁻¹ = (bundle F v S x)ᵀ ∧ bundle F v S x * bundle F v S x⁻¹ = 1 := by
  have h : x⁻¹ ∈ region (nearest x) := fun i => by rw [cos_inv]; exact nearest_mem x i
  rw [bundle_at F hv S h, bundle_at F hv S (nearest_mem x)]
  split
  · unfold localTwist
    rw [sin_inv, depth_inv]
    exact ⟨twist_reverse F _ _ hv (depth_one _ _), twist_cancel F _ _ hv (depth_one _ _)⟩
  · simp

lemma bundle_orth (hv : v ≠ 0) (S : Finset (Center t)) (x : Torus t) :
    (bundle F v S x)ᵀ * bundle F v S x = 1 := by
  rw [← (bundle_symm F hv S x).1]
  exact mul_eq_one_comm.mp (bundle_symm F hv S x).2

lemma bundle_shift (hv : v ≠ 0) (s : Center t) (x : Torus t) :
    bundle F v {origin t} (changeSign s x) = bundle F v {s} x := by
  rw [bundle_single F hv, bundle_single F hv]
  have e : changeSign (origin t) (changeSign s x) = changeSign s x := by
    funext i
    simp [changeSign, origin]
  unfold localTwist depth radius localCos localSin
  rw [e]

lemma gluing_relation (hv : v ≠ 0) (y : Vec (r+1)) (x : Torus t) :
    gluing F v (-y) x * bundle F v {origin t} x = gluing F v y x⁻¹ := by
  rw [bundle_single F hv, gluing, gluing, sin_inv, depth_inv]
  exact twist_intertwine F _ _ _ hv (depth_one _ _)

lemma glueK_at {s : Center t} {x : Torus t} (hx : x ∈ region s) :
    glueK F v x = patchK F s (localSin s x) (depth s x) v := by
  unfold glueK
  by_cases e : nearest x = s
  · rw [e]
  rw [depth_two (le_trans (by norm_num) (region_far e hx)),
    depth_two (le_trans (by norm_num) (region_far (Ne.symm e) (nearest_mem x))),
    patchK_exterior, patchK_exterior, sin_mask, sin_mask]

lemma glueK_cont (hv : v ≠ 0) : Continuous (glueK F v) := by
  apply region_paste
  intro s
  apply ContinuousOn.congr _ (fun x hx => glueK_at F hx)
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact patchK_cont F s ((localSin_cont s).comp continuous_subtype_val)
    ((depth_cont s).comp continuous_subtype_val) hv (fun x => sin_ne x.property)

lemma glueK_orth (hv : v ≠ 0) (x : Torus t) : (glueK F v x)ᵀ * glueK F v x = 1 :=
  patchK_orth F _ _ _ hv (sin_ne (nearest_mem x))

lemma glueK_relation (hv : v ≠ 0) (x : Torus t) :
    glueK F v x * bundle F v Finset.univ x = -glueK F v x⁻¹ := by
  have h : x⁻¹ ∈ region (nearest x) := fun i => by rw [cos_inv]; exact nearest_mem x i
  rw [glueK_at F h, sin_inv, depth_inv, bundle, if_pos (Finset.mem_univ _)]
  exact patchK_intertwine F _ _ _ hv (depth_one _ _)

end RH381253
end

open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace RH381253
variable {t r n : ℕ} (F : OddFamily (t+r) n) {v : Vec (r+1)}

def phase (s : Center t) (x : Torus t) :=
  min 1 (max 0 (3 - radius s x)) * (Real.pi / 2)

def rotateC (n : ℕ) (s : Center t) (x : Torus t) := Real.cos (phase s x) • (1 : Mat (Fin n))
def rotateS (n : ℕ) (s : Center t) (x : Torus t) := Real.sin (phase s x) • (1 : Mat (Fin n))

lemma phase_cont (s : Center t) : Continuous (phase s) := by
  have := radius_cont s
  unfold phase
  fun_prop

lemma rotateC_cont (n : ℕ) (s : Center t) : Continuous (rotateC n s) :=
  (Real.continuous_cos.comp (phase_cont s)).smul continuous_const

lemma rotateS_cont (n : ℕ) (s : Center t) : Continuous (rotateS n s) :=
  (Real.continuous_sin.comp (phase_cont s)).smul continuous_const

lemma rotateC_bound [NeZero n] (s : Center t) (x : Torus t) : ‖rotateC n s x‖ ≤ 1 := by
  rw [rotateC, norm_smul, norm_one, mul_one, Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

lemma rotateS_bound [NeZero n] (s : Center t) (x : Torus t) : ‖rotateS n s x‖ ≤ 1 := by
  rw [rotateS, norm_smul, norm_one, mul_one, Real.norm_eq_abs]
  exact Real.abs_sin_le_one _

lemma rotate_orth (n : ℕ) (s : Center t) (x : Torus t) :
    (rotateC n s x)ᵀ * rotateC n s x + (rotateS n s x)ᵀ * rotateS n s x = 1 := by
  simp only [rotateC, rotateS, transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, smul_smul]
  rw [← sq, ← sq, ← add_smul, Real.cos_sq_add_sin_sq, one_smul]

lemma rotate_symm (n : ℕ) (s : Center t) (x : Torus t) :
    (rotateC n s x)ᵀ * rotateS n s x = (rotateS n s x)ᵀ * rotateC n s x := by
  simp only [rotateC, rotateS, transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, smul_smul, mul_comm]

lemma bundle_insert (v : Vec (r+1)) (S : Finset (Center t)) {s : Center t} (hs : s ∉ S)
    (x : Torus t) :
    bundle F v (insert s S) x = bundle F v S x * bundle F v {s} x := by
  unfold bundle
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases e : nearest x = s
  · simp [e, hs]
  · simp [e]

lemma bundle_other (S : Finset (Center t)) {s : Center t} (hs : s ∉ S) {x : Torus t}
    (h : radius s x < 4) : bundle F v S x = 1 := by
  have e : nearest x = s := by
    by_contra hn
    exact (not_le.mpr h) (region_far (Ne.symm hn) (nearest_mem x))
  rw [bundle, e, if_neg hs]

lemma rotate_eq (hv : v ≠ 0) (S : Finset (Center t)) {s : Center t} (hs : s ∉ S)
    (x : Torus t) :
    rotateC n s x * bundle F v S x = bundle F v (insert s S) x * rotateC n s x⁻¹ ∧
    rotateS n s x * bundle F v {s} x = bundle F v (insert s S) x * rotateS n s x⁻¹ ∧
    rotateS n s x * bundle F v S x = rotateS n s x⁻¹ ∧
    rotateC n s x * bundle F v {s} x = rotateC n s x⁻¹ := by
  have e : phase s x⁻¹ = phase s x := by rw [phase, radius_inv, phase]
  rw [bundle_insert F v S hs]
  by_cases h : radius s x ≤ 2
  · have hc : phase s x = Real.pi / 2 := by
      unfold phase
      rw [min_eq_left (by exact le_max_of_le_right (by linarith)), one_mul]
    simp [rotateC, rotateS, e, hc, bundle_other F S hs (show radius s x < 4 by linarith)]
  · have hb : bundle F v {s} x = 1 := by rw [bundle_single F hv, localTwist_far F hv (le_of_not_ge h)]
    by_cases k : radius s x < 4
    · simp [rotateC, rotateS, e, hb, bundle_other F S hs k]
    · have hc : phase s x = 0 := by
        unfold phase
        rw [max_eq_left (by linarith), min_eq_right zero_le_one, zero_mul]
      simp [rotateC, rotateS, e, hc, hb]

end RH381253
end


open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace RH381253

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {P Q W T R A B C D U V : Mat ι}

structure Nearby (P Q T : Mat ι) : Prop where
  ref : Reflected Q T
  close : ‖Q - P‖ ≤ 3/16

lemma Reflected.nearby (a : Reflected P R) : Nearby P P R :=
  ⟨a, by rw [sub_self, norm_zero]; norm_num⟩

variable [Nonempty ι]

lemma Nearby.compare (a : Nearby P Q T) (b : Nearby P W R)
    (h : Aᵀ * A = 1) (hc : ‖bracket P A‖ ≤ 1/4) (he : A * T = R * A) :
    negRank Q T = negRank W R :=
  negRank_eq a.ref b.ref h (near_compress _ _ _ _ a.close b.close (orth_norm h).le hc) he

lemma add_rank (p : Reflected P R) (a : Nearby P Q T) (b : Nearby P W U) (c : Nearby P C V)
    (ho : Aᵀ * A + Bᵀ * B = 1) (hs : Aᵀ * B = Bᵀ * A)
    (ha : ‖bracket P A‖ ≤ 1/8) (hb : ‖bracket P B‖ ≤ 1/8)
    (h₁ : A * T = V * A) (h₂ : B * U = V * B)
    (h₃ : B * T = R * B) (h₄ : A * U = R * A) :
    indexDiff C V P R = indexDiff Q T P R + indexDiff W U P R := by
  have h : turn A B * fromBlocks T 0 0 U = fromBlocks V 0 0 R * turn A B := by
    simp [turn, fromBlocks_multiply, h₁, h₂, h₃, h₄]
  have hk : ‖bracket (twice P) (turn A B)‖ ≤ 1/4 := by
    rw [turn_bracket]
    exact (turn_norm ha hb (by norm_num)).trans (by norm_num)
  have hx : Nearby (twice P) (fromBlocks Q 0 0 W) (fromBlocks T 0 0 U) :=
    ⟨pair_reflected a.ref b.ref, pair_close a.close b.close⟩
  have hy : Nearby (twice P) (fromBlocks C 0 0 P) (fromBlocks V 0 0 R) :=
    ⟨pair_reflected c.ref p, pair_close c.close p.nearby.close⟩
  have he := hx.compare hy (turn_orth ho hs) hk h
  rw [pair_rank a.ref b.ref, pair_rank c.ref p] at he
  unfold indexDiff
  omega

lemma near_twist (a : Reflected P R) (ho : Aᵀ * A = 1) (he : R * A = Aᵀ * R)
    (hc : ‖bracket P A‖ ≤ 1/4) :
    Nearby P (rounded P (A * R)) (A * R) := by
  have hr : Rᵀ * R = 1 := by rw [a.orth, a.invol]
  have hh : (A * R)ᵀ = A * R := by
    have h := congrArg (fun X => R * X * R) he
    rw [← mul_assoc, a.invol, one_mul, mul_assoc R (Aᵀ * R), mul_assoc Aᵀ,
      a.invol, mul_one] at h
    rw [transpose_mul, a.orth, h]
  have hv : (A * R)ᵀ * (A * R) = 1 := by
    rw [transpose_mul, mul_assoc, ← mul_assoc Aᵀ, ho, one_mul, hr]
  have hbr : ‖bracket (A * R) P‖ ≤ 1/4 := by
    rw [bracket_mul, show bracket R P = 0 by rw [bracket, a.comm, sub_self], mul_zero, zero_add]
    refine (norm_mul_le _ _).trans ?_
    rw [orth_norm hr, mul_one, bracket, norm_sub_rev]
    exact hc
  have ht := hv
  rw [hh] at ht
  exact ⟨(rounding a.proj a.symm ht hh (orth_norm hv).le hbr).1,
    (rounding a.proj a.symm ht hh (orth_norm hv).le hbr).2⟩

variable {α : Type} [Fintype α] [DecidableEq α]

theorem sum_index (a : Reflected P R) (q u : Finset α → Mat ι) (o : α)
    (h : ∀ s, Nearby P (q s) (u s))
    (h0 : u ∅ = R)
    (hs : ∀ i, negRank (q {o}) (u {o}) = negRank (q {i}) (u {i}))
    (ha : ∀ s i, i ∉ s → indexDiff (q (insert i s)) (u (insert i s)) P R =
      indexDiff (q s) (u s) P R + indexDiff (q {i}) (u {i}) P R)
    (hu : negRank (q Finset.univ) (u Finset.univ) = negRank P (-R)) :
    (Fintype.card α : ℤ) * indexDiff (q {o}) (u {o}) P R = indexDiff P (-R) P R := by
  have hb : negRank (q ∅) (u ∅) = negRank P R :=
    (h ∅).compare a.nearby (A := 1) (by simp) (by simp [bracket]) (by rw [h0]; simp)
  have hi (s : Finset α) : indexDiff (q s) (u s) P R =
      (s.card : ℤ) * indexDiff (q {o}) (u {o}) P R := by
    induction s using Finset.induction_on with
    | empty => simp [indexDiff, hb]
    | @insert i s hne ih =>
      rw [ha s i hne, ih, Finset.card_insert_of_notMem hne, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul]
      simp only [indexDiff, hs i]
  rw [← Finset.card_univ, ← hi, indexDiff, hu]
  rfl

end RH381253
end

open Matrix Filter Topology
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace RH381253
variable {t n L j : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {G : Directions t → Mat ι} {U : Mat ι} {B : Fin j → Mat ι}

set_option maxHeartbeats 900000 in
lemma grid_estimate (a : Spinor G U B) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (L : ℕ) [NeZero L] (M : Mat (ι × Grid t L)),
    ‖M‖ ≤ 1 → (U ⊗ₖ (1 : Mat (Grid t L))) * M = M * (U ⊗ₖ 1) →
    (∀ i, (G i ⊗ₖ (1 : Mat (Grid t L))) * M = M * (G i ⊗ₖ 1)) →
    Steps L t (embR ι _) M δ → ‖bracket (gridP L G U) M‖ ≤ ε := by
  obtain ⟨δ, hd, h⟩ := grid_slow (show 0 < ε / (1 + (t : ℝ))^2 by positivity)
  refine ⟨δ, hd, ?_⟩
  intro L _ M hm hu hg hs
  obtain ⟨hq,hz⟩ := h _ L t (embR ι _) M hm hs
  refine (projected_bound a hu hg (Q := powerGrid (avg (shiftGrid L)) t)
    (Z := gradGrid (avg (shiftGrid L)) (diff (shiftGrid L)) (CFC.sqrt (avg (shiftGrid L))) t)
    hq hz).trans ?_
  field_simp
  all_goals nlinarith

variable [NeZero L]

def multiplier (ι : Type) [DecidableEq ι] (L : ℕ) [NeZero L] (f : Torus t → Mat (Fin n)) :=
  multGrid ι (fun x : Grid t L => f (sample x))

lemma sample_steps [NeZero n] (f : Torus t → Mat (Fin n)) {δ : ℝ} (hd : 0 ≤ δ)
    (hf : ∀ (x : Grid t L) i,
      ‖f (sample (nextAt L t i x)) - f (sample x)‖ ≤ δ ∧
      ‖f (sample (prevAt L t i x)) - f (sample x)‖ ≤ δ) :
    Steps L t (embR (ι × Fin n) _) (multiplier ι L f) δ := by
  intro i
  rw [next_inv]
  have ho : (act (prevAt L t i))ᵀ * act (prevAt L t i) = 1 := by
    rw [← next_inv, transpose_transpose]
    exact mul_eq_one_comm.mp (next_orth i)
  exact ⟨mult_bracket _ _ (next_orth i) hd (fun x => (hf x i).1),
    mult_bracket _ _ ho hd (fun x => (hf x i).2)⟩

theorem sample_small [NeZero n] (a : Spinor G U B)
    {Z : Type} [MetricSpace Z] [CompactSpace Z] (f : Z → Torus t → Mat (Fin n))
    (hc : Continuous (Function.uncurry f)) (hn : ∀ z x, ‖f z x‖ ≤ 1)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ z, ‖bracket
      (gridP (l+1) (fun i => Lifted (G i) n) (Lifted U n)) (multiplier ι (l+1) (f z))‖ ≤ ε := by
  obtain ⟨δ, hd, h⟩ := grid_estimate (a.tensor (κ := Fin n)) he
  obtain ⟨η, hp, hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) δ hd
  filter_upwards [mesh_neighbors t hp] with l hl z
  apply h
  · exact mult_bound _ zero_le_one (fun x => hn z (sample x))
  · exact mult_spin _ _
  · exact fun i => mult_spin _ _
  apply sample_steps _ hd.le
  intro x i
  have aux (y : Grid t (l+1)) (hy : dist (sample y) (sample x) < η) :
      ‖f z (sample y) - f z (sample x)‖ ≤ δ := by
    rw [← dist_eq_norm]
    exact (hu (a := (z, sample y)) (b := (z, sample x))
      (by rw [Prod.dist_eq]; exact max_lt (by simpa using hp) hy)).le
  exact ⟨aux _ (hl x i).1, aux _ (hl x i).2⟩

def halfMove (ι : Type) [DecidableEq ι] (L : ℕ) [NeZero L] (s : Center t) :=
  (1 : Mat ι) ⊗ₖ act (translate (L := L) s)

omit [Nonempty ι] in
lemma half_orth (s : Center t) : (halfMove ι L s)ᵀ * halfMove ι L s = 1 := by
  have hi := translate_inv (L := L) s
  rw [halfMove, transp_kron, transpose_one, ← mul_kronecker_mul, one_mul,
    act_inv _ _ hi hi, act_mul, show translate (L := L) s ∘ translate s = id from funext hi,
    act_id, one_kronecker_one]

omit [Nonempty ι] in
lemma half_reflect (s : Center t) (U : Mat ι) :
    halfMove ι L s * gridR L t U = gridR L t U * halfMove ι L s := by
  rw [halfMove, gridR, flipGrid, ← act_power, ← mul_kronecker_mul,
    ← mul_kronecker_mul, one_mul, mul_one, act_mul, act_mul]
  exact congrArg (fun f => U ⊗ₖ act f) (funext (translate_reflect s).symm)

theorem half_comm (a : Spinor G U B) (s : Center t) {ε : ℝ} (he : 0 < ε) :
    ‖bracket (gridP L G U) (halfMove ι L s)‖ ≤ ε := by
  obtain ⟨δ, hd, h⟩ := grid_estimate a he
  refine h L (halfMove ι L s) (orth_norm (half_orth s)).le (separate _ _) (fun _ => separate _ _) ?_
  intro i
  let V := (1 : Mat ι) ⊗ₖ act (nextAt L t i)
  let W := halfMove ι L s
  have hc : V * W = W * V := by
    unfold V W halfMove
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, act_mul, act_mul]
    exact congrArg (fun f => ((1 : Mat ι) * 1) ⊗ₖ act f)
      (funext (walk_add t (halfStep s) i))
  have hw : Wᵀ = W := by
    unfold W halfMove
    have hi := translate_inv (L := L) s
    rw [transp_kron, transpose_one, act_inv _ _ hi hi]
  have hc' := congrArg Matrix.transpose hc
  rw [transpose_mul, transpose_mul, hw, show Vᵀ = (1 : Mat ι) ⊗ₖ (act (nextAt L t i))ᵀ by
    unfold V; rw [transp_kron, transpose_one]] at hc'
  constructor
  · change ‖bracket V W‖ ≤ δ
    simp [bracket, hc, hd.le]
  · change ‖bracket ((1 : Mat ι) ⊗ₖ (act (nextAt L t i))ᵀ) W‖ ≤ δ
    simp [bracket, hc', hd.le]

end RH381253
end


open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace RH381253
variable {t n L j : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {G : Directions t → Mat ι} {U : Mat ι} {B : Fin j → Mat ι}
    [NeZero L]

abbrev bigP (L n : ℕ) [NeZero L] (G : Directions t → Mat ι) (U : Mat ι) :=
  gridP L (fun i => Lifted (G i) n) (Lifted U n)
abbrev bigR (L n t : ℕ) [NeZero L] (U : Mat ι) := gridR L t (Lifted U n)

lemma big_ref (a : Spinor G U B) : Reflected (bigP L n G U) (bigR L n t U) :=
  grid_reflected L (a.tensor (κ := Fin n))

omit [Fintype ι] in
lemma sample_one : multiplier ι L (fun _ : Torus t => (1 : Mat (Fin n))) = 1 := mult_one

lemma sample_mul (f g : Torus t → Mat (Fin n)) :
    multiplier ι L f * multiplier ι L g = multiplier ι L (fun x => f x * g x) :=
  mult_mul _ _

omit [Fintype ι] in
lemma sample_tr (f : Torus t → Mat (Fin n)) :
    (multiplier ι L f)ᵀ = multiplier ι L (fun x => (f x)ᵀ) := mult_tr _

lemma sample_orth {f : Torus t → Mat (Fin n)} (h : ∀ x, (f x)ᵀ * f x = 1) :
    (multiplier ι L f)ᵀ * multiplier ι L f = 1 := by
  rw [sample_tr, sample_mul]
  simp only [h, sample_one]

lemma sample_inv (U : Mat ι) (f : Torus t → Mat (Fin n)) :
    bigR L n t U * multiplier ι L f =
    multiplier ι L (fun x => f x⁻¹) * bigR L n t U := by
  unfold bigR gridR Lifted flipGrid multiplier
  rw [← act_power, mult_move]
  simp only [← sample_reflect, reflectGrid]

lemma sample_twist (U : Mat ι) (f g h k : Torus t → Mat (Fin n))
    (he : ∀ x, f x * g x = h x * k x⁻¹) :
    multiplier ι L f * (multiplier ι L g * bigR L n t U) =
      (multiplier ι L h * bigR L n t U) * multiplier ι L k := by
  rw [← mul_assoc, mul_assoc (multiplier ι L h), sample_inv, ← mul_assoc, sample_mul, sample_mul]
  simp only [he]

lemma sample_rel (U : Mat ι) (f g k : Torus t → Mat (Fin n))
    (he : ∀ x, f x * g x = k x⁻¹) :
    multiplier ι L f * (multiplier ι L g * bigR L n t U) =
      bigR L n t U * multiplier ι L k := by
  rw [← mul_assoc, sample_inv, sample_mul]
  simp only [he]

lemma sample_neg (U : Mat ι) (f g : Torus t → Mat (Fin n))
    (he : ∀ x, f x * g x = -f x⁻¹) :
    multiplier ι L f * (multiplier ι L g * bigR L n t U) =
      (-bigR L n t U) * multiplier ι L f := by
  rw [Matrix.neg_mul, ← mul_assoc, sample_inv, sample_mul, ← Matrix.neg_mul]
  congr 1
  simp only [he, multiplier, multGrid, kron_neg]
  exact blockDiagonal_neg (fun x : Grid t L => (1 : Mat ι) ⊗ₖ f (sample x)⁻¹)

lemma sample_move (s : Center t) (f : Torus t → Mat (Fin n)) :
    halfMove (ι × Fin n) L s * multiplier ι L f =
      multiplier ι L (fun x => f (changeSign s x)) * halfMove (ι × Fin n) L s := by
  unfold halfMove multiplier
  rw [mult_act]
  simp only [sample_translate]

omit [Fintype ι] in
lemma sample_cont {Z : Type} [TopologicalSpace Z] {S : Set Z}
    (f : Z → Torus t → Mat (Fin n)) (hc : ∀ x, ContinuousOn (fun z => f z x) S) :
    ContinuousOn (fun z => multiplier ι L (f z)) S := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact mult_cont (fun z : S => fun x : Grid t L => f z.val (sample x))
    (fun x => continuousOn_iff_continuous_domRestrict.mp (hc _))

lemma sample_pair (f g : Torus t → Mat (Fin n))
    (ho : ∀ x, (f x)ᵀ * f x + (g x)ᵀ * g x = 1)
    (hs : ∀ x, (f x)ᵀ * g x = (g x)ᵀ * f x) :
    (multiplier ι L f)ᵀ * multiplier ι L f + (multiplier ι L g)ᵀ * multiplier ι L g = 1 ∧
    (multiplier ι L f)ᵀ * multiplier ι L g = (multiplier ι L g)ᵀ * multiplier ι L f := by
  rw [sample_tr, sample_tr, sample_mul, sample_mul, sample_mul, sample_mul]
  constructor
  · unfold multiplier
    rw [mult_add]
    simp only [ho, mult_one]
  · simp only [hs]

variable [Nonempty ι] [NeZero n]

theorem sample_finite (a : Spinor G U B) {α : Type} [Finite α]
    (f : α → Torus t → Mat (Fin n)) (hc : ∀ i, Continuous (f i)) (hn : ∀ i x, ‖f i x‖ ≤ 1)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ i, ‖bracket (bigP (l+1) n G U) (multiplier ι (l+1) (f i))‖ ≤ ε := by
  apply eventually_all.mpr
  intro i
  have h := sample_small a (fun _ : Unit => f i) ((hc i).comp continuous_snd)
    (fun _ => hn i) he
  exact h.mono fun _ h' => h' ()

end RH381253
end

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace RH381253

variable {t n r j L : ℕ} [NeZero L] {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : Directions t → Mat ι} {U : Mat ι} {B : Fin j → Mat ι}
  (F : OddFamily (t+r) n) {v : Vec (r+1)}

def patchedR (L : ℕ) [NeZero L] (U : Mat ι) (v : Vec (r+1)) (s : Finset (Center t)) :=
  multiplier ι L (bundle F v s) * bigR L n t U

def patchedQ (L : ℕ) [NeZero L] (G : Directions t → Mat ι) (U : Mat ι)
    (v : Vec (r+1)) (s : Finset (Center t)) :=
  rounded (bigP L n G U) (patchedR F L U v s)

lemma patched_central (a : Spinor G U B) (s : Finset (Center t)) (i : Fin j) :
    let C := Lifted (B i) n ⊗ₖ (1 : Mat (Grid t L))
    patchedR F L U v s * C = C * patchedR F L U v s := by
  have h := (grid_central L (a.tensor (κ := Fin n)) i).2
  dsimp only [patchedR, bigR, multiplier, Lifted]
  rw [mul_assoc, h, ← mul_assoc, ← mult_spin, mul_assoc]

variable [Nonempty ι] [NeZero n]

lemma patched_near (a : Spinor G U B) (hv : v ≠ 0) (s : Finset (Center t))
    (hc : ‖bracket (bigP L n G U) (multiplier ι L (bundle F v s))‖ ≤ 1/4) :
    Nearby (bigP L n G U) (patchedQ F L G U v s) (patchedR F L U v s) := by
  refine near_twist (big_ref a) (sample_orth (bundle_orth F hv s)) ?_ hc
  rw [sample_inv, sample_tr]
  simp only [show ∀ x, bundle F v s x⁻¹ = (bundle F v s x)ᵀ from fun x => (bundle_symm F hv s x).1]

lemma patched_shift (a : Spinor G U B) (hv : v ≠ 0)
    (h : ∀ s, Nearby (bigP L n G U) (patchedQ F L G U v s) (patchedR F L U v s))
    (s : Center t) :
    negRank (patchedQ F L G U v {origin t}) (patchedR F L U v {origin t}) =
    negRank (patchedQ F L G U v {s}) (patchedR F L U v {s}) := by
  refine (h _).compare (h _) (half_orth (L := L) s)
    (half_comm (a.tensor (κ := Fin n)) s (by norm_num)) ?_
  rw [patchedR, patchedR, ← mul_assoc, sample_move, mul_assoc, half_reflect, mul_assoc]
  simp only [bundle_shift F hv]

lemma patched_total (a : Spinor G U B) (hv : v ≠ 0)
    (h : ∀ s, Nearby (bigP L n G U) (patchedQ F L G U v s) (patchedR F L U v s))
    (hk : ‖bracket (bigP L n G U) (multiplier ι L (glueK F v))‖ ≤ 1/4) :
    negRank (patchedQ F L G U v Finset.univ) (patchedR F L U v Finset.univ) =
    negRank (bigP L n G U) (-bigR L n t U) :=
  (h _).compare (big_ref a).negate.nearby (sample_orth (glueK_orth F hv)) hk
    (sample_neg _ _ _ (glueK_relation F hv))

lemma patched_add (a : Spinor G U B) (hv : v ≠ 0)
    (h : ∀ s, Nearby (bigP L n G U) (patchedQ F L G U v s) (patchedR F L U v s))
    (S : Finset (Center t)) (s : Center t) (hs : s ∉ S)
    (hc : ‖bracket (bigP L n G U) (multiplier ι L (rotateC n s))‖ ≤ 1/8)
    (hd : ‖bracket (bigP L n G U) (multiplier ι L (rotateS n s))‖ ≤ 1/8) :
    let d := fun u => indexDiff (patchedQ F L G U v u) (patchedR F L U v u)
      (bigP L n G U) (bigR L n t U)
    d (insert s S) = d S + d {s} := by
  have e := sample_pair (ι := ι) (L := L) _ _ (rotate_orth n s) (rotate_symm n s)
  have k := rotate_eq F hv S hs
  exact add_rank (big_ref a) (h S) (h {s}) (h (insert s S)) e.1 e.2 hc hd
    (sample_twist _ _ _ _ _ (fun x => (k x).1))
    (sample_twist _ _ _ _ _ (fun x => (k x).2.1))
    (sample_rel _ _ _ _ (fun x => (k x).2.2.1))
    (sample_rel _ _ _ _ (fun x => (k x).2.2.2))

lemma patched_sum (a : Spinor G U B) (hv : v ≠ 0)
    (h : ∀ s, Nearby (bigP L n G U) (patchedQ F L G U v s) (patchedR F L U v s))
    (hk : ‖bracket (bigP L n G U) (multiplier ι L (glueK F v))‖ ≤ 1/4)
    (hc : ∀ s, ‖bracket (bigP L n G U) (multiplier ι L (rotateC n s))‖ ≤ 1/8)
    (hd : ∀ s, ‖bracket (bigP L n G U) (multiplier ι L (rotateS n s))‖ ≤ 1/8) :
    2 ^ t * indexDiff (patchedQ F L G U v {origin t}) (patchedR F L U v {origin t})
      (bigP L n G U) (bigR L n t U) =
      indexDiff (bigP L n G U) (-bigR L n t U) (bigP L n G U) (bigR L n t U) := by
  have he : patchedR F L U v ∅ = bigR L n t U := by
    have hb : bundle F v ∅ = fun _ => 1 := by funext x; simp [bundle]
    rw [patchedR, hb, sample_one, one_mul]
  have hh := sum_index (big_ref a) _ _ (origin t) h he (patched_shift F a hv h)
    (fun S s hs => patched_add F a hv h S s hs (hc s) (hd s)) (patched_total F a hv h hk)
  simpa [Center, Fintype.card_fun] using hh

end RH381253
end


open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace RH381253

variable {t n r j L : ℕ} [NeZero L] {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : Directions t → Mat ι} {U : Mat ι} {B : Fin j → Mat ι}
  (F : OddFamily (t+r) n) {v : Vec (r+1)}

lemma patch_empty [IsEmpty ι] (a : Spinor G U B) : PatchIndex G U B n 1 r := by
  let P := bigP 1 n G U
  let R := bigR 1 n t U
  refine ⟨P, R, big_ref a, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _, ?_, ?_⟩
  · change 2^t * indexDiff P R P R = indexDiff P (-R) P R
    rw [show -R = R from Subsingleton.elim _ _]
    simp [indexDiff]
  · simp [indexDiff, P, R, bigP, bigR]

variable [Nonempty ι] [NeZero n]

lemma gluing_small (a : Spinor G U B) (hv : v ≠ 0)
    {S : Set (Vec (r+1))} (hc : IsCompact S) (hn : ∀ y ∈ S, y ≠ 0) :
    ∀ᶠ l : ℕ in atTop, ∀ y ∈ S,
      ‖bracket (bigP (l+1) n G U) (multiplier ι (l+1) (gluing F v y))‖ ≤ 1/4 := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hc
  have h := sample_small a (fun y : S => gluing F v y.val)
    (gluing_cont F hv (fun p : S × Torus t => p.1.val)
      (continuous_subtype_val.comp continuous_fst) (fun p => hn _ p.1.property)
      Prod.snd continuous_snd)
    (fun y x => (orth_norm (gluing_orth F hv (hn _ y.property) x)).le)
    (show (0 : ℝ) < 1/4 by norm_num)
  exact h.mono fun _ hh y hy => hh ⟨y,hy⟩

set_option maxHeartbeats 1200000 in
lemma patch_law_aux (F : OddFamily (t+r) n) (a : Spinor G U B) (hv : v ≠ 0) (hr : r ≤ 2) :
    ∃ (L : ℕ) (_ : NeZero L), PatchIndex G U B n L r := by
  obtain ⟨S, compact, nz, test⟩ := sphere_test r hr
  have q := sample_finite a (bundle F v) (bundle_cont F hv)
    (fun s x => (orth_norm (bundle_orth F hv s x)).le) (show (0 : ℝ) < 1/4 by norm_num)
  have k := sample_finite a (fun _ : Unit => glueK F v) (fun _ => glueK_cont F hv)
    (fun _ x => (orth_norm (glueK_orth F hv x)).le) (show (0 : ℝ) < 1/4 by norm_num)
  have c := sample_finite a (rotateC n) (rotateC_cont n)
    (fun s x => rotateC_bound s x) (show (0 : ℝ) < 1/8 by norm_num)
  have d := sample_finite a (rotateS n) (rotateS_cont n)
    (fun s x => rotateS_bound s x) (show (0 : ℝ) < 1/8 by norm_num)
  have g := gluing_small F a hv compact nz
  obtain ⟨l, hq, hk, hc, hd, hg⟩ := (q.and (k.and (c.and (d.and g)))).exists
  let L := l+1
  have h := fun s => patched_near F a hv s (hq s)
  let s := ({origin t} : Finset (Center t))
  have p := big_ref (L := L) (n := n) a
  refine ⟨L, inferInstance, patchedQ F L G U v s, patchedR F L U v s, (h s).ref,
    ?_, patched_central F a s, patched_sum F a hv h (hk ()) hc hd, ?_⟩
  · intro i
    exact rounded_commute p.symm (h s).ref.orth
      (grid_central L (a.tensor (κ := Fin n)) i).1 (patched_central F a s i)
  · refine test _ _ _ _ _ (h s).ref p (fun y => multiplier ι L (gluing F v y))
      (sample_cont (gluing F v) ?_) (fun y hy => sample_orth (gluing_orth F hv (nz _ hy))) ?_ ?_
    · intro x
      apply continuousOn_iff_continuous_domRestrict.mpr
      exact gluing_cont F hv (fun y : S => y.val) continuous_subtype_val
        (fun y => nz _ y.property) (fun _ => x) continuous_const
    · intro y hy
      exact near_compress _ _ _ _ (h s).close p.nearby.close
        (orth_norm (sample_orth (gluing_orth F hv (nz _ hy)))).le (hg y hy)
    · exact fun y _ => sample_rel _ _ _ _ (gluing_relation F hv y)

theorem patch_law : PatchLaw := by
  intro t r n j _ hr hn F ι _ _ G U B a
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1, inferInstance, patch_empty a⟩
  | inr h =>
    let : NeZero n := ⟨hn.ne'⟩
    have hv : (fun _ : Fin (r+1) => (1 : ℝ)) ≠ 0 :=
      fun e => one_ne_zero (congrFun e 0)
    exact patch_law_aux F a hv hr

end RH381253
end

theorem OMA.solution : type_of% @OMA.S_mo_381253.main := RH381253.via_grid RH381253.patch_law
