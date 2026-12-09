import OMAReductions.R_arxiv_2610_01216_R1

-- Adapts @apullin's NeonMorley and MorleyCert from proofs/arxiv-2610.01216.R1.H1.lean.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8558497d2b38e06aa2bb677315152456cd50dd7a/proofs/arxiv-2610.01216.R1.H1.lean (via LTS Wiki)


open Matrix BigOperators OMA.S_arxiv_2610_01216

open Matrix BigOperators OMA.S_arxiv_2610_01216


open Matrix BigOperators
open scoped NNReal

namespace MorleyCert

structure Ball where
  mid : ℚ
  rad : ℚ

def Ball.has (b : Ball) (x : ℝ) : Prop := |x - b.mid| ≤ b.rad

def Ball.point (q : ℚ) : Ball := ⟨q, 0⟩

def Ball.add (a b : Ball) : Ball := ⟨a.mid + b.mid, a.rad + b.rad⟩

def Ball.neg (a : Ball) : Ball := ⟨-a.mid, a.rad⟩

def Ball.mul (a b : Ball) : Ball :=
  ⟨a.mid * b.mid, |a.mid| * b.rad + |b.mid| * a.rad + a.rad * b.rad⟩

def Ball.bound (b : Ball) : ℚ := |b.mid| + b.rad

theorem Ball.point_has (q : ℚ) : (point q).has (q : ℝ) := by simp [point, has]

theorem Ball.has_add {a b : Ball} {x y : ℝ} (hx : a.has x) (hy : b.has y) :
    (a.add b).has (x+y) := by
  unfold has add at *
  push_cast
  rw [show x + y - (↑a.mid + ↑b.mid) = (x-↑a.mid)+(y-↑b.mid) by ring]
  exact (abs_add_le ..).trans (add_le_add hx hy)

theorem Ball.has_neg {a : Ball} {x : ℝ} (hx : a.has x) : a.neg.has (-x) := by
  unfold has neg at *
  push_cast
  rw [show -x - -↑a.mid = -(x - ↑a.mid) by ring, abs_neg]
  exact hx

theorem Ball.has_mul {a b : Ball} {x y : ℝ} (hx : a.has x) (hy : b.has y) :
    (a.mul b).has (x*y) := by
  unfold has mul at *
  push_cast
  rw [show x*y - ↑a.mid*↑b.mid = ↑a.mid*(y-↑b.mid)+↑b.mid*(x-↑a.mid)+(x-↑a.mid)*(y-↑b.mid) by ring]
  apply (abs_add_le ..).trans
  apply add_le_add
  · apply (abs_add_le ..).trans
    simp only [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
  · rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem Ball.le_bound {a : Ball} {x : ℝ} (hx : a.has x) : |x| ≤ (a.bound : ℝ) := by
  unfold has bound at *
  push_cast
  rw [← sub_add_cancel x (a.mid : ℝ)]
  exact (abs_add_le ..).trans (by rw [add_comm]; exact add_le_add le_rfl hx)

def Ball.sumList : List Ball → Ball
  | [] => point 0
  | i :: is => i.add (sumList is)

theorem Ball.has_sumList (l : List Ball) (v : List ℝ)
    (h : List.Forall₂ Ball.has l v) : (sumList l).has v.sum := by
  induction h with
  | nil => simpa [sumList] using point_has 0
  | cons h _ ih => exact has_add h ih

def Ball.sum {n : ℕ} (b : Fin n → Ball) : Ball :=
  sumList (List.ofFn b)

theorem Ball.has_sum {n : ℕ} {b : Fin n → Ball} {v : Fin n → ℝ}
    (h : ∀ i, (b i).has (v i)) : (Ball.sum b).has (∑ i, v i) := by
  have hh : ∀ {m : ℕ} (f : Fin m → Ball) (g : Fin m → ℝ),
      (∀ i, (f i).has (g i)) → List.Forall₂ Ball.has (List.ofFn f) (List.ofFn g) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro f g hfg
      rw [List.ofFn_succ, List.ofFn_succ]
      exact .cons (hfg 0) (ih _ _ fun i => hfg i.succ)
  simpa only [Ball.sum, List.sum_ofFn] using has_sumList _ _ (hh b v h)

inductive Poly (ι : Type*) where
  | const (q : ℚ)
  | var (i : ι)
  | plus (a b : Poly ι)
  | opp (a : Poly ι)
  | times (a b : Poly ι)

instance {ι : Type*} : Add (Poly ι) := ⟨Poly.plus⟩
instance {ι : Type*} : Neg (Poly ι) := ⟨Poly.opp⟩
instance {ι : Type*} : Sub (Poly ι) := ⟨fun a b => a + -b⟩
instance {ι : Type*} : Mul (Poly ι) := ⟨Poly.times⟩
instance {ι : Type*} (n : ℕ) : OfNat (Poly ι) n := ⟨Poly.const n⟩

def Poly.sum {ι : Type*} {n : ℕ} (p : Fin n → Poly ι) : Poly ι :=
  (List.ofFn p).foldr (· + ·) 0

def Poly.eval {ι : Type*} {R : Type*} [Add R] [Neg R] [Mul R] [RatCast R]
    (x : ι → R) : Poly ι → R
  | .const q => q
  | .var i => x i
  | .plus a b => eval x a + eval x b
  | .opp a => -eval x a
  | .times a b => eval x a * eval x b

variable {ι : Type*}

@[simp] theorem Poly.eval_add (x : ι → ℝ) (a b : Poly ι) :
    eval x (a+b) = eval x a + eval x b := rfl
@[simp] theorem Poly.eval_neg (x : ι → ℝ) (a : Poly ι) : eval x (-a) = -eval x a := rfl
@[simp] theorem Poly.eval_sub (x : ι → ℝ) (a b : Poly ι) : eval x (a-b) = eval x a - eval x b := by
  rw [sub_eq_add_neg]
  rfl
@[simp] theorem Poly.eval_mul (x : ι → ℝ) (a b : Poly ι) :
    eval x (a*b) = eval x a * eval x b := rfl
@[simp] theorem Poly.eval_num (x : ι → ℝ) (n : ℕ) [n.AtLeastTwo] :
    eval x (OfNat.ofNat n) = (OfNat.ofNat n : ℝ) := by
  change ((n : ℚ) : ℝ) = n
  simp
@[simp] theorem Poly.eval_two (x : ι → ℝ) : eval x 2 = 2 := by change ((2 : ℚ) : ℝ) = 2; norm_num
@[simp] theorem Poly.eval_three (x : ι → ℝ) : eval x 3 = 3 := by change ((3 : ℚ) : ℝ) = 3; norm_num
@[simp] theorem Poly.eval_four (x : ι → ℝ) : eval x 4 = 4 := by change ((4 : ℚ) : ℝ) = 4; norm_num
@[simp] theorem Poly.eval_zero (x : ι → ℝ) : eval x 0 = 0 := by change ((0 : ℚ) : ℝ) = 0; simp
@[simp] theorem Poly.eval_one (x : ι → ℝ) : eval x 1 = 1 := by change ((1 : ℚ) : ℝ) = 1; simp
@[simp] theorem Poly.eval_const (x : ι → ℝ) (q : ℚ) : eval x (const q) = q := rfl
@[simp] theorem Poly.eval_var (x : ι → ℝ) (i : ι) : eval x (var i) = x i := rfl
@[simp] theorem Poly.eval_sum {n : ℕ} (x : ι → ℝ) (p : Fin n → Poly ι) :
    eval x (Poly.sum p) = ∑ i, eval x (p i) := by
  induction n with
  | zero => simp [Poly.sum]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Poly.sum, List.ofFn_succ, List.foldr_cons, eval_add]
    exact congrArg (eval x (p 0) + ·) (ih _)

def Poly.encl (I : ι → Ball) : Poly ι → Ball
  | .const q => Ball.point q
  | .var i => I i
  | .plus a b => (encl I a).add (encl I b)
  | .opp a => (encl I a).neg
  | .times a b => (encl I a).mul (encl I b)

theorem Poly.encl_correct (I : ι → Ball) (x : ι → ℝ) (hx : ∀ i, (I i).has (x i))
    (f : Poly ι) : (encl I f).has (eval x f) := by
  induction f with
  | const q => exact Ball.point_has q
  | var i => exact hx i
  | plus a b ha hb => exact Ball.has_add ha hb
  | opp a ha => exact Ball.has_neg ha
  | times a b ha hb => exact Ball.has_mul ha hb

theorem Poly.eval_rat (x : ι → ℚ) (f : Poly ι) :
    eval (fun i => (x i : ℝ)) f = (eval x f : ℚ) := by
  induction f <;> simp [eval, *, Rat.cast_add, Rat.cast_mul, Rat.cast_neg]

variable [DecidableEq ι]

def Poly.slope (x y : ι → ℝ) (i : ι) : Poly ι → ℝ
  | .const _ => 0
  | .var j => if j = i then 1 else 0
  | .plus a b => slope x y i a + slope x y i b
  | .opp a => -slope x y i a
  | .times a b => slope x y i a * eval x b + eval y a * slope x y i b

def Poly.slopeEncl (I : ι → Ball) (i : ι) : Poly ι → Ball
  | .const _ => Ball.point 0
  | .var j => Ball.point (if j = i then 1 else 0)
  | .plus a b => (slopeEncl I i a).add (slopeEncl I i b)
  | .opp a => (slopeEncl I i a).neg
  | .times a b =>
    ((slopeEncl I i a).mul (encl I b)).add ((encl I a).mul (slopeEncl I i b))

theorem Poly.slopeEncl_correct (I : ι → Ball) (x y : ι → ℝ)
    (hx : ∀ i, (I i).has (x i)) (hy : ∀ i, (I i).has (y i)) (i : ι) (f : Poly ι) :
    (slopeEncl I i f).has (slope x y i f) := by
  induction f with
  | const q => simpa [slopeEncl, slope] using Ball.point_has 0
  | var j => by_cases h : j = i <;> simp [slopeEncl, slope, h, Ball.has, Ball.point]
  | plus a b ha hb => exact Ball.has_add ha hb
  | opp a ha => exact Ball.has_neg ha
  | times a b ha hb =>
    exact Ball.has_add (Ball.has_mul ha (encl_correct I x hx b))
      (Ball.has_mul (encl_correct I y hy a) hb)

theorem Poly.eval_sub_eval [Fintype ι] (x y : ι → ℝ) (f : Poly ι) :
    eval x f - eval y f = ∑ i, slope x y i f * (x i - y i) := by
  induction f with
  | const q => simp [eval, slope]
  | var j => simp [eval, slope, ite_mul, Finset.sum_ite_eq]
  | plus a b ha hb =>
    simp only [eval, slope, add_mul, Finset.sum_add_distrib, ← ha, ← hb]
    ring
  | opp a ha =>
    simp only [eval, slope, neg_mul, Finset.sum_neg_distrib, ← ha]
    ring
  | times a b ha hb =>
    calc
      _ = (eval x a - eval y a) * eval x b + eval y a * (eval x b - eval y b) := by
        simp only [eval]; ring
      _ = _ := by
        rw [ha, hb, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [slope]
        ring

end MorleyCert

namespace MorleyCert

theorem row_mulVec_bound {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (v : ι → ℝ)
    (i : ι) : |(A *ᵥ v) i| ≤ (∑ j, |A i j|) * ‖v‖ := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j

theorem unit_of_row_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (h : ∀ i, (∑ j, |(1-A) i j|) ≤ 1/2) : IsUnit A := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w hvw
  let u := v-w
  have hu : A *ᵥ u = 0 := by
    rw [show u = v-w by rfl, Matrix.mulVec_sub, hvw, sub_self]
  have he : (1-A) *ᵥ u = u := by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hu, sub_zero]
  have hh : ‖u‖ ≤ (1/2)*‖u‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    rw [Real.norm_eq_abs]
    calc
      |u i| = |((1-A) *ᵥ u) i| := by rw [he]
      _ ≤ (1/2)*‖u‖ := (row_mulVec_bound _ _ _).trans (mul_le_mul_of_nonneg_right (h i) (norm_nonneg _))
  have hz : u = 0 := norm_eq_zero.mp (by linarith [norm_nonneg u])
  exact sub_eq_zero.mp hz

theorem root_of_contraction {m : ℕ} (g : (Fin m → ℝ) → (Fin m → ℝ)) (c : Fin m → ℝ)
    {r : ℝ} (hr : 0 ≤ r) (hres : dist (g c) c ≤ r/2)
    (hlip : ∀ u v, dist u c ≤ r → dist v c ≤ r → dist (g u) (g v) ≤ (1/2)*dist u v) :
    ∃ u, dist u c ≤ r ∧ g u = u := by
  let s : Set (Fin m → ℝ) := Metric.closedBall c r
  have hc : c ∈ s := Metric.mem_closedBall_self hr
  have hm : Set.MapsTo g s s := by
    intro u hu
    change dist u c ≤ r at hu
    change dist (g u) c ≤ r
    have H := dist_triangle (g u) (g c) c
    linarith [hlip u c hu (by simpa using hr)]
  have ht : ContractingWith (1/2 : ℝ≥0) (hm.restrict g s s) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    change dist (g u.val) (g v.val) ≤ _ * dist u.val v.val
    simpa using hlip u.val v.val u.property v.property
  obtain ⟨u, hu, hu', _⟩ := ht.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hm hc (edist_ne_top _ _)
  exact ⟨u, hu, hu'⟩

structure Newton (m : ℕ) where
  inverse : Matrix (Fin m) (Fin m) ℚ
  param : ℚ
  delta : ℚ
  center : Fin m → ℚ
  velocity : Fin m → ℚ
  radius : ℚ

variable {m : ℕ}

def Newton.position (d : Newton m) : Option (Fin m) → ℚ
  | none => d.param
  | some i => d.center i

def Newton.direction (d : Newton m) : Option (Fin m) → ℚ
  | none => 1
  | some i => d.velocity i

def Newton.box (d : Newton m) (r : ℚ) : Option (Fin m) → Ball
  | none => ⟨d.param, d.delta⟩
  | some i => ⟨d.center i, |d.velocity i| * d.delta + r⟩

def Newton.target (d : Newton m) (s : ℝ) (i : Fin m) : ℝ :=
  d.center i + (d.velocity i : ℝ) * (s - d.param)

def Newton.input (s : ℝ) (u : Fin m → ℝ) : Option (Fin m) → ℝ
  | none => s
  | some i => u i

def Newton.preEncl (d : Newton m) (F : Fin m → Poly (Option (Fin m)))
    (r : ℚ) (i : Fin m) (a : Option (Fin m)) : Ball :=
  Ball.sum fun j => (Ball.point (d.inverse i j)).mul (Poly.slopeEncl (d.box r) a (F j))

def Newton.identityMinus (d : Newton m) (F : Fin m → Poly (Option (Fin m)))
    (i j : Fin m) : Ball :=
  (Ball.point (if i = j then 1 else 0)).add ((d.preEncl F d.radius i (some j)).neg)

def Newton.residual (d : Newton m) (F : Fin m → Poly (Option (Fin m))) (i : Fin m) : ℚ :=
  (List.ofFn fun j => d.inverse i j * Poly.eval d.position (F j)).sum

def Newton.resSlope (d : Newton m) (F : Fin m → Poly (Option (Fin m))) (i : Fin m) : Ball :=
  (d.preEncl F 0 i none).add <|
    Ball.sum fun j => (d.preEncl F 0 i (some j)).mul (Ball.point (d.velocity j))

def Newton.Valid (d : Newton m) (F : Fin m → Poly (Option (Fin m))) : Prop :=
  0 ≤ d.delta ∧ 0 ≤ d.radius ∧
    (∀ i, (List.ofFn fun j => (d.identityMinus F i j).bound).sum ≤ 1/2) ∧
    (∀ i, |d.residual F i| + d.delta * (d.resSlope F i).bound ≤ d.radius/2)

instance (d : Newton m) (F : Fin m → Poly (Option (Fin m))) :
    Decidable (d.Valid F) := by unfold Newton.Valid; infer_instance

theorem Newton.box_correct (d : Newton m) {s : ℝ} (hs : |s - d.param| ≤ d.delta)
    {u : Fin m → ℝ} {r : ℚ} (hu : ∀ i, |u i - d.target s i| ≤ r) :
    ∀ a, (d.box r a).has (Newton.input s u a) := by
  rintro (_ | i)
  · exact hs
  · unfold Ball.has Newton.box Newton.input
    push_cast
    rw [show u i - ↑(d.center i) = (u i - d.target s i) +
        (d.velocity i : ℝ) * (s - d.param) by unfold target; ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_left hs (abs_nonneg _)) (hu i)

theorem Newton.preEncl_correct (d : Newton m) (F : Fin m → Poly (Option (Fin m)))
    {r : ℚ} {x y : Option (Fin m) → ℝ} (hx : ∀ a, (d.box r a).has (x a))
    (hy : ∀ a, (d.box r a).has (y a)) (i : Fin m) (a : Option (Fin m)) :
    (d.preEncl F r i a).has (∑ j, (d.inverse i j : ℝ) * Poly.slope x y a (F j)) := by
  apply Ball.has_sum
  intro j
  exact Ball.has_mul (Ball.point_has _) (Poly.slopeEncl_correct _ _ _ hx hy _ _)

theorem Newton.pre_sub (d : Newton m) (F : Fin m → Poly (Option (Fin m)))
    (x y : Option (Fin m) → ℝ) (i : Fin m) :
    (∑ j, (d.inverse i j : ℝ) * Poly.eval x (F j)) -
      (∑ j, (d.inverse i j : ℝ) * Poly.eval y (F j)) =
        ∑ a, (∑ j, (d.inverse i j : ℝ) * Poly.slope x y a (F j)) * (x a - y a) := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, Poly.eval_sub_eval, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem Newton.have_root (d : Newton m) (F : Fin m → Poly (Option (Fin m)))
    (hv : d.Valid F) (s : ℝ) (hs : |s - d.param| ≤ d.delta) :
    ∃ u : Fin m → ℝ, (∀ i, |u i - d.target s i| ≤ d.radius) ∧
      ∀ i, Poly.eval (Newton.input s u) (F i) = 0 := by
  rcases hv with ⟨hdel, hrad, hsmall, hres⟩
  have hr : (0 : ℝ) ≤ d.radius := by exact_mod_cast hrad
  let c := d.target s
  let B : Matrix (Fin m) (Fin m) ℝ := fun i j => d.inverse i j
  let f (u : Fin m → ℝ) : Fin m → ℝ := fun i => Poly.eval (Newton.input s u) (F i)
  let g (u : Fin m → ℝ) := u - B *ᵥ f u
  let J (u v : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
    fun i j => Poly.slope (Newton.input s u) (Newton.input s v) (some j) (F i)
  have w {u : Fin m → ℝ} (hu : dist u c ≤ d.radius) (i : Fin m) :
      |u i - c i| ≤ d.radius := by
    rw [dist_pi_le_iff hr] at hu
    exact hu i
  have hrow (u v : Fin m → ℝ) (hu : dist u c ≤ d.radius) (hv : dist v c ≤ d.radius) (i : Fin m) :
      (∑ j, |(1 - B * J u v) i j|) ≤ 1/2 := by
    calc
      _ ≤ ∑ j, ((d.identityMinus F i j).bound : ℝ) := Finset.sum_le_sum (fun j _ => ?_)
      _ ≤ _ := ?_
    · apply Ball.le_bound (a := d.identityMinus F i j)
      simp only [identityMinus, Matrix.sub_apply, Matrix.one_apply, B, J]
      rw [sub_eq_add_neg]
      apply Ball.has_add
      · by_cases h : i = j <;> simp [h, Ball.has, Ball.point]
      · exact Ball.has_neg (d.preEncl_correct F (d.box_correct hs (w hu)) (d.box_correct hs (w hv)) _ _)
    · have hh := hsmall i
      rw [List.sum_ofFn] at hh
      simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr hh
  have hdiff (u v : Fin m → ℝ) : g u - g v = (1 - B * J u v) *ᵥ (u-v) := by
    funext i
    have hh := d.pre_sub F (Newton.input s u) (Newton.input s v) i
    rw [Fintype.sum_option] at hh
    simp only [Newton.input, sub_self, mul_zero, zero_add] at hh
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    have h1 : ((B * J u v) *ᵥ (u-v)) i =
        ∑ a : Fin m, (∑ j, (d.inverse i j : ℝ) * Poly.slope (Newton.input s u)
          (Newton.input s v) (some a) (F j)) * (u a-v a) := by
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
      apply Finset.sum_congr rfl
      intro a _
      rw [Matrix.mul_apply]
    simp only [g, Pi.sub_apply, h1, ← hh]
    change u i - (∑ j, (d.inverse i j : ℝ) * Poly.eval (Newton.input s u) (F j)) - _ = _
    change _ = u i - v i - _
    simp only [B, f, Matrix.mulVec, dotProduct]
    ring
  have hres' : dist (g c) c ≤ (d.radius : ℝ)/2 := by
    refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
    have hcc : ∀ i, |c i - d.target s i| ≤ (0 : ℝ) := by simp [c]
    have h0 : ∀ a, (d.box 0 a).has (d.position a : ℝ) := by
      have hdelR : (0 : ℝ) ≤ d.delta := by exact_mod_cast hdel
      rintro (_ | j)
      · simpa [Newton.position, Newton.box, Ball.has] using hdelR
      · simp [Newton.position, Newton.box, Ball.has]
        positivity
    let x := Newton.input s c
    let y := fun a => (d.position a : ℝ)
    have hdif (a : Option (Fin m)) : x a - y a = (d.direction a : ℝ)*(s-d.param) := by
      cases a <;> simp [x, y, Newton.input, Newton.position, Newton.direction, c, Newton.target]
    have hb := d.pre_sub F x y i
    simp_rw [hdif, ← mul_assoc, ← Finset.sum_mul] at hb
    simp only [Fintype.sum_option, Newton.direction, Rat.cast_one, mul_one] at hb
    have hbb : (d.resSlope F i).has
        ((∑ j, (d.inverse i j : ℝ) * Poly.slope x y none (F j)) +
         ∑ a : Fin m, (∑ j, (d.inverse i j : ℝ) * Poly.slope x y (some a) (F j)) *
           (d.velocity a : ℝ)) := by
      apply Ball.has_add
      · exact d.preEncl_correct F (d.box_correct hs (by simpa using hcc)) h0 _ _
      · apply Ball.has_sum
        intro a
        exact Ball.has_mul (d.preEncl_correct F (d.box_correct hs (by simpa using hcc)) h0 _ _)
          (Ball.point_has _)
    have hbase : (∑ j, (d.inverse i j : ℝ) * Poly.eval y (F j)) = (d.residual F i : ℝ) := by
      simp [y, Poly.eval_rat, residual, List.sum_ofFn, Rat.cast_sum, Rat.cast_mul]
    have hcalc :
        (B *ᵥ f c) i = (d.residual F i : ℝ) +
          (((∑ j, (d.inverse i j : ℝ) * Poly.slope x y none (F j)) +
            ∑ a : Fin m, (∑ j, (d.inverse i j : ℝ) * Poly.slope x y (some a) (F j)) *
              (d.velocity a : ℝ))) * (s - d.param) := by
      rw [hbase] at hb
      change (∑ j, (d.inverse i j : ℝ) * Poly.eval x (F j)) = _
      linarith only [hb]
    rw [Real.dist_eq]
    simp only [g, Pi.sub_apply, sub_sub_cancel_left, abs_neg]
    rw [hcalc]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    have hresR : |(d.residual F i : ℝ)| +
        (d.delta : ℝ) * (d.resSlope F i).bound ≤ (d.radius : ℝ)/2 := by
      exact_mod_cast hres i
    refine (add_le_add_right (mul_le_mul (Ball.le_bound hbb) hs (abs_nonneg _)
        ((abs_nonneg _).trans (Ball.le_bound hbb))) _).trans ?_
    simpa only [mul_comm (↑(d.resSlope F i).bound : ℝ)] using hresR
  have hlip u v (hu : dist u c ≤ d.radius) (hv : dist v c ≤ d.radius) :
      dist (g u) (g v) ≤ (1/2)*dist u v := by
    rw [dist_eq_norm, dist_eq_norm, hdiff]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact (row_mulVec_bound _ _ _).trans (mul_le_mul_of_nonneg_right (hrow u v hu hv i) (norm_nonneg _))
  obtain ⟨u, hu, hfu⟩ := root_of_contraction g c hr hres' hlip
  have hunit : IsUnit B := isUnit_of_mul_isUnit_left (unit_of_row_bound _ (hrow u u hu hu))
  have hz : B *ᵥ f u = 0 := by
    have he : u - B *ᵥ f u = u := hfu
    exact (sub_eq_self.mp he)
  have hh : f u = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr hunit)
    (by rw [hz, Matrix.mulVec_zero])
  exact ⟨u, w hu, fun i => congrFun hh i⟩

end MorleyCert


open Matrix BigOperators OMA.S_arxiv_2610_01216

namespace MorleySmall

noncomputable def projection (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℝ :=
  1 - Matrix.of (fun _ _ => (Fintype.card ι : ℝ)⁻¹)

theorem projection_entry {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    projection ι i j = (if i = j then 1 else 0) - (Fintype.card ι : ℝ)⁻¹ := by
  simp [projection, Matrix.one_apply]

theorem projection_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℝ) (i : ι) :
    (projection ι *ᵥ u) i = u i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, u j := by
  rw [projection, Matrix.sub_mulVec, Matrix.one_mulVec]
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum]

theorem projection_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    projection ι *ᵥ (1 : ι → ℝ) = 0 := by
  ext i
  rw [projection_mulVec]
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  simp [nsmul_eq_mul, hc]

theorem projection_rank {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (projection ι).rank = Fintype.card ι - 1 := by
  have he : (projection ι).mulVecLin.ker = Submodule.span ℝ {(1 : ι → ℝ)} := by
    ext x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro hx
      refine ⟨(Fintype.card ι : ℝ)⁻¹ * ∑ i, x i, ?_⟩
      ext i
      have hh := congrFun hx i
      rw [projection_mulVec] at hh
      simpa using (sub_eq_zero.mp hh).symm
    · rintro ⟨a, rfl⟩
      rw [Matrix.mulVec_smul, projection_one, smul_zero]
  have h := (projection ι).mulVecLin.finrank_range_add_finrank_ker
  rw [he, finrank_span_singleton one_ne_zero, Module.finrank_fintype_fun_eq_card] at h
  change (projection ι).rank + 1 = Fintype.card ι at h
  omega

theorem projection_psd {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (projection ι).PosSemidef := by
  let J : Matrix ι ι ℝ := Matrix.of (fun _ _ => (Fintype.card ι : ℝ)⁻¹)
  have hJ : J*J=J := by
    ext i j
    rw [Matrix.mul_apply]
    simp [J, nsmul_eq_mul, show (Fintype.card ι : ℝ) ≠ 0 by positivity]
  have hid : projection ι * projection ι = projection ι := by
    change (1-J)*(1-J)=1-J
    simp [sub_mul, mul_sub, hJ]
  have hs : (projection ι).conjTranspose = projection ι := by
    ext i j
    simp [Matrix.conjTranspose_apply, projection_entry, eq_comm]
  simpa only [hs, hid] using Matrix.posSemidef_conjTranspose_mul_self (projection ι)

theorem gram_rank {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {U : Matrix ι ι ℝ} (hu : IsUnit U) {l : ℝ} (hl : 0 < l) :
    let H := l • (U.conjTranspose * projection ι * U)
    H.PosSemidef ∧ H.rank = Fintype.card ι - 1 := by
  dsimp only
  have hdet : U.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hdett : U.conjTranspose.det ≠ 0 := by simpa [Matrix.det_conjTranspose] using hdet
  refine ⟨((projection_psd (ι := ι)).conjTranspose_mul_mul_same U).smul hl.le, ?_⟩
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hl.ne'),
    Matrix.rank_mul_eq_left_of_det_ne_zero U _ hdet,
    Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hdett, projection_rank]

noncomputable def weighted (ι : Type*) [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (d : ι → ℝ) : Matrix ι ι ℝ :=
  (4 : ℝ) • ((K * diagonal d) * projection ι * (diagonal d * K))

theorem weighted_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (d : ι → ℝ) (i j : ι) :
    weighted ι K d i j =
      4 * ((∑ k, K i k * d k ^ 2 * K k j) -
        (∑ k, K i k * d k) * (∑ k, d k * K k j) / (Fintype.card ι : ℝ)) := by
  unfold weighted projection
  rw [mul_sub, sub_mul, mul_one, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
  congr 1
  apply congrArg₂ Sub.sub
  · rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, pow_two]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · let q := (Fintype.card ι : ℝ)⁻¹
    let J : Matrix ι ι ℝ := Matrix.of (fun _ _ => q)
    change ((K * diagonal d * J) * (diagonal d * K)) i j =
        ((∑ k, K i k * d k) * (∑ k, d k * K k j)) / (Fintype.card ι : ℝ)
    have h (k : ι) : (K * diagonal d * J) i k = (∑ a, K i a * d a) * q := by
      rw [Matrix.mul_apply, Finset.sum_mul]
      simp only [Matrix.mul_diagonal, J, Matrix.of_apply]
    rw [Matrix.mul_apply]
    simp only [h, Matrix.diagonal_mul, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, div_eq_mul_inv]
    ring

theorem weighted_symmetric {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (d : ι → ℝ) (h : ∀ i j, K i j = K j i) (i j : ι) :
    weighted ι K d i j = weighted ι K d j i := by
  rw [weighted_entry, weighted_entry]
  have H : (∑ k, K i k*d k^2*K k j) = ∑ k, K j k*d k^2*K k i := by
    apply Finset.sum_congr rfl
    intro k _
    rw [h k j, h k i]
    ring
  have H' (a : ι) : (∑ k, d k * K k a) = ∑ k, K a k * d k := by
    apply Finset.sum_congr rfl
    intro k _
    rw [h k a, mul_comm]
  rw [H, H' j, H' i]
  ring

theorem assemble_weighted {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (e : Fin (n+1) ≃ ι) (K : Matrix ι ι ℝ) (d S : ι → ℝ)
    (hsym : ∀ i j, K i j = K j i) (hdiag : ∀ i, K i i = 1)
    (hrange : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (hinv : IsUnit K) (hd : ∀ i, 0 < d i) (hS : ∀ i, 0 < S i)
    (hgram : ∀ i j, weighted ι K d i j = (3*K i j - K i j ^ 3)/2)
    (hker : weighted ι K d *ᵥ S = 0)
    (hsep : ∀ i j, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ K i k ≠ K j k) :
    ∃ T : ShapeMatrix n, HasRegularMorley T ∧ NoReflection T := by
  let H := weighted ι K d
  let U := diagonal d * K
  have hU : IsUnit U := by
    apply IsUnit.mul _ hinv
    rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
    exact fun i => isUnit_iff_ne_zero.mpr (hd i).ne'
  have hH : H = (4 : ℝ) • (U.conjTranspose * projection ι * U) := by
    have hs : K.conjTranspose = K := by ext i j; exact hsym j i
    have hds : (diagonal d).conjTranspose = diagonal d := by simp
    rw [show U = diagonal d * K by rfl, Matrix.conjTranspose_mul, hs, hds]
    rfl
  obtain ⟨hpsd, hrank⟩ := gram_rank hU (by norm_num : (0 : ℝ) < 4)
  rw [← hH] at hpsd hrank
  let T : ShapeMatrix n := K.submatrix e e
  have hg : normalGram T = H.submatrix e e := by
    ext i j
    exact (hgram (e i) (e j)).symm
  have hcard : n+1 = Fintype.card ι := by simpa using Fintype.card_congr e
  refine ⟨T, ?_, ?_⟩
  · unfold HasRegularMorley
    rw [hg]
    refine ⟨fun i j => hsym _ _, fun i => hdiag _, fun i j hij => hrange _ _ (e.injective.ne hij),
      (Matrix.posSemidef_submatrix_equiv e).mpr hpsd, ?_, ?_, ?_⟩
    · rw [Matrix.rank_submatrix, hrank, ← hcard]
      omega
    · refine ⟨S ∘ e, fun i => hS _, ?_⟩
      rw [Matrix.submatrix_mulVec_equiv]
      have hSe : (S ∘ e) ∘ e.symm = S := by ext x; simp
      rw [hSe, show H *ᵥ S = 0 from hker]
      rfl
    · refine ⟨d ∘ e, fun i => hd _, ?_⟩
      have hm : centeredWeight (d ∘ e) =
          (diagonal d * projection ι * diagonal d).submatrix e e := by
        have hc : ((n : ℝ) + 1) = (Fintype.card ι : ℝ) := by exact_mod_cast hcard
        ext i j
        simp only [centeredWeight, Function.comp_apply, Matrix.submatrix_apply, Matrix.mul_diagonal,
          Matrix.diagonal_mul, projection_entry]
        rw [hc]
        by_cases he : i = j
        · subst j
          simp
          ring
        · simp [he, e.injective.ne he]
          ring
      rw [hm]
      change H.submatrix e e =
        (4 : ℝ) • ((K.submatrix e e) * (diagonal d * projection ι * diagonal d).submatrix e e *
          (K.submatrix e e))
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
      have hdw : H = (4 : ℝ) • (K * (diagonal d * projection ι * diagonal d) * K) := by
        unfold H weighted
        simp only [mul_assoc]
      rw [hdw]
      rfl
  · intro i j hij
    obtain ⟨k, hki, hkj, hk⟩ := hsep (e i) (e j) (e.injective.ne hij)
    exact ⟨e.symm k, fun h => hki (by simpa using congrArg e h), fun h => hkj (by simpa using congrArg e h), by simpa [T] using hk⟩

end MorleySmall


open Matrix BigOperators OMA.S_arxiv_2610_01216 MorleyCert

namespace MorleySmall

open scoped Matrix

theorem weighted_kills {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (K : Matrix ι ι ℝ) (d S : ι → ℝ) (c : ℝ)
    (h : (diagonal d * K) *ᵥ S = fun _ => c) :
    weighted ι K d *ᵥ S = 0 := by
  have he : (fun _ : ι => c) = c • (1 : ι → ℝ) := by ext i; simp
  rw [weighted, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h, he,
    Matrix.mulVec_smul, projection_one, smul_zero, Matrix.mulVec_zero, smul_zero]

theorem bounds_at {q r : ℚ} {u : ℝ} (h : |u - q| ≤ r) :
    ((q-r : ℚ) : ℝ) ≤ u ∧ u ≤ ((q+r : ℚ) : ℝ) := by
  rcases abs_le.mp h with ⟨hl,hh⟩
  push_cast
  constructor <;> linarith

theorem lower_at {q r l : ℚ} {u : ℝ} (h : |u - q| ≤ r) (hl : l < q-r) : (l : ℝ) < u :=
  (Rat.cast_lt (K := ℝ)).mpr hl |>.trans_le (bounds_at h).1

theorem upper_at {q r l : ℚ} {u : ℝ} (h : |u - q| ≤ r) (hl : q+r < l) : u < (l : ℝ) :=
  (bounds_at h).2.trans_lt ((Rat.cast_lt (K := ℝ)).mpr hl)

def phiPoly {ι : Type*} (a : MorleyCert.Poly ι) : MorleyCert.Poly ι :=
  MorleyCert.Poly.const (1/2) * (3*a - a*a*a)

@[simp] theorem eval_phiPoly {ι : Type*} (x : ι → ℝ) (a : MorleyCert.Poly ι) :
    MorleyCert.Poly.eval x (phiPoly a) = (3*MorleyCert.Poly.eval x a - MorleyCert.Poly.eval x a ^ 3) / 2 := by
  simp [phiPoly]
  ring

section Circulant

variable {p : ℕ} [NeZero p]

abbrev CircVars (p : ℕ) := Fin (p/2+1)

def short (z : ZMod p) : CircVars p := ⟨min z.val (p-z.val), by omega⟩

theorem short_neg (z : ZMod p) : short (-z) = short z := by
  by_cases h : z = 0
  · simp [h]
  let : NeZero z := ⟨h⟩
  apply Fin.ext
  change min (-z).val (p-(-z).val) = min z.val (p-z.val)
  rw [ZMod.val_neg_of_ne_zero z, Nat.sub_sub_self (ZMod.val_lt z).le, min_comm]

theorem short_nat (i : CircVars p) : short ((i.val : ℕ) : ZMod p) = i := by
  have h := i.isLt
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  apply Fin.ext
  change min (↑i.val : ZMod p).val (p-(↑i.val : ZMod p).val) = i.val
  rw [ZMod.val_natCast_of_lt (by omega), min_eq_left (by omega)]

theorem zmod_eq_short (z : ZMod p) :
    z = ((short z).val : ZMod p) ∨ z = -((short z).val : ZMod p) := by
  by_cases h : z.val ≤ p-z.val
  · left
    simpa only [short, min_eq_left h] using (ZMod.natCast_zmod_val z).symm
  · right
    have hh : p-z.val ≤ z.val := by omega
    have hz : z ≠ 0 := by
      intro he
      simp [he] at h
    let : NeZero z := ⟨hz⟩
    have h' : ((p-z.val : ℕ) : ZMod p) = -z := by
      rw [← ZMod.val_neg_of_ne_zero z, ZMod.natCast_zmod_val]
    change z = -((min z.val (p-z.val) : ℕ) : ZMod p)
    rw [min_eq_right hh, h', neg_neg]

def circTerm (z : ZMod p) : MorleyCert.Poly (Option (CircVars p)) :=
  if z = 0 then 1 else MorleyCert.Poly.var (some (short z))

theorem circTerm_neg (z : ZMod p) : circTerm (-z) = circTerm z := by
  simp [circTerm, short_neg]

def circEq (p : ℕ) [NeZero p] (i : CircVars p) : MorleyCert.Poly (Option (CircVars p)) :=
  let circ := fun j : Fin p => circTerm (ZMod.finEquiv p j)
  let σ := MorleyCert.Poly.sum circ
  let s := MorleyCert.Poly.sum fun j : Fin p =>
    circ j * circTerm (ZMod.finEquiv p j - (i.val : ZMod p))
  4 * MorleyCert.Poly.var (some 0) * (s - MorleyCert.Poly.const ((p : ℚ)⁻¹) * σ * σ) -
    phiPoly (circTerm (i.val : ZMod p))

def circCenter (c : CircVars p → ℚ) (z : ZMod p) : ℚ :=
  if z=0 then 1 else c (short z)

def CircGood (p : ℕ) [NeZero p] (d : Newton (p/2+1)) : Prop :=
  0 < d.center 0 - d.radius ∧
  (∀ k : CircVars p, k ≠ 0 → 1 < d.center k - d.radius ∧ d.center k + d.radius < 2) ∧
  (∀ s : Fin p, ZMod.finEquiv p s ≠ 0 →
    ∃ r : Fin p, let w := ZMod.finEquiv p r
      let t := ZMod.finEquiv p s
      w ≠ 0 ∧ w ≠ t ∧ 2*d.radius < |circCenter d.center w - circCenter d.center (w-t)|) ∧
  ∀ k : Fin p, (ZMod.finEquiv p k) ≠ 0 →
    let z := ZMod.finEquiv p k
    4*d.radius < 2*circCenter d.center z - circCenter d.center (z-1) - circCenter d.center (z+1)

instance (d : Newton (p/2+1)) :
    Decidable (CircGood p d) := by unfold CircGood; infer_instance

set_option maxHeartbeats 800000 in
theorem circ_unit_discrete (f : ZMod p → ℝ) (hpos : ∀ z, 0 < f z)
    (hs : ∀ z, z ≠ 0 → 0 < 2*f z - f (z-1) - f (z+1)) :
    IsUnit (Matrix.circulant f) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v huv
  let w := u-v
  have hw : Matrix.circulant f *ᵥ w = 0 := by rw [show w=u-v by rfl,Matrix.mulVec_sub,huv,sub_self]
  let g (z : ZMod p) : ℝ := 2*f z - f (z-1) - f (z+1)
  have fx (i j : ZMod p) : g (i-j) = 2*f (i-j)-f (i-1-j)-f (i+1-j) := by
    unfold g
    rw [show i-j-1=i-1-j by abel,show i-j+1=i+1-j by abel]
  let S := ∑ z, f z
  have row (i : ZMod p) : (∑ j, f (i-j)) = S :=
    Equiv.sum_comp (Equiv.subLeft i) f
  have gz (i : ZMod p) : (∑ j, g (i-j)) = 0 := by
    simp_rw [fx,Finset.sum_sub_distrib,← Finset.mul_sum,row]
    ring
  have wzero (i : ZMod p) : (∑ j, f (i-j)*w j)=0 := congrFun hw i
  have wg (i : ZMod p) : (∑ j, g (i-j)*w j)=0 := by
    simp_rw [fx,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,wzero]
    ring
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p)) w (by simp)
  have hvz : (∑ j, g (i-j)*(w i-w j))=0 := by
    simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,gz,wg,zero_mul,sub_self]
  have term_nonnegative (j : ZMod p) (_ : j ∈ Finset.univ) : 0 ≤ g (i-j)*(w i-w j) := by
    by_cases hj : i=j
    · subst j; simp
    · exact mul_nonneg (hs _ (sub_ne_zero.mpr hj)).le (sub_nonneg.mpr (hi _ (Finset.mem_univ _)))
  have hwconst (j : ZMod p) : w j = w i := by
    by_cases hj : i=j
    · exact hj.symm ▸ rfl
    have h := (Finset.sum_eq_zero_iff_of_nonneg term_nonnegative).mp hvz j (Finset.mem_univ _)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (hs _ (sub_ne_zero.mpr hj)).ne')).symm
  have h := wzero i
  simp_rw [hwconst,← Finset.sum_mul,row] at h
  have hS : 0 < S := Finset.sum_pos (fun z _ => hpos z) Finset.univ_nonempty
  have hwi := (mul_eq_zero.mp h).resolve_left hS.ne'
  apply sub_eq_zero.mp
  funext j
  exact (hwconst j).trans hwi

theorem sum_fin_to_zmod (g : ZMod p → ℝ) :
    (∑ i : Fin p, g (ZMod.finEquiv p i)) = ∑ i : ZMod p, g i :=
  Equiv.sum_comp (ZMod.finEquiv p).toEquiv g

theorem circ_of_data {n : ℕ} {p : ℕ} [NeZero p] (hcard : n+1=p)
    (d : Newton (p/2+1))
    (hv : d.Valid (circEq p)) (hg : CircGood p d) :
    ∃ K : ShapeMatrix n, HasRegularMorley K ∧ NoReflection K := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hpd : (p : ℝ) ≠ 0 := by positivity
  have hs : |(d.param : ℝ) - d.param| ≤ d.delta := by
    simpa only [sub_self, abs_zero] using (show (0:ℝ) ≤ d.delta by exact_mod_cast hv.1)
  obtain ⟨x, hx0, hroot⟩ := d.have_root (circEq p) hv d.param hs
  have hx (a : CircVars p) : |x a - d.center a| ≤ d.radius := by simpa [Newton.target] using hx0 a
  rcases hg with ⟨hT, hinterval, hsep, hconvex⟩
  let f (z : ZMod p) := MorleyCert.Poly.eval (Newton.input d.param x) (circTerm z)
  have hf0 : f 0 = 1 := by simp [f,circTerm]
  have hfe (z : ZMod p) : f (-z) = f z := by unfold f; rw [circTerm_neg]
  have hf (z : ZMod p) (hz : z ≠ 0) : f z = x (short z) := by simp [f,circTerm,hz,Newton.input]
  let K : Matrix (ZMod p) (ZMod p) ℝ := Matrix.circulant f
  have heven (s t : ZMod p) : f (s-t) = f (t-s) := by rw [← hfe (t-s)]; congr 1; abel
  have hsym (s t : ZMod p) : K s t = K t s := heven s t
  have hd (s : ZMod p) : K s s = 1 := by simp [K, hf0]
  have hrange (s t : ZMod p) (hst : s ≠ t) : 1 < K s t ∧ K s t < 2 := by
    change 1 < f (s-t) ∧ f (s-t) < 2
    have hz : s-t ≠ 0 := sub_ne_zero.mpr hst
    have hh : short (s-t) ≠ 0 := by
      intro hh
      rcases zmod_eq_short (s-t) with he | he <;> simp [hh, hz] at he
    rw [hf _ hz]
    obtain ⟨lo, up⟩ := hinterval _ hh
    exact ⟨by simpa using lower_at (hx _) lo, by simpa using upper_at (hx _) up⟩
  have hfpos (z : ZMod p) : 0 < f z := by
    by_cases h : z=0
    · simp [h,hf0]
    · have hh := (hrange z 0 h).1
      exact (by simpa [K] using (show 0 < K z 0 by linarith))
  have hclose (z : ZMod p) : |f z - (circCenter d.center z : ℝ)| ≤ d.radius := by
    by_cases h : z=0
    · have hρ : (0:ℝ) ≤ d.radius := by exact_mod_cast hv.2.1
      simpa [circCenter,h,hf0] using hρ
    · simpa [circCenter,h,hf z h] using hx (short z)
  have hdiff (z : ZMod p) (hz : z≠0) : 0 < 2*f z-f (z-1)-f (z+1) := by
    let e := ZMod.finEquiv p
    have h : 4*d.radius < 2*circCenter d.center z - circCenter d.center (z-1) -
        circCenter d.center (z+1) := by simpa [e] using hconvex (e.symm z) (by simpa [e] using hz)
    have hh : (4:ℝ)*d.radius < 2*(circCenter d.center z : ℝ) - (circCenter d.center (z-1) : ℝ) -
        (circCenter d.center (z+1) : ℝ) := by exact_mod_cast h
    have hq := abs_le.mp (hclose z)
    have hq₁ := abs_le.mp (hclose (z-1))
    have hq₂ := abs_le.mp (hclose (z+1))
    linarith only [hq.1,hq₁.2,hq₂.2,hh]
  have hunit : IsUnit K := circ_unit_discrete f hfpos hdiff
  let T := x 0
  have hpT : 0 < T := by simpa [T] using lower_at (hx 0) hT
  let w : ZMod p → ℝ := fun _ => Real.sqrt T
  have hw (_ : ZMod p) : 0 < Real.sqrt T := Real.sqrt_pos.mpr hpT
  let σ := ∑ z, f z
  let corr (v : ZMod p) : ℝ := ∑ z, f z * f (z-v)
  have E (i : CircVars p) : 4*T*(corr (i.val : ZMod p) - σ^2/(p:ℝ)) =
      (3*f (i.val : ZMod p) - f (i.val : ZMod p)^3)/2 := by
    have hh := hroot i
    simp only [circEq, MorleyCert.Poly.eval_sub, MorleyCert.Poly.eval_mul, MorleyCert.Poly.eval_four, MorleyCert.Poly.eval_const, MorleyCert.Poly.eval_var,
      MorleyCert.Poly.eval_sum, eval_phiPoly, Newton.input] at hh
    change 4*T*((∑ k : Fin p, f (ZMod.finEquiv p k)*f (ZMod.finEquiv p k-i.val)) -
      ((↑((p:ℚ)⁻¹) : ℝ)*(∑ k : Fin p,f (ZMod.finEquiv p k)))*(∑ k : Fin p,f (ZMod.finEquiv p k))) -
      (3*f _ - f _ ^ 3)/2 = 0 at hh
    rw [sum_fin_to_zmod f, sum_fin_to_zmod (fun v => f v*f (v-i.val)), Rat.cast_inv, Rat.cast_natCast] at hh
    dsimp [corr, σ]
    linear_combination hh
  have ce (z : ZMod p) : corr (-z) = corr z := by
    unfold corr
    calc
      _ = ∑ v : ZMod p, f (-v) * f (-v-z) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [hfe v, show -v-z = -(v-(-z)) by abel, hfe]
      _ = _ := Equiv.sum_comp (Equiv.neg (ZMod p)) (fun v => f v*f (v-z))
  have E' (z : ZMod p) : 4*T*(corr z - σ^2/(p:ℝ)) = (3*f z - f z^3)/2 := by
    rcases zmod_eq_short z with h | h
    · nth_rw 1 2 3 [h]
      exact E _
    · nth_rw 1 2 3 [h]
      rw [ce, hfe]
      exact E _
  have rsum (s : ZMod p) : (∑ k, K s k) = σ := by
    simpa [K,σ,Matrix.circulant_apply, Equiv.subLeft_apply] using Equiv.sum_comp (Equiv.subLeft s) f
  have csum (s : ZMod p) : (∑ k, K k s) = σ := by
    simp_rw [hsym _ s]
    exact rsum _
  have prod (s t : ZMod p) : (∑ k, K s k * K k t) = corr (t-s) := by
    unfold corr
    calc
      _ = ∑ k : ZMod p, f (k-s)*f ((k-s)-(t-s)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [show k-s-(t-s) = k-t by abel]
        exact congrArg (fun a => a * f (k-t)) (heven s k)
      _ = _ := Equiv.sum_comp (Equiv.subRight s) (fun k => f k*f (k-(t-s)))
  have hg (s t : ZMod p) : weighted (ZMod p) K w s t = (3*K s t - K s t^3)/2 := by
    rw [weighted_entry]
    simp only [w, Real.sq_sqrt hpT.le]
    simp_rw [show ∀ k, K s k * T * K k t = T * (K s k * K k t) by intro; ring,
      mul_comm (Real.sqrt T) (K _ _)]
    rw [← Finset.mul_sum, prod, ← Finset.sum_mul, ← Finset.sum_mul, rsum, csum]
    simp only [ZMod.card]
    rw [show K s t = f (t-s) from heven s t, ← E']
    have he : σ*Real.sqrt T*(σ*Real.sqrt T) = T*σ^2 := by
      calc
        _ = (Real.sqrt T)^2*σ^2 := by ring
        _ = _ := by rw [Real.sq_sqrt hpT.le]
    rw [he]
    ring
  have hk0 : weighted (ZMod p) K w *ᵥ 1 = 0 := by
    apply weighted_kills _ _ _ (Real.sqrt T * σ)
    rw [← Matrix.mulVec_mulVec]
    ext z
    rw [Matrix.mulVec_diagonal]
    change Real.sqrt T * (∑ k, K z k * 1) = _
    simp [rsum]
  refine assemble_weighted ((finCongr hcard).trans (ZMod.finEquiv p).toEquiv) K w 1
    hsym hd hrange hunit hw (fun _ => by simp) hg hk0 ?_
  intro i j hij
  let e := ZMod.finEquiv p
  let s := j-i
  obtain ⟨r, hr0, hrs, hgap⟩ := hsep (e.symm s) (by simpa [e,s] using sub_ne_zero.mpr hij.symm)
  rw [show ZMod.finEquiv p ((ZMod.finEquiv p).symm s) = s from
    (ZMod.finEquiv p).apply_symm_apply s] at hrs hgap
  let t := e r
  refine ⟨t+i, by simpa [t] using hr0, ?_, ?_⟩
  · intro he
    apply hrs
    change t = j-i
    rw [← he, add_sub_cancel_right]
  · rw [show K i (t+i) = f t by rw [hsym]; change f (t+i-i) = f t; rw [add_sub_cancel_right],
        show K j (t+i) = f (t-s) by rw [hsym]; change f (t+i-j) = f (t-s); congr 1; dsimp [s]; abel]
    intro he
    have h₁ := hclose t
    have h₂ := hclose (t-s)
    rw [← he] at h₂
    have h₃ : |(circCenter d.center t : ℝ) - circCenter d.center (t-s)| ≤ 2*d.radius := by
      rw [show (circCenter d.center t : ℝ) - circCenter d.center (t-s) =
        -(f t - circCenter d.center t) + (f t - circCenter d.center (t-s)) by ring]
      exact (abs_add_le ..).trans (by rw [abs_neg,two_mul]; exact add_le_add h₁ h₂)
    exact (not_lt_of_ge h₃) (by exact_mod_cast hgap)

end Circulant
end MorleySmall
namespace MorleySmall

abbrev Eight := Fin 8
abbrev Sat := Fin 20

def eightSlot (i j : Eight) : Sat :=
  (![![0,0,4,5,6,7,8,9],![0,0,5,4,7,6,9,8],![4,5,0,1,10,11,12,13],![5,4,1,0,11,10,13,12],![6,7,10,11,0,2,14,15],![7,6,11,10,2,0,15,14],![8,9,12,13,14,15,0,3],![9,8,13,12,15,14,3,0]] : Eight → Eight → Sat) i j

def eightWeight (i : Eight) : Sat :=
  ⟨16+i.val/2, by have := i.isLt; omega⟩

def eightPair (i : Sat) : Eight × Eight :=
  (![(0,1),(2,3),(4,5),(6,7),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(2,4),(2,5),(2,6),(2,7),(4,6),(4,7),(0,0),(2,2),(4,4),(6,6)] : Sat → Eight × Eight) i

def swapVertex (i : Eight) : Eight := ![1,0,3,2,5,4,7,6] i

theorem swapVertex_inv : Function.Involutive swapVertex := by
  unfold Function.Involutive
  decide +kernel

def swapEquiv : Eight ≃ Eight := swapVertex_inv.toPerm swapVertex

theorem eight_coverage :
    ∀ i j : Eight, ∃ k : Sat,
      eightPair k = (i,j) ∨ eightPair k = (j,i) ∨
      eightPair k = (swapVertex i,swapVertex j) ∨ eightPair k = (swapVertex j,swapVertex i) :=
  by decide +kernel

theorem eightSlot_sym : ∀ i j : Eight, eightSlot i j = eightSlot j i := by decide +kernel
theorem eightSlot_swap : ∀ i j : Eight,
    eightSlot (swapVertex i) (swapVertex j) = eightSlot i j := by decide +kernel
theorem eightWeight_swap : ∀ i : Eight, eightWeight (swapVertex i) = eightWeight i :=
  by decide +kernel

def eightK (i j : Eight) : MorleyCert.Poly (Option Sat) :=
  if i = j then 1 else MorleyCert.Poly.var (some (eightSlot i j))

theorem eightK_sym (i j : Eight) : eightK i j = eightK j i := by
  by_cases h : i = j
  · subst j; rfl
  · simp [eightK, h, Ne.symm h, eightSlot_sym i j]

def eightD (i : Eight) : MorleyCert.Poly (Option Sat) := MorleyCert.Poly.var (some (eightWeight i))

def eightEq (i : Sat) : MorleyCert.Poly (Option Sat) :=
  let a := (eightPair i).1
  let b := (eightPair i).2
  let h (i : Eight) := MorleyCert.Poly.sum fun j => eightK i j * eightD j
  4 * MorleyCert.Poly.sum (fun k => eightK a k * eightD k * eightD k * eightK b k) -
    MorleyCert.Poly.const (4/8) * h a * h b - phiPoly (eightK a b)

def eightLeft (d : Newton 20) (i j : Eight) : Ball :=
  MorleyCert.Poly.encl (d.box d.radius) (eightD i * eightK i j)

def eightPre (d : Newton 20) (b : Matrix Eight Eight ℚ) (i j : Eight) : Ball :=
  Ball.sum fun k => (Ball.point (b i k)).mul (eightLeft d k j)

def EightGood (d : Newton 20) (b : Matrix Eight Eight ℚ) (S : Eight → ℚ) : Prop :=
  (∀ i j : Eight, i ≠ j → 1 < d.center (eightSlot i j) - d.radius ∧
    d.center (eightSlot i j) + d.radius < 2) ∧
  (∀ i : Eight, 0 < d.center (eightWeight i) - d.radius) ∧
  (∀ i j : Eight, i ≠ j → ∃ k : Eight, k ≠ i ∧ k ≠ j ∧
    2*d.radius < |d.center (eightSlot i k) - d.center (eightSlot j k)|) ∧
  (∀ i, (List.ofFn fun j =>
    ((Ball.point (if i=j then 1 else 0)).add (eightPre d b i j).neg).bound).sum ≤ 1/2) ∧
  (∀ i, 1/1000 < S i ∧
    ((Ball.sum fun j => (Ball.point (b i j)).add ((Ball.point (S j)).mul (eightPre d b i j)).neg)).bound ≤ 1/2000)

instance (d : Newton 20) (b : Matrix Eight Eight ℚ) (S : Eight → ℚ) :
    Decidable (EightGood d b S) := by unfold EightGood; infer_instance

set_option maxHeartbeats 2000000 in
theorem eight_of_data (d : Newton 20) (b : Matrix Eight Eight ℚ) (S₀ : Eight → ℚ)
    (hvalid : d.Valid eightEq) (hgood : EightGood d b S₀) :
    ∃ K : ShapeMatrix 7, HasRegularMorley K ∧ NoReflection K := by
  have hs : |(d.param : ℝ)-d.param| ≤ d.delta := by
    simpa using (show (0:ℝ) ≤ d.delta by exact_mod_cast hvalid.1)
  obtain ⟨x,hx,he⟩ := d.have_root eightEq hvalid d.param hs
  rcases hgood with ⟨hentries,hweight,hsep,hclose,hresid⟩
  have hx' (i : Sat) : |x i-d.center i| ≤ d.radius := by simpa [Newton.target] using hx i
  let eval := MorleyCert.Poly.eval (Newton.input d.param x)
  let K : Matrix Eight Eight ℝ := fun i j => eval (eightK i j)
  let w : Eight → ℝ := fun i => x (eightWeight i)
  have hsym (i j : Eight) : K i j = K j i := congrArg eval (eightK_sym i j)
  have hdiag (i : Eight) : K i i = 1 := by simp [K,eval,eightK]
  have hK (i j : Eight) (hn : i ≠ j) : K i j = x (eightSlot i j) := by
    simp [K,eval,eightK,hn,Newton.input]
  have hrange (i j : Eight) (hn : i ≠ j) : 1 < K i j ∧ K i j < 2 := by
    rw [hK i j hn]
    obtain ⟨lo,hi⟩ := hentries i j hn
    exact ⟨by simpa using lower_at (hx' _) lo, by simpa using upper_at (hx' _) hi⟩
  have hw (i : Eight) : 0 < w i := by simpa [w] using lower_at (hx' _) (hweight i)
  let U := diagonal w * K
  let B : Matrix Eight Eight ℝ := fun i j => b i j
  let V := B * U
  have hP (i j : Eight) : (eightPre d b i j).has (V i j) := by
    rw [show V i j = ∑ k, (b i k : ℝ) * (w k * K k j) by rw [show V = B*U by rfl,Matrix.mul_apply]; simp only [U,Matrix.diagonal_mul,B]]
    apply Ball.has_sum
    intro k
    apply Ball.has_mul (Ball.point_has _)
    have h := MorleyCert.Poly.encl_correct (d.box d.radius) _ (d.box_correct hs hx) (eightD k * eightK k j)
    simpa [eightLeft,eightD,Newton.input,K,eval,w] using h
  have hnorm (i : Eight) : ∑ j, |(1-V) i j| ≤ 1/2 := by
    calc
      _ ≤ ∑ j, (((Ball.point (if i=j then 1 else 0)).add (eightPre d b i j).neg).bound : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        apply Ball.le_bound
        rw [Matrix.sub_apply, Matrix.one_apply, sub_eq_add_neg]
        apply Ball.has_add
        · by_cases h : i=j <;> simp [h, Ball.has, Ball.point]
        · exact Ball.has_neg (hP _ _)
      _ ≤ _ := by
        have h := hclose i
        rw [List.sum_ofFn] at h
        simpa only [Rat.cast_sum,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
          (Rat.cast_le (K := ℝ)).mpr h
  have hVU : IsUnit V := unit_of_row_bound V hnorm
  have hB : IsUnit B := isUnit_of_mul_isUnit_left hVU
  have hU : IsUnit U := isUnit_of_mul_isUnit_right hVU
  have hUnit : IsUnit K := isUnit_of_mul_isUnit_right hU
  let c : Eight → ℝ := fun i => S₀ i
  let g (y : Eight → ℝ) := y + B *ᵥ 1 - V *ᵥ y
  have hG (y : Eight → ℝ) : g y = (1-V) *ᵥ y + B *ᵥ 1 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    unfold g
    abel
  have hlip y z (_ : dist y c ≤ 1/1000) (_ : dist z c ≤ 1/1000) :
      dist (g y) (g z) ≤ (1/2)*dist y z := by
    rw [dist_eq_norm, dist_eq_norm, hG, hG, add_sub_add_right_eq_sub, ← Matrix.mulVec_sub]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    rw [Real.norm_eq_abs]
    exact (row_mulVec_bound _ _ _).trans (mul_le_mul_of_nonneg_right (hnorm i) (norm_nonneg _))
  have hei : dist (g c) c ≤ (1/1000 : ℝ)/2 := by
    refine (dist_pi_le_iff (by norm_num)).2 fun i => ?_
    rw [Real.dist_eq]
    have heq : g c i - c i = ∑ j, ((b i j : ℝ) - (S₀ j : ℝ) * V i j) := by
      simp only [g,Pi.sub_apply,Pi.add_apply,Matrix.mulVec,dotProduct,Pi.one_apply,mul_one,B,c]
      rw [Finset.sum_sub_distrib]
      simp only [mul_comm (S₀ _ : ℝ)]
      ring
    rw [heq]
    have h₁ : ((Ball.sum fun j => (Ball.point (b i j)).add
        ((Ball.point (S₀ j)).mul (eightPre d b i j)).neg)).has
        (∑ j, ((b i j : ℝ) - (S₀ j : ℝ) * V i j)) := by
      apply Ball.has_sum
      intro j
      exact Ball.has_add (Ball.point_has _) (Ball.has_neg (Ball.has_mul (Ball.point_has _) (hP i j)))
    refine (Ball.le_bound h₁).trans ?_
    have hh := (Rat.cast_le (K := ℝ)).mpr (hresid i).2
    norm_num at hh ⊢
    exact hh
  obtain ⟨S,hS,hfix⟩ := root_of_contraction g c (by norm_num) hei hlip
  have hSpos (i : Eight) : 0 < S i := by
    rw [dist_pi_le_iff (by norm_num)] at hS
    have hi := hS i
    rw [Real.dist_eq] at hi
    have h := abs_le.mp hi
    have hh : (1/1000 : ℝ) < S₀ i := by simpa using (Rat.cast_lt (K := ℝ)).mpr (hresid i).1
    dsimp [c] at h
    linarith only [h.1,hh]
  have hUS : U *ᵥ S = 1 := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr hB
    have hh : V *ᵥ S = B *ᵥ 1 := by
      have he : S + B *ᵥ 1 - V *ᵥ S = S := hfix
      have hh : S+(B *ᵥ 1 - V *ᵥ S) = S+0 := by rw [← add_sub_assoc,he,add_zero]
      exact (sub_eq_zero.mp (add_left_cancel hh)).symm
    rw [Matrix.mulVec_mulVec]
    exact hh
  have hker : weighted Eight K w *ᵥ S = 0 :=
    weighted_kills K w S 1 hUS
  let W := weighted Eight K w
  have hcert (i j : Eight) (u : Sat) (hu : eightPair u = (i,j)) :
      W i j = (3*K i j-K i j^3)/2 := by
    have H := he u
    simp only [eightEq,hu,MorleyCert.Poly.eval_sub,MorleyCert.Poly.eval_mul,
      MorleyCert.Poly.eval_sum,MorleyCert.Poly.eval_const,MorleyCert.Poly.eval_four,eval_phiPoly,
      eightD,Newton.input,MorleyCert.Poly.eval_var] at H
    change 4*(∑ k, K i k*w k*w k*K j k) - (↑(4/8 : ℚ):ℝ)*(∑ k,K i k*w k)*(∑ k,K j k*w k) -
      (3*K i j-K i j^3)/2 = 0 at H
    norm_num at H
    rw [show W i j = weighted Eight K w i j by rfl, weighted_entry]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    have hc (k : Eight) : K k j = K j k := hsym k j
    have hw' : (∑ k, w k * K k j) = ∑ k, K j k*w k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hc k,mul_comm]
    rw [hw']
    have hw'' : (∑ k, K i k*w k^2*K k j) = ∑ k, K i k*w k^2*K j k := by
      exact Finset.sum_congr rfl (fun k _ => by rw [hc k])
    rw [hw'']
    have heq : (∑ k, K i k*w k^2*K j k) = ∑ k, K i k*w k*w k*K j k := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [heq]
    linear_combination H
  have hKswap (i j : Eight) : K (swapVertex i) (swapVertex j) = K i j := by
    by_cases h : i = j
    · subst j; simp [hdiag]
    · have hn : swapVertex i ≠ swapVertex j := fun he => h (swapVertex_inv.injective he)
      rw [hK _ _ hn, hK _ _ h, eightSlot_swap]
  have hwswap (i : Eight) : w (swapVertex i) = w i := by simp [w, eightWeight_swap]
  have hWswap (i j : Eight) : W (swapVertex i) (swapVertex j) = W i j := by
    simp only [W, weighted_entry]
    have h₁ : (∑ k, K (swapVertex i) k * w k ^ 2 * K k (swapVertex j)) =
        ∑ k, K i k * w k ^ 2 * K k j := by
      rw [← Equiv.sum_comp swapEquiv (fun k => K (swapVertex i) k * w k ^ 2 * K k (swapVertex j))]
      simp only [show ∀ k, swapEquiv k = swapVertex k from fun _ => rfl, hKswap, hwswap]
    have h₂ : (∑ k, K (swapVertex i) k * w k) = ∑ k, K i k * w k := by
      rw [← Equiv.sum_comp swapEquiv (fun k => K (swapVertex i) k * w k)]
      simp only [show ∀ k, swapEquiv k = swapVertex k from fun _ => rfl, hKswap, hwswap]
    have h₃ : (∑ k, w k * K k (swapVertex j)) = ∑ k, w k * K k j := by
      rw [← Equiv.sum_comp swapEquiv (fun k => w k * K k (swapVertex j))]
      simp only [show ∀ k, swapEquiv k = swapVertex k from fun _ => rfl, hKswap, hwswap]
    rw [h₁,h₂,h₃]
  have Wsym (i j : Eight) : W i j = W j i := weighted_symmetric K w hsym i j
  have hgram (i j : Eight) : W i j = (3*K i j - K i j^3)/2 := by
    obtain ⟨u, hu | hu | hu | hu⟩ := eight_coverage i j
    · exact hcert _ _ u hu
    · rw [Wsym i j, hsym i j]
      exact hcert _ _ u hu
    · rw [← hWswap i j, ← hKswap i j]
      exact hcert _ _ u hu
    · rw [Wsym i j, hsym i j, ← hWswap j i, ← hKswap j i]
      exact hcert _ _ u hu
  refine assemble_weighted (Equiv.refl Eight) K w S hsym hdiag hrange hUnit hw hSpos hgram hker ?_
  intro i j h
  obtain ⟨k,hi,hj,hdif⟩ := hsep i j h
  refine ⟨k,hi,hj,?_⟩
  rw [hK _ _ hi.symm,hK _ _ hj.symm]
  intro heq
  have hxi := hx' (eightSlot i k)
  have hxj := hx' (eightSlot j k)
  rw [← heq] at hxj
  have h : |(d.center (eightSlot i k) : ℝ) - d.center (eightSlot j k)| ≤ 2*d.radius := by
    rw [show (d.center (eightSlot i k) : ℝ) - d.center (eightSlot j k) =
      -(x (eightSlot i k)-d.center (eightSlot i k)) + (x (eightSlot i k)-d.center (eightSlot j k)) by ring]
    exact (abs_add_le ..).trans (by rw [abs_neg,two_mul]; exact add_le_add hxi hxj)
  exact (not_lt_of_ge h) (by exact_mod_cast hdif)

end MorleySmall

namespace NeonMorley

/-! ### Part 1: Shared Matrix Criterion and Circulant Fourier Bridge -/

noncomputable def phi (z : ℝ) : ℝ := (3 * z - z ^ 3) / 2

lemma phi_taylor (a x : ℝ) :
    phi (a + x) = phi a + ((3 - 3 * a ^ 2) / 2) * x + (-3 * a / 2) * x ^ 2 + (-1 / 2) * x ^ 3 := by
  unfold phi; ring

lemma one_sub_phi (y : ℝ) :
    1 - phi y = (1 - y) ^ 2 * (y + 2) / 2 := by
  unfold phi; ring

/-- The centering projection P = I - (1/(n+1)) J on Fin (n+1). -/
noncomputable def centerProj (n : ℕ) : ShapeMatrix n :=
  fun i j => (if i = j then (1 : ℝ) else 0) - 1 / (n + 1 : ℝ)

lemma centeredWeight_eq_diag_mul_proj {n : ℕ} (d : Fin (n + 1) → ℝ) :
    centeredWeight d = diagonal d * centerProj n * diagonal d := by
  ext i j
  simp [centeredWeight, centerProj, Matrix.mul_apply, Matrix.diagonal_apply]
  split_ifs with h
  · subst h; ring
  · ring

lemma centerProj_mulVec_one (n : ℕ) :
    (centerProj n).mulVec (fun _ => 1) = 0 := by
  ext i
  have hm : (n + 1 : ℝ) ≠ 0 := by positivity
  simp only [Matrix.mulVec, dotProduct, centerProj, Pi.zero_apply, mul_one,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  field_simp [hm]
  ring

lemma centerProj_eq (n : ℕ) :
    centerProj n = MorleySmall.projection (Fin (n + 1)) := by
  ext i j
  rw [MorleySmall.projection_entry]
  simp [centerProj, one_div]

lemma gram_psd_rank {n : ℕ} {K H : ShapeMatrix n} {d : Fin (n + 1) → ℝ}
    (hsym : ∀ i j, K i j = K j i) (hd : ∀ i, 0 < d i)
    (hinj : ∀ v : Fin (n + 1) → ℝ, K.mulVec v = 0 → v = 0)
    (hH : H = (4 : ℝ) • (K * centeredWeight d * K)) :
    H.PosSemidef ∧ H.rank = n := by
  have hK : IsUnit K := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro he
    obtain ⟨v, hv, hvK⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
    exact hv (hinj _ hvK)
  have hd' : IsUnit (diagonal d) := by
    rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
    exact fun i => isUnit_iff_ne_zero.mpr (hd i).ne'
  have hKC : K.conjTranspose = K := by ext i j; exact hsym j i
  have hdc : (diagonal d).conjTranspose = diagonal d := by simp
  have hEq : H = (4 : ℝ) • ((diagonal d * K).conjTranspose *
      MorleySmall.projection (Fin (n+1)) * (diagonal d * K)) := by
    rw [hH, centeredWeight_eq_diag_mul_proj, centerProj_eq, Matrix.conjTranspose_mul, hKC, hdc]
    simp only [Matrix.mul_assoc]
  obtain ⟨hp, hr⟩ := MorleySmall.gram_rank (hd'.mul hK) (by norm_num : (0 : ℝ) < 4)
  rw [hEq]
  exact ⟨hp, by simpa using hr⟩

lemma gram_mulVec_one_eq_zero {n : ℕ} {K H : ShapeMatrix n} {c d0 : ℝ}
    (hK1 : K.mulVec (fun _ => 1) = fun _ => c)
    (hH : H = (4 : ℝ) • (K * centeredWeight (fun _ => d0) * K)) :
    H.mulVec (fun _ => 1) = 0 := by
  rw [hH, centeredWeight_eq_diag_mul_proj, Matrix.smul_mulVec]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hK1]
  have h1 : (diagonal (fun _ : Fin (n + 1) => d0)).mulVec (fun _ => c) =
      (d0 * c) • (fun _ => 1) := by
    ext i; simp [Matrix.mulVec_diagonal]
  rw [h1, Matrix.mulVec_smul, centerProj_mulVec_one, smul_zero,
    Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero]

def conv {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) (k : ZMod m) : ℝ :=
  ∑ r : ZMod m, u r * v (k - r)

lemma conv_even {m : ℕ} [NeZero m] {u v : ZMod m → ℝ}
    (hu : ∀ k, u (-k) = u k) (hv : ∀ k, v (-k) = v k) :
    ∀ k, conv u v (-k) = conv u v k := by
  intro k
  unfold conv
  rw [← Equiv.sum_comp (Equiv.neg (ZMod m))]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  simp only [Equiv.neg_apply, hu r]
  have hsub : -k - -r = -(k - r) := by ring
  rw [hsub, hv (k - r)]

noncomputable def zmodChar (m : ℕ) (k j : ZMod m) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((k.val * j.val : ℕ) : ℂ) / (m : ℂ))

lemma zmodChar_eq_exp_mul (m : ℕ) [NeZero m] (k j : ZMod m) :
    zmodChar m k j = Complex.exp (2 * Real.pi * Complex.I * ((k * j).val : ℂ) / (m : ℂ)) := by
  unfold zmodChar
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [ZMod.val_mul]
  have hdiv : (k.val * j.val : ℕ) = (k.val * j.val) % m + m * ((k.val * j.val) / m) :=
    (Nat.mod_add_div _ _).symm
  conv_lhs => rw [hdiv]
  push_cast
  have hsplit : 2 * ↑Real.pi * Complex.I * (↑(k.val * j.val % m) + ↑m * ↑(k.val * j.val / m)) / ↑m =
      2 * ↑Real.pi * Complex.I * ↑(k.val * j.val % m) / ↑m +
      ↑(k.val * j.val / m) * (2 * ↑Real.pi * Complex.I) := by
    field_simp [hm]
  rw [hsplit, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma zmodChar_zero_left (m : ℕ) (j : ZMod m) : zmodChar m 0 j = 1 := by
  simp [zmodChar]

lemma zmodChar_zero_right (m : ℕ) (k : ZMod m) : zmodChar m k 0 = 1 := by
  simp [zmodChar]

lemma zmodChar_add_left (m : ℕ) [NeZero m] (k₁ k₂ j : ZMod m) :
    zmodChar m (k₁ + k₂) j = zmodChar m k₁ j * zmodChar m k₂ j := by
  rw [zmodChar_eq_exp_mul, zmodChar_eq_exp_mul, zmodChar_eq_exp_mul, ← Complex.exp_add]
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hmul : (k₁ + k₂) * j = k₁ * j + k₂ * j := add_mul k₁ k₂ j
  rw [hmul, ZMod.val_add]
  have hdiv : (k₁ * j).val + (k₂ * j).val =
      ((k₁ * j).val + (k₂ * j).val) % m + m * (((k₁ * j).val + (k₂ * j).val) / m) :=
    (Nat.mod_add_div _ _).symm
  have hdivC : ((k₁ * j).val : ℂ) + ((k₂ * j).val : ℂ) =
      ↑(((k₁ * j).val + (k₂ * j).val) % m) + ↑m * ↑(((k₁ * j).val + (k₂ * j).val) / m) := by
    exact_mod_cast hdiv
  have hsplit : 2 * ↑Real.pi * Complex.I * ↑(k₁ * j).val / ↑m +
      2 * ↑Real.pi * Complex.I * ↑(k₂ * j).val / ↑m =
      2 * ↑Real.pi * Complex.I * ↑(((k₁ * j).val + (k₂ * j).val) % m) / ↑m +
      ↑(((k₁ * j).val + (k₂ * j).val) / m) * (2 * ↑Real.pi * Complex.I) := by
    rw [← add_div, ← mul_add, hdivC]
    field_simp [hm]
  rw [hsplit, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma zmodChar_add_right (m : ℕ) [NeZero m] (k j₁ j₂ : ZMod m) :
    zmodChar m k (j₁ + j₂) = zmodChar m k j₁ * zmodChar m k j₂ := by
  have hcomm : ∀ a b : ZMod m, zmodChar m a b = zmodChar m b a := by
    intro a b; simp [zmodChar, mul_comm]
  rw [hcomm k (j₁ + j₂), zmodChar_add_left, hcomm j₁ k, hcomm j₂ k]

lemma zmodChar_neg_left (m : ℕ) [NeZero m] (k j : ZMod m) :
    zmodChar m (-k) j = (zmodChar m k j)⁻¹ := by
  have h := zmodChar_add_left m (-k) k j
  rw [neg_add_cancel, zmodChar_zero_left] at h
  exact eq_inv_of_mul_eq_one_left h.symm

lemma zmodChar_neg_right (m : ℕ) [NeZero m] (k j : ZMod m) :
    zmodChar m k (-j) = (zmodChar m k j)⁻¹ := by
  have h := zmodChar_add_right m k (-j) j
  rw [neg_add_cancel, zmodChar_zero_right] at h
  exact eq_inv_of_mul_eq_one_left h.symm

lemma zmodChar_sub_right (m : ℕ) [NeZero m] (k j₁ j₂ : ZMod m) :
    zmodChar m k (j₁ - j₂) = zmodChar m k j₁ * (zmodChar m k j₂)⁻¹ := by
  rw [sub_eq_add_neg, zmodChar_add_right, zmodChar_neg_right]

lemma zmodChar_norm (m : ℕ) (k j : ZMod m) : ‖zmodChar m k j‖ = 1 := by
  unfold zmodChar
  have h : 2 * ↑Real.pi * Complex.I * ↑(k.val * j.val) / ↑m =
      ↑(2 * Real.pi * ((k.val * j.val : ℕ) : ℝ) / (m : ℝ)) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma zmodChar_conj (m : ℕ) [NeZero m] (k j : ZMod m) :
    starRingEnd ℂ (zmodChar m k j) = zmodChar m (-k) j := by
  rw [zmodChar_neg_left]
  have hnorm : ‖zmodChar m k j‖ = 1 := zmodChar_norm m k j
  have hmul : zmodChar m k j * starRingEnd ℂ (zmodChar m k j) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  exact eq_inv_of_mul_eq_one_right hmul

lemma char_one_ne {m : ℕ} [NeZero m] [Fact (1 < m)] {k : ZMod m} (hk : k ≠ 0) :
    zmodChar m k 1 ≠ 1 := by
  unfold zmodChar
  rw [ZMod.val_one, mul_one]
  intro h1
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨t, ht⟩ := h1
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul : ((k.val : ℕ) : ℂ) = (t : ℂ) * (m : ℂ) := by
    have h' : 2 * ↑Real.pi * Complex.I * ↑k.val = ↑t * (2 * ↑Real.pi * Complex.I) * ↑m := by
      have := congrArg (· * (m : ℂ)) ht
      simpa [div_mul_cancel₀ _ hm] using this
    have h'' : 2 * ↑Real.pi * Complex.I * ↑k.val = 2 * ↑Real.pi * Complex.I * (↑t * ↑m) := by
      linear_combination h'
    exact mul_left_cancel₀ h2piI h''
  have hZ : (k.val : ℤ) = t * (m : ℤ) := by exact_mod_cast hmul
  have hpos : 0 < k.val := Nat.pos_of_ne_zero (fun hv => hk (by rw [← ZMod.natCast_zmod_val k, hv]; simp))
  have hlt : k.val < m := ZMod.val_lt k
  have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have ht_pos : 0 < t := by nlinarith
  nlinarith

lemma sum_zmodChar_eq (m : ℕ) [NeZero m] (k : ZMod m) :
    ∑ j : ZMod m, zmodChar m k j = if k = 0 then (m : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp [zmodChar_zero_left]
  · have hm_gt1 : 1 < m := by
      by_contra hle
      have hm1 : m = 1 := by
        have := NeZero.ne m; omega
      subst hm1
      exact hk (Subsingleton.elim k 0)
    have : Fact (1 < m) := ⟨hm_gt1⟩
    have hne := char_one_ne hk
    have hshift : (∑ j : ZMod m, zmodChar m k j) * zmodChar m k 1 =
        ∑ j : ZMod m, zmodChar m k j := by
      rw [Finset.sum_mul]
      conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod m))]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [zmodChar_add_right]
    have hzero : (∑ j : ZMod m, zmodChar m k j) * (zmodChar m k 1 - 1) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hne)

/-- Real inverse Fourier transform of an even function u : ZMod m → ℝ. -/
noncomputable def idftReal {m : ℕ} [NeZero m] (u : ZMod m → ℝ) (j : ZMod m) : ℝ :=
  (∑ k : ZMod m, (u k : ℂ) * zmodChar m k j).re

lemma idft_ofReal {m : ℕ} [NeZero m] {u : ZMod m → ℝ} (hu : ∀ k, u (-k) = u k) (j : ZMod m) :
    ((idftReal u j : ℝ) : ℂ) = ∑ k : ZMod m, (u k : ℂ) * zmodChar m k j := by
  let S : ℂ := ∑ k : ZMod m, (u k : ℂ) * zmodChar m k j
  have hconj : starRingEnd ℂ S = S := by
    simp only [S, map_sum, map_mul, Complex.conj_ofReal, zmodChar_conj]
    rw [← Equiv.sum_comp (Equiv.neg (ZMod m))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp [hu k]
  have him : S.im = 0 := by
    have h := congrArg Complex.im hconj
    simp only [Complex.conj_im] at h
    linarith
  unfold idftReal
  change (S.re : ℂ) = S
  apply Complex.ext
  · simp
  · simp [him]

lemma idftReal_even {m : ℕ} [NeZero m] {u : ZMod m → ℝ} (hu : ∀ k, u (-k) = u k) (j : ZMod m) :
    idftReal u (-j) = idftReal u j := by
  have h1 : ((idftReal u (-j) : ℝ) : ℂ) = ((idftReal u j : ℝ) : ℂ) := by
    rw [idft_ofReal hu (-j), idft_ofReal hu j]
    rw [← Equiv.sum_comp (Equiv.neg (ZMod m))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [Equiv.neg_apply, hu k, zmodChar_neg_left, zmodChar_neg_right, inv_inv]
  exact_mod_cast h1

lemma idftReal_zero {m : ℕ} [NeZero m] (u : ZMod m → ℝ) :
    idftReal u 0 = ∑ k : ZMod m, u k := by
  unfold idftReal
  simp [zmodChar_zero_right]

lemma abs_idftReal_le {m : ℕ} [NeZero m] (u : ZMod m → ℝ) (j : ZMod m) :
    |idftReal u j| ≤ ∑ k : ZMod m, |u k| := by
  unfold idftReal
  calc |(∑ k : ZMod m, (u k : ℂ) * zmodChar m k j).re|
      ≤ ‖∑ k : ZMod m, (u k : ℂ) * zmodChar m k j‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ k : ZMod m, ‖(u k : ℂ) * zmodChar m k j‖ := norm_sum_le _ _
    _ = ∑ k : ZMod m, |u k| := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, zmodChar_norm, mul_one]

lemma idftReal_mul {m : ℕ} [NeZero m] {u v : ZMod m → ℝ}
    (hu : ∀ k, u (-k) = u k) (hv : ∀ k, v (-k) = v k) (j : ZMod m) :
    idftReal u j * idftReal v j = idftReal (conv u v) j := by
  have h : (((idftReal u j * idftReal v j : ℝ) : ℂ)) = ((idftReal (conv u v) j : ℝ) : ℂ) := by
    push_cast
    rw [idft_ofReal hu, idft_ofReal hv, idft_ofReal (conv_even hu hv)]
    rw [Finset.sum_mul_sum]
    simp only [conv, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft r)]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    simp only [Equiv.coe_addLeft, add_sub_cancel_left, zmodChar_add_left]
    ring
  exact_mod_cast h

lemma dft_idftReal {m : ℕ} [NeZero m] {u : ZMod m → ℝ} (hu : ∀ k, u (-k) = u k) (k : ZMod m) :
    ∑ j : ZMod m, (idftReal u j : ℂ) * zmodChar m (-k) j = (m : ℂ) * (u k : ℂ) := by
  simp_rw [idft_ofReal hu, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc ∑ r : ZMod m, ∑ j : ZMod m, (u r : ℂ) * zmodChar m r j * zmodChar m (-k) j
      = ∑ r : ZMod m, (u r : ℂ) * ∑ j : ZMod m, zmodChar m (r - k) j := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [sub_eq_add_neg, zmodChar_add_left]
        ring
    _ = ∑ r : ZMod m, (u r : ℂ) * (if r - k = 0 then (m : ℂ) else 0) := by
        refine Finset.sum_congr rfl (fun r _ => by rw [sum_zmodChar_eq])
    _ = (m : ℂ) * (u k : ℂ) := by
        have h : ∀ r : ZMod m, (r - k = 0) ↔ (r = k) := fun r => sub_eq_zero
        simp [h, mul_comm]

/-- A reflected pair would force the same Fourier coefficient at frequency 1
and at one of frequencies 2 and 3. -/
lemma circulant_noReflection {m : ℕ} [NeZero m]
    (a : ℝ) {u : ZMod m → ℝ} (hu : ∀ k, u (-k) = u k)
    (h12 : u 1 ≠ u 2) (h13 : u 1 ≠ u 3) :
    let c : ZMod m → ℝ := fun r => if r = 0 then 1 else a + idftReal u r / (m : ℝ)
    ∀ i j : ZMod m, i ≠ j → ∃ k : ZMod m, k ≠ i ∧ k ≠ j ∧ c (k-i) ≠ c (k-j) := by
  classical
  intro c i j hij
  by_contra! h
  let s := j-i
  have hs : s ≠ 0 := sub_ne_zero.mpr hij.symm
  let w := idftReal u
  let v : ZMod m → ℝ := fun r => if r = 0 then w s else w r
  have period (r : ZMod m) : v (r-s) = v r := by
    by_cases h0 : r = 0
    · subst r
      simpa [v, hs, w] using idftReal_even hu s
    by_cases hrs : r = s
    · subst r
      simp [v]
    have hk := h (r+i) (by simpa using h0)
      (show r+i ≠ j from fun he => hrs (by dsimp [s]; rw [← he]; simp))
    rw [add_sub_cancel_right, show r+i-j = r-s by dsimp [s]; abel] at hk
    have hh : w r / (m : ℝ) = w (r-s) / (m : ℝ) := by
      simpa [c, w, h0, sub_ne_zero.mpr hrs] using hk
    have hmr : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    have hh' := congrArg (· * (m : ℝ)) hh
    simpa [v, h0, sub_ne_zero.mpr hrs, div_mul_cancel₀ _ hmr] using hh'.symm
  have val_eq (k : ZMod m) (hk : k*s ≠ 0) :
      (m : ℂ) * (u k : ℂ) = ((w 0 - w s : ℝ) : ℂ) := by
    let A : ℂ := ∑ r : ZMod m, (v r : ℂ) * zmodChar m (-k) r
    have hshift : A = A * zmodChar m (-k) s := by
      unfold A
      rw [Finset.sum_mul]
      conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight s)]
      apply Finset.sum_congr rfl
      intro r _
      change (v (r+s) : ℂ) * zmodChar m (-k) (r+s) =
        (v r : ℂ) * zmodChar m (-k) r * zmodChar m (-k) s
      have hv := period (r+s)
      rw [add_sub_cancel_right] at hv
      rw [← hv, zmodChar_add_right]
      ring
    have hne : zmodChar m (-k) s ≠ 1 := by
      have hks : (-k)*s ≠ 0 := by simpa [neg_mul] using hk
      have hm : 1 < m := by
        by_contra! hm
        have hm0 := NeZero.ne m
        have hm1 : m = 1 := by omega
        subst m
        exact hks (Subsingleton.elim _ _)
      have : Fact (1 < m) := ⟨hm⟩
      have he : zmodChar m (-k) s = zmodChar m ((-k)*s) 1 := by
        rw [zmodChar_eq_exp_mul, zmodChar_eq_exp_mul, mul_one]
      rw [he]
      exact char_one_ne hks
    have hAz : A = 0 := by
      have hz : A * (1-zmodChar m (-k) s) = 0 := by linear_combination hshift
      exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hne.symm)
    have hterm (r : ZMod m) : (w r : ℂ) * zmodChar m (-k) r =
        (v r : ℂ) * zmodChar m (-k) r + if r = 0 then ((w 0-w s : ℝ) : ℂ) else 0 := by
      by_cases hr : r = 0
      · subst r
        simp [v, zmodChar_zero_right]
      · simp [v, hr]
    rw [← dft_idftReal hu]
    change (∑ r : ZMod m, (w r : ℂ) * zmodChar m (-k) r) = _
    simp_rw [hterm, Finset.sum_add_distrib]
    change A + _ = _
    simp [hAz]
  have eq_one (k : ZMod m) (hk : k*s ≠ 0) : u 1 = u k := by
    have h1 := val_eq 1 (by simpa using hs)
    have h := val_eq k hk
    have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    exact_mod_cast mul_left_cancel₀ hm (h1.trans h.symm)
  by_cases h2 : (2 : ZMod m)*s = 0
  · apply h13 (eq_one 3 ?_)
    rw [show (3 : ZMod m) = 2+1 by ring, add_mul, h2, one_mul, zero_add]
    exact hs
  · exact h12 (eq_one 2 h2)

/-- Main Fourier Bridge Theorem: any even solution of the fixed-point equations on ZMod m
    with the four elementary side inequalities yields a Morley simplex with no reflections. -/
theorem circulant_of_fixedPt {n : ℕ} 
    (a : ℝ) (u : ZMod (n + 1) → ℝ)
    (heven : ∀ k, u (-k) = u k)
    (hfp0 : 1 + ((n + 1 : ℕ) : ℝ) * phi a - phi (a + (∑ k, u k) / (n + 1 : ℝ)) +
      ((3 - 3 * a ^ 2) / 2) * u 0 +
      ((-3 * a / 2) / (n + 1 : ℝ)) * conv u u 0 +
      ((-1 / 2) / ((n + 1 : ℝ) ^ 2)) * conv (conv u u) u 0 = 0)
    (hfp_ne : ∀ k : ZMod (n + 1), k ≠ 0 →
      ((3 - 3 * a ^ 2) / 2) * u k +
      ((-3 * a / 2) / (n + 1 : ℝ)) * conv u u k +
      ((-1 / 2) / ((n + 1 : ℝ) ^ 2)) * conv (conv u u) u k =
      ((a + (∑ r, u r) / (n + 1 : ℝ) + 2) / 2) *
        (2 * (1 - (a + (∑ r, u r) / (n + 1 : ℝ))) * u k + (u k) ^ 2))
    (hs_pos : 0 < (a + (∑ r, u r) / (n + 1 : ℝ) + 2) / 2)
    (hK_lo : 1 < a - (∑ k, |u k|) / (n + 1 : ℝ))
    (hK_hi : a + (∑ k, |u k|) / (n + 1 : ℝ) < 2)
    (hlam0_pos : 0 < 1 + (n : ℝ) * a + u 0 - (∑ r, u r) / (n + 1 : ℝ))
    (hlam_neg : ∀ k : ZMod (n + 1), k ≠ 0 → 1 - (a + (∑ r, u r) / (n + 1 : ℝ)) + u k < 0)
    (hneq : u 1 ≠ u 2) (hneq' : u 1 ≠ u 3) :
    ∃ K : ShapeMatrix n, HasRegularMorley K ∧ NoReflection K := by
  let m : ℕ := n + 1
  have : NeZero m := ⟨Nat.succ_ne_zero n⟩
  have hmR : (m : ℝ) ≠ 0 := by positivity
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  let w : ZMod m → ℝ := idftReal u
  let c : ZMod m → ℝ := fun r => if r = 0 then 1 else a + w r / (m : ℝ)
  let e : Fin (n + 1) ≃ ZMod m := (ZMod.finEquiv m).toEquiv
  let K : ShapeMatrix n := fun i j => c (e i - e j)
  let H : ShapeMatrix n := normalGram K
  let w0 : ℝ := ∑ r : ZMod m, u r
  let y : ℝ := a + w0 / (m : ℝ)
  let s : ℝ := (y + 2) / 2
  have hs_pos' : 0 < s := by
    dsimp only [s, y, w0, m]; push_cast; exact hs_pos
  let d0 : ℝ := Real.sqrt s / 2
  have hd0_pos : 0 < d0 := by dsimp only [d0]; positivity
  have h4d0 : 4 * d0 ^ 2 = s := by
    dsimp only [d0]
    rw [div_pow, Real.sq_sqrt hs_pos'.le]
    ring
  have hc_even : ∀ r : ZMod m, c (-r) = c r := by
    intro r
    dsimp only [c]
    by_cases hr : r = 0
    · simp [hr]
    · have hnr : -r ≠ 0 := neg_ne_zero.mpr hr
      simp [hr, hnr, w, idftReal_even heven]
  have hK_sym : ∀ i j, K i j = K j i := by
    intro i j
    dsimp only [K]
    rw [← neg_sub, hc_even]
  have hK_diag : ∀ i, K i i = 1 := by
    intro i; simp [K, c]
  have hK_range : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2 := by
    intro i j hij
    have hne : e i - e j ≠ 0 := sub_ne_zero.mpr (fun h => hij (e.injective h))
    simp only [K, c, hne, ↓reduceIte]
    have habs : |w (e i - e j)| ≤ ∑ k : ZMod m, |u k| := abs_idftReal_le u _
    have hbd := abs_le.mp habs
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hlo' : 1 < a - (∑ k, |u k|) / (m : ℝ) := by dsimp only [m]; push_cast; exact hK_lo
    have hhi' : a + (∑ k, |u k|) / (m : ℝ) < 2 := by dsimp only [m]; push_cast; exact hK_hi
    constructor
    · have : -((∑ k, |u k|) / (m : ℝ)) ≤ w (e i - e j) / (m : ℝ) := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right hbd.1 hm_pos.le
      linarith
    · have : w (e i - e j) / (m : ℝ) ≤ (∑ k, |u k|) / (m : ℝ) :=
        div_le_div_of_nonneg_right hbd.2 hm_pos.le
      linarith
  let lam : ZMod m → ℝ := fun k =>
    if k = 0 then 1 + (n : ℝ) * a + u 0 - w0 / (m : ℝ) else 1 - y + u k
  let mu : ZMod m → ℝ := fun k => if k = 0 then 0 else s * (lam k) ^ 2
  have hK_eig : ∀ k : ZMod m,
      ∑ r : ZMod m, (c r : ℂ) * zmodChar m (-k) r = (lam k : ℂ) := by
    intro k
    have hsum_c : ∑ r : ZMod m, (c r : ℂ) * zmodChar m (-k) r =
        (1 - a - w 0 / (m : ℝ) : ℂ) +
        (a : ℂ) * (∑ r : ZMod m, zmodChar m (-k) r) +
        (1 / (m : ℂ)) * (∑ r : ZMod m, (w r : ℂ) * zmodChar m (-k) r) := by
      have hterm : ∀ r : ZMod m, (c r : ℂ) * zmodChar m (-k) r =
          (if r = 0 then ((1 - a - w 0 / (m : ℝ) : ℝ) : ℂ) else 0) +
          (a : ℂ) * zmodChar m (-k) r +
          (1 / (m : ℂ)) * ((w r : ℂ) * zmodChar m (-k) r) := by
        intro r
        by_cases hr : r = 0
        · subst hr
          simp only [c, ↓reduceIte, zmodChar_zero_right, mul_one, Complex.ofReal_sub,
            Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_natCast]
          ring
        · simp only [c, hr, ↓reduceIte, zero_add, Complex.ofReal_add, Complex.ofReal_div,
            Complex.ofReal_natCast]
          ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [Finset.sum_ite_eq']
    rw [hsum_c, sum_zmodChar_eq, dft_idftReal heven]
    have hdivm : (1 / (m : ℂ)) * ((m : ℂ) * (u k : ℂ)) = (u k : ℂ) := by
      field_simp [hmC]
    rw [hdivm]
    have hw0 : w 0 = w0 := idftReal_zero u
    rw [hw0]
    by_cases hk : k = 0
    · subst hk
      simp only [neg_zero, ↓reduceIte, lam]
      have hm_n : (m : ℂ) = (n : ℂ) + 1 := by simp [m]
      rw [hm_n]
      push_cast
      ring
    · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
      simp only [hnk, hk, ↓reduceIte, lam, y]
      push_cast
      ring
  have hH_eig : ∀ k : ZMod m,
      ∑ r : ZMod m, (phi (c r) : ℂ) * zmodChar m (-k) r = (mu k : ℂ) := by
    intro k
    let p0 : ℝ := phi a
    let p1 : ℝ := (3 - 3 * a ^ 2) / 2
    let p2 : ℝ := -3 * a / 2
    let p3 : ℝ := -1 / 2
    have hw2 : ∀ r, (w r) ^ 2 = idftReal (conv u u) r := by
      intro r; rw [sq, idftReal_mul heven heven]
    have hw3 : ∀ r, (w r) ^ 3 = idftReal (conv (conv u u) u) r := by
      intro r
      rw [pow_succ, hw2, idftReal_mul (conv_even heven heven) heven]
    have hterm : ∀ r : ZMod m, (phi (c r) : ℂ) * zmodChar m (-k) r =
        (if r = 0 then ((1 - phi (a + w 0 / (m : ℝ)) : ℝ) : ℂ) else 0) +
        (p0 : ℂ) * zmodChar m (-k) r +
        (p1 / (m : ℂ)) * ((w r : ℂ) * zmodChar m (-k) r) +
        (p2 / ((m : ℂ) ^ 2)) * (((w r) ^ 2 : ℝ) * zmodChar m (-k) r) +
        (p3 / ((m : ℂ) ^ 3)) * (((w r) ^ 3 : ℝ) * zmodChar m (-k) r) := by
      intro r
      by_cases hr : r = 0
      · subst hr
        have hphi1 : phi 1 = 1 := by unfold phi; norm_num
        have htyC := congrArg ((↑) : ℝ → ℂ) (phi_taylor a (w 0 / (m : ℝ)))
        simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
          Complex.ofReal_pow, Complex.ofReal_natCast] at htyC
        simp only [c, ↓reduceIte, hphi1, zmodChar_zero_right, mul_one, Complex.ofReal_sub,
          Complex.ofReal_one, Complex.ofReal_pow]
        rw [htyC]
        dsimp only [p0, p1, p2, p3]
        push_cast
        ring
      · simp only [c, hr, ↓reduceIte, zero_add]
        have htyC := congrArg ((↑) : ℝ → ℂ) (phi_taylor a (w r / (m : ℝ)))
        simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
          Complex.ofReal_pow, Complex.ofReal_natCast] at htyC
        rw [htyC]
        dsimp only [p0, p1, p2, p3]
        push_cast
        ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sum_zmodChar_eq]
    have h1 : ∑ r : ZMod m, (w r : ℂ) * zmodChar m (-k) r = (m : ℂ) * (u k : ℂ) :=
      dft_idftReal heven k
    have h2 : ∑ r : ZMod m, ((w r ^ 2 : ℝ) : ℂ) * zmodChar m (-k) r =
        (m : ℂ) * (conv u u k : ℂ) := by
      simp_rw [hw2]; exact dft_idftReal (conv_even heven heven) k
    have h3 : ∑ r : ZMod m, ((w r ^ 3 : ℝ) : ℂ) * zmodChar m (-k) r =
        (m : ℂ) * (conv (conv u u) u k : ℂ) := by
      simp_rw [hw3]
      exact dft_idftReal (conv_even (conv_even heven heven) heven) k
    rw [h1, h2, h3]
    have hw0 : w 0 = w0 := idftReal_zero u
    rw [hw0]
    have hsimp : (p1 : ℂ) / (m : ℂ) * ((m : ℂ) * (u k : ℂ)) +
        (p2 : ℂ) / (m : ℂ) ^ 2 * ((m : ℂ) * (conv u u k : ℂ)) +
        (p3 : ℂ) / (m : ℂ) ^ 3 * ((m : ℂ) * (conv (conv u u) u k : ℂ)) =
        (p1 : ℂ) * (u k : ℂ) + ((p2 : ℂ) / (m : ℂ)) * (conv u u k : ℂ) +
        ((p3 : ℂ) / (m : ℂ) ^ 2) * (conv (conv u u) u k : ℂ) := by
      field_simp [hmC]
    by_cases hk : k = 0
    · subst hk
      simp only [neg_zero, ↓reduceIte, mu]
      have hfp0R : 1 + (m : ℝ) * p0 - phi y + p1 * u 0 + (p2 / (m : ℝ)) * conv u u 0 +
          (p3 / (m : ℝ) ^ 2) * conv (conv u u) u 0 = 0 := by
        dsimp only [p0, p1, p2, p3, y, w0, m]; push_cast at hfp0 ⊢; exact hfp0
      have hfp0C := congrArg ((↑) : ℝ → ℂ) hfp0R
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_zero] at hfp0C
      have hy_eq : a + w0 / (m : ℝ) = y := rfl
      rw [hy_eq]
      simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_zero]
      linear_combination hsimp + hfp0C
    · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
      simp only [hnk, hk, ↓reduceIte, mu, lam]
      have hfpkR : p1 * u k + (p2 / (m : ℝ)) * conv u u k +
          (p3 / (m : ℝ) ^ 2) * conv (conv u u) u k = s * (2 * (1 - y) * u k + (u k) ^ 2) := by
        dsimp only [p1, p2, p3, s, y, w0, m]; push_cast; exact hfp_ne k hk
      have hfpkC := congrArg ((↑) : ℝ → ℂ) hfpkR
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat] at hfpkC
      have h1subR : 1 - phi y = s * (1 - y) ^ 2 := by
        dsimp only [s]; linear_combination one_sub_phi y
      have h1subC := congrArg ((↑) : ℝ → ℂ) h1subR
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_one] at h1subC
      have hy_eq : a + w0 / (m : ℝ) = y := rfl
      rw [hy_eq]
      simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_add]
      linear_combination h1subC + hsimp + hfpkC
  -- Prove H = 4 • (K * centeredWeight d * K) via Fourier expansion
  let d : Fin (n + 1) → ℝ := fun _ => d0
  have hK_char : ∀ (k : ZMod m) (i : Fin (n + 1)),
      ∑ j : Fin (n + 1), (K i j : ℂ) * zmodChar m k (e j) =
        (lam k : ℂ) * zmodChar m k (e i) := by
    intro k i
    rw [← Equiv.sum_comp e.symm]
    simp only [K, Equiv.apply_symm_apply]
    rw [← Equiv.sum_comp (Equiv.subLeft (e i))]
    have hterm : ∀ r : ZMod m, (c (e i - (e i - r)) : ℂ) * zmodChar m k (e i - r) =
        ((c r : ℂ) * zmodChar m (-k) r) * zmodChar m k (e i) := by
      intro r
      rw [sub_sub_cancel, zmodChar_sub_right, zmodChar_neg_left]
      ring
    simp_rw [Equiv.subLeft_apply, hterm, ← Finset.sum_mul, hK_eig]
  have hH_char : ∀ (k : ZMod m) (i : Fin (n + 1)),
      ∑ j : Fin (n + 1), (H i j : ℂ) * zmodChar m k (e j) =
        (mu k : ℂ) * zmodChar m k (e i) := by
    intro k i
    rw [← Equiv.sum_comp e.symm]
    simp only [H, normalGram, K, Equiv.apply_symm_apply]
    rw [← Equiv.sum_comp (Equiv.subLeft (e i))]
    have hterm : ∀ r : ZMod m, (phi (c (e i - (e i - r))) : ℂ) * zmodChar m k (e i - r) =
        ((phi (c r) : ℂ) * zmodChar m (-k) r) * zmodChar m k (e i) := by
      intro r
      rw [sub_sub_cancel, zmodChar_sub_right, zmodChar_neg_left]
      ring
    simp_rw [Equiv.subLeft_apply]
    have hphi_eq : ∀ r : ZMod m,
        ((3 * c (e i - (e i - r)) - c (e i - (e i - r)) ^ 3) / 2 : ℝ) =
        phi (c (e i - (e i - r))) := fun _ => rfl
    simp_rw [hphi_eq, hterm, ← Finset.sum_mul, hH_eig]
  have hP_char : ∀ (k : ZMod m) (i : Fin (n + 1)),
      ∑ j : Fin (n + 1), (centerProj n i j : ℂ) * zmodChar m k (e j) =
        (if k = 0 then (0 : ℂ) else 1) * zmodChar m k (e i) := by
    intro k i
    have hterm : ∀ j : Fin (n + 1), (centerProj n i j : ℂ) * zmodChar m k (e j) =
        (if i = j then zmodChar m k (e j) else 0) - (1 / (m : ℂ)) * zmodChar m k (e j) := by
      intro j
      dsimp only [centerProj, m]
      split_ifs with h <;> push_cast <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
    have hsum : ∑ j : Fin (n + 1), zmodChar m k (e j) = if k = 0 then (m : ℂ) else 0 := by
      rw [← Equiv.sum_comp e.symm]
      simp only [Equiv.apply_symm_apply]
      exact sum_zmodChar_eq m k
    rw [hsum]
    split_ifs with hk
    · subst hk
      simp only [zmodChar_zero_left, zero_mul]
      field_simp [hmC]
      ring
    · simp
  have hRHS_char : ∀ (k : ZMod m) (i : Fin (n + 1)),
      ∑ j : Fin (n + 1), (((4 : ℝ) • (K * centeredWeight d * K)) i j : ℂ) * zmodChar m k (e j) =
        (mu k : ℂ) * zmodChar m k (e i) := by
    intro k i
    have hrew : (4 : ℝ) • (K * centeredWeight d * K) = s • (K * centerProj n * K) := by
      rw [centeredWeight_eq_diag_mul_proj]
      ext a' b'
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply, d,
        mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      rw [← h4d0]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y' _ => by ring)
    rw [hrew]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Complex.ofReal_mul,
      Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
    have hstep1 : ∑ j : Fin (n + 1), ∑ x : Fin (n + 1), ∑ y' : Fin (n + 1),
            (s : ℂ) * ((K i y' : ℂ) * (centerProj n y' x : ℂ) * (K x j : ℂ)) * zmodChar m k (e j) =
        (s : ℂ) * ∑ y' : Fin (n + 1), (K i y' : ℂ) *
            ∑ x : Fin (n + 1), (centerProj n y' x : ℂ) *
              ∑ j : Fin (n + 1), (K x j : ℂ) * zmodChar m k (e j) := by
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y' _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hstep1]
    simp_rw [hK_char]
    have hstep2 : (s : ℂ) * ∑ y' : Fin (n + 1), (K i y' : ℂ) *
          ∑ x : Fin (n + 1), (centerProj n y' x : ℂ) * ((lam k : ℂ) * zmodChar m k (e x)) =
        (s : ℂ) * (lam k : ℂ) * ∑ y' : Fin (n + 1), (K i y' : ℂ) *
          ∑ x : Fin (n + 1), (centerProj n y' x : ℂ) * zmodChar m k (e x) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y' _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => by ring)
    rw [hstep2]
    simp_rw [hP_char]
    have hstep3 : (s : ℂ) * (lam k : ℂ) * ∑ y' : Fin (n + 1), (K i y' : ℂ) *
          ((if k = 0 then (0 : ℂ) else 1) * zmodChar m k (e y')) =
        (s : ℂ) * (lam k : ℂ) * (if k = 0 then (0 : ℂ) else 1) *
          ∑ y' : Fin (n + 1), (K i y' : ℂ) * zmodChar m k (e y') := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y' _ => by ring)
    rw [hstep3, hK_char]
    by_cases hk : k = 0
    · subst hk; simp [mu]
    · simp only [hk, ↓reduceIte, mu, Complex.ofReal_mul, Complex.ofReal_pow]; ring
  have hgram : H = (4 : ℝ) • (K * centeredWeight d * K) := by
    ext i j
    have hC : (H i j : ℂ) = (((4 : ℝ) • (K * centeredWeight d * K)) i j : ℂ) := by
      have hinv : ∀ (A : ShapeMatrix n),
          (m : ℂ) * (A i j : ℂ) =
          ∑ k : ZMod m, (∑ l : Fin (n + 1), (A i l : ℂ) * zmodChar m k (e l)) *
            zmodChar m (-k) (e j) := by
        intro A
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        calc (m : ℂ) * (A i j : ℂ)
            = ∑ l : Fin (n + 1), (A i l : ℂ) * (if e l - e j = 0 then (m : ℂ) else 0) := by
              have hiff : ∀ l : Fin (n + 1), (e l - e j = 0) ↔ (l = j) := by
                intro l; rw [sub_eq_zero]; exact e.injective.eq_iff
              simp [hiff, mul_comm]
          _ = ∑ l : Fin (n + 1), (A i l : ℂ) * ∑ k : ZMod m, zmodChar m k (e l - e j) := by
              refine Finset.sum_congr rfl (fun l _ => ?_)
              have hcomm : ∀ k : ZMod m, zmodChar m k (e l - e j) = zmodChar m (e l - e j) k := by
                intro k; simp [zmodChar, mul_comm]
              simp_rw [hcomm, sum_zmodChar_eq]
          _ = ∑ l : Fin (n + 1), ∑ k : ZMod m, (A i l : ℂ) * zmodChar m k (e l) *
                zmodChar m (-k) (e j) := by
              refine Finset.sum_congr rfl (fun l _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun k _ => ?_)
              rw [zmodChar_sub_right, zmodChar_neg_left, mul_assoc]
      have h1 := hinv H
      have h2 := hinv ((4 : ℝ) • (K * centeredWeight d * K))
      simp_rw [hH_char] at h1
      simp_rw [hRHS_char] at h2
      exact mul_left_cancel₀ hmC (h1.trans h2.symm)
    exact_mod_cast hC
  have hK_inj : ∀ v : Fin (n + 1) → ℝ, K.mulVec v = 0 → v = 0 := by
    intro v hv
    have hvC : ∀ k : ZMod m, (lam k : ℂ) * (∑ i : Fin (n + 1), (v i : ℂ) * zmodChar m k (e i)) = 0 := by
      intro k
      calc (lam k : ℂ) * (∑ i : Fin (n + 1), (v i : ℂ) * zmodChar m k (e i))
          = ∑ i : Fin (n + 1), (v i : ℂ) * ((lam k : ℂ) * zmodChar m k (e i)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
        _ = ∑ i : Fin (n + 1), (v i : ℂ) * ∑ j : Fin (n + 1), (K i j : ℂ) * zmodChar m k (e j) := by
            simp_rw [hK_char]
        _ = ∑ j : Fin (n + 1), (∑ i : Fin (n + 1), (K j i : ℂ) * (v i : ℂ)) * zmodChar m k (e j) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
            rw [hK_sym i j]; ring
        _ = 0 := by
            refine Finset.sum_eq_zero (fun j _ => ?_)
            have hj := congrFun hv j
            have hjC : ∑ i : Fin (n + 1), (K j i : ℂ) * (v i : ℂ) = 0 := by
              exact_mod_cast hj
            rw [hjC, zero_mul]
    have hcoeff0 : ∀ k : ZMod m, ∑ i : Fin (n + 1), (v i : ℂ) * zmodChar m k (e i) = 0 := by
      intro k
      have hlam_ne : lam k ≠ 0 := by
        by_cases hk : k = 0
        · subst hk; simp only [lam, ↓reduceIte]
          have hpos' : 0 < 1 + (n : ℝ) * a + u 0 - w0 / (m : ℝ) := by
            dsimp only [w0, m]; push_cast; exact hlam0_pos
          linarith
        · simp only [lam, hk, ↓reduceIte]
          have hneg' : 1 - y + u k < 0 := by
            dsimp only [y, w0, m]; push_cast; exact hlam_neg k hk
          exact hneg'.ne
      exact (mul_eq_zero.mp (hvC k)).resolve_left (Complex.ofReal_ne_zero.mpr hlam_ne)
    ext j
    have hvjC : (m : ℂ) * (v j : ℂ) = 0 := by
      calc (m : ℂ) * (v j : ℂ)
          = ∑ i : Fin (n + 1), (v i : ℂ) * (if e i - e j = 0 then (m : ℂ) else 0) := by
            have hiff : ∀ i : Fin (n + 1), (e i - e j = 0) ↔ (i = j) := by
              intro i; rw [sub_eq_zero]; exact e.injective.eq_iff
            simp [hiff, mul_comm]
        _ = ∑ i : Fin (n + 1), (v i : ℂ) * ∑ k : ZMod m, zmodChar m k (e i - e j) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            have hcomm : ∀ k : ZMod m, zmodChar m k (e i - e j) = zmodChar m (e i - e j) k := by
              intro k; simp [zmodChar, mul_comm]
            simp_rw [hcomm, sum_zmodChar_eq]
        _ = ∑ k : ZMod m, (∑ i : Fin (n + 1), (v i : ℂ) * zmodChar m k (e i)) *
              zmodChar m (-k) (e j) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => ?_))
            rw [zmodChar_sub_right, zmodChar_neg_left, mul_assoc]
        _ = 0 := Finset.sum_eq_zero (fun k _ => by rw [hcoeff0 k, zero_mul])
    have : (v j : ℂ) = 0 := (mul_eq_zero.mp hvjC).resolve_left hmC
    exact_mod_cast this
  obtain ⟨hpsd, hrank⟩ := gram_psd_rank hK_sym (fun _ => hd0_pos) hK_inj hgram
  have hK1 : K.mulVec (fun _ => 1) = fun _ => lam 0 := by
    ext i
    have hC := hK_char 0 i
    simp only [zmodChar_zero_left, mul_one] at hC
    have hR : ∑ j : Fin (n + 1), K i j = lam 0 := by exact_mod_cast hC
    simpa [Matrix.mulVec, dotProduct] using hR
  have hH1 : H.mulVec (fun _ => 1) = 0 := gram_mulVec_one_eq_zero hK1 hgram
  have hnoref : NoReflection K := by
    intro i j hij
    have heij : e i ≠ e j := fun h => hij (e.injective h)
    obtain ⟨k0, hki, hkj, hck⟩ := circulant_noReflection a heven hneq hneq' (e i) (e j) heij
    refine ⟨e.symm k0, ?_, ?_, ?_⟩
    · intro h; apply hki; rw [← h, Equiv.apply_symm_apply]
    · intro h; apply hkj; rw [← h, Equiv.apply_symm_apply]
    · dsimp only [K]
      rw [Equiv.apply_symm_apply, ← neg_sub k0 (e i), ← neg_sub k0 (e j), hc_even, hc_even]
      exact hck
  exact ⟨K, ⟨hK_sym, hK_diag, hK_range, hpsd, hrank,
    ⟨fun _ => 1, fun _ => by norm_num, hH1⟩,
    ⟨d, fun _ => hd0_pos, hgram⟩⟩, hnoref⟩

def l1Norm {m : ℕ} [NeZero m] (u : ZMod m → ℝ) : ℝ :=
  ∑ k : ZMod m, |u k|

lemma l1Norm_nonneg {m : ℕ} [NeZero m] (u : ZMod m → ℝ) : 0 ≤ l1Norm u :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma abs_sum_le_l1Norm {m : ℕ} [NeZero m] (u : ZMod m → ℝ) :
    |∑ k : ZMod m, u k| ≤ l1Norm u :=
  Finset.abs_sum_le_sum_abs u Finset.univ

lemma l1Norm_add_le {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) :
    l1Norm (u + v) ≤ l1Norm u + l1Norm v := by
  unfold l1Norm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun k _ => abs_add_le (u k) (v k))

lemma l1Norm_sub_comm {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) :
    l1Norm (u - v) = l1Norm (v - u) := by
  unfold l1Norm
  refine Finset.sum_congr rfl (fun k _ => abs_sub_comm (u k) (v k))

lemma l1Norm_conv_le {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) :
    l1Norm (conv u v) ≤ l1Norm u * l1Norm v := by
  unfold l1Norm conv
  calc ∑ k : ZMod m, |∑ r : ZMod m, u r * v (k - r)|
      ≤ ∑ k : ZMod m, ∑ r : ZMod m, |u r * v (k - r)| :=
        Finset.sum_le_sum (fun k _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ r : ZMod m, ∑ k : ZMod m, |u r| * |v (k - r)| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun k _ => abs_mul _ _))
    _ = ∑ r : ZMod m, |u r| * ∑ k : ZMod m, |v (k - r)| := by
        refine Finset.sum_congr rfl (fun r _ => (Finset.mul_sum _ _ _).symm)
    _ = ∑ r : ZMod m, |u r| * ∑ k : ZMod m, |v k| := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        congr 1
        exact Equiv.sum_comp (Equiv.subRight r) (fun x => |v x|)
    _ = (∑ r : ZMod m, |u r|) * (∑ k : ZMod m, |v k|) := (Finset.sum_mul _ _ _).symm

lemma conv_comm {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) : conv u v = conv v u := by
  ext k
  unfold conv
  rw [← Equiv.sum_comp (Equiv.subLeft k)]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  simp [mul_comm]

lemma conv_sub_left {m : ℕ} [NeZero m] (u v w : ZMod m → ℝ) :
    conv (u - v) w = conv u w - conv v w := by
  ext k
  simp [conv, sub_mul, Finset.sum_sub_distrib]

lemma conv_add_left {m : ℕ} [NeZero m] (u v w : ZMod m → ℝ) :
    conv (u + v) w = conv u w + conv v w := by
  ext k
  simp [conv, add_mul, Finset.sum_add_distrib]

lemma conv_add_right {m : ℕ} [NeZero m] (u v w : ZMod m → ℝ) :
    conv u (v + w) = conv u v + conv u w := by
  rw [conv_comm, conv_add_left, conv_comm v u, conv_comm w u]

lemma conv_sub_right {m : ℕ} [NeZero m] (u v w : ZMod m → ℝ) :
    conv u (v - w) = conv u v - conv u w := by
  rw [conv_comm, conv_sub_left, conv_comm v u, conv_comm w u]

lemma conv_sq_sub {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) :
    conv u u - conv v v = conv (u - v) (u + v) := by
  rw [conv_sub_left, conv_add_right, conv_add_right, conv_comm v u]
  ext k; simp only [Pi.add_apply, Pi.sub_apply]; ring

lemma conv_cube_sub {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) :
    conv (conv u u) u - conv (conv v v) v =
      conv (conv u u) (u - v) + conv (conv u v) (u - v) + conv (conv v v) (u - v) := by
  have h1 : conv (conv u u) u - conv (conv v v) v =
      conv (conv u u) (u - v) + conv (conv u u - conv v v) v := by
    rw [conv_sub_right, conv_sub_left]
    ext k; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have h2 : conv (conv u u - conv v v) v =
      conv (conv u v) (u - v) + conv (conv v v) (u - v) := by
    rw [conv_sq_sub]
    ext k
    simp only [conv, Pi.add_apply, Pi.sub_apply]
    have hA : ∑ r : ZMod m, (∑ s : ZMod m, (u s - v s) * (u (r - s) + v (r - s))) * v (k - r) =
        ∑ s : ZMod m, (u s - v s) *
          ∑ r : ZMod m, (u (r - s) * v (k - r) + v (r - s) * v (k - r)) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun r _ => by ring))
    rw [hA]
    have hB : ∀ s : ZMod m,
        ∑ r : ZMod m, (u (r - s) * v (k - r) + v (r - s) * v (k - r)) =
        conv u v (k - s) + conv v v (k - s) := by
      intro s
      rw [Finset.sum_add_distrib]
      congr 1 <;> {
        unfold conv
        rw [← Equiv.sum_comp (Equiv.addRight s)]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        simp only [Equiv.coe_addRight, add_sub_cancel_right]
        have : k - (t + s) = k - s - t := by ring
        rw [this]
      }
    simp_rw [hB, mul_add, Finset.sum_add_distrib]
    congr 1 <;> {
      rw [← Equiv.sum_comp (Equiv.subLeft k)]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      simp only [Equiv.subLeft_apply, sub_sub_cancel]
      exact mul_comm _ _
    }
  rw [h1, h2, add_assoc]

lemma l1Norm_conv_sq_sub_le {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) :
    l1Norm (conv u u - conv v v) ≤ (l1Norm u + l1Norm v) * l1Norm (u - v) := by
  rw [conv_sq_sub]
  calc l1Norm (conv (u - v) (u + v))
      ≤ l1Norm (u - v) * l1Norm (u + v) := l1Norm_conv_le _ _
    _ ≤ l1Norm (u - v) * (l1Norm u + l1Norm v) :=
        mul_le_mul_of_nonneg_left (l1Norm_add_le u v) (l1Norm_nonneg _)
    _ = (l1Norm u + l1Norm v) * l1Norm (u - v) := mul_comm _ _

lemma l1Norm_conv_cube_sub_le {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) :
    l1Norm (conv (conv u u) u - conv (conv v v) v) ≤
      (l1Norm u ^ 2 + l1Norm u * l1Norm v + l1Norm v ^ 2) * l1Norm (u - v) := by
  rw [conv_cube_sub]
  have h1 := l1Norm_add_le (conv (conv u u) (u - v) + conv (conv u v) (u - v))
    (conv (conv v v) (u - v))
  have h2 := l1Norm_add_le (conv (conv u u) (u - v)) (conv (conv u v) (u - v))
  have ha : l1Norm (conv (conv u u) (u - v)) ≤ l1Norm u ^ 2 * l1Norm (u - v) := by
    calc l1Norm (conv (conv u u) (u - v))
        ≤ l1Norm (conv u u) * l1Norm (u - v) := l1Norm_conv_le _ _
      _ ≤ (l1Norm u * l1Norm u) * l1Norm (u - v) :=
          mul_le_mul_of_nonneg_right (l1Norm_conv_le u u) (l1Norm_nonneg _)
      _ = l1Norm u ^ 2 * l1Norm (u - v) := by ring
  have hb : l1Norm (conv (conv u v) (u - v)) ≤ l1Norm u * l1Norm v * l1Norm (u - v) :=
    (l1Norm_conv_le _ _).trans (mul_le_mul_of_nonneg_right (l1Norm_conv_le u v) (l1Norm_nonneg _))
  have hc : l1Norm (conv (conv v v) (u - v)) ≤ l1Norm v ^ 2 * l1Norm (u - v) := by
    calc l1Norm (conv (conv v v) (u - v))
        ≤ l1Norm (conv v v) * l1Norm (u - v) := l1Norm_conv_le _ _
      _ ≤ (l1Norm v * l1Norm v) * l1Norm (u - v) :=
          mul_le_mul_of_nonneg_right (l1Norm_conv_le v v) (l1Norm_nonneg _)
      _ = l1Norm v ^ 2 * l1Norm (u - v) := by ring
  linarith

/-! ### The Fixed-Point Operator Tmap on ZMod m → ℝ -/

noncomputable def w0Val {m : ℕ} [NeZero m] (u : ZMod m → ℝ) : ℝ := ∑ k : ZMod m, u k

noncomputable def yVal {m : ℕ} [NeZero m] (a : ℝ) (u : ZMod m → ℝ) : ℝ :=
  a + w0Val u / (m : ℝ)

noncomputable def sVal {m : ℕ} [NeZero m] (a : ℝ) (u : ZMod m → ℝ) : ℝ :=
  (yVal a u + 2) / 2

noncomputable def p1Val (a : ℝ) : ℝ := (3 - 3 * a ^ 2) / 2
noncomputable def p2Val (a : ℝ) : ℝ := -3 * a / 2

noncomputable def denomVal {m : ℕ} [NeZero m] (a : ℝ) (u : ZMod m → ℝ) : ℝ :=
  -p1Val a + (yVal a u + 2) * (1 - yVal a u)

noncomputable def Rvec {m : ℕ} [NeZero m] (a : ℝ) (u : ZMod m → ℝ) (k : ZMod m) : ℝ :=
  (p2Val a / (m : ℝ)) * conv u u k + ((-1 / 2 : ℝ) / ((m : ℝ) ^ 2)) * conv (conv u u) u k

lemma Rvec_even {m : ℕ} [NeZero m] (a : ℝ) {u : ZMod m → ℝ} (hu : ∀ k, u (-k) = u k) :
    ∀ k, Rvec a u (-k) = Rvec a u k := by
  intro k
  unfold Rvec
  rw [conv_even hu hu k, conv_even (conv_even hu hu) hu k]

noncomputable def Tmap {m : ℕ} [NeZero m] (a : ℝ) (u : ZMod m → ℝ) (k : ZMod m) : ℝ :=
  if k = 0 then
    -(1 + (m : ℝ) * phi a - phi (yVal a u) + Rvec a u 0) / p1Val a
  else if k = 1 ∨ k = -1 then
    (3 - 3 * a ^ 2) / (yVal a u + 2) - 2 * (1 - yVal a u) + Rvec a u 1 / (sVal a u * u 1)
  else
    (-sVal a u * (u k) ^ 2 + Rvec a u k) / denomVal a u

lemma Tmap_even {m : ℕ} [NeZero m] (a : ℝ) {u : ZMod m → ℝ} (hu : ∀ k, u (-k) = u k) :
    ∀ k, Tmap a u (-k) = Tmap a u k := by
  intro k
  unfold Tmap
  have h1 : (-k = 1 ∨ -k = -1) ↔ (k = 1 ∨ k = -1) := by
    constructor
    · rintro (h | h)
      · right; exact neg_eq_iff_eq_neg.mp h
      · left; exact neg_inj.mp h
    · rintro (rfl | rfl)
      · right; rfl
      · left; simp
  by_cases hk0 : k = 0
  · simp only [hk0, neg_zero, ↓reduceIte]
  · have hnk0 : -k ≠ 0 := neg_ne_zero.mpr hk0
    by_cases hk1 : k = 1 ∨ k = -1
    · have hnk1 : -k = 1 ∨ -k = -1 := h1.mpr hk1
      simp only [hk0, hnk0, hk1, hnk1, ↓reduceIte]
    · have hnk1 : ¬(-k = 1 ∨ -k = -1) := fun h => hk1 (h1.mp h)
      simp only [hk0, hnk0, hk1, hnk1, ↓reduceIte, hu k, Rvec_even a hu k]

lemma Tmap_fixedPt_eqs {m : ℕ} [NeZero m] (a : ℝ) {u : ZMod m → ℝ}
    (heven : ∀ k, u (-k) = u k)
    (hfix : Tmap a u = u)
    (hp1 : p1Val a ≠ 0)
    (hs : sVal a u ≠ 0)
    (hu1 : u 1 ≠ 0)
    (hden : denomVal a u ≠ 0) :
    (1 + (m : ℝ) * phi a - phi (yVal a u) + p1Val a * u 0 + Rvec a u 0 = 0) ∧
    (∀ k : ZMod m, k ≠ 0 →
      p1Val a * u k + Rvec a u k = sVal a u * (2 * (1 - yVal a u) * u k + (u k) ^ 2)) := by
  constructor
  · have h0 := congrFun hfix 0
    simp only [Tmap, ↓reduceIte] at h0
    have hmul := congrArg (· * p1Val a) h0
    rw [div_mul_cancel₀ _ hp1] at hmul
    linarith
  · intro k hk0
    by_cases hk1 : k = 1 ∨ k = -1
    · have h1_eq : Tmap a u 1 = u 1 := congrFun hfix 1
      have h1_ne0 : (1 : ZMod m) ≠ 0 := by
        rcases hk1 with rfl | rfl
        · exact hk0
        · exact fun h => hk0 (by simp [h])
      simp only [Tmap, h1_ne0, ↓reduceIte, true_or] at h1_eq
      have hy2 : yVal a u + 2 ≠ 0 := by
        intro h; apply hs; simp [sVal, h]
      have h1_res : p1Val a * u 1 + Rvec a u 1 =
          sVal a u * (2 * (1 - yVal a u) * u 1 + (u 1) ^ 2) := by
        have hmul := congrArg (· * (sVal a u * u 1)) h1_eq
        dsimp only [sVal, p1Val] at hmul ⊢
        field_simp [hy2, hu1] at hmul ⊢
        linarith
      rcases hk1 with rfl | rfl
      · exact h1_res
      · rw [heven 1, Rvec_even a heven 1]
        exact h1_res
    · have hk_eq := congrFun hfix k
      simp only [Tmap, hk0, hk1, ↓reduceIte] at hk_eq
      have hmul := congrArg (· * denomVal a u) hk_eq
      rw [div_mul_cancel₀ _ hden] at hmul
      have hden_eq : denomVal a u = -p1Val a + 2 * sVal a u * (1 - yVal a u) := by
        unfold denomVal sVal; ring
      rw [hden_eq] at hmul
      linarith

/-! ### Splitting sums on ZMod m for m ≥ 7 -/

lemma zmod_one_ne_zero {m : ℕ} (hm : 7 ≤ m) : (1 : ZMod m) ≠ 0 := by
  intro h
  have hdvd : m ∣ 1 := (ZMod.natCast_eq_zero_iff 1 m).mp (by simpa using h)
  have := Nat.le_of_dvd (by decide) hdvd
  omega

lemma zmod_one_ne_neg_one {m : ℕ} (hm : 7 ≤ m) : (1 : ZMod m) ≠ -1 := by
  intro h
  have h2 : (2 : ZMod m) = 0 := by
    have : (1 : ZMod m) + 1 = 0 := by
      calc (1 : ZMod m) + 1 = -1 + 1 := by rw [← h]
        _ = 0 := neg_add_cancel 1
    simpa [one_add_one_eq_two] using this
  have hdvd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp (by simpa using h2)
  have := Nat.le_of_dvd (by decide) hdvd
  omega

def tailSet (m : ℕ) [NeZero m] : Finset (ZMod m) :=
  Finset.univ.filter (fun k => k ≠ 0 ∧ k ≠ 1 ∧ k ≠ -1)

lemma sum_split_even {m : ℕ} [NeZero m] (hm : 7 ≤ m) (f : ZMod m → ℝ)
    (heven : ∀ k, f (-k) = f k) :
    ∑ k : ZMod m, f k = f 0 + 2 * f 1 + ∑ k ∈ tailSet m, f k := by
  have h10 : (1 : ZMod m) ≠ 0 := zmod_one_ne_zero hm
  have h1n : (1 : ZMod m) ≠ -1 := zmod_one_ne_neg_one hm
  have hn0 : (-1 : ZMod m) ≠ 0 := neg_ne_zero.mpr h10
  have hdisj : Disjoint ({0, 1, -1} : Finset (ZMod m)) (tailSet m) := by
    rw [Finset.disjoint_left]
    intro x hx hxt
    simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and] at hxt
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hxt.1 rfl
    · exact hxt.2.1 rfl
    · exact hxt.2.2 rfl
  have hunion : ({0, 1, -1} : Finset (ZMod m)) ∪ tailSet m = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, tailSet,
      Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    tauto
  rw [← hunion, Finset.sum_union hdisj]
  have hhead : ∑ k ∈ ({0, 1, -1} : Finset (ZMod m)), f k = f 0 + 2 * f 1 := by
    rw [Finset.sum_insert (by simp [h10.symm, hn0.symm])]
    rw [Finset.sum_insert (by simp [h1n])]
    rw [Finset.sum_singleton, heven 1]
    ring
  rw [hhead]

lemma pair_abs_le_l1Norm {m : ℕ} [NeZero m] {f : ZMod m → ℝ}
    (heven : ∀ k, f (-k) = f k) (k : ZMod m) (hkn : k ≠ -k) :
    2 * |f k| ≤ l1Norm f := by
  unfold l1Norm
  have hsub : ({k, -k} : Finset (ZMod m)) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => |f j|) hsub
    (fun _ _ _ => abs_nonneg _)
  rw [Finset.sum_pair hkn, heven k] at hle
  linarith

/-! ### General Elementary Contraction Theorem for Tmap on B_1(u₀, ρ) -/

def ModeBound {m : ℕ} (ρ : ℝ) (u : ZMod m → ℝ) : Prop :=
  ∀ k : ZMod m, k ≠ 0 → k = -k → |u k| ≤ ρ / 2

lemma abs_le_l1Norm {m : ℕ} [NeZero m] (v : ZMod m → ℝ) (k : ZMod m) :
    |v k| ≤ l1Norm v :=
  Finset.single_le_sum (f := fun j => |v j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)

theorem Tmap_lipschitz_on_ball {m : ℕ} [NeZero m] (hm : 7 ≤ m)
    (a : ℝ) (ha : 1 ≤ a)
    (u₀ : ZMod m → ℝ) (hu₀_even : ∀ k, u₀ (-k) = u₀ k)
    (ρ : ℝ) (_hρ : 0 < ρ)
    (y_lo y_hi U u1_lo u1_hi denom_lo M2 S2_sq R_max R1_twice_max L : ℝ)
    (hylo_ge1 : 1 ≤ y_lo) (hylo_le : y_lo ≤ y_hi)
    (hy_lo_bd : ∀ u, (∀ k, u (-k) = u k) → l1Norm (u - u₀) ≤ ρ → y_lo ≤ yVal a u)
    (hy_hi_bd : ∀ u, (∀ k, u (-k) = u k) → l1Norm (u - u₀) ≤ ρ → yVal a u ≤ y_hi)
    (hU_bd : l1Norm u₀ + ρ ≤ U)
    (hu1_lo_pos : 0 < u1_lo)
    (hu1_lo_bd : u1_lo ≤ |u₀ 1| - ρ / 2)
    (hu1_hi_bd : |u₀ 1| + ρ / 2 ≤ u1_hi)
    (hden_pos : 0 < denom_lo)
    (hden_bd : denom_lo ≤ -p1Val a + (y_hi + 2) * (1 - y_hi))
    (hM2_nn : 0 ≤ M2)
    (hM2_bd : ∀ k ∈ tailSet m, |u₀ k| + ρ / 2 ≤ M2)
    (hS2_bd : M2 * ((∑ k ∈ tailSet m, |u₀ k|) + ρ) ≤ S2_sq)
    (hR_max_bd : (3 * a / (2 * (m : ℝ))) * U ^ 2 + (1 / (2 * (m : ℝ) ^ 2)) * U ^ 3 ≤ R_max)
    (hR1_bd : ∀ v, (∀ k, v (-k) = v k) → l1Norm (v - u₀) ≤ ρ → 2 * |Rvec a v 1| ≤ R1_twice_max)
    (hp1_ge3 : 3 ≤ -p1Val a)
    (hL_bd :
      let s_lo := (y_lo + 2) / 2
      let s_hi := (y_hi + 2) / 2
      let L_s := (1 : ℝ) / (2 * (m : ℝ))
      let L_den := (1 + 2 * y_hi) / (m : ℝ)
      let L_g0m := ((3 * y_hi ^ 2 - 3) / 2) / (m : ℝ)
      let L_R := (3 * a / (2 * (m : ℝ))) * (2 * U) + (1 / (2 * (m : ℝ) ^ 2)) * (3 * U ^ 2)
      let L1_lead := ((3 * a ^ 2 - 3) / (y_lo + 2) ^ 2 + 2) / (m : ℝ)
      let R_w := max ((1 : ℝ) / 3) (max (1 / (s_lo * u1_lo)) (1 / denom_lo))
      let L_comm := L_g0m / (-p1Val a) + 2 * L1_lead +
          R1_twice_max * L_s * u1_hi / (s_lo * u1_lo) ^ 2 +
          L_s * S2_sq / denom_lo +
          (s_hi * S2_sq + R_max) * L_den / denom_lo ^ 2 +
          R_w * L_R
      let L_D1 := R1_twice_max * (s_hi / 2) / (s_lo * u1_lo) ^ 2
      let L_D2 := s_hi * (2 * M2) / denom_lo
      L_comm + max L_D1 L_D2 ≤ L) :
    ∀ u v, (∀ k, u (-k) = u k) → l1Norm (u - u₀) ≤ ρ → ModeBound ρ u →
           (∀ k, v (-k) = v k) → l1Norm (v - u₀) ≤ ρ → ModeBound ρ v →
           l1Norm (Tmap a u - Tmap a v) ≤ L * l1Norm (u - v) := by
  intro u v hu_ev hu_ball hu_self hv_ev hv_ball hv_self
  revert hL_bd
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hp1_pos : 0 < -p1Val a := by linarith only [hp1_ge3]
  have h1n : (1 : ZMod m) ≠ -1 := zmod_one_ne_neg_one hm
  have h10 : (1 : ZMod m) ≠ 0 := zmod_one_ne_zero hm
  set D : ℝ := l1Norm (u - v)
  have hD_nn : 0 ≤ D := l1Norm_nonneg _
  have hu_norm : l1Norm u ≤ U := by
    have h1 : l1Norm u ≤ l1Norm (u - u₀) + l1Norm u₀ := by
      have h := l1Norm_add_le (u - u₀) u₀
      simpa using h
    linarith only [h1, hu_ball, hU_bd]
  have hv_norm : l1Norm v ≤ U := by
    have h1 : l1Norm v ≤ l1Norm (v - u₀) + l1Norm u₀ := by
      have h := l1Norm_add_le (v - u₀) u₀
      simpa using h
    linarith only [h1, hv_ball, hU_bd]
  have hU_nn : 0 ≤ U := le_trans (l1Norm_nonneg u) hu_norm
  set yu := yVal a u
  set yv := yVal a v
  have hyu_lo : y_lo ≤ yu := hy_lo_bd u hu_ev hu_ball
  have hyu_hi : yu ≤ y_hi := hy_hi_bd u hu_ev hu_ball
  have hyv_lo : y_lo ≤ yv := hy_lo_bd v hv_ev hv_ball
  have hyv_hi : yv ≤ y_hi := hy_hi_bd v hv_ev hv_ball
  have hy_diff : |yu - yv| ≤ D / (m : ℝ) := by
    have hsub : yu - yv = (∑ k : ZMod m, (u k - v k)) / (m : ℝ) := by
      dsimp only [yu, yv, yVal, w0Val]
      rw [Finset.sum_sub_distrib]; ring
    rw [hsub, abs_div, abs_of_pos hm_pos]
    exact div_le_div_of_nonneg_right (abs_sum_le_l1Norm (u - v)) hm_pos.le
  set s_lo := (y_lo + 2) / 2
  set s_hi := (y_hi + 2) / 2
  have hs_lo_pos : 0 < s_lo := by dsimp only [s_lo]; linarith only [hylo_ge1]
  have hs_hi_pos : 0 < s_hi := by dsimp only [s_hi]; linarith only [hylo_ge1, hylo_le]
  have hsu_lo : s_lo ≤ sVal a u := by dsimp only [s_lo, sVal]; linarith only [hyu_lo]
  have hsu_hi : sVal a u ≤ s_hi := by dsimp only [s_hi, sVal]; linarith only [hyu_hi]
  have hsv_lo : s_lo ≤ sVal a v := by dsimp only [s_lo, sVal]; linarith only [hyv_lo]
  have hsv_hi : sVal a v ≤ s_hi := by dsimp only [s_hi, sVal]; linarith only [hyv_hi]
  have hs_diff : |sVal a u - sVal a v| ≤ (1 / (2 * (m : ℝ))) * D := by
    have hsub : sVal a u - sVal a v = (yu - yv) / 2 := by dsimp only [sVal, yu, yv]; ring
    rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := div_le_div_of_nonneg_right hy_diff (by norm_num : (0 : ℝ) ≤ 2)
    have h2 : D / (m : ℝ) / 2 = (1 / (2 * (m : ℝ))) * D := by ring
    linarith only [h1, h2]
  have hdenu_lo : denom_lo ≤ denomVal a u := by
    have hquad : (y_hi + 2) * (1 - y_hi) ≤ (yu + 2) * (1 - yu) := by
      nlinarith only [hylo_ge1, hyu_lo, hyu_hi]
    dsimp only [denomVal]; linarith only [hden_bd, hquad]
  have hdenv_lo : denom_lo ≤ denomVal a v := by
    have hquad : (y_hi + 2) * (1 - y_hi) ≤ (yv + 2) * (1 - yv) := by
      nlinarith only [hylo_ge1, hyv_lo, hyv_hi]
    dsimp only [denomVal]; linarith only [hden_bd, hquad]
  have hden_diff : |denomVal a u - denomVal a v| ≤ ((1 + 2 * y_hi) / (m : ℝ)) * D := by
    have hsub : denomVal a u - denomVal a v = (yv - yu) * (1 + yu + yv) := by
      dsimp only [denomVal, yu, yv]; ring
    rw [hsub, abs_mul, abs_sub_comm yv yu]
    have h1 : |1 + yu + yv| ≤ 1 + 2 * y_hi := by
      rw [abs_of_nonneg (by linarith only [hylo_ge1, hyu_lo, hyv_lo])]
      linarith only [hyu_hi, hyv_hi]
    calc |yu - yv| * |1 + yu + yv|
        ≤ (D / (m : ℝ)) * (1 + 2 * y_hi) :=
          mul_le_mul hy_diff h1 (abs_nonneg _) (div_nonneg hD_nn hm_pos.le)
      _ = ((1 + 2 * y_hi) / (m : ℝ)) * D := by ring
  have hphi_diff : |phi yu - phi yv| ≤ (((3 * y_hi ^ 2 - 3) / 2) / (m : ℝ)) * D := by
    have hsub : phi yu - phi yv = (yv - yu) * ((yu ^ 2 + yu * yv + yv ^ 2 - 3) / 2) := by
      unfold phi; ring
    rw [hsub, abs_mul, abs_sub_comm yv yu]
    have h1 : 0 ≤ (yu ^ 2 + yu * yv + yv ^ 2 - 3) / 2 := by
      nlinarith only [hylo_ge1, hyu_lo, hyv_lo]
    have h2 : (yu ^ 2 + yu * yv + yv ^ 2 - 3) / 2 ≤ (3 * y_hi ^ 2 - 3) / 2 := by
      nlinarith only [hylo_ge1, hyu_lo, hyu_hi, hyv_lo, hyv_hi]
    rw [abs_of_nonneg h1]
    calc |yu - yv| * ((yu ^ 2 + yu * yv + yv ^ 2 - 3) / 2)
        ≤ (D / (m : ℝ)) * ((3 * y_hi ^ 2 - 3) / 2) :=
          mul_le_mul hy_diff h2 h1 (div_nonneg hD_nn hm_pos.le)
      _ = (((3 * y_hi ^ 2 - 3) / 2) / (m : ℝ)) * D := by ring
  have hu1_diff0 : 2 * |u 1 - u₀ 1| ≤ ρ := by
    have hev : ∀ k, (u - u₀) (-k) = (u - u₀) k := fun k => by
      simp only [Pi.sub_apply, hu_ev k, hu₀_even k]
    exact (pair_abs_le_l1Norm hev 1 h1n).trans hu_ball
  have hv1_diff0 : 2 * |v 1 - u₀ 1| ≤ ρ := by
    have hev : ∀ k, (v - u₀) (-k) = (v - u₀) k := fun k => by
      simp only [Pi.sub_apply, hv_ev k, hu₀_even k]
    exact (pair_abs_le_l1Norm hev 1 h1n).trans hv_ball
  have hu1_lo' : u1_lo ≤ |u 1| := by
    have h := abs_sub_abs_le_abs_sub (u₀ 1) (u 1); rw [abs_sub_comm] at h
    linarith only [h, hu1_diff0, hu1_lo_bd]
  have hv1_lo' : u1_lo ≤ |v 1| := by
    have h := abs_sub_abs_le_abs_sub (u₀ 1) (v 1); rw [abs_sub_comm] at h
    linarith only [h, hv1_diff0, hu1_lo_bd]
  have hu1_hi' : |u 1| ≤ u1_hi := by
    have h := abs_sub_abs_le_abs_sub (u 1) (u₀ 1)
    linarith only [h, hu1_diff0, hu1_hi_bd]
  have hR_norm_v : l1Norm (Rvec a v) ≤ R_max := by
    have hp2_abs : |p2Val a / (m : ℝ)| = 3 * a / (2 * (m : ℝ)) := by
      dsimp only [p2Val]
      have : -3 * a / 2 / (m : ℝ) = -(3 * a / (2 * (m : ℝ))) := by ring
      rw [this, abs_neg, abs_of_nonneg (by positivity)]
    have hp3_abs : |(-1 / 2 : ℝ) / ((m : ℝ) ^ 2)| = 1 / (2 * (m : ℝ) ^ 2) := by
      have : (-1 / 2 : ℝ) / ((m : ℝ) ^ 2) = -(1 / (2 * (m : ℝ) ^ 2)) := by ring
      rw [this, abs_neg, abs_of_nonneg (by positivity)]
    have hsum : l1Norm (Rvec a v) ≤ (3 * a / (2 * (m : ℝ))) * l1Norm (conv v v) +
        (1 / (2 * (m : ℝ) ^ 2)) * l1Norm (conv (conv v v) v) := by
      unfold l1Norm Rvec
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun k _ => ?_)
      calc |(p2Val a / (m : ℝ)) * conv v v k + ((-1 / 2 : ℝ) / ((m : ℝ) ^ 2)) * conv (conv v v) v k|
          ≤ |(p2Val a / (m : ℝ)) * conv v v k| + |((-1 / 2 : ℝ) / ((m : ℝ) ^ 2)) * conv (conv v v) v k| :=
            abs_add_le _ _
        _ = (3 * a / (2 * (m : ℝ))) * |conv v v k| +
            (1 / (2 * (m : ℝ) ^ 2)) * |conv (conv v v) v k| := by
            rw [abs_mul, abs_mul, hp2_abs, hp3_abs]
    have h2 : l1Norm (conv v v) ≤ U ^ 2 := by
      calc l1Norm (conv v v) ≤ l1Norm v * l1Norm v := l1Norm_conv_le v v
        _ ≤ U * U := mul_le_mul hv_norm hv_norm (l1Norm_nonneg v) hU_nn
        _ = U ^ 2 := by ring
    have h3 : l1Norm (conv (conv v v) v) ≤ U ^ 3 := by
      calc l1Norm (conv (conv v v) v) ≤ l1Norm (conv v v) * l1Norm v := l1Norm_conv_le _ _
        _ ≤ U ^ 2 * U := mul_le_mul h2 hv_norm (l1Norm_nonneg v) (sq_nonneg U)
        _ = U ^ 3 := by ring
    have hc1 : 0 ≤ 3 * a / (2 * (m : ℝ)) := by positivity
    have hc2 : 0 ≤ 1 / (2 * (m : ℝ) ^ 2) := by positivity
    nlinarith only [hsum, h2, h3, hR_max_bd, hc1, hc2]
  have hR_lip : l1Norm (Rvec a u - Rvec a v) ≤
      ((3 * a / (2 * (m : ℝ))) * (2 * U) + (1 / (2 * (m : ℝ) ^ 2)) * (3 * U ^ 2)) * D := by
    have hp2_abs : |p2Val a / (m : ℝ)| = 3 * a / (2 * (m : ℝ)) := by
      dsimp only [p2Val]
      have : -3 * a / 2 / (m : ℝ) = -(3 * a / (2 * (m : ℝ))) := by ring
      rw [this, abs_neg, abs_of_nonneg (by positivity)]
    have hp3_abs : |(-1 / 2 : ℝ) / ((m : ℝ) ^ 2)| = 1 / (2 * (m : ℝ) ^ 2) := by
      have : (-1 / 2 : ℝ) / ((m : ℝ) ^ 2) = -(1 / (2 * (m : ℝ) ^ 2)) := by ring
      rw [this, abs_neg, abs_of_nonneg (by positivity)]
    have hsum : l1Norm (Rvec a u - Rvec a v) ≤
        (3 * a / (2 * (m : ℝ))) * l1Norm (conv u u - conv v v) +
        (1 / (2 * (m : ℝ) ^ 2)) * l1Norm (conv (conv u u) u - conv (conv v v) v) := by
      unfold l1Norm Rvec
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun k _ => ?_)
      have hrew : (p2Val a / (m : ℝ)) * conv u u k + ((-1 / 2 : ℝ) / ((m : ℝ) ^ 2)) * conv (conv u u) u k -
          ((p2Val a / (m : ℝ)) * conv v v k + ((-1 / 2 : ℝ) / ((m : ℝ) ^ 2)) * conv (conv v v) v k) =
          (p2Val a / (m : ℝ)) * (conv u u k - conv v v k) +
          ((-1 / 2 : ℝ) / ((m : ℝ) ^ 2)) * (conv (conv u u) u k - conv (conv v v) v k) := by ring
      simp only [Pi.sub_apply]
      rw [hrew]
      calc |(p2Val a / (m : ℝ)) * (conv u u k - conv v v k) +
            ((-1 / 2 : ℝ) / ((m : ℝ) ^ 2)) * (conv (conv u u) u k - conv (conv v v) v k)|
          ≤ |(p2Val a / (m : ℝ)) * (conv u u k - conv v v k)| +
            |((-1 / 2 : ℝ) / ((m : ℝ) ^ 2)) * (conv (conv u u) u k - conv (conv v v) v k)| :=
            abs_add_le _ _
        _ = (3 * a / (2 * (m : ℝ))) * |conv u u k - conv v v k| +
            (1 / (2 * (m : ℝ) ^ 2)) * |conv (conv u u) u k - conv (conv v v) v k| := by
            rw [abs_mul, abs_mul, hp2_abs, hp3_abs]
    have h2 : l1Norm (conv u u - conv v v) ≤ 2 * U * D := by
      calc l1Norm (conv u u - conv v v)
          ≤ (l1Norm u + l1Norm v) * D := l1Norm_conv_sq_sub_le u v
        _ ≤ (2 * U) * D := mul_le_mul_of_nonneg_right (by linarith only [hu_norm, hv_norm]) hD_nn
    have h3 : l1Norm (conv (conv u u) u - conv (conv v v) v) ≤ 3 * U ^ 2 * D := by
      have hsq : l1Norm u ^ 2 + l1Norm u * l1Norm v + l1Norm v ^ 2 ≤ 3 * U ^ 2 := by
        have h1' : l1Norm u ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (l1Norm_nonneg u) hu_norm 2
        have h2' : l1Norm u * l1Norm v ≤ U ^ 2 := by
          have hm' := mul_le_mul hu_norm hv_norm (l1Norm_nonneg v) hU_nn
          linarith only [hm', show U * U = U ^ 2 by ring]
        have h3' : l1Norm v ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (l1Norm_nonneg v) hv_norm 2
        linarith only [h1', h2', h3']
      calc l1Norm (conv (conv u u) u - conv (conv v v) v)
          ≤ (l1Norm u ^ 2 + l1Norm u * l1Norm v + l1Norm v ^ 2) * D := l1Norm_conv_cube_sub_le u v
        _ ≤ (3 * U ^ 2) * D := mul_le_mul_of_nonneg_right hsq hD_nn
    have hc1 : 0 ≤ 3 * a / (2 * (m : ℝ)) := by positivity
    have hc2 : 0 ≤ 1 / (2 * (m : ℝ) ^ 2) := by positivity
    nlinarith only [hsum, h2, h3, hc1, hc2]
  -- Split D = D0 + D1 + D2
  set D0 := |u 0 - v 0|
  set D1 := 2 * |u 1 - v 1|
  set D2 := ∑ k ∈ tailSet m, |u k - v k|
  have hD_split : D = D0 + D1 + D2 := by
    have hev : ∀ k, |(u - v) (-k)| = |(u - v) k| := fun k => by simp [hu_ev k, hv_ev k]
    exact sum_split_even hm (fun k => |(u - v) k|) hev
  have hD0_nn : 0 ≤ D0 := abs_nonneg _
  have hD1_nn : 0 ≤ D1 := by positivity
  have hD2_nn : 0 ≤ D2 := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  set Rdiff0 := |Rvec a u 0 - Rvec a v 0|
  set Rdiff1 := 2 * |Rvec a u 1 - Rvec a v 1|
  set Rdiff2 := ∑ k ∈ tailSet m, |Rvec a u k - Rvec a v k|
  have hRdiff_split : l1Norm (Rvec a u - Rvec a v) = Rdiff0 + Rdiff1 + Rdiff2 := by
    have hev : ∀ k, |(Rvec a u - Rvec a v) (-k)| = |(Rvec a u - Rvec a v) k| := fun k => by
      simp [Rvec_even a hu_ev k, Rvec_even a hv_ev k]
    exact sum_split_even hm (fun k => |(Rvec a u - Rvec a v) k|) hev
  have hRdiff0_nn : 0 ≤ Rdiff0 := abs_nonneg _
  have hRdiff1_nn : 0 ≤ Rdiff1 := by positivity
  have hRdiff2_nn : 0 ≤ Rdiff2 := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  -- Piece 0
  have hP0 : |Tmap a u 0 - Tmap a v 0| ≤
      (((3 * y_hi ^ 2 - 3) / 2) / (m : ℝ)) / (-p1Val a) * D + (1 / 3 : ℝ) * Rdiff0 := by
    have hsub : Tmap a u 0 - Tmap a v 0 =
        ((phi yu - phi yv) - (Rvec a u 0 - Rvec a v 0)) / p1Val a := by
      simp only [Tmap, ↓reduceIte, yu, yv]; ring
    rw [hsub, abs_div, abs_of_neg (by linarith only [hp1_pos] : p1Val a < 0)]
    have htri : |(phi yu - phi yv) - (Rvec a u 0 - Rvec a v 0)| ≤ |phi yu - phi yv| + Rdiff0 := by
      simpa [Rdiff0] using abs_sub (phi yu - phi yv) (Rvec a u 0 - Rvec a v 0)
    have hdiv := div_le_div_of_nonneg_right htri hp1_pos.le
    rw [add_div] at hdiv
    have h1 : |phi yu - phi yv| / (-p1Val a) ≤
        (((3 * y_hi ^ 2 - 3) / 2) / (m : ℝ)) / (-p1Val a) * D := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hphi_diff hp1_pos.le
    have h2 : Rdiff0 / (-p1Val a) ≤ (1 / 3 : ℝ) * Rdiff0 := by
      rw [div_eq_mul_inv, mul_comm]
      have hinv : (-p1Val a)⁻¹ ≤ 1 / 3 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) hp1_ge3
      exact mul_le_mul_of_nonneg_right hinv hRdiff0_nn
    linarith only [hdiv, h1, h2]
  -- Piece 1
  have hP1 : 2 * |Tmap a u 1 - Tmap a v 1| ≤
      2 * (((3 * a ^ 2 - 3) / (y_lo + 2) ^ 2 + 2) / (m : ℝ)) * D +
      (R1_twice_max * (1 / (2 * (m : ℝ))) * u1_hi / (s_lo * u1_lo) ^ 2) * D +
      (R1_twice_max * (s_hi / 2) / (s_lo * u1_lo) ^ 2) * D1 +
      (1 / (s_lo * u1_lo)) * Rdiff1 := by
    have hrew : Tmap a u 1 - Tmap a v 1 =
        (((3 - 3 * a ^ 2) / (yu + 2) - 2 * (1 - yu)) -
         ((3 - 3 * a ^ 2) / (yv + 2) - 2 * (1 - yv))) +
        (Rvec a u 1 / (sVal a u * u 1) - Rvec a v 1 / (sVal a v * v 1)) := by
      simp only [Tmap, h10, ↓reduceIte, true_or, yu, yv]; ring
    rw [hrew]
    have htri := abs_add_le
      (((3 - 3 * a ^ 2) / (yu + 2) - 2 * (1 - yu)) - ((3 - 3 * a ^ 2) / (yv + 2) - 2 * (1 - yv)))
      (Rvec a u 1 / (sVal a u * u 1) - Rvec a v 1 / (sVal a v * v 1))
    have hlead : |((3 - 3 * a ^ 2) / (yu + 2) - 2 * (1 - yu)) -
        ((3 - 3 * a ^ 2) / (yv + 2) - 2 * (1 - yv))| ≤
        (((3 * a ^ 2 - 3) / (y_lo + 2) ^ 2 + 2) / (m : ℝ)) * D := by
      have hyu2 : 0 < yu + 2 := by linarith only [hylo_ge1, hyu_lo]
      have hyv2 : 0 < yv + 2 := by linarith only [hylo_ge1, hyv_lo]
      have hyl2 : 0 < y_lo + 2 := by linarith only [hylo_ge1]
      have hfac : ((3 - 3 * a ^ 2) / (yu + 2) - 2 * (1 - yu)) -
          ((3 - 3 * a ^ 2) / (yv + 2) - 2 * (1 - yv)) =
          (yu - yv) * ((3 * a ^ 2 - 3) / ((yu + 2) * (yv + 2)) + 2) := by
        field_simp [hyu2.ne', hyv2.ne']; ring
      rw [hfac, abs_mul]
      have hpos_fac : 0 ≤ (3 * a ^ 2 - 3) / ((yu + 2) * (yv + 2)) + 2 := by
        have : 0 ≤ 3 * a ^ 2 - 3 := by nlinarith only [ha]
        positivity
      rw [abs_of_nonneg hpos_fac]
      have hle_fac : (3 * a ^ 2 - 3) / ((yu + 2) * (yv + 2)) + 2 ≤
          (3 * a ^ 2 - 3) / (y_lo + 2) ^ 2 + 2 := by
        have hnum : 0 ≤ 3 * a ^ 2 - 3 := by nlinarith only [ha]
        have hden : (y_lo + 2) ^ 2 ≤ (yu + 2) * (yv + 2) := by
          nlinarith only [hylo_ge1, hyu_lo, hyv_lo]
        have := div_le_div_of_nonneg_left hnum (sq_pos_of_pos hyl2) hden
        linarith only [this]
      calc |yu - yv| * ((3 * a ^ 2 - 3) / ((yu + 2) * (yv + 2)) + 2)
          ≤ (D / (m : ℝ)) * ((3 * a ^ 2 - 3) / (y_lo + 2) ^ 2 + 2) :=
            mul_le_mul hy_diff hle_fac hpos_fac (div_nonneg hD_nn hm_pos.le)
        _ = (((3 * a ^ 2 - 3) / (y_lo + 2) ^ 2 + 2) / (m : ℝ)) * D := by ring
    have hsu_ge : s_lo * u1_lo ≤ |sVal a u * u 1| := by
      rw [abs_mul, abs_of_pos (by linarith only [hs_lo_pos, hsu_lo] : 0 < sVal a u)]
      exact mul_le_mul hsu_lo hu1_lo' hu1_lo_pos.le (by linarith only [hs_lo_pos, hsu_lo])
    have hsv_ge : s_lo * u1_lo ≤ |sVal a v * v 1| := by
      rw [abs_mul, abs_of_pos (by linarith only [hs_lo_pos, hsv_lo] : 0 < sVal a v)]
      exact mul_le_mul hsv_lo hv1_lo' hu1_lo_pos.le (by linarith only [hs_lo_pos, hsv_lo])
    have hsu_ne : sVal a u * u 1 ≠ 0 := abs_pos.mp (lt_of_lt_of_le (mul_pos hs_lo_pos hu1_lo_pos) hsu_ge)
    have hsv_ne : sVal a v * v 1 ≠ 0 := abs_pos.mp (lt_of_lt_of_le (mul_pos hs_lo_pos hu1_lo_pos) hsv_ge)
    have hq_rew : Rvec a u 1 / (sVal a u * u 1) - Rvec a v 1 / (sVal a v * v 1) =
        (Rvec a u 1 - Rvec a v 1) / (sVal a u * u 1) +
        Rvec a v 1 * ((sVal a v - sVal a u) * u 1 + sVal a v * (v 1 - u 1)) /
          ((sVal a u * u 1) * (sVal a v * v 1)) := by
      have h1' := left_ne_zero_of_mul hsu_ne
      have h2' := right_ne_zero_of_mul hsu_ne
      have h3' := left_ne_zero_of_mul hsv_ne
      have h4' := right_ne_zero_of_mul hsv_ne
      field_simp [h1', h2', h3', h4']; ring
    have hprod_ge : (s_lo * u1_lo) ^ 2 ≤ |(sVal a u * u 1) * (sVal a v * v 1)| := by
      rw [abs_mul, sq]
      exact mul_le_mul hsu_ge hsv_ge (mul_pos hs_lo_pos hu1_lo_pos).le (abs_nonneg _)
    have hq1 : |(Rvec a u 1 - Rvec a v 1) / (sVal a u * u 1)| ≤
        |Rvec a u 1 - Rvec a v 1| / (s_lo * u1_lo) := by
      rw [abs_div]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hs_lo_pos hu1_lo_pos) hsu_ge
    have hq2 : |Rvec a v 1 * ((sVal a v - sVal a u) * u 1 + sVal a v * (v 1 - u 1)) /
        ((sVal a u * u 1) * (sVal a v * v 1))| ≤
        |Rvec a v 1| * ((1 / (2 * (m : ℝ))) * D * u1_hi + s_hi * |u 1 - v 1|) / (s_lo * u1_lo) ^ 2 := by
      rw [abs_div, abs_mul]
      have hnum : |(sVal a v - sVal a u) * u 1 + sVal a v * (v 1 - u 1)| ≤
          (1 / (2 * (m : ℝ))) * D * u1_hi + s_hi * |u 1 - v 1| := by
        calc |(sVal a v - sVal a u) * u 1 + sVal a v * (v 1 - u 1)|
            ≤ |(sVal a v - sVal a u) * u 1| + |sVal a v * (v 1 - u 1)| := abs_add_le _ _
          _ = |sVal a u - sVal a v| * |u 1| + sVal a v * |u 1 - v 1| := by
              rw [abs_mul, abs_mul, abs_sub_comm (sVal a v), abs_sub_comm (v 1),
                abs_of_pos (by linarith only [hs_lo_pos, hsv_lo] : 0 < sVal a v)]
          _ ≤ (1 / (2 * (m : ℝ))) * D * u1_hi + s_hi * |u 1 - v 1| := by
              have ha' := mul_le_mul hs_diff hu1_hi' (abs_nonneg _) (by positivity)
              have hb' := mul_le_mul_of_nonneg_right hsv_hi (abs_nonneg (u 1 - v 1))
              linarith only [ha', hb']
      have hmul_num := mul_le_mul_of_nonneg_left hnum (abs_nonneg (Rvec a v 1))
      calc |Rvec a v 1| * |(sVal a v - sVal a u) * u 1 + sVal a v * (v 1 - u 1)| /
              |(sVal a u * u 1) * (sVal a v * v 1)|
          ≤ |Rvec a v 1| * ((1 / (2 * (m : ℝ))) * D * u1_hi + s_hi * |u 1 - v 1|) /
              |(sVal a u * u 1) * (sVal a v * v 1)| :=
            div_le_div_of_nonneg_right hmul_num (abs_nonneg _)
        _ ≤ |Rvec a v 1| * ((1 / (2 * (m : ℝ))) * D * u1_hi + s_hi * |u 1 - v 1|) /
              (s_lo * u1_lo) ^ 2 :=
            div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (by
              have : 0 ≤ u1_hi := le_trans (abs_nonneg _) hu1_hi'; positivity))
              (sq_pos_of_pos (mul_pos hs_lo_pos hu1_lo_pos)) hprod_ge
    have hR1v : 2 * |Rvec a v 1| ≤ R1_twice_max := hR1_bd v hv_ev hv_ball
    have hq_tot : 2 * |Rvec a u 1 / (sVal a u * u 1) - Rvec a v 1 / (sVal a v * v 1)| ≤
        (R1_twice_max * (1 / (2 * (m : ℝ))) * u1_hi / (s_lo * u1_lo) ^ 2) * D +
        (R1_twice_max * (s_hi / 2) / (s_lo * u1_lo) ^ 2) * D1 +
        (1 / (s_lo * u1_lo)) * Rdiff1 := by
      rw [hq_rew]
      have hqt := abs_add_le ((Rvec a u 1 - Rvec a v 1) / (sVal a u * u 1))
        (Rvec a v 1 * ((sVal a v - sVal a u) * u 1 + sVal a v * (v 1 - u 1)) /
          ((sVal a u * u 1) * (sVal a v * v 1)))
      have hden_pos2 : 0 < (s_lo * u1_lo) ^ 2 := sq_pos_of_pos (mul_pos hs_lo_pos hu1_lo_pos)
      have h2q2 : 2 * (|Rvec a v 1| * ((1 / (2 * (m : ℝ))) * D * u1_hi + s_hi * |u 1 - v 1|) /
          (s_lo * u1_lo) ^ 2) ≤
          (R1_twice_max * (1 / (2 * (m : ℝ))) * u1_hi / (s_lo * u1_lo) ^ 2) * D +
          (R1_twice_max * (s_hi / 2) / (s_lo * u1_lo) ^ 2) * D1 := by
        have hfac : 2 * (|Rvec a v 1| * ((1 / (2 * (m : ℝ))) * D * u1_hi + s_hi * |u 1 - v 1|) /
            (s_lo * u1_lo) ^ 2) =
            (2 * |Rvec a v 1|) * ((1 / (2 * (m : ℝ))) * D * u1_hi + (s_hi / 2) * D1) /
            (s_lo * u1_lo) ^ 2 := by dsimp only [D1]; ring
        rw [hfac]
        have hrhs : (R1_twice_max * (1 / (2 * (m : ℝ))) * u1_hi / (s_lo * u1_lo) ^ 2) * D +
            (R1_twice_max * (s_hi / 2) / (s_lo * u1_lo) ^ 2) * D1 =
            R1_twice_max * ((1 / (2 * (m : ℝ))) * D * u1_hi + (s_hi / 2) * D1) /
            (s_lo * u1_lo) ^ 2 := by ring
        rw [hrhs]
        have hbr_nn : 0 ≤ (1 / (2 * (m : ℝ))) * D * u1_hi + (s_hi / 2) * D1 := by
          have : 0 ≤ u1_hi := le_trans (abs_nonneg _) hu1_hi'; positivity
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hR1v hbr_nn) hden_pos2.le
      have h2q1 : 2 * (|Rvec a u 1 - Rvec a v 1| / (s_lo * u1_lo)) =
          (1 / (s_lo * u1_lo)) * Rdiff1 := by dsimp only [Rdiff1]; ring
      linarith only [hqt, hq1, hq2, h2q1, h2q2]
    linarith only [htri, hlead, hq_tot]
  -- Piece >= 2
  have htail_uk : ∀ k ∈ tailSet m, |u k| ≤ M2 := by
    intro k hk
    by_cases hke : k = -k
    · have h := hu_self k (Finset.mem_filter.mp hk).2.1 hke
      linarith only [h, hM2_bd k hk, abs_nonneg (u₀ k)]
    · have hev : ∀ j, (u - u₀) (-j) = (u - u₀) j := fun j => by
        simp only [Pi.sub_apply, hu_ev j, hu₀_even j]
      have hdiff : 2 * |u k - u₀ k| ≤ ρ := (pair_abs_le_l1Norm hev k hke).trans hu_ball
      linarith only [hdiff, abs_sub_abs_le_abs_sub (u k) (u₀ k), hM2_bd k hk]
  have htail_vk : ∀ k ∈ tailSet m, |v k| ≤ M2 := by
    intro k hk
    by_cases hke : k = -k
    · have h := hv_self k (Finset.mem_filter.mp hk).2.1 hke
      linarith only [h, hM2_bd k hk, abs_nonneg (u₀ k)]
    · have hev : ∀ j, (v - u₀) (-j) = (v - u₀) j := fun j => by
        simp only [Pi.sub_apply, hv_ev j, hu₀_even j]
      have hdiff : 2 * |v k - u₀ k| ≤ ρ := (pair_abs_le_l1Norm hev k hke).trans hv_ball
      linarith only [hdiff, abs_sub_abs_le_abs_sub (v k) (u₀ k), hM2_bd k hk]
  have htail_vsum : ∑ k ∈ tailSet m, |v k| ≤ (∑ k ∈ tailSet m, |u₀ k|) + ρ := by
    have h1 : ∑ k ∈ tailSet m, |v k| ≤ (∑ k ∈ tailSet m, |u₀ k|) + ∑ k ∈ tailSet m, |v k - u₀ k| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun k _ => ?_)
      have h := abs_sub_abs_le_abs_sub (v k) (u₀ k); linarith only [h]
    have h2 : ∑ k ∈ tailSet m, |v k - u₀ k| ≤ l1Norm (v - u₀) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
    linarith only [h1, h2, hv_ball]
  have htail_vsq : ∑ k ∈ tailSet m, (v k) ^ 2 ≤ S2_sq := by
    have h1 : ∑ k ∈ tailSet m, (v k) ^ 2 ≤ M2 * ∑ k ∈ tailSet m, |v k| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun k hk => ?_)
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right (htail_vk k hk) (abs_nonneg _)
    have h2 : M2 * ∑ k ∈ tailSet m, |v k| ≤ M2 * ((∑ k ∈ tailSet m, |u₀ k|) + ρ) :=
      mul_le_mul_of_nonneg_left htail_vsum hM2_nn
    linarith only [h1, h2, hS2_bd]
  have hP2 : ∑ k ∈ tailSet m, |Tmap a u k - Tmap a v k| ≤
      ((1 / (2 * (m : ℝ))) * S2_sq / denom_lo) * D +
      (s_hi * (2 * M2) / denom_lo) * D2 +
      ((s_hi * S2_sq + R_max) * ((1 + 2 * y_hi) / (m : ℝ)) / denom_lo ^ 2) * D +
      (1 / denom_lo) * Rdiff2 := by
    have hdenu_pos : 0 < denomVal a u := lt_of_lt_of_le hden_pos hdenu_lo
    have hdenv_pos : 0 < denomVal a v := lt_of_lt_of_le hden_pos hdenv_lo
    have hterm : ∀ k ∈ tailSet m, |Tmap a u k - Tmap a v k| ≤
        ((1 / (2 * (m : ℝ))) * D * (v k) ^ 2 + s_hi * (2 * M2) * |u k - v k| +
          |Rvec a u k - Rvec a v k|) / denom_lo +
        (s_hi * (v k) ^ 2 + |Rvec a v k|) * (((1 + 2 * y_hi) / (m : ℝ)) * D) / denom_lo ^ 2 := by
      intro k hk
      have hk_mem := (Finset.mem_filter.mp hk).2
      have hk0 : k ≠ 0 := hk_mem.1
      have hk1 : ¬(k = 1 ∨ k = -1) := by
        rintro (rfl | rfl)
        · exact hk_mem.2.1 rfl
        · exact hk_mem.2.2 rfl
      have hrew : Tmap a u k - Tmap a v k =
          ((-sVal a u * (u k) ^ 2 + Rvec a u k) - (-sVal a v * (v k) ^ 2 + Rvec a v k)) / denomVal a u +
          (-sVal a v * (v k) ^ 2 + Rvec a v k) * (denomVal a v - denomVal a u) /
            (denomVal a u * denomVal a v) := by
        simp only [Tmap, hk0, hk1, ↓reduceIte]
        field_simp [hdenu_pos.ne', hdenv_pos.ne']; ring
      rw [hrew]
      have htri := abs_add_le
        (((-sVal a u * (u k) ^ 2 + Rvec a u k) - (-sVal a v * (v k) ^ 2 + Rvec a v k)) / denomVal a u)
        ((-sVal a v * (v k) ^ 2 + Rvec a v k) * (denomVal a v - denomVal a u) /
          (denomVal a u * denomVal a v))
      have hA : |((-sVal a u * (u k) ^ 2 + Rvec a u k) - (-sVal a v * (v k) ^ 2 + Rvec a v k)) / denomVal a u| ≤
          ((1 / (2 * (m : ℝ))) * D * (v k) ^ 2 + s_hi * (2 * M2) * |u k - v k| +
            |Rvec a u k - Rvec a v k|) / denom_lo := by
        rw [abs_div, abs_of_pos hdenu_pos]
        have hnum_rew : (-sVal a u * (u k) ^ 2 + Rvec a u k) - (-sVal a v * (v k) ^ 2 + Rvec a v k) =
            (sVal a v - sVal a u) * (v k) ^ 2 + (-sVal a u) * ((u k - v k) * (u k + v k)) +
            (Rvec a u k - Rvec a v k) := by ring
        have hnum_le : |(-sVal a u * (u k) ^ 2 + Rvec a u k) - (-sVal a v * (v k) ^ 2 + Rvec a v k)| ≤
            (1 / (2 * (m : ℝ))) * D * (v k) ^ 2 + s_hi * (2 * M2) * |u k - v k| +
            |Rvec a u k - Rvec a v k| := by
          rw [hnum_rew]
          have h1 := abs_add_le ((sVal a v - sVal a u) * (v k) ^ 2 + (-sVal a u) * ((u k - v k) * (u k + v k)))
            (Rvec a u k - Rvec a v k)
          have h2 := abs_add_le ((sVal a v - sVal a u) * (v k) ^ 2) ((-sVal a u) * ((u k - v k) * (u k + v k)))
          have hp1 : |(sVal a v - sVal a u) * (v k) ^ 2| ≤ (1 / (2 * (m : ℝ))) * D * (v k) ^ 2 := by
            rw [abs_mul, abs_sub_comm, abs_of_nonneg (sq_nonneg (v k))]
            exact mul_le_mul_of_nonneg_right hs_diff (sq_nonneg _)
          have hp2 : |(-sVal a u) * ((u k - v k) * (u k + v k))| ≤ s_hi * (2 * M2) * |u k - v k| := by
            rw [abs_mul, abs_neg, abs_of_pos (by linarith only [hs_lo_pos, hsu_lo] : 0 < sVal a u), abs_mul]
            have huv : |u k + v k| ≤ 2 * M2 := by
              have h := abs_add_le (u k) (v k)
              have hu' := htail_uk k hk
              have hv' := htail_vk k hk
              linarith only [h, hu', hv']
            have hmul : sVal a u * (|u k - v k| * |u k + v k|) ≤ s_hi * (|u k - v k| * (2 * M2)) := by
              have h1' : |u k - v k| * |u k + v k| ≤ |u k - v k| * (2 * M2) :=
                mul_le_mul_of_nonneg_left huv (abs_nonneg _)
              exact mul_le_mul hsu_hi h1' (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hs_hi_pos.le
            linarith only [hmul, show s_hi * (|u k - v k| * (2 * M2)) = s_hi * (2 * M2) * |u k - v k| by ring]
          linarith only [h1, h2, hp1, hp2]
        calc |(-sVal a u * (u k) ^ 2 + Rvec a u k) - (-sVal a v * (v k) ^ 2 + Rvec a v k)| / denomVal a u
            ≤ ((1 / (2 * (m : ℝ))) * D * (v k) ^ 2 + s_hi * (2 * M2) * |u k - v k| +
                |Rvec a u k - Rvec a v k|) / denomVal a u :=
              div_le_div_of_nonneg_right hnum_le hdenu_pos.le
          _ ≤ ((1 / (2 * (m : ℝ))) * D * (v k) ^ 2 + s_hi * (2 * M2) * |u k - v k| +
                |Rvec a u k - Rvec a v k|) / denom_lo :=
              div_le_div_of_nonneg_left
                (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by positivity) hD_nn) (sq_nonneg _))
                  (mul_nonneg (mul_nonneg hs_hi_pos.le (mul_nonneg (by norm_num) hM2_nn)) (abs_nonneg _)))
                  (abs_nonneg _))
                hden_pos hdenu_lo
      have hB : |(-sVal a v * (v k) ^ 2 + Rvec a v k) * (denomVal a v - denomVal a u) /
          (denomVal a u * denomVal a v)| ≤
          (s_hi * (v k) ^ 2 + |Rvec a v k|) * (((1 + 2 * y_hi) / (m : ℝ)) * D) / denom_lo ^ 2 := by
        rw [abs_div, abs_mul, abs_of_pos (mul_pos hdenu_pos hdenv_pos), abs_sub_comm (denomVal a v)]
        have hnum1 : |-sVal a v * (v k) ^ 2 + Rvec a v k| ≤ s_hi * (v k) ^ 2 + |Rvec a v k| := by
          calc |-sVal a v * (v k) ^ 2 + Rvec a v k|
              ≤ |-sVal a v * (v k) ^ 2| + |Rvec a v k| := abs_add_le _ _
            _ = sVal a v * (v k) ^ 2 + |Rvec a v k| := by
                rw [abs_mul, abs_neg, abs_of_pos (by linarith only [hs_lo_pos, hsv_lo] : 0 < sVal a v), abs_of_nonneg (sq_nonneg _)]
            _ ≤ s_hi * (v k) ^ 2 + |Rvec a v k| := by
                have h := mul_le_mul_of_nonneg_right hsv_hi (sq_nonneg (v k)); linarith only [h]
        have hsR_nn : 0 ≤ s_hi * (v k) ^ 2 + |Rvec a v k| :=
          add_nonneg (mul_nonneg hs_hi_pos.le (sq_nonneg _)) (abs_nonneg _)
        have hnum : |-sVal a v * (v k) ^ 2 + Rvec a v k| * |denomVal a u - denomVal a v| ≤
            (s_hi * (v k) ^ 2 + |Rvec a v k|) * (((1 + 2 * y_hi) / (m : ℝ)) * D) :=
          mul_le_mul hnum1 hden_diff (abs_nonneg _) hsR_nn
        have hden_ge : denom_lo ^ 2 ≤ denomVal a u * denomVal a v := by
          rw [sq]; exact mul_le_mul hdenu_lo hdenv_lo hden_pos.le hdenu_pos.le
        have h12y_nn : 0 ≤ ((1 + 2 * y_hi) / (m : ℝ)) * D :=
          mul_nonneg (div_nonneg (by linarith only [hylo_ge1, hylo_le]) hm_pos.le) hD_nn
        calc |-sVal a v * (v k) ^ 2 + Rvec a v k| * |denomVal a u - denomVal a v| /
                (denomVal a u * denomVal a v)
            ≤ (s_hi * (v k) ^ 2 + |Rvec a v k|) * (((1 + 2 * y_hi) / (m : ℝ)) * D) /
                (denomVal a u * denomVal a v) :=
              div_le_div_of_nonneg_right hnum (mul_pos hdenu_pos hdenv_pos).le
          _ ≤ (s_hi * (v k) ^ 2 + |Rvec a v k|) * (((1 + 2 * y_hi) / (m : ℝ)) * D) / denom_lo ^ 2 :=
              div_le_div_of_nonneg_left (mul_nonneg hsR_nn h12y_nn) (sq_pos_of_pos hden_pos) hden_ge
      linarith only [htri, hA, hB]
    have hsum := Finset.sum_le_sum hterm
    have hsum_R : ∑ k ∈ tailSet m, |Rvec a v k| ≤ R_max :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)).trans
        hR_norm_v
    have hsum_eval :
        ∑ k ∈ tailSet m,
          (((1 / (2 * (m : ℝ))) * D * (v k) ^ 2 + s_hi * (2 * M2) * |u k - v k| +
            |Rvec a u k - Rvec a v k|) / denom_lo +
          (s_hi * (v k) ^ 2 + |Rvec a v k|) * (((1 + 2 * y_hi) / (m : ℝ)) * D) / denom_lo ^ 2) =
        ((1 / (2 * (m : ℝ))) * D * (∑ k ∈ tailSet m, (v k) ^ 2) +
          s_hi * (2 * M2) * D2 + Rdiff2) / denom_lo +
        (s_hi * (∑ k ∈ tailSet m, (v k) ^ 2) + ∑ k ∈ tailSet m, |Rvec a v k|) *
          (((1 + 2 * y_hi) / (m : ℝ)) * D) / denom_lo ^ 2 := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul,
        D2, Rdiff2]
    rw [hsum_eval] at hsum
    have h1 : ((1 / (2 * (m : ℝ))) * D * (∑ k ∈ tailSet m, (v k) ^ 2) +
          s_hi * (2 * M2) * D2 + Rdiff2) / denom_lo ≤
        ((1 / (2 * (m : ℝ))) * S2_sq / denom_lo) * D +
        (s_hi * (2 * M2) / denom_lo) * D2 + (1 / denom_lo) * Rdiff2 := by
      have hnum : (1 / (2 * (m : ℝ))) * D * (∑ k ∈ tailSet m, (v k) ^ 2) ≤
          (1 / (2 * (m : ℝ))) * D * S2_sq :=
        mul_le_mul_of_nonneg_left htail_vsq (by positivity)
      have hdiv := div_le_div_of_nonneg_right (by linarith only [hnum] :
        (1 / (2 * (m : ℝ))) * D * (∑ k ∈ tailSet m, (v k) ^ 2) + s_hi * (2 * M2) * D2 + Rdiff2 ≤
        (1 / (2 * (m : ℝ))) * D * S2_sq + s_hi * (2 * M2) * D2 + Rdiff2) hden_pos.le
      have heq : ((1 / (2 * (m : ℝ))) * D * S2_sq + s_hi * (2 * M2) * D2 + Rdiff2) / denom_lo =
          ((1 / (2 * (m : ℝ))) * S2_sq / denom_lo) * D +
          (s_hi * (2 * M2) / denom_lo) * D2 + (1 / denom_lo) * Rdiff2 := by ring
      linarith only [hdiv, heq]
    have h2 : (s_hi * (∑ k ∈ tailSet m, (v k) ^ 2) + ∑ k ∈ tailSet m, |Rvec a v k|) *
          (((1 + 2 * y_hi) / (m : ℝ)) * D) / denom_lo ^ 2 ≤
        ((s_hi * S2_sq + R_max) * ((1 + 2 * y_hi) / (m : ℝ)) / denom_lo ^ 2) * D := by
      have hbr : s_hi * (∑ k ∈ tailSet m, (v k) ^ 2) + ∑ k ∈ tailSet m, |Rvec a v k| ≤
          s_hi * S2_sq + R_max := by
        have hm' := mul_le_mul_of_nonneg_left htail_vsq hs_hi_pos.le
        linarith only [hm', hsum_R]
      have hfac_nn : 0 ≤ ((1 + 2 * y_hi) / (m : ℝ)) * D :=
        mul_nonneg (div_nonneg (by linarith only [hylo_ge1, hylo_le]) hm_pos.le) hD_nn
      have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbr hfac_nn) (sq_nonneg denom_lo)
      have heq : (s_hi * S2_sq + R_max) * (((1 + 2 * y_hi) / (m : ℝ)) * D) / denom_lo ^ 2 =
          ((s_hi * S2_sq + R_max) * ((1 + 2 * y_hi) / (m : ℝ)) / denom_lo ^ 2) * D := by ring
      linarith only [hdiv, heq]
    linarith only [hsum, h1, h2]
  -- Combine all three pieces
  have hT_split : l1Norm (Tmap a u - Tmap a v) =
      |Tmap a u 0 - Tmap a v 0| + 2 * |Tmap a u 1 - Tmap a v 1| +
      ∑ k ∈ tailSet m, |Tmap a u k - Tmap a v k| := by
    have hev : ∀ k, |(Tmap a u - Tmap a v) (-k)| = |(Tmap a u - Tmap a v) k| := fun k => by
      simp only [Pi.sub_apply, Tmap_even a hu_ev k, Tmap_even a hv_ev k]
    exact sum_split_even hm (fun k => |(Tmap a u - Tmap a v) k|) hev
  set R_w := max ((1 : ℝ) / 3) (max (1 / (s_lo * u1_lo)) (1 / denom_lo))
  have hRw_nn : 0 ≤ R_w := le_trans (by norm_num) (le_max_left _ _)
  have hR_comb : (1 / 3 : ℝ) * Rdiff0 + (1 / (s_lo * u1_lo)) * Rdiff1 + (1 / denom_lo) * Rdiff2 ≤
      R_w * (((3 * a / (2 * (m : ℝ))) * (2 * U) + (1 / (2 * (m : ℝ) ^ 2)) * (3 * U ^ 2)) * D) := by
    have h1 : (1 / 3 : ℝ) * Rdiff0 ≤ R_w * Rdiff0 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hRdiff0_nn
    have h2 : (1 / (s_lo * u1_lo)) * Rdiff1 ≤ R_w * Rdiff1 :=
      mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) hRdiff1_nn
    have h3 : (1 / denom_lo) * Rdiff2 ≤ R_w * Rdiff2 :=
      mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) hRdiff2_nn
    have hsum : (1 / 3 : ℝ) * Rdiff0 + (1 / (s_lo * u1_lo)) * Rdiff1 + (1 / denom_lo) * Rdiff2 ≤
        R_w * l1Norm (Rvec a u - Rvec a v) := by
      rw [hRdiff_split]; linarith only [h1, h2, h3]
    exact hsum.trans (mul_le_mul_of_nonneg_left hR_lip hRw_nn)
  set L_D1 := R1_twice_max * (s_hi / 2) / (s_lo * u1_lo) ^ 2
  set L_D2 := s_hi * (2 * M2) / denom_lo
  have hD_comb : L_D1 * D1 + L_D2 * D2 ≤ max L_D1 L_D2 * D := by
    have hmax_nn : 0 ≤ max L_D1 L_D2 := by
      have : 0 ≤ L_D2 := by dsimp only [L_D2]; positivity
      exact le_trans this (le_max_right _ _)
    have h1 : L_D1 * D1 ≤ max L_D1 L_D2 * D1 := mul_le_mul_of_nonneg_right (le_max_left _ _) hD1_nn
    have h2 : L_D2 * D2 ≤ max L_D1 L_D2 * D2 := mul_le_mul_of_nonneg_right (le_max_right _ _) hD2_nn
    have h0 : 0 ≤ max L_D1 L_D2 * D0 := mul_nonneg hmax_nn hD0_nn
    rw [hD_split]; linarith only [h0, h1, h2]
  intro hL_bd
  have hL_mul := mul_le_mul_of_nonneg_right hL_bd hD_nn
  rw [hT_split]
  have hR_comb' : (1 / 3 : ℝ) * Rdiff0 + (1 / (s_lo * u1_lo)) * Rdiff1 + (1 / denom_lo) * Rdiff2 ≤
      R_w * ((3 * a / (2 * (m : ℝ))) * (2 * U) + (1 / (2 * (m : ℝ) ^ 2)) * (3 * U ^ 2)) * D := by
    linarith only [hR_comb, show R_w * (((3 * a / (2 * (m : ℝ))) * (2 * U) + (1 / (2 * (m : ℝ) ^ 2)) * (3 * U ^ 2)) * D) =
      R_w * ((3 * a / (2 * (m : ℝ))) * (2 * U) + (1 / (2 * (m : ℝ) ^ 2)) * (3 * U ^ 2)) * D by ring]
  linarith only [hP0, hP1, hP2, hR_comb', hD_comb, hL_mul]

/-- Banach Fixed Point Theorem on the closed ball of even functions in ℓ¹(ZMod m). -/
theorem exists_fixedPt_Tmap {m : ℕ} [NeZero m]
    (a : ℝ) (u₀ : ZMod m → ℝ) (hu₀_even : ∀ k, u₀ (-k) = u₀ k)
    (ρ L : ℝ) (hρ : 0 < ρ) (hL_nn : 0 ≤ L) (hL_lt : L < 1)
    (hstep : l1Norm (Tmap a u₀ - u₀) ≤ (1 - L) * ρ)
    (hself₀ : ModeBound ρ u₀)
    (hselfMap : ∀ u, (∀ k, u (-k) = u k) → l1Norm (u - u₀) ≤ ρ →
      ModeBound ρ u → ModeBound ρ (Tmap a u))
    (hlip : ∀ u v, (∀ k, u (-k) = u k) → l1Norm (u - u₀) ≤ ρ → ModeBound ρ u →
                   (∀ k, v (-k) = v k) → l1Norm (v - u₀) ≤ ρ → ModeBound ρ v →
                   l1Norm (Tmap a u - Tmap a v) ≤ L * l1Norm (u - v)) :
    ∃ u : ZMod m → ℝ, (∀ k, u (-k) = u k) ∧ l1Norm (u - u₀) ≤ ρ ∧ Tmap a u = u := by
  let E := PiLp 1 (fun _ : ZMod m => ℝ)
  have hnorm_eq : ∀ x : E, ‖x‖ = l1Norm (fun k => x k) := by
    intro x
    rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
    simp [l1Norm]
  have hdist_eq : ∀ x y : E, dist x y = l1Norm (fun k => x k - y k) := by
    intro x y
    rw [dist_eq_norm, hnorm_eq]
    rfl
  let x₀ : E := WithLp.toLp 1 u₀
  let S : Set E := {x | (∀ k : ZMod m, x (-k) = x k) ∧ dist x x₀ ≤ ρ ∧ ModeBound ρ (fun k => x k)}
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {x : E | ∀ k : ZMod m, x (-k) = x k} := by
      have : {x : E | ∀ k : ZMod m, x (-k) = x k} =
          ⋂ k : ZMod m, {x : E | x (-k) = x k} := by ext x; simp
      rw [this]
      exact isClosed_iInter (fun k => isClosed_eq (PiLp.continuous_apply 1 _ (-k))
        (PiLp.continuous_apply 1 _ k))
    have h2 : IsClosed {x : E | dist x x₀ ≤ ρ} := Metric.isClosed_closedBall
    have h3 : IsClosed {x : E | ModeBound ρ (fun k => x k)} := by
      have he : {x : E | ModeBound ρ (fun k => x k)} =
          ⋂ (k : ZMod m) (_ : k ≠ 0) (_ : k = -k), {x : E | |x k| ≤ ρ/2} := by
        ext x; simp [ModeBound]
      rw [he]
      exact isClosed_iInter (fun k => isClosed_iInter (fun _ => isClosed_iInter (fun _ =>
        isClosed_le ((PiLp.continuous_apply 1 _ k).abs) continuous_const)))
    exact h1.inter (h2.inter h3)
  have : CompleteSpace S := hS_closed.completeSpace_coe
  have hx₀_mem : x₀ ∈ S := ⟨hu₀_even, by rw [dist_self]; exact hρ.le, hself₀⟩
  have : Nonempty S := ⟨⟨x₀, hx₀_mem⟩⟩
  let f : S → S := fun ⟨x, hx⟩ =>
    ⟨WithLp.toLp 1 (Tmap a (fun k => x k)), by
      have hball : l1Norm ((fun k => x k) - u₀) ≤ ρ := by
        have := hx.2.1
        rwa [hdist_eq] at this
      refine ⟨Tmap_even a hx.1, ?_, hselfMap _ hx.1 hball hx.2.2⟩
      rw [hdist_eq]
      change l1Norm (Tmap a (fun k => x k) - u₀) ≤ ρ
      have htri : l1Norm (Tmap a (fun k => x k) - u₀) ≤
          l1Norm (Tmap a (fun k => x k) - Tmap a u₀) + l1Norm (Tmap a u₀ - u₀) := by
        have h := l1Norm_add_le (Tmap a (fun k => x k) - Tmap a u₀) (Tmap a u₀ - u₀)
        simpa [sub_add_sub_cancel] using h
      have hball0 : l1Norm (u₀ - u₀) ≤ ρ := by
        simp [l1Norm, hρ.le]
      have hl := hlip (fun k => x k) u₀ hx.1 hball hx.2.2 hu₀_even hball0 hself₀
      have hl' : L * l1Norm ((fun k => x k) - u₀) ≤ L * ρ :=
        mul_le_mul_of_nonneg_left hball hL_nn
      linarith⟩
  let K : NNReal := ⟨L, hL_nn⟩
  have hK : K < 1 := by exact_mod_cast hL_lt
  have hcontr : ContractingWith K f := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul (fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_)⟩
    change dist (WithLp.toLp 1 (Tmap a (fun k => x k))) (WithLp.toLp 1 (Tmap a (fun k => y k))) ≤
      (K : ℝ) * dist x y
    rw [hdist_eq, hdist_eq]
    have hbx : l1Norm ((fun k => x k) - u₀) ≤ ρ := by have := hx.2.1; rwa [hdist_eq] at this
    have hby : l1Norm ((fun k => y k) - u₀) ≤ ρ := by have := hy.2.1; rwa [hdist_eq] at this
    exact hlip (fun k => x k) (fun k => y k) hx.1 hbx hx.2.2 hy.1 hby hy.2.2
  let fp := ContractingWith.fixedPoint f hcontr
  have hfp := ContractingWith.fixedPoint_isFixedPt hcontr
  refine ⟨fun k => fp.1 k, fp.2.1, ?_, ?_⟩
  · have := fp.2.2.1; rwa [hdist_eq] at this
  · ext k
    have := congrArg (fun z : S => z.1 k) hfp
    exact this

lemma sqrt3_bounds : (173205 / 100000 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < (173206 / 100000 : ℝ) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  constructor <;> nlinarith

def oneHarm {m : ℕ} (c : ℝ) (k : ZMod m) : ℝ :=
  if k = 1 ∨ k = -1 then c else 0

lemma neg_mem_pair_iff {m : ℕ} (a k : ZMod m) :
    (-k = a ∨ -k = -a) ↔ (k = a ∨ k = -a) := by
  constructor
  · rintro (h | h)
    · right; exact neg_eq_iff_eq_neg.mp h
    · left; exact neg_inj.mp h
  · rintro (rfl | rfl)
    · right; rfl
    · left; exact neg_neg a

lemma oneHarm_even {m : ℕ} (c : ℝ) : ∀ k : ZMod m, oneHarm c (-k) = oneHarm c k := by
  intro k
  unfold oneHarm
  simp only [neg_mem_pair_iff]

lemma zmod_ne_of_lt {m : ℕ} (a b : ℕ) (ha : a < m) (hb : b < m) (hab : a ≠ b) :
    (a : ZMod m) ≠ (b : ZMod m) := by
  intro h
  have := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
  exact hab this

lemma zmod_ne_neg_of_add_lt {m : ℕ} (a b : ℕ) (h0 : 0 < a + b) (hlt : a + b < m) :
    (a : ZMod m) ≠ -(b : ZMod m) := by
  intro h
  have hsum : ((a + b : ℕ) : ZMod m) = 0 := by
    push_cast; rw [h]; ring
  rw [ZMod.natCast_eq_zero_iff] at hsum
  have := Nat.le_of_dvd h0 hsum
  omega

lemma oneHarm_w0 {m : ℕ} [NeZero m] (hm : 7 ≤ m) (c : ℝ) :
    w0Val (oneHarm (m := m) c) = 2 * c := by
  have h1n : (1 : ZMod m) ≠ -1 := by
    simpa using zmod_ne_neg_of_add_lt (m := m) 1 1 (by omega) (by omega)
  unfold w0Val oneHarm
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun k : ZMod m => k = 1 ∨ k = -1) = {1, -1} := by
    ext k; simp
  rw [hfilt, Finset.sum_pair h1n]; ring

lemma oneHarm_l1Norm {m : ℕ} [NeZero m] (hm : 7 ≤ m) (c : ℝ) :
    l1Norm (oneHarm (m := m) c) = 2 * |c| := by
  have h1n : (1 : ZMod m) ≠ -1 := by
    simpa using zmod_ne_neg_of_add_lt (m := m) 1 1 (by omega) (by omega)
  unfold l1Norm oneHarm
  have hterm : ∀ k : ZMod m, |if k = 1 ∨ k = -1 then c else 0| =
      if k = 1 ∨ k = -1 then |c| else 0 := by
    intro k; split_ifs <;> simp
  simp_rw [hterm, ← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun k : ZMod m => k = 1 ∨ k = -1) = {1, -1} := by
    ext k; simp
  rw [hfilt, Finset.sum_pair h1n]; ring

lemma oneHarm_conv_sq {m : ℕ} [NeZero m] (hm : 7 ≤ m) (c : ℝ) (k : ZMod m) :
    conv (oneHarm c) (oneHarm c) k =
      if k = 0 then 2 * c ^ 2 else if k = 2 ∨ k = -2 then c ^ 2 else 0 := by
  have h1n : (1 : ZMod m) ≠ -1 := by
    simpa using zmod_ne_neg_of_add_lt (m := m) 1 1 (by omega) (by omega)
  unfold conv oneHarm
  have hsum : ∑ r : ZMod m, (if r = 1 ∨ r = -1 then c else 0) *
      (if k - r = 1 ∨ k - r = -1 then c else 0) =
      c * (if k - 1 = 1 ∨ k - 1 = -1 then c else 0) +
      c * (if k - (-1) = 1 ∨ k - (-1) = -1 then c else 0) := by
    have hfilt : ∀ r : ZMod m, (if r = 1 ∨ r = -1 then c else 0) *
        (if k - r = 1 ∨ k - r = -1 then c else 0) =
        if r = 1 ∨ r = -1 then c * (if k - r = 1 ∨ k - r = -1 then c else 0) else 0 := by
      intro r; split_ifs <;> simp
    simp_rw [hfilt, ← Finset.sum_filter]
    have hf : Finset.univ.filter (fun r : ZMod m => r = 1 ∨ r = -1) = {1, -1} := by
      ext r; simp
    rw [hf, Finset.sum_pair h1n]
  rw [hsum]
  have h1 : (k - 1 = 1) ↔ (k = 2) := by
    constructor <;> intro h
    · calc k = (k - 1) + 1 := by ring
        _ = 1 + 1 := by rw [h]
        _ = 2 := by norm_num
    · rw [h]; norm_num
  have h2 : (k - 1 = -1) ↔ (k = 0) := by
    constructor <;> intro h
    · calc k = (k - 1) + 1 := by ring
        _ = -1 + 1 := by rw [h]
        _ = 0 := by ring
    · rw [h]; ring
  have h3 : (k - (-1) = 1) ↔ (k = 0) := by
    constructor <;> intro h
    · calc k = (k - (-1)) - 1 := by ring
        _ = 1 - 1 := by rw [h]
        _ = 0 := by ring
    · rw [h]; ring
  have h4 : (k - (-1) = -1) ↔ (k = -2) := by
    constructor <;> intro h
    · calc k = (k - (-1)) - 1 := by ring
        _ = -1 - 1 := by rw [h]
        _ = -2 := by norm_num
    · rw [h]; norm_num
  simp only [h1, h2, h3, h4]
  have h20 : (2 : ZMod m) ≠ 0 := by
    simpa using zmod_ne_of_lt (m := m) 2 0 (by omega) (by omega) (by decide)
  have hn20 : (-2 : ZMod m) ≠ 0 := neg_ne_zero.mpr h20
  have h2n2 : (2 : ZMod m) ≠ -2 := by
    simpa using zmod_ne_neg_of_add_lt (m := m) 2 2 (by omega) (by omega)
  by_cases hk0 : k = 0
  · subst hk0; simp [h20.symm, hn20.symm]; ring
  · by_cases hk2 : k = 2
    · subst hk2; simp [h20, h2n2]; ring
    · by_cases hkn2 : k = -2
      · subst hkn2; simp [hn20, h2n2.symm]; ring
      · simp [hk0, hk2, hkn2]

lemma oneHarm_conv_cube {m : ℕ} [NeZero m] (hm : 7 ≤ m) (c : ℝ) (k : ZMod m) :
    conv (conv (oneHarm c) (oneHarm c)) (oneHarm c) k =
      if k = 1 ∨ k = -1 then 3 * c ^ 3 else if k = 3 ∨ k = -3 then c ^ 3 else 0 := by
  have h1n : (1 : ZMod m) ≠ -1 := by
    simpa using zmod_ne_neg_of_add_lt (m := m) 1 1 (by omega) (by omega)
  change ∑ r : ZMod m, conv (oneHarm c) (oneHarm c) r * oneHarm c (k - r) = _
  simp_rw [oneHarm_conv_sq hm c]
  rw [← Equiv.sum_comp (Equiv.subLeft k)]
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  have hfilt : ∀ r : ZMod m,
      (if k - r = 0 then 2 * c ^ 2 else if k - r = 2 ∨ k - r = -2 then c ^ 2 else 0) *
        oneHarm c r =
      if r = 1 ∨ r = -1 then
        (if k - r = 0 then 2 * c ^ 2 else if k - r = 2 ∨ k - r = -2 then c ^ 2 else 0) * c
      else 0 := by
    intro r; unfold oneHarm; split_ifs <;> simp
  simp_rw [hfilt, ← Finset.sum_filter]
  have hf : Finset.univ.filter (fun r : ZMod m => r = 1 ∨ r = -1) = {1, -1} := by
    ext r; simp
  rw [hf, Finset.sum_pair h1n]
  have h_eq1 : (k - 1 = 0) ↔ (k = 1) := sub_eq_zero
  have h_eq2 : (k - 1 = 2) ↔ (k = 3) := by
    constructor <;> intro h
    · calc k = (k - 1) + 1 := by ring
        _ = 2 + 1 := by rw [h]
        _ = 3 := by norm_num
    · rw [h]; norm_num
  have h_eq3 : (k - 1 = -2) ↔ (k = -1) := by
    constructor <;> intro h
    · calc k = (k - 1) + 1 := by ring
        _ = -2 + 1 := by rw [h]
        _ = -1 := by norm_num
    · rw [h]; norm_num
  have h_eq4 : (k - (-1) = 0) ↔ (k = -1) := by
    constructor <;> intro h
    · calc k = (k - (-1)) - 1 := by ring
        _ = 0 - 1 := by rw [h]
        _ = -1 := by ring
    · rw [h]; ring
  have h_eq5 : (k - (-1) = 2) ↔ (k = 1) := by
    constructor <;> intro h
    · calc k = (k - (-1)) - 1 := by ring
        _ = 2 - 1 := by rw [h]
        _ = 1 := by norm_num
    · rw [h]; norm_num
  have h_eq6 : (k - (-1) = -2) ↔ (k = -3) := by
    constructor <;> intro h
    · calc k = (k - (-1)) - 1 := by ring
        _ = -2 - 1 := by rw [h]
        _ = -3 := by norm_num
    · rw [h]; norm_num
  simp only [h_eq1, h_eq2, h_eq3, h_eq4, h_eq5, h_eq6]
  have h31 : (3 : ZMod m) ≠ 1 := by
    simpa using zmod_ne_of_lt (m := m) 3 1 (by omega) (by omega) (by decide)
  have h3n1 : (3 : ZMod m) ≠ -1 := by
    simpa using zmod_ne_neg_of_add_lt (m := m) 3 1 (by omega) (by omega)
  have hn31 : (-3 : ZMod m) ≠ 1 := fun h => h3n1 (neg_eq_iff_eq_neg.mp h)
  have hn3n1 : (-3 : ZMod m) ≠ -1 := fun h => h31 (neg_inj.mp h)
  have h3n3 : (3 : ZMod m) ≠ -3 := by
    simpa using zmod_ne_neg_of_add_lt (m := m) 3 3 (by omega) (by omega)
  by_cases hk1 : k = 1
  · subst hk1; simp [h1n, hn31.symm]; ring
  · by_cases hkn1 : k = -1
    · subst hkn1; simp [h1n.symm, h3n1.symm]; ring
    · by_cases hk3 : k = 3
      · subst hk3; simp [h31, h3n1, h3n3]; ring
      · by_cases hkn3 : k = -3
        · subst hkn3; simp [hn31, hn3n1, h3n3.symm]; ring
        · simp [hk1, hkn1, hk3, hkn3]

-- Pure scalar helper bounds for m ≥ 53 (no ZMod in context!)
lemma large_B0_bound {r z : ℝ} (hr2 : r ^ 2 = 3)
    (hr_lo : 173205 / 100000 < r) (hr_hi : r < 173206 / 100000)
    (hz_pos : 0 < z) (hz_le : z ≤ 1 / 53) :
    let a := r + z / 3
    let u1 := (8 * r - 14) - (4 / 5 : ℝ) * z
    let y0 := a + 2 * u1 * z
    |(1 + (-1 - r * z / 6 - z ^ 2 / 54) - phi y0 + (-3 * a * z * u1 ^ 2))| ≤ (39 / 100 : ℝ) * z := by
  intro a u1 y0
  have hid : 1 + (-1 - r * z / 6 - z ^ 2 / 54) - phi y0 + (-3 * a * z * u1 ^ 2) =
      z * ((1933 - 6697 / 6 * r) +
        (-1150637 / 270 + 73709 / 30 * r) * z +
        (-11532631 / 270 + 1849376 / 75 * r) * z ^ 2 +
        (-276068 / 75 + 53216 / 25 * r) * z ^ 3 +
        (-2656 / 25 + 1536 / 25 * r) * z ^ 4 +
        (-256 / 125) * z ^ 5) := by
    dsimp only [phi, y0, a, u1]
    linear_combination
      ((1 / 2 : ℝ) * r + (1261 / 2 : ℝ) * z + (-168 : ℝ) * r * z + (-1356 : ℝ) * z ^ 2 +
        (384 : ℝ) * r * z ^ 2 + (-53504 / 5 : ℝ) * z ^ 3 + (2048 : ℝ) * r * z ^ 3 +
        (-3072 / 5 : ℝ) * z ^ 4) * hr2
  rw [hid, abs_mul, abs_of_pos hz_pos]
  have hc1 : |1933 - 6697 / 6 * r| ≤ 27 / 100 := by rw [abs_le]; constructor <;> linarith
  have hc2 : |-1150637 / 270 + 73709 / 30 * r| ≤ 61 / 10 := by rw [abs_le]; constructor <;> linarith
  have hc3 : |-11532631 / 270 + 1849376 / 75 * r| ≤ 5 := by rw [abs_le]; constructor <;> linarith
  have hc4 : |-276068 / 75 + 53216 / 25 * r| ≤ 7 := by rw [abs_le]; constructor <;> linarith
  have hc5 : |-2656 / 25 + 1536 / 25 * r| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hz2 : z ^ 2 ≤ (1 / 53) ^ 2 := by nlinarith
  have hz3 : z ^ 3 ≤ (1 / 53) ^ 3 := by nlinarith
  have hz4 : z ^ 4 ≤ (1 / 53) ^ 4 := by nlinarith
  have hz5 : z ^ 5 ≤ (1 / 53) ^ 5 := by nlinarith
  have ha1 := abs_add_le ((1933 - 6697 / 6 * r) + (-1150637 / 270 + 73709 / 30 * r) * z +
    (-11532631 / 270 + 1849376 / 75 * r) * z ^ 2 + (-276068 / 75 + 53216 / 25 * r) * z ^ 3 +
    (-2656 / 25 + 1536 / 25 * r) * z ^ 4) ((-256 / 125) * z ^ 5)
  have ha2 := abs_add_le ((1933 - 6697 / 6 * r) + (-1150637 / 270 + 73709 / 30 * r) * z +
    (-11532631 / 270 + 1849376 / 75 * r) * z ^ 2 + (-276068 / 75 + 53216 / 25 * r) * z ^ 3)
    ((-2656 / 25 + 1536 / 25 * r) * z ^ 4)
  have ha3 := abs_add_le ((1933 - 6697 / 6 * r) + (-1150637 / 270 + 73709 / 30 * r) * z +
    (-11532631 / 270 + 1849376 / 75 * r) * z ^ 2) ((-276068 / 75 + 53216 / 25 * r) * z ^ 3)
  have ha4 := abs_add_le ((1933 - 6697 / 6 * r) + (-1150637 / 270 + 73709 / 30 * r) * z)
    ((-11532631 / 270 + 1849376 / 75 * r) * z ^ 2)
  have ha5 := abs_add_le (1933 - 6697 / 6 * r) ((-1150637 / 270 + 73709 / 30 * r) * z)
  simp only [abs_mul, abs_of_pos hz_pos, abs_of_pos (pow_pos hz_pos _)] at ha1 ha2 ha3 ha4 ha5
  have h256 : |(-256 / 125 : ℝ)| = 256 / 125 := by norm_num
  rw [h256] at ha1
  have ht2 : |-1150637 / 270 + 73709 / 30 * r| * z ≤ (61 / 10 : ℝ) * (1 / 53) :=
    mul_le_mul hc2 hz_le hz_pos.le (by norm_num)
  have ht3 : |-11532631 / 270 + 1849376 / 75 * r| * z ^ 2 ≤ 5 * (1 / 53) ^ 2 :=
    mul_le_mul hc3 hz2 (sq_nonneg _) (by norm_num)
  have ht4 : |-276068 / 75 + 53216 / 25 * r| * z ^ 3 ≤ 7 * (1 / 53) ^ 3 :=
    mul_le_mul hc4 hz3 (pow_nonneg hz_pos.le 3) (by norm_num)
  have ht5 : |-2656 / 25 + 1536 / 25 * r| * z ^ 4 ≤ 1 * (1 / 53) ^ 4 :=
    mul_le_mul hc5 hz4 (pow_nonneg hz_pos.le 4) (by norm_num)
  have hpoly : |(1933 - 6697 / 6 * r) + (-1150637 / 270 + 73709 / 30 * r) * z +
      (-11532631 / 270 + 1849376 / 75 * r) * z ^ 2 + (-276068 / 75 + 53216 / 25 * r) * z ^ 3 +
      (-2656 / 25 + 1536 / 25 * r) * z ^ 4 + (-256 / 125) * z ^ 5| ≤ 39 / 100 := by
    linarith only [ha1, ha2, ha3, ha4, ha5, hc1, ht2, ht3, ht4, ht5, hz5]
  nlinarith only [hpoly, hz_pos]

lemma large_N1_bound {r z : ℝ} (hr2 : r ^ 2 = 3)
    (hr_lo : 173205 / 100000 < r) (hr_hi : r < 173206 / 100000)
    (hz_pos : 0 < z) (hz_le : z ≤ 1 / 53) :
    let a := r + z / 3
    let u1 := (8 * r - 14) - (4 / 5 : ℝ) * z
    let y0 := a + 2 * u1 * z
    |(3 - 3 * a ^ 2) - (2 * (1 - y0) + u1) * (y0 + 2)| ≤ (346 / 1000 : ℝ) * z := by
  intro a u1 y0
  have hid : (3 - 3 * a ^ 2) - (2 * (1 - y0) + u1) * (y0 + 2) =
      z * ((-9496 / 15 + 5482 / 15 * r) +
        (135847 / 45 - 26272 / 15 * r) * z +
        (13184 / 75 - 512 / 5 * r) * z ^ 2 +
        (128 / 25) * z ^ 3) := by
    dsimp only [y0, a, u1]
    linear_combination ((-9 : ℝ) + (-64 : ℝ) * z + (512 : ℝ) * z ^ 2) * hr2
  rw [hid, abs_mul, abs_of_pos hz_pos]
  have hc1 : |-9496 / 15 + 5482 / 15 * r| ≤ 62 / 1000 := by rw [abs_le]; constructor <;> linarith
  have hc2 : |135847 / 45 - 26272 / 15 * r| ≤ 149 / 10 := by rw [abs_le]; constructor <;> linarith
  have hc3 : |13184 / 75 - 512 / 5 * r| ≤ 17 / 10 := by rw [abs_le]; constructor <;> linarith
  have hz2 : z ^ 2 ≤ (1 / 53) ^ 2 := by nlinarith
  have hz3 : z ^ 3 ≤ (1 / 53) ^ 3 := by nlinarith
  have ha1 := abs_add_le ((-9496 / 15 + 5482 / 15 * r) + (135847 / 45 - 26272 / 15 * r) * z +
    (13184 / 75 - 512 / 5 * r) * z ^ 2) ((128 / 25) * z ^ 3)
  have ha2 := abs_add_le ((-9496 / 15 + 5482 / 15 * r) + (135847 / 45 - 26272 / 15 * r) * z)
    ((13184 / 75 - 512 / 5 * r) * z ^ 2)
  have ha3 := abs_add_le (-9496 / 15 + 5482 / 15 * r) ((135847 / 45 - 26272 / 15 * r) * z)
  simp only [abs_mul, abs_of_pos hz_pos, abs_of_pos (pow_pos hz_pos _)] at ha1 ha2 ha3
  have h128 : |(128 / 25 : ℝ)| = 128 / 25 := by norm_num
  rw [h128] at ha1
  have ht2 : |135847 / 45 - 26272 / 15 * r| * z ≤ (149 / 10 : ℝ) * (1 / 53) :=
    mul_le_mul hc2 hz_le hz_pos.le (by norm_num)
  have ht3 : |13184 / 75 - 512 / 5 * r| * z ^ 2 ≤ (17 / 10 : ℝ) * (1 / 53) ^ 2 :=
    mul_le_mul hc3 hz2 (sq_nonneg _) (by norm_num)
  have hpoly : |(-9496 / 15 + 5482 / 15 * r) + (135847 / 45 - 26272 / 15 * r) * z +
      (13184 / 75 - 512 / 5 * r) * z ^ 2 + (128 / 25) * z ^ 3| ≤ 346 / 1000 := by
    linarith only [ha1, ha2, ha3, hc1, ht2, ht3, hz3]
  nlinarith only [hpoly, hz_pos]

/-- Step-0 residual bound for all m ≥ 53. -/
lemma large_step0_bound {m : ℕ} [NeZero m] (hm : 53 ≤ m) :
    let z : ℝ := 1 / (m : ℝ)
    let a : ℝ := Real.sqrt 3 + z / 3
    let u1 : ℝ := (8 * Real.sqrt 3 - 14) - (4 / 5 : ℝ) * z
    let u₀ : ZMod m → ℝ := oneHarm u1
    l1Norm (Tmap a u₀ - u₀) ≤ (4 / 5 : ℝ) * z := by
  intro z a u1 u₀
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm53 : (53 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hz_pos : 0 < z := by positivity
  have hz_le : z ≤ 1 / 53 := by
    dsimp only [z]; rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hm53
  have hm7 : 7 ≤ m := by omega
  set r : ℝ := Real.sqrt 3
  have hr2 : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨hr_lo, hr_hi⟩ := sqrt3_bounds
  change (173205 / 100000 : ℝ) < r at hr_lo
  change r < (173206 / 100000 : ℝ) at hr_hi
  have ha_hi : a ≤ 173206 / 100000 + z / 3 := by dsimp only [a]; linarith only [hr_hi]
  have ha_pos : 0 < a := by dsimp only [a]; linarith only [hr_lo, hz_pos]
  have hu1_neg : u1 < 0 := by dsimp only [u1]; linarith only [hr_hi, hz_pos]
  have hu1_lo : -(16 / 100 : ℝ) ≤ u1 := by dsimp only [u1]; linarith only [hr_lo, hz_le]
  have hw0 : w0Val u₀ = 2 * u1 := oneHarm_w0 hm7 u1
  have hy0_eq : yVal a u₀ = a + 2 * u1 * z := by
    dsimp only [yVal, z]; rw [hw0]; ring
  set y0 : ℝ := yVal a u₀
  have hy0_lo : (1731 / 1000 : ℝ) ≤ y0 := by
    rw [hy0_eq]; dsimp only [a, u1]; nlinarith only [hr_lo, hr_hi, hz_pos, hz_le]
  have hy0_hi : y0 ≤ 1733 / 1000 := by
    rw [hy0_eq]; dsimp only [a, u1]; nlinarith only [hr_lo, hr_hi, hz_pos, hz_le]
  have hp1_eq : -p1Val a = 3 + r * z + z ^ 2 / 6 := by
    dsimp only [p1Val, a]; linear_combination (3 / 2 : ℝ) * hr2
  have hp1_ge3 : 3 ≤ -p1Val a := by rw [hp1_eq]; nlinarith only [hr_lo, hz_pos]
  have hden0_ge : (260 / 1000 : ℝ) + (173 / 100 : ℝ) * z ≤ denomVal a u₀ := by
    dsimp only [denomVal]
    change (260 / 1000 : ℝ) + (173 / 100 : ℝ) * z ≤ -p1Val a + (y0 + 2) * (1 - y0)
    rw [hp1_eq]
    nlinarith only [hr_lo, hz_pos, hy0_lo, hy0_hi]
  have hden0_pos : 0 < denomVal a u₀ := by linarith only [hden0_ge, hz_pos]
  have hR_eval : ∀ k : ZMod m, Rvec a u₀ k =
      (if k = 0 then (p2Val a * z) * (2 * u1 ^ 2)
       else if k = 2 ∨ k = -2 then (p2Val a * z) * u1 ^ 2
       else 0) +
      (if k = 1 ∨ k = -1 then ((-1 / 2 : ℝ) * z ^ 2) * (3 * u1 ^ 3)
       else if k = 3 ∨ k = -3 then ((-1 / 2 : ℝ) * z ^ 2) * u1 ^ 3
       else 0) := by
    intro k
    unfold Rvec
    rw [oneHarm_conv_sq hm7 u1 k, oneHarm_conv_cube hm7 u1 k]
    have hz1 : p2Val a / (m : ℝ) = p2Val a * z := by dsimp only [z]; ring
    have hz2 : (-1 / 2 : ℝ) / ((m : ℝ) ^ 2) = (-1 / 2 : ℝ) * z ^ 2 := by dsimp only [z]; ring
    rw [hz1, hz2]
    congr 1 <;> split_ifs <;> ring
  have h10 : (1 : ZMod m) ≠ 0 := by simpa using zmod_ne_of_lt (m := m) 1 0 (by omega) (by omega) (by decide)
  have h20 : (2 : ZMod m) ≠ 0 := by simpa using zmod_ne_of_lt (m := m) 2 0 (by omega) (by omega) (by decide)
  have h30 : (3 : ZMod m) ≠ 0 := by simpa using zmod_ne_of_lt (m := m) 3 0 (by omega) (by omega) (by decide)
  have h1n1 : (1 : ZMod m) ≠ -1 := by simpa using zmod_ne_neg_of_add_lt (m := m) 1 1 (by omega) (by omega)
  have h1n2 : (1 : ZMod m) ≠ -2 := by simpa using zmod_ne_neg_of_add_lt (m := m) 1 2 (by omega) (by omega)
  have h21 : (2 : ZMod m) ≠ 1 := by simpa using zmod_ne_of_lt (m := m) 2 1 (by omega) (by omega) (by decide)
  have h2n1 : (2 : ZMod m) ≠ -1 := by simpa using zmod_ne_neg_of_add_lt (m := m) 2 1 (by omega) (by omega)
  have h2n2 : (2 : ZMod m) ≠ -2 := by simpa using zmod_ne_neg_of_add_lt (m := m) 2 2 (by omega) (by omega)
  have h2n3 : (2 : ZMod m) ≠ -3 := by simpa using zmod_ne_neg_of_add_lt (m := m) 2 3 (by omega) (by omega)
  have h31 : (3 : ZMod m) ≠ 1 := by simpa using zmod_ne_of_lt (m := m) 3 1 (by omega) (by omega) (by decide)
  have h3n1 : (3 : ZMod m) ≠ -1 := by simpa using zmod_ne_neg_of_add_lt (m := m) 3 1 (by omega) (by omega)
  have h32 : (3 : ZMod m) ≠ 2 := by simpa using zmod_ne_of_lt (m := m) 3 2 (by omega) (by omega) (by decide)
  have h3n2 : (3 : ZMod m) ≠ -2 := by simpa using zmod_ne_neg_of_add_lt (m := m) 3 2 (by omega) (by omega)
  have h3n3 : (3 : ZMod m) ≠ -3 := by simpa using zmod_ne_neg_of_add_lt (m := m) 3 3 (by omega) (by omega)
  have hn10 : (-1 : ZMod m) ≠ 0 := neg_ne_zero.mpr h10
  have hn20 : (-2 : ZMod m) ≠ 0 := neg_ne_zero.mpr h20
  have hn30 : (-3 : ZMod m) ≠ 0 := neg_ne_zero.mpr h30
  have hR0 : Rvec a u₀ 0 = -3 * a * z * u1 ^ 2 := by
    rw [hR_eval 0]
    simp only [↓reduceIte, h10.symm, hn10.symm, h30.symm, hn30.symm, or_self, add_zero, p2Val]
    ring
  have hR1 : Rvec a u₀ 1 = (-3 / 2 : ℝ) * z ^ 2 * u1 ^ 3 := by
    rw [hR_eval 1]
    simp only [h10, h21.symm, h1n2, or_self, ↓reduceIte, true_or, zero_add]
    ring
  have hR2 : Rvec a u₀ 2 = (-3 * a / 2) * z * u1 ^ 2 := by
    rw [hR_eval 2]
    simp only [h20, true_or, ↓reduceIte, h21, h2n1, h32.symm, h2n3, or_self, add_zero, p2Val]
  have hR3 : Rvec a u₀ 3 = (-1 / 2 : ℝ) * z ^ 2 * u1 ^ 3 := by
    rw [hR_eval 3]
    simp only [h30, h32, h3n2, h31, h3n1, true_or, ↓reduceIte, or_self, zero_add]
  have hsupp : ∀ k : ZMod m, k ∉ ({0, 1, -1, 2, -2, 3, -3} : Finset (ZMod m)) →
      Tmap a u₀ k - u₀ k = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rcases hk with ⟨hk0, hk1, hkn1, hk2, hkn2, hk3, hkn3⟩
    have hR : Rvec a u₀ k = 0 := by
      rw [hR_eval k]; simp [hk0, hk1, hkn1, hk2, hkn2, hk3, hkn3]
    have hu : u₀ k = 0 := by simp [u₀, oneHarm, hk1, hkn1]
    simp [Tmap, hk0, hk1, hkn1, hu, hR]
  have hl1_eq : l1Norm (Tmap a u₀ - u₀) =
      |Tmap a u₀ 0 - u₀ 0| + 2 * |Tmap a u₀ 1 - u₀ 1| +
      2 * |Tmap a u₀ 2 - u₀ 2| + 2 * |Tmap a u₀ 3 - u₀ 3| := by
    unfold l1Norm
    rw [← Finset.sum_subset (Finset.subset_univ ({0, 1, -1, 2, -2, 3, -3} : Finset (ZMod m)))
      (fun k _ hk => by simp [Pi.sub_apply, hsupp k hk])]
    have hev : ∀ k : ZMod m, |Tmap a u₀ (-k) - u₀ (-k)| = |Tmap a u₀ k - u₀ k| := by
      intro k
      have hu : u₀ (-k) = u₀ k := oneHarm_even u1 k
      have hT : Tmap a u₀ (-k) = Tmap a u₀ k := by
        unfold Tmap
        by_cases hk0 : k = 0
        · simp only [hk0, neg_zero, ↓reduceIte]
        · have hnk0 : -k ≠ 0 := neg_ne_zero.mpr hk0
          have h1 := neg_mem_pair_iff (1 : ZMod m) k
          by_cases hk1 : k = 1 ∨ k = -1
          · simp only [hk0, hnk0, hk1, h1.mpr hk1, ↓reduceIte]
          · have hnk1 : ¬(-k = 1 ∨ -k = -1) := fun h => hk1 (h1.mp h)
            have hRk : Rvec a u₀ (-k) = Rvec a u₀ k := by
              rw [hR_eval (-k), hR_eval k]
              simp only [hk0, hnk0, hk1, hnk1, neg_mem_pair_iff, ↓reduceIte]
            simp only [hk0, hnk0, hk1, hnk1, ↓reduceIte, hu, hRk]
      rw [hu, hT]
    have hn21 : (-2 : ZMod m) ≠ 1 := fun h => h2n1 (neg_eq_iff_eq_neg.mp h)
    have hn2n1 : (-2 : ZMod m) ≠ -1 := fun h => h21 (neg_inj.mp h)
    have hn31 : (-3 : ZMod m) ≠ 1 := fun h => h3n1 (neg_eq_iff_eq_neg.mp h)
    have hn3n1 : (-3 : ZMod m) ≠ -1 := fun h => h31 (neg_inj.mp h)
    have hn32 : (-3 : ZMod m) ≠ 2 := fun h => h3n2 (neg_eq_iff_eq_neg.mp h)
    have hn3n2 : (-3 : ZMod m) ≠ -2 := fun h => h32 (neg_inj.mp h)
    rw [Finset.sum_insert (by simp [h10.symm, hn10.symm, h20.symm, hn20.symm, h30.symm, hn30.symm])]
    rw [Finset.sum_insert (by simp [h1n1, h21.symm, hn21.symm, h31.symm, hn31.symm])]
    rw [Finset.sum_insert (by simp [h2n1.symm, hn2n1.symm, h3n1.symm, hn3n1.symm])]
    rw [Finset.sum_insert (by simp [h2n2, h32.symm, hn32.symm])]
    rw [Finset.sum_insert (by simp [h3n2.symm, hn3n2.symm])]
    rw [Finset.sum_insert (by simp [h3n3])]
    rw [Finset.sum_singleton]
    simp only [Pi.sub_apply]
    rw [hev 1, hev 2, hev 3]
    ring
  have hd0 : |Tmap a u₀ 0 - u₀ 0| ≤ (13 / 100 : ℝ) * z := by
    have hu0 : u₀ 0 = 0 := by simp [u₀, oneHarm, h10.symm, hn10.symm]
    have hT0 : Tmap a u₀ 0 - u₀ 0 = -(1 + (m : ℝ) * phi a - phi y0 + Rvec a u₀ 0) / p1Val a := by
      simp [Tmap, hu0, y0]
    rw [hT0, abs_div, abs_neg, abs_of_neg (by linarith only [hp1_ge3] : p1Val a < 0)]
    have hmz : (m : ℝ) * phi a = -1 - r * z / 6 - z ^ 2 / 54 := by
      have hm_inv : (m : ℝ) * z = 1 := by dsimp only [z]; field_simp [hm_pos.ne']
      have h1 : phi a = z * (-1 - r * z / 6 - z ^ 2 / 54) := by
        dsimp only [phi, a]; linear_combination (-(r / 2) - z / 2) * hr2
      rw [h1, ← mul_assoc, hm_inv, one_mul]
    have hB0_abs : |1 + (m : ℝ) * phi a - phi y0 + Rvec a u₀ 0| ≤ (39 / 100 : ℝ) * z := by
      rw [hmz, hR0, hy0_eq]
      exact large_B0_bound hr2 hr_lo hr_hi hz_pos hz_le
    calc |1 + (m : ℝ) * phi a - phi y0 + Rvec a u₀ 0| / (-p1Val a)
        ≤ ((39 / 100 : ℝ) * z) / (-p1Val a) := div_le_div_of_nonneg_right hB0_abs (by linarith only [hp1_ge3])
      _ ≤ ((39 / 100 : ℝ) * z) / 3 :=
          div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hz_pos.le) (by norm_num) hp1_ge3
      _ = (13 / 100 : ℝ) * z := by ring
  have hd1 : 2 * |Tmap a u₀ 1 - u₀ 1| ≤ (19 / 100 : ℝ) * z := by
    have hu1_eq : u₀ 1 = u1 := by simp [u₀, oneHarm]
    have hT1 : Tmap a u₀ 1 - u₀ 1 =
        ((3 - 3 * a ^ 2) / (y0 + 2) - 2 * (1 - y0) - u1) + Rvec a u₀ 1 / (sVal a u₀ * u1) := by
      simp only [Tmap, h10, ↓reduceIte, true_or, hu1_eq, y0]; ring
    rw [hT1]
    have htri := abs_add_le ((3 - 3 * a ^ 2) / (y0 + 2) - 2 * (1 - y0) - u1)
      (Rvec a u₀ 1 / (sVal a u₀ * u1))
    have hy02_pos : 0 < y0 + 2 := by linarith only [hy0_lo]
    have hlead_abs : |(3 - 3 * a ^ 2) / (y0 + 2) - 2 * (1 - y0) - u1| ≤ (93 / 1000 : ℝ) * z := by
      have hfac : (3 - 3 * a ^ 2) / (y0 + 2) - 2 * (1 - y0) - u1 =
          ((3 - 3 * a ^ 2) - (2 * (1 - y0) + u1) * (y0 + 2)) / (y0 + 2) := by
        field_simp [hy02_pos.ne']; ring
      rw [hfac, abs_div, abs_of_pos hy02_pos]
      have hN1 : |(3 - 3 * a ^ 2) - (2 * (1 - y0) + u1) * (y0 + 2)| ≤ (346 / 1000 : ℝ) * z := by
        rw [hy0_eq]; exact large_N1_bound hr2 hr_lo hr_hi hz_pos hz_le
      calc |(3 - 3 * a ^ 2) - (2 * (1 - y0) + u1) * (y0 + 2)| / (y0 + 2)
          ≤ ((346 / 1000 : ℝ) * z) / (y0 + 2) := div_le_div_of_nonneg_right hN1 hy02_pos.le
        _ ≤ ((346 / 1000 : ℝ) * z) / (3731 / 1000) :=
            div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hz_pos.le) (by norm_num) (by linarith only [hy0_lo])
        _ ≤ (93 / 1000 : ℝ) * z := by nlinarith only [hz_pos]
    have hR1_abs : |Rvec a u₀ 1 / (sVal a u₀ * u1)| ≤ (2 / 1000 : ℝ) * z := by
      rw [hR1]
      have hs0_ge : (186 / 100 : ℝ) ≤ sVal a u₀ := by
        dsimp only [sVal]; change (186 / 100 : ℝ) ≤ (y0 + 2) / 2; linarith only [hy0_lo]
      have hs0_pos : 0 < sVal a u₀ := by linarith only [hs0_ge]
      have hcancel : (-3 / 2 : ℝ) * z ^ 2 * u1 ^ 3 / (sVal a u₀ * u1) =
          (-3 / 2 : ℝ) * z ^ 2 * u1 ^ 2 / sVal a u₀ := by
        field_simp [hs0_pos.ne', hu1_neg.ne]
      rw [hcancel, abs_div, abs_of_pos hs0_pos]
      have hnum : |(-3 / 2 : ℝ) * z ^ 2 * u1 ^ 2| = (3 / 2 : ℝ) * z ^ 2 * u1 ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg z), abs_of_nonneg (sq_nonneg u1)]
        norm_num
      rw [hnum]
      have hle1 : (3 / 2 : ℝ) * z ^ 2 * u1 ^ 2 ≤ (3 / 2 : ℝ) * (z / 53) * (16 / 100) ^ 2 := by
        have h1 : z ^ 2 ≤ z / 53 := by nlinarith only [hz_pos, hz_le]
        have h2 : u1 ^ 2 ≤ (16 / 100) ^ 2 := by nlinarith only [hu1_neg, hu1_lo]
        nlinarith only [h1, h2, hz_pos]
      calc (3 / 2 : ℝ) * z ^ 2 * u1 ^ 2 / sVal a u₀
          ≤ ((3 / 2 : ℝ) * (z / 53) * (16 / 100) ^ 2) / sVal a u₀ :=
            div_le_div_of_nonneg_right hle1 hs0_pos.le
        _ ≤ ((3 / 2 : ℝ) * (z / 53) * (16 / 100) ^ 2) / (186 / 100) :=
            div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hz_pos])) (by norm_num))
              (by norm_num) hs0_ge
        _ ≤ (2 / 1000 : ℝ) * z := by nlinarith only [hz_pos]
    linarith only [htri, hlead_abs, hR1_abs]
  have hd2 : 2 * |Tmap a u₀ 2 - u₀ 2| ≤ (47 / 100 : ℝ) * z := by
    have hu2 : u₀ 2 = 0 := by simp [u₀, oneHarm, h21, h2n1]
    have hT2 : Tmap a u₀ 2 - u₀ 2 = Rvec a u₀ 2 / denomVal a u₀ := by
      simp [Tmap, h20, h21, h2n1, hu2]
    rw [hT2, hR2, abs_div, abs_of_pos hden0_pos]
    have hnum : |(-3 * a / 2) * z * u1 ^ 2| = (3 * a / 2) * z * u1 ^ 2 := by
      have : (-3 * a / 2) * z * u1 ^ 2 = -((3 * a / 2) * z * u1 ^ 2) := by ring
      rw [this, abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith only [ha_pos]) hz_pos.le) (sq_nonneg _))]
    rw [hnum]
    have hmul : 2 * ((3 * a / 2) * z * u1 ^ 2 / denomVal a u₀) =
        (3 * a * u1 ^ 2 / denomVal a u₀) * z := by ring
    rw [hmul]
    have hfrac : 3 * a * u1 ^ 2 / denomVal a u₀ ≤ 47 / 100 := by
      rw [div_le_iff₀ hden0_pos]
      have hu1_sq : u1 ^ 2 ≤ (1436 / 10000 + (4 / 5 : ℝ) * z) ^ 2 := by
        have hneg : -u1 ≤ 1436 / 10000 + (4 / 5 : ℝ) * z := by dsimp only [u1]; linarith only [hr_lo]
        nlinarith only [hu1_neg, hneg]
      have h3a : 3 * a * u1 ^ 2 ≤ 3 * (173206 / 100000 + z / 3) * (1436 / 10000 + (4 / 5 : ℝ) * z) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hu1_sq (by linarith only [ha_pos] : 0 ≤ 3 * a)
        have h2 := mul_le_mul_of_nonneg_right (by linarith only [ha_hi] : 3 * a ≤ 3 * (173206 / 100000 + z / 3))
          (sq_nonneg (1436 / 10000 + (4 / 5 : ℝ) * z))
        linarith only [h1, h2]
      have hpoly : 3 * (173206 / 100000 + z / 3) * (1436 / 10000 + (4 / 5 : ℝ) * z) ^ 2 ≤
          (47 / 100 : ℝ) * (260 / 1000 + (173 / 100 : ℝ) * z) := by
        nlinarith only [hz_pos, hz_le, sq_nonneg z]
      linarith only [h3a, hpoly, hden0_ge]
    nlinarith only [hfrac, hz_pos]
  have hd3 : 2 * |Tmap a u₀ 3 - u₀ 3| ≤ (5 / 1000 : ℝ) * z := by
    have hu3 : u₀ 3 = 0 := by simp [u₀, oneHarm, h31, h3n1]
    have hT3 : Tmap a u₀ 3 - u₀ 3 = Rvec a u₀ 3 / denomVal a u₀ := by
      simp [Tmap, h30, h31, h3n1, hu3]
    rw [hT3, hR3, abs_div, abs_of_pos hden0_pos]
    have hnum : |(-1 / 2 : ℝ) * z ^ 2 * u1 ^ 3| ≤ (1 / 2 : ℝ) * (z / 53) * (16 / 100) ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg z), abs_pow]
      have h12 : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [h12]
      have habsu : |u1| ≤ 16 / 100 := by rw [abs_of_neg hu1_neg]; linarith only [hu1_lo]
      have hu3' : |u1| ^ 3 ≤ (16 / 100) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) habsu 3
      have hz2' : z ^ 2 ≤ z / 53 := by nlinarith only [hz_pos, hz_le]
      nlinarith only [hu3', hz2', hz_pos]
    have hden_ge : (26 / 100 : ℝ) ≤ denomVal a u₀ := by linarith only [hden0_ge, hz_pos]
    have hdiv : |(-1 / 2 : ℝ) * z ^ 2 * u1 ^ 3| / denomVal a u₀ ≤
        ((1 / 2 : ℝ) * (z / 53) * (16 / 100) ^ 3) / (26 / 100) := by
      calc |(-1 / 2 : ℝ) * z ^ 2 * u1 ^ 3| / denomVal a u₀
          ≤ ((1 / 2 : ℝ) * (z / 53) * (16 / 100) ^ 3) / denomVal a u₀ :=
            div_le_div_of_nonneg_right hnum hden0_pos.le
        _ ≤ ((1 / 2 : ℝ) * (z / 53) * (16 / 100) ^ 3) / (26 / 100) :=
            div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hz_pos])) (by norm_num))
              (by norm_num) hden_ge
    linarith only [hdiv, hz_pos]
  rw [hl1_eq]
  linarith only [hd0, hd1, hd2, hd3, hz_pos]

/-- Uniform Fourier construction for m = n + 1 ≥ 53. -/
theorem large_order {n : ℕ} (hn : 52 ≤ n) :
    ∃ K : ShapeMatrix n, HasRegularMorley K ∧ NoReflection K := by
  let m : ℕ := n + 1
  have hm53 : 53 ≤ m := by omega
  have hm7 : 7 ≤ m := by omega
  have : NeZero m := ⟨Nat.succ_ne_zero n⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm53R : (53 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm53
  let z : ℝ := 1 / (m : ℝ)
  have hz_pos : 0 < z := by positivity
  have hz_le : z ≤ 1 / 53 := by
    dsimp only [z]; rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hm53R
  let a : ℝ := Real.sqrt 3 + z / 3
  let u1 : ℝ := (8 * Real.sqrt 3 - 14) - (4 / 5 : ℝ) * z
  let u₀ : ZMod m → ℝ := oneHarm u1
  let ρ : ℝ := (8 / 5 : ℝ) * z
  have hρ_pos : 0 < ρ := by positivity
  obtain ⟨hr_lo, hr_hi⟩ := sqrt3_bounds
  have hr2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha_ge1 : 1 ≤ a := by dsimp only [a]; linarith only [hr_lo, hz_pos]
  have ha_lo : (173205 / 100000 : ℝ) ≤ a := by dsimp only [a]; linarith only [hr_lo, hz_pos]
  have ha_hi : a ≤ 174 / 100 := by dsimp only [a]; linarith only [hr_hi, hz_le]
  have hu1_neg : u1 < 0 := by dsimp only [u1]; linarith only [hr_hi, hz_pos]
  have hu1_abs_lo : (1435 / 10000 : ℝ) ≤ |u1| := by
    rw [abs_of_neg hu1_neg]; dsimp only [u1]; linarith only [hr_hi, hz_pos]
  have hu1_abs_hi : |u1| ≤ 16 / 100 := by
    rw [abs_of_neg hu1_neg]; dsimp only [u1]; linarith only [hr_lo, hz_le]
  have hu₀_even : ∀ k, u₀ (-k) = u₀ k := oneHarm_even u1
  have hu₀_1 : u₀ 1 = u1 := by simp [u₀, oneHarm]
  have hu₀_norm : l1Norm u₀ = 2 * |u1| := oneHarm_l1Norm hm7 u1
  have hu₀_w0 : w0Val u₀ = 2 * u1 := oneHarm_w0 hm7 u1
  have hp1_eq : -p1Val a = 3 + Real.sqrt 3 * z + z ^ 2 / 6 := by
    dsimp only [p1Val, a]; linear_combination (3 / 2 : ℝ) * hr2
  have hp1_ge3 : 3 ≤ -p1Val a := by rw [hp1_eq]; nlinarith only [hr_lo, hz_pos]
  -- Bounds on yVal a u in B_1(u₀, ρ)
  have hy_lo_bd : ∀ u, (∀ k, u (-k) = u k) → l1Norm (u - u₀) ≤ ρ → (1731 / 1000 : ℝ) ≤ yVal a u := by
    intro u _ hball
    have hdiff : |w0Val u - w0Val u₀| ≤ ρ := by
      have hsub : w0Val u - w0Val u₀ = ∑ k : ZMod m, (u - u₀) k := by
        unfold w0Val; rw [← Finset.sum_sub_distrib]; rfl
      rw [hsub]; exact (abs_sum_le_l1Norm (u - u₀)).trans hball
    have hw_lo : 2 * u1 - ρ ≤ w0Val u := by rw [← hu₀_w0]; linarith only [(abs_le.mp hdiff).1]
    have hy_ge : a + (2 * u1 - ρ) * z ≤ yVal a u := by
      dsimp only [yVal, z]
      have : (2 * u1 - ρ) / (m : ℝ) ≤ w0Val u / (m : ℝ) :=
        div_le_div_of_nonneg_right hw_lo hm_pos.le
      linarith only [this, show (2 * u1 - ρ) * (1 / (m : ℝ)) = (2 * u1 - ρ) / (m : ℝ) by ring]
    dsimp only [a, u1, ρ] at hy_ge
    nlinarith only [hy_ge, hr_lo, hr_hi, hz_pos, hz_le]
  have hy_hi_bd : ∀ u, (∀ k, u (-k) = u k) → l1Norm (u - u₀) ≤ ρ → yVal a u ≤ 1734 / 1000 := by
    intro u _ hball
    have hdiff : |w0Val u - w0Val u₀| ≤ ρ := by
      have hsub : w0Val u - w0Val u₀ = ∑ k : ZMod m, (u - u₀) k := by
        unfold w0Val; rw [← Finset.sum_sub_distrib]; rfl
      rw [hsub]; exact (abs_sum_le_l1Norm (u - u₀)).trans hball
    have hw_hi : w0Val u ≤ 2 * u1 + ρ := by rw [← hu₀_w0]; linarith only [(abs_le.mp hdiff).2]
    have hy_le : yVal a u ≤ a + (2 * u1 + ρ) * z := by
      dsimp only [yVal, z]
      have : w0Val u / (m : ℝ) ≤ (2 * u1 + ρ) / (m : ℝ) :=
        div_le_div_of_nonneg_right hw_hi hm_pos.le
      linarith only [this, show (2 * u1 + ρ) * (1 / (m : ℝ)) = (2 * u1 + ρ) / (m : ℝ) by ring]
    dsimp only [a, u1, ρ] at hy_le
    nlinarith only [hy_le, hr_lo, hr_hi, hz_pos, hz_le]
  -- Bound on 2 * |Rvec a v 1| in B_1(u₀, ρ)
  have hR1_bd : ∀ v, (∀ k, v (-k) = v k) → l1Norm (v - u₀) ≤ ρ →
      2 * |Rvec a v 1| ≤ (29 / 10 : ℝ) * z ^ 2 := by
    intro v hv_ev hv_ball
    have h1n : (1 : ZMod m) ≠ -1 := zmod_one_ne_neg_one hm7
    have h10 : (1 : ZMod m) ≠ 0 := zmod_one_ne_zero hm7
    have h12 : (1 : ZMod m) ≠ 2 := by
      simpa using zmod_ne_of_lt (m := m) 1 2 (by omega) (by omega) (by decide)
    have h1n2 : (1 : ZMod m) ≠ -2 := by
      simpa using zmod_ne_neg_of_add_lt (m := m) 1 2 (by omega) (by omega)
    have hcu₀ : conv u₀ u₀ 1 = 0 := by
      rw [oneHarm_conv_sq hm7 u1 1]
      simp only [h10, h12, h1n2, or_self, ↓reduceIte]
    have hv_norm : l1Norm v ≤ 36 / 100 := by
      have h1 : l1Norm v ≤ l1Norm (v - u₀) + l1Norm u₀ := by
        simpa using l1Norm_add_le (v - u₀) u₀
      rw [hu₀_norm] at h1
      dsimp only [ρ] at hv_ball
      linarith only [h1, hv_ball, hu1_abs_hi, hz_le]
    have hcvv1 : 2 * |conv v v 1| ≤ (1088 / 1000 : ℝ) * z := by
      have heq : conv v v 1 = (conv v v - conv u₀ u₀) 1 := by simp [hcu₀]
      rw [heq]
      have hev_diff : ∀ k, (conv v v - conv u₀ u₀) (-k) = (conv v v - conv u₀ u₀) k := fun k => by
        simp only [Pi.sub_apply, conv_even hv_ev hv_ev k, conv_even hu₀_even hu₀_even k]
      have hpair := pair_abs_le_l1Norm hev_diff 1 h1n
      have hlip := l1Norm_conv_sq_sub_le v u₀
      have hsum_le : l1Norm v + l1Norm u₀ ≤ 68 / 100 := by
        rw [hu₀_norm]; linarith only [hv_norm, hu1_abs_hi]
      have hmul : (l1Norm v + l1Norm u₀) * l1Norm (v - u₀) ≤ (68 / 100 : ℝ) * ρ :=
        mul_le_mul hsum_le hv_ball (l1Norm_nonneg _) (by norm_num)
      dsimp only [ρ] at hmul
      linarith only [hpair, hlip, hmul]
    have hcvvv1 : 2 * |conv (conv v v) v 1| ≤ (36 / 100 : ℝ) ^ 3 := by
      have hev3 : ∀ k, conv (conv v v) v (-k) = conv (conv v v) v k :=
        conv_even (conv_even hv_ev hv_ev) hv_ev
      have hpair := pair_abs_le_l1Norm hev3 1 h1n
      have h2 : l1Norm (conv v v) ≤ (36 / 100 : ℝ) ^ 2 := by
        calc l1Norm (conv v v) ≤ l1Norm v * l1Norm v := l1Norm_conv_le v v
          _ ≤ (36 / 100) * (36 / 100) := mul_le_mul hv_norm hv_norm (l1Norm_nonneg v) (by norm_num)
          _ = (36 / 100) ^ 2 := by ring
      have h3 : l1Norm (conv (conv v v) v) ≤ (36 / 100 : ℝ) ^ 3 := by
        calc l1Norm (conv (conv v v) v) ≤ l1Norm (conv v v) * l1Norm v := l1Norm_conv_le _ _
          _ ≤ (36 / 100) ^ 2 * (36 / 100) := mul_le_mul h2 hv_norm (l1Norm_nonneg v) (by norm_num)
          _ = (36 / 100) ^ 3 := by ring
      linarith only [hpair, h3]
    have hR_tri : 2 * |Rvec a v 1| ≤
        (3 * a / 2) * z * (2 * |conv v v 1|) + (1 / 2 : ℝ) * z ^ 2 * (2 * |conv (conv v v) v 1|) := by
      unfold Rvec p2Val
      have h1 := abs_add_le ((-3 * a / 2 / (m : ℝ)) * conv v v 1)
        (((-1 / 2 : ℝ) / ((m : ℝ) ^ 2)) * conv (conv v v) v 1)
      rw [abs_mul, abs_mul] at h1
      have ha1 : |-3 * a / 2 / (m : ℝ)| = (3 * a / 2) * z := by
        have : -3 * a / 2 / (m : ℝ) = -((3 * a / 2) * z) := by dsimp only [z]; ring
        rw [this, abs_neg, abs_of_nonneg (by positivity)]
      have ha2 : |(-1 / 2 : ℝ) / ((m : ℝ) ^ 2)| = (1 / 2 : ℝ) * z ^ 2 := by
        have : (-1 / 2 : ℝ) / ((m : ℝ) ^ 2) = -((1 / 2 : ℝ) * z ^ 2) := by dsimp only [z]; ring
        rw [this, abs_neg, abs_of_nonneg (by positivity)]
      rw [ha1, ha2] at h1
      linarith only [h1]
    have ht1 : (3 * a / 2) * z * (2 * |conv v v 1|) ≤ (3 * (174 / 100) / 2) * z * ((1088 / 1000 : ℝ) * z) := by
      have hc : (3 * a / 2) * z ≤ (3 * (174 / 100) / 2) * z := by nlinarith only [ha_hi, hz_pos]
      exact mul_le_mul hc hcvv1 (by positivity) (by positivity)
    have ht2 : (1 / 2 : ℝ) * z ^ 2 * (2 * |conv (conv v v) v 1|) ≤ (1 / 2 : ℝ) * z ^ 2 * (36 / 100 : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left hcvvv1 (by positivity)
    nlinarith only [hR_tri, ht1, ht2, sq_nonneg z]
  -- Apply Tmap_lipschitz_on_ball with L = 1 / 2
  have htail_u₀ : ∀ k ∈ tailSet m, u₀ k = 0 := by
    intro k hk
    have hm' := (Finset.mem_filter.mp hk).2
    simp [u₀, oneHarm, hm'.2.1, hm'.2.2]
  have htail_sum : ∑ k ∈ tailSet m, |u₀ k| = 0 :=
    Finset.sum_eq_zero (fun k hk => by rw [htail_u₀ k hk, abs_zero])
  -- At a nonzero self-inverse frequency the seed's quadratic convolution
  -- vanishes. The small spectral box at this frequency is invariant.
  have hself₀ : ModeBound ρ u₀ := by
    intro k _ hk
    have hn (j : ZMod m) (hj : j ≠ -j) : k ≠ j := fun he => hj (he ▸ hk)
    have h1 := zmod_one_ne_neg_one hm7
    have hneg : (-1 : ZMod m) ≠ -(-1) := by simpa using Ne.symm h1
    simp [u₀, oneHarm, hn 1 h1, hn (-1) hneg]
    positivity
  have hselfMap : ∀ u, (∀ k, u (-k) = u k) → l1Norm (u-u₀) ≤ ρ →
      ModeBound ρ u → ModeBound ρ (Tmap a u) := by
    intro u hu hball hself k hk hkneg
    have hn (j : ZMod m) (hj : j ≠ -j) : k ≠ j := fun he => hj (he ▸ hkneg)
    have h1 := zmod_one_ne_neg_one hm7
    have h2 : (2 : ZMod m) ≠ -2 :=
      zmod_ne_neg_of_add_lt (m := m) 2 2 (by omega) (by omega)
    have hn1 : (-1 : ZMod m) ≠ -(-1) := by simpa using Ne.symm h1
    have hn2 : (-2 : ZMod m) ≠ -(-2) := by simpa using Ne.symm h2
    have hseed : conv u₀ u₀ k = 0 := by
      rw [show u₀ = oneHarm u1 by rfl, oneHarm_conv_sq hm7]
      simp [hk, hn 2 h2, hn (-2) hn2]
    have huNorm : l1Norm u ≤ 36/100 := by
      have h := l1Norm_add_le (u-u₀) u₀
      rw [sub_add_cancel, hu₀_norm] at h
      dsimp only [ρ] at hball
      linarith only [h,hball,hu1_abs_hi,hz_le]
    have hsq : |conv u u k| ≤ (11/10 : ℝ)*z := by
      have h₁ : |conv u u k| ≤ l1Norm (conv u u - conv u₀ u₀) := by
        simpa [hseed] using (abs_le_l1Norm (conv u u - conv u₀ u₀) k)
      have h₂ := l1Norm_conv_sq_sub_le u u₀
      have h₃ : (l1Norm u + l1Norm u₀) * l1Norm (u-u₀) ≤ (68/100 : ℝ)*ρ := by
        apply mul_le_mul _ hball (l1Norm_nonneg _) (by norm_num)
        rw [hu₀_norm]
        linarith only [huNorm,hu1_abs_hi]
      dsimp only [ρ] at h₃
      linarith only [h₁,h₂,h₃,hz_pos]
    have hcu : |conv (conv u u) u k| ≤ 1/10 := by
      have h₁ := abs_le_l1Norm (conv (conv u u) u) k
      have h₂ := l1Norm_conv_le (conv u u) u
      have h₃ : l1Norm (conv u u) ≤ (36/100 : ℝ)^2 := by
        rw [pow_two]
        exact (l1Norm_conv_le u u).trans (mul_self_le_mul_self (l1Norm_nonneg _) huNorm)
      have h₄ := mul_le_mul h₃ huNorm (l1Norm_nonneg u) (by positivity)
      linarith only [h₁,h₂,h₄]
    have ha : 0 ≤ a := by linarith only [ha_ge1]
    have hR : |Rvec a u k| ≤ 3*z^2 := by
      have hq : p2Val a / (m : ℝ) = -(3*a/2*z) := by dsimp [p2Val,z]; ring
      have hc : (-1/2 : ℝ) / ((m : ℝ)^2) = -(z^2/2) := by dsimp [z]; ring
      unfold Rvec
      rw [hq,hc]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_mul,abs_neg,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 3*a/2*z),
        abs_of_nonneg (by positivity : 0 ≤ z^2/2)]
      have h₁ := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 3*a/2*z)
      have h₂ := mul_le_mul_of_nonneg_left hcu (by positivity : 0 ≤ z^2/2)
      have h₃ := mul_nonneg (sub_nonneg.mpr ha_hi) (sq_nonneg z)
      nlinarith only [h₁,h₂,h₃,sq_nonneg z]
    have hy₁ := hy_lo_bd u hu hball
    have hy₂ := hy_hi_bd u hu hball
    have hs₁ : 0 ≤ sVal a u := by unfold sVal; linarith
    have hs₂ : sVal a u ≤ 2 := by unfold sVal; linarith
    have hd : (1/4 : ℝ) ≤ denomVal a u := by
      unfold denomVal
      have h := mul_nonneg (sub_nonneg.mpr hy₂) (show 0 ≤ yVal a u + 1734/1000 + 1 by linarith)
      nlinarith only [hp1_ge3,h]
    have hmode : |u k| ≤ (4/5)*z := by
      have h := hself k hk hkneg
      dsimp only [ρ] at h
      linarith only [h]
    have hsq' : (u k)^2 ≤ ((4/5)*z)^2 := by
      rw [← sq_abs (u k)]
      exact pow_le_pow_left₀ (abs_nonneg _) hmode 2
    have hnum : |-sVal a u * (u k)^2 + Rvec a u k| ≤ 5*z^2 := by
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_neg,abs_of_nonneg hs₁,abs_of_nonneg (sq_nonneg (u k))]
      have h := mul_le_mul hs₂ hsq' (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
      nlinarith only [h,hR,sq_nonneg z]
    rw [Tmap, if_neg hk, if_neg (not_or.mpr ⟨hn 1 h1, hn (-1) hn1⟩), abs_div,
      abs_of_pos (show 0 < denomVal a u by linarith only [hd])]
    have h := div_le_div_of_nonneg_left (show 0 ≤ 5*z^2 by positivity) (by norm_num) hd
    have hz2 : z^2 ≤ z/53 := by nlinarith only [hz_pos,hz_le]
    dsimp only [ρ]
    linarith only [div_le_div_of_nonneg_right hnum (by linarith only [hd]),h,hz2,hz_pos]
  have hlip : ∀ u v, (∀ k, u (-k) = u k) → l1Norm (u - u₀) ≤ ρ → ModeBound ρ u →
                     (∀ k, v (-k) = v k) → l1Norm (v - u₀) ≤ ρ → ModeBound ρ v →
                     l1Norm (Tmap a u - Tmap a v) ≤ (1 / 2 : ℝ) * l1Norm (u - v) := by
    refine Tmap_lipschitz_on_ball hm7 a ha_ge1 u₀ hu₀_even ρ hρ_pos
      (1731 / 1000) (1734 / 1000) (36 / 100) (128 / 1000) (18 / 100) (259 / 1000)
      ((4 / 5 : ℝ) * z) ((32 / 25 : ℝ) * z ^ 2) ((34 / 100 : ℝ) * z) ((29 / 10 : ℝ) * z ^ 2)
      (1 / 2)
      (by norm_num) (by norm_num) hy_lo_bd hy_hi_bd
      ?_ (by norm_num) ?_ ?_ (by norm_num) ?_ (by positivity) ?_ ?_ ?_ hR1_bd hp1_ge3 ?_
    · rw [hu₀_norm]; dsimp only [ρ]; linarith only [hu1_abs_hi, hz_le]
    · rw [hu₀_1]; dsimp only [ρ]; linarith only [hu1_abs_lo, hz_le]
    · rw [hu₀_1]; dsimp only [ρ]; linarith only [hu1_abs_hi, hz_le]
    · linarith only [hp1_ge3]
    · intro k hk; rw [htail_u₀ k hk, abs_zero, zero_add]; dsimp only [ρ]; linarith
    · rw [htail_sum, zero_add]; dsimp only [ρ]; ring_nf; rfl
    · have h1 : (3 * a / (2 * (m : ℝ))) * (36 / 100 : ℝ) ^ 2 = (3 * a / 2) * (36 / 100 : ℝ) ^ 2 * z := by
        dsimp only [z]; ring
      have h2 : (1 / (2 * (m : ℝ) ^ 2)) * (36 / 100 : ℝ) ^ 3 = (1 / 2 : ℝ) * (36 / 100 : ℝ) ^ 3 * z ^ 2 := by
        dsimp only [z]; ring
      rw [h1, h2]
      have hz2 : z ^ 2 ≤ z / 53 := by nlinarith only [hz_pos, hz_le]
      nlinarith only [ha_hi, hz_pos, hz2]
    · -- Verify the scalar contraction inequality L_comm + max L_D1 L_D2 ≤ 1/2!
      dsimp only
      have hm_z : (1 : ℝ) / (m : ℝ) = z := rfl
      have h_ls : (1 : ℝ) / (2 * (m : ℝ)) = z / 2 := by dsimp only [z]; ring
      have h_lden : (1 + 2 * (1734 / 1000 : ℝ)) / (m : ℝ) = (4468 / 1000 : ℝ) * z := by
        dsimp only [z]; ring
      have h_lg0 : (3 * (1734 / 1000 : ℝ) ^ 2 - 3) / 2 / (m : ℝ) = (3010134 / 1000000 : ℝ) * z := by
        dsimp only [z]; ring
      have h_l1 : ((3 * a ^ 2 - 3) / (1731 / 1000 + 2 : ℝ) ^ 2 + 2) / (m : ℝ) ≤ (244 / 100 : ℝ) * z := by
        have h3a : 3 * a ^ 2 - 3 ≤ 3 * (174 / 100 : ℝ) ^ 2 - 3 := by nlinarith only [ha_lo, ha_hi]
        have hfrac : (3 * a ^ 2 - 3) / (1731 / 1000 + 2 : ℝ) ^ 2 + 2 ≤ 244 / 100 := by
          have := div_le_div_of_nonneg_right h3a (by norm_num : (0 : ℝ) ≤ (1731 / 1000 + 2 : ℝ) ^ 2)
          linarith only [this]
        have hrew : ((3 * a ^ 2 - 3) / (1731 / 1000 + 2 : ℝ) ^ 2 + 2) / (m : ℝ) =
            ((3 * a ^ 2 - 3) / (1731 / 1000 + 2 : ℝ) ^ 2 + 2) * z := by dsimp only [z]; ring
        rw [hrew]; exact mul_le_mul_of_nonneg_right hfrac hz_pos.le
      have h_lr : (3 * a / (2 * (m : ℝ))) * (2 * (36 / 100 : ℝ)) +
          (1 / (2 * (m : ℝ) ^ 2)) * (3 * (36 / 100 : ℝ) ^ 2) ≤ (190 / 100 : ℝ) * z := by
        have hrew : (3 * a / (2 * (m : ℝ))) * (2 * (36 / 100 : ℝ)) +
            (1 / (2 * (m : ℝ) ^ 2)) * (3 * (36 / 100 : ℝ) ^ 2) =
            (3 * (36 / 100 : ℝ) * a) * z + (3 * (36 / 100 : ℝ) ^ 2 / 2) * z ^ 2 := by
          dsimp only [z]; ring
        rw [hrew]
        have hz2 : z ^ 2 ≤ z / 53 := by nlinarith only [hz_pos, hz_le]
        nlinarith only [ha_hi, hz_pos, hz2]
      have h_lg0_div : (3 * (1734 / 1000 : ℝ) ^ 2 - 3) / 2 / (m : ℝ) / (-p1Val a) ≤ (101 / 100 : ℝ) * z := by
        rw [h_lg0]
        calc (3010134 / 1000000 : ℝ) * z / (-p1Val a)
            ≤ ((3010134 / 1000000 : ℝ) * z) / 3 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) hp1_ge3
          _ ≤ (101 / 100 : ℝ) * z := by linarith only [hz_pos]
      have h_rw : max ((1 : ℝ) / 3) (max (1 / ((1731 / 1000 + 2) / 2 * (128 / 1000)))
          (1 / (259 / 1000))) = 1 / ((1731 / 1000 + 2) / 2 * (128 / 1000)) := by
        have h1 : (1 : ℝ) / (259 / 1000) ≤ 1 / ((1731 / 1000 + 2) / 2 * (128 / 1000)) := by norm_num
        have h2 : (1 : ℝ) / 3 ≤ 1 / ((1731 / 1000 + 2) / 2 * (128 / 1000)) := by norm_num
        rw [max_eq_left h1, max_eq_right h2]
      have h_rw_lr : max ((1 : ℝ) / 3) (max (1 / ((1731 / 1000 + 2) / 2 * (128 / 1000)))
          (1 / (259 / 1000))) * ((3 * a / (2 * (m : ℝ))) * (2 * (36 / 100 : ℝ)) +
          (1 / (2 * (m : ℝ) ^ 2)) * (3 * (36 / 100 : ℝ) ^ 2)) ≤ (796 / 100 : ℝ) * z := by
        rw [h_rw]
        have hmul := mul_le_mul_of_nonneg_left h_lr (by norm_num : (0 : ℝ) ≤ 1 / ((1731 / 1000 + 2) / 2 * (128 / 1000)))
        linarith only [hmul, hz_pos]
      rw [h_ls, h_lden]
      have h_max_D : max ((29 / 10 : ℝ) * z ^ 2 * ((1734 / 1000 + 2) / 2 / 2) /
            ((1731 / 1000 + 2) / 2 * (128 / 1000)) ^ 2)
          ((1734 / 1000 + 2) / 2 * (2 * ((4 / 5 : ℝ) * z)) / (259 / 1000)) ≤ (116 / 10 : ℝ) * z := by
        apply max_le
        · have hz2 : z ^ 2 ≤ z / 53 := by nlinarith only [hz_pos, hz_le]
          have hrew : (29 / 10 : ℝ) * z ^ 2 * ((1734 / 1000 + 2) / 2 / 2) /
              ((1731 / 1000 + 2) / 2 * (128 / 1000)) ^ 2 =
              ((29 / 10 : ℝ) * ((1734 / 1000 + 2) / 2 / 2) /
                ((1731 / 1000 + 2) / 2 * (128 / 1000)) ^ 2) * z ^ 2 := by ring
          rw [hrew]; nlinarith only [hz2, hz_pos]
        · linarith only [hz_pos]
      have hz2 : z ^ 2 ≤ z / 53 := by nlinarith only [hz_pos, hz_le]
      have hz3 : z ^ 3 ≤ z / (53 ^ 2) := by nlinarith only [hz_pos, hz_le, hz2]
      have h_t3 : (29 / 10 : ℝ) * z ^ 2 * (z / 2) * (18 / 100) /
          ((1731 / 1000 + 2) / 2 * (128 / 1000)) ^ 2 ≤ (2 / 100 : ℝ) * z := by
        have hrew : (29 / 10 : ℝ) * z ^ 2 * (z / 2) * (18 / 100) /
            ((1731 / 1000 + 2) / 2 * (128 / 1000)) ^ 2 =
            ((29 / 10 : ℝ) / 2 * (18 / 100) / ((1731 / 1000 + 2) / 2 * (128 / 1000)) ^ 2) * z ^ 3 := by ring
        rw [hrew]; nlinarith only [hz3, hz_pos]
      have h_t4 : z / 2 * ((32 / 25 : ℝ) * z ^ 2) / (259 / 1000) ≤ (2 / 100 : ℝ) * z := by
        have hrew : z / 2 * ((32 / 25 : ℝ) * z ^ 2) / (259 / 1000) =
            ((16 / 25 : ℝ) / (259 / 1000)) * z ^ 3 := by ring
        rw [hrew]; nlinarith only [hz3, hz_pos]
      have h_t5 : ((1734 / 1000 + 2) / 2 * ((32 / 25 : ℝ) * z ^ 2) + (34 / 100 : ℝ) * z) *
          ((4468 / 1000 : ℝ) * z) / (259 / 1000) ^ 2 ≤ (50 / 100 : ℝ) * z := by
        have hrew : ((1734 / 1000 + 2) / 2 * ((32 / 25 : ℝ) * z ^ 2) + (34 / 100 : ℝ) * z) *
            ((4468 / 1000 : ℝ) * z) / (259 / 1000) ^ 2 =
            ((1734 / 1000 + 2) / 2 * (32 / 25 : ℝ) * (4468 / 1000) / (259 / 1000) ^ 2) * z ^ 3 +
            ((34 / 100 : ℝ) * (4468 / 1000) / (259 / 1000) ^ 2) * z ^ 2 := by ring
        rw [hrew]; nlinarith only [hz2, hz3, hz_pos]
      linarith only [h_lg0_div, h_l1, h_t3, h_t4, h_t5, h_rw_lr, h_max_D, hz_le, hz_pos]
  -- Apply exists_fixedPt_Tmap
  have hstep : l1Norm (Tmap a u₀ - u₀) ≤ (1 - 1 / 2) * ρ := by
    have h := large_step0_bound hm53
    dsimp only [ρ]
    linarith only [h]
  obtain ⟨u, hu_ev, hu_ball, hu_fix⟩ := exists_fixedPt_Tmap a u₀ hu₀_even ρ (1 / 2)
    hρ_pos (by norm_num) (by norm_num) hstep hself₀ hselfMap hlip
  -- Verify side conditions of circulant_of_fixedPt!
  have hy_lo : (1731 / 1000 : ℝ) ≤ yVal a u := hy_lo_bd u hu_ev hu_ball
  have hy_hi : yVal a u ≤ 1734 / 1000 := hy_hi_bd u hu_ev hu_ball
  have hs_pos : 0 < sVal a u := by dsimp only [sVal]; linarith only [hy_lo]
  have hu_norm : l1Norm u ≤ 36 / 100 := by
    have h1 : l1Norm u ≤ l1Norm (u - u₀) + l1Norm u₀ := by simpa using l1Norm_add_le (u - u₀) u₀
    rw [hu₀_norm] at h1; dsimp only [ρ] at hu_ball; linarith only [h1, hu_ball, hu1_abs_hi, hz_le]
  have h1n : (1 : ZMod m) ≠ -1 := zmod_one_ne_neg_one hm7
  have hu1_diff : 2 * |u 1 - u₀ 1| ≤ ρ := by
    have hev : ∀ k, (u - u₀) (-k) = (u - u₀) k := fun k => by simp only [Pi.sub_apply, hu_ev k, hu₀_even k]
    exact (pair_abs_le_l1Norm hev 1 h1n).trans hu_ball
  have hu1_abs : (128 / 1000 : ℝ) ≤ |u 1| := by
    have h := abs_sub_abs_le_abs_sub (u₀ 1) (u 1); rw [abs_sub_comm, hu₀_1] at h
    rw [hu₀_1] at hu1_diff
    dsimp only [ρ] at hu1_diff; linarith only [h, hu1_diff, hu1_abs_lo, hz_le]
  have hu1_ne : u 1 ≠ 0 := abs_pos.mp (by linarith only [hu1_abs])
  have hden_pos : 0 < denomVal a u := by
    dsimp only [denomVal]
    nlinarith only [hp1_ge3, hy_lo, hy_hi]
  obtain ⟨hfp0, hfp_ne⟩ := Tmap_fixedPt_eqs a hu_ev hu_fix (by linarith only [hp1_ge3])
    hs_pos.ne' hu1_ne hden_pos.ne'
  have tail_small (k : ZMod m) (hk : k ≠ 1) (hkn : k ≠ -1) : |u k| ≤ 4/100 := by
    have h0 : u₀ k = 0 := by simp [u₀, oneHarm, hk, hkn]
    have hdiff : |(u - u₀) k| ≤ ρ :=
      (abs_le_l1Norm (u - u₀) k).trans hu_ball
    simp only [Pi.sub_apply, h0, sub_zero] at hdiff
    dsimp only [ρ] at hdiff
    linarith only [hdiff, hz_le]
  have hdistinct (k : ℕ) (hk : k = 2 ∨ k = 3) : u 1 ≠ u (k : ZMod m) := by
    have hne := zmod_ne_of_lt (m := m) k 1 (by omega) (by omega) (by omega)
    have hneg := zmod_ne_neg_of_add_lt (m := m) k 1 (by omega) (by omega)
    have hsmall := tail_small (k : ZMod m) (by simpa using hne) (by simpa using hneg)
    intro he
    rw [he] at hu1_abs
    linarith only [hu1_abs, hsmall]
  have hu_k_le : ∀ k : ZMod m, |u k| ≤ 36 / 100 := fun k => (abs_le_l1Norm u k).trans hu_norm
  refine circulant_of_fixedPt a u hu_ev ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by simpa using hdistinct 2 (by decide)) (by simpa using hdistinct 3 (by decide))
  · dsimp only [yVal, w0Val, p1Val, Rvec, p2Val, m] at hfp0; push_cast at hfp0 ⊢; linarith only [hfp0]
  · intro k hk
    have h := hfp_ne k hk
    dsimp only [yVal, w0Val, p1Val, sVal, Rvec, p2Val, m] at h; push_cast at h ⊢; linarith only [h]
  · dsimp only [sVal, yVal, w0Val, m] at hs_pos; push_cast at hs_pos ⊢; exact hs_pos
  · have hdiv : (∑ k : ZMod m, |u k|) / (m : ℝ) ≤ (36 / 100 : ℝ) / 53 := by
      calc (∑ k : ZMod m, |u k|) / (m : ℝ) ≤ (36 / 100 : ℝ) / (m : ℝ) :=
            div_le_div_of_nonneg_right hu_norm hm_pos.le
        _ ≤ (36 / 100 : ℝ) / 53 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm53R
    dsimp only [m] at hdiv; push_cast at hdiv ⊢; linarith only [ha_lo, hdiv]
  · have hdiv : (∑ k : ZMod m, |u k|) / (m : ℝ) ≤ (36 / 100 : ℝ) / 53 := by
      calc (∑ k : ZMod m, |u k|) / (m : ℝ) ≤ (36 / 100 : ℝ) / (m : ℝ) :=
            div_le_div_of_nonneg_right hu_norm hm_pos.le
        _ ≤ (36 / 100 : ℝ) / 53 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm53R
    dsimp only [m] at hdiv; push_cast at hdiv ⊢; linarith only [ha_hi, hdiv]
  · have hn52 : (52 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hw0_le : |w0Val u| ≤ 36 / 100 := (abs_sum_le_l1Norm u).trans hu_norm
    have hdiv : w0Val u / (m : ℝ) ≤ (36 / 100 : ℝ) / 53 := by
      calc w0Val u / (m : ℝ) ≤ (36 / 100 : ℝ) / (m : ℝ) :=
            div_le_div_of_nonneg_right (abs_le.mp hw0_le).2 hm_pos.le
        _ ≤ (36 / 100 : ℝ) / 53 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm53R
    have hu0_lo : -(36 / 100 : ℝ) ≤ u 0 := (abs_le.mp (hu_k_le 0)).1
    dsimp only [w0Val, m] at hdiv; push_cast at hdiv ⊢
    nlinarith only [hn52, ha_lo, hu0_lo, hdiv]
  · intro k _
    have huk : u k ≤ 36 / 100 := (abs_le.mp (hu_k_le k)).2
    dsimp only [yVal, w0Val, m] at hy_lo; push_cast at hy_lo ⊢
    linarith only [hy_lo, huk]

end NeonMorley

open MorleyCert

namespace MorleyCert

structure Ball.Budget (r : ℚ) (b : Ball) (v : ℚ) : Prop where
  mid : |b.mid| ≤ v
  rad_nonneg : 0 ≤ b.rad
  rad : b.rad ≤ r*v

theorem Ball.Budget.point {r : ℚ} (hr : 0 ≤ r) (x : ℚ) : Budget r (Ball.point x) |x| :=
  ⟨le_rfl, le_rfl, mul_nonneg hr (abs_nonneg _)⟩

theorem Ball.Budget.add {r a b : ℚ} {u v : Ball} (ha : Budget r u a) (hb : Budget r v b) :
    Budget r (u.add v) (a+b) := by
  refine ⟨(abs_add_le ..).trans (add_le_add ha.mid hb.mid), add_nonneg ha.rad_nonneg hb.rad_nonneg, ?_⟩
  simpa [Ball.add,mul_add] using add_le_add ha.rad hb.rad

theorem Ball.Budget.neg {r a : ℚ} {u : Ball} (ha : Budget r u a) : Budget r u.neg a :=
  ⟨by simpa [Ball.neg] using ha.mid,ha.rad_nonneg,ha.rad⟩

theorem Ball.Budget.mul {r a b : ℚ} {u v : Ball} (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (ha : Budget r u a) (hb : Budget r v b) :
    Budget r (u.mul v) (3*a*b) := by
  have ha₀ := (abs_nonneg u.mid).trans ha.mid
  have hb₀ := (abs_nonneg v.mid).trans hb.mid
  have h₁ := mul_le_mul ha.mid hb.rad hb.rad_nonneg ha₀
  have h₂ := mul_le_mul hb.mid ha.rad ha.rad_nonneg hb₀
  have h₃ := mul_le_mul ha.rad hb.rad hb.rad_nonneg (mul_nonneg hr ha₀)
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hr hr₁) (mul_nonneg ha₀ hb₀)
  refine ⟨?_,by
    exact add_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) hb.rad_nonneg)
      (mul_nonneg (abs_nonneg _) ha.rad_nonneg)) (mul_nonneg ha.rad_nonneg hb.rad_nonneg),?_⟩
  · simp only [Ball.mul,abs_mul]
    have hh := mul_le_mul ha.mid hb.mid (abs_nonneg _) ha₀
    nlinarith only [hh,mul_nonneg ha₀ hb₀]
  · change |u.mid| *v.rad+|v.mid| *u.rad+u.rad*v.rad ≤ _
    nlinarith only [h₁,h₂,h₃,h₄]

theorem Ball.Budget.mono {r a b : ℚ} {u : Ball} (hr : 0 ≤ r) (ha : Budget r u a) (h : a ≤ b) :
    Budget r u b :=
  ⟨ha.mid.trans h,ha.rad_nonneg,ha.rad.trans (mul_le_mul_of_nonneg_left h hr)⟩

variable {ι : Type*}

def Poly.valueBudget : Poly ι → ℚ
  | .const q => |q|
  | .var _ => 2
  | .plus a b => valueBudget a + valueBudget b
  | .opp a => valueBudget a
  | .times a b => 3 * valueBudget a * valueBudget b

def Poly.slopeBudget : Poly ι → ℚ
  | .const _ => 0
  | .var _ => 1
  | .plus a b => slopeBudget a + slopeBudget b
  | .opp a => slopeBudget a
  | .times a b => 3 * slopeBudget a * valueBudget b + 3 * valueBudget a * slopeBudget b

theorem Poly.value_budget {r : ℚ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) (I : ι → Ball)
    (hI : ∀ i, Ball.Budget r (I i) 2) (f : Poly ι) :
    Ball.Budget r (f.encl I) f.valueBudget := by
  induction f with
  | const q => exact Ball.Budget.point hr q
  | var i => exact hI i
  | plus a b ha hb => exact ha.add hb
  | opp a ha => exact ha.neg
  | times a b ha hb => exact Ball.Budget.mul hr hr₁ ha hb

theorem Poly.slope_budget [DecidableEq ι] {r : ℚ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) (I : ι → Ball)
    (hI : ∀ i, Ball.Budget r (I i) 2) (f : Poly ι) (j : ι) :
    Ball.Budget r (f.slopeEncl I j) f.slopeBudget := by
  induction f with
  | const q => simpa [slopeEncl,slopeBudget] using Ball.Budget.point hr 0
  | var i =>
    have h := Ball.Budget.point hr (if i=j then 1 else 0)
    apply Ball.Budget.mono hr h
    split_ifs <;> norm_num [slopeBudget]
  | plus a b ha hb => exact ha.add hb
  | opp a ha => exact ha.neg
  | times a b ha hb =>
    exact (Ball.Budget.mul hr hr₁ ha (b.value_budget hr hr₁ I hI)).add
      (Ball.Budget.mul hr hr₁ (a.value_budget hr hr₁ I hI) hb)

theorem Poly.encl_mid {I J : ι → Ball} (h : ∀ i, (I i).mid = (J i).mid) (f : Poly ι) :
    (f.encl I).mid = (f.encl J).mid := by
  induction f <;> simp [encl,Ball.add,Ball.neg,Ball.mul, *]

theorem Poly.slope_mid [DecidableEq ι] {I J : ι → Ball} (h : ∀ i, (I i).mid = (J i).mid)
    (f : Poly ι) (j : ι) : (f.slopeEncl I j).mid = (f.slopeEncl J j).mid := by
  induction f <;> simp [slopeEncl,Ball.add,Ball.neg,Ball.mul,encl_mid h, *]

theorem Ball.sum_mid {m : ℕ} (x : Fin m → Ball) :
    (Ball.sum x).mid = ∑ k, (x k).mid := by
  have h (l : List Ball) : (Ball.sumList l).mid = (l.map Ball.mid).sum := by
    induction l with
    | nil => rfl
    | cons z l ih => simp [Ball.sumList,Ball.add,ih]
  rw [Ball.sum,h,List.map_ofFn,List.sum_ofFn]
  rfl

theorem Ball.sum_rad {m : ℕ} (x : Fin m → Ball) :
    (Ball.sum x).rad = ∑ k, (x k).rad := by
  have h (l : List Ball) : (Ball.sumList l).rad = (l.map Ball.rad).sum := by
    induction l with
    | nil => rfl
    | cons z l ih => simp [Ball.sumList,Ball.add,ih]
  rw [Ball.sum,h,List.map_ofFn,List.sum_ofFn]
  rfl

def intDot : ℕ → List ℤ → List ℤ → ℤ
  | n+1, a::as, b::bs => a*b + intDot n as bs
  | _, _, _ => 0

theorem intDot_sum (m : ℕ) (a b : List ℤ) :
    intDot m a b = ∑ i : Fin m, a[i.val]?.getD 0 * b[i.val]?.getD 0 := by
  induction m generalizing a b with
  | zero => simp [intDot]
  | succ m ih =>
    cases a <;> cases b <;> simp [intDot,Fin.sum_univ_succ,ih]

def qCap (m : ℕ) : ℕ := if m=20 then 64 else 16

def etaDen (_m : ℕ) : ℕ := 10000

theorem etaDen_pos (m : ℕ) : 0 < etaDen m := by norm_num [etaDen]

structure Quick (m : ℕ) where
  c : Fin m → List ℤ
  j : Fin m → List ℤ
  cd : ℕ
  jd : ℕ
  center : Fin m → ℚ
  radius : ℚ

variable {m : ℕ}

def Quick.cNum (d : Quick m) (i k : Fin m) : ℤ := (d.c i)[k.val]?.getD 0
def Quick.jNum (d : Quick m) (k j : Fin m) : ℤ := (d.j j)[k.val]?.getD 0

def Quick.newton (d : Quick m) : Newton m where
  inverse := fun i k => (d.cNum i k : ℚ)/(d.cd : ℚ)
  param := 0
  delta := 0
  center := d.center
  velocity := fun _ => 0
  radius := d.radius

def Quick.intError (d : Quick m) (i j : Fin m) : ℤ :=
  (if i=j then (d.cd : ℤ)*(d.jd : ℤ) else 0) - intDot m (d.c i) (d.j j)

def Quick.Cert (d : Quick m) : Prop :=
  0 < d.cd ∧ 0 < d.jd ∧
    (∀ i, 4 * (List.ofFn fun j => |d.intError i j|).sum ≤ (d.cd : ℤ)*(d.jd : ℤ)) ∧
    ∀ i, (List.ofFn fun j => |d.cNum i j|).sum ≤ (qCap m : ℤ) * (d.cd : ℤ)

instance (d : Quick m) : Decidable d.Cert := by unfold Quick.Cert; infer_instance

def Quick.jError (d : Quick m) (F : Fin m → Poly (Option (Fin m))) (i j : Fin m) : ℚ :=
  |(Poly.slopeEncl (fun a => Ball.point (d.newton.position a)) (some j) (F i)).mid -
    (d.jNum i j : ℚ)/(d.jd : ℚ)|

def Quick.Basic (d : Quick m) (F : Fin m → Poly (Option (Fin m))) : Prop :=
  0 ≤ d.radius ∧ d.radius ≤ 1 ∧ (m : ℚ) * (d.radius * 1000000000 + 1/(etaDen m : ℚ)) * (qCap m : ℚ) ≤ 1/4 ∧
  (∀ i, |d.center i| ≤ 2 ∧ (F i).slopeBudget ≤ 1000000000 ∧
    |Poly.eval d.newton.position (F i)| * (qCap m : ℚ) ≤ d.radius/2)

instance (d : Quick m) (F : Fin m → Poly (Option (Fin m))) : Decidable (d.Basic F) := by
  unfold Quick.Basic
  infer_instance

def Quick.Approx (d : Quick m) (F : Fin m → Poly (Option (Fin m))) : Prop :=
  d.Basic F ∧ ∀ i j, d.jError F i j ≤ 1/(etaDen m : ℚ)

instance (d : Quick m) (F : Fin m → Poly (Option (Fin m))) : Decidable (d.Approx F) := by
  unfold Quick.Approx
  infer_instance

set_option maxHeartbeats 1500000 in
theorem Quick.valid_of_fast (d : Quick m) (F : Fin m → Poly (Option (Fin m)))
    (hc : d.Cert) (hf : d.Approx F) : d.newton.Valid F := by
  rcases hc with ⟨hcd,hjd,hest,hnorm⟩
  rcases hf with ⟨⟨hr,hr₁,hsize,hB⟩,hJ⟩
  let n := d.newton
  let J (k j : Fin m) : ℚ := (d.jNum k j : ℚ)/(d.jd : ℚ)
  let η : ℚ := 1/(etaDen m : ℚ)
  have h1 : (0 : ℚ) < d.cd := by exact_mod_cast hcd
  have h2 : (0 : ℚ) < d.jd := by exact_mod_cast hjd
  have hM (i : Fin m) : (∑ j, |n.inverse i j|) ≤ (qCap m : ℚ) := by
    have hh := hnorm i
    rw [List.sum_ofFn] at hh
    have hh' : (∑ j, (|(d.cNum i j)| : ℚ)) ≤ (qCap m : ℚ)*(d.cd : ℚ) := by exact_mod_cast hh
    simp only [n,Quick.newton,abs_div,abs_of_pos h1,← Finset.sum_div]
    exact (div_le_iff₀ h1).mpr hh'
  have hE (i : Fin m) : (∑ j, |(if i=j then 1 else 0) - ∑ k, n.inverse i k * J k j|) ≤ 1/4 := by
    have hh := hest i
    rw [List.sum_ofFn] at hh
    have hh' : (4 : ℚ)*(∑ j, (|d.intError i j| : ℚ)) ≤ (d.cd : ℚ)*(d.jd : ℚ) := by exact_mod_cast hh
    have h (j : Fin m) : (if i=j then 1 else 0) - ∑ k, n.inverse i k * J k j =
        (d.intError i j : ℚ)/((d.cd : ℚ)*(d.jd : ℚ)) := by
      unfold Quick.intError
      rw [intDot_sum]
      push_cast
      change (if i=j then 1 else 0) - (∑ k, (d.cNum i k : ℚ)/(d.cd : ℚ) *
        ((d.jNum k j : ℚ)/(d.jd : ℚ))) = _
      simp_rw [div_mul_div_comm, ← Finset.sum_div, Quick.cNum, Quick.jNum]
      split_ifs <;> field_simp
      all_goals ring
    simp_rw [h,abs_div,abs_of_pos (mul_pos h1 h2),← Finset.sum_div]
    apply (div_le_iff₀ (mul_pos h1 h2)).mpr
    linarith only [hh']
  have hI (a : Option (Fin m)) : Ball.Budget d.radius (n.box n.radius a) 2 := by
    cases a with
    | none => constructor <;> norm_num [n,Quick.newton,Newton.box,hr]
    | some i =>
      refine ⟨(hB i).1,?_,?_⟩
      · simpa [n,Quick.newton,Newton.box] using hr
      · simp [n,Quick.newton,Newton.box]
        linarith only [hr]
  have hSlopeMid (k j : Fin m) :
      |(Poly.slopeEncl (n.box n.radius) (some j) (F k)).mid - J k j| ≤ η := by
    rw [Poly.slope_mid (J := fun a => Ball.point (n.position a)) (by intro a; cases a <;> rfl)]
    exact hJ k j
  let C := n.inverse
  let A (k j : Fin m) := Poly.slopeEncl (n.box n.radius) (some j) (F k)
  have hS (i j : Fin m) :
      (n.identityMinus F i j).bound ≤
        |(if i=j then 1 else 0) - ∑ k, C i k * J k j| +
          (d.radius*1000000000+η) * ∑ k, |C i k| := by
    have hSrad (k : Fin m) : (A k j).rad ≤ d.radius*1000000000 :=
      ((F k).slope_budget hr hr₁ _ hI _).rad.trans <| mul_le_mul_of_nonneg_left (hB k).2.1 hr
    have hm' : |∑ k, C i k * (J k j - (A k j).mid)| ≤ η * ∑ k, |C i k| := by
      rw [Finset.mul_sum]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul, mul_comm η, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (hSlopeMid k j) (abs_nonneg _)
    have hm (k : Fin m) : 0 ≤ |C i k| := abs_nonneg _
    unfold Newton.identityMinus Ball.bound Newton.preEncl
    simp only [Ball.add,Ball.neg,Ball.point,Ball.sum_mid,Ball.sum_rad,Ball.mul,mul_zero,zero_mul,zero_add,add_zero]
    change |(if i=j then 1 else 0) + -(∑ k, C i k * (A k j).mid)| +
      (∑ k, |C i k| * (A k j).rad) ≤ _
    rw [show ((if i=j then 1 else 0) : ℚ) + -(∑ k, C i k * (A k j).mid) =
       ((if i=j then 1 else 0) - ∑ k, C i k * J k j) + ∑ k, C i k*(J k j-(A k j).mid)
       by simp_rw [mul_sub,Finset.sum_sub_distrib]; ring]
    have hrad : (∑ k, |C i k| * (A k j).rad) ≤ (d.radius*1000000000)*(∑ k, |C i k|) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => (mul_le_mul_of_nonneg_left (hSrad k) (hm k)).trans_eq (mul_comm ..)
    have h1' : |((if i=j then 1 else 0) - ∑ k, C i k * J k j) +
        ∑ k, C i k*(J k j-(A k j).mid)| ≤
        |(if i=j then 1 else 0) - ∑ k, C i k * J k j|+η*(∑ k, |C i k|) :=
      (abs_add_le ..).trans (add_le_add_right hm' _)
    exact (add_le_add h1' hrad).trans_eq (by ring)
  refine ⟨le_rfl,hr,?_,?_⟩
  · intro i
    rw [List.sum_ofFn]
    apply (Finset.sum_le_sum fun j _ => hS i j).trans
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hη : 0 ≤ (m : ℚ) * (d.radius*1000000000+η) := by positivity
    have hQ := mul_le_mul_of_nonneg_left (hM i) hη
    dsimp [η] at hQ
    nlinarith only [hE i,hQ,hsize]
  · intro i
    change |n.residual F i| + 0*(n.resSlope F i).bound ≤ d.radius/2
    rw [zero_mul,add_zero]
    unfold Newton.residual
    rw [List.sum_ofFn]
    have hp : ∀ k, |Poly.eval n.position (F k)| ≤ d.radius/2/(qCap m : ℚ) :=
      fun k => (le_div_iff₀ (by unfold qCap; split_ifs <;> norm_num)).mpr (hB k).2.2
    calc
      _ ≤ ∑ k, |n.inverse i k * Poly.eval n.position (F k)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, |n.inverse i k| * (d.radius/2/(qCap m : ℚ)) := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hp k) (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        have hp₀ : (0 : ℚ) < qCap m := by unfold qCap; split_ifs <;> norm_num
          -- This bound is positive in both table formats.
        refine (mul_le_mul_of_nonneg_right (hM i) (by positivity)).trans_eq ?_
        field_simp

end MorleyCert
namespace MorleyCert

def Poly.midSlope {ι : Type*} [DecidableEq ι] (x : ι → ℚ) (i : ι) (p : Poly ι) : ℚ :=
  (p.slopeEncl (fun j => Ball.point (x j)) i).mid

variable {ι : Type*}

theorem Poly.encl_point_mid (x : ι → ℚ) (p : Poly ι) :
    (p.encl (fun i => Ball.point (x i))).mid = p.eval x := by
  induction p with
  | const q => rfl
  | var i => rfl
  | plus a b ha hb => exact congrArg₂ (· + ·) ha hb
  | opp a ha => exact congrArg Neg.neg ha
  | times a b ha hb => exact congrArg₂ (· * ·) ha hb

@[simp] theorem Poly.mids_add [DecidableEq ι] (x : ι → ℚ) (j : ι) (a b : Poly ι) :
    midSlope x j (a+b) = midSlope x j a + midSlope x j b := rfl
@[simp] theorem Poly.mids_sub [DecidableEq ι] (x : ι → ℚ) (j : ι) (a b : Poly ι) :
    midSlope x j (a-b) = midSlope x j a - midSlope x j b := by
  rw [sub_eq_add_neg]
  rfl
@[simp] theorem Poly.mids_mul [DecidableEq ι] (x : ι → ℚ) (j : ι) (a b : Poly ι) :
    midSlope x j (a*b) = midSlope x j a * b.eval x + a.eval x * midSlope x j b := by
  unfold midSlope
  change _ * (b.encl _).mid + (a.encl _).mid * _ = _
  rw [encl_point_mid,encl_point_mid]
@[simp] theorem Poly.mids_const [DecidableEq ι] (x : ι → ℚ) (j : ι) (c : ℚ) :
    midSlope x j (Poly.const c) = 0 := rfl
@[simp] theorem Poly.mids_var [DecidableEq ι] (x : ι → ℚ) (i j : ι) :
    midSlope x j (Poly.var i) = (if i=j then 1 else 0) := rfl
@[simp] theorem Poly.mids_0 [DecidableEq ι] (x : ι → ℚ) (j : ι) : midSlope x j 0 = 0 := rfl
@[simp] theorem Poly.mids_1 [DecidableEq ι] (x : ι → ℚ) (j : ι) : midSlope x j 1 = 0 := rfl
@[simp] theorem Poly.mids_3 [DecidableEq ι] (x : ι → ℚ) (j : ι) : midSlope x j 3 = 0 := rfl
@[simp] theorem Poly.mids_4 [DecidableEq ι] (x : ι → ℚ) (j : ι) : midSlope x j 4 = 0 := rfl
@[simp] theorem Poly.evq_add (x : ι → ℚ) (a b : Poly ι) :
    eval x (a+b) = eval x a + eval x b := rfl
@[simp] theorem Poly.evq_sub (x : ι → ℚ) (a b : Poly ι) :
    eval x (a-b) = eval x a - eval x b := by
  rw [sub_eq_add_neg]
  rfl
@[simp] theorem Poly.evq_mul (x : ι → ℚ) (a b : Poly ι) :
    eval x (a*b) = eval x a * eval x b := rfl
@[simp] theorem Poly.evq_const (x : ι → ℚ) (a : ℚ) : eval x (Poly.const a) = a := rfl
@[simp] theorem Poly.evq_var (x : ι → ℚ) (i : ι) : eval x (Poly.var i) = x i := rfl
@[simp] theorem Poly.evq_0 (x : ι → ℚ) : eval x 0 = 0 := rfl
@[simp] theorem Poly.evq_1 (x : ι → ℚ) : eval x 1 = 1 := rfl
@[simp] theorem Poly.evq_3 (x : ι → ℚ) : eval x 3 = 3 := rfl
@[simp] theorem Poly.evq_4 (x : ι → ℚ) : eval x 4 = 4 := rfl
@[simp] theorem Poly.mids_sum [DecidableEq ι] {m : ℕ} (x : ι → ℚ) (j : ι) (p : Fin m → Poly ι) :
    midSlope x j (Poly.sum p) = ∑ i, midSlope x j (p i) := by
  induction m with
  | zero => simp [Poly.sum]
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Poly.sum,List.ofFn_succ,List.foldr_cons,mids_add]
    exact congrArg (midSlope x j (p 0) + ·) (ih _)
@[simp] theorem Poly.evq_sum {m : ℕ} (x : ι → ℚ) (p : Fin m → Poly ι) :
    eval x (Poly.sum p) = ∑ i, eval x (p i) := by
  induction m with
  | zero => simp [Poly.sum]
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Poly.sum,List.ofFn_succ,List.foldr_cons,evq_add]
    exact congrArg (eval x (p 0) + ·) (ih _)

end MorleyCert

namespace MorleySmall

variable {p : ℕ} [NeZero p]

def qprof (c : CircVars p → ℚ) (a : ZMod p) : ℚ := if a=0 then 1 else c (short a)

theorem qprof_neg (c : CircVars p → ℚ) (a : ZMod p) : qprof c (-a) = qprof c a := by
  simp [qprof,short_neg]

def circSigma (c : CircVars p → ℚ) : ℚ :=
  (List.ofFn fun j : Fin p => qprof c (ZMod.finEquiv p j)).sum

omit [NeZero p] in theorem qprof_eval (d : Quick (p/2+1)) (a : ZMod p) :
    MorleyCert.Poly.eval d.newton.position (circTerm a) = qprof d.center a := by
  by_cases h : a=0 <;> simp [circTerm,qprof,h,Quick.newton,Newton.position]

theorem short_ne_of_ne {a : ZMod p} (h : a ≠ 0) : short a ≠ 0 := by
  intro ha
  rcases zmod_eq_short a with hh | hh <;> simp [ha,h] at hh

theorem cast_ne_of_ne {i : CircVars p} (hi : i ≠ 0) : ((i.val:ℕ) : ZMod p) ≠ 0 := by
  intro h
  have hh := short_nat i
  rw [h] at hh
  exact hi (by simpa [short] using hh.symm)

def pairMult (z : ZMod p) : ℚ := if z = -z then 1/2 else 1

theorem circ_slope_support (d : Quick (p/2+1))
    (j : CircVars p) (hj : j ≠ 0) (a : ZMod p) :
    MorleyCert.Poly.midSlope d.newton.position (some j) (circTerm a) =
      pairMult (j.val : ZMod p) *
        ((if a=(j.val:ZMod p) then 1 else 0) + (if a=-(j.val:ZMod p) then 1 else 0)) := by
  let jz : ZMod p := j.val
  have hj0 : jz ≠ 0 := cast_ne_of_ne hj
  change _ = pairMult jz * ((if a=jz then 1 else 0) + (if a=-jz then 1 else 0))
  by_cases h : a=0
  · subst a
    simp [circTerm,Ne.symm hj0,show (0:ZMod p) ≠ -jz by simp [hj0]]
  by_cases h₁ : a=jz
  · subst a
    have hm : MorleyCert.Poly.midSlope d.newton.position (some j) (circTerm jz) = 1 := by
      simp [circTerm, hj0, show short jz = j from short_nat j]
    rw [hm, if_pos rfl]
    by_cases he : jz = -jz
    · rw [if_pos he, pairMult, if_pos he]
      norm_num
    · rw [if_neg he, pairMult, if_neg he]
      norm_num
  by_cases h₂ : a=-jz
  · subst a
    have hm : MorleyCert.Poly.midSlope d.newton.position (some j) (circTerm (-jz)) = 1 := by
      rw [circTerm_neg]
      simp [circTerm, hj0, show short jz = j from short_nat j]
    rw [hm, if_neg h₁, if_pos rfl, pairMult, if_neg (Ne.symm h₁)]
    norm_num
  have h₃ : short a ≠ j := by
    intro he
    rcases zmod_eq_short a with hh|hh
    · exact h₁ (by simpa [he,jz] using hh)
    · exact h₂ (by simpa [he,jz] using hh)
  simp [circTerm,h,h₁,h₂,h₃]

theorem circ_slope_entry (d : Quick (p/2+1)) (i j : CircVars p) (hj : j ≠ 0) :
    MorleyCert.Poly.midSlope d.newton.position (some j) (circTerm (i.val : ZMod p)) =
      if i=j then 1 else 0 := by
  by_cases h : i=0
  · subst i
    simp [circTerm,Ne.symm hj]
  · simp [circTerm,cast_ne_of_ne h,short_nat]

theorem sum_fin_to_zmodQ (g : ZMod p → ℚ) :
    (∑ i : Fin p, g (ZMod.finEquiv p i)) = ∑ i : ZMod p, g i :=
  Equiv.sum_comp (ZMod.finEquiv p).toEquiv g

def circJacNZ (c : CircVars p → ℚ) (σ : ℚ) (i j : CircVars p) : ℚ :=
  4*c 0*(pairMult (j.val : ZMod p)*(2*(qprof c ((j.val:ZMod p)-i.val)+qprof c ((j.val:ZMod p)+i.val)) -
    4*σ/(p:ℚ))) -
    (if i=j then (3-3*(qprof c (i.val : ZMod p))^2)/2 else 0)

set_option maxHeartbeats 1000000 in
theorem circJNZ {p : ℕ} [NeZero p] (d : Quick (p/2+1))
    (i j : CircVars p) (hj : j ≠ 0) :
    MorleyCert.Poly.midSlope d.newton.position (some j) (circEq p i) =
      circJacNZ d.center (circSigma d.center) i j := by
  let u : ZMod p := i.val
  let jz : ZMod p := j.val
  let g := qprof d.center
  let M := pairMult jz
  let δ (a : ZMod p) : ℚ := M * ((if a=jz then 1 else 0) + (if a= -jz then 1 else 0))
  have hδ (v : ZMod p) : MorleyCert.Poly.midSlope d.newton.position (some j) (circTerm v) = δ v :=
    circ_slope_support d j hj v
  have hd (f : ZMod p → ℚ) : ∑ v, δ v * f v = M*(f jz + f (-jz)) := by
    simp only [δ,mul_assoc,← Finset.mul_sum]
    simp [add_mul,Finset.sum_add_distrib,ite_mul]
  have hS : (∑ v, δ v) = M*2 := by simpa [one_add_one_eq_two] using hd (fun _ => 1)
  have hK : (∑ v, δ v*g (v-u)) = M*(g (jz-u)+g (jz+u)) := by
    rw [hd]
    rw [show -jz-u = -(jz+u) by abel]
    rw [show g (-(jz+u)) = g (jz+u) from qprof_neg _ _]
  have hL : (∑ v, g v*δ (v-u)) = M*(g (jz-u)+g (jz+u)) := by
    calc
      _ = ∑ v : ZMod p, δ v * g (v+u) := by
        rw [← Equiv.sum_comp (Equiv.addRight u) (fun v => g v*δ (v-u))]
        apply Finset.sum_congr rfl
        intro v _
        change g (v+u)*δ (v+u-u) = _
        rw [add_sub_cancel_right,mul_comm]
      _ = _ := by
        rw [hd, show -jz+u = -(jz-u) by abel]
        rw [show g (-(jz-u)) = g (jz-u) from qprof_neg _ _]
        ring
  have h₁ : ∑ v : Fin p, δ (ZMod.finEquiv p v) = M*2 := by rw [sum_fin_to_zmodQ,hS]
  have h₂ : ∑ v : Fin p, δ (ZMod.finEquiv p v)*g (ZMod.finEquiv p v-u) = _ :=
    (sum_fin_to_zmodQ (fun v => δ v*g (v-u))).trans hK
  have h₃ : ∑ v : Fin p, g (ZMod.finEquiv p v)*δ (ZMod.finEquiv p v-u) = _ :=
    (sum_fin_to_zmodQ (fun v => g v*δ (v-u))).trans hL
  have hphi : MorleyCert.Poly.midSlope d.newton.position (some j) (phiPoly (circTerm u)) =
      (if i=j then (3-3*(g u)^2)/2 else 0) := by
    unfold phiPoly
    have hentry := circ_slope_entry d i j hj
    change MorleyCert.Poly.midSlope d.newton.position (some j) (circTerm u) = _ at hentry
    simp only [MorleyCert.Poly.mids_mul,MorleyCert.Poly.mids_sub,MorleyCert.Poly.mids_const,
      MorleyCert.Poly.mids_3,MorleyCert.Poly.evq_3,MorleyCert.Poly.evq_mul,MorleyCert.Poly.evq_const,
      qprof_eval,hentry,zero_mul,zero_add]
    split_ifs <;> (try dsimp [g]) <;> ring
  have htime : d.newton.position (some (0 : CircVars p)) = d.center 0 := rfl
  unfold circEq circJacNZ circSigma
  change MorleyCert.Poly.midSlope d.newton.position (some j)
    (4 * MorleyCert.Poly.var (some 0) *
      (MorleyCert.Poly.sum (fun v : Fin p => circTerm (ZMod.finEquiv p v) * circTerm (ZMod.finEquiv p v-u)) -
        MorleyCert.Poly.const ((p : ℚ)⁻¹) *
          MorleyCert.Poly.sum (fun v : Fin p => circTerm (ZMod.finEquiv p v)) *
          MorleyCert.Poly.sum (fun v : Fin p => circTerm (ZMod.finEquiv p v))) -
       phiPoly (circTerm u)) = _
  simp only [MorleyCert.Poly.mids_sub,MorleyCert.Poly.mids_mul,
    MorleyCert.Poly.evq_mul,MorleyCert.Poly.evq_const,MorleyCert.Poly.mids_const,
    MorleyCert.Poly.mids_4,MorleyCert.Poly.mids_var,MorleyCert.Poly.evq_4,
    MorleyCert.Poly.evq_var,MorleyCert.Poly.mids_sum,MorleyCert.Poly.evq_sum,
    hphi,qprof_eval,hδ,htime,
    Option.some.injEq,Ne.symm hj,if_false,mul_zero,zero_add,add_zero,zero_mul,
    Finset.sum_add_distrib,List.sum_ofFn,MorleyCert.Poly.evq_sub]
  change _ = 4*d.center 0*(M*(2*(g (jz-u)+g (jz+u))-4*(∑ v : Fin p, g (ZMod.finEquiv p v))/(p:ℚ))) -
    (if i=j then (3-3*(g u)^2)/2 else 0)
  rw [h₁,h₂,h₃]
  ring

end MorleySmall
namespace MorleySmall

variable {p : ℕ} [NeZero p]

def crNum (scale : ℕ) (u : CircVars p → ℕ) (k : ZMod p) : ℤ :=
  if k=0 then (scale:ℤ) else (u (short k) : ℤ)

def crNumNat (p scale : ℕ) (u : CircVars p → ℕ) (k : ℕ) : ℤ :=
  let z := k%p
  if z=0 then (scale:ℤ) else (u ⟨min z (p-z), by omega⟩ : ℤ)

omit [NeZero p] in theorem crNum_natCast (scale : ℕ) (u : CircVars p → ℕ) (k : ℕ) :
    crNum scale u (k:ZMod p) = crNumNat p scale u k := by
  have he : ((k:ZMod p)=0) ↔ k%p=0 := by
    rw [← ZMod.val_natCast p k,ZMod.val_eq_zero]
  by_cases hz : k%p=0 <;>
    simp [crNum,crNumNat,he,hz,short,ZMod.val_natCast]

theorem zmod_fin_cast (k : Fin p) : ZMod.finEquiv p k = (k.val : ZMod p) := by
  cases p
  · exact (NeZero.ne 0 rfl).elim
  · apply Fin.ext
    exact (ZMod.val_natCast_of_lt k.isLt).symm

theorem fintype_offset (k : Fin p) (i : CircVars p) :
    ZMod.finEquiv p k - (i.val : ZMod p) = ((k.val+p-i.val : ℕ) : ZMod p) := by
  have hh : i.val ≤ k.val+p := by have := i.isLt; omega
  rw [Nat.cast_sub hh,Nat.cast_add,ZMod.natCast_self,add_zero,zmod_fin_cast]

def crSum (scale : ℕ) (u : CircVars p → ℕ) : ℤ :=
  (List.ofFn fun k : Fin p => crNumNat p scale u k.val).sum

def crCorr (scale : ℕ) (u : CircVars p → ℕ) (i : CircVars p) : ℤ :=
  (List.ofFn fun k : Fin p => crNumNat p scale u k.val *
    crNumNat p scale u (k.val+p-i.val)).sum

def crF (scale : ℕ) (u : CircVars p → ℕ) (σ : ℤ) (i : CircVars p)
    (corr : ℤ := crCorr scale u i) : ℤ :=
  let a : ℤ := crNumNat p scale u i.val
  8*(u 0 : ℤ)*((p:ℤ)*corr-σ^2) -
    (p:ℤ)*(3*a*(scale:ℤ)^2-a^3)

def crJ (scale : ℕ) (u : CircVars p → ℕ) (σ : ℤ) (i j : CircVars p) : ℤ :=
  if j=0 then 8*((p:ℤ)*crCorr scale u i-σ^2)
  else
    let a := crNumNat p scale u i.val
    let b := crNumNat p scale u (j.val+p-i.val)
    let c := crNumNat p scale u (j.val+i.val)
    (if (j.val : ZMod p) = -(j.val : ZMod p) then 8 else 16)*(u 0 : ℤ)*((p:ℤ)*(b+c)-2*σ) -
      (if i=j then (p:ℤ)*(3*(scale:ℤ)^2 - 3*a^2) else 0)

def cirIntCheck (p : ℕ) [NeZero p] (d : Quick (p/2+1))
    (scale : ℕ) (u : CircVars p → ℕ) (σ : ℤ) (J : CircVars p → CircVars p → ℤ)
    (corr : CircVars p → ℤ := crCorr scale u) : Prop :=
  0 < scale ∧ 0 < d.jd ∧ 0 ≤ d.radius ∧ d.radius ≤ 1 ∧
  ((p/2+1 : ℕ) : ℚ) * (d.radius * 1000000000 + 1/(etaDen (p/2+1):ℚ)) * (qCap (p/2+1):ℚ) ≤ 1/4 ∧
  σ = crSum scale u ∧ scale ≤ 1000*u 0 ∧
  (∀ i, u i ≤ 2*scale ∧ (circEq p i).slopeBudget ≤ 1000000000 ∧
    |crF scale u σ i (corr i)| * (qCap (p/2+1):ℤ) * (2*10^16) ≤ 2*(p:ℤ)*(scale:ℤ)^3) ∧
  ∀ i j, (etaDen (p/2+1):ℤ) * |crJ scale u σ i j * (d.jd:ℤ) -
      J i j * (2*(p:ℤ)*(scale:ℤ)^2)| ≤ 2*(p:ℤ)*(scale:ℤ)^2*(d.jd:ℤ)

instance (p : ℕ) [NeZero p] (d : Quick (p/2+1)) (scale : ℕ) (u : CircVars p → ℕ) (σ : ℤ) (J : CircVars p → CircVars p → ℤ)
    (corr : CircVars p → ℤ) :
    Decidable (cirIntCheck p d scale u σ J corr) := by unfold cirIntCheck; infer_instance

omit [NeZero p] in theorem cr_qprof (d : Quick (p/2+1)) (scale : ℕ) (u : CircVars p → ℕ)
    (hscale : (scale : ℚ) ≠ 0)
    (hc : ∀ i, d.center i = (u i : ℚ)/(scale:ℚ)) (z : ZMod p) :
    qprof d.center z = (crNum scale u z : ℚ)/(scale:ℚ) := by
  by_cases h : z=0
  · simp [qprof,crNum,h,hscale]
  · simp [qprof,crNum,h,hc]

theorem sum_cr (d : Quick (p/2+1)) (scale : ℕ) (u : CircVars p → ℕ)
    (hscale : (scale : ℚ) ≠ 0) (hc : ∀ i, d.center i = (u i : ℚ)/(scale:ℚ))
    (σ : ℤ) (hσ : σ = crSum scale u) :
    circSigma d.center = (σ:ℚ)/(scale:ℚ) := by
  unfold circSigma
  rw [hσ,crSum,List.sum_ofFn,List.sum_ofFn,Int.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [cr_qprof d scale u hscale hc,zmod_fin_cast,crNum_natCast]

theorem corr_cr (d : Quick (p/2+1)) (scale : ℕ) (u : CircVars p → ℕ)
    (hscale : (scale : ℚ) ≠ 0) (hc : ∀ i, d.center i = (u i : ℚ)/(scale:ℚ))
    (i : CircVars p) :
    (∑ k : Fin p, qprof d.center (ZMod.finEquiv p k) *
      qprof d.center (ZMod.finEquiv p k-(i.val:ZMod p))) =
      (crCorr scale u i : ℚ)/(scale:ℚ)^2 := by
  unfold crCorr
  rw [List.sum_ofFn,Int.cast_sum]
  simp_rw [cr_qprof d scale u hscale hc,div_mul_div_comm,pow_two,Int.cast_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [fintype_offset,zmod_fin_cast,crNum_natCast,crNum_natCast]

theorem eval_circQ (d : Quick (p/2+1)) (i : CircVars p) :
    MorleyCert.Poly.eval d.newton.position (circEq p i) =
       4*d.center 0*
         ((∑ k : Fin p, qprof d.center (ZMod.finEquiv p k) *
           qprof d.center (ZMod.finEquiv p k - (i.val : ZMod p))) -
           (circSigma d.center)^2/(p:ℚ)) -
       (3*qprof d.center (i.val:ZMod p)-(qprof d.center (i.val:ZMod p))^3)/2 := by
  have h : d.newton.position (some (0 : CircVars p)) = d.center 0 := rfl
  unfold circEq phiPoly circSigma
  simp only [MorleyCert.Poly.evq_mul,MorleyCert.Poly.evq_sub,MorleyCert.Poly.evq_3,
    MorleyCert.Poly.evq_4,MorleyCert.Poly.evq_const,MorleyCert.Poly.evq_var,MorleyCert.Poly.evq_sum,
    qprof_eval,List.sum_ofFn,h]
  ring

theorem circJZero (d : Quick (p/2+1)) (i : CircVars p) :
    MorleyCert.Poly.midSlope d.newton.position (some 0) (circEq p i) =
        4*((∑ k : Fin p, qprof d.center (ZMod.finEquiv p k) *
           qprof d.center (ZMod.finEquiv p k - (i.val : ZMod p))) -
           (circSigma d.center)^2/(p:ℚ)) := by
  have h (z : ZMod p) : MorleyCert.Poly.midSlope d.newton.position (some 0) (circTerm z) = 0 := by
    by_cases hz : z=0
    · simp [circTerm,hz]
    · simp [circTerm,hz,short_ne_of_ne hz]
  unfold circEq phiPoly circSigma
  simp only [MorleyCert.Poly.mids_mul,MorleyCert.Poly.mids_sub,MorleyCert.Poly.mids_const,
    MorleyCert.Poly.mids_3,MorleyCert.Poly.mids_4,MorleyCert.Poly.mids_sum,MorleyCert.Poly.mids_var,
    MorleyCert.Poly.evq_3,MorleyCert.Poly.evq_4,MorleyCert.Poly.evq_mul,MorleyCert.Poly.evq_const,
    MorleyCert.Poly.evq_sum,MorleyCert.Poly.evq_sub,h,qprof_eval,List.sum_ofFn,
    if_true,mul_zero,zero_mul,zero_add,add_zero,mul_one,Finset.sum_const_zero]
  ring

theorem value_from_int (d : Quick (p/2+1)) (scale : ℕ) (u : CircVars p → ℕ)
    (hscale : (scale : ℚ) ≠ 0) (hc : ∀ i, d.center i = (u i : ℚ)/(scale:ℚ))
    (σ : ℤ) (hσ : σ = crSum scale u) (i : CircVars p) :
    MorleyCert.Poly.eval d.newton.position (circEq p i) =
      (crF scale u σ i : ℚ)/(2*(p:ℚ)*(scale:ℚ)^3) := by
  have hp : (p:ℚ)≠0 := by exact_mod_cast NeZero.ne p
  rw [eval_circQ,corr_cr d scale u hscale hc,sum_cr d scale u hscale hc σ hσ,hc,
    cr_qprof d scale u hscale hc]
  unfold crF
  rw [crNum_natCast]
  push_cast
  field_simp
  ring

theorem jac_from_int {p : ℕ} [NeZero p]
    (d : Quick (p/2+1)) (scale : ℕ) (u : CircVars p → ℕ)
    (hscale : (scale : ℚ) ≠ 0) (hc : ∀ i, d.center i = (u i : ℚ)/(scale:ℚ))
    (σ : ℤ) (hσ : σ = crSum scale u) (i j : CircVars p) :
    MorleyCert.Poly.midSlope d.newton.position (some j) (circEq p i) =
      (crJ scale u σ i j : ℚ)/(2*(p:ℚ)*(scale:ℚ)^2) := by
  have hpn : (p:ℚ)≠0 := by exact_mod_cast NeZero.ne p
  by_cases hj : j=0
  · subst j
    rw [circJZero,corr_cr d scale u hscale hc,sum_cr d scale u hscale hc σ hσ]
    simp only [crJ,if_true]
    push_cast
    field_simp
    ring
  · rw [circJNZ d i j hj]
    unfold circJacNZ
    rw [sum_cr d scale u hscale hc σ hσ,hc]
    simp only [cr_qprof d scale u hscale hc,crJ,hj,if_false]
    have he : (↑j.val : ZMod p) - ↑i.val = ((j.val+p-i.val : ℕ) : ZMod p) := by
      rw [Nat.cast_sub (by have := i.isLt; omega),Nat.cast_add,ZMod.natCast_self,add_zero]
    rw [he,← Nat.cast_add,crNum_natCast,crNum_natCast,crNum_natCast]
    unfold pairMult
    by_cases hjz : (j.val : ZMod p) = -(j.val : ZMod p)
    · rw [if_pos hjz, if_pos hjz]
      by_cases h : i=j <;> simp only [h,if_true,if_false] <;> push_cast <;> field_simp <;> ring
    · rw [if_neg hjz, if_neg hjz]
      by_cases h : i=j <;> simp only [h,if_true,if_false] <;> push_cast <;> field_simp <;> ring


set_option maxHeartbeats 1000000 in
theorem cirInt_approx {p : ℕ} [NeZero p]
    (d : Quick (p/2+1)) (scale : ℕ) (u : CircVars p → ℕ)
    (hc : ∀ i, d.center i = (u i : ℚ)/(scale:ℚ)) (hr : d.radius = 1/10^16)
    (σ : ℤ) (J : CircVars p → CircVars p → ℤ) (hJnum : d.jNum = J)
    (hh : cirIntCheck p d scale u σ J) : d.Approx (circEq p) := by
  subst J
  rcases hh with ⟨hs,hjd,hρ,hρ',hB,hσ,_hTime,hF,hJ⟩
  have hpR : (0:ℚ)<p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hsR : (0:ℚ)<scale := by exact_mod_cast hs
  have hdR : (0:ℚ)<d.jd := by exact_mod_cast hjd
  let F (i : CircVars p) := MorleyCert.Poly.eval d.newton.position (circEq p i)
  have hb (i : CircVars p) : |F i| * (qCap (p/2+1):ℚ) ≤ d.radius/2 := by
    have hD : 0 < 2 * (p:ℚ) * (scale:ℚ)^3 := mul_pos (mul_pos (by norm_num) hpR) (pow_pos hsR _)
    dsimp only [F]
    rw [hr,value_from_int d scale u hsR.ne' hc σ hσ, abs_div,abs_of_pos hD]
    have H : |(crF scale u σ i : ℚ)| * (qCap (p/2+1):ℚ) * (2*10^16) ≤
        2*(p:ℚ)*(scale:ℚ)^3 := by exact_mod_cast (hF i).2.2
    rw [div_mul_eq_mul_div,div_le_iff₀ hD]
    calc
      _ ≤ (2*(p:ℚ)*(scale:ℚ)^3)/(2*10^16) :=
        (le_div_iff₀ (by positivity : (0:ℚ)<2*10^16)).mpr H
      _ = _ := by ring
  refine ⟨⟨hρ,hρ',hB,?_⟩,?_⟩
  · intro i
    have hg : (u i : ℚ) ≤ 2*scale := by exact_mod_cast (hF i).1
    refine ⟨?_,(hF i).2.1,hb i⟩
    rw [hc,abs_of_nonneg (by positivity)]
    exact (div_le_iff₀ hsR).mpr hg
  · intro i j
    have H : (etaDen (p/2+1):ℚ)*|(crJ scale u σ i j : ℚ)*(d.jd:ℚ) -
        (d.jNum i j:ℚ)*(2*(p:ℚ)*(scale:ℚ)^2)| ≤
          2*(p:ℚ)*(scale:ℚ)^2*(d.jd:ℚ) := by exact_mod_cast hJ i j
    unfold Quick.jError
    change |MorleyCert.Poly.midSlope d.newton.position (some j) (circEq p i) -
      (d.jNum i j:ℚ)/(d.jd:ℚ)| ≤ _
    rw [jac_from_int d scale u hsR.ne' hc σ hσ]
    have he : (crJ scale u σ i j : ℚ)/(2*(p:ℚ)*(scale:ℚ)^2) -
        (d.jNum i j:ℚ)/(d.jd:ℚ) =
        ((crJ scale u σ i j : ℚ)*(d.jd:ℚ) -
          (d.jNum i j:ℚ)*(2*(p:ℚ)*(scale:ℚ)^2))/
          (2*(p:ℚ)*(scale:ℚ)^2*(d.jd:ℚ)) := by field_simp
    have hD : 0 < 2*(p:ℚ)*(scale:ℚ)^2*(d.jd:ℚ) :=
      mul_pos (mul_pos (mul_pos (by norm_num) hpR) (pow_pos hsR _)) hdR
    have hE : (0:ℚ) < etaDen (p/2+1) := by exact_mod_cast etaDen_pos (p/2+1)
    rw [he,abs_div,abs_of_pos hD,div_le_iff₀ hD]
    rw [show (1/(etaDen (p/2+1):ℚ))*(2*(p:ℚ)*(scale:ℚ)^2*(d.jd:ℚ)) =
      (2*(p:ℚ)*(scale:ℚ)^2*(d.jd:ℚ))/(etaDen (p/2+1):ℚ) by ring]
    apply (le_div_iff₀ hE).mpr
    exact (mul_comm _ _).le.trans H

end MorleySmall

namespace MorleySmall

open MorleyCert

def getData {α : Type} [Inhabited α] {d : ℕ} (xs : List α) (i : Fin d) : α :=
  xs[i.val]?.getD default

def decodeRow (d bits shift word : ℕ) : List ℤ :=
  List.ofFn (fun i : Fin d => ((word / (2^bits)^i.val % (2^bits) : ℕ) : ℤ) - shift)

def bigScale : ℕ := 10^27
def jacScale : ℕ := 200000

/-- Force the computed integer entries before the kernel checks the matrix products. -/
def forceNat {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | .succ j => k (.succ j)

theorem forceNat_eq {α : Type} (n : ℕ) (k : ℕ → α) : forceNat n k = k n := by
  cases n <;> rfl

def forceInt {α : Type} (n : ℤ) (k : ℤ → α) : α :=
  match n with
  | .ofNat v => forceNat v (fun i => k (.ofNat i))
  | .negSucc v => forceNat v (fun i => k (.negSucc i))

theorem forceInt_eq {α : Type} (n : ℤ) (k : ℤ → α) : forceInt n k = k n := by
  cases n <;> simp [forceInt, forceNat_eq]

def materialize {α β : Type} (f : α → (α → β) → β) :
    List α → (List α → β) → β
  | [], k => k []
  | x::xs, k => f x (fun a => materialize f xs (fun as => k (a::as)))

theorem materialize_eq {α β : Type} (f : α → (α → β) → β)
    (hf : ∀ x k, f x k = k x) (xs : List α) (k : List α → β) :
    materialize f xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => simp [materialize, hf, ih]

def cachedCert {m : ℕ} (d : Quick m) : Bool :=
  materialize (materialize forceInt) (List.ofFn d.c) fun c =>
    materialize (materialize forceInt) (List.ofFn d.j) fun j =>
      decide ({ d with c := getData c, j := getData j } : Quick m).Cert

theorem cachedCert_spec {m : ℕ} (d : Quick m) (h : cachedCert d = true) : d.Cert := by
  unfold cachedCert at h
  simp only [materialize_eq _ (materialize_eq forceInt forceInt_eq), decide_eq_true_eq] at h
  have hget (f : Fin m → List ℤ) : getData (List.ofFn f) = f := by
    funext i
    simp [getData, i.isLt]
  rw [hget, hget] at h
  cases d
  exact h

/-- Fixed-point Gauss-Jordan elimination proposes a preconditioner. Its accuracy
is established separately by the integer matrix product in the certificate. -/
def approximateInverse (scale : ℤ) (matrix : List (List ℤ)) : List (List ℤ) :=
  let n := matrix.length
  let augmented := (matrix.zipIdx).map fun (row,i) =>
    row ++ (List.range n).map (fun j => if i = j then scale else 0)
  let rec eliminate (k : ℕ) : ℕ → List (List ℤ) → List (List ℤ)
    | 0, M => M.map (·.drop n)
    | steps+1, M =>
      let pivotIndex := ((List.range n).drop k).foldl
        (fun best r => if ((M[r]?.getD [])[k]?.getD 0).natAbs >
            ((M[best]?.getD [])[k]?.getD 0).natAbs then r else best) k
      let pivot := M[pivotIndex]?.getD []
      let divisor := pivot[k]?.getD 0
      let switched := M.set pivotIndex (M[k]?.getD [])
      materialize forceInt (pivot.map (fun x => x * scale / divisor)) fun normalized =>
        let reduced := (switched.zipIdx).map fun (row,i) =>
          if i = k then normalized else
            let factor := row[k]?.getD 0
            List.zipWith (fun x y => x - factor * y / scale) row normalized
        materialize (materialize forceInt) reduced (eliminate (k+1) steps)
  materialize (materialize forceInt) augmented (eliminate 0 n)

def circColumns (p : ℕ) [NeZero p] (u : CircVars p → ℕ) : List (List ℤ) :=
  let σ := crSum bigScale u
  List.ofFn fun j : CircVars p => List.ofFn fun i : CircVars p =>
    (crJ bigScale u σ i j * jacScale) / (2 * (p:ℤ) * (bigScale:ℤ)^2)

def autoFromColumns (p : ℕ) (u : CircVars p → ℕ) (cols : List (List ℤ))
    (rows : List (List ℤ)) : Quick (p/2+1) where
  c := getData rows
  j := getData cols
  cd := jacScale
  jd := jacScale
  center := fun i => (u i : ℚ) / bigScale
  radius := 1/10^16

def autoCircQuick (p : ℕ) [NeZero p] (u : CircVars p → ℕ) : Quick (p/2+1) :=
  let cols := circColumns p u
  autoFromColumns p u cols (approximateInverse jacScale cols.transpose)

def autoCircCert (p : ℕ) [NeZero p] (u : CircVars p → ℕ) : Bool :=
  materialize (materialize forceInt) (circColumns p u) fun cols =>
    materialize (materialize forceInt) (approximateInverse jacScale cols.transpose) fun rows =>
      decide (autoFromColumns p u cols rows).Cert

theorem autoCircCert_spec (p : ℕ) [NeZero p] (u : CircVars p → ℕ)
    (hc : autoCircCert p u = true) : (autoCircQuick p u).Cert := by
  unfold autoCircCert at hc
  simpa only [materialize_eq _ (materialize_eq forceInt forceInt_eq), decide_eq_true_eq,
    autoCircQuick] using hc

theorem orderOfAuto {n p : ℕ} [NeZero p] (h : n+1=p) (centers : List ℕ)
    (hc : autoCircCert p (getData centers) = true)
    (hh : let u : CircVars p → ℕ := getData centers
          let d := autoCircQuick p u
          cirIntCheck p d bigScale u (crSum bigScale u) d.jNum)
    (hg : CircGood p (autoCircQuick p (getData centers)).newton) :
    ∃ K : ShapeMatrix n, HasRegularMorley K ∧ NoReflection K :=
  circ_of_data h _ (Quick.valid_of_fast _ _ (autoCircCert_spec _ _ hc)
    (cirInt_approx _ _ _ (fun _ => rfl) rfl _ _ rfl hh)) hg

end MorleySmall

namespace MorleySmall

private def quick8 : Quick 20 where
  c := fun i => decodeRow 20 17 45942 (getData [0x53abab82146f1080d7a58b14a56b66a60b44df3c6493276c5b8658201b3db3309ef350172f6b966f0c51f,0x493a2b6a1a80cad695a00b3ca605189c38475623fa94cb6d8f05fabb6e50e954a51a4d602d9e5a5fcba80,0x789cb13a99c3892fe5cc5c5e90ac689c5b904ba79e1b59eadbc278740dc059b6ffec4178120e5902cd6ed,0x6953a781910248e2f41b1a6e15d46291f1675aaba95114ac1ee5e30b9515cbbca9f669a5b22a55a74b1b8,0x4fb92d285652ad8dd63093455df7029d4046052de1537c2dd2c5c16a45e4f6bcd38947aa2d921759aae3c,0x6a631d26119dd0ed3768137366ddc0a2e5169bb8fa8b0e4abdc9a02270b40000c1332be125bd9cf8ad1fc,0x6abf2c8b5b9e2aa35774eac994956293c44fb2be455c8f4c7525c6084115a99ed5ee50f3b18894cfab836,0x6079327696d7ed1167261b5fa5186aa0795abf37a396b62c1386e9892d795826bf924c551c6356d86b32b,0x5e6e3206d6634c6a45c112a8e827d8dfa55fdc30fa9880cded4444c2916d86b0c09065792d24d9a78987f,0x6157311a91a28b6d1538dace453f3ab64460142b4dda8a6d07d43a0ac2f5b95cb1d0509e3160580a2990b,0x597037c6d6f42a98056b33879a0050921b5732b1e5561c0e5fb4c4a33c886984d76c3e7c9d6e98106c96d,0x607ab54bd7b00a3bf533736932174887dc6dc1282398284e3e05475231182a66ec2039f3a7a197c52dcd0,0x5a882b3095ae697ea4e22ac4b1a812ce045ba9a61a54df2c71157c6b8a058efaa2b25341b0afd562eb06f,0x4873278fdf584c2f16b9521ce4edaac64b639ab3fd5c7fc29b470a8a366dc4529e5c83c02921904aec668,0x6282422f1705278904630381501b8ec4f57cb222fa9f5e2cb5a1e5c299c5d8fee1ec603b2bd55762cabda,0x64774032543367f855b962ee54a200bb7376af23669be92d38a24f1b4a89bc28d43855e5261417efea8b9,0x5dea298b96276d34d62d62cdf16728b56d4dc4321a54e24b08063e3a57314d0ab0d856182d9a575deaf31,0x594b2a37d8a34bcf15ee1acfc18792afeb535c2df6160b8a2056519abca13a28afc459612ba5d5d72bc28,0x6036322517f46a67d5908aef1d310cad9a6247ac1658974b34250022a97d4cdac4d35782a8abd6576bb71,0x5e4e2c19d71f8b40659d4ab4354a58b2245c4bae6216892a70c5c40abcc97538b3665cf52c9715f54b54f] i)
  j := fun j => decodeRow 20 21 1168169 (getData [0x8e994c74ca63a6532ec708e994c74ca63a6531d3298e994c74ca64193d277838d1a94859ce4f7911bad98e994c74ca63a653444ac,0x8e994c74ca67b9ef1d3298e994c74ca657cc12287895d6249c6ee3a6531d3298e994c74ca65b8bf214ad8e994c74ca6ac0091d329,0x8e994c3a25e3a6531d3299050548bf323a6531d32990c684750ca3a6531d3298b303c757ee3a6531d3298e994c664163a6531d329,0x9fcbc474ca63a6531d32997c63cc87f2618a12729f8e994c74ca656a69326a48e994c74ca63a6531d329aa88fc74ca63a6531d329,0x8e994c74ca6648cd3e5968e994c74ca64ef0720c9e90b39c68d4a450f12be60938ddcaeb126c967502718e994c74ca63451325632,0x8e994c74ca634513256328e994c74ca64193d277838d1a94859ce57cc12287895d6249c6ee59573364b38e994c74ca6648cd3e596,0x8e994c5cdea3a6530f8e593bc1c8327a3a6531d3298dd6cc9ef2245f9920a0a8f541c7b4a23a865218d08e994c966f23a6531d8cc,0x8e994c966f23a6531d8cc9064f49de0e3a6531d32993de446eb664141522fcc995f047aa0e431a11d4328e994c5cdea3a6530f8e5,0x92309c74ca63a6533974090b39c68d4a375b327bc88e994c74ca66e5e9408f1990fe4be31e4e53f30c5098deec74ca63a65347a1e,0x98deec74ca63a65347a1e8d1a94859ce4f7911bad98e994c74ca6a9b81372f497c63cc87f2618a12729f92309c74ca63a65339740,0x8e994ce89824bcef1d3299143c4af98245f9920a0a93163d169563a6531d32990a56cb717e3abf7166078e994cc41323aa771d329,0x8e994cc41323aa771d32995f3048a1e24141522fcc9c577498b1e3a6531d32996e2fc852b62cc0f1d5fb8e994ce89824bcef1d329,0x9d4cbc74ca688af11d329938ddcaeb127d66f56a78990fe4be31e4295b2dc5f8e994c74ca664d492b53493ee3474ca66242d1d329,0x93ee3474ca66242d1d32995d6249c6ee763a13eb3797c63cc87f25b8bf214ad8e994c74ca656a69326a49d4cbc74ca688af11d329,0x92075d079963a6531d32993883d20e4a3a865218d09394fcc31423abf716607993524ad4d23a6531d3299463851c33a3a6531d329,0x9463851c33a3a6531d329a7cbf49c41e431a11d4329862849ca7e2cc0f1d5fb95a9a4c9a923a6531d32992075d079963a6531d329,0xb46634904929db86a158fa0dda50d966b654f585ff9c06d4d430962170c032a50e632c879580b94a5034b3a044891c693a560cdab,0xc487f66abd98e2cb89f62c855be484e9c1bdac997d73f39b723f70b483897cec7f8ee47469d3a2ecacf5c3165667ff816ed784d64,0xa7de0149d0a69d76fcf224133f219eaa83be541819422021f365a436d7224f7374049ea50a2e5491614ca7c4380000268834fb2d5,0x639bafabeeb73455d731a7bfbabf9859e5514dabc2e8fbaf44ba9d4314fbc0ff02d6783bbb90c4bc639e01bd57ab1776d6c3d599e] j)
  cd := 10000
  jd := 200000
  center := fun i => (getData [175542706415248832731095014909354469626,184186470783706643565258577768817243190,156686829482604921233390357479909038012,185453270264693985273593967258945169792,181053503759839707951618647467813847260,167140156071248365167267180022250818261,159637221415470934768072774959885290862,167939777638793740721019725185171601845,175923242876997440538799517364878199459,183631999661489361057657113300887966682,176438433119879600065464719495194481401,171349640700482051064969989850486325136,185233759311723113494588677994754673646,174789265833296113957867277830162009236,178269743476742953351963365098843540154,181070037728869849433854742574172045241,66613293058541090850620198119718794591,67770853208035881116595547667472023221,65687852605414945872654984147783715374,68620764241535944240567749813770445287] i : ℚ) / 10^38
  radius := 1/10^16

private def inverse8 : Matrix Eight Eight ℚ :=
  !![(-193031878/100000000),(15845733/100000000),(13898558/100000000),(44494093/100000000),(54926834/100000000),(27445393/100000000),(29196929/100000000),(15460562/100000000);
    (15845733/100000000),(-193031878/100000000),(44494093/100000000),(13898558/100000000),(27445393/100000000),(54926834/100000000),(15460562/100000000),(29196929/100000000);
    (14140078/100000000),(45267280/100000000),(-166725094/100000000),(16664512/100000000),(16768213/100000000),(28146668/100000000),(20549401/100000000),(39603727/100000000);
    (45267280/100000000),(14140078/100000000),(16664512/100000000),(-166725094/100000000),(28146668/100000000),(16768213/100000000),(39603727/100000000),(20549401/100000000);
    (54163750/100000000),(27064102/100000000),(16252826/100000000),(27281554/100000000),(-214250049/100000000),(59603285/100000000),(18846536/100000000),(13960389/100000000);
    (27064102/100000000),(54163750/100000000),(27281554/100000000),(16252826/100000000),(59603285/100000000),(-214250049/100000000),(13960389/100000000),(18846536/100000000);
    (30076814/100000000),(15926485/100000000),(20807110/100000000),(40100395/100000000),(19688020/100000000),(14583710/100000000),(-148314255/100000000),(25949809/100000000);
    (15926485/100000000),(30076814/100000000),(40100395/100000000),(20807110/100000000),(14583710/100000000),(19688020/100000000),(25949809/100000000),(-148314255/100000000)]

private def kernel8 : Eight → ℚ := (![(8236224/100000000),(8236224/100000000),(14414784/100000000),(14414784/100000000),(2922393/100000000),(2922393/100000000),(18818087/100000000),(18818087/100000000)])

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order8 : ∃ K : ShapeMatrix 7, HasRegularMorley K ∧ NoReflection K :=
  eight_of_data quick8.newton inverse8 kernel8
    (quick8.valid_of_fast _ (cachedCert_spec _ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order9 : ∃ K : ShapeMatrix 8, HasRegularMorley K ∧ NoReflection K :=
  orderOfAuto (p := 9) rfl
    [384194708419884635755476624,1553506247250716393027100486,1733602296050075832158208481,1845403985339526692332708723,1899316801022431409644607186]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order10 : ∃ K : ShapeMatrix 9, HasRegularMorley K ∧ NoReflection K :=
  orderOfAuto (p := 10) rfl
    [338986490129691626966366438,1483843245807809191581918203,1688442645027587644121480281,1823249582558424130324622697,1900511565149187439668148140,1925721110904301369180781527]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order12 : ∃ K : ShapeMatrix 11, HasRegularMorley K ∧ NoReflection K :=
  orderOfAuto (p := 12) rfl
    [278497155741155282256071665,1396404540439759739369143019,1608474444446361785238932101,1760103884867842543232158110,1862671105348655502214636352,1922182040424044960393361162,1941702708273458149398023974]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order14 : ∃ K : ShapeMatrix 13, HasRegularMorley K ∧ NoReflection K :=
  orderOfAuto (p := 14) rfl
    [237135017932919077936924927,1338194444652388304248708038,1542960104976498884211553821,1697207247751718591028762908,1810461813212140468154750416,1888204718539809132404316237,1933692160790758581481839912,1948670699378674231934295638]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order15 : ∃ K : ShapeMatrix 14, HasRegularMorley K ∧ NoReflection K :=
  orderOfAuto (p := 15) rfl
    [220843505119306750681128879,1315398216617918534364974901,1514868121267385480627536387,1668122692564988061845793264,1783798556690811781763998893,1867020395733859534993021219,1920964400659091961424067033,1947500802451552695022365298]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order16 : ∃ K : ShapeMatrix 15, HasRegularMorley K ∧ NoReflection K :=
  orderOfAuto (p := 16) rfl
    [206682963042311639929030402,1295602232829844977404700735,1489409755174215194003021881,1640845650837201050640944475,1757729567237903066143349683,1844823233306270010774739344,1905173879478214400313572059,1940686527552069571105181389,1952411989223431130164531466]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order18 : ∃ K : ShapeMatrix 17, HasRegularMorley K ∧ NoReflection K :=
  orderOfAuto (p := 18) rfl
    [183251137084725774454357302,1262832068915284879405230310,1445152200731387274315699925,1591568748822746751730041286,1708502382939637527008499754,1800030400663783145872608959,1868885526209469625226466803,1916905664032245248646682510,1945275487873610693785874291,1954660495781011508098791613]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order20 : ∃ K : ShapeMatrix 19, HasRegularMorley K ∧ NoReflection K :=
  orderOfAuto (p := 20) rfl
    [164636670534308401040187082,1236747023529656911728037310,1408084793190474737178456404,1548662623043149491409073259,1663786691051636343473923672,1756940313410373748359719181,1830536184057433643420534562,1886269804576959199354544190,1925317472011275539169608756,1948453224635396190810151416,1956117468769604052807608884]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order21 : ∃ K : ShapeMatrix 20, HasRegularMorley K ∧ NoReflection K :=
  orderOfAuto (p := 21) rfl
    [156690159945720017527405450,1225588760432170494067123472,1391740116772616151783494502,1529307554610490720834624019,1643129776517702924273924550,1736429006307279918884680698,1811467255052812180791360209,1869860278702308547930810224,1912756402960375028695611757,1940944376005606791448649336,1954919004334953469269237920]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order22 : ∃ K : ShapeMatrix 21, HasRegularMorley K ∧ NoReflection K :=
  orderOfAuto (p := 22) rfl
    [149480799285362910795611108,1215451228993623290985706015,1376639433605560715438254872,1511200150554560078155374294,1623555426364987599128037489,1716688901557759632555973641,1792720351938689316227501316,1853185105945101427076948159,1899195561717829565459997043,1931540277941473705393641687,1950745899829857892994092197,1957114884889450659554168778]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order24 : ∃ K : ShapeMatrix 23, HasRegularMorley K ∧ NoReflection K :=
  orderOfAuto (p := 24) rfl
    [136895588291409833786458414,1197717034977130048202133756,1349651884710715891142153834,1478319730169123627458431286,1587438107158902265556649691,1679574474772657701567420163,1756591066548245114194010487,1819867595142770782008190748,1870433313345666786077375257,1909050253167908666520333860,1936267193984906264913013427,1952454722856226642117211412,1957827178604346242555748210]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order25 : ∃ K : ShapeMatrix 24, HasRegularMorley K ∧ NoReflection K :=
  orderOfAuto (p := 25) rfl
    [131369735350100965744044146,1189913783986776519142292493,1337548112787323846949599918,1463363499409756180898890192,1570779436340645771927439634,1662182347362026530562171004,1739318932188678829305694065,1803495635849891976839090833,1855698271826484191310392111,1896668268799040398338396540,1926952781237037006863505324,1946937918384722847577678814,1956870353238320049695165669]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order26 : ∃ K : ShapeMatrix 25, HasRegularMorley K ∧ NoReflection K :=
  orderOfAuto (p := 26) rfl
    [126274813199055991103095502,1182709326504791216915509843,1326249454816340362362102225,1449288163759408220176411895,1554977283170527092128349087,1645538034271193748171030819,1722609905258451275811475081,1787429697975231655150853454,1840940036631327010893179335,1883859232453940277221039200,1916727735230673057562162914,1939939439917717022400187052,1953762614995043515277493388,1958353271530450036936370231]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order27 : ∃ K : ShapeMatrix 26, HasRegularMorley K ∧ NoReflection K :=
  orderOfAuto (p := 27) rfl
    [121562065415881590088337877,1176036551079751519943847969,1315678944920845570248492862,1436021947912917243517292927,1539976475354750433808138364,1629612859342232746691766079,1706471200223953300713295211,1771722426786617581872179914,1826266869995593316049642449,1870798320793219028986903292,1905847054257851688954936683,1931809213691269165515395787,1948966867477511796486616931,1957501333523930792584124346]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order28 : ∃ K : ShapeMatrix 27, HasRegularMorley K ∧ NoReflection K :=
  orderOfAuto (p := 28) rfl
    [117189857602903141544543181,1169838124932098933689938770,1305768977404984220849469585,1423499962887229604713397324,1525724671741518197600186671,1614375468282027401216085359,1690900357342004570793947143,1756408170172589278697574686,1811758250531959304892599694,1857619238131834603743768929,1894508907803193488079814427,1922821683668696702724477085,1942847729247947145683879513,1954785992754237868461840999,1958752673971487787052257739]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order30 : ∃ K : ShapeMatrix 29, HasRegularMorley K ∧ NoReflection K :=
  orderOfAuto (p := 30) rfl
    [109328831202800424950103685,1158673813191201086752244552,1287699172983294995687429957,1400459711912239189157194982,1499274516067238796327171866,1585833849549967785136032188,1661421282252066174194247077,1727032389824972519410390009,1783449343159205371466793471,1831290561001086118804056778,1871044890322887256570976140,1903095641974483537491502347,1927737676605752932845204127,1945189530800526700580701426,1955601848729374586295961281,1959062924350331754219740484]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order32 : ∃ K : ShapeMatrix 31, HasRegularMorley K ∧ NoReflection K :=
  orderOfAuto (p := 32) rfl
    [102459224749616542318901534,1148895628820505628152745388,1271640312881541744816515209,1379762246904665100215091257,1475271793237506874490159877,1559655205777248237804009740,1634054634859516620326304188,1699365929426286399813062474,1756301053572529776831765896,1805430214879606498706940371,1847211254620624171474130356,1882010613341217236533794137,1910118497427723386468032851,1931759908488245244680282154,1947102614098809745680010859,1956262768330965852860074626,1959308644329762950982317906]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order33 : ∃ K : ShapeMatrix 32, HasRegularMorley K ∧ NoReflection K :=
  orderOfAuto (p := 33) rfl
    [99339206141701188908960553,1144447566695997632277833329,1264263392974260998376879337,1370185723129854113855907759,1464090824384312921601571633,1547374993823020000205056730,1621117167775081777444268563,1686167943752766364615218830,1743206805436915350755265241,1792780995717325142218239639,1835332800429780478064584405,1871219133004147321384777485,1900725804044429995351204819,1924077995269551501922153884,1941447931952544365691920651,1952960414161364546849839436,1958696645701044445945206010]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order34 : ∃ K : ShapeMatrix 33, HasRegularMorley K ∧ NoReflection K :=
  orderOfAuto (p := 34) rfl
    [96404088040864526034072987,1140258980884868913751386663,1257275767829795464442160733,1361075035260915763506357692,1453410553504147730394005302,1535595687792236306458255785,1608650618054020706718271931,1673383511806660986958730853,1730443065730226680203796630,1780354416911910291604666671,1823544492263553228477887674,1860360309881897974259371258,1891082399520438340657132432,1915934732297065924225925353,1935092075695409084373025598,1948685387960709984050471185,1956805665919445504142862326,1959506522018773638582294328]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order35 : ∃ K : ShapeMatrix 34, HasRegularMorley K ∧ NoReflection K :=
  orderOfAuto (p := 35) rfl
    [93637863253306169654732289,1136307683408870323633281231,1250647515965429402554518240,1352397587695456572921348397,1443199555334885970038545457,1524290220935543079870442259,1596635101568411055066484780,1661002571485603398454623589,1718012172075143654842197897,1768167825529776956740991512,1811881407636530613804629361,1849489858176748454386052207,1881267801320004751979543478,1907436948818844835251384372,1928173130169746560079633499,1943611520125780523416603128,1953850452492151578229966576,1958954084248469219079121390]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order36 : ∃ K : ShapeMatrix 35, HasRegularMorley K ∧ NoReflection K :=
  orderOfAuto (p := 36) rfl
    [91026325329606135662480148,1132573960482147085587992900,1244351690497201815809032333,1344123675756455481787789647,1433428774932141596294296819,1513433008329520656305015974,1585050990350451530658568578,1649013761596712614275013101,1705913269454984256841224794,1756233122114526260230062799,1800370528853920157783792285,1838652306018519817312193003,1871346745948827300349867076,1898672515252093082975526981,1920805360575143099489621066,1937883151291010173048027562,1950009623458366170913681162,1957257076043411718353845324,1959668189474611682902173996]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order38 : ∃ K : ShapeMatrix 37, HasRegularMorley K ∧ NoReflection K :=
  orderOfAuto (p := 38) rfl
    [86218045972530120960143142,1125690782924362047922727075,1232662305612883207611677190,1328680327397735367028191446,1415102405736892740497071063,1492968292981106371150815765,1563100886978111895987543533,1626163277575628610061133599,1682696606119229498626776868,1733146522162912862471841109,1777882241815617133746176978,1817210580921882340911248223,1851386460724008331369112743,1880620868238261362172329810,1905086933602895403044925961,1924924580235634365714775641,1940244066122161830315361204,1951128640146844076993657593,1957636470505436739318949327,1959801953146650438223755867]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order39 : ∃ K : ShapeMatrix 38, HasRegularMorley K ∧ NoReflection K :=
  orderOfAuto (p := 39) rfl
    [83999863863770001078079541,1122511494439002536408477066,1227226744751747452513389879,1321463400733943421343127673,1406498952107949802268826777,1483316770889600183833276232,1552698409597211507858288298,1615276034646851085337969016,1671567421945968904476121731,1722000536006174227568346301,1766931316695782939970274986,1806656832623799639095388920,1841425170708461123661263702,1871442964589870620759137122,1896881173435763070362465092,1917879534214722735984736401,1934549984633926717384000799,1946979267438426247945191222,1955230865595214282783409109,1959346373220959261435892387]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order40 : ∃ K : ShapeMatrix 39, HasRegularMorley K ∧ NoReflection K :=
  orderOfAuto (p := 40) rfl
    [81893164117618878752466445,1119489670664614631909872087,1222039111217721579914350438,1314554584073657344328695898,1398239670609350719530393398,1474025344136926384861589425,1542654504921990570894871631,1604730243068053465042056811,1660748226842386067193252292,1711119561750684791152247237,1756187405437197356602063289,1796239305168029244254390982,1831516511765678375778208566,1862221100334351518526725798,1888521462912437561856012920,1910556565861494651134061593,1928439249394086835160427950,1942258767224244194001263230,1952082708189157645571324416,1957958400853877971465071736,1959913871383740896539695445]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order42 : ∃ K : ShapeMatrix 41, HasRegularMorley K ∧ NoReflection K :=
  orderOfAuto (p := 42) rfl
    [77982144544861064961521080,1113873664878292176244577566,1212342844100719316521203629,1301586299042017625297314782,1382676022503424681638517657,1456448802602639057997982986,1523577490373898527164174839,1584612060142100804577656032,1640007450721340352808072111,1690143398373351013152232180,1735338972955228627393805323,1775863455743633537071139242,1811944613499005234147823040,1843775073433359379292841449,1871517282813605464676727768,1895307392320933443231358737,1915258304873609508107730245,1931462064326067310768015150,1943991710846134084360950339,1952902695255992455644502593,1958233918916448892406265872,1960008445967202784193090877]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order44 : ∃ K : ShapeMatrix 43, HasRegularMorley K ∧ NoReflection K :=
  orderOfAuto (p := 44) rfl
    [74428200661494744889498928,1108763417649800431455220474,1203457425412770514448882364,1289639933505851911339474440,1368269822219329178757891987,1440101940333334479150097365,1505747565718016055692589587,1565709521432200370705414405,1620406216914898422186894913,1670188923747900903482883252,1715354536896844045910209437,1756155193258636517128996622,1792805638345941900512483132,1825488941404673437586475507,1854360974340039947323341168,1879553947910414749656594319,1901179216021674354140383531,1919329501610219539720254476,1934080656924264583453398288,1945493041529861053311534524,1953612579511397054300817028,1958471540715877998549129425,1960089077860760780453268996]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order45 : ∃ K : ShapeMatrix 44, HasRegularMorley K ∧ NoReflection K :=
  orderOfAuto (p := 45) rfl
    [72770168130833706988030522,1106377006994238910514315654,1199287689882123242138108478,1284013223868837061965529918,1361461859856401059355289858,1432351456449090552591222733,1497265291826098595333322652,1556684599181372392379787111,1611010943299344209262146002,1660582367153331273434157743,1705685363641172013475336751,1746563929952654014281697446,1783426524625958440188716142,1816451482128976570920056208,1845791270338967172670079316,1871575864172309037269038780,1893915432393859542080264192,1912902481604631867191094575,1928613563723793112826760565,1941110625952237184071381786,1950442061964764930857871726,1956643507737666893732728950,1959738413473825171985702639]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order46 : ∃ K : ShapeMatrix 45, HasRegularMorley K ∧ NoReflection K :=
  orderOfAuto (p := 46) rfl
    [71184496246287995661776446,1104093353484913317736980548,1195285343719053719460984978,1278600087685054224901391799,1354898705799569231161237076,1424864438649581349643347858,1489054240474790490656992575,1547928959522579564337888675,1601874186931702563671696299,1651215361837668849907433784,1696229011553151354289245673,1737151280845888700190214486,1774184505994408750996080451,1807502346907621933424686638,1837253835131975342921493819,1863566592350866053057854134,1886549403595397617940081241,1906294280291041022703578180,1922878113313781157083440279,1936363990857243438585751491,1946802237127476904935625030,1954231213676878681862989573,1958677914183746648721118083,1960158374706483398771223660]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order48 : ∃ K : ShapeMatrix 47, HasRegularMorley K ∧ NoReflection K :=
  orderOfAuto (p := 48) rfl
    [68212054340325432102905739,1099808796214479610416646433,1187744094817794020790853560,1268367948307325940714966442,1342456556621572102484027426,1410630313226235087778063396,1473398073555287593240811964,1531183213533651396161204533,1584341783310997982141190661,1633175761843766104816479801,1677942988786247442828092254,1718864748874545112813064692,1756131652410711766295985194,1789908252308269208774577811,1820336706920149361768285149,1847539710136740581728685598,1871622850050773452475177673,1892676515284060039264453780,1910777437904378841287409107,1925989939903664108733316617,1938366933941304381683441002,1947950716781803165375068595,1954773584407095260686028611,1958858290339961541663455364,1960218362685144331706325766]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order49 : ∃ K : ShapeMatrix 48, HasRegularMorley K ∧ NoReflection K :=
  orderOfAuto (p := 49) rfl
    [66817127622662136764015046,1097796429050492066798587105,1184187658188255363356111175,1263527713729654313004333854,1336554497963362127704468402,1403859852448630063305372441,1465930643462403962482516875,1523173015721912785972576662,1575929356693040681283273758,1624490728742283966699160356,1669106215866480289383164749,1709990082898262084305851154,1747327342013751205820817335,1781278135093164194515681801,1811981219722479900997527169,1839556765626477770952075395,1864108612586486220904966522,1885726101715154256606969805,1904485563892857991109770716,1920451528708833166792352842,1933677702078567350114561498,1944207749264317934232674437,1952075911231472617590024678,1957307475373391937967951805,1959919116087816641099766260]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order50 : ∃ K : ShapeMatrix 49, HasRegularMorley K ∧ NoReflection K :=
  orderOfAuto (p := 50) rfl
    [65478172932511318204680018,1095863788500752585243429047,1180763407843316882802275247,1258858447920704350037217244,1330850990675947851107704545,1397306048961247956782806288,1458689745234751583712030223,1515391909344663822600699015,1567741946094949386255947723,1616020505677227777016879019,1660468286250018266977900944,1701292796268264693622372707,1738673626820212291013259678,1772766613243158963058410962,1803707154062037035259522476,1831612880448463408398935163,1856585817740914963461772891,1878714144158903478125931548,1898073625705727648751839530,1914728787167233840887688334,1928733864946914232608119532,1940133576789332336951121784,1948963735240345091154526681,1955251725275139893020933757,1959016861392389479491201103,1960270635256595863991683022]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order51 : ∃ K : ShapeMatrix 50, HasRegularMorley K ∧ NoReflection K :=
  orderOfAuto (p := 51) rfl
    [64191883815553566177755467,1094006217624000894201834240,1177464113727053843823959596,1254351290584804658847695717,1325336290266087336695499741,1390958892477239407245306656,1451665634885654491291289845,1507830889646340892276643001,1559771718570462418490830062,1607758837375331850286343091,1652024911814235711378955652,1692770949277055005154841142,1730171295354076393034649501,1764377587744472548376916242,1795521917350011554796545555,1823719377172427815716124461,1849070131717396519548774855,1871661105749401907056503122,1891567366879569319655011540,1908853258646798682832999325,1923573327508734160499250267,1935773077162952263384219395,1945489575951328081102209326,1952751937115357155134800779,1957581686903753479703397896,1959993031646479634976203464]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem order52 : ∃ K : ShapeMatrix 51, HasRegularMorley K ∧ NoReflection K :=
  orderOfAuto (p := 52) rfl
    [62955209523014031225866481,1092219416109140958602737136,1174283063044419848008420413,1249997979402707605733502034,1320001269444274226568397216,1384808958764920662412904871,1444849079944410777852232909,1500481349841775549885733431,1552011089221596222107492728,1599699531684803813207708346,1643771648039363200360768334,1684422191344160574930483930,1721820434795226980046473802,1756113930117007658230784253,1787431519502762883139160485,1815885770073433531102134194,1841574955343467545020255031,1864584676669209293340924267,1884989194930317443035713912,1902852526040013162033986815,1918229341486878771081460757,1931165705750482247171537687,1941699675254839194042353352,1949861777928681523864936172,1955675388000283757994809674,1959157007053368450519102929,1960316459374746033054842720]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



end MorleySmall

set_option maxHeartbeats 1000000 in
private theorem smallOrders :
    ∀ k : Fin 53, 7 ≤ k.val → ¬ k.val.Prime → k.val = 8 ∨ k.val = 9 ∨ k.val = 10 ∨ k.val = 12 ∨ k.val = 14 ∨ k.val = 15 ∨ k.val = 16 ∨ k.val = 18 ∨ k.val = 20 ∨ k.val = 21 ∨ k.val = 22 ∨ k.val = 24 ∨ k.val = 25 ∨ k.val = 26 ∨ k.val = 27 ∨ k.val = 28 ∨ k.val = 30 ∨ k.val = 32 ∨ k.val = 33 ∨ k.val = 34 ∨ k.val = 35 ∨ k.val = 36 ∨ k.val = 38 ∨ k.val = 39 ∨ k.val = 40 ∨ k.val = 42 ∨ k.val = 44 ∨ k.val = 45 ∨ k.val = 46 ∨ k.val = 48 ∨ k.val = 49 ∨ k.val = 50 ∨ k.val = 51 ∨ k.val = 52 :=
  by decide +kernel

theorem OMA.solution : OMA.R_arxiv_2610_01216_R1.H2 := by
  intro n hn hnprime _
  by_cases h : 52 ≤ n
  · exact NeonMorley.large_order h
  let k : Fin 53 := ⟨n+1, by omega⟩
  have hc := smallOrders k (by dsimp [k]; omega) hnprime
  change n+1 = 8 ∨ n+1 = 9 ∨ n+1 = 10 ∨ n+1 = 12 ∨ n+1 = 14 ∨ n+1 = 15 ∨ n+1 = 16 ∨ n+1 = 18 ∨ n+1 = 20 ∨ n+1 = 21 ∨ n+1 = 22 ∨ n+1 = 24 ∨ n+1 = 25 ∨ n+1 = 26 ∨ n+1 = 27 ∨ n+1 = 28 ∨ n+1 = 30 ∨ n+1 = 32 ∨ n+1 = 33 ∨ n+1 = 34 ∨ n+1 = 35 ∨ n+1 = 36 ∨ n+1 = 38 ∨ n+1 = 39 ∨ n+1 = 40 ∨ n+1 = 42 ∨ n+1 = 44 ∨ n+1 = 45 ∨ n+1 = 46 ∨ n+1 = 48 ∨ n+1 = 49 ∨ n+1 = 50 ∨ n+1 = 51 ∨ n+1 = 52 at hc
  rcases hc with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · have hn8 : n = 7 := by omega
    subst n
    exact MorleySmall.order8
  · have hn9 : n = 8 := by omega
    subst n
    exact MorleySmall.order9
  · have hn10 : n = 9 := by omega
    subst n
    exact MorleySmall.order10
  · have hn12 : n = 11 := by omega
    subst n
    exact MorleySmall.order12
  · have hn14 : n = 13 := by omega
    subst n
    exact MorleySmall.order14
  · have hn15 : n = 14 := by omega
    subst n
    exact MorleySmall.order15
  · have hn16 : n = 15 := by omega
    subst n
    exact MorleySmall.order16
  · have hn18 : n = 17 := by omega
    subst n
    exact MorleySmall.order18
  · have hn20 : n = 19 := by omega
    subst n
    exact MorleySmall.order20
  · have hn21 : n = 20 := by omega
    subst n
    exact MorleySmall.order21
  · have hn22 : n = 21 := by omega
    subst n
    exact MorleySmall.order22
  · have hn24 : n = 23 := by omega
    subst n
    exact MorleySmall.order24
  · have hn25 : n = 24 := by omega
    subst n
    exact MorleySmall.order25
  · have hn26 : n = 25 := by omega
    subst n
    exact MorleySmall.order26
  · have hn27 : n = 26 := by omega
    subst n
    exact MorleySmall.order27
  · have hn28 : n = 27 := by omega
    subst n
    exact MorleySmall.order28
  · have hn30 : n = 29 := by omega
    subst n
    exact MorleySmall.order30
  · have hn32 : n = 31 := by omega
    subst n
    exact MorleySmall.order32
  · have hn33 : n = 32 := by omega
    subst n
    exact MorleySmall.order33
  · have hn34 : n = 33 := by omega
    subst n
    exact MorleySmall.order34
  · have hn35 : n = 34 := by omega
    subst n
    exact MorleySmall.order35
  · have hn36 : n = 35 := by omega
    subst n
    exact MorleySmall.order36
  · have hn38 : n = 37 := by omega
    subst n
    exact MorleySmall.order38
  · have hn39 : n = 38 := by omega
    subst n
    exact MorleySmall.order39
  · have hn40 : n = 39 := by omega
    subst n
    exact MorleySmall.order40
  · have hn42 : n = 41 := by omega
    subst n
    exact MorleySmall.order42
  · have hn44 : n = 43 := by omega
    subst n
    exact MorleySmall.order44
  · have hn45 : n = 44 := by omega
    subst n
    exact MorleySmall.order45
  · have hn46 : n = 45 := by omega
    subst n
    exact MorleySmall.order46
  · have hn48 : n = 47 := by omega
    subst n
    exact MorleySmall.order48
  · have hn49 : n = 48 := by omega
    subst n
    exact MorleySmall.order49
  · have hn50 : n = 49 := by omega
    subst n
    exact MorleySmall.order50
  · have hn51 : n = 50 := by omega
    subst n
    exact MorleySmall.order51
  · have hn52 : n = 51 := by omega
    subst n
    exact MorleySmall.order52
