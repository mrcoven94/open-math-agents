import OMAStatements.S_arxiv_2609_13666

open OMA.S_arxiv_2609_13666 SimpleGraph Matrix Finset
namespace WheelStudy
noncomputable section
variable {V : Type} [Fintype V] (G : SimpleGraph V)

def act (x : V → ℝ) : V → ℝ := by
  classical
  exact G.adjMatrix ℝ *ᵥ x

theorem act_eq (x : V → ℝ) (v : V) [DecidableRel G.Adj] :
    act G x v = ∑ w, if G.Adj v w then x w else 0 := by
  classical
  simp [act, mulVec, dotProduct]

theorem interchange (x y : V → ℝ) : x ⬝ᵥ act G y = act G x ⬝ᵥ y := by
  classical
  unfold act
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_adjMatrix]

theorem scaleAct (x : V → ℝ) (t : ℝ) : act G (t • x) = t • act G x := by
  classical
  exact mulVec_smul _ _ _

theorem unit_max [Nonempty V] :
    ∃ x : V → ℝ, (∀ v, 0 ≤ x v) ∧ x ⬝ᵥ x = 1 ∧
      x ⬝ᵥ act G x = spectralRadius G ∧
      ∀ y : V → ℝ, y ⬝ᵥ y = 1 → y ⬝ᵥ act G y ≤ spectralRadius G := by
  classical
  let S := {x : V → ℝ | x ⬝ᵥ x = 1}
  have hc : IsCompact S := by
    refine (isCompact_Icc (a := fun _ : V => (-1 : ℝ)) (b := fun _ => 1)).of_isClosed_subset
      (isClosed_eq (by unfold dotProduct; fun_prop) continuous_const) ?_
    intro x hx
    change x ⬝ᵥ x = 1 at hx
    have bound (v : V) : x v * x v ≤ 1 := by
      rw [← hx]
      exact single_le_sum (f := fun i => x i * x i) (fun i _ => mul_self_nonneg _) (mem_univ v)
    exact ⟨fun v => by change -1 ≤ x v; nlinarith [bound v],
      fun v => by change x v ≤ 1; nlinarith [bound v]⟩
  have hn : S.Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨Pi.single v 1, by change _ ⬝ᵥ _ = (1 : ℝ); simp⟩
  obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn hn (f := fun x => x ⬝ᵥ act G x)
    (by unfold act mulVec dotProduct; fun_prop)
  change x ⬝ᵥ x = 1 at hx
  have hρ : spectralRadius G = x ⬝ᵥ act G x := by
    refine IsGreatest.csSup_eq ⟨⟨x, by simpa [dotProduct, sq] using hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hm (show y ⬝ᵥ y = 1 by simpa [sq, dotProduct] using hy)
  rw [hρ]
  let y := fun i => |x i|
  have hy : y ⬝ᵥ y = 1 := by simpa [dotProduct, y, ← sq] using hx
  refine ⟨y, fun i => abs_nonneg _, hy, le_antisymm (hm hy) ?_, fun _ h => hm h⟩
  unfold dotProduct
  apply sum_le_sum
  intro i _
  rw [act_eq, act_eq, mul_sum, mul_sum]
  apply sum_le_sum
  intro j _
  by_cases h : G.Adj i j
  · simpa [h, y, abs_mul] using le_abs_self (x i * x j)
  · simp [h]

theorem rayleigh [Nonempty V] (x : V → ℝ) :
    x ⬝ᵥ act G x ≤ spectralRadius G * (x ⬝ᵥ x) := by
  classical
  have hn : 0 ≤ x ⬝ᵥ x := sum_nonneg fun i _ => mul_self_nonneg _
  rcases hn.eq_or_lt with h|h
  · have hx : x = 0 := by
      funext i
      have hh : x i * x i ≤ x ⬝ᵥ x :=
        single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _) (mem_univ i)
      change x i = 0
      nlinarith
    simp [hx]
  obtain ⟨_,_,_,_,hm⟩ := unit_max G
  let t := (Real.sqrt (x ⬝ᵥ x))⁻¹
  have ht : t * t * (x ⬝ᵥ x) = 1 := by
    rw [← sq, show t = _ from rfl, inv_pow, Real.sq_sqrt hn, inv_mul_cancel₀ h.ne']
  have hh := hm (t • x) (by rw [smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc]; exact ht)
  rw [scaleAct, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hh
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hh hn)
  linear_combination -(x ⬝ᵥ act G x) * ht

theorem maximizing_eigen [Nonempty V] (x : V → ℝ) (h : x ⬝ᵥ act G x =
    spectralRadius G * (x ⬝ᵥ x)) (v : V) : act G x v = spectralRadius G * x v := by
  classical
  let d := act G x v - spectralRadius G * x v
  have h1 (t : ℝ) : 2 * t * d ≤ spectralRadius G * t ^ 2 := by
    let z : V → ℝ := Pi.single v t
    have hz : act G z v = 0 := by
      rw [act_eq]
      apply sum_eq_zero
      intro i _
      by_cases e : i = v <;> simp [z, e]
    have ha : act G (x + z) = act G x + act G z := mulVec_add _ _ _
    have hb := rayleigh G (x + z)
    rw [ha, add_dotProduct, dotProduct_add, dotProduct_add, interchange G x z, h,
      add_dotProduct, dotProduct_add, dotProduct_add] at hb
    have hc : z ⬝ᵥ act G z = 0 := by rw [single_dotProduct, hz, mul_zero]
    rw [hc] at hb
    simp only [z, single_dotProduct, dotProduct_single, Pi.single_eq_same] at hb
    unfold d
    linarith
  have hn : 0 < |spectralRadius G| + 1 := by positivity
  have hb := h1 (d / (|spectralRadius G| + 1))
  field_simp at hb
  have hd : d = 0 := by
    by_contra he
    have hp := mul_pos (show 0 < 2 * (|spectralRadius G| + 1) - spectralRadius G by
      linarith [le_abs_self (spectralRadius G), abs_nonneg (spectralRadius G)]) (sq_pos_of_ne_zero he)
    linarith
  exact sub_eq_zero.mp hd

end
end WheelStudy

open OMA.S_arxiv_2609_13666 SimpleGraph Matrix Finset
namespace WheelStudy
noncomputable section
variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}

theorem adj_le_act {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) {u v : V} (h : G.Adj u v) :
    x v ≤ act G x u := by
  classical
  unfold act
  rw [adjMatrix_mulVec_apply]
  exact single_le_sum (fun i _ => hx i) (mem_neighborFinset G u v |>.mpr h)

theorem positive_unit (hg : G.Connected) :
    ∃ x : V → ℝ, (∀ v, 0 < x v) ∧ x ⬝ᵥ x = 1 ∧
      ∀ v, act G x v = spectralRadius G * x v := by
  let := hg.nonempty
  obtain ⟨x,hx,h1,h2,_⟩ := unit_max G
  have he := maximizing_eigen G x (by rw [h1, mul_one, h2])
  refine ⟨x, ?_, h1, he⟩
  intro v
  by_contra! hn
  have hz : x v = 0 := le_antisymm hn (hx _)
  have walk_zero {a b : V} (p : G.Walk a b) : x a = 0 → x b = 0 := by
    induction p with
    | nil => exact id
    | @cons a b c hab _ ih =>
      intro ha
      have h := adj_le_act hx hab
      rw [he, ha, mul_zero] at h
      exact ih (le_antisymm h (hx _))
  have h0 : x = 0 := funext fun i => walk_zero (hg v i).some hz
  simp [h0] at h1

theorem normalized (hg : G.Connected) :
    ∃ (x : V → ℝ) (u : V), x u = 1 ∧ (∀ v, 0 < x v) ∧ (∀ v, x v ≤ 1) ∧
      ∀ v, act G x v = spectralRadius G * x v := by
  let := hg.nonempty
  obtain ⟨x,hx,_,he⟩ := positive_unit hg
  obtain ⟨u,_,hu⟩ := exists_max_image univ x univ_nonempty
  refine ⟨(x u)⁻¹ • x, u, inv_mul_cancel₀ (hx u).ne', fun i => mul_pos (inv_pos.mpr (hx u))
    (hx i), fun i => ?_, fun i => ?_⟩
  · change (x u)⁻¹ * x i ≤ 1
    rw [inv_mul_le_iff₀ (hx u), mul_one]
    exact hu i (mem_univ _)
  · rw [scaleAct, Pi.smul_apply, Pi.smul_apply, he, smul_eq_mul, smul_eq_mul, mul_left_comm]

theorem radius_pos (hg : G.Connected) {u v : V} (h : G.Adj u v) :
    0 < spectralRadius G := by
  obtain ⟨x,hx,_,he⟩ := positive_unit hg
  have hh := (hx v).trans_le (adj_le_act (fun i => (hx i).le) h)
  rw [he] at hh
  exact pos_of_mul_pos_left hh (hx u).le

theorem positive_eigen_radius [Nonempty V] {x : V → ℝ} {t : ℝ}
    (hx : ∀ i, 0 < x i) (he : ∀ i, act G x i = t * x i) : spectralRadius G = t := by
  obtain ⟨y,hy,h1,h2,_⟩ := unit_max G
  have hf := maximizing_eigen G y (by rw [h1, mul_one, h2])
  have hp : 0 < y ⬝ᵥ x := by
    have hn : ∃ i, y i ≠ 0 := by
      by_contra! h
      simp [dotProduct, h] at h1
    obtain ⟨i,hi⟩ := hn
    exact sum_pos' (fun j _ => mul_nonneg (hy j) (hx j).le)
      ⟨i, mem_univ _, mul_pos (lt_of_le_of_ne (hy i) (Ne.symm hi)) (hx i)⟩
  have h := interchange G y x
  rw [show act G x = t • x from funext he,
    show act G y = spectralRadius G • y from funext hf, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, smul_eq_mul] at h
  exact mul_right_cancel₀ hp.ne' h.symm

theorem iso_act {H : SimpleGraph W} (e : G ≃g H) (x : W → ℝ) (v : V) :
    act G (x ∘ e) v = act H x (e v) := by
  classical
  rw [act_eq, act_eq, ← Equiv.sum_comp e.toEquiv]
  apply sum_congr rfl
  intro i _
  change (if G.Adj v i then x (e i) else 0) = (if H.Adj (e v) (e i) then x (e i) else 0)
  simp only [e.map_adj_iff]

theorem iso_radius (hg : G.Connected) {H : SimpleGraph W} (e : G ≃g H) :
    spectralRadius G = spectralRadius H := by
  let : Nonempty W := hg.nonempty.map e
  obtain ⟨x,hx,_,he⟩ := positive_unit hg
  symm
  apply positive_eigen_radius (x := x ∘ e.symm) (fun i => hx _)
  intro i
  rw [iso_act, he]
  rfl

end
end WheelStudy

open OMA.S_arxiv_2609_13666 SimpleGraph Matrix Finset
namespace WheelStudy
noncomputable section
variable {k q r : ℕ}

abbrev Blocks (k q : ℕ) := Fin k ⊕ (Fin q ⊕ Unit)
def mass (x : Blocks k q → ℝ) := ∑ i, x (.inl i)
def firstMass (r : ℕ) (x : Blocks k q → ℝ) :=
  ∑ i : Fin k, if i.val < r then x (.inl i) else 0

theorem ext_connected (hr : 1 ≤ r) (hk : r < k) :
    (ExtremalGraph k q r).Connected := by
  let a : Fin k := ⟨0, by omega⟩
  have hu (v : Blocks k q) : (ExtremalGraph k q r).Reachable (.inl a) v := by
    by_cases h : Sum.inl a = v
    · subst v
      exact Reachable.refl _
    apply Adj.reachable
    refine ⟨h, Or.inl ?_⟩
    rcases v with i | (j | u)
    · trivial
    · trivial
    · exact hr
  exact ⟨fun u v => (hu u).symm.trans (hu v)⟩

theorem block_leaf (x : Blocks k q → ℝ) (i : Fin q) :
    act (ExtremalGraph k q r) x (.inr (.inl i)) = mass x := by
  classical
  rw [act_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [ExtremalGraph, mass]

theorem block_last (x : Blocks k q → ℝ) :
    act (ExtremalGraph k q r) x (.inr (.inr ())) = firstMass r x := by
  classical
  rw [act_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [ExtremalGraph, firstMass]

theorem block_core (x : Blocks k q → ℝ) (i : Fin k) :
    act (ExtremalGraph k q r) x (.inl i) + x (.inl i) =
    mass x + (∑ j : Fin q, x (.inr (.inl j))) +
      (if i.val < r then x (.inr (.inr ())) else 0) := by
  classical
  rw [act_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [ExtremalGraph, mass, ite_not]
  have h : (∑ j : Fin k, if i = j then 0 else x (.inl j)) + x (.inl i) =
      ∑ j, x (.inl j) := by
    conv => lhs; rhs; rw [← Fintype.sum_ite_eq i (fun j => x (.inl j))]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    split <;> simp
  linarith

theorem count_first (hk : r ≤ k) (t : ℝ) :
    (∑ i : Fin k, if i.val < r then t else 0) = r * t := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < r then t else 0), ← sum_filter]
  have h : {i ∈ range k | i < r} = range r := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [h, sum_const, card_range, nsmul_eq_mul]

theorem core_system {x : Blocks k q → ℝ} {p : ℝ}
    (he : ∀ i, act (ExtremalGraph k q r) x i = p * x i) (i : Fin k) :
    (p ^ 2 + p) * x (.inl i) = (p + q) * mass x +
      (if i.val < r then firstMass r x else 0) := by
  have h := block_core (r := r) x i
  rw [he] at h
  have hs : p * (∑ j : Fin q, x (.inr (.inl j))) = q * mass x := by
    rw [mul_sum]
    simp_rw [← he, block_leaf]
    simp
  have hl := block_last (r := r) x
  rw [he] at hl
  split_ifs at h ⊢
  · linear_combination p * h + hs + hl
  · linear_combination p * h + hs

theorem block_system (hk : r ≤ k) {x : Blocks k q → ℝ} {p : ℝ}
    (he : ∀ i, act (ExtremalGraph k q r) x i = p * x i) :
    (p ^ 2 - (k - 1 : ℝ) * p - k * q) * mass x = r * firstMass r x ∧
    (p ^ 2 + p - r) * firstMass r x = r * (p + q) * mass x := by
  have h := core_system he
  constructor
  · have ht := sum_congr (s₁ := univ) rfl (fun i _ => h i)
    rw [← mul_sum, sum_add_distrib, count_first hk, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul] at ht
    change (p ^ 2 + p) * mass x = _ at ht
    linear_combination ht
  · have ht : (p ^ 2 + p) * firstMass r x =
        ∑ i : Fin k, if i.val < r then (p + q) * mass x + firstMass r x else 0 := by
      unfold firstMass
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      by_cases hi : i.val < r
      · simpa [hi, firstMass] using h i
      · simp [hi]
    rw [count_first hk] at ht
    linear_combination ht

theorem quartic (hr : 1 ≤ r) (hk : r < k) (q : ℕ) :
    let p := spectralRadius (ExtremalGraph k q r)
    (p ^ 2 - (k - 1 : ℝ) * p - k * q) * (p ^ 2 + p - r) = (r : ℝ)^2 * (p + q) := by
  obtain ⟨x,hx,_,he⟩ := positive_unit (ext_connected (q := q) hr hk)
  obtain ⟨h1,h2⟩ := block_system hk.le he
  let p := spectralRadius (ExtremalGraph k q r)
  have hs : 0 < mass x := by
    let : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    exact sum_pos (fun i _ => hx _) univ_nonempty
  dsimp only
  apply mul_right_cancel₀ hs.ne'
  linear_combination (p ^ 2 + p - r) * h1 + (r : ℝ) * h2

end
end WheelStudy

open OMA.S_arxiv_2609_13666 SimpleGraph Matrix Finset
namespace WheelStudy
noncomputable section
variable {k q r : ℕ}

def excess (k q : ℕ) (t : ℝ) := t ^ 2 - (k - 1 : ℝ) * t - k * q

theorem ext_pos (hr : 1 ≤ r) (hk : r < k) (q : ℕ) :
    0 < spectralRadius (ExtremalGraph k q r) := by
  apply radius_pos (ext_connected hr hk) (u := .inl ⟨0, by omega⟩) (v := .inr (.inr ()))
  exact ⟨by simp, Or.inl hr⟩

theorem excess_pos (hr : 1 ≤ r) (hk : r < k) (q : ℕ) :
    0 < excess k q (spectralRadius (ExtremalGraph k q r)) := by
  obtain ⟨x,hx,_,he⟩ := positive_unit (ext_connected (q := q) hr hk)
  have hs : 0 ≤ mass x := sum_nonneg fun _ _ => (hx _).le
  have hf : 0 < firstMass r x := by
    rw [← block_last, he]
    exact mul_pos (ext_pos hr hk q) (hx _)
  have h := (block_system hk.le he).1
  unfold excess
  exact pos_of_mul_pos_left (h.symm ▸ mul_pos (by exact_mod_cast hr : (0:ℝ) < r) hf :
    0 < (_ : ℝ) * mass x) hs

theorem sharp_lower (hr : 1 ≤ r) (hk : r < k) (q : ℕ) :
    (r : ℝ)^2 < k * excess k q (spectralRadius (ExtremalGraph k q r)) := by
  let p := spectralRadius (ExtremalGraph k q r)
  have hp : 0 < p := ext_pos hr hk q
  have h1 : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have h2 : (r : ℝ) < k := by exact_mod_cast hk
  have he : 0 < excess k q p := excess_pos hr hk q
  have hid : (k * excess k q p - (r : ℝ)^2) * (p^2 + p) =
      r * ((k : ℝ) - r) * excess k q p := by
    have ht := quartic hr hk q
    dsimp only at ht
    unfold excess
    unfold p
    linear_combination (k : ℝ) * ht
  apply sub_pos.mp
  apply pos_of_mul_pos_left _ (show 0 ≤ p^2 + p by positivity)
  rw [hid]
  exact mul_pos (mul_pos h1 (sub_pos.mpr h2)) he

theorem large_radius (hr : 1 ≤ r) (hk : r < k) (q : ℕ) :
    (k : ℝ) - 1 < spectralRadius (ExtremalGraph k q r) := by
  have hp := ext_pos hr hk q
  have he := excess_pos hr hk q
  unfold excess at he
  apply lt_of_mul_lt_mul_right _ hp.le
  nlinarith [show (0:ℝ) ≤ k * (q : ℝ) by positivity]

theorem competitor_lower (hr : 1 ≤ r) (hk : r < k) {t : ℝ}
    (ht : spectralRadius (ExtremalGraph k q r) ≤ t) :
    (r : ℝ)^2 < k * excess k q t := by
  apply lt_of_lt_of_le (sharp_lower hr hk q)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hp := ext_pos hr hk q
  have hb := large_radius hr hk q
  unfold excess
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hb.le)]

theorem competitor_master (hr : 1 ≤ r) (hk : r < k) {t : ℝ}
    (ht : spectralRadius (ExtremalGraph k q r) ≤ t) :
    (↑(k.choose 2 + k*q + r) : ℝ) - k.choose 2 - (r : ℝ) + (r : ℝ)^2 / k <
      t^2 - (k-1 : ℝ)*t := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h := competitor_lower hr hk ht
  rw [mul_comm] at h
  have hd := (div_lt_iff₀ hk').mpr h
  unfold excess at hd
  push_cast
  linarith

end
end WheelStudy

open OMA.S_arxiv_2609_13666 SimpleGraph Matrix Finset
namespace WheelStudy
noncomputable section
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def arcs (f : V → V → ℝ) := ∑ i, ∑ j, if G.Adj i j then f i j else 0

theorem arcs_swap (f : V → V → ℝ) : arcs G (fun i j => f j i) = arcs G f := by
  unfold arcs
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [adj_comm]

theorem arcs_add (f g : V → V → ℝ) :
    arcs G (fun i j => f i j + g i j) = arcs G f + arcs G g := by
  unfold arcs
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by split <;> simp

theorem arcs_sub (f g : V → V → ℝ) :
    arcs G (fun i j => f i j - g i j) = arcs G f - arcs G g := by
  unfold arcs
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by split <;> simp

theorem arcs_one : arcs G (fun _ _ => 1) = 2 * (G.edgeSet.ncard : ℝ) := by
  have h : ∑ i, G.degree i = 2 * G.edgeSet.ncard := by
    rw [sum_degrees_eq_twice_card_edges, Set.ncard_eq_toFinset_card']
    rfl
  simp only [arcs, sum_boole, ← neighborFinset_eq_filter, card_neighborFinset_eq_degree]
  exact_mod_cast h

theorem arcs_mono {f g : V → V → ℝ} (h : ∀ i j, G.Adj i j → f i j ≤ g i j) :
    arcs G f ≤ arcs G g := by
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  split
  · exact h i j ‹_›
  · exact le_rfl

def step (x : V → ℝ) (u i j : V) := if G.Adj u i then x j else 0

theorem two_step {x : V → ℝ} {t : ℝ} (he : ∀ i, act G x i = t * x i) (u : V) :
    arcs G (step G x u) = t^2 * x u := by
  have h : arcs G (step G x u) = act G (act G x) u := by
    rw [act_eq]
    apply sum_congr rfl
    intro i _
    by_cases hi : G.Adj u i <;> simp [step, hi, act_eq]
  rw [h, show act G x = t • x from funext he, scaleAct, Pi.smul_apply, smul_eq_mul, he]
  ring

theorem master {x : V → ℝ} {t : ℝ} (he : ∀ i, act G x i = t * x i) {u : V}
    (hu : x u = 1) :
    arcs G (fun i j => step G x u i j + step G x u j i - 1) =
      2 * (t^2 - G.edgeSet.ncard) := by
  rw [arcs_sub, arcs_add, arcs_swap G (step G x u), two_step G he, hu, arcs_one]
  ring

def heavy (x : V → ℝ) (u : V) : Finset V := {i | G.Adj u i ∧ 1/2 < x i}

variable [DecidableEq V]

def charge (x : V → ℝ) (u i j : V) :=
  if i ∈ heavy G x u then (if G.Adj u j then x j else 0) else 0

theorem charge_sum {x : V → ℝ} {t : ℝ} (hx : ∀ i, 0 ≤ x i)
    (he : ∀ i, act G x i = t * x i) {u : V} (hu : x u = 1) :
    arcs G (charge G x u) ≤ (heavy G x u).card * t := by
  have h : (∑ j, if G.Adj u j then x j else 0) = t := by
    rw [← act_eq, he, hu, mul_one]
  have hd : (heavy G x u).card * t = ∑ i, if i ∈ heavy G x u then t else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  rw [hd]
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ heavy G x u
  · rw [if_pos hi, ← h]
    apply sum_le_sum
    intro j _
    unfold charge
    rw [if_pos hi]
    split_ifs <;> first | exact le_rfl | exact hx _
  · simp [charge, hi]

theorem heavy_bound {x : V → ℝ} {t : ℝ} (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i ≤ 1)
    (he : ∀ i, act G x i = t * x i) {u : V} (hu : x u = 1) :
    t^2 ≤ G.edgeSet.ncard + (heavy G x u).card * t := by
  have h : arcs G (fun i j => step G x u i j + step G x u j i - 1) ≤
      arcs G (fun i j => charge G x u i j + charge G x u j i) := by
    apply arcs_mono
    intro i j _
    have hn (a b : V) : 0 ≤ charge G x u a b := by
      unfold charge
      split_ifs <;> first | exact hx _ | exact le_rfl
    by_cases hi : G.Adj u i
    · by_cases hj : G.Adj u j
      · simp only [step, hi, hj, if_true, charge, heavy, mem_filter, mem_univ,
          true_and]
        split_ifs <;> linarith [hx i, hx j, hx' i, hx' j]
      · simp only [step, hi, hj, if_true, if_false]
        linarith [hx' j, hn i j, hn j i]
    · simp only [step, hi, if_false]
      split <;> linarith [hx' i, hn i j, hn j i]
  rw [master G he hu, arcs_add, arcs_swap G (charge G x u)] at h
  linarith [charge_sum G hx he hu]

theorem many_heavy {k q r : ℕ} (hr : 1 ≤ r) (hk : r < k)
    (hm : G.edgeSet.ncard = k.choose 2 + k*q + r)
    (ht : spectralRadius (ExtremalGraph k q r) ≤ spectralRadius G)
    (hl : (k.choose 2 : ℝ) + r ≤ spectralRadius G)
    {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i ≤ 1)
    (he : ∀ i, act G x i = spectralRadius G * x i) {u : V} (hu : x u = 1) :
    k ≤ (heavy G x u).card + 1 := by
  by_contra! hc
  have hd : ((heavy G x u).card : ℝ) + 2 ≤ k := by
    exact_mod_cast (show (heavy G x u).card + 2 ≤ k by omega)
  have hp := (ext_pos hr hk q).le.trans ht
  have h := heavy_bound G hx hx' he hu
  rw [hm] at h
  linarith [competitor_master hr hk ht, mul_le_mul_of_nonneg_right hd hp,
    show (0:ℝ) ≤ (r:ℝ)^2 / k by positivity]

end
end WheelStudy

open OMA.S_arxiv_2609_13666 SimpleGraph Matrix Finset
namespace WheelStudy
noncomputable section
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def links (S : Finset V) (v : V) := (S.filter (G.Adj v)).card
def weight (S : Finset V) (x : V → ℝ) (v : V) :=
  ∑ i ∈ S, if G.Adj v i then x i else 0

omit [Fintype V] in
theorem links_le (S : Finset V) (v : V) : links G S v ≤ S.card := card_filter_le _ _

omit [Fintype V] in
theorem weights_swap (S U : Finset V) (x : V → ℝ) :
    ∑ i ∈ S, weight G U x i = ∑ j ∈ U, (links G S j : ℝ) * x j := by
  unfold weight
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [adj_comm (v := j), ← sum_filter, sum_const, nsmul_eq_mul, links]

variable [DecidableEq V]

theorem weights_partition (S : Finset V) (x : V → ℝ) (v : V) :
    act G x v = weight G S x v + weight G Sᶜ x v := by
  rw [act_eq]
  exact (sum_add_sum_compl S _).symm

omit [Fintype V] in
theorem clique_links {S : Finset V} (hc : G.IsClique (S : Set V)) {i : V} (hi : i ∈ S) :
    links G S i = S.card - 1 := by
  have h : S.filter (G.Adj i) = S.erase i := by
    ext j
    rw [mem_filter, mem_erase]
    exact ⟨fun ⟨hj,h⟩ => ⟨h.ne.symm,hj⟩, fun ⟨hn,hj⟩ => ⟨hj,hc hi hj hn.symm⟩⟩
  rw [links, h, card_erase_of_mem hi]

theorem core_sum {S : Finset V} (hc : G.IsClique (S : Set V)) (x : V → ℝ) :
    ∑ i ∈ S, act G x i =
      ↑(S.card - 1) * ∑ i ∈ S, x i + ∑ j ∈ Sᶜ, (links G S j : ℝ) * x j := by
  simp_rw [weights_partition G S x]
  rw [sum_add_distrib, weights_swap, weights_swap, mul_sum]
  exact congrArg (· + _) (sum_congr rfl fun _ hi => by rw [clique_links G hc hi])

theorem balance {S : Finset V} (hc : G.IsClique (S : Set V)) :
    S.card * (S.card - 1) + 2 * (∑ v ∈ Sᶜ, links G S v) + (∑ v ∈ Sᶜ, links G Sᶜ v) =
      2 * G.edgeSet.ncard := by
  have hh (U : Finset V) : (∑ i ∈ U, act G (fun _ => 1) i) =
      (∑ i ∈ S, (links G U i : ℝ)) + ∑ i ∈ Sᶜ, (links G U i : ℝ) := by
    simp_rw [weights_partition G S]
    rw [sum_add_distrib, weights_swap, weights_swap]
    simp
  have h := arcs_one G
  have he : arcs G (fun _ _ => 1) = ∑ i, act G (fun _ => 1) i := by
    simp only [arcs, act_eq]
  rw [he, ← sum_add_sum_compl S, core_sum G hc, hh Sᶜ] at h
  have hs := weights_swap G S Sᶜ (fun _ => 1)
  simp only [mul_one, weight, sum_boole] at hs
  change (∑ i ∈ S, (links G Sᶜ i : ℝ)) = _ at hs
  rw [hs] at h
  simp only [mul_one, sum_const, nsmul_eq_mul] at h
  have h' : (S.card : ℝ) * ↑(S.card-1) + 2 * (∑ v ∈ Sᶜ, (links G S v : ℝ)) +
      (∑ v ∈ Sᶜ, (links G Sᶜ v : ℝ)) = 2 * G.edgeSet.ncard := by linarith
  exact_mod_cast h'

theorem core_identity {k : ℕ} {S : Finset V} (hc : G.IsClique (S : Set V))
    (hs : S.card = k) (hk : 1 ≤ k) {x : V → ℝ} {t : ℝ} (he : ∀ i, act G x i = t*x i) :
    (t^2 - (k-1 : ℝ)*t) * ∑ i ∈ S, x i =
      ∑ j ∈ Sᶜ, (links G S j : ℝ) * (weight G S x j + weight G Sᶜ x j) := by
  have h := core_sum G hc x
  simp_rw [he, hs, Nat.cast_sub hk, Nat.cast_one] at h
  rw [← mul_sum] at h
  have hh : (∑ j ∈ Sᶜ, (links G S j : ℝ) * (weight G S x j + weight G Sᶜ x j)) =
      t * ∑ j ∈ Sᶜ, (links G S j : ℝ) * x j := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← weights_partition, he, mul_left_comm]
  rw [hh]
  linear_combination t * h

theorem edge_budget {k q r : ℕ} {S : Finset V} (hc : G.IsClique (S : Set V))
    (hs : S.card = k) (hm : G.edgeSet.ncard = k.choose 2 + k*q+r) :
    ∃ e : ℕ, e + (∑ i ∈ Sᶜ, links G S i) = k*q+r ∧
      (∑ i ∈ Sᶜ, links G Sᶜ i) = 2*e := by
  have h := balance G hc
  have h2 : k * (k-1) = 2 * k.choose 2 := by
    rw [Nat.choose_two_right]
    have hd : 2 ∣ k*(k-1) := by
      rcases Nat.even_or_odd k with h | h
      · exact dvd_mul_of_dvd_left h.two_dvd _
      · obtain ⟨j,hj⟩ := h
        exact dvd_mul_of_dvd_right ⟨j, by omega⟩ _
    exact (Nat.mul_div_cancel' hd).symm
  rw [hs, hm, h2] at h
  exact ⟨k*q+r - ∑ i ∈ Sᶜ, links G S i, by omega, by omega⟩

end
end WheelStudy

open Finset
namespace WheelStudy
variable {V : Type} {k a b : ℕ}

def loss (k a : ℕ) := a * (k-a)

theorem merge_loss (ha : a ≤ k) (hb : b < k) :
    loss k ((a+b)%k) + 2 * min a (k-a) * min b (k-b) ≤ loss k a + loss k b := by
  unfold loss
  by_cases h : a+b < k
  · rw [Nat.mod_eq_of_lt h]
    have h' : 2 * min a (k-a) * min b (k-b) ≤ 2 * a * b :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (min_le_left _ _)) (min_le_left _ _)
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_sub]
    have h1 := Nat.mul_le_mul_left a ha
    have h2 := Nat.mul_le_mul_left b hb.le
    have h3 := Nat.mul_le_mul_left (a+b) h.le
    have hh : (a+b)*k + (a*a + b*b) + 2*a*b = a*k + b*k + (a+b)*(a+b) := by ring
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h' : 2 * min a (k-a) * min b (k-b) ≤ 2 * (k-a) * (k-b) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (min_le_right _ _)) (min_le_right _ _)
    suffices (a+b-k)*(k-(a+b-k)) + 2*(k-a)*(k-b) = a*(k-a) + b*(k-b) by omega
    have h1 : a = (a+b-k) + (k-b) := by omega
    have h2 : b = (a+b-k) + (k-a) := by omega
    have h3 : k-(a+b-k) = (k-b) + (k-a) := by omega
    rw [h3, show a*(k-a) = ((a+b-k)+(k-b))*(k-a) by rw [← h1],
      show b*(k-b) = ((a+b-k)+(k-a))*(k-b) by rw [← h2]]
    ring

theorem merge_le (hk : 0 < k) (ha : a ≤ k) (b : ℕ) :
    loss k ((a+b)%k) ≤ loss k a + loss k (b%k) := by
  have h := merge_loss ha (Nat.mod_lt b hk)
  rw [Nat.add_mod_mod] at h
  omega

theorem pack_le (hk : 0 < k) (S : Finset V) (d : V → ℕ) (hd : ∀ i ∈ S, d i ≤ k) :
    loss k ((∑ i ∈ S, d i)%k) ≤ ∑ i ∈ S, loss k (d i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [loss]
  | @insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (merge_le hk (hd i (mem_insert_self _ _)) _).trans
      (Nat.add_le_add_left (ih (fun j hj => hd j (mem_insert_of_mem hj))) _)

theorem pack_strict (hk : 0 < k) (S : Finset V) (d : V → ℕ) (hd : ∀ i ∈ S, d i ≤ k)
    {i j : V} (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    (hi' : 0 < d i ∧ d i < k) (hj' : 0 < d j ∧ d j < k) :
    loss k ((∑ a ∈ S, d a)%k) < ∑ a ∈ S, loss k (d a) := by
  classical
  let U := (S.erase i).erase j
  have hU : U ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have splitSum (f : V → ℕ) : ∑ a ∈ S, f a = f i + f j + ∑ a ∈ U, f a := by
    unfold U
    rw [add_assoc, add_sum_erase _ _ (mem_erase.mpr ⟨hne.symm,hj⟩), add_sum_erase _ _ hi]
  rw [splitSum d, splitSum (fun a => loss k (d a))]
  have hp := merge_loss hi'.2.le hj'.2
  have hp' : 0 < 2 * min (d i) (k-d i) * min (d j) (k-d j) :=
    Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  have hm := merge_le hk (Nat.mod_lt (d i + d j) hk).le (∑ a ∈ U, d a)
  rw [Nat.mod_add_mod] at hm
  have hs := pack_le hk U d (fun a h => hd a (hU h))
  omega

theorem pack_extra (hk : 0 < k) (S : Finset V) (d : V → ℕ) (hd : ∀ i ∈ S, d i ≤ k)
    {e q r : ℕ} (hr : r < k) (he : e + (∑ i ∈ S, d i) = k*q+r) :
    loss k r ≤ (k-1)*e + ∑ i ∈ S, loss k (d i) := by
  have hm := merge_le hk (Nat.mod_lt e hk).le (∑ i ∈ S, d i)
  rw [Nat.mod_add_mod, he, Nat.mul_add_mod, Nat.mod_eq_of_lt hr] at hm
  have h : loss k (e%k) ≤ (k-1)*e := by
    unfold loss
    by_cases h0 : e%k = 0
    · simp [h0]
    rw [mul_comm]
    exact Nat.mul_le_mul (by omega) (Nat.mod_le _ _)
  exact hm.trans (Nat.add_le_add h (pack_le hk S d hd))

theorem pack_rigid (hk : 0 < k) (S : Finset V) (d : V → ℕ) (hd : ∀ i ∈ S, d i ≤ k)
    {e q r : ℕ} (hr : r < k) (he : e + (∑ i ∈ S, d i) = k*q+r)
    (hl : 2 * ((k-1)*e + ∑ i ∈ S, loss k (d i)) + e < 2 * loss k r + 1) :
    e = 0 ∧ ∀ i ∈ S, ∀ j ∈ S, 0 < d i ∧ d i < k → 0 < d j ∧ d j < k → i = j := by
  have hb := pack_extra hk S d hd hr he
  have hz : e = 0 := by omega
  subst e
  simp only [zero_add, mul_zero] at he hl
  refine ⟨rfl, ?_⟩
  intro i hi j hj hi' hj'
  by_contra h
  have hp := pack_strict hk S d hd hi hj h hi' hj'
  rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt hr] at hp
  omega

end WheelStudy

open OMA.S_arxiv_2609_13666 SimpleGraph Finset
namespace WheelStudy
noncomputable section
variable {k q r : ℕ}

def floorWeight (k : ℕ) : ℝ := 1 - 1 / (4 * ((k : ℝ)^2 + 1))
def ceilingWeight (k : ℕ) : ℝ := 1 / (8 * k)

theorem floor_pos (k : ℕ) : 0 < floorWeight k := by
  unfold floorWeight
  rw [sub_pos, div_lt_iff₀ (by positivity)]
  nlinarith [sq_nonneg (k:ℝ)]

theorem floor_gap (hk : r < k) :
    (loss k r : ℝ) < floorWeight k * (loss k r + 1/2) := by
  have h : (loss k r : ℝ) ≤ (k : ℝ)^2 := by
    exact_mod_cast (show loss k r ≤ k^2 by
      rw [sq]
      exact Nat.mul_le_mul hk.le (Nat.sub_le _ _))
  unfold floorWeight
  rw [sub_mul, one_mul, div_mul_eq_mul_div]
  have h1 : 1 * ((loss k r : ℝ) + 1/2) / (4 * ((k : ℝ)^2 + 1)) < 1/2 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg (k : ℝ)]
  linarith

theorem floor_edge (hk : 0 < k) :
    floorWeight k * (k - 1/2 : ℝ) ≤ k * floorWeight k - 2 * k * ceilingWeight k := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have h1 : 2 * (k : ℝ) * ceilingWeight k = 1/4 := by
    unfold ceilingWeight
    field_simp
    ring
  have h2 : 1/2 ≤ floorWeight k := by
    unfold floorWeight
    have hh : 1 / (4 * ((k : ℝ)^2 + 1)) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (k:ℝ)]
    linarith
  rw [h1]
  linarith

theorem spending_limit (hr : 1 ≤ r) (hk : r < k) {t s : ℝ}
    (ht : spectralRadius (ExtremalGraph k q r) ≤ t) (hs : 0 < s) (hs' : s ≤ k) :
    ((r : ℝ) - excess k q t) * s < loss k r := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h := competitor_lower hr hk ht
  have h1 : (r : ℝ) - excess k q t < r - (r : ℝ)^2 / k := by
    rw [sub_lt_sub_iff_left, div_lt_iff₀ hk']
    linarith
  have h2 : (0:ℝ) ≤ r - (r : ℝ)^2 / k := by
    rw [sub_nonneg, div_le_iff₀ hk', sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk.le) (by positivity)
  apply lt_of_lt_of_eq ((mul_lt_mul_of_pos_right h1 hs).trans_le
    (mul_le_mul_of_nonneg_left hs' h2))
  rw [loss, Nat.cast_mul, Nat.cast_sub hk.le, sub_mul, div_mul_cancel₀ _ hk'.ne']
  ring

theorem integer_gap (hk : r < k) {e L : ℕ}
    (h : floorWeight k * (L + (k-1/2 : ℝ)*e) < loss k r) :
    2 * ((k-1)*e + L) + e < 2 * loss k r + 1 := by
  have h1 := lt_of_mul_lt_mul_left (h.trans (floor_gap hk)) (floor_pos k).le
  have h2 : (2:ℝ) * (((k:ℝ)-1)*e + L) + e < 2 * (loss k r : ℝ) + 1 := by linarith
  have hk1 : 1 ≤ k := by omega
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hk1] at h2
  exact_mod_cast h2

end
end WheelStudy

open OMA.S_arxiv_2609_13666 SimpleGraph Finset
namespace WheelStudy
noncomputable section
variable {V : Type} {k q r : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]

theorem weight_ceiling {U : Finset V} {x : V → ℝ} {b : ℝ} (hb : ∀ i ∈ U, x i ≤ b)
    (v : V) : weight G U x v ≤ (links G U v : ℝ)*b := by
  rw [weight, ← sum_filter, links, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun i hi => hb _ (mem_filter.mp hi).1

theorem missing_cost {S : Finset V} (hs : S.card = k) {x : V → ℝ} {a : ℝ}
    (ha : ∀ i ∈ S, a ≤ x i) (v : V) :
    a * loss k (links G S v) ≤
      links G S v * ((∑ i ∈ S, x i) - weight G S x v) := by
  have h : (↑(k - links G S v) : ℝ)*a ≤ (∑ i ∈ S, x i) - weight G S x v := by
    have h1 := card_filter_add_card_filter_not (s := S) (G.Adj v)
    have h2 : k - links G S v = (S.filter fun i => ¬G.Adj v i).card := by
      unfold links
      omega
    rw [h2, ← nsmul_eq_mul, ← sum_const, weight, ← sum_filter,
      ← sum_filter_add_sum_filter_not S (G.Adj v) x, add_sub_cancel_left]
    exact sum_le_sum fun i hi => ha _ (mem_filter.mp hi).1
  rw [loss, Nat.cast_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  exact le_of_eq (by ring)

variable [Fintype V] [DecidableEq V]

theorem vertex_cost {S : Finset V} (hs : S.card = k) {x : V → ℝ}
    (ha : ∀ i ∈ S, floorWeight k ≤ x i) (hb : ∀ i ∈ Sᶜ, x i ≤ ceilingWeight k)
    (v : V) :
    (links G S v : ℝ) * (weight G S x v + weight G Sᶜ x v) ≤
      (links G S v : ℝ) * (∑ i ∈ S, x i) - floorWeight k * loss k (links G S v) +
      (links G Sᶜ v : ℝ) * (k * ceilingWeight k) := by
  have h : (links G S v : ℝ) ≤ k := by exact_mod_cast ((links_le G S v).trans hs.le)
  have h1 := mul_le_mul_of_nonneg_left (weight_ceiling G hb v) (Nat.cast_nonneg (links G S v))
  have h2 := mul_le_mul_of_nonneg_right h
    (show 0 ≤ (links G Sᶜ v : ℝ) * ceilingWeight k by unfold ceilingWeight; positivity)
  linarith [missing_cost G hs ha v]

theorem cost_sum {S : Finset V} (hc : G.IsClique (S : Set V)) (hs : S.card = k)
    (hk : 1 ≤ k) {x : V → ℝ} {t : ℝ} (he : ∀ i, act G x i = t*x i)
    (ha : ∀ i ∈ S, floorWeight k ≤ x i) (hb : ∀ i ∈ Sᶜ, x i ≤ ceilingWeight k)
    {e : ℕ} (he1 : e + (∑ i ∈ Sᶜ, links G S i) = k*q+r)
    (he2 : (∑ i ∈ Sᶜ, links G Sᶜ i) = 2*e) :
    floorWeight k * (↑(∑ i ∈ Sᶜ, loss k (links G S i)) + (k-1/2 : ℝ)*e) ≤
      ((r : ℝ) - excess k q t) * ∑ i ∈ S, x i := by
  have h := sum_le_sum (s := Sᶜ) (fun i _ => vertex_cost G hs ha hb i)
  rw [← core_identity G hc hs hk he, sum_add_distrib, sum_sub_distrib,
    ← sum_mul, ← mul_sum, ← sum_mul, ← Nat.cast_sum, ← Nat.cast_sum,
    ← Nat.cast_sum, he2, Nat.cast_mul, Nat.cast_ofNat] at h
  have h1 : (e : ℝ) + ↑(∑ i ∈ Sᶜ, links G S i) = (k:ℝ)*q+r := by exact_mod_cast he1
  have h2 : (k:ℝ) * floorWeight k ≤ ∑ i ∈ S, x i := by
    simpa [hs] using (sum_le_sum ha)
  have h3 := mul_le_mul_of_nonneg_right (floor_edge hk) (Nat.cast_nonneg e)
  have h4 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg e)
  have h5 := congrArg (fun a : ℝ => a * ∑ i ∈ S, x i) h1
  unfold excess
  linarith

theorem rigid_core {S : Finset V} (hc : G.IsClique (S : Set V)) (hs : S.card = k)
    (hr : 1 ≤ r) (hk : r < k) (hm : G.edgeSet.ncard = k.choose 2 + k*q+r)
    {x : V → ℝ} {t : ℝ} (he : ∀ i, act G x i = t*x i)
    (ht : spectralRadius (ExtremalGraph k q r) ≤ t)
    (ha : ∀ i ∈ S, floorWeight k ≤ x i) (hb : ∀ i ∈ Sᶜ, x i ≤ ceilingWeight k)
    (hx : ∀ i, x i ≤ 1) :
    (∑ i ∈ Sᶜ, links G S i) = k*q+r ∧ (∑ i ∈ Sᶜ, links G Sᶜ i) = 0 ∧
      ∀ i ∈ Sᶜ, ∀ j ∈ Sᶜ, 0 < links G S i ∧ links G S i < k →
        0 < links G S j ∧ links G S j < k → i = j := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨e,he1,he2⟩ := edge_budget G hc hs hm
  have h := cost_sum G hc hs hk1 he ha hb he1 he2
  have hs0 : 0 < ∑ i ∈ S, x i := sum_pos
    (fun i hi => (floor_pos k).trans_le (ha i hi)) (card_pos.mp (by omega))
  have hs1 : ∑ i ∈ S, x i ≤ (k : ℝ) := by
    simpa [hs] using (sum_le_sum (s := S) (fun i _ => hx i))
  have hL := integer_gap hk (h.trans_lt (spending_limit hr hk ht hs0 hs1))
  obtain ⟨hz,hu⟩ := pack_rigid hk1 Sᶜ (links G S) (fun i _ => (links_le G S i).trans hs.le)
    hk he1 hL
  subst e
  exact ⟨by simpa using he1, he2, hu⟩

end
end WheelStudy

open OMA.S_arxiv_2609_13666 SimpleGraph Finset
namespace WheelStudy
noncomputable section

theorem match_parts {A B : Type} [Fintype A] [Fintype B]
    (P : A → Prop) (Q : B → Prop) [DecidablePred P] [DecidablePred Q]
    (hc : Fintype.card A = Fintype.card B)
    (hp : Fintype.card {a // P a} = Fintype.card {b // Q b}) :
    ∃ e : A ≃ B, ∀ i, Q (e i) ↔ P i := by
  let e := Fintype.equivOfCardEq hp
  have hn : Fintype.card {a // ¬P a} = Fintype.card {b // ¬Q b} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hc, hp]
  let f := Fintype.equivOfCardEq hn
  refine ⟨(Equiv.sumCompl P).symm.trans ((Equiv.sumCongr e f).trans (Equiv.sumCompl Q)), ?_⟩
  intro i
  obtain ⟨a,rfl⟩ := (Equiv.sumCompl P).surjective i
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  cases a with
  | inl a => exact iff_of_true (e a).property a.property
  | inr a => exact iff_of_false (f a).property a.property

variable {V : Type} [Fintype V] [DecidableEq V] {k q r : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]

theorem identify {S : Finset V} (hc : G.IsClique (S : Set V)) (hs : S.card = k)
    (hk : r < k) (ht : (Sᶜ : Finset V).card = q+1)
    (hi : ∀ a ∈ Sᶜ, ∀ b ∈ Sᶜ, ¬G.Adj a b)
    (v : V) (hv : v ∈ Sᶜ) (hd : links G S v = r)
    (hf : ∀ a ∈ Sᶜ, a ≠ v → ∀ i ∈ S, G.Adj a i) :
    Nonempty (G ≃g ExtremalGraph k q r) := by
  have h1 : Fintype.card {i : Fin k // i.val < r} =
      Fintype.card {j : S // G.Adj v j.val} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, Fin.card_filter_val_lt, min_eq_right hk.le]
    change r = (S.attach.filter fun j : S => G.Adj v j.val).card
    rw [filter_attach (G.Adj v), card_map, card_attach]
    exact hd.symm
  obtain ⟨a,ha⟩ := match_parts (fun i : Fin k => i.val < r) (fun j : S => G.Adj v j.val)
    (by simp [hs]) h1
  let z : ↥(Sᶜ : Finset V) := ⟨v,hv⟩
  obtain ⟨b,hb⟩ := match_parts (fun j : Fin q ⊕ Unit => j = Sum.inr ())
    (fun j : ↥(Sᶜ : Finset V) => j = z) (by rw [Fintype.card_coe, ht]; simp) (by simp)
  have hb1 : (b (.inr ())).val = v := congrArg Subtype.val ((hb _).mpr rfl)
  have hb2 (j : Fin q) (i : Fin k) : G.Adj (b (.inl j)).val (a i).val := by
    apply hf _ (b _).property _ _ (a _).property
    exact fun h => Sum.inl_ne_inr ((hb _).mp (Subtype.ext h))
  let g : Blocks k q → V := Sum.elim (fun i => (a i).val) (fun j => (b j).val)
  have hg : Function.Bijective g := by
    constructor
    · rintro (i|i) (j|j) h
      · exact congrArg Sum.inl (a.injective (Subtype.ext h))
      · change (a i).val = (b j).val at h
        exact (mem_compl.mp (b j).property (h ▸ (a i).property : (b j).val ∈ S)).elim
      · change (b i).val = (a j).val at h
        exact (mem_compl.mp (b i).property (h.symm ▸ (a j).property : (b i).val ∈ S)).elim
      · exact congrArg Sum.inr (b.injective (Subtype.ext h))
    · intro i
      by_cases h : i ∈ S
      · obtain ⟨j,hj⟩ := a.surjective ⟨i,h⟩
        exact ⟨.inl j, congrArg Subtype.val hj⟩
      · obtain ⟨j,hj⟩ := b.surjective ⟨i,mem_compl.mpr h⟩
        exact ⟨.inr j, congrArg Subtype.val hj⟩
  have hadj (i j : Blocks k q) : G.Adj (g i) (g j) ↔ (ExtremalGraph k q r).Adj i j := by
    rcases i with i|i <;> rcases j with j|j
    · simp only [ExtremalGraph, fromRel_adj, ne_eq, Sum.inl.injEq, or_self, and_true]
      exact ⟨fun h e => h.ne (by rw [e]), fun h => hc (a i).property (a j).property
        (fun e => h (a.injective (Subtype.ext e)))⟩
    · rcases j with j|⟨⟩
      · exact iff_of_true (hb2 j i).symm (by simp [ExtremalGraph])
      · change G.Adj (a i).val (b (.inr ())).val ↔ _
        rw [hb1, adj_comm, ha]
        simp [ExtremalGraph]
    · rcases i with i|⟨⟩
      · exact iff_of_true (hb2 i j) (by simp [ExtremalGraph])
      · change G.Adj (b (.inr ())).val (a j).val ↔ _
        rw [hb1, ha]
        simp [ExtremalGraph]
    · exact iff_of_false (hi _ (b i).property _ (b j).property) (by simp [ExtremalGraph])
  let e : ExtremalGraph k q r ≃g G :=
    { toEquiv := Equiv.ofBijective g hg
      map_rel_iff' := hadj _ _ }
  exact ⟨e.symm⟩

end
end WheelStudy

namespace WheelStudy
variable {V : Type} [Fintype V] [DecidableEq V] {k q r : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]

theorem structure_iso {S : Finset V} (hc : G.IsClique (S : Set V)) (hs : S.card = k)
    (hr : 1 ≤ r) (hk : r < k)
    (h1 : (∑ i ∈ Sᶜ, links G S i) = k*q+r) (h2 : (∑ i ∈ Sᶜ, links G Sᶜ i) = 0)
    (hu : ∀ i ∈ Sᶜ, ∀ j ∈ Sᶜ, 0 < links G S i ∧ links G S i < k →
        0 < links G S j ∧ links G S j < k → i = j)
    {x : V → ℝ} {t : ℝ} (he : ∀ i, act G x i = t*x i)
    (ht : 0 < t) (hx : ∀ i, 0 < x i) : Nonempty (G ≃g ExtremalGraph k q r) := by
  have hz (i : V) (hi : i ∈ Sᶜ) : ((Sᶜ : Finset V).filter (G.Adj i)) = ∅ := by
    apply card_eq_zero.mp
    exact Nat.eq_zero_of_le_zero ((single_le_sum (f := links G Sᶜ)
      (fun _ _ => Nat.zero_le _) hi).trans h2.le)
  have hp (i : V) (hi : i ∈ Sᶜ) : 0 < links G S i := by
    by_contra! h
    have h0 : S.filter (G.Adj i) = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    have h3 := he i
    rw [weights_partition G S, weight, weight, ← sum_filter, ← sum_filter, h0, hz i hi,
      sum_empty, zero_add] at h3
    exact (mul_pos ht (hx i)).ne h3
  have hl (i : V) : links G S i ≤ k := (links_le G S i).trans hs.le
  have hv : ∃ v ∈ Sᶜ, links G S v < k := by
    by_contra! h
    have h3 : (∑ i ∈ Sᶜ, links G S i) = ∑ _i ∈ Sᶜ, k :=
      sum_congr rfl fun i hi => le_antisymm (hl i) (h i hi)
    rw [h1, sum_const, smul_eq_mul, mul_comm _ k] at h3
    have h4 := congrArg (· % k) h3
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk, Nat.mul_mod_right] at h4
    omega
  obtain ⟨v,hv,hv'⟩ := hv
  have hfull (i : V) (hi : i ∈ Sᶜ) (hne : i ≠ v) : links G S i = k :=
    (hl i).eq_or_lt.resolve_right fun h => hne (hu i hi v hv ⟨hp i hi,h⟩ ⟨hp v hv,hv'⟩)
  have h3 : k*q+r = k * ((Sᶜ : Finset V).card - 1) + links G S v := by
    rw [← h1, ← sum_erase_add _ _ hv]
    have h4 : (∑ i ∈ (Sᶜ : Finset V).erase v, links G S i) = ∑ _i ∈ (Sᶜ : Finset V).erase v, k :=
      sum_congr rfl fun i hi => hfull i (mem_erase.mp hi).2 (mem_erase.mp hi).1
    rw [h4, sum_const, smul_eq_mul, card_erase_of_mem hv, mul_comm]
  have h4 := congrArg (· % k) h3
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hv'] at h4
  have h5 : q = (Sᶜ : Finset V).card - 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) (by omega)
  apply identify G hc hs hk (by have := card_pos.mpr ⟨v,hv⟩; omega) _ v hv h4.symm
  · intro a ha hne i hi
    have h6 : S.filter (G.Adj a) = S :=
      eq_of_subset_of_card_le (filter_subset _ _) (hs.trans (hfull a ha hne).symm).le
    exact (mem_filter.mp (h6.symm ▸ hi : i ∈ S.filter (G.Adj a))).2
  · intro a ha b hb hab
    have h6 := mem_filter.mpr ⟨hb,hab⟩
    rw [hz a ha] at h6
    exact notMem_empty _ h6

end WheelStudy

open OMA.S_arxiv_2609_13666 SimpleGraph Finset
namespace WheelStudy
variable {V : Type} {k n : ℕ} {G : SimpleGraph V}

theorem spoke (i : Fin (2*k)) : (Wheel k).Adj (.inl ()) (.inr i) :=
  ⟨by simp, Or.inl trivial⟩

theorem rim {i j : Fin (2*k)} (h : (cycleGraph (2*k)).Adj i j) :
    (Wheel k).Adj (.inr i) (.inr j) :=
  ⟨fun he => h.ne (Sum.inr.inj he), Or.inl h⟩

theorem wheel_cover (hk : 0 < k) (S : Finset V) (hs : S.card ≤ k)
    (hc : ∀ a b, G.Adj a b → a ∈ S ∨ b ∈ S) :
    ¬ ∃ e : (Unit ⊕ Fin (2 * k)) ↪ V, ∀ u v, (Wheel k).Adj u v → G.Adj (e u) (e v) := by
  classical
  rintro ⟨e,he⟩
  by_cases h : e (.inl ()) ∈ S
  · have pair (i : Fin k) : ∃ j : Fin (2*k),
        (j.val = 2*i.val ∨ j.val = 2*i.val+1) ∧ e (.inr j) ∈ S := by
      let a : Fin (2*k) := ⟨2*i.val, by omega⟩
      let b : Fin (2*k) := ⟨2*i.val+1, by omega⟩
      have hab : (cycleGraph (2*k)).Adj a b := by
        apply cycleGraph_adj'.mpr
        right
        rw [Fin.sub_val_of_le (show a ≤ b from Nat.le_succ _)]
        exact Nat.add_sub_cancel_left _ _
      rcases hc _ _ (he _ _ (rim hab)) with ha | hb
      · exact ⟨a, Or.inl rfl, ha⟩
      · exact ⟨b, Or.inr rfl, hb⟩
    choose j hj hj' using pair
    have bound : (univ : Finset (Fin k)).card ≤ (S.erase (e (.inl ()))).card := by
      apply card_le_card_of_injOn (fun i => e (.inr (j i)))
      · intro i _
        exact mem_erase.mpr ⟨(fun heq => by cases e.injective heq), hj' i⟩
      · intro i _ l _ hil
        have h1 := Sum.inr.inj (e.injective hil)
        have h2 := hj i
        have h3 := hj l
        omega
    rw [card_fin, card_erase_of_mem h] at bound
    omega
  · have bound : (univ : Finset (Fin (2*k))).card ≤ S.card := by
      apply card_le_card_of_injOn (fun i => e (.inr i))
      · exact fun i _ => (hc _ _ (he _ _ (spoke i))).resolve_left h
      · exact fun _ _ _ _ heq => Sum.inr.inj (e.injective heq)
    rw [card_fin] at bound
    omega

theorem extremal_no_wheel (hk : 0 < k) (q r : ℕ) :
    ¬ ∃ e : (Unit ⊕ Fin (2*k)) ↪ (Fin k ⊕ (Fin q ⊕ Unit)),
      ∀ u v, (Wheel k).Adj u v → (ExtremalGraph k q r).Adj (e u) (e v) := by
  classical
  apply wheel_cover hk (univ.image Sum.inl)
  · exact card_image_le.trans (card_fin k).le
  · rintro (a|a) (b|b) hab <;> simp_all [ExtremalGraph]

theorem parity_step {i j : Fin (2*k)} (h : (i - j).val = 1) :
    i.val % 2 ≠ j.val % 2 := by
  rw [Fin.val_sub] at h
  by_cases hij : i.val < j.val
  · rw [Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem no_biclique {H : SimpleGraph (Fin n)} (hf : IsWheelFree k H)
    (u : Fin n) (a b : Fin k ↪ Fin n)
    (ha : ∀ i, H.Adj u (a i)) (hb : ∀ i, H.Adj u (b i))
    (hab : ∀ i j, H.Adj (a i) (b j)) : False := by
  let idx (i : Fin (2*k)) : Fin k := ⟨i.val / 2, by omega⟩
  let f (i : Fin (2*k)) := if i.val % 2 = 0 then a (idx i) else b (idx i)
  have hf1 (i) : H.Adj u (f i) := by unfold f; split <;> [apply ha; apply hb]
  have hf2 {i j} (hp : i.val % 2 ≠ j.val % 2) : H.Adj (f i) (f j) := by
    unfold f
    split <;> split
    · omega
    · apply hab
    · exact (hab _ _).symm
    · omega
  have hi : Function.Injective f := by
    intro i j h
    by_cases hp : i.val % 2 = j.val % 2
    · have hi' : idx i = idx j := by
        unfold f at h
        rw [hp] at h
        split at h
        · exact a.injective h
        · exact b.injective h
      have hv := congrArg Fin.val hi'
      change i.val / 2 = j.val / 2 at hv
      omega
    · exact ((hf2 hp).ne h).elim
  let g : Unit ⊕ Fin (2*k) → Fin n := Sum.elim (fun _ => u) f
  have hgi : Function.Injective g := by
    rintro (⟨⟩|i) (⟨⟩|j) h
    · rfl
    · exact ((hf1 j).ne h).elim
    · exact ((hf1 i).ne h.symm).elim
    · exact congrArg Sum.inr (hi h)
  apply hf
  refine ⟨⟨g,hgi⟩, ?_⟩
  rintro (⟨⟩|i) (⟨⟩|j) h
  · exact (h.ne rfl).elim
  · exact hf1 j
  · exact (hf1 i).symm
  · apply hf2
    have h' : (cycleGraph (2*k)).Adj i j := h.2.elim id (fun hh => Adj.symm hh)
    rcases cycleGraph_adj'.mp h' with h1 | h1
    · exact parity_step h1
    · exact (parity_step h1).symm

end WheelStudy

open OMA.S_arxiv_2609_13666 SimpleGraph Finset
namespace WheelStudy

def Localized {V : Type} [Fintype V] [DecidableEq V] (k : ℕ) (G : SimpleGraph V)
    (x : V → ℝ) : Prop :=
  ∃ S : Finset V, G.IsClique (S : Set V) ∧ S.card = k ∧
    (∀ i ∈ S, floorWeight k ≤ x i) ∧ (∀ i ∈ Sᶜ, x i ≤ ceilingWeight k)

theorem localized_iso {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k q r : ℕ} (hr : 1 ≤ r) (hk : r < k) (hm : G.edgeSet.ncard = k.choose 2 + k*q+r)
    {x : V → ℝ} (he : ∀ i, act G x i = spectralRadius G * x i)
    (ht : spectralRadius (ExtremalGraph k q r) ≤ spectralRadius G)
    (hx : ∀ i, 0 < x i) (hx' : ∀ i, x i ≤ 1) (hl : Localized k G x) :
    Nonempty (G ≃g ExtremalGraph k q r) := by
  classical
  obtain ⟨S,hc,hs,ha,hb⟩ := hl
  obtain ⟨h1,h2,hu⟩ := rigid_core G hc hs hr hk hm he ht ha hb hx'
  exact structure_iso G hc hs hr hk h1 h2 hu he ((ext_pos hr hk q).trans_le ht) hx

def Stability : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ m₀ : ℕ, ∀ q r : ℕ, 1 ≤ r → r < k →
    m₀ ≤ k.choose 2 + k*q+r → ∀ n (G : SimpleGraph (Fin n)), G.Connected →
    G.edgeSet.ncard = k.choose 2 + k*q+r → IsWheelFree k G →
    spectralRadius (ExtremalGraph k q r) ≤ spectralRadius G →
    ∀ (x : Fin n → ℝ) (u : Fin n), x u = 1 → (∀ i, 0 < x i) → (∀ i, x i ≤ 1) →
    (∀ i, act G x i = spectralRadius G * x i) → Localized k G x

theorem reduce_to_stability (h : Stability) : type_of% @OMA.S_arxiv_2609_13666.main := by
  intro k hk
  obtain ⟨m₀,hs⟩ := h k hk
  refine ⟨m₀, ?_⟩
  intro q r hr hrk m hlarge n G hg hm hf
  have hi (ht : spectralRadius (ExtremalGraph k q r) ≤ spectralRadius G) :
      Nonempty (G ≃g ExtremalGraph k q r) := by
    obtain ⟨x,u,hu,hx,hx',he⟩ := normalized hg
    exact localized_iso hr hrk hm he ht hx hx'
      (hs q r hr hrk hlarge n G hg hm hf ht x u hu hx hx' he)
  have heq : Nonempty (G ≃g ExtremalGraph k q r) →
      spectralRadius G = spectralRadius (ExtremalGraph k q r) :=
    fun ⟨e⟩ => iso_radius hg e
  refine ⟨?_, fun he => hi he.ge, heq⟩
  exact le_of_not_gt fun ht => ht.ne (heq (hi ht.le)).symm

end WheelStudy

open OMA.S_arxiv_2609_13666 SimpleGraph Finset
namespace WheelStudy
noncomputable section
variable {k n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {H S : Finset (Fin n)} {x : Fin n → ℝ} {u : Fin n}

omit [DecidableRel G.Adj] in
theorem common_cap (hf : IsWheelFree k G) (hu : ∀ i ∈ S, G.Adj u i)
    (hs : k ≤ S.card) (hv : ∀ i ∈ H, G.Adj u i)
    (ha : ∀ i ∈ S, ∀ j ∈ H, G.Adj i j) : H.card < k := by
  by_contra! he
  obtain ⟨A,ha',hA⟩ := exists_subset_card_eq hs
  obtain ⟨B,hb',hB⟩ := exists_subset_card_eq he
  let a := (equivFinOfCardEq hA).symm.toEmbedding.trans (Function.Embedding.subtype _)
  let b := (equivFinOfCardEq hB).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have ma (i) : a i ∈ S := ha' ((equivFinOfCardEq hA).symm i).property
  have mb (i) : b i ∈ H := hb' ((equivFinOfCardEq hB).symm i).property
  exact no_biclique hf u a b (fun i => hu _ (ma i)) (fun i => hv _ (mb i))
    (fun i j => ha _ (ma i) _ (mb j))

theorem exception_count (hf : IsWheelFree k G) (hu : ∀ i ∈ S, G.Adj u i)
    (hv : ∀ i ∈ H, G.Adj u i) :
    (H.filter fun j => k ≤ links G S j).card ≤ 2^S.card*k := by
  classical
  let sets := S.powerset.filter fun A => k ≤ A.card
  let C := fun A : Finset (Fin n) => H.filter fun j => ∀ i ∈ A, G.Adj i j
  have h : (H.filter fun j => k ≤ links G S j) ⊆ sets.biUnion C := by
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact mem_biUnion.mpr ⟨S.filter (G.Adj j),
      mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),hj'⟩,
      mem_filter.mpr ⟨hj,fun _ hi => (mem_filter.mp hi).2.symm⟩⟩
  refine (card_le_card h).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _ ∈ sets, k := by
      apply sum_le_sum
      intro A hA
      obtain ⟨h1,h2⟩ := mem_filter.mp hA
      exact (common_cap (S := A) (H := C A) hf (fun i hi => hu i (mem_powerset.mp h1 hi)) h2
        (fun i hi => hv i (mem_filter.mp hi).1)
        (fun i hi _ hj => (mem_filter.mp hj).2 i hi)).le
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul, ← card_powerset]
      exact Nat.mul_le_mul_right _ (card_filter_le _ _)

theorem charge_cap (hf : IsWheelFree k G) (hk : 1 ≤ k)
    (hu : ∀ i ∈ S, G.Adj u i) (hv : ∀ i ∈ H, G.Adj u i)
    (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i ≤ 1) :
    ∑ i ∈ S, weight G H x i ≤
      ((k:ℝ)-1)*(∑ j ∈ H, x j) + ↑(2^S.card*k*S.card) := by
  have h := exception_count hf hu hv
  rw [weights_swap]
  calc
    _ ≤ ∑ j ∈ H, (((k:ℝ)-1)*x j + if k ≤ links G S j then (S.card:ℝ) else 0) := by
      apply sum_le_sum
      intro j _
      split
      · have h1 : (links G S j : ℝ) ≤ S.card := by exact_mod_cast links_le G S j
        have h2 : (1:ℝ) ≤ k := by exact_mod_cast hk
        nlinarith [hx j, mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (links G S j)) (hx' j)]
      · rw [add_zero]
        apply mul_le_mul_of_nonneg_right _ (hx j)
        rw [le_sub_iff_add_le]
        exact_mod_cast (show links G S j + 1 ≤ k by omega)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul, ← Nat.cast_mul]
      exact add_le_add le_rfl (by exact_mod_cast Nat.mul_le_mul_right S.card h)

theorem common_weight (hf : IsWheelFree k G) (hu : ∀ i ∈ S, G.Adj u i)
    (hs : k ≤ S.card) (hv : ∀ i ∈ H, G.Adj u i)
    (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i ≤ 1) :
    ∑ j ∈ H, x j ≤ (k:ℝ) + ∑ i ∈ S, ((∑ j ∈ H, x j) - weight G H x i) := by
  classical
  let C := H.filter fun j => ∀ i ∈ S, G.Adj i j
  have hc : C.card < k := common_cap hf hu hs (fun j hj => hv j (mem_filter.mp hj).1)
    (fun i hi _ hj => (mem_filter.mp hj).2 i hi)
  have hb : ∑ j ∈ C, x j ≤ (k:ℝ) := by
    have h := sum_le_sum (s := C) fun j _ => hx' j
    simp only [sum_const, nsmul_eq_mul, mul_one] at h
    exact h.trans (by exact_mod_cast hc.le)
  refine le_trans ?_ (add_le_add hb le_rfl)
  unfold C weight
  simp_rw [← sum_sub_distrib]
  rw [sum_filter, sum_comm (s := S), ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have hn (i : Fin n) (_ : i ∈ S) :
      0 ≤ x j - (if G.Adj i j then x j else 0) := by split <;> simp [hx]
  split
  · exact le_add_of_nonneg_right (sum_nonneg hn)
  · rename_i h
    push Not at h
    obtain ⟨i,hi,hij⟩ := h
    simpa [hij] using single_le_sum hn hi

end
end WheelStudy

open OMA.S_arxiv_2609_13666 SimpleGraph Finset
namespace WheelStudy
noncomputable section
variable {k n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {H L : Finset (Fin n)} {x : Fin n → ℝ} {u : Fin n} {t : ℝ}

def toll (H L : Finset (Fin n)) (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  1 - (if i ∈ H ∧ ¬(i ∈ L ∧ j ∈ H) then x j else 0) -
      (if j ∈ H ∧ ¬(j ∈ L ∧ i ∈ H) then x i else 0)

def debit (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H L : Finset (Fin n)) (x : Fin n → ℝ) (i : Fin n) :=
  ∑ j, if G.Adj i j then toll H L x i j else 0

theorem debit_sum (he : ∀ i, act G x i = t*x i) (hu : x u = 1)
    (hH : ∀ i, i ∈ H ↔ G.Adj u i) (L : Finset (Fin n)) :
    ∑ i, debit G H L x i =
      2 * ((∑ i ∈ H ∩ L, weight G H x i) - (t^2-G.edgeSet.ncard)) := by
  let f := fun i j => if i ∈ H ∩ L then (if j ∈ H then x j else 0) else 0
  have hf : arcs G f = ∑ i ∈ H ∩ L, weight G H x i := by
    rw [arcs, ← univ_inter (H ∩ L), ← filter_mem_eq_inter, sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ H ∩ L
    · rw [if_pos hi, weight, ← univ_inter H, ← filter_mem_eq_inter, sum_filter]
      exact sum_congr rfl fun j _ => by simp only [f, hi, if_true]; split_ifs <;> simp
    · simp only [f,hi,if_false,ite_self,sum_const_zero]
  have hid : toll H L x = fun i j => f i j + f j i -
      (step G x u i j + step G x u j i - 1) := by
    funext i j
    simp only [toll, f, step, ← hH, mem_inter]
    by_cases hi : i ∈ H <;> by_cases hj : j ∈ H <;>
      by_cases ha : i ∈ L <;> by_cases hb : j ∈ L <;>
        simp [hi,hj,ha,hb] <;> ring
  change arcs G (toll H L x) = _
  rw [hid, arcs_sub, arcs_add, arcs_swap G f, hf, master G he hu]
  ring

structure Cut (x : Fin n → ℝ) (L : Finset (Fin n)) : Prop where
  lo : ∀ i, 0 ≤ x i
  hi : ∀ i, x i ≤ 1
  mem : ∀ i, i ∈ L ↔ 1/4 ≤ x i

theorem Cut.small (h : Cut x L) {i : Fin n} (hi : i ∉ L) : x i < 1/4 :=
  lt_of_not_ge (mt (h.mem i).mpr hi)

theorem Cut.toll_pos (h : Cut x L) (H : Finset (Fin n)) (i j : Fin n) :
    0 ≤ toll H L x i j := by
  simp only [toll]
  split_ifs <;> first | linarith [h.hi i,h.hi j] | skip
  rename_i ha hb
  linarith [h.small (fun hi => ha.2 ⟨hi,hb.1⟩),h.small (fun hj => hb.2 ⟨hj,ha.1⟩)]

theorem Cut.debit_pos (h : Cut x L) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : Finset (Fin n)) (i : Fin n) : 0 ≤ debit G H L x i :=
  sum_nonneg fun j _ => by split <;> [apply h.toll_pos; exact le_rfl]

theorem Cut.outside (h : Cut x L) (he : ∀ i, act G x i = t*x i)
    (hs : ∑ i ∈ H, x i = t) {i : Fin n} (hi : i ∈ L) (ho : i ∉ H) :
    t - weight G H x i ≤ 5 * debit G H L x i := by
  have h1 : (1-x i) * (t*x i) ≤ debit G H L x i := by
    rw [← he,act_eq,mul_sum]
    apply sum_le_sum
    intro j _
    simp only [toll,ho,and_false,false_and,not_false_eq_true,and_true,if_false,sub_zero]
    split
    · split <;> nlinarith [h.hi i,h.hi j,h.lo i]
    · simp
  have h2 : weight G Hᶜ x i ≤ debit G H L x i := by
    rw [weight, ← univ_inter Hᶜ, ← filter_mem_eq_inter, sum_filter]
    apply sum_le_sum
    intro j _
    by_cases hj : j ∈ H
    · simp only [mem_compl,hj,not_true_eq_false,if_false]
      split <;> [apply h.toll_pos; exact le_rfl]
    · simp [toll,ho,hj]; split <;> simp [h.hi]
  have ht : 0 ≤ t := hs ▸ sum_nonneg fun j _ => h.lo j
  have h3 := mul_le_mul_of_nonneg_left ((h.mem i).mp hi)
    (mul_nonneg (sub_nonneg.mpr (h.hi i)) ht)
  have h4 := weights_partition G H x i
  rw [he] at h4
  linarith

theorem Cut.row (h : Cut x L) {i : Fin n} {f : Fin n → ℝ}
    (hl : ∀ j, j ∉ L → f j ≤ toll H L x i j)
    (hh : ∀ j, j ∈ L → f j ≤ 1) :
    act G f i ≤ debit G H L x i + L.card := by
  have hid : (L.card : ℝ) = ∑ j, if j ∈ L then (1:ℝ) else 0 := by simp
  rw [hid, act_eq, debit, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases hj : j ∈ L
  · rw [if_pos hj]
    split <;> linarith [hh j hj,h.toll_pos H i j]
  · simp only [if_neg hj,add_zero]
    split <;> [exact hl j hj; exact le_rfl]

theorem Cut.row_bound (h : Cut x L) (he : ∀ i, act G x i = t*x i)
    (H : Finset (Fin n)) (i : Fin n) :
    (i ∈ L → t*(1-x i) ≤ 4*(debit G H L x i + L.card) ∧
       t - weight G H x i ≤ 6*(debit G H L x i + L.card)) ∧
    (i ∉ L → t*x i ≤ 2*(debit G H L x i + L.card)) := by
  constructor
  · intro hi
    have h1 : (1-x i)*(t*x i) ≤ debit G H L x i + L.card := by
      rw [← he, ← smul_eq_mul, ← Pi.smul_apply, ← scaleAct]
      apply h.row
      · intro j hj
        simp only [toll, hi, hj, true_and, false_and, not_false_eq_true, and_true,
          Pi.smul_apply,smul_eq_mul]
        split_ifs <;> first | tauto | nlinarith [h.hi i,h.small hj,h.lo i,h.lo j]
      · intro j _
        change (1-x i)*x j ≤ 1
        nlinarith [h.hi j,mul_nonneg (h.lo i) (h.lo j)]
    have h2 : t*(1-x i) ≤ 4*(debit G H L x i + L.card) := by
      have h0 : 0 ≤ t*x i := by
        rw [← he,act_eq]
        exact sum_nonneg fun j _ => by split <;> [exact h.lo _; exact le_rfl]
      have ht : 0 ≤ t := nonneg_of_mul_nonneg_left h0 (by linarith [(h.mem i).mp hi])
      linarith [mul_le_mul_of_nonneg_left ((h.mem i).mp hi)
        (mul_nonneg ht (sub_nonneg.mpr (h.hi i)))]
    refine ⟨h2, ?_⟩
    have h3 : weight G Hᶜ x i / 2 ≤ debit G H L x i + L.card := by
      have hid : weight G Hᶜ x i / 2 = act G (fun j => if j ∈ H then 0 else x j / 2) i := by
        rw [weight, ← univ_inter Hᶜ, ← filter_mem_eq_inter, sum_filter, sum_div,act_eq]
        apply sum_congr rfl
        intro j _
        simp only [mem_compl]
        split_ifs <;> simp
      rw [hid]
      apply h.row
      · intro j hj
        split
        · exact h.toll_pos _ _ _
        · rename_i hj'
          simp [toll,hj']
          split <;> linarith [h.small hj]
      · intro j _
        split <;> linarith [h.hi j]
    linarith [weights_partition G H x i,he i]
  · intro hi
    have h1 : act G ((2:ℝ)⁻¹ • x) i ≤ debit G H L x i + L.card := by
      apply h.row
      · intro j hj
        simp only [toll,hj,hi,false_and,not_false_eq_true,and_true,Pi.smul_apply,smul_eq_mul]
        split_ifs <;> linarith [h.small hi,h.small hj]
      · intro j _
        simp only [Pi.smul_apply,smul_eq_mul]
        linarith [h.hi j]
    rw [scaleAct, Pi.smul_apply, smul_eq_mul, he] at h1
    linarith

end
end WheelStudy

open OMA.S_arxiv_2609_13666 SimpleGraph Finset
namespace WheelStudy
noncomputable section
variable {k n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {H L : Finset (Fin n)} {x : Fin n → ℝ} {t D R : ℝ}

theorem deficit_mono (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {U : Finset (Fin n)} (hs : U ⊆ H) (hx : ∀ i, 0 ≤ x i) (i : Fin n) :
    (∑ j ∈ U, x j) - weight G U x i ≤ (∑ j ∈ H, x j) - weight G H x i := by
  simp only [weight, ← sum_sub_distrib]
  exact sum_le_sum_of_subset_of_nonneg hs fun j _ _ => by split <;> simp [hx]

theorem limited_links (hf : IsWheelFree k G)
    (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i ≤ 1)
    {U : Finset (Fin n)} {v : Fin n}
    (he : ∀ A : Finset (Fin n), A ⊆ U → A.card = k →
      ∑ i ∈ A, ((∑ j ∈ H, x j) - weight G H x i) ≤ D)
    (hv : (k:ℝ) + D < weight G H x v) :
    links G U v < k := by
  by_contra! hc
  obtain ⟨A,hA,hk⟩ := exists_subset_card_eq hc
  have hh := common_weight (H := H.filter (G.Adj v)) hf
    (fun _ hi => (mem_filter.mp (hA hi)).2) hk.ge
    (fun _ hj => (mem_filter.mp hj).2) hx hx'
  rw [weight, ← sum_filter] at hv
  exact hv.not_ge (hh.trans (add_le_add le_rfl ((sum_le_sum fun i _ =>
    deficit_mono G (filter_subset (G.Adj v) H) hx i).trans
      (he A (hA.trans (filter_subset _ _)) hk))))

theorem Cut.global_card (h : Cut x L) (hf : IsWheelFree k G)
    (he : ∀ i, act G x i = t*x i)
    (hs : ∑ j ∈ H, x j = t)
    (hd : ∑ i, debit G H L x i ≤ D)
    (hl : (H ∩ L).card * ((k:ℝ)+5*D) < ∑ i ∈ H ∩ L, weight G H x i) :
    (L.card:ℝ) ≤ (H ∩ L).card + (k:ℝ) + 20*D := by
  let B := L \ H
  have hb (U : Finset (Fin n)) (hU : U ⊆ B) :
      ∑ i ∈ U, ((∑ j ∈ H, x j) - weight G H x i) ≤ 5*D := by
    rw [hs]
    calc
      _ ≤ ∑ i ∈ U, 5 * debit G H L x i := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hi,hj⟩ := mem_sdiff.mp (hU hi)
        exact h.outside he hs hi hj
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
          (subset_univ U) (fun i _ _ => h.debit_pos G H i)).trans hd) (by norm_num)
  rw [← nsmul_eq_mul, ← sum_const] at hl
  obtain ⟨v,hv,hv'⟩ := exists_lt_of_sum_lt hl
  have hv1 := limited_links hf h.lo h.hi (fun U hU _ => hb U hU) hv'
  let M := B.filter fun i => ¬ G.Adj v i
  have hv2 : (M.card : ℝ) * (1/4) ≤ 5*D := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum ?_) (hb M (filter_subset _ _))
    intro i hi
    have hn := (mem_filter.mp hi).2
    have h1 := deficit_mono G (singleton_subset_iff.mpr (mem_inter.mp hv).1) h.lo i
    have hn' : ¬ G.Adj i v := mt Adj.symm hn
    simpa [weight,hn'] using (((h.mem v).mp (mem_inter.mp hv).2).trans
      (show x v ≤ (∑ j ∈ ({v} : Finset (Fin n)), x j) - weight G {v} x i by
        simp [weight,hn'])).trans h1
  have h1 : (links G B v:ℝ) < k := by exact_mod_cast hv1
  have h2 : (links G B v:ℝ) + M.card = B.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := B) (G.Adj v)
  have h3 : (B.card:ℝ) + (H ∩ L).card = L.card := by
    rw [inter_comm]
    exact_mod_cast card_sdiff_add_card_inter L H
  linarith

theorem Cut.concentrated (h : Cut x L) (hf : IsWheelFree k G)
    (he : ∀ i, act G x i = t*x i)
    (hs : ∑ j ∈ H, x j = t)
    (hd : ∑ i, debit G H L x i ≤ D)
    (hR : 6*(D+L.card) ≤ R)
    (ht : 0 < t) (ht1 : (k:ℝ) + (k+1:ℝ)*R < t)
    (ht2 : 4*((k:ℝ)^2+1)*R < t) (ht3 : 8*(k:ℝ)*R < t) (hk : 3 ≤ k) :
    (∀ i ∈ L, links G L i < k) ∧ (∀ i ∈ L, floorWeight k ≤ x i) ∧
    (∀ i ∈ Lᶜ, x i ≤ ceilingWeight k) := by
  have h1 (i) : debit G H L x i ≤ D :=
    (single_le_sum (fun j _ => h.debit_pos G H j) (mem_univ i)).trans hd
  have h2 (i) (hi : i ∈ L) : t - weight G H x i ≤ R := by
    linarith [((h.row_bound he H i).1 hi).2,h1 i]
  refine ⟨?_,?_,?_⟩
  · intro v hv
    apply limited_links (H := H) (D := k*R) hf h.lo h.hi
    · intro A ha hA
      rw [hs,← hA,← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun i hi => h2 i (ha hi)
    · linarith [h2 v hv]
  · intro v hv
    have h3 : t*(1-x v) ≤ R := by
      linarith [((h.row_bound he H v).1 hv).1,h1 v,h.debit_pos G H v,
        Nat.cast_nonneg (α := ℝ) L.card]
    rw [floorWeight,sub_le_comm,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ ht
    linarith [mul_le_mul_of_nonneg_right h3 (show 0 ≤ 4*((k:ℝ)^2+1) by positivity)]
  · intro v hv
    have h3 : t*x v ≤ R := by
      linarith [(h.row_bound he H v).2 (mem_compl.mp hv),h1 v,h.debit_pos G H v,
        Nat.cast_nonneg (α := ℝ) L.card]
    have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    rw [ceilingWeight,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ ht
    linarith [mul_le_mul_of_nonneg_right h3 hk'.le]

end
end WheelStudy

open OMA.S_arxiv_2609_13666 SimpleGraph Finset
namespace WheelStudy
noncomputable section
variable {k n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {L : Finset (Fin n)} {x : Fin n → ℝ} {t : ℝ}

theorem block_total (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S U : Finset (Fin n)) (x : Fin n → ℝ) :
    ∑ i ∈ U, act G x i =
      (∑ i ∈ S, links G U i * x i) + ∑ i ∈ Sᶜ, links G U i * x i := by
  simp_rw [weights_partition G S x]
  rw [sum_add_distrib, weights_swap, weights_swap]

theorem block_edges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    (∑ i ∈ S, (links G S i:ℝ)) + 2*(∑ i ∈ Sᶜ, (links G S i:ℝ)) +
      (∑ i ∈ Sᶜ, (links G Sᶜ i:ℝ)) = 2*G.edgeSet.ncard := by
  have h := arcs_one G
  have he : arcs G (fun _ _ => 1) = ∑ i, act G (fun _ => 1) i := by
    simp only [arcs, act_eq]
  rw [he, ← sum_add_sum_compl S,block_total G S S,block_total G S Sᶜ] at h
  have hs := weights_swap G S Sᶜ (fun _ => 1)
  simp only [mul_one, weight, sum_boole] at hs
  change (∑ i ∈ S, (links G Sᶜ i : ℝ)) = _ at hs
  simp only [mul_one,hs] at h
  linarith

theorem Cut.out_term (h : Cut x L) (hk : 3 ≤ k)
    (hb : ∀ i ∈ Lᶜ, x i ≤ ceilingWeight k) (i : Fin n) :
    (links G L i : ℝ) * act G x i ≤
    (links G L i : ℝ) * (∑ j ∈ L, x j) +
      (links G Lᶜ i : ℝ) * ((∑ j ∈ L, x j)/2) := by
  have h1 : weight G L x i ≤ ∑ j ∈ L, x j :=
    sum_le_sum fun j _ => by split <;> [exact le_rfl; apply h.lo]
  have h2 : (links G L i:ℝ) * ceilingWeight k ≤ (∑ j ∈ L, x j)/2 := by
    have hm : (L.card:ℝ) * (1/4) ≤ ∑ j ∈ L, x j := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun j hj => (h.mem j).mp hj
    have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
    have h3 : ceilingWeight k ≤ 1/8 := by
      rw [ceilingWeight, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h4 : (links G L i:ℝ) ≤ L.card := by exact_mod_cast links_le G L i
    linarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (links G L i))]
  rw [weights_partition G L, mul_add]
  apply add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
  refine (mul_le_mul_of_nonneg_left (weight_ceiling G hb i) (Nat.cast_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

theorem Cut.core_bound (h : Cut x L) (hk : 3 ≤ k)
    (hb : ∀ i ∈ Lᶜ, x i ≤ ceilingWeight k)
    (he : ∀ i, act G x i = t*x i) :
    t * (∑ i ∈ L, (((k:ℝ)-1-links G L i) * x i)) +
    (∑ i ∈ L, (links G L i:ℝ)) * ((∑ j ∈ L, x j)/2) ≤
    (G.edgeSet.ncard - (t^2 - (k-1:ℝ)*t)) * ∑ j ∈ L, x j := by
  have h1 := block_total G L L x
  simp_rw [he] at h1
  rw [← mul_sum] at h1
  have h2 := sum_le_sum (s := Lᶜ) fun i _ => h.out_term (G := G) hk hb i
  have h3 : (∑ i ∈ Lᶜ, (links G L i:ℝ) * act G x i) =
      t * ∑ i ∈ Lᶜ, (links G L i:ℝ)*x i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [he,mul_left_comm]
  rw [h3,sum_add_distrib,← sum_mul,← sum_mul] at h2
  simp_rw [sub_mul, sum_sub_distrib, ← mul_sum]
  have h4 := congrArg (fun a : ℝ => a * (∑ j ∈ L, x j)) (block_edges G L)
  linarith [congrArg (fun a : ℝ => t*a) h1]

theorem regular_clique (hL : L.Nonempty) (hk : 3 ≤ k)
    (hd : ∀ i ∈ L, links G L i = k-1) (hc : L.card ≤ k) :
    G.IsClique (L : Set (Fin n)) ∧ L.card = k := by
  have h (i) (hi : i ∈ L) : L.filter (G.Adj i) ⊆ L.erase i :=
    fun j hj => mem_erase.mpr ⟨(mem_filter.mp hj).2.ne.symm,(mem_filter.mp hj).1⟩
  have h1 (i) (hi : i ∈ L) : (L.filter (G.Adj i)).card = k-1 := hd i hi
  obtain ⟨v,hv⟩ := hL
  have h2 := card_le_card (h v hv)
  rw [h1 v hv,card_erase_of_mem hv] at h2
  refine ⟨?_,by omega⟩
  intro i hi j hj hij
  have he : L.filter (G.Adj i) = L.erase i := eq_of_subset_of_card_le (h i hi)
    (by rw [card_erase_of_mem hi,h1 i hi]; omega)
  exact (mem_filter.mp (he.symm ▸ mem_erase.mpr ⟨hij.symm,hj⟩ :
    j ∈ L.filter (G.Adj i))).2

theorem small_residue {q r : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) (hrk : r < k)
    (ht : spectralRadius (ExtremalGraph k q r) ≤ t) :
    (↑(k.choose 2+k*q+r):ℝ) - (t^2 - (k-1:ℝ)*t) < (k.choose 2:ℝ) + (k-1:ℝ)/2 := by
  have h3 : (3:ℝ) ≤ k := by exact_mod_cast hk
  have h : (r:ℝ) - (k-1:ℝ)/2 < (r:ℝ)^2 / k := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((k:ℝ)-2*r)]
  linarith [competitor_master hr hrk ht]

theorem Cut.core_exact {q r : ℕ} (h : Cut x L) (hL : L.Nonempty)
    (hk : 3 ≤ k) (hr : 1 ≤ r) (hrk : r < k)
    (ht : spectralRadius (ExtremalGraph k q r) ≤ t)
    (hm : G.edgeSet.ncard = k.choose 2+k*q+r)
    (hl : 4*((k.choose 2:ℝ)+k)*L.card < t)
    (he : ∀ i, act G x i = t*x i)
    (hd : ∀ i ∈ L, links G L i < k)
    (hb : ∀ i ∈ Lᶜ, x i ≤ ceilingWeight k) :
    G.IsClique (L : Set (Fin n)) ∧ L.card = k := by
  have hp := (ext_pos hr hrk q).trans_le ht
  have h3 : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hs : 0 < ∑ i ∈ L, x i := sum_pos (fun i hi => by linarith [(h.mem i).mp hi]) hL
  have hs' : ∑ i ∈ L, x i ≤ (L.card:ℝ) := by
    simpa using (sum_le_sum (s := L) (fun i _ => h.hi i))
  have h1 := h.core_bound hk hb he
  rw [hm] at h1
  have h2 := h1.trans_lt (mul_lt_mul_of_pos_right (small_residue hk hr hrk ht) hs)
  let f := fun i => ((k:ℝ)-1-links G L i) * x i
  have hn (i) (hi : i ∈ L) : 0 ≤ f i := by
    apply mul_nonneg _ (h.lo i)
    have hh : (links G L i:ℝ) + 1 ≤ k := by exact_mod_cast hd i hi
    linarith
  have h4 : 0 ≤ t * ∑ i ∈ L, f i := mul_nonneg hp.le (sum_nonneg hn)
  have hreg (i) (hi : i ∈ L) : links G L i = k-1 := by
    by_contra hc
    have h5 : (links G L i:ℝ) + 2 ≤ k := by
      exact_mod_cast (show links G L i + 2 ≤ k by have := hd i hi; omega)
    have h6 : 1/4 ≤ f i := by
      unfold f
      nlinarith [(h.mem i).mp hi]
    have h7 := mul_le_mul_of_nonneg_left (h6.trans (single_le_sum hn hi)) hp.le
    have h8 : 0 ≤ (∑ j ∈ L, (links G L j:ℝ)) * ((∑ j ∈ L, x j)/2) := by positivity
    have h9 := mul_le_mul_of_nonneg_left hs' (show 0 ≤ (k.choose 2:ℝ)+k by positivity)
    unfold f at h7
    linarith [mul_nonneg (show (0:ℝ) ≤ k+1 by positivity) hs.le]
  apply regular_clique hL hk hreg
  have hi : (∑ i ∈ L, (links G L i:ℝ)) = L.card*((k:ℝ)-1) := by
    rw [← Nat.cast_pred (show 0 < k by omega), ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun i hi => by rw [hreg i hi]
  rw [hi] at h2
  unfold f at h4
  have h5 : (L.card:ℝ)*((k:ℝ)-1) < 2*k.choose 2 + (k:ℝ)-1 := by
    apply lt_of_mul_lt_mul_right _ hs.le
    linarith
  have h6 : 2*(k.choose 2:ℝ) ≤ k*((k:ℝ)-1) := by
    rw [← Nat.cast_pred (show 0 < k by omega)]
    exact_mod_cast (show 2*k.choose 2 ≤ k*(k-1) by
      rw [Nat.choose_two_right]; omega)
  by_contra! hc
  have h7 : (k:ℝ)+1 ≤ L.card := by exact_mod_cast hc
  nlinarith

end
end WheelStudy

open OMA.S_arxiv_2609_13666 SimpleGraph Finset
namespace WheelStudy
noncomputable section
variable {k n N q r : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {H L : Finset (Fin n)} {x : Fin n → ℝ} {u : Fin n} {t : ℝ}

def allowance (k N : ℕ) := 2*(2^N*k*N + k.choose 2 + k)
def population (k N : ℕ) := N+k+20*allowance k N
def errorBound (k N : ℕ) := 6*(allowance k N+population k N)
def cutoff (k N : ℕ) :=
  1+k.choose 2+k+N*(k+5*allowance k N)+(k+1)*errorBound k N+k+
    4*(k^2+1)*errorBound k N+8*k*errorBound k N+4*(k.choose 2+k)*population k N

theorem cutoff_large (ht : (cutoff k N:ℝ) ≤ t) :
    (k.choose 2:ℝ)+k+N*((k:ℝ)+5*allowance k N) < t ∧
    (k:ℝ)+((k:ℝ)+1)*errorBound k N < t ∧
    4*((k:ℝ)^2+1)*errorBound k N < t ∧ 8*(k:ℝ)*errorBound k N < t ∧
    4*((k.choose 2:ℝ)+k)*population k N < t := by
  have hl : k.choose 2+k+N*(k+5*allowance k N) < cutoff k N ∧
      k+(k+1)*errorBound k N < cutoff k N ∧
      4*(k^2+1)*errorBound k N < cutoff k N ∧ 8*k*errorBound k N < cutoff k N ∧
      4*(k.choose 2+k)*population k N < cutoff k N := by unfold cutoff; omega
  obtain ⟨h1,h2,h3,h4,h5⟩ := hl
  refine ⟨lt_of_lt_of_le ?_ ht,lt_of_lt_of_le ?_ ht,lt_of_lt_of_le ?_ ht,
    lt_of_lt_of_le ?_ ht,lt_of_lt_of_le ?_ ht⟩
  · exact_mod_cast h1
  · exact_mod_cast h2
  · exact_mod_cast h3
  · exact_mod_cast h4
  · exact_mod_cast h5

theorem Cut.bounded (h : Cut x L) (hk : 3 ≤ k) (hr : 1 ≤ r) (hrk : r < k)
    (hm : G.edgeSet.ncard = k.choose 2+k*q+r) (hf : IsWheelFree k G)
    (ht : spectralRadius (ExtremalGraph k q r) ≤ t)
    (hu : x u = 1) (he : ∀ i, act G x i = t*x i)
    (hH : ∀ i, i ∈ H ↔ G.Adj u i)
    (hN : (H ∩ L).card ≤ N) (hl : (cutoff k N:ℝ) ≤ t) :
    Localized k G x := by
  have hp := (ext_pos hr hrk q).trans_le ht
  obtain ⟨h0,h1,h2,h3,h4⟩ := cutoff_large hl
  have hs : ∑ j ∈ H, x j = t := by
    have hH' : H = univ.filter (G.Adj u) := by ext j; simp [hH]
    rw [hH',sum_filter,← act_eq,he,hu,mul_one]
  have ha := charge_cap (S := H ∩ L) (H := H) hf (by omega)
    (fun i hi => (hH i).mp (mem_inter.mp hi).1) (fun i hi => (hH i).mp hi) h.lo h.hi
  rw [hs] at ha
  have hb := debit_sum he hu hH L
  rw [hm] at hb
  have hc := competitor_master hr hrk ht
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hr' : (r:ℝ) ≤ k := by exact_mod_cast hrk.le
  have he' : (↑(2^(H ∩ L).card*k*(H ∩ L).card):ℝ) ≤ ↑(2^N*k*N) := by
    exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul_right k
      (Nat.pow_le_pow_right (by decide : 0 < 2) hN)) hN
  have hd : ∑ i, debit G H L x i ≤ (allowance k N:ℝ) := by
    unfold allowance
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_add]
    linarith [show (0:ℝ) ≤ (r:ℝ)^2 / k by positivity]
  have hN' : ((H ∩ L).card:ℝ) ≤ N := by exact_mod_cast hN
  have hL : (L.card:ℝ) ≤ population k N := by
    have h5 : (H ∩ L).card * ((k:ℝ)+5*allowance k N) <
        ∑ i ∈ H ∩ L, weight G H x i := by
      have h6 := sum_nonneg (s := univ) fun i _ => h.debit_pos G H i
      have h7 := mul_le_mul_of_nonneg_right hN'
        (show 0 ≤ (k:ℝ)+5*allowance k N by positivity)
      linarith [show (0:ℝ) ≤ (r:ℝ)^2 / k by positivity,
        mul_le_mul_of_nonneg_right hk' hp.le]
    have h6 := h.global_card hf he hs hd h5
    unfold population
    push_cast
    linarith
  have hR : 6*((allowance k N:ℝ)+L.card) ≤ errorBound k N := by
    unfold errorBound
    push_cast
    linarith
  obtain ⟨hp1,hp2,hp3⟩ := h.concentrated hf he hs hd hR hp h1 h2 h3 hk
  have hm' : 4*((k.choose 2:ℝ)+k)*L.card < t :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hL (by positivity)) h4
  have hne : L.Nonempty := ⟨u,(h.mem u).mpr (by rw [hu]; norm_num)⟩
  obtain ⟨hcl,hcard⟩ := h.core_exact hne hk hr hrk ht hm hm' he hp1 hp3
  exact ⟨L,hcl,hcard,hp2,hp3⟩

theorem radius_threshold (hr : 1 ≤ r) (hrk : r < k)
    (ht : spectralRadius (ExtremalGraph k q r) ≤ t)
    (hl : (cutoff k N)^2+k.choose 2+k ≤ k.choose 2+k*q+r) :
    (cutoff k N:ℝ) ≤ t := by
  have h1 : (cutoff k N)^2 ≤ k*q := by omega
  have h2 : (cutoff k N:ℝ)^2 ≤ k*(q:ℝ) := by exact_mod_cast h1
  have hp := (ext_pos hr hrk q).trans_le ht
  have hk : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have he : 0 < excess k q t := by
    have hc := competitor_lower hr hrk ht
    exact pos_of_mul_pos_right ((sq_nonneg _).trans_lt hc) (by positivity)
  unfold excess at he
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) hp.le]

def BoundedNeighborhood : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ N m₀ : ℕ, ∀ q r : ℕ, 1 ≤ r → r < k →
    m₀ ≤ k.choose 2+k*q+r → ∀ n (G : SimpleGraph (Fin n)), G.Connected →
    G.edgeSet.ncard = k.choose 2+k*q+r → IsWheelFree k G →
    spectralRadius (ExtremalGraph k q r) ≤ spectralRadius G →
    ∀ (x : Fin n → ℝ) (u : Fin n), x u = 1 → (∀ i, 0 < x i) → (∀ i, x i ≤ 1) →
    (∀ i, act G x i = spectralRadius G*x i) →
    ∀ A : Finset (Fin n), (∀ i ∈ A, G.Adj u i ∧ 1/4 ≤ x i) → A.card ≤ N

theorem bounded_stability (h : BoundedNeighborhood) : Stability := by
  classical
  intro k hk
  obtain ⟨N,m₀,hN⟩ := h k hk
  refine ⟨max m₀ ((cutoff k N)^2+k.choose 2+k),?_⟩
  intro q r hr hrk hl n G hg hm hf ht x u hu hx hx' he
  obtain ⟨hm₀,hl'⟩ := max_le_iff.mp hl
  let L := univ.filter fun i => 1/4 ≤ x i
  let H := univ.filter (G.Adj u)
  have hc : Cut x L := ⟨fun i => (hx i).le,hx',by simp [L]⟩
  exact hc.bounded (H := H) hk hr hrk hm hf ht hu he (by simp [H])
    (hN q r hr hrk hm₀ n G hg hm hf ht x u hu hx hx' he (H ∩ L)
      (by simp [H,L])) (radius_threshold hr hrk ht hl')

theorem reduce_to_bounded (h : BoundedNeighborhood) : type_of% @OMA.S_arxiv_2609_13666.main :=
  reduce_to_stability (bounded_stability h)

end
end WheelStudy

open OMA.S_arxiv_2609_13666 SimpleGraph Finset
namespace WheelStudy
noncomputable section
variable {k n N : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {H L S : Finset (Fin n)} {x : Fin n → ℝ} {u : Fin n} {t ε δ : ℝ}

theorem local_sparse (hf : IsWheelFree k G) (hk : 3 ≤ k)
    (hv : ∀ i ∈ H, G.Adj u i) (hs : ∑ i ∈ H, x i = t)
    (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i ≤ 1)
    (hN : (k:ℝ) < ε*N) (ht : ↑(2^N*k*N) < t) :
    (H.filter fun i => ε*t ≤ weight G H x i).card < N := by
  by_contra! hc
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq hc
  have h1 := charge_cap hf (by omega) (fun i hi => hv i (mem_filter.mp (hA hi)).1) hv hx hx'
  rw [hs,ha] at h1
  have h2 : (N:ℝ)*(ε*t) ≤ ∑ i ∈ A, weight G H x i := by
    rw [← ha,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ hi => (mem_filter.mp (hA hi)).2
  have hp : 0 < t := lt_of_le_of_lt (by positivity) ht
  linarith [mul_lt_mul_of_pos_right hN hp]

theorem charge_sparse (hf : IsWheelFree k G) (hk : 3 ≤ k)
    (hv : ∀ i ∈ H, G.Adj u i) (hs : ∑ i ∈ H, x i = t)
    (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i ≤ 1)
    (hN : (k:ℝ) < ε*N) (ht : ↑(2^N*k*N) < t) (he : 0 < ε)
    (hS : S ⊆ H) (hl : (N:ℝ) ≤ ε*S.card) :
    ∑ i ∈ S, weight G H x i ≤ 2*ε*S.card*t := by
  let A := S.filter fun i => ε*t ≤ weight G H x i
  have hp : 0 < t := lt_of_le_of_lt (by positivity) ht
  have ha : A.card < N := lt_of_le_of_lt (card_le_card (filter_subset_filter _ hS))
    (local_sparse hf hk hv hs hx hx' hN ht)
  have h1 : ∑ i ∈ A, weight G H x i ≤ (N:ℝ)*t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show (A.card:ℝ) ≤ N by exact_mod_cast ha.le) hp.le)
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i _
    rw [← hs,weight]
    exact sum_le_sum fun j _ => by split <;> [exact le_rfl; exact hx j]
  have h2 : ∑ i ∈ S \ A, weight G H x i ≤ (S.card:ℝ)*(ε*t) := by
    have hc : ((S \ A).card:ℝ) ≤ S.card := by exact_mod_cast card_le_card sdiff_subset
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨hi,ha'⟩ := mem_sdiff.mp hi
    exact le_of_not_ge fun h => ha' (mem_filter.mpr ⟨hi,h⟩)
  rw [← sum_sdiff (show A ⊆ S from filter_subset _ _)]
  linarith [mul_le_mul_of_nonneg_right hl hp.le]

theorem Cut.bad_debit (h : Cut x L) (he : ∀ i, act G x i = t*x i)
    {i : Fin n} (ho : i ∉ H)
    (hm : weight G H x i < (1-δ)*t) :
    δ*t*x i ≤ 2*debit G H L x i := by
  have h1 : (1-x i)*(t*x i) ≤ debit G H L x i := by
    rw [← he,act_eq,mul_sum]
    apply sum_le_sum
    intro j _
    simp only [toll,ho,and_false,false_and,not_false_eq_true,and_true,if_false,sub_zero]
    split
    · split <;> nlinarith [h.hi i,h.hi j,h.lo i]
    · simp
  have h2 : weight G Hᶜ x i ≤ debit G H L x i := by
    rw [weight, ← univ_inter Hᶜ, ← filter_mem_eq_inter, sum_filter]
    apply sum_le_sum
    intro j _
    by_cases hj : j ∈ H
    · simp only [mem_compl,hj,not_true_eq_false,if_false]
      split <;> [apply h.toll_pos; exact le_rfl]
    · simp [toll,ho,hj]; split <;> simp [h.hi]
  have h3 : weight G Hᶜ x i * x i ≤ debit G H L x i := by
    nlinarith [mul_le_mul_of_nonneg_right h2 (h.lo i),h.debit_pos G H i,h.hi i]
  have h4 := weights_partition G H x i
  rw [he] at h4
  linarith [mul_le_mul_of_nonneg_right hm.le (h.lo i),congrArg (· * x i) h4]

theorem Cut.bad_mass (h : Cut x L) (he : ∀ i, act G x i = t*x i)
    (ht : 0 < t) (hd : 0 < δ)
    (hm : ∑ i, debit G H L x i ≤ δ^2*t^2/2)
    {B : Finset (Fin n)} (hb : ∀ i ∈ Hᶜ, i ∉ B → weight G H x i < (1-δ)*t) :
    ∑ i ∈ Hᶜ \ B, x i ≤ δ*t := by
  apply le_of_mul_le_mul_left _ (mul_pos hd ht)
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ Hᶜ \ B, 2*debit G H L x i := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
      exact h.bad_debit he (mem_compl.mp hi) (hb i hi hi')
    _ ≤ _ := by
      rw [← mul_sum]
      have h1 := (sum_le_sum_of_subset_of_nonneg (subset_univ (Hᶜ \ B))
        (fun i _ _ => h.debit_pos G H i)).trans hm
      linarith

theorem side_lower (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i ≤ 1)
    (he : ∀ i, act G x i = t*x i)
    (ht : 0 < t) (hd : δ ≤ 1/100)
    (hne : S.Nonempty) (hl : ∀ i ∈ S, 1/4 ≤ x i)
    (hc : ∑ i ∈ S, weight G H x i ≤ 1/100*S.card*t)
    {B : Finset (Fin n)} (hb : B ⊆ Hᶜ) (hm : ∑ i ∈ Hᶜ \ B, x i ≤ δ*t) :
    t/8 ≤ B.card := by
  have h1 : ∑ i ∈ S, weight G H x i < ∑ _ ∈ S, t/50 := by
    rw [sum_const,nsmul_eq_mul]
    have hp : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hne
    linarith [mul_pos hp ht]
  obtain ⟨v,hv,hv'⟩ := exists_lt_of_sum_lt h1
  have hw : weight G Hᶜ x v ≤ ∑ i ∈ Hᶜ, x i :=
    sum_le_sum fun j _ => by split <;> [exact le_rfl; exact hx _]
  rw [← sum_sdiff hb] at hw
  have h2 : ∑ i ∈ B, x i ≤ (B.card:ℝ) := by
    simpa using (sum_le_sum (s := B) fun i _ => hx' i)
  linarith [weights_partition G H x v,he v,mul_le_mul_of_nonneg_right hd ht.le,
    mul_le_mul_of_nonneg_left (hl v hv) ht.le]

end
end WheelStudy

open OMA.S_arxiv_2609_13666 SimpleGraph Finset
namespace WheelStudy
noncomputable section
variable {k n N q r : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {H L : Finset (Fin n)} {x : Fin n → ℝ} {u : Fin n} {t δ : ℝ}

structure DenseSide (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n → ℝ) (t δ : ℝ) (H B : Finset (Fin n)) : Prop where
  total : ∑ i ∈ H, x i = t
  outside : B ⊆ Hᶜ
  many : t/8 ≤ B.card
  full : ∀ i ∈ B, (1-δ)*t ≤ weight G H x i
  rest : ∑ i ∈ Hᶜ \ B, x i ≤ δ*t

theorem Cut.dense (h : Cut x L) (hf : IsWheelFree k G) (hk : 3 ≤ k)
    (hu : x u = 1) (he : ∀ i, act G x i = t*x i)
    (hH : ∀ i, i ∈ H ↔ G.Adj u i)
    (hm : (G.edgeSet.ncard:ℝ) ≤ t^2)
    (hd : 0 < δ) (hd' : δ ≤ 1/100)
    (hN : (k:ℝ) < δ^2/100*N) (ht : ↑(2^N*k*N) < t)
    (hl : (N:ℝ) < δ^2/100*(H ∩ L).card) :
    ∃ B, DenseSide G x t δ H B := by
  have hp : 0 < t := lt_of_le_of_lt (by positivity) ht
  have hs : ∑ j ∈ H, x j = t := by
    have hH' : H = univ.filter (G.Adj u) := by ext j; simp [hH]
    rw [hH',sum_filter,← act_eq,he,hu,mul_one]
  have ha := charge_sparse hf hk (fun i hi => (hH i).mp hi) hs h.lo h.hi hN ht
    (by positivity) inter_subset_left hl.le
  have hn (i) (hi : i ∈ H ∩ L) := (h.mem i).mp (mem_inter.mp hi).2
  have hc : ((H ∩ L).card:ℝ) ≤ 4*t := by
    have h1 := (sum_le_sum hn).trans (sum_le_sum_of_subset_of_nonneg inter_subset_left
      (fun i _ _ => h.lo i))
    rw [hs,sum_const,nsmul_eq_mul] at h1
    linarith
  have hD : ∑ i, debit G H L x i ≤ δ^2*t^2/2 := by
    rw [debit_sum he hu hH]
    linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ δ^2*t by positivity),
      show 0 ≤ δ^2*t^2 by positivity]
  let B := Hᶜ.filter fun i => (1-δ)*t ≤ weight G H x i
  have hb : B ⊆ Hᶜ := filter_subset _ _
  have hw := h.bad_mass he hp hd hD (B := B) (fun i hi ho =>
    lt_of_not_ge fun hi' => ho (mem_filter.mpr ⟨hi,hi'⟩))
  have hne : (H ∩ L).Nonempty := by
    by_contra hc'
    rw [not_nonempty_iff_eq_empty.mp hc',card_empty,Nat.cast_zero,mul_zero] at hl
    exact (Nat.cast_nonneg _).not_gt hl
  refine ⟨B,hs,hb,side_lower h.lo h.hi he hp hd' hne hn ?_ hb hw,
    fun i hi => (mem_filter.mp hi).2,hw⟩
  apply ha.trans
  have h1 : 2*(δ^2/100) ≤ 1/100 := by nlinarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) hp.le

def DenseExclusion : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ δ T : ℝ, 0 < δ ∧ δ ≤ 1/100 ∧
    ∀ n (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], IsWheelFree k G →
    ∀ (x : Fin n → ℝ) (t : ℝ), T < t → (∀ i, 0 ≤ x i) → (∀ i, x i ≤ 1) →
    (∀ i, act G x i = t*x i) → (G.edgeSet.ncard:ℝ)+(k-1:ℝ)*t-(k.choose 2:ℝ)-k < t^2 →
    ∀ H B, DenseSide G x t δ H B → False

theorem dense_bounded (h : DenseExclusion) : BoundedNeighborhood := by
  classical
  intro k hk
  obtain ⟨δ,T,hd,hd',hn⟩ := h k hk
  have hp : 0 < δ^2/100 := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt ((k:ℝ)/(δ^2/100))
  obtain ⟨M,hM⟩ := exists_nat_gt ((N:ℝ)/(δ^2/100))
  obtain ⟨R,hR⟩ := exists_nat_gt (max T (max (↑(2^N*k*N):ℝ) ((k.choose 2:ℝ)+k)))
  rw [div_lt_iff₀ hp,mul_comm] at hN hM
  refine ⟨M,R^2+k.choose 2+k,?_⟩
  intro q r hr hrk hl n G _ hm hf ht x u hu hx hx' he A hA
  have ht' := (ext_pos hr hrk q).trans_le ht
  have h1 : (R:ℝ) < spectralRadius G := by
    have h2 : R^2 ≤ k*q := by omega
    have h3 : (R:ℝ)^2 ≤ k*(q:ℝ) := by exact_mod_cast h2
    have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
    have h4 : 0 < excess k q (spectralRadius G) := by
      have h5 := competitor_lower hr hrk ht
      exact pos_of_mul_pos_right ((sq_nonneg _).trans_lt h5) (by positivity)
    unfold excess at h4
    nlinarith [mul_le_mul_of_nonneg_right hk' ht'.le]
  obtain ⟨ht1,hh⟩ := max_lt_iff.mp (hR.trans h1)
  obtain ⟨ht2,ht3⟩ := max_lt_iff.mp hh
  have hm' : (G.edgeSet.ncard:ℝ)+(k-1:ℝ)*spectralRadius G-(k.choose 2:ℝ)-k <
      spectralRadius G ^ 2 := by
    rw [hm]
    linarith [competitor_master hr hrk ht,show (r:ℝ) ≤ k by exact_mod_cast hrk.le,
      show (0:ℝ) ≤ (r:ℝ)^2/k by positivity]
  have hm'' : (G.edgeSet.ncard:ℝ) ≤ spectralRadius G ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right (show (3:ℝ) ≤ k by exact_mod_cast hk) ht'.le]
  let L := univ.filter fun i => 1/4 ≤ x i
  let H := univ.filter (G.Adj u)
  have hc : Cut x L := ⟨fun i => (hx i).le,hx',by simp [L]⟩
  by_contra! hlarge
  have hsub : A ⊆ H ∩ L := by simpa [subset_iff,H,L] using hA
  have h2 : (M:ℝ) < (H ∩ L).card := by
    exact_mod_cast hlarge.trans_le (card_le_card hsub)
  obtain ⟨B,hB⟩ := hc.dense (H := H) hf hk hu he (by simp [H]) hm'' hd hd' hN ht2
    (hM.trans (mul_lt_mul_of_pos_left h2 hp))
  exact hn n G hf x _ ht1 hc.lo hx' he hm' H B hB

theorem dense_stability (h : DenseExclusion) : Stability :=
  bounded_stability (dense_bounded h)

theorem reduce_to_dense (h : DenseExclusion) : type_of% @OMA.S_arxiv_2609_13666.main :=
  reduce_to_stability (dense_stability h)

end
end WheelStudy

open OMA.S_arxiv_2609_13666 SimpleGraph Finset
namespace WheelStudy
variable {k n m : ℕ} {G : SimpleGraph (Fin n)}

def place (i : Fin (2*(m+3))) : Fin (m+2) ⊕ Fin (m+4) :=
  if h : i.val < 2 then .inr ⟨i.val,by omega⟩
  else if i.val = 2 then .inl 0
  else if h : i.val < 5 then .inr ⟨i.val-1,by omega⟩
  else if h : i.val % 2 = 1 then .inl ⟨(i.val-3)/2,by omega⟩
  else .inr ⟨i.val/2+1,by omega⟩

theorem place_inj : Function.Injective (place (m := m)) := by
  intro i j hij
  apply Fin.ext
  unfold place at hij
  split_ifs at hij <;> simp only [Sum.inl.injEq,Sum.inr.injEq,
    Fin.ext_iff,Fin.val_zero] at hij <;> omega

theorem rim_step {i j : Fin (2*k)} (h : (i-j).val = 1) :
    i.val = j.val+1 ∨ (i.val = 0 ∧ j.val+1 = 2*k) := by
  rw [Fin.val_sub] at h
  by_cases hij : i.val < j.val
  · rw [Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem place_adj {a : Fin (m+2) → Fin n} {b : Fin (m+4) → Fin n}
    (hab : ∀ i j, G.Adj (a i) (b j))
    (h1 : G.Adj (b 0) (b (Fin.succ 0)))
    (h2 : G.Adj (b (Fin.succ (Fin.succ 0))) (b (Fin.succ (Fin.succ (Fin.succ 0)))))
    {i j : Fin (2*(m+3))} (h : (i-j).val = 1) :
    G.Adj (Sum.elim a b (place i)) (Sum.elim a b (place j)) := by
  have hh := rim_step h
  unfold place
  split_ifs <;> simp only [Sum.elim_inl,Sum.elim_inr] <;>
    first | omega | apply hab | exact (hab _ _).symm |
      (convert h1.symm using 2 <;> apply Fin.ext <;> simp only [Fin.val_succ,Fin.val_zero] <;> omega) |
      (convert h2.symm using 2 <;> apply Fin.ext <;> simp only [Fin.val_succ,Fin.val_zero] <;> omega)

theorem pair_wheel (hf : IsWheelFree (m+3) G) (u : Fin n)
    (a : Fin (m+2) ↪ Fin n) (b : Fin (m+4) ↪ Fin n)
    (ha : ∀ i, G.Adj u (a i)) (hb : ∀ i, G.Adj u (b i))
    (hab : ∀ i j, G.Adj (a i) (b j))
    (h1 : G.Adj (b 0) (b (Fin.succ 0)))
    (h2 : G.Adj (b (Fin.succ (Fin.succ 0))) (b (Fin.succ (Fin.succ (Fin.succ 0))))) :
    False := by
  let f := Sum.elim a b
  have hinj : Function.Injective f := by
    rintro (i|i) (j|j) hij
    · exact congrArg Sum.inl (a.injective hij)
    · exact ((hab i j).ne hij).elim
    · exact ((hab j i).ne hij.symm).elim
    · exact congrArg Sum.inr (b.injective hij)
  have hall (i) : G.Adj u (f i) := by cases i <;> [apply ha; apply hb]
  let g : Unit ⊕ Fin (2*(m+3)) → Fin n := Sum.elim (fun _ => u) (f ∘ place)
  have hg : Function.Injective g := by
    rintro (⟨⟩|i) (⟨⟩|j) h
    · rfl
    · exact ((hall (place j)).ne h).elim
    · exact ((hall (place i)).ne h.symm).elim
    · exact congrArg Sum.inr (place_inj (hinj h))
  apply hf
  refine ⟨⟨g,hg⟩, ?_⟩
  rintro (⟨⟩|i) (⟨⟩|j) h
  · exact (h.ne rfl).elim
  · exact hall _
  · exact (hall _).symm
  · have h' : (cycleGraph (2*(m+3))).Adj i j := h.2.elim id (fun hh => Adj.symm hh)
    rcases cycleGraph_adj'.mp h' with h3 | h3
    · exact place_adj hab h1 h2 h3
    · exact (place_adj hab h1 h2 h3).symm

theorem pair_forbidden (hk : 3 ≤ k) (hf : IsWheelFree k G)
    {A B : Finset (Fin n)} {u : Fin n}
    (ha : ∀ i ∈ A, G.Adj u i) (hb : ∀ i ∈ B, G.Adj u i)
    (hab : ∀ i ∈ A, ∀ j ∈ B, G.Adj i j)
    (hc : k-1 ≤ A.card) (hd : k+1 ≤ B.card)
    {v w y z : Fin n} (hv : v ∈ B) (hw : w ∈ B) (hy : y ∈ B \ {v,w}) (hz : z ∈ B \ {v,w})
    (h1 : G.Adj v w) (h2 : G.Adj y z) : False := by
  obtain ⟨m,rfl⟩ : ∃ m, k = m+3 := ⟨k-3,by omega⟩
  obtain ⟨C,hC,hc'⟩ := exists_subset_card_eq (show m+2 ≤ A.card by omega)
  let a := (equivFinOfCardEq hc').symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hma (i) : a i ∈ A := hC ((equivFinOfCardEq hc').symm i).property
  let E : Finset (Fin n) := {v,w,y,z}
  have he : E.card ≤ 4 := by
    have he1 := card_insert_le v ({w,y,z} : Finset (Fin n))
    have he2 := card_insert_le w ({y,z} : Finset (Fin n))
    have he3 := card_insert_le y ({z} : Finset (Fin n))
    unfold E
    rw [card_singleton] at he3
    omega
  have he' : m ≤ (B \ E).card := by
    have := card_le_card_sdiff_add_card (s := B) (t := E)
    omega
  obtain ⟨D,hD,hD'⟩ := exists_subset_card_eq he'
  let b := (equivFinOfCardEq hD').symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hmb (i) : b i ∈ B \ E := hD ((equivFinOfCardEq hD').symm i).property
  let f : Fin (m+4) → Fin n := Fin.cons v (Fin.cons w (Fin.cons y (Fin.cons z b)))
  have hmf (i) : f i ∈ B := by
    revert i
    simp only [f,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
    exact ⟨hv,hw,(mem_sdiff.mp hy).1,(mem_sdiff.mp hz).1,fun i => (mem_sdiff.mp (hmb i)).1⟩
  have hi : Function.Injective f := by
    simp only [f,Fin.cons_injective_iff,Fin.range_cons,Set.mem_insert_iff,
      Set.mem_range,not_or,not_exists]
    simp only [E,mem_sdiff,mem_insert,mem_singleton,not_or] at hmb hy hz
    exact ⟨⟨h1.ne,Ne.symm hy.2.1,Ne.symm hz.2.1,fun i => (hmb i).2.1⟩,
      ⟨Ne.symm hy.2.2,Ne.symm hz.2.2,fun i => (hmb i).2.2.1⟩,
      ⟨h2.ne,fun i => (hmb i).2.2.2.1⟩,fun i => (hmb i).2.2.2.2,b.injective⟩
  exact pair_wheel hf u a ⟨f,hi⟩ (fun i => ha _ (hma i)) (fun i => hb _ (hmf i))
    (fun i j => hab _ (hma i) _ (hmf j)) h1 h2

end WheelStudy

open OMA.S_arxiv_2609_13666 SimpleGraph Finset
namespace WheelStudy
noncomputable section

structure Scale (k : ℕ) (t s : ℝ) : Prop where
  large : 3 ≤ k
  pos : 0 < t
  tiny : 0 < s
  size : 10^16*(k:ℝ)^2*s ≤ 1
  floor : (k:ℝ) ≤ s^2*t

variable {k n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {H B : Finset (Fin n)} {x : Fin n → ℝ} {t s b : ℝ}

theorem Scale.three (h : Scale k t s) : (3:ℝ) ≤ k := by exact_mod_cast h.large

theorem Scale.sk (h : Scale k t s) : (k:ℝ)*s ≤ 1/10^16 := by
  have h1 : (k:ℝ) ≤ (k:ℝ)^2 := by nlinarith [h.three]
  linarith [h.size,mul_le_mul_of_nonneg_right h1 h.tiny.le]

theorem Scale.small (h : Scale k t s) : s ≤ 1/10^16 := by
  linarith [h.sk,mul_le_mul_of_nonneg_right h.three h.tiny.le,h.tiny]

theorem Scale.bounds (h : Scale k t s) :
    s^4 ≤ s^3 ∧ s^3 ≤ s^2 ∧ s^2 ≤ s/10^16 ∧ 0 < s^4 := by
  have h1 : s ≤ 1 := by linarith [h.small]
  have h2 := h.tiny
  refine ⟨pow_le_pow_of_le_one h2.le h1 (by decide),
    pow_le_pow_of_le_one h2.le h1 (by decide),?_,by positivity⟩
  nlinarith [h.small]

theorem Scale.few (h : Scale k t s) : (k:ℝ)+k*s*t < t/256 := by
  have h1 : s^2+(k:ℝ)*s < 1/256 := by linarith [h.bounds.2.2.1,h.small,h.sk]
  linarith [mul_lt_mul_of_pos_right h1 h.pos,h.floor]

theorem Scale.fewer (h : Scale k t s) : (k:ℝ)+k*s^4*t < s*t := by
  have h1 : (k:ℝ)*s^4 ≤ k*s*s := by
    rw [mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_left (h.bounds.1.trans h.bounds.2.1) (by positivity)
  have h2 : s^2+(k:ℝ)*s^4 < s := by
    linarith [mul_le_mul_of_nonneg_right h.sk h.tiny.le,h.bounds.2.2.1,h.tiny]
  linarith [mul_lt_mul_of_pos_right h2 h.pos,h.floor]

structure Frame (k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n → ℝ) (t s b : ℝ) (H B : Finset (Fin n)) : Prop extends
    Scale k t s, DenseSide G x t (s^4) H B where
  free : IsWheelFree k G
  lo : ∀ i, 0 ≤ x i
  hi : ∀ i, x i ≤ 1
  eig : ∀ i, act G x i = t*x i
  beta : (B.card:ℝ) = b*t
  budget : (G.edgeSet.ncard:ℝ) ≤ t^2

def leftGood (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n))
    (x : Fin n → ℝ) (t s : ℝ) := univ.filter fun i => (1-s)*t ≤ weight G H x i

def rightGood (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : Finset (Fin n))
    (t s : ℝ) := univ.filter fun i => (B.card:ℝ)-s*t ≤ links G B i

def leftPart (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n))
    (x : Fin n → ℝ) (t : ℝ) := univ.filter fun i => t/256 ≤ weight G H x i

theorem sum_all_bound (he : ∀ i, act G x i = t*x i) (hx : ∀ i, x i ≤ 1)
    (ht : 0 < t) (hm : (G.edgeSet.ncard:ℝ) ≤ t^2) :
    ∑ i, x i ≤ 2*t := by
  have h : arcs G (fun _ j => x j) ≤ arcs G (fun _ _ => 1) :=
    arcs_mono G fun _ j _ => hx j
  rw [arcs_one] at h
  have h1 : arcs G (fun _ j => x j) = t * ∑ i, x i := by
    simp only [arcs, ← act_eq, he, mul_sum]
  rw [h1] at h
  apply le_of_mul_le_mul_left _ ht
  linarith

theorem weight_sub {U : Finset (Fin n)} (hx : ∀ i, 0 ≤ x i)
    (hU : U ⊆ H) (i : Fin n) : weight G U x i ≤ weight G H x i :=
  sum_le_sum_of_subset_of_nonneg hU fun j _ _ => by split <;> [exact hx _; exact le_rfl]

theorem weight_total (hx : ∀ i, 0 ≤ x i) (H : Finset (Fin n)) (i : Fin n) :
    weight G H x i ≤ ∑ j ∈ H, x j :=
  sum_le_sum fun j _ => by split <;> [exact le_rfl; exact hx _]

theorem weight_act (hx : ∀ i, 0 ≤ x i) (H : Finset (Fin n)) (i : Fin n) :
    weight G H x i ≤ act G x i := by
  rw [act_eq]
  exact weight_sub hx (subset_univ _) _

namespace Frame
variable (F : Frame k G x t s b H B)
include F

theorem base (i) (hi : i ∈ B) : 1-s^4 ≤ x i := by
  apply le_of_mul_le_mul_left _ F.pos
  rw [mul_comm,← F.eig]
  exact (F.full i hi).trans (weight_act F.lo H i)

theorem beta_bounds : 1/8 ≤ b ∧ b ≤ 1+2*s^4 := by
  have h1 : (B.card:ℝ)*(1-s^4) ≤ t := by
    rw [← nsmul_eq_mul,← sum_const]
    have h2 := (sum_le_sum F.base).trans (sum_le_sum_of_subset_of_nonneg F.outside
      (fun i _ _ => F.lo i))
    have h3 := sum_all_bound F.eig F.hi F.pos F.budget
    rw [← sum_add_sum_compl H,F.total] at h3
    linarith
  rw [F.beta] at h1
  have h2 : b*(1-s^4) ≤ 1 := by
    apply le_of_mul_le_mul_right _ F.pos
    linarith
  have hd : s^4 ≤ 1/2 := by linarith [F.bounds.1,F.bounds.2.1,F.bounds.2.2.1,F.small]
  constructor
  · apply le_of_mul_le_mul_right _ F.pos
    linarith [F.many,F.beta]
  · apply le_of_mul_le_mul_right _ (show 0 < 1-s^4 by linarith)
    nlinarith [F.bounds.2.2.2]

theorem outside_upper (i) :
    t*x i ≤ weight G H x i + links G B i + s^4*t := by
  have h1 := weight_ceiling G (U := B) (fun j _ => F.hi j) i
  have h2 := (weight_total (G := G) F.lo (Hᶜ \ B) i).trans F.rest
  have h3 := weights_partition G H x i
  rw [F.eig] at h3
  unfold weight at *
  rw [← sum_sdiff F.outside] at h3
  linarith

theorem left_few {i} (hi : i ∈ leftPart G H x t) :
    links G (leftGood G H x t s) i < k := by
  apply limited_links (H := H) (D := k*s*t) F.free F.lo F.hi
  · intro A ha hA
    rw [F.total,← hA,mul_assoc,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro j hj
    linarith [(mem_filter.mp (ha hj)).2]
  · exact F.few.trans_le (mem_filter.mp hi).2

theorem subset_left : B ⊆ leftGood G H x t s := by
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,le_trans ?_ (F.full i hi)⟩
  apply mul_le_mul_of_nonneg_right _ F.pos.le
  linarith [F.bounds.1,F.bounds.2.1,F.bounds.2.2.1,F.tiny]

theorem right_small {i} (hi : i ∈ rightGood G B t s) : weight G H x i ≤ s*t := by
  by_contra! hc
  have h1 : links G B i < k := by
    apply limited_links (H := H) (D := k*s^4*t) F.free F.lo F.hi _ (F.fewer.trans hc)
    intro A ha hA
    rw [F.total,← hA,mul_assoc,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun j hj => by linarith [F.full j (ha hj)]
  have h2 : (links G B i:ℝ) < k := by exact_mod_cast h1
  linarith [(mem_filter.mp hi).2,F.many,F.fewer,F.pos,
    mul_le_mul_of_nonneg_right F.small F.pos.le,
    show 0 ≤ (k:ℝ)*s^4*t from mul_nonneg (by positivity) F.pos.le]

end Frame
end
end WheelStudy

open OMA.S_arxiv_2609_13666 SimpleGraph Finset
namespace WheelStudy
noncomputable section
variable {k n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {H B U V A : Finset (Fin n)} {x : Fin n → ℝ} {t s b : ℝ}

structure Parts (k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n → ℝ) (t s b : ℝ) (H B U V A : Finset (Fin n)) : Prop extends
    Frame k G x t s b H B where
  left : U = leftGood G H x t s
  right : V = rightGood G B t s
  part : A = leftPart G H x t

theorem weight_min {a : ℝ} (hx : ∀ i ∈ H, a ≤ x i) (i : Fin n) :
    (links G H i:ℝ)*a ≤ weight G H x i := by
  rw [weight,← sum_filter,links,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ hi => hx _ (mem_filter.mp hi).1

theorem links_mono (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : B ⊆ H) (i : Fin n) : links G B i ≤ links G H i :=
  card_le_card (filter_subset_filter _ h)

namespace Parts
variable (P : Parts k G x t s b H B U V A)
include P

theorem BU : B ⊆ U := P.left.symm ▸ P.subset_left

theorem UA : U ⊆ A := by
  rw [P.left,P.part]
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,le_trans ?_ (mem_filter.mp hi).2⟩
  linarith [P.pos,mul_le_mul_of_nonneg_right P.small P.pos.le]

theorem VC : V ⊆ Aᶜ := by
  rw [P.right,P.part]
  intro i hi
  rw [mem_compl]
  intro hc
  linarith [P.right_small hi,(mem_filter.mp hc).2,P.pos,
    mul_le_mul_of_nonneg_right P.small P.pos.le]

theorem left_deg {i} (hi : i ∈ A) : links G U i < k := by
  rw [P.left]
  rw [P.part] at hi
  exact P.left_few hi

theorem left_min (i) (hi : i ∈ U) : 1-s ≤ x i := by
  rw [P.left] at hi
  apply le_of_mul_le_mul_left _ P.pos
  rw [mul_comm,← P.eig]
  exact (mem_filter.mp hi).2.trans (weight_act P.lo H i)

theorem right_min (i) (hi : i ∈ V) : b-2*s ≤ x i := by
  rw [P.right] at hi
  have h1 := (weight_min (G := G) P.base i).trans (weight_act P.lo B i)
  rw [P.eig] at h1
  have h2 : (links G B i:ℝ) ≤ B.card := by exact_mod_cast links_le G B i
  have h3 : s^4*b ≤ s := by
    have hd : 2*s^4 ≤ s := by linarith [P.bounds.1,P.bounds.2.1,P.bounds.2.2.1,P.tiny]
    have hb : b ≤ 2 := by linarith [P.beta_bounds.2,P.small]
    linarith [mul_le_mul_of_nonneg_left hb P.bounds.2.2.2.le]
  apply le_of_mul_le_mul_right _ P.pos
  have h4 := mul_le_mul_of_nonneg_right h2 P.bounds.2.2.2.le
  rw [P.beta] at h4
  linarith [(mem_filter.mp hi).2,P.beta,mul_le_mul_of_nonneg_right h3 P.pos.le]

theorem right_max (i) (hi : i ∈ V) : x i ≤ b+2*s := by
  rw [P.right] at hi
  have h2 : (links G B i:ℝ) ≤ B.card := by exact_mod_cast links_le G B i
  apply le_of_mul_le_mul_right _ P.pos
  have hd : s^4 ≤ s := by linarith [P.bounds.1,P.bounds.2.1,P.bounds.2.2.1,P.tiny]
  linarith [P.outside_upper i,P.right_small hi,P.beta,mul_le_mul_of_nonneg_right hd P.pos.le]

theorem right_deg {i} (hi : i ∈ Aᶜ) (hx : 1/64 ≤ x i) : links G V i < k := by
  rw [P.part,mem_compl] at hi
  have h1 : weight G H x i < t/256 :=
    lt_of_not_ge fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  have h2 : t/256 < (links G B i:ℝ) := by
    have hd : s^4 < 1/256 := by
      linarith [P.bounds.1,P.bounds.2.1,P.bounds.2.2.1,P.small]
    linarith [P.outside_upper i,mul_le_mul_of_nonneg_left hx P.pos.le,
      mul_lt_mul_of_pos_right hd P.pos,P.pos]
  rw [P.right]
  apply limited_links (H := B) (x := fun _ => 1) (D := k*s*t) P.free
    (by simp) (by simp)
  · intro C hc hC
    rw [← hC,mul_assoc,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro j hj
    simp only [weight,sum_boole,sum_const,nsmul_eq_mul,mul_one]
    change (B.card:ℝ) - links G B j ≤ _
    linarith [(mem_filter.mp (hc hj)).2]
  · simpa [weight,links] using P.few.trans h2

theorem missing_mass : ∑ i ∈ H \ V, x i ≤ 2*s^3*t := by
  have h1 : ∑ i ∈ H, ((B.card:ℝ)-links G B i)*x i ≤ (B.card:ℝ)*(s^4*t) := by
    have h2 := sum_le_sum P.full
    rw [weights_swap,sum_const,nsmul_eq_mul] at h2
    simp_rw [sub_mul,sum_sub_distrib,← mul_sum,P.total]
    linarith
  have h2 : s*t*(∑ i ∈ H \ V, x i) ≤ (B.card:ℝ)*(s^4*t) := by
    rw [mul_sum]
    refine le_trans (sum_le_sum ?_) (le_trans (sum_le_sum_of_subset_of_nonneg
      (sdiff_subset (s := H) (t := V)) ?_) h1)
    · intro i hi
      apply mul_le_mul_of_nonneg_right _ (P.lo i)
      have hn := (mem_sdiff.mp hi).2
      rw [P.right] at hn
      have h3 : (links G B i:ℝ) < (B.card:ℝ)-s*t :=
        lt_of_not_ge fun h => hn (mem_filter.mpr ⟨mem_univ _,h⟩)
      linarith
    · intro i _ _
      exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast links_le G B i)) (P.lo i)
  rw [P.beta] at h2
  have hb : b ≤ 2 := by
    linarith [P.beta_bounds.2,P.bounds.1,P.bounds.2.1,P.bounds.2.2.1,P.small]
  apply le_of_mul_le_mul_left _ (mul_pos P.tiny P.pos)
  linarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ s^4*t^2 by positivity)]

theorem exceptions : ∑ i ∈ (U ∪ V)ᶜ, x i ≤ 3*s^2*t := by
  have h1 : ∑ i ∈ (U ∪ V)ᶜ, x i ≤ (∑ i ∈ H \ V, x i) + ∑ i ∈ Hᶜ \ B, x i := by
    rw [← sum_union (show Disjoint (H \ V) (Hᶜ \ B) by
      rw [Finset.disjoint_left]
      intro i hi hj
      exact (mem_compl.mp (mem_sdiff.mp hj).1) (mem_sdiff.mp hi).1)]
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => P.lo i)
    intro i hi
    simp only [mem_compl,mem_union,not_or] at hi
    by_cases h : i ∈ H
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h,hi.2⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_compl.mpr h,fun hB => hi.1 (P.BU hB)⟩)
  linarith [P.missing_mass,P.rest,mul_le_mul_of_nonneg_right P.bounds.2.1 P.pos.le,
    mul_le_mul_of_nonneg_right P.bounds.1 P.pos.le]

end Parts
end
end WheelStudy

open OMA.S_arxiv_2609_13666 SimpleGraph Finset
namespace WheelStudy
noncomputable section
variable {k n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {H B U V A : Finset (Fin n)} {x : Fin n → ℝ} {t s b : ℝ}

def stray (U V : Finset (Fin n)) (x : Fin n → ℝ) :=
  (U ∪ V)ᶜ.filter fun i => 1/64 ≤ x i

namespace Parts
variable (P : Parts k G x t s b H B U V A)
include P

theorem bmax : b ≤ 1+2*s := by
  linarith [P.beta_bounds.2,P.bounds.1,P.bounds.2.1,P.bounds.2.2.1,P.tiny]

theorem wide : (1:ℝ)/16 ≤ b-2*s := by linarith [P.beta_bounds.1,P.small]

theorem UV : Disjoint U V := by
  rw [Finset.disjoint_left]
  exact fun i hi hj => mem_compl.mp (P.VC hj) (P.UA hi)

theorem away {C : Finset (Fin n)} (hc : Disjoint C B) :
    (∑ i ∈ C, x i) ≤ (∑ i ∈ C ∩ H, x i) + s^4*t := by
  rw [← sum_inter_add_sum_sdiff C H]
  apply add_le_add le_rfl
  refine (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => P.lo i)).trans P.rest
  intro i hi
  obtain ⟨hi,hj⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨mem_compl.mpr hj,Finset.disjoint_left.mp hc hi⟩

theorem small_left : ((U \ B).card:ℝ) ≤ 10*s^2*t := by
  have h1 := P.away (show Disjoint (U \ B) B from Finset.disjoint_left.mpr fun _ hi => (mem_sdiff.mp hi).2)
  have h2 : (U \ B) ∩ H ⊆ H \ V := by
    intro i hi
    obtain ⟨hi,hj⟩ := mem_inter.mp hi
    exact mem_sdiff.mpr ⟨hj,Finset.disjoint_left.mp P.UV (mem_sdiff.mp hi).1⟩
  have h3 := (sum_le_sum_of_subset_of_nonneg h2 (fun i _ _ => P.lo i)).trans P.missing_mass
  have h4 : ((U \ B).card:ℝ)*(1/2) ≤ ∑ i ∈ U \ B, x i := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => by linarith [P.left_min i (mem_sdiff.mp hi).1,P.small]
  linarith [mul_le_mul_of_nonneg_right P.bounds.1 P.pos.le,
    mul_le_mul_of_nonneg_right P.bounds.2.1 P.pos.le,mul_nonneg (sq_nonneg s) P.pos.le]

theorem size_left : (U.card:ℝ) ≤ (b+10*s^2)*t := by
  have h : ((U \ B).card:ℝ)+B.card = U.card := by
    exact_mod_cast card_sdiff_add_card_eq_card P.BU
  linarith [P.small_left,P.beta]

theorem size_right : b*V.card ≤ (1+50*s)*t := by
  have h1 := P.away (P.UV.symm.mono_right P.BU)
  have h2 := sum_le_sum_of_subset_of_nonneg (inter_subset_right (s₁ := V) (s₂ := H))
    (fun i _ _ => P.lo i)
  have h3 := sum_le_sum P.right_min
  rw [sum_const,nsmul_eq_mul] at h3
  have h4 : (V.card:ℝ) ≤ 20*t := by
    have hd : s^4 ≤ 1/4 := by linarith [P.bounds.1,P.bounds.2.1,P.bounds.2.2.1,P.small]
    linarith [P.total,mul_le_mul_of_nonneg_right P.wide (Nat.cast_nonneg V.card),
      mul_le_mul_of_nonneg_right hd P.pos.le]
  have hd : s^4 ≤ s := by linarith [P.bounds.1,P.bounds.2.1,P.bounds.2.2.1,P.tiny]
  linarith [P.total,mul_le_mul_of_nonneg_right h4 P.tiny.le,
    mul_le_mul_of_nonneg_right hd P.pos.le,mul_pos P.tiny P.pos]

theorem size_stray : ((stray U V x).card:ℝ) ≤ 500*s^2*t := by
  have h1 : ((stray U V x).card:ℝ)*(1/64) ≤ 3*s^2*t := by
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans (sum_le_sum ?_) (le_trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => P.lo i)) P.exceptions)
    exact fun i hi => (mem_filter.mp hi).2
  linarith [mul_nonneg (sq_nonneg s) P.pos.le]

theorem moment {c : ℝ} (hc : ∑ i ∈ A, x i ^ 2 = c*t) :
    b-3*s ≤ c ∧ 1/10 ≤ c ∧ c ≤ 2 := by
  have h1 : (B.card:ℝ)*(1-2*s^4) ≤ c*t := by
    rw [← hc,← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (P.BU.trans P.UA)
      (fun i _ _ => sq_nonneg (x i)))
    intro i hi
    nlinarith [P.base i hi,sq_nonneg (1-x i)]
  rw [P.beta] at h1
  have hb : b ≤ 2 := by linarith [P.bmax,P.small]
  have h2 : b-3*s ≤ c := by
    have h3 : b*(1-2*s^4) ≤ c := by
      apply le_of_mul_le_mul_right _ P.pos
      linarith
    linarith [P.bounds.1,P.bounds.2.1,P.bounds.2.2.1,P.tiny,
      mul_le_mul_of_nonneg_right hb P.bounds.2.2.2.le]
  refine ⟨h2,by linarith [P.beta_bounds.1,P.small],?_⟩
  apply le_of_mul_le_mul_right _ P.pos
  rw [← hc]
  exact (sum_le_sum (s := A) (fun i _ => show x i ^ 2 ≤ x i by nlinarith [P.lo i,P.hi i])).trans
    ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => P.lo i)).trans
      (sum_all_bound P.eig P.hi P.pos P.budget))

end Parts
end
end WheelStudy

open OMA.S_arxiv_2609_13666 SimpleGraph Finset
namespace WheelStudy
noncomputable section
variable {k n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {H B U V A : Finset (Fin n)} {x : Fin n → ℝ} {t s b : ℝ}

variable {c z : ℝ} {E : Finset (Fin n)}

def boxSum (f : Fin n → Fin n → ℝ) (A B : Finset (Fin n)) :=
  ∑ i ∈ A, ∑ j ∈ B, f i j

def score (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n → ℝ) (c : ℝ)
    (i j : Fin n) := if G.Adj i j then 2*c*x i*x j-c^2 else 0

def gap (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n → ℝ) (c : ℝ)
    (i j : Fin n) := x i ^ 2*x j ^ 2 - score G x c i j

theorem score_symm (i j : Fin n) : score G x c i j = score G x c j i := by
  simp only [score,adj_comm (v := i)]
  split <;> ring

theorem gap_symm (i j : Fin n) : gap G x c i j = gap G x c j i := by
  rw [gap,gap,score_symm,mul_comm]

theorem gap_pos (i j : Fin n) : 0 ≤ gap G x c i j := by
  unfold gap score
  split
  · nlinarith [sq_nonneg (x i*x j-c)]
  · rw [sub_zero]; positivity

theorem box_swap {f : Fin n → Fin n → ℝ} (h : ∀ i j, f i j = f j i)
    (A B : Finset (Fin n)) : boxSum f A B = boxSum f B A := by
  rw [boxSum,boxSum,sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => h _ _

theorem energy (he : ∀ i, act G x i = t*x i)
    (hc : ∑ i ∈ A, x i ^ 2 = c*t) :
    2*c^2*(t^2-G.edgeSet.ncard) + boxSum (gap G x c) A Aᶜ + boxSum (gap G x c) Aᶜ A =
    boxSum (score G x c) A A + boxSum (score G x c) Aᶜ Aᶜ := by
  have h1 : boxSum (score G x c) univ univ =
      2*c*t*(∑ i, x i^2)-c^2*arcs G (fun _ _ => 1) := by
    rw [boxSum,arcs,mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    have h2 : 2*c*t*x i^2 = 2*c*x i*act G x i := by rw [he]; ring
    rw [h2,act_eq,mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    unfold score
    split <;> ring
  have h2 : boxSum (gap G x c) A Aᶜ =
      c*t*(∑ j ∈ Aᶜ, x j^2) - boxSum (score G x c) A Aᶜ := by
    rw [← hc,boxSum,boxSum,sum_mul,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [mul_sum,← sum_sub_distrib]; rfl
  rw [arcs_one,← sum_add_sum_compl A (fun i => x i^2),hc] at h1
  have h3 (f : Fin n → Fin n → ℝ) : boxSum f univ univ =
      boxSum f A A + boxSum f A Aᶜ + (boxSum f Aᶜ A + boxSum f Aᶜ Aᶜ) := by
    unfold boxSum
    rw [← sum_add_sum_compl A,← sum_add_distrib,← sum_add_distrib]
    simp only [sum_add_sum_compl]
  rw [h3,box_swap score_symm Aᶜ A] at h1
  rw [box_swap gap_symm Aᶜ A,h2]
  linarith

theorem score_limit (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i ≤ 1)
    (i j : Fin n) : score G x c i j ≤ if G.Adj i j then (1:ℝ) else 0 := by
  by_cases hij : G.Adj i j
  · rw [if_pos hij]
    have h : x i^2*x j^2 ≤ 1 := mul_le_one₀
      (by nlinarith [hx i,hx' i]) (by positivity) (by nlinarith [hx j,hx' j])
    exact (sub_nonneg.mp (gap_pos (G := G) (x := x) (c := c) i j)).trans h
  · simp [score,hij]

theorem score_light (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i ≤ 1)
    (hc : 1/10 ≤ c) {i : Fin n} (hi : x i < 1/64) (j : Fin n) :
    score G x c i j ≤ 0 := by
  unfold score
  split
  · have h : 2*x i*x j ≤ c := by nlinarith [hx i,hx' j]
    linarith [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ c)]
  · exact le_rfl

theorem extra_rows (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i ≤ 1)
    (hc : 1/10 ≤ c)
    (hE : ∀ i ∈ A, i ∉ U → 1/64 ≤ x i → i ∈ E)
    (hd : ∀ i ∈ A, 1/64 ≤ x i → links G U i < k)
    {W : Finset (Fin n)} (hw : W ⊆ A) :
    boxSum (score G x c) (A \ U) W ≤ E.card*((k:ℝ)+E.card) := by
  have h1 (i) (hi : i ∈ A \ U) : ∑ j ∈ W, score G x c i j ≤
      if i ∈ E then (k:ℝ)+E.card else 0 := by
    by_cases h : 1/64 ≤ x i
    · rw [if_pos (hE i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2 h)]
      let f := fun j => if G.Adj i j then (1:ℝ) else 0
      have hh : ∑ j ∈ W, score G x c i j ≤ ∑ j ∈ W, (if j ∈ U then f j else 0) +
          ∑ j ∈ W, (if j ∈ E then (1:ℝ) else 0) := by
        rw [← sum_add_distrib]
        apply sum_le_sum
        intro j hj
        by_cases hj' : j ∈ U
        · rw [if_pos hj']
          exact (score_limit hx hx' i j).trans (le_add_of_nonneg_right (by split <;> norm_num))
        · rw [if_neg hj',zero_add]
          by_cases hj'' : 1/64 ≤ x j
          · rw [if_pos (hE j (hw hj) hj' hj'')]
            exact (score_limit hx hx' i j).trans (by split <;> norm_num)
          · rw [score_symm]
            exact (score_light hx hx' hc (lt_of_not_ge hj'') i).trans (by split <;> norm_num)
      refine hh.trans (add_le_add ?_ ?_)
      · rw [← sum_filter]
        have hU : (W.filter fun j => j ∈ U) ⊆ U := fun j hj => (mem_filter.mp hj).2
        refine (sum_le_sum_of_subset_of_nonneg hU (fun j _ _ => by unfold f; split <;> norm_num)).trans ?_
        simp only [f,sum_boole]
        exact_mod_cast (hd i (mem_sdiff.mp hi).1 h).le
      · rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
        exact_mod_cast card_le_card (show (W.filter fun j => j ∈ E) ⊆ E from
          fun _ hj => (mem_filter.mp hj).2)
    · exact (sum_nonpos fun j _ => score_light hx hx' hc (lt_of_not_ge h) j).trans
        (by split <;> positivity)
  refine (sum_le_sum h1).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (show ((A \ U).filter fun j => j ∈ E) ⊆ E from
    fun _ hj => (mem_filter.mp hj).2)

theorem internal_bound (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i ≤ 1)
    (hc : 1/10 ≤ c) (hs : U ⊆ A)
    (hE : ∀ i ∈ A, i ∉ U → 1/64 ≤ x i → i ∈ E)
    (hd : ∀ i ∈ A, 1/64 ≤ x i → links G U i < k)
    (hz : 0 ≤ z) (hmax : ∀ i ∈ U, x i ≤ z) :
    boxSum (score G x c) A A ≤
      max 0 (2*c*z^2-c^2)*(∑ i ∈ U, (links G U i:ℝ)) + 2*E.card*((k:ℝ)+E.card) := by
  have h1 : boxSum (score G x c) U U ≤ max 0 (2*c*z^2-c^2)*(∑ i ∈ U, (links G U i:ℝ)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [links,← sum_boole, mul_sum]
    apply sum_le_sum
    intro j hj
    unfold score
    split
    · rw [mul_one]
      apply le_max_of_le_right
      have h := mul_le_mul (hmax i hi) (hmax j hj) (hx j) hz
      linarith [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ c)]
    · simp
  have h2 := extra_rows hx hx' hc hE hd (Subset.refl A)
  have h3 := extra_rows hx hx' hc hE hd hs
  have h4 (f : Fin n → Fin n → ℝ) (C) :
      boxSum f (A \ U) C + boxSum f U C = boxSum f A C := sum_sdiff hs
  rw [← h4,box_swap score_symm U A,← h4]
  linarith

end
end WheelStudy

open OMA.S_arxiv_2609_13666 SimpleGraph Finset
namespace WheelStudy
noncomputable section
variable {k n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {H B U V A : Finset (Fin n)} {x : Fin n → ℝ} {t s b : ℝ}

variable {c : ℝ}

theorem gap_charge {i : Fin n} (hi : 1/64 ≤ x i) (hB : B ⊆ A)
    (hx : ∀ j ∈ B, 1/16 ≤ x j) (hd : s*t/2 ≤ ((B.filter fun j => ¬G.Adj i j).card:ℝ)) :
    s*t/10^7 ≤ ∑ j ∈ A, gap G x c i j := by
  let C := B.filter fun j => ¬G.Adj i j
  have h1 : (C.card:ℝ)*(1/10^6/2) ≤ ∑ j ∈ A, gap G x c i j := by
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
      ((filter_subset _ _).trans hB) (fun j _ _ => gap_pos i j))
    intro j hj
    obtain ⟨hj,hn⟩ := mem_filter.mp hj
    rw [gap,score,if_neg hn,sub_zero]
    have hu : 1/1024 ≤ x i*x j := by nlinarith [hx j hj]
    nlinarith [sq_nonneg (x i*x j-1/1024)]
  change s*t/2 ≤ (C.card:ℝ) at hd
  linarith [Nat.cast_nonneg (α := ℝ) C.card]

namespace Parts
variable (P : Parts k G x t s b H B U V A)
include P

theorem missing_left {i} (hi : i ∈ stray U V x) :
    s*t/10^7 ≤ ∑ j ∈ Aᶜ, gap G x c i j := by
  obtain ⟨hi,hx⟩ := mem_filter.mp hi
  have hn := (not_or.mp (mt mem_union.mpr (mem_compl.mp hi))).1
  rw [P.left] at hn
  have h1 : weight G H x i < (1-s)*t :=
    lt_of_not_ge fun h => hn (mem_filter.mpr ⟨mem_univ _,h⟩)
  let C := H ∩ V
  apply gap_charge (B := C) hx (inter_subset_right.trans P.VC)
    (fun j hj => P.wide.trans (P.right_min j (mem_inter.mp hj).2))
  have h2 : (∑ j ∈ C, x j) - weight G C x i ≤
      ((C.filter fun j => ¬G.Adj i j).card:ℝ) := by
    have hm := sum_le_sum (s := C.filter fun j => ¬G.Adj i j) fun j _ => P.hi j
    rw [sum_const,nsmul_eq_mul,mul_one] at hm
    rw [weight,← sum_filter,← sum_filter_add_sum_filter_not C (G.Adj i) x]
    linarith
  have h3 : ∑ j ∈ C, x j = t - ∑ j ∈ H \ V, x j := by
    rw [← P.total,eq_sub_iff_add_eq]
    exact sum_inter_add_sum_sdiff _ _ _
  have h4 := weight_sub (G := G) P.lo (show C ⊆ H from inter_subset_left) i
  have h5 : 2*s^3 ≤ s/2 := by linarith [P.bounds.2.1,P.bounds.2.2.1,P.tiny]
  linarith [P.missing_mass,mul_le_mul_of_nonneg_right h5 P.pos.le]

theorem missing_right {i} (hi : i ∈ stray U V x) :
    s*t/10^7 ≤ ∑ j ∈ A, gap G x c i j := by
  obtain ⟨hi,hx⟩ := mem_filter.mp hi
  have hn := (not_or.mp (mt mem_union.mpr (mem_compl.mp hi))).2
  rw [P.right] at hn
  have h1 : (links G B i:ℝ) < (B.card:ℝ)-s*t :=
    lt_of_not_ge fun h => hn (mem_filter.mpr ⟨mem_univ _,h⟩)
  apply gap_charge (B := B) hx (P.BU.trans P.UA)
  · intro j hj
    linarith [P.left_min j (P.BU hj),P.small]
  · have h2 : (links G B i:ℝ)+((B.filter fun j => ¬G.Adj i j).card:ℝ) = B.card := by
      exact_mod_cast card_filter_add_card_filter_not (s := B) (G.Adj i)
    linarith [mul_pos P.tiny P.pos]

theorem cover_extra :
    4*(stray U V x).card*((k:ℝ)+(stray U V x).card) ≤
      boxSum (gap G x c) A Aᶜ + boxSum (gap G x c) Aᶜ A := by
  let E := stray U V x
  have h1 : (E.card:ℝ) * (s*t/10^7) ≤
      boxSum (gap G x c) A Aᶜ + boxSum (gap G x c) Aᶜ A := by
    rw [← nsmul_eq_mul,← sum_const,← sum_inter_add_sum_sdiff E A]
    apply add_le_add
    · exact (sum_le_sum fun _ hi => P.missing_left (mem_inter.mp hi).1).trans
        (sum_le_sum_of_subset_of_nonneg inter_subset_right fun i _ _ =>
          sum_nonneg fun j _ => gap_pos i j)
    · have hsub : E \ A ⊆ Aᶜ := fun _ hi => mem_compl.mpr (mem_sdiff.mp hi).2
      exact (sum_le_sum fun _ hi => P.missing_right (mem_sdiff.mp hi).1).trans
        (sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => sum_nonneg fun j _ => gap_pos i j)
  have h2 : 4*((k:ℝ)+E.card) ≤ s*t/10^7 := by
    unfold E
    linarith [P.size_stray,P.floor,mul_le_mul_of_nonneg_right P.bounds.2.2.1 P.pos.le,
      mul_pos P.tiny P.pos]
  rw [mul_comm (4:ℝ),mul_assoc]
  exact (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans h1

theorem dense_energy (hc : ∑ i ∈ A, x i ^ 2 = c*t) :
    2*c^2*(t^2-G.edgeSet.ncard) ≤
      max 0 (2*c-c^2)*(∑ i ∈ U, (links G U i:ℝ)) +
      max 0 (2*c*(b+2*s)^2-c^2)*(∑ i ∈ V, (links G V i:ℝ)) := by
  have h1 : ∀ i ∈ A, i ∉ U → 1/64 ≤ x i → i ∈ stray U V x := by
    intro i hi hn hx
    exact mem_filter.mpr ⟨mem_compl.mpr (fun hh => (mem_union.mp hh).elim hn
      (fun h => mem_compl.mp (P.VC h) hi)),hx⟩
  have h2 : ∀ i ∈ Aᶜ, i ∉ V → 1/64 ≤ x i → i ∈ stray U V x := by
    intro i hi hn hx
    exact mem_filter.mpr ⟨mem_compl.mpr (fun hh => (mem_union.mp hh).elim
      (fun h => mem_compl.mp hi (P.UA h)) hn),hx⟩
  have hp := (P.moment hc).2.1
  have h3 := internal_bound P.lo P.hi hp P.UA h1 (fun _ hi _ => P.left_deg hi)
    (by norm_num : (0:ℝ) ≤ 1) (fun i _ => P.hi i)
  have h4 := internal_bound P.lo P.hi hp P.VC h2 (fun _ hi hx => P.right_deg hi hx)
    (by linarith [P.wide,P.tiny] : 0 ≤ b+2*s) P.right_max
  rw [one_pow,mul_one] at h3
  linarith [energy P.eig hc,P.cover_extra (c := c)]

end Parts
end
end WheelStudy

open OMA.S_arxiv_2609_13666 SimpleGraph Finset
namespace WheelStudy
noncomputable section
variable {k n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {H B U V A : Finset (Fin n)} {x : Fin n → ℝ} {t s b : ℝ}

theorem cover_count {D : Finset (Fin n)} (hv : ∀ i ∈ V, links G V i < k)
    (h : ∀ i ∈ V, ∀ j ∈ V, G.Adj i j → i ∈ D ∨ j ∈ D) :
    (∑ i ∈ V, (links G V i:ℝ)) ≤ 2*D.card*(k:ℝ) := by
  let f := fun i j => if G.Adj i j then (if i ∈ D then (1:ℝ) else 0) else 0
  have h1 : ∑ i ∈ V, ∑ j ∈ V, f i j ≤ (D.card:ℝ)*k := by
    calc
      _ ≤ ∑ i ∈ V, if i ∈ D then (k:ℝ) else 0 := by
        apply sum_le_sum
        intro i hi
        by_cases hd : i ∈ D
        · simp only [f,hd,if_true,sum_boole]
          exact_mod_cast (hv i hi).le
        · simp [f,hd]
      _ ≤ _ := by
        rw [← sum_filter,sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast card_le_card (show (V.filter fun i => i ∈ D) ⊆ D from
          fun _ hi => (mem_filter.mp hi).2)
  have h2 : ∑ i ∈ V, (links G V i:ℝ) ≤ ∑ i ∈ V, ∑ j ∈ V, (f i j + f j i) := by
    apply sum_le_sum
    intro i hi
    rw [links,← sum_boole]
    apply sum_le_sum
    intro j hj
    by_cases ha : G.Adj i j
    · rcases h i hi j hj ha with hd | hd <;> simp [f,ha,ha.symm,hd] <;> split <;> norm_num
    · simp [f,ha,mt Adj.symm ha]
  simp_rw [sum_add_distrib] at h2
  rw [sum_comm (f := fun i j => f j i)] at h2
  linarith

namespace Parts
variable (P : Parts k G x t s b H B U V A)
include P

theorem degree_V (i) (hi : i ∈ V) : links G V i < k :=
  P.right_deg (P.VC hi) (by linarith [P.wide,P.right_min i hi])

theorem misses (i) (hi : i ∈ U) :
    ((V.filter fun j => ¬G.Adj i j).card:ℝ) ≤ 32*s*t := by
  have h0 : Disjoint V B := P.UV.symm.mono_right P.BU
  let D := V.filter fun j => ¬G.Adj i j
  have h1 := P.away (show Disjoint D B from h0.mono_left (filter_subset _ _))
  have h2 : ∑ j ∈ D ∩ H, x j ≤ ∑ j ∈ H with ¬G.Adj i j, x j := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => P.lo j)
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_inter.mp hj
    exact mem_filter.mpr ⟨hj',(mem_filter.mp hj).2⟩
  have h3 : (D.card:ℝ)*(1/16) ≤ ∑ j ∈ D, x j := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun j hj => P.wide.trans (P.right_min j (mem_filter.mp hj).1)
  rw [P.left] at hi
  have h4 := (mem_filter.mp hi).2
  rw [weight,← sum_filter] at h4
  have h5 : s^4 ≤ s := by linarith [P.bounds.1,P.bounds.2.1,P.bounds.2.2.1,P.tiny]
  change (D.card:ℝ) ≤ _
  linarith [sum_filter_add_sum_filter_not H (G.Adj i) x,P.total,
    mul_le_mul_of_nonneg_right h5 P.pos.le]

theorem saturation {u} (hu : u ∈ U) (hs : k-1 ≤ links G U u) :
    ∑ i ∈ V, (links G V i:ℝ) ≤ 100*(k:ℝ)^2*s*t := by
  let S := U.filter (G.Adj u)
  let R := insert u S
  have hR : R ⊆ U := insert_subset hu (filter_subset _ _)
  have hr : R.card ≤ k := by
    have h1 : S.card < k := P.left_deg (P.UA hu)
    exact (card_insert_le u S).trans h1
  let D := R.biUnion fun i => V.filter fun j => ¬G.Adj i j
  have hd : (D.card:ℝ) ≤ 32*k*s*t := by
    have h1 : (D.card:ℝ) ≤ ∑ i ∈ R, ((V.filter fun j => ¬G.Adj i j).card:ℝ) := by
      exact_mod_cast card_biUnion_le
    have h2 := h1.trans (sum_le_sum fun i hi => P.misses i (hR hi))
    rw [sum_const,nsmul_eq_mul] at h2
    have h3 : (R.card:ℝ) ≤ k := by exact_mod_cast hr
    linarith [mul_le_mul_of_nonneg_right h3 (mul_pos P.tiny P.pos).le]
  let C := V \ D
  have hc (i) (hi : i ∈ R) (j) (hj : j ∈ C) : G.Adj i j := by
    by_contra hn
    exact (mem_sdiff.mp hj).2 (mem_biUnion.mpr
      ⟨i,hi,mem_filter.mpr ⟨(mem_sdiff.mp hj).1,hn⟩⟩)
  have hC : k+1 ≤ C.card := by
    have h1 : t/2 ≤ (V.card:ℝ) := by
      have h2 : ∑ i ∈ H ∩ V, x i ≤ (V.card:ℝ) := by
        have h := sum_le_sum (s := H ∩ V) fun i _ => P.hi i
        rw [sum_const,nsmul_eq_mul,mul_one] at h
        exact h.trans (by exact_mod_cast card_le_card inter_subset_right)
      have h3 : 2*s^3 ≤ 1/2 := by linarith [P.bounds.2.1,P.bounds.2.2.1,P.small]
      linarith [sum_inter_add_sum_sdiff H V x,P.total,P.missing_mass,
        mul_le_mul_of_nonneg_right h3 P.pos.le]
    have h2 : (V.card:ℝ) ≤ C.card+(D.card:ℝ) := by
      exact_mod_cast (card_le_card_sdiff_add_card (s := V) (t := D))
    have h3 : (k:ℝ) < t/256 := by
      linarith [P.few,mul_nonneg (mul_nonneg (Nat.cast_nonneg k) P.tiny.le) P.pos.le]
    have h4 : (k:ℝ)+1 ≤ C.card := by
      linarith [P.three,mul_le_mul_of_nonneg_right P.sk P.pos.le,P.pos]
    exact_mod_cast h4
  have hcov : ∃ J : Finset (Fin n), J.card ≤ 2 ∧
      ∀ i ∈ C, ∀ j ∈ C, G.Adj i j → i ∈ J ∨ j ∈ J := by
    by_cases h : ∃ i ∈ C, ∃ j ∈ C, G.Adj i j
    · obtain ⟨v,hv,w,hw,ha⟩ := h
      refine ⟨{v,w},by simpa using card_insert_le v ({w} : Finset (Fin n)),?_⟩
      intro i hi j hj hij
      by_contra! hn
      exact pair_forbidden (A := S) P.large P.free (fun _ ha => (mem_filter.mp ha).2)
        (hc u (mem_insert_self _ _)) (fun a ha => hc a (mem_insert_of_mem ha))
        hs hC hv hw (mem_sdiff.mpr ⟨hi,hn.1⟩) (mem_sdiff.mpr ⟨hj,hn.2⟩) ha hij
    · exact ⟨∅,by simp,fun i hi j hj hij => (h ⟨i,hi,j,hj,hij⟩).elim⟩
  obtain ⟨J,hJ,hc'⟩ := hcov
  have h1 : ((D ∪ J).card:ℝ) ≤ 32*k*s*t+2 := by
    have h2 : ((D ∪ J).card:ℝ) ≤ (D.card:ℝ)+J.card := by exact_mod_cast card_union_le D J
    linarith [show (J.card:ℝ) ≤ 2 by exact_mod_cast hJ]
  refine (cover_count (D := D ∪ J) P.degree_V ?_).trans ?_
  · intro i hi j hj hij
    by_contra! hn
    simp only [mem_union,not_or] at hn
    exact (hc' i (mem_sdiff.mpr ⟨hi,hn.1.1⟩) j (mem_sdiff.mpr ⟨hj,hn.2.1⟩) hij).elim
      hn.1.2 hn.2.2
  · have h2 : (k:ℝ) ≤ s*t := by
      linarith [P.fewer,mul_nonneg (mul_nonneg (Nat.cast_nonneg k) P.bounds.2.2.2.le) P.pos.le]
    have h3 : 1 ≤ (k:ℝ)*s*t := by
      linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k),P.three,
        sq_nonneg ((k:ℝ)-3)]
    linarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg k),
      mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg k),P.three]

end Parts
end
end WheelStudy

open OMA.S_arxiv_2609_13666 SimpleGraph Finset
namespace WheelStudy
noncomputable section
variable {k n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {H B U V A : Finset (Fin n)} {x : Fin n → ℝ} {t s b : ℝ}

variable {c : ℝ}

theorem left_scalar (hs : 0 < s) (hs' : s ≤ 1/10^16)
    (hb : b-3*s ≤ c) (hc : 1/10 ≤ c) (hc' : c ≤ 2) :
    max 0 (2*c-c^2)*(b+10*s^2) ≤ c^2*(2-b+1000*s) := by
  have hp : 0 ≤ c := by linarith
  rw [max_eq_right (by nlinarith : 0 ≤ 2*c-c^2)]
  have h : (2-c)*(b+10*s^2) ≤ c*(2-b+1000*s) := by
    linarith [mul_le_mul_of_nonneg_right hc hs.le,mul_le_mul_of_nonneg_right hs' hs.le,
      mul_nonneg hp (sq_nonneg s)]
  linarith [mul_le_mul_of_nonneg_left h hp]

theorem right_scalar (hs : 0 < s) (hs' : s ≤ 1/10^16)
    (hb : b-3*s ≤ c) (hc : 1/10 ≤ c) (hl : 1/8 ≤ b) (hu : b ≤ 1+2*s) :
    max 0 (2*c*(b+2*s)^2-c^2)*(1+50*s) ≤ c^2*(b+100000*s)*b := by
  have hp : 0 ≤ c := by linarith
  have hp' : 0 < b := by linarith
  rw [max_mul_of_nonneg _ _ (by positivity),zero_mul]
  refine max_le (by positivity) ?_
  have h1 : (b+2*s)^2 ≤ 4 := by nlinarith [show b+2*s ≤ 2 by linarith]
  have h2 : (b+2*s)^2 ≤ b^2+10*s := by
    linarith [mul_le_mul_of_nonneg_right hu hs.le,mul_le_mul_of_nonneg_right hs' hs.le]
  have h3 : 2*(b+2*s)^2*(1+50*s) ≤ 2*b^2+500*s := by
    linarith [mul_le_mul_of_nonneg_right h1 hs.le]
  have h4 : 2*b^2 ≤ c*(1+b^2)+15*s := by
    have h5 : 1+b^2 ≤ 5 := by nlinarith
    linarith [mul_nonneg hp'.le (sq_nonneg (b-1)),
      mul_le_mul_of_nonneg_right hb (show 0 ≤ 1+b^2 by positivity),
      mul_le_mul_of_nonneg_right h5 hs.le]
  have h6 : 1/80 ≤ c*b := by nlinarith
  have h7 : (2*(b+2*s)^2-c)*(1+50*s) ≤ c*(b+100000*s)*b := by
    linarith [mul_le_mul_of_nonneg_right h6 hs.le,mul_nonneg hp hs.le]
  linarith [mul_le_mul_of_nonneg_left h7 hp]

theorem Scale.slack (h : Scale k t s) (hl : 1/8 ≤ b) (hu : b ≤ 1+2*s) :
    ((k:ℝ)-2)*(2-b+1000*s)+(k-1:ℝ)*(b+100000*s) ≤ 2*(k-1:ℝ)-1/10 ∧
    ((k:ℝ)-1)*(2-b+1000*s)+20000*(k:ℝ)^2*s ≤ 2*(k-1:ℝ)-1/10 := by
  constructor
  · linarith [h.sk,h.tiny]
  · have h1 : (k-1:ℝ)*b ≥ 1/4 := by nlinarith [h.three]
    linarith [h.size,h.sk,h.tiny]

theorem Scale.threshold (h : Scale k t s) : 2*((k.choose 2:ℝ)+k) < t/10 := by
  have h1 : (k.choose 2:ℝ) ≤ (k:ℝ)^2 := by
    exact_mod_cast (show k.choose 2 ≤ k^2 by
      rw [Nat.choose_two_right,sq]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  have h2 : 40*(k:ℝ)*s^2 < 1 := by
    have h3 : 40*(k:ℝ)*s ≤ 1 := by linarith [h.sk]
    linarith [mul_le_mul_of_nonneg_right h3 h.tiny.le,h.small]
  have h4 : 40*(k:ℝ)^2 < t := by
    linarith [mul_le_mul_of_nonneg_left h.floor (Nat.cast_nonneg k),
      mul_lt_mul_of_pos_right h2 h.pos]
  nlinarith [h.three]

namespace Parts
variable (P : Parts k G x t s b H B U V A)
include P

theorem left_estimate (hc : ∑ i ∈ A, x i^2 = c*t) {d : ℝ} (hd : 0 ≤ d)
    (hdeg : ∀ i ∈ U, (links G U i:ℝ) ≤ d) :
    max 0 (2*c-c^2)*(∑ i ∈ U, (links G U i:ℝ)) ≤
      c^2*t*(d*(2-b+1000*s)) := by
  obtain ⟨h1,h2,h3⟩ := P.moment hc
  have h4 := left_scalar P.tiny P.small h1 h2 h3
  have h5 := sum_le_sum hdeg
  rw [sum_const,nsmul_eq_mul] at h5
  have h6 := h5.trans (mul_le_mul_of_nonneg_right P.size_left hd)
  refine (mul_le_mul_of_nonneg_left h6 (le_max_left _ _)).trans ?_
  linarith [mul_le_mul_of_nonneg_right h4 (mul_nonneg P.pos.le hd)]

theorem right_estimate (hc : ∑ i ∈ A, x i^2 = c*t)
    (hdeg : ∀ i ∈ V, links G V i < k) :
    max 0 (2*c*(b+2*s)^2-c^2)*(∑ i ∈ V, (links G V i:ℝ)) ≤
      c^2*t*(((k:ℝ)-1)*(b+100000*s)) := by
  obtain ⟨h1,h2,_⟩ := P.moment hc
  have h4 := right_scalar P.tiny P.small h1 h2 P.beta_bounds.1 P.bmax
  have h5 : ∑ i ∈ V, (links G V i:ℝ) ≤ (V.card:ℝ)*((k:ℝ)-1) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    rw [le_sub_iff_add_le]
    exact_mod_cast hdeg i hi
  have hk : 0 ≤ (k:ℝ)-1 := by linarith [P.three]
  have hb : 0 < b := by linarith [P.beta_bounds.1]
  refine (mul_le_mul_of_nonneg_left h5 (le_max_left _ _)).trans ?_
  apply le_of_mul_le_mul_left _ hb
  have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right P.size_right hk)
    (le_max_left (0:ℝ) (2*c*(b+2*s)^2-c^2))
  linarith [mul_le_mul_of_nonneg_right h4 (mul_nonneg P.pos.le hk)]

theorem sparse_estimate (hc : ∑ i ∈ A, x i^2 = c*t)
    (hd : ∑ i ∈ V, (links G V i:ℝ) ≤ 100*(k:ℝ)^2*s*t) :
    max 0 (2*c*(b+2*s)^2-c^2)*(∑ i ∈ V, (links G V i:ℝ)) ≤
      c^2*t*(20000*(k:ℝ)^2*s) := by
  obtain ⟨_,h2,h3⟩ := P.moment hc
  have h1 : (b+2*s)^2 ≤ 4 := by
    nlinarith [P.beta_bounds.1,P.bmax,P.small,P.tiny,show b+2*s ≤ 2 by linarith [P.bmax,P.small]]
  have h4 : max 0 (2*c*(b+2*s)^2-c^2) ≤ 200*c^2 := by
    apply max_le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ c)]
  refine (mul_le_mul_of_nonneg_left hd (le_max_left _ _)).trans ?_
  have hs := P.tiny
  have ht := P.pos
  linarith [mul_le_mul_of_nonneg_right h4 (show 0 ≤ 100*(k:ℝ)^2*s*t by positivity)]

end Parts
end
end WheelStudy

open OMA.S_arxiv_2609_13666 SimpleGraph Finset
namespace WheelStudy
noncomputable section
variable {k n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {H B U V A : Finset (Fin n)} {x : Fin n → ℝ} {t s b : ℝ}

namespace Parts
variable (P : Parts k G x t s b H B U V A)
include P

theorem strict_bound {c : ℝ} (hc : ∑ i ∈ A, x i^2 = c*t) :
    t^2-G.edgeSet.ncard ≤ ((k-1:ℝ)-1/20)*t := by
  have hp : 0 < c := by linarith [(P.moment hc).2.1]
  have ht := P.pos
  have h1 := P.dense_energy hc
  obtain ⟨h2,h3⟩ := P.slack P.beta_bounds.1 P.bmax
  apply le_of_mul_le_mul_left _ (show 0 < 2*c^2 by positivity)
  by_cases h : ∃ u ∈ U, k-1 ≤ links G U u
  · obtain ⟨u,hu,hs⟩ := h
    have h4 := P.sparse_estimate hc (P.saturation hu hs)
    have h5 := P.left_estimate hc (show 0 ≤ (k:ℝ)-1 by linarith [P.three])
      (fun i hi => by rw [le_sub_iff_add_le]; exact_mod_cast P.left_deg (P.UA hi))
    linarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ c^2*t by positivity)]
  · have h4 := P.right_estimate hc P.degree_V
    have hd (i) (hi : i ∈ U) : (links G U i:ℝ) ≤ (k:ℝ)-2 := by
      have h6 : ¬ k-1 ≤ links G U i := fun he => h ⟨i,hi,he⟩
      rw [le_sub_iff_add_le]
      exact_mod_cast (show links G U i + 2 ≤ k by omega)
    have h5 := P.left_estimate hc (by linarith [P.three]) hd
    linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ c^2*t by positivity)]

theorem excluded (hm : (G.edgeSet.ncard:ℝ)+(k-1:ℝ)*t-(k.choose 2:ℝ)-k < t^2) :
    False := by
  have hc : ∑ i ∈ A, x i^2 = ((∑ i ∈ A, x i^2)/t)*t :=
    (div_mul_cancel₀ _ P.pos.ne').symm
  linarith [P.strict_bound hc,P.threshold]

end Parts

theorem dense_exclusion : DenseExclusion := by
  intro k hk
  have h3 : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hk' : (0:ℝ) < k := by linarith
  let s : ℝ := 1/(10^16*(k:ℝ)^2)
  have hs : 0 < s := by unfold s; positivity
  have hsize : 10^16*(k:ℝ)^2*s ≤ 1 := by
    unfold s
    rw [mul_one_div,div_self (by positivity)]
  have hsmall : s ≤ 1/100 := by
    unfold s
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hd : s^4 ≤ 1/100 :=
    (pow_le_of_le_one hs.le (by linarith) (by decide : (4:ℕ) ≠ 0)).trans hsmall
  refine ⟨s^4,(k:ℝ)/s^2,by positivity,hd,?_⟩
  intro n G _ hf x t ht hx hx' he hm H B hb
  have hp : 0 < t := lt_trans (by positivity) ht
  have hfl : (k:ℝ) ≤ s^2*t := by
    rw [mul_comm]
    exact ((div_lt_iff₀ (by positivity)).mp ht).le
  have sc : Scale k t s := ⟨hk,hp,hs,hsize,hfl⟩
  have hbudget : (G.edgeSet.ncard:ℝ) ≤ t^2 := by
    linarith [sc.threshold,mul_le_mul_of_nonneg_right h3 hp.le]
  have fr : Frame k G x t s (B.card/t) H B :=
    ⟨sc,hb,hf,hx,hx',he,(div_mul_cancel₀ _ hp.ne').symm,hbudget⟩
  have p : Parts k G x t s (B.card/t) H B (leftGood G H x t s)
      (rightGood G B t s) (leftPart G H x t) := ⟨fr,rfl,rfl,rfl⟩
  exact p.excluded hm

theorem stability : Stability := dense_stability dense_exclusion

end
end WheelStudy

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_13666.main :=
  WheelStudy.reduce_to_stability WheelStudy.stability
