import OMAStatements.S_oeis_a064390

namespace A64390
open OMA.S_oeis_a064390 Finset

def APN (K : Type) [Field K] (m : ℕ) : Prop :=
  ∀ a b c d : K, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    a + (b + (c + d)) = 0 → a ^ m + (b ^ m + (c ^ m + d ^ m)) = 0 → False

section
variable {K : Type} [Field K] [CharP K 2] {m : ℕ}

def Distance (K : Type) [Field K] (m : ℕ) : Prop :=
  ∀ s : Finset K, s.Nonempty → (∀ x ∈ s, x ≠ 0) →
    (∑ x ∈ s, x) = 0 → (∑ x ∈ s, x ^ m) = 0 → 5 ≤ s.card

theorem distance_iff (hm : m ≠ 0) : Distance K m ↔ APN K m := by
  classical
  constructor
  · intro h a b c d ab ac ad bc bd cd hs ht
    let s : Finset K := {a,b,c,d}
    have hc : s.card = 4 := card_eq_four.mpr ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩
    have hn : (s.erase 0).Nonempty := by
      by_cases ha : a = 0
      · exact ⟨b, mem_erase.mpr ⟨by exact fun hb => ab (ha.trans hb.symm), by simp [s]⟩⟩
      exact ⟨a, mem_erase.mpr ⟨ha, by simp [s]⟩⟩
    have u := h (s.erase 0) hn (fun _ hx => (mem_erase.mp hx).1)
      (by rw [sum_erase s (f := fun x => x) (a := 0) rfl]
          simpa [s, ab, ac, ad, bc, bd, cd] using hs)
      (by rw [sum_erase s (f := fun x => x ^ m) (zero_pow hm)]
          simpa [s, ab, ac, ad, bc, bd, cd] using ht)
    exact (by decide : ¬ 5 ≤ 4) (hc ▸ u.trans (card_le_card (erase_subset 0 s)))
  · intro h s hn h0 hs ht
    by_contra! hc
    have hpos := card_pos.mpr hn
    have cases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
    rcases cases with h1 | h2 | h3 | h4
    · obtain ⟨a,rfl⟩ := card_eq_one.mp h1
      exact h0 a (by simp) (by simpa using hs)
    · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp h2
      exact ab (CharTwo.add_eq_zero.mp (by simpa [ab] using hs))
    · obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp h3
      exact h a b c 0 ab ac (h0 a (by simp)) bc (h0 b (by simp)) (h0 c (by simp))
        (by simpa [ab,ac,bc] using hs) (by simpa [ab,ac,bc,zero_pow hm] using ht)
    · obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩ := card_eq_four.mp h4
      exact h a b c d ab ac ad bc bd cd (by simpa [ab,ac,ad,bc,bd,cd] using hs)
        (by simpa [ab,ac,ad,bc,bd,cd] using ht)

theorem apn_twice : APN K (2 * m) ↔ APN K m := by
  have e (x : K) : x ^ (2 * m) = frobenius K 2 (x ^ m) := by
    rw [mul_comm, pow_mul, frobenius_def]
  simp only [APN, e, ← map_add, map_eq_zero_iff _ (frobenius K 2).injective]

end

section
variable {K : Type} [Field K] [Algebra (ZMod 2) K] [DecidableEq K] {N : ℕ}

def support (c : Fin N → ZMod 2) := univ.filter (fun i => c i ≠ 0)

theorem moment (c : Fin N → ZMod 2) (f : Fin N → K) (hf : Function.Injective f)
    (g : K → K) :
    (∑ x ∈ (support c).image f, g x) =
    ∑ i, algebraMap (ZMod 2) K (c i) * g (f i) := by
  classical
  rw [sum_image hf.injOn, support, sum_filter]
  apply sum_congr rfl
  intro i _
  have h : ∀ u : ZMod 2, u ≠ 0 → u = 1 := by decide
  by_cases e : c i = 0
  · simp [e]
  · simp [h _ e]

end

section
variable {k m : ℕ}

theorem primitive (hk : k ≠ 0) :
    ∃ w : GaloisField 2 k, IsPrimitiveRoot w (2 ^ k - 1) := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := (GaloisField 2 k)ˣ)
  refine ⟨g, IsPrimitiveRoot.coe_units_iff.mpr ?_⟩
  have h := IsPrimitiveRoot.orderOf g
  rwa [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, GaloisField.card 2 k hk] at h

set_option maxHeartbeats 800000 in
theorem code_iff (hk : k ≠ 0) (hm : m ≠ 0) :
    DoubleErrorCorrecting m k ↔ APN (GaloisField 2 k) m := by
  classical
  rw [← distance_iff hm]
  let K := GaloisField 2 k
  let _ : Fintype K := Fintype.ofFinite K
  have cardK : Fintype.card K = 2 ^ k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 k hk
  have key (w : K) (hw : IsPrimitiveRoot w (2 ^ k - 1)) :
      (∀ c : Fin (2 ^ k - 1) → ZMod 2, c ≠ 0 →
        (∑ i, algebraMap (ZMod 2) K (c i) * w ^ (i : ℕ)) = 0 →
        (∑ i, algebraMap (ZMod 2) K (c i) * w ^ (m * (i : ℕ))) = 0 →
        5 ≤ (support c).card) ↔ Distance K m := by
    let f : Fin (2 ^ k - 1) → K := fun i => w ^ (i : ℕ)
    have fi : Function.Injective f := fun i j e => Fin.ext (hw.pow_inj i.isLt j.isLt e)
    have fn (i) : f i ≠ 0 := pow_ne_zero _ (hw.ne_zero (by
      have h : 1 < 2 ^ k := Nat.one_lt_pow hk (by decide)
      omega))
    have e (c : Fin (2 ^ k - 1) → ZMod 2) :
        (∑ x ∈ (support c).image f, x ^ m) =
          ∑ i, algebraMap (ZMod 2) K (c i) * w ^ (m * (i : ℕ)) := by
      rw [moment c f fi (fun x => x ^ m)]
      simp only [f, ← pow_mul, Nat.mul_comm m]
    constructor
    · intro h s hs hn ha hb
      have all : univ.image f = univ.erase 0 := by
        apply eq_of_subset_of_card_le
        · intro x hx
          obtain ⟨i,_,rfl⟩ := mem_image.mp hx
          exact mem_erase.mpr ⟨fn i,mem_univ _⟩
        rw [card_erase_of_mem (mem_univ _), card_image_of_injective _ fi,
          card_univ, card_univ, Fintype.card_fin, cardK]
      let c : Fin (2 ^ k - 1) → ZMod 2 := fun i => if f i ∈ s then 1 else 0
      have im : (support c).image f = s := by
        ext x
        constructor
        · intro hx
          obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
          simpa [support,c] using hi
        · intro hx
          have hx' : x ∈ univ.image f := all.symm ▸ mem_erase.mpr ⟨hn x hx,mem_univ _⟩
          obtain ⟨i,_,rfl⟩ := mem_image.mp hx'
          exact mem_image.mpr ⟨i, by simp [support,c,hx], rfl⟩
      have cn : c ≠ 0 := by
        intro he
        rw [← im, he] at hs
        simp [support] at hs
      rw [← im] at ha hb ⊢
      rw [moment c f fi (fun x => x)] at ha
      rw [e] at hb
      rw [card_image_of_injective _ fi]
      exact h c cn ha hb
    · intro h c hc ha hb
      have hn : (support c).Nonempty := by
        by_contra he
        apply hc
        funext i
        by_contra hi
        exact he ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩⟩
      rw [← card_image_of_injective (support c) fi]
      apply h _ (hn.image f)
      · intro x hx
        obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        exact fn i
      · rw [moment c f fi (fun x => x)]
        exact ha
      · rwa [e]
  constructor
  · rintro ⟨w,hw,h⟩
    exact (key w hw).mp h
  · intro h
    obtain ⟨w,hw⟩ := primitive hk
    exact ⟨w,hw,(key w hw).mpr h⟩

end
end A64390

namespace A64390
open OMA.S_oeis_a064390

theorem exceptional_iff {m : ℕ} (hm : m ≠ 0) :
    Exceptional m ↔ ∀ N, ∃ k > N, APN (GaloisField 2 k) m := by
  rw [Exceptional, Set.infinite_iff_exists_gt]
  constructor
  · intro h N
    obtain ⟨k,hk,hn⟩ := h N
    exact ⟨k,hn,(code_iff (by omega) hm).mp hk⟩
  · intro h N
    obtain ⟨k,hn,hk⟩ := h N
    exact ⟨k,(code_iff (by omega) hm).mpr hk,hn⟩

theorem exceptional_shift {m : ℕ} (hm : m ≠ 0) (i : ℕ) :
    Exceptional (2 ^ i * m) ↔ Exceptional m := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc, ← ih, exceptional_iff (by positivity),
      exceptional_iff (by positivity)]
    simp only [apn_twice]

theorem odd_reduction {m : ℕ} (hm : 0 < m) (hp : ¬ ∃ j : ℕ, m = 2 ^ j) :
    ∃ i t : ℕ, m = 2 ^ i * t ∧ Odd t ∧ 3 ≤ t ∧ (Exceptional m ↔ Exceptional t) := by
  obtain ⟨i,t,ht,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  have h : t ≠ 1 := by
    intro e
    exact hp ⟨i,by rw [e,mul_one]⟩
  have u : 3 ≤ t := by obtain ⟨v,hv⟩ := ht; omega
  exact ⟨i,t,rfl,ht,u,exceptional_shift (by omega) i⟩

end A64390

namespace A64390
open OMA.S_oeis_a064390

section
variable {K : Type} [Field K] [CharP K 2]

def BinaryFixed (F : K →+* K) : Prop := ∀ x, F x = x → x = 0 ∨ x = 1

omit [CharP K 2] in
theorem independent {F : K →+* K} (hf : BinaryFixed F) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hne : x ≠ y) : x * F y ≠ y * F x := by
  intro e
  have h : F (x / y) = x / y := by
    rw [map_div₀, div_eq_div_iff (show F y ≠ 0 by simpa using F.injective.ne hy) hy, mul_comm]
    exact e.symm
  rcases hf _ h with h | h
  · exact div_ne_zero hx hy h
  exact hne ((div_eq_one_iff_eq hy).mp h)

theorem gold {n : ℕ} (hf : BinaryFixed (iterateFrobenius K 2 n)) :
    APN K (2 ^ n + 1) := by
  let F := iterateFrobenius K 2 n
  intro a b c d ab ac _ bc _ _ hs ht
  apply independent hf (mt CharTwo.add_eq_zero.mp ab) (mt CharTwo.add_eq_zero.mp ac)
    (fun h => bc (add_left_cancel h))
  rw [← add_assoc, ← add_assoc, CharTwo.add_eq_zero] at hs
  subst d
  have e (x : K) : x ^ (2 ^ n + 1) = F x * x := pow_succ _ _
  simp only [e, map_add] at ht
  rw [← CharTwo.add_eq_zero, map_add, map_add]
  dsimp [F] at ht
  convert ht using 1
  ring_nf
  simp [CharTwo.two_eq_zero]

omit [CharP K 2] in
theorem span_two {S : K →+* K} (hf : BinaryFixed S) {x y z u v : K}
    (hx : x ≠ 0) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (h : x = u * y + v * z)
    (h' : S x = u * S y + v * S z)
    (h'' : S (S x) = u * S (S y) + v * S (S z)) : x = y + z := by
  by_cases hy : y = 0
  · subst y
    simp only [map_zero, mul_zero, zero_add] at h h'
    apply False.elim (independent hf hx (Ne.symm yz) xz ?_)
    rw [h',h]
    ring
  by_cases hz : z = 0
  · subst z
    simp only [map_zero, mul_zero, add_zero] at h h'
    apply False.elim (independent hf hx hy xy ?_)
    rw [h',h]
    ring
  have h₁ := congrArg S h
  have h₂ := congrArg S h'
  simp only [h',map_add,map_mul] at h₁
  simp only [h'',map_add,map_mul] at h₂
  have det := sub_ne_zero.mpr (independent hf (by simpa using S.injective.ne hy)
    (by simpa using S.injective.ne hz) (S.injective.ne yz))
  have hu : S u = u := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (S u - u) * (S y * S (S z) - S z * S (S y)) = 0 by
      linear_combination S z * h₂ - S (S z) * h₁)).resolve_right det
  have hv : S v = v := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (S v - v) * (S y * S (S z) - S z * S (S y)) = 0 by
      linear_combination S (S y) * h₁ - S y * h₂)).resolve_right det
  rcases hf _ hu with rfl | rfl <;> rcases hf _ hv with rfl | rfl <;>
    simp_all only [zero_mul, one_mul, zero_add, add_zero, ne_eq]

def quad (F : K →+* K) (a b c d : K) : Prop :=
  F a * a + (F b * b + (F c * c + F d * d)) = 0

omit [CharP K 2] in
set_option maxHeartbeats 600000 in
theorem eliminate {F : K →+* K} (hf : BinaryFixed (F.comp F)) {a b c d : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (cd : c ≠ d)
    (h : quad F a b c d) (g : quad (F.comp (F.comp F)) a b c d) : a = c + d := by
  let S := F.comp F
  let T := F.comp S
  let D := F a * T b - F b * T a
  have hd : D ≠ 0 := sub_ne_zero.mpr (independent hf (by simpa using F.injective.ne ha)
    (by simpa using F.injective.ne hb) (F.injective.ne ab))
  let u := (F b * T c - F c * T b) / D
  let v := (F b * T d - F d * T b) / D
  have solve (x y z w : K)
      (h₁ : F a * x + (F b * y + (F c * z + F d * w)) = 0)
      (h₂ : T a * x + (T b * y + (T c * z + T d * w)) = 0) :
      x = u * z + v * w := by
    dsimp only [u,v]
    field_simp
    dsimp only [D]
    linear_combination T b * h₁ - F b * h₂
  apply span_two hf ha ac ad cd (solve a b c d h g)
  · apply solve _ (S b)
    · simpa only [quad, map_add, map_mul, map_zero, S, RingHom.comp_apply, mul_comm]
        using congrArg F (show F a * a + (F b * b + (F c * c + F d * d)) = 0 from h)
    · simpa only [map_add, map_mul, map_zero, T, S, RingHom.comp_apply]
        using congrArg S (show F a * a + (F b * b + (F c * c + F d * d)) = 0 from h)
  · apply solve _ (S (S b))
    · simpa only [map_add, map_mul, map_zero, T, S, RingHom.comp_apply, mul_comm]
        using congrArg F (show T a * a + (T b * b + (T c * c + T d * d)) = 0 from g)
    · simpa only [map_add, map_mul, map_zero, T, S, RingHom.comp_apply, mul_comm]
        using congrArg T (show F a * a + (F b * b + (F c * c + F d * d)) = 0 from h)

omit [CharP K 2] in
theorem quad_swap {F : K →+* K} {a b c d : K} (h : quad F a b c d) :
    quad F b a c d ∧ quad F c d a b := by
  unfold quad at *
  exact ⟨by rw [add_left_comm]; exact h, by convert h using 1; ac_rfl⟩

omit [CharP K 2] in
theorem incompatible {F : K →+* K} (hf : BinaryFixed (F.comp F)) {a b c d : K}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (h : quad F a b c d) (g : quad (F.comp (F.comp F)) a b c d) : False := by
  have aux {x y z w : K} (hx : x ≠ 0) (hy : y ≠ 0)
      (xy : x ≠ y) (xz : x ≠ z) (xw : x ≠ w) (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w)
      (h₁ : quad F x y z w) (h₂ : quad (F.comp (F.comp F)) x y z w) : False :=
    xy ((eliminate hf hx hy xy xz xw zw h₁ h₂).trans
      (eliminate hf hy hx xy.symm yz yw zw (quad_swap h₁).1 (quad_swap h₂).1).symm)
  obtain ⟨_,h'⟩ := quad_swap h
  obtain ⟨_,g'⟩ := quad_swap g
  by_cases ha : a = 0
  · subst a
    exact aux ac.symm ad.symm cd ac.symm bc.symm ad.symm bd.symm ab h' g'
  by_cases hb : b = 0
  · subst b
    exact aux bc.symm bd.symm cd ac.symm bc.symm ad.symm bd.symm ab h' g'
  exact aux ha hb ab ac ad bc bd cd h g

omit [CharP K 2] in
theorem permute [Finite K] {F : K →+* K} (hf : BinaryFixed (F.comp F)) :
    Function.Surjective (fun x => F x * x) := by
  apply Finite.surjective_of_injective
  intro x y h
  change F x * x = F y * y at h
  have z (a : K) : F a * a = 0 ↔ a = 0 := by
    simp [map_eq_zero_iff _ F.injective]
  by_cases hx : x = 0
  · exact hx.trans ((z y).mp (h.symm.trans ((z x).mpr hx))).symm
  by_cases hy : y = 0
  · exact ((z x).mp (h.trans ((z y).mpr hy))).trans hy.symm
  by_contra ne
  apply independent hf hx hy ne
  have h' := congrArg F h
  simp only [map_mul] at h'
  simp only [RingHom.comp_apply]
  apply mul_left_cancel₀ (show F x ≠ 0 by simpa using F.injective.ne hx)
  linear_combination F (F y) * h - y * h'

theorem kasami [Finite K] {n : ℕ}
    (hf : BinaryFixed ((iterateFrobenius K 2 n).comp (iterateFrobenius K 2 n))) :
    APN K (4 ^ n - 2 ^ n + 1) := by
  let F := iterateFrobenius K 2 n
  have e (x : K) : (F x * x) ^ (4 ^ n - 2 ^ n + 1) = F (F (F x)) * x := by
    have h : 2 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by decide) _
    have t : (2 ^ n + 1) * (4 ^ n - 2 ^ n + 1) = 2 ^ n * 2 ^ n * 2 ^ n + 1 := by
      have u := Nat.sub_add_cancel h
      have v : 4 ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; rfl
      apply Nat.add_right_cancel (m := (2 ^ n + 1) * 2 ^ n)
      rw [← mul_add, add_right_comm (4 ^ n - 2 ^ n), u,v]
      ring
    simp only [F, iterateFrobenius_def, ← pow_succ, ← pow_mul,t]
  intro a b c d ab ac ad bc bd cd h g
  obtain ⟨a,rfl⟩ := permute hf a
  obtain ⟨b,rfl⟩ := permute hf b
  obtain ⟨c,rfl⟩ := permute hf c
  obtain ⟨d,rfl⟩ := permute hf d
  apply incompatible hf (fun he => ab (by rw [he])) (fun he => ac (by rw [he]))
    (fun he => ad (by rw [he])) (fun he => bc (by rw [he]))
    (fun he => bd (by rw [he])) (fun he => cd (by rw [he])) h
  change (F a * a) ^ _ + ((F b * b) ^ _ + ((F c * c) ^ _ + (F d * d) ^ _)) = 0 at g
  rw [e,e,e,e] at g
  exact g

end

theorem binary (n r : ℕ) :
    let K := GaloisField 2 ((n+n)*r+1)
    let F := iterateFrobenius K 2 n
    BinaryFixed (F.comp F) := by
  intro K F x hx
  have e : x ^ (2 ^ (n+n)) = x := by
    rw [pow_add,pow_mul]
    exact hx
  have h (i : ℕ) : x ^ (2 ^ ((n+n)*i)) = x := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.mul_succ,pow_add,pow_mul,ih,e]
  let _ : Fintype K := Fintype.ofFinite K
  have c : Fintype.card K = 2 ^ ((n+n)*r+1) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card _ _ (Nat.succ_ne_zero _)
  have u := FiniteField.pow_card x
  rw [c,pow_succ,pow_mul,h,sq] at u
  by_cases h0 : x = 0
  · exact Or.inl h0
  exact Or.inr ((mul_eq_left₀ h0).mp u)

theorem sufficiency {m : ℕ} (hp : ¬ ∃ j : ℕ, m = 2 ^ j)
    (h : ∃ i n : ℕ, m = 2 ^ i * (2 ^ n + 1) ∨ m = 2 ^ i * (4 ^ n - 2 ^ n + 1)) :
    Exceptional m := by
  obtain ⟨i,n,h⟩ := h
  have hn : 0 < n := by
    by_contra! he
    have t : n = 0 := by omega
    subst n
    rcases h with rfl | rfl
    · exact hp ⟨i+1,by simp [pow_succ]⟩
    exact hp ⟨i,by simp⟩
  have u (r : ℕ) : r < (n+n)*r+1 :=
    Nat.lt_succ_of_le (Nat.le_mul_of_pos_left r (by omega))
  rcases h with rfl | rfl
  · rw [exceptional_shift (Nat.succ_ne_zero _), exceptional_iff (Nat.succ_ne_zero _)]
    intro r
    refine ⟨_,u r,gold ?_⟩
    intro x hx
    apply binary n r x
    simp only [RingHom.comp_apply,hx]
  rw [exceptional_shift (Nat.succ_ne_zero _), exceptional_iff (Nat.succ_ne_zero _)]
  intro r
  exact ⟨_,u r,kasami (binary n r)⟩

end A64390

namespace A64390
open OMA.S_oeis_a064390

theorem code_twice (m k : ℕ) :
    DoubleErrorCorrecting (2 * m) k ↔ DoubleErrorCorrecting m k := by
  let K := GaloisField 2 k
  let F := frobenius K 2
  have fixed (x : ZMod 2) : F (algebraMap (ZMod 2) K x) = algebraMap (ZMod 2) K x := by
    rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) x with rfl | rfl <;> simp
  have e (w : K) (c : Fin (2 ^ k - 1) → ZMod 2) :
      (∑ i, algebraMap (ZMod 2) K (c i) * w ^ (2 * m * (i : ℕ))) =
      F (∑ i, algebraMap (ZMod 2) K (c i) * w ^ (m * (i : ℕ))) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,fixed,Nat.mul_assoc,Nat.mul_comm 2, pow_mul]
    rfl
  constructor
  · rintro ⟨w,hw,h⟩
    refine ⟨w,hw,fun c hc ha hb => h c hc ha ?_⟩
    exact (e w c).trans ((congrArg F hb).trans (map_zero F))
  · rintro ⟨w,hw,h⟩
    refine ⟨w,hw,fun c hc ha hb => h c hc ha ?_⟩
    exact F.injective ((e w c).symm.trans (hb.trans (map_zero F).symm))

theorem coprime_fixed {n k : ℕ} (hk : k ≠ 0) (h : n.Coprime k) :
    BinaryFixed (iterateFrobenius (GaloisField 2 k) 2 n) := by
  let K := GaloisField 2 k
  let _ : Fintype K := Fintype.ofFinite K
  intro x hx
  have h₁ : Function.IsPeriodicPt (frobenius K 2) n x := by
    rw [Function.IsPeriodicPt,Function.IsFixedPt,iterate_frobenius]
    exact hx
  have h₂ : Function.IsPeriodicPt (frobenius K 2) k x := by
    rw [Function.IsPeriodicPt,Function.IsFixedPt,iterate_frobenius,
      ← GaloisField.card 2 k hk,Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x
  have u := h₁.gcd h₂
  rw [h.gcd_eq_one,Function.IsPeriodicPt,Function.IsFixedPt,iterate_frobenius,pow_one,sq] at u
  by_cases h0 : x = 0
  · exact Or.inl h0
  exact Or.inr ((mul_eq_left₀ h0).mp u)

theorem gold_code {n k : ℕ} (hk : k ≠ 0) (h : n.Coprime k) :
    DoubleErrorCorrecting (2 ^ n + 1) k :=
  (code_iff hk (Nat.succ_ne_zero _)).mpr (gold (coprime_fixed hk h))

theorem kasami_code {n k : ℕ} (hk : Odd k) (h : n.Coprime k) :
    DoubleErrorCorrecting (4 ^ n - 2 ^ n + 1) k := by
  have h0 : k ≠ 0 := by obtain ⟨j,hj⟩ := hk; omega
  apply (code_iff h0 (Nat.succ_ne_zero _)).mpr
  apply kasami
  have t := coprime_fixed h0 ((Nat.coprime_two_left.mpr hk).mul_left h)
  intro x hx
  apply t
  rw [iterateFrobenius_def,two_mul,pow_add,pow_mul]
  exact hx

end A64390

namespace A64390
open OMA.S_oeis_a064390

variable {K : Type} [Field K] [CharP K 2] {m : ℕ}

def numerator (m : ℕ) (x y : K) : K :=
  x ^ m + (y ^ m + (1 + (x + y + 1) ^ m))

def denominator (x y : K) : K := (x + y) * (x + 1) * (y + 1)

def Point (m : ℕ) (x y : K) : Prop :=
  denominator x y ≠ 0 ∧ numerator m x y / denominator x y = 0

theorem point_iff {x y : K} : Point m x y ↔
    x ≠ y ∧ x ≠ 1 ∧ y ≠ 1 ∧ numerator m x y = 0 := by
  simp only [ne_eq, Point, denominator, div_eq_zero_iff, mul_eq_zero, CharTwo.add_eq_zero]
  tauto

theorem normalize {a b c d : K} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (hc : c ≠ 0)
    (hs : a + (b + (c + d)) = 0) (ht : a ^ m + (b ^ m + (c ^ m + d ^ m)) = 0) :
    Point m (a / c) (b / c) := by
  rw [← add_assoc, ← add_assoc, CharTwo.add_eq_zero] at hs
  apply point_iff.mpr
  refine ⟨fun e => ab ((div_left_inj' hc).mp e), mt (div_eq_one_iff_eq hc).mp ac,
    mt (div_eq_one_iff_eq hc).mp bc, ?_⟩
  have e : a / c + b / c + 1 = d / c := by
    rw [← hs, add_div, add_div, div_self hc]
  rw [numerator,e,div_pow,div_pow,div_pow]
  simpa only [add_div,zero_div, div_self (pow_ne_zero m hc)] using
    congrArg (fun z => z / c ^ m) ht

theorem apn_iff_curve : APN K m ↔ ∀ x y : K, ¬ Point m x y := by
  constructor
  · intro h x y p
    obtain ⟨xy,x1,y1,e⟩ := point_iff.mp p
    have u : x ≠ x + y + 1 := by
      rw [add_assoc]
      exact fun h => y1 (CharTwo.add_eq_zero.mp (add_left_cancel (show x + (y + 1) = x + 0
        by rw [← h, add_zero])))
    have v : y ≠ x + y + 1 := by
      rw [add_comm x y,add_assoc]
      exact fun h => x1 (CharTwo.add_eq_zero.mp (add_left_cancel (show y + (x + 1) = y + 0
        by rw [← h, add_zero])))
    have w : (1 : K) ≠ x + y + 1 := by
      intro h
      exact xy (CharTwo.add_eq_zero.mp (add_right_cancel (show x + y + 1 = 0 + 1
        by rw [← h,zero_add])))
    exact h x y 1 (x+y+1) xy x1 u y1 v w
      (by rw [← add_assoc,← add_assoc,CharTwo.add_self_eq_zero]) (by rwa [one_pow])
  · intro h a b c d ab ac ad bc bd cd hs ht
    by_cases hc : c = 0
    · apply h _ _ (normalize (d := c) ab ad bd (fun e => cd (hc.trans e.symm)) _ _)
      · rwa [add_comm d c]
      · rwa [add_comm (d ^ m) (c ^ m)]
    exact h _ _ (normalize ab ac bc hc hs ht)

theorem code_iff_curve {k : ℕ} (hk : k ≠ 0) (hm : m ≠ 0) :
    DoubleErrorCorrecting m k ↔ ∀ x y : GaloisField 2 k, ¬ Point m x y :=
  (code_iff hk hm).trans apn_iff_curve

end A64390

namespace A64390

abbrev Plane := MvPolynomial Bool (ZMod 2)

open MvPolynomial in
noncomputable def topPoly (m : ℕ) : Plane :=
  X true ^ m + (X false ^ m + (1 + (X true + X false + 1) ^ m))

open MvPolynomial in
noncomputable def lines : Plane :=
  (X true + X false) * (X true + 1) * (X false + 1)

noncomputable def atPair {A : Type} [CommSemiring A] [Algebra (ZMod 2) A] (x y : A) :=
  MvPolynomial.aeval (R := ZMod 2) (fun b : Bool => if b then x else y)

variable {K : Type} [Field K] [Algebra (ZMod 2) K]

theorem top_value (x y : K) (m : ℕ) : atPair x y (topPoly m) = numerator m x y := by
  simp [topPoly,atPair,numerator]

theorem lines_value (x y : K) : atPair x y lines = denominator x y := by
  simp [lines,atPair,denominator]

open Polynomial

theorem on_slice (p : Plane) (x y : K[X]) (a : K) :
    eval a (atPair x y p) = atPair (eval a x) (eval a y) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have h : c = 0 ∨ c = 1 := (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) c
    rcases h with rfl | rfl <;> simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    rw [map_mul,eval_mul,hp,map_mul]
    cases i <;> simp [atPair]

def Singular (m : ℕ) (x y : K) : Prop :=
  numerator m x y = 0 ∧
  eval x (derivative (atPair X (C y) (topPoly m))) = 0 ∧
  eval y (derivative (atPair (C x) X (topPoly m))) = 0

theorem crossing {m : ℕ} {p q : Plane} {x y : K}
    (h : topPoly m = p * q) (hp : atPair x y p = 0) (hq : atPair x y q = 0) :
    Singular m x y := by
  rw [Singular, ← top_value,h]
  simp only [map_mul,derivative_mul,eval_mul,eval_add,on_slice,eval_X,eval_C,
    hp,hq,zero_mul,mul_zero,add_zero,and_self]

variable [CharP K 2]

theorem singular_iff {r s : ℕ} (hr : 0 < r) (x y : K) :
    Singular (2 ^ r * s + 1) x y ↔
      x ^ s = 1 ∧ y ^ s = 1 ∧ (x + y + 1) ^ s = 1 := by
  have odd : ((2 ^ r * s + 1 : ℕ) : K) = 1 := by
    simp [CharTwo.two_eq_zero,zero_pow hr.ne']
  have red (a b : K) : a ^ (2 ^ r * s) + b ^ (2 ^ r * s) = 0 ↔ a ^ s = b ^ s := by
    rw [CharTwo.add_eq_zero, Nat.mul_comm, pow_mul,pow_mul]
    exact (iterateFrobenius K 2 r).injective.eq_iff
  simp only [Singular,atPair,topPoly,map_add,map_one,map_pow,MvPolynomial.aeval_X,
    Bool.false_eq_true, if_false, if_true, derivative_pow,derivative_X,derivative_C,
    derivative_one,Nat.add_sub_cancel,eval_add,eval_pow,eval_C,eval_X,eval_one,
    odd,one_mul,mul_one,mul_zero,zero_add,add_zero,red]
  let z := x + y + 1
  have e (hx : x ^ s = z ^ s) (hy : y ^ s = z ^ s) :
      numerator (2 ^ r * s + 1) x y = 1 + (z ^ s) ^ (2 ^ r) := by
    have t (a : K) : a ^ (2 ^ r * s + 1) = (a ^ s) ^ (2 ^ r) * a := by
      rw [pow_succ, Nat.mul_comm,pow_mul]
    rw [numerator,t,t,t,hx,hy]
    change _ + (_ + (1 + (z ^ s) ^ (2 ^ r) * z)) = _
    generalize (z ^ s) ^ (2 ^ r) = u
    dsimp [z]
    ring_nf
    simp [CharTwo.two_eq_zero]
  constructor
  · rintro ⟨h,hx,hy⟩
    rw [e hx hy,CharTwo.add_eq_zero] at h
    have hz : z ^ s = 1 := (iterateFrobenius K 2 r).injective
      (h.symm.trans (map_one _).symm)
    exact ⟨hx.trans hz,hy.trans hz,hz⟩
  · rintro ⟨hx,hy,hz⟩
    have u := hx.trans hz.symm
    have v := hy.trans hz.symm
    exact ⟨by rw [e u v,show z ^ s = 1 from hz,one_pow,CharTwo.add_self_eq_zero],u,v⟩

end A64390

namespace A64390
open MvPolynomial

theorem substitute (f x y : Plane) (hx : f ∣ X true - x) (hy : f ∣ X false - y)
    (p : Plane) (hp : atPair x y p = 0) : f ∣ p := by
  suffices h : f ∣ p - atPair x y p by simpa [hp] using h
  clear hp
  induction p using MvPolynomial.induction_on with
  | C c =>
    rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) c with rfl | rfl <;> simp
  | add p q a b =>
    rw [map_add,add_sub_add_comm]
    exact dvd_add a b
  | mul_X p i a =>
    have b : f ∣ X i - atPair x y (X i) := by
      cases i
      · simpa [atPair] using hy
      · simpa [atPair] using hx
    rw [map_mul,show p * X i - atPair x y p * atPair x y (X i) =
      (p - atPair x y p) * X i + atPair x y p * (X i - atPair x y (X i)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left a _) (dvd_mul_of_dvd_right b _)

theorem line_ne (b : Bool) : (X b : Plane) + 1 ≠ 0 := by
  intro h
  have e := congrArg (atPair (0 : ZMod 2) 0) h
  simp [atPair] at e

theorem lines_ne : lines ≠ 0 := by
  have a : (X true : Plane) + X false ≠ 0 := by
    intro h
    have e := congrArg (atPair (0 : ZMod 2) 1) h
    simp [atPair] at e
  exact mul_ne_zero (mul_ne_zero a (line_ne true)) (line_ne false)

theorem lines_dvd (m : ℕ) : lines ∣ topPoly m := by
  have h : (X true : Plane) + X false ∣ topPoly m := by
    apply substitute _ (X false) (X false) (by rw [CharTwo.sub_eq_add]) (by simp)
    simp [atPair,topPoly,CharTwo.add_self_eq_zero]
  obtain ⟨p,hp⟩ := h
  have h' : (X true : Plane) + 1 ∣ p := by
    apply substitute _ 1 (X false) (by rw [CharTwo.sub_eq_add]) (by simp)
    have e := congrArg (atPair (1 : Plane) (X false)) hp
    have u : (1 : Plane) + X false + 1 = X false := by
      rw [add_comm 1,CharTwo.add_cancel_right]
    have v : (1 : Plane) + X false ≠ 0 := by rw [add_comm]; exact line_ne _
    simp only [topPoly,atPair,map_add,map_one,map_pow,aeval_X,Bool.false_eq_true,
      if_false,if_true,u,one_pow,map_mul] at e
    rw [← add_assoc,CharTwo.add_self_eq_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left v
  obtain ⟨q,hq⟩ := h'
  have h'' : (X false : Plane) + 1 ∣ q := by
    apply substitute _ (X true) 1 (by simp) (by rw [CharTwo.sub_eq_add])
    have e := congrArg (atPair (X true : Plane) 1) hp
    rw [hq] at e
    simp only [topPoly,atPair,map_add,map_one,map_pow,aeval_X,Bool.false_eq_true,
      if_false,if_true,CharTwo.add_cancel_right,one_pow,map_mul,CharTwo.add_cancel_left,
      CharTwo.add_self_eq_zero] at e
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left (line_ne true))).resolve_left
      (line_ne true)
  obtain ⟨u,hu⟩ := h''
  exact ⟨u,by rw [hp,hq,hu,lines,mul_assoc,mul_assoc]⟩

noncomputable def curvePoly (m : ℕ) : Plane := Classical.choose (lines_dvd m)

theorem curve_spec (m : ℕ) : topPoly m = lines * curvePoly m :=
  Classical.choose_spec (lines_dvd m)

theorem curve_zero {K : Type} [Field K] [Algebra (ZMod 2) K] (m : ℕ) (x y : K) :
    Point m x y ↔ denominator x y ≠ 0 ∧ atPair x y (curvePoly m) = 0 := by
  unfold Point
  rw [← top_value,curve_spec,map_mul,lines_value]
  by_cases h : denominator x y = 0
  · simp [h]
  rw [mul_div_cancel_left₀ _ h]

end A64390

namespace A64390
open OMA.S_oeis_a064390 Finset Polynomial

def Absolute (p : Plane) : Prop :=
  Irreducible (MvPolynomial.map (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))) p)

def Growth : Prop :=
  ∀ p : Plane, Absolute p → ∀ B : ℕ, ∃ N : ℕ, ∀ k > N,
    ∃ t : Finset (GaloisField 2 k × GaloisField 2 k),
      B < t.card ∧ ∀ z ∈ t, atPair z.1 z.2 p = 0

theorem singular_bound {K : Type} [Field K] [Algebra (ZMod 2) K] [CharP K 2]
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (t : Finset (K × K))
    (h : ∀ z ∈ t, Singular (2 ^ r * s + 1) z.1 z.2) : t.card ≤ s * s := by
  classical
  let p : K[X] := X ^ s - C 1
  let R := p.roots.toFinset
  have isroot (a : K) (ha : a ^ s = 1) : a ∈ R := by
    rw [show R = p.roots.toFinset from rfl,Multiset.mem_toFinset,
      mem_roots (show p ≠ 0 from X_pow_sub_C_ne_zero hs 1)]
    simp [IsRoot,p,ha]
  have sub : t ⊆ R ×ˢ R := by
    intro z hz
    obtain ⟨hx,hy,_⟩ := (singular_iff hr z.1 z.2).mp (h z hz)
    exact mem_product.mpr ⟨isroot _ hx,isroot _ hy⟩
  have c : R.card ≤ s := p.roots.toFinset_card_le.trans
    ((card_roots' p).trans_eq natDegree_X_pow_sub_C)
  exact (card_le_card sub).trans ((card_product R R).le.trans (Nat.mul_le_mul c c))

theorem obstruction (grow : Growth) {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    {p : Plane} (hp : Absolute p) (fac : lines * p ∣ topPoly (2 ^ r * s + 1)) :
    ¬ Exceptional (2 ^ r * s + 1) := by
  intro he
  obtain ⟨N,hN⟩ := grow p hp (s*s)
  obtain ⟨k,hk,ap⟩ := (exceptional_iff (Nat.succ_ne_zero _)).mp he N
  obtain ⟨t,ht,htp⟩ := hN k hk
  obtain ⟨u,hu⟩ := fac
  apply (not_le_of_gt ht)
  apply singular_bound hr hs
  intro z hz
  have hv : numerator (2 ^ r * s + 1) z.1 z.2 = 0 := by
    rw [← top_value,hu,map_mul,map_mul,htp z hz,mul_zero,zero_mul]
  have hd : denominator z.1 z.2 = 0 := by
    by_contra hn
    exact apn_iff_curve.mp ap z.1 z.2 ⟨hn,by rw [hv,zero_div]⟩
  rw [mul_assoc] at hu
  exact crossing hu ((lines_value _ _).trans hd) (by rw [map_mul,htp z hz,zero_mul])

end A64390

namespace A64390
open Finset

theorem fixed_of_upper {I P : Type} [Fintype I] [Fintype P]
    (σ : Equiv.Perm I) (d : I → ℕ) (v : I → P → ℕ)
    (degree : ∀ i, d (σ i) = d i)
    (bez : ∀ i j, i ≠ j → d i * d j ≤ ∑ p, v i p * v j p)
    (gap : (∑ p, (∑ i, v i p) ^ 2) < (∑ i, d i) ^ 2) :
    ∃ i, σ i = i := by
  classical
  by_contra! h
  let w := fun i => ∑ p, (v i p) ^ 2
  have bound (i : I) : 2 * d i ^ 2 ≤ w i + w (σ i) := by
    have t := bez i (σ i) (Ne.symm (h i))
    rw [degree,← sq] at t
    apply le_trans (Nat.mul_le_mul_left 2 t)
    rw [mul_sum]
    unfold w
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro p _
    rw [← mul_assoc]
    exact two_mul_le_add_sq _ _
  have diag : (∑ i, d i ^ 2) ≤ ∑ i, w i := by
    have t := sum_le_sum (s := univ) (fun i _ => bound i)
    rw [← mul_sum,sum_add_distrib,Equiv.sum_comp] at t
    omega
  apply (not_le_of_gt gap)
  simp only [sq,sum_mul_sum]
  rw [sum_comm (f := fun p i => ∑ j, v i p * v j p)]
  simp_rw [← sum_comm (f := fun j p => _ * v j p)]
  have row (i : I) :
      (∑ j, d i * d j) = (∑ j ∈ univ.erase i, d i * d j) + d i ^ 2 := by
    rw [sq,sum_erase_add _ _ (mem_univ _)]
  have col (i : I) :
      (∑ j ∈ univ.erase i, d i * d j) + w i ≤ ∑ j, ∑ p, v i p * v j p := by
    rw [← sum_erase_add _ _ (mem_univ i)]
    apply Nat.add_le_add
    · apply sum_le_sum
      intro j hj
      exact bez i j (Ne.symm (mem_erase.mp hj).1)
    · simp [w,sq]
  apply le_trans _ (sum_le_sum (fun i _ => col i))
  simp_rw [row]
  rw [sum_add_distrib,sum_add_distrib]
  exact Nat.add_le_add_left diag _

theorem fixed_factor {I P : Type} [Fintype I] [Fintype P]
    (σ : Equiv.Perm I) (d : I → ℕ) (v : I → P → ℕ)
    (degree : ∀ i, d (σ i) = d i)
    (bez : ∀ i j, i ≠ j → d i * d j = ∑ p, v i p * v j p)
    (gap : (∑ p, (∑ i, v i p) ^ 2) < (∑ i, d i) ^ 2) :
    ∃ i, σ i = i :=
  fixed_of_upper σ d v degree (fun i j h => (bez i j h).le) gap

theorem multiplicity_gap {q s : ℕ} (hs : 3 ≤ s) (hq : 2 * s + 3 ≤ q) :
    (q - 2)^2 + 3 * (s - 1) * q^2 + (s - 1) * (s - 3) * (q + 1)^2 < (q*s - 2)^2 := by
  have e : (q*s - 2)^2 = (q - 2)^2 + 3 * (s - 1) * q^2 +
      (s - 1) * (s - 3) * (q + 1)^2 + (s - 1) * (q * (q - (2*s+2) + 4) - (s - 3)) := by
    have t : 2 ≤ q*s := le_trans (by omega) (Nat.le_mul_of_pos_right q (by omega))
    have u : s - 3 ≤ q * (q - (2*s+2) + 4) :=
      le_trans (by omega) (Nat.le_mul_of_pos_right q (by omega))
    zify [t,u,show 2 ≤ q by omega,show 1 ≤ s by omega,hs,show 2*s+2 ≤ q by omega]
    ring
  rw [e]
  have a : q ≤ q * (q - (2*s+2) + 4) := Nat.le_mul_of_pos_right _ (by omega)
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) (by omega))

end A64390

namespace A64390
open OMA.S_oeis_a064390

def HasFactor (m : ℕ) : Prop :=
  ∃ p : Plane, Absolute p ∧ lines * p ∣ topPoly m

theorem proper_gap {r s : ℕ} (hr : 0 < r) (hs : 3 ≤ s)
    (dvd : s ∣ 2 ^ r - 1) (ne : s ≠ 2 ^ r - 1) : 2 * s + 3 ≤ 2 ^ r := by
  have e : Even (2 ^ r : ℕ) := Nat.even_pow.mpr ⟨by decide,hr.ne'⟩
  have odd : Odd (2 ^ r - 1 : ℕ) := by
    rw [Nat.even_iff] at e
    have p : 0 < (2:ℕ)^r := Nat.pow_pos (by decide)
    rw [Nat.odd_iff]
    omega
  obtain ⟨d,hd⟩ := dvd
  have od := odd.of_dvd_nat (show d ∣ 2 ^ r - 1 by rw [hd]; exact dvd_mul_left _ _)
  have nd : d ≠ 1 := fun h => ne (by rw [hd,h,mul_one])
  have t : 3 ≤ d := by rw [Nat.odd_iff] at od; omega
  have b := Nat.mul_le_mul_left s t
  omega

theorem proper_case {r s : ℕ} (hr : 0 < r) (hs : 3 ≤ s)
    (dvd : s ∣ 2 ^ r - 1) (ne : s ≠ 2 ^ r - 1)
    {I P : Type} [Fintype I] [Fintype P] (σ : Equiv.Perm I)
    (d : I → ℕ) (v : I → P → ℕ)
    (degree : ∀ i, d (σ i) = d i)
    (bez : ∀ i j, i ≠ j → d i * d j = ∑ p, v i p * v j p)
    (total : ∑ i, d i = 2 ^ r * s - 2)
    (localBound : (∑ p, (∑ i, v i p) ^ 2) ≤
      (2 ^ r - 2)^2 + 3 * (s - 1) * (2 ^ r)^2 + (s - 1) * (s - 3) * (2 ^ r + 1)^2)
    (descend : ∀ i, σ i = i → HasFactor (2 ^ r * s + 1)) :
    HasFactor (2 ^ r * s + 1) := by
  have gap := localBound.trans_lt (multiplicity_gap hs (proper_gap hr hs dvd ne))
  rw [← total] at gap
  obtain ⟨i,hi⟩ := fixed_factor σ d v degree bez gap
  exact descend i hi

def Factors : Prop :=
  ∀ r s : ℕ, 0 < r → Odd s → 3 ≤ s → s ≠ 2 ^ r - 1 → HasFactor (2 ^ r * s + 1)

theorem classification (grow : Growth) (factors : Factors) (m : ℕ)
    (hm : 0 < m) (hp : ¬ ∃ j : ℕ, m = 2 ^ j) :
    Exceptional m ↔ ∃ i n : ℕ, m = 2 ^ i * (2 ^ n + 1) ∨ m = 2 ^ i * (4 ^ n - 2 ^ n + 1) := by
  refine ⟨?_,sufficiency hp⟩
  intro he
  obtain ⟨i,t,mt,ot,ht,et⟩ := odd_reduction hm hp
  obtain ⟨r,s,os,rs⟩ := Nat.exists_eq_two_pow_mul_odd (show t - 1 ≠ 0 by omega)
  have hr : 0 < r := by
    by_contra! h
    rw [show r = 0 by omega,pow_zero,one_mul] at rs
    rw [Nat.odd_iff] at os ot
    omega
  have e : t = 2 ^ r * s + 1 := by omega
  refine ⟨i,r,?_⟩
  by_cases h : s = 1
  · left
    rw [mt,e,h,mul_one]
  by_cases hk : s = 2 ^ r - 1
  · right
    rw [mt,e,hk,Nat.mul_sub,mul_one,← mul_pow,show (2:ℕ) * 2 = 4 by decide]
  have hs : 3 ≤ s := by rw [Nat.odd_iff] at os; omega
  obtain ⟨p,hp',hf⟩ := factors r s hr os hs hk
  exact False.elim (obstruction grow hr (by omega) hp' hf (e ▸ et.mp he))


section
open Finset

theorem twist_lower {U I Y : Type} [DecidableEq I] [DecidableEq Y] [Fintype I]
    (t : Finset U) (twist : U → I) (e : I) (π : U → Y) (q err bad b B : ℕ)
    (size : Fintype.card I * q ≤ t.card + bad)
    (upper : ∀ i, i ≠ e → (t.filter fun u => twist u = i).card ≤ q + err)
    (fiber : ∀ y, ((t.filter fun u => twist u = e).filter fun u => π u = y).card ≤ b)
    (large : bad + (Fintype.card I - 1) * err + b * B < q) :
    B < ((t.filter fun u => twist u = e).image π).card := by
  let f := fun i => (t.filter fun u => twist u = i).card
  have count : t.card = ∑ i, f i :=
    card_eq_sum_card_fiberwise (f := twist) (fun _ _ => mem_univ _)
  rw [← sum_erase_add _ _ (mem_univ e)] at count
  have other : (∑ i ∈ univ.erase e, f i) ≤ (Fintype.card I - 1) * (q + err) := by
    apply le_trans (sum_le_sum (fun i hi => upper i (mem_erase.mp hi).1))
    rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ]
  let s := t.filter fun u => twist u = e
  have bound : f e ≤ (s.image π).card * b := by
    change s.card ≤ _
    rw [card_eq_sum_card_fiberwise (s := s) (t := s.image π) (f := π)
      (fun x hx => mem_image_of_mem _ hx)]
    apply le_trans (sum_le_sum (fun y _ => fiber y))
    rw [sum_const,smul_eq_mul]
  have pos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨e⟩
  have ident : (Fintype.card I - 1) * q + q = Fintype.card I * q := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel pos]
  rw [mul_add] at other
  by_contra! le
  have weak := Nat.mul_le_mul_right b le
  rw [mul_comm B] at weak
  change (s.image π).card * b ≤ _ at weak
  omega

end
end A64390

namespace A64390
open MvPolynomial

abbrev Kbar := AlgebraicClosure (ZMod 2)
abbrev Geom := MvPolynomial Bool Kbar

noncomputable def extendPlane : Plane →+* Geom :=
  MvPolynomial.map (algebraMap (ZMod 2) Kbar)

theorem separate_axes {n : ℕ} (hn : 0 < n) {p : Geom}
    (h : ∀ i : Bool, p ∣ X i ^ n + 1) : IsUnit p := by
  have ne (i : Bool) : (X i : Geom) ^ n + 1 ≠ 0 := by
    intro e
    have t := congrArg (eval (fun _ => (0 : Kbar))) e
    simp [zero_pow hn.ne'] at t
  have pn : p ≠ 0 := ne_zero_of_dvd_ne_zero (ne true) (h true)
  have deg (i : Bool) : degreeOf i p ≤ 0 := by
    obtain ⟨a,ha⟩ := h (!i)
    have an : a ≠ 0 := right_ne_zero_of_mul (ha ▸ ne (!i) : p * a ≠ 0)
    have u := (degreeOf_add_le i ((X (!i) : Geom) ^ n) 1).trans
      (max_le_max (degreeOf_pow_le i _ _) le_rfl)
    rw [ha,degreeOf_mul_eq pn an] at u
    cases i <;> simp [degreeOf_X] at u <;> omega
  have e : p = C (coeff 0 p) := by
    ext d
    by_cases hd : d = 0
    · simp [hd]
    have nd : d ∉ p.support := fun hmem => hd (Finsupp.ext fun i =>
      Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp (deg i) d hmem))
    simp [coeff_C,Ne.symm hd,notMem_support_iff.mp nd]
  rw [e] at pn ⊢
  exact (isUnit_iff_ne_zero.mpr (fun t => pn (by rw [t,map_zero]))).map C

theorem geometric_squarefree {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    Squarefree (extendPlane (topPoly (2^r*s+1))) := by
  let n := 2^r*s
  let a := (X true : Geom)
  let b := (X false : Geom)
  let c := a+b+1
  have hn : ((n+1 : ℕ) : Geom) = 1 := by
    simp [n,CharTwo.two_eq_zero,zero_pow hr.ne']
  intro p hp
  have d (i : Bool) : p ∣ X i ^ n + c ^ n := by
    obtain ⟨t,ht⟩ := hp
    have e : pderiv i (extendPlane (topPoly (n+1))) = X i ^ n + c ^ n := by
      cases i <;> simp [extendPlane,topPoly,hn,c,a,b,pderiv_X]
    rw [← e,show n = 2^r*s from rfl,ht,pderiv_mul,pderiv_mul]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_add (dvd_mul_left _ _) (dvd_mul_right _ _)) _)
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have e : extendPlane (topPoly (n+1)) =
      a * (a^n + c^n) + b * (b^n + c^n) + (c^n + 1) := by
    simp only [extendPlane,topPoly,map_add,map_pow,map_one,map_X]
    simp only [pow_succ]
    change a^n*a + (b^n*b + (1+c^n*c)) = _
    generalize c^n = u
    unfold c
    ring
  have t : p ∣ extendPlane (topPoly (n+1)) := dvd_trans (dvd_mul_right _ _) hp
  rw [e] at t
  have u := (dvd_add_right (dvd_add (dvd_mul_of_dvd_right (d true) a)
    (dvd_mul_of_dvd_right (d false) b))).mp t
  apply separate_axes (n := n) (by unfold n; positivity)
  intro i
  simpa only [add_assoc,CharTwo.add_cancel_left] using dvd_add (d i) u

end A64390

namespace A64390
open MvPolynomial

noncomputable def conjugatePlane : Geom →+* Geom := MvPolynomial.map (frobenius Kbar 2)

theorem conjugate_fixed (p : Plane) : conjugatePlane (extendPlane p) = extendPlane p := by
  ext d
  simp only [conjugatePlane,extendPlane,coeff_map]
  rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (coeff d p) with h | h <;> simp [h]

theorem fixed_descends {p : Geom} (h : conjugatePlane p = p) :
    ∃ q, extendPlane q = p := by
  apply (mem_range_map_iff_coeffs_subset (f := algebraMap (ZMod 2) Kbar) (x := p)).mpr
  intro c hc
  obtain ⟨d,_,rfl⟩ := mem_coeffs_iff.mp hc
  have e := congrArg (coeff d) h
  simp only [conjugatePlane,coeff_map,frobenius_def,sq] at e
  by_cases z : coeff d p = 0
  · exact ⟨0,by simp [z]⟩
  exact ⟨1,by rw [map_one]; exact (mul_left_cancel₀ z (e.trans (mul_one _).symm)).symm⟩

theorem fixed_component {m : ℕ} {p : Geom} (hp : Irreducible p)
    (hd : p ∣ extendPlane (curvePoly m)) (hf : Associated p (conjugatePlane p)) :
    HasFactor m := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨c,hc,he⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [he] at hu
  let a := p * C c⁻¹
  have ha : Associated p a := associated_mul_unit_right _ _ ((hc.inv).map C)
  have ia : Irreducible a := ha.irreducible hp
  have fa : conjugatePlane a = a := by
    rw [show a = p * C c⁻¹ from rfl,map_mul,← hu,mul_assoc]
    simp only [conjugatePlane,map_C,frobenius_def,sq,← map_mul]
    rw [← mul_assoc,mul_inv_cancel₀ hc.ne_zero,one_mul]
  obtain ⟨b,hb⟩ := ha.dvd_iff_dvd_left.mp hd
  have fb : conjugatePlane b = b := by
    have e := conjugate_fixed (curvePoly m)
    rw [hb,map_mul,fa] at e
    exact mul_left_cancel₀ ia.ne_zero e
  obtain ⟨v,hv⟩ := fixed_descends fa
  obtain ⟨w,hw⟩ := fixed_descends fb
  refine ⟨v,show Irreducible (extendPlane v) from hv.symm ▸ ia,w,?_⟩
  rw [curve_spec,mul_assoc]
  congr 1
  apply (show Function.Injective extendPlane from
    MvPolynomial.map_injective _ (algebraMap (ZMod 2) Kbar).injective)
  rw [map_mul,hv,hw,hb]

end A64390

namespace A64390
open MvPolynomial

theorem deriv_degree (p : Geom) (i : Bool) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  conv_lhs => rw [p.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [pderiv_monomial]
  by_cases h : d i = 0
  · simp [h]
  apply (totalDegree_monomial_le _ _).trans
  have u := congrArg Finsupp.degree (tsub_add_cancel_of_le
    (Finsupp.single_le_iff.mpr (show 1 ≤ d i by omega)))
  rw [map_add,Finsupp.degree_single] at u
  have v : Finsupp.degree d ≤ p.totalDegree := le_totalDegree hd
  change Finsupp.degree _ ≤ _
  omega

theorem top_degree {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    (extendPlane (topPoly (2^r*s+1))).totalDegree = 2^r*s+1 := by
  let n := 2^r*s
  let a := (X true : Geom)
  let b := (X false : Geom)
  let c := a+b+1
  have np : 0 < n := by unfold n; positivity
  have hn : ((n+1 : ℕ) : Geom) = 1 := by
    simp [n,CharTwo.two_eq_zero,zero_pow hr.ne']
  have dab : degreeOf true (a+b) = 1 := by
    rw [degreeOf_add_eq_of_degreeOf_lt] <;> simp [a,b,degreeOf_X]
  have dc : degreeOf true c = 1 := by
    unfold c
    rw [degreeOf_add_eq_of_degreeOf_lt] <;> simp [dab]
  have nc : c ≠ 0 := by intro e; simp [e] at dc
  have tc : totalDegree c ≤ 1 := (totalDegree_add _ _).trans
    (max_le ((totalDegree_add _ _).trans (by simp [a,b])) (by simp))
  have t : totalDegree (extendPlane (topPoly (n+1))) = n+1 := by
    apply le_antisymm
    · simp only [extendPlane,topPoly,map_add,map_pow,map_one,map_X]
      refine (totalDegree_add _ _).trans (max_le (by simp)
        ((totalDegree_add _ _).trans (max_le (by simp)
        ((totalDegree_add _ _).trans (max_le (by simp) ?_)))))
      exact (totalDegree_pow c _).trans (by simpa using Nat.mul_le_mul_left (n+1) tc)
    have e : pderiv false (extendPlane (topPoly (n+1))) = c^n + b^n := by
      rw [add_comm (c^n)]
      simp [extendPlane,topPoly,hn,c,a,b,pderiv_X]
    have v := (degreeOf_le_totalDegree _ true).trans
      (deriv_degree (extendPlane (topPoly (n+1))) false)
    have u : degreeOf true (c^n) = n := by rw [degreeOf_pow_eq _ _ _ nc,dc,mul_one]
    have w : degreeOf true (b^n) < n := (degreeOf_pow_le _ _ _).trans_lt
      (by simpa [b,degreeOf_X] using np)
    rw [e,degreeOf_add_eq_of_degreeOf_lt (w.trans_eq u.symm),u] at v
    omega
  exact t

theorem geom_degree {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    (extendPlane (curvePoly (2^r*s+1))).totalDegree = 2^r*s-2 := by
  let n := 2^r*s
  let a := (X true : Geom)
  let b := (X false : Geom)
  have dab : degreeOf true (a+b) = 1 := by
    rw [degreeOf_add_eq_of_degreeOf_lt] <;> simp [a,b,degreeOf_X]
  have t : totalDegree (extendPlane (topPoly (n+1))) = n+1 := top_degree hr hs
  have tl : totalDegree (extendPlane lines) = 3 := by
    have ab : totalDegree (a+b) = 1 := le_antisymm
      ((totalDegree_add _ _).trans (by simp [a,b])) (dab ▸ degreeOf_le_totalDegree _ _)
    have e (i : Bool) : totalDegree ((X i : Geom) + 1) = 1 := by
      rw [totalDegree_add_eq_left_of_totalDegree_lt] <;> simp
    have nz (i : Bool) : (X i : Geom) + 1 ≠ 0 := by
      intro h
      have z := e i
      simp [h] at z
    have m : a+b ≠ 0 := by intro h; simp [h] at ab
    simp only [extendPlane,lines,map_mul,map_add,map_X,map_one]
    rw [totalDegree_mul_of_isDomain (mul_ne_zero m (nz true)) (nz false),
      totalDegree_mul_of_isDomain m (nz true),ab,e,e]
  have ne : extendPlane (topPoly (n+1)) ≠ 0 := (geometric_squarefree hr hs).ne_zero
  rw [curve_spec,map_mul] at ne t
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne),tl] at t
  change totalDegree (extendPlane (curvePoly (n+1))) = n-2
  omega

end A64390

namespace A64390
open MvPolynomial UniqueFactorizationMonoid

theorem assoc_degree {a b : Geom} (ha : a ≠ 0) (h : Associated a b) :
    a.totalDegree = b.totalDegree := by
  obtain ⟨u,rfl⟩ := h
  rw [totalDegree_mul_of_isDomain ha u.isUnit.ne_zero]
  obtain ⟨c,_,hc⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [hc,totalDegree_C,add_zero]

theorem prod_degree {I : Type} (t : Finset I) (f : I → Geom) (h : ∀ i, f i ≠ 0) :
    (∏ i ∈ t, f i).totalDegree = ∑ i ∈ t, (f i).totalDegree := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha,
      totalDegree_mul_of_isDomain (h a) (Finset.prod_ne_zero_iff.mpr fun i _ => h i),ih]

structure Components (m : ℕ) (I : Type) [Fintype I] where
  f : I → Geom
  irred : ∀ i, Irreducible (f i)
  distinct : ∀ i j, Associated (f i) (f j) → i = j
  product : Associated (∏ i, f i) (extendPlane (curvePoly m))

theorem decomposition {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (Components (2^r*s+1) I) := by
  classical
  let : StrongNormalizationMonoid Geom := UniqueFactorizationMonoid.strongNormalizationMonoid
  let p := extendPlane (curvePoly (2^r*s+1))
  have sf : Squarefree p := (geometric_squarefree hr hs).squarefree_of_dvd (by
    rw [curve_spec,map_mul]
    exact dvd_mul_left _ _)
  let t : Finset Geom := ⟨normalizedFactors p,
    (squarefree_iff_nodup_normalizedFactors sf.ne_zero).mp sf⟩
  refine ⟨↥t,inferInstance,⟨⟨Subtype.val,fun i =>
    (prime_of_normalized_factor _ (show i.val ∈ normalizedFactors p from i.property)).irreducible,
      ?_,?_⟩⟩⟩
  · intro i j h
    apply Subtype.ext
    have e := normalize_eq_normalize h.dvd h.symm.dvd
    rwa [normalize_normalized_factor _ (show i.val ∈ normalizedFactors p from i.property),
      normalize_normalized_factor _ (show j.val ∈ normalizedFactors p from j.property)] at e
  · change Associated (∏ i ∈ t.attach, (fun x : Geom => x) i.val) p
    rw [Finset.prod_attach t (fun x => x),Finset.prod_eq_multiset_prod,Multiset.map_id']
    exact prod_normalizedFactors sf.ne_zero

namespace Components

variable {I : Type} [Fintype I] {m : ℕ} (D : Components m I)

theorem divides (i : I) : D.f i ∣ extendPlane (curvePoly m) :=
  dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) D.product.dvd

theorem degree_sum {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (E : Components (2^r*s+1) I) :
    ∑ i, (E.f i).totalDegree = 2^r*s-2 := by
  rw [← prod_degree _ _ (fun i => (E.irred i).ne_zero),
    assoc_degree (Finset.prod_ne_zero_iff.mpr fun i _ => (E.irred i).ne_zero) E.product,
    geom_degree hr hs]

theorem action (E : Components m I) :
    ∃ σ : Equiv.Perm I, (∀ i, (E.f (σ i)).totalDegree = (E.f i).totalDegree) ∧
      (∀ i, σ i = i → HasFactor m) := by
  let F := mapEquiv Bool (frobeniusEquiv Kbar 2)
  have step (i : I) : ∃ j, Associated (F (E.f i)) (E.f j) := by
    have ir := (E.irred i).map F
    have h : F (E.f i) ∣ ∏ j, E.f j := by
      have e : F (extendPlane (curvePoly m)) = extendPlane (curvePoly m) :=
        conjugate_fixed _
      exact dvd_trans (e ▸ map_dvd F (E.divides i) : F (E.f i) ∣ extendPlane (curvePoly m))
        E.product.symm.dvd
    obtain ⟨j,_,hj⟩ := (ir.prime.dvd_finsetProd_iff E.f).mp h
    exact ⟨j,ir.associated_of_dvd (E.irred j) hj⟩
  choose σ hσ using step
  have inj : Function.Injective σ := by
    intro i j e
    have t := hσ i
    rw [e] at t
    have u := (t.trans (hσ j).symm).map F.symm
    rw [F.symm_apply_apply,F.symm_apply_apply] at u
    exact E.distinct i j u
  refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp inj),?_,?_⟩
  · intro i
    change (E.f (σ i)).totalDegree = _
    rw [assoc_degree (E.irred _).ne_zero (hσ i).symm]
    change (MvPolynomial.map (frobenius Kbar 2) (E.f i)).totalDegree = _
    rw [totalDegree_eq,support_map_of_injective _ (frobenius Kbar 2).injective,totalDegree_eq]
  · intro i hi
    have h := hσ i
    rw [show σ i = i from hi] at h
    exact fixed_component (E.irred i) (E.divides i) h.symm

end Components
end A64390

namespace A64390
open Finset Polynomial

abbrev Pair := Kbar × Kbar

def Off (z : Pair) : Prop := z.1 ≠ 1 ∧ z.2 ≠ 1 ∧ z.1 ≠ z.2
def InBase (q : ℕ) (z : Pair) : Prop := z.1 ^ q = z.1 ∧ z.2 ^ q = z.2

theorem root_set {s : ℕ} (hs : 0 < s) :
    ∃ R : Finset Kbar, R.card ≤ s ∧ ∀ a, a ∈ R ↔ a ^ s = 1 := by
  classical
  let p : Kbar[X] := X ^ s - C 1
  refine ⟨p.roots.toFinset,p.roots.toFinset_card_le.trans
    ((card_roots' p).trans_eq natDegree_X_pow_sub_C),?_⟩
  intro a
  rw [Multiset.mem_toFinset,mem_roots (show p ≠ 0 from X_pow_sub_C_ne_zero hs 1)]
  simp [IsRoot,p,sub_eq_zero]

theorem paired_count (R : Finset Kbar) (a : Kbar) (ha : a ≠ 0)
    (closed : ∀ x ∈ R, a+x ∈ R) : 2 ∣ R.card := by
  have h : (∑ x ∈ R, (a+x)) = ∑ x ∈ R, x :=
    sum_nbij' (a+·) (a+·) closed closed
      (fun _ _ => CharTwo.add_cancel_left _ _) (fun _ _ => CharTwo.add_cancel_left _ _)
      (fun _ _ => rfl)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,add_eq_right,mul_eq_zero] at h
  exact (CharP.cast_eq_zero_iff Kbar 2 _).mp (h.resolve_right ha)

theorem off_count {s : ℕ} (os : Odd s) (hs : 3 ≤ s) (t : Finset Pair)
    (h : ∀ z ∈ t, Off z ∧ z.1^s = 1 ∧ z.2^s = 1 ∧ (z.1+z.2+1)^s = 1) :
    t.card ≤ (s-1)*(s-3) := by
  classical
  obtain ⟨R,c,Rh⟩ := root_set (show 0 < s by omega)
  have one : 1 ∈ R := (Rh _).mpr (one_pow _)
  have sub (z) (hz : z ∈ t) : z.1 ∈ R.erase 1 :=
    mem_erase.mpr ⟨(h z hz).1.1,(Rh _).mpr (h z hz).2.1⟩
  rw [mul_comm]
  apply le_trans (card_le_mul_card_image_of_maps_to (f := Prod.fst) sub (s-3) ?_)
    (Nat.mul_le_mul_left _ (by rw [card_erase_of_mem one]; omega))
  intro a ha
  obtain ⟨an,ar⟩ := mem_erase.mp ha
  let u := a+1
  let T := R.filter fun b => u+b ∈ R
  have closed (b) (hb : b ∈ T) : u+b ∈ T := by
    obtain ⟨i,j⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨j,by rw [CharTwo.add_cancel_left]; exact i⟩
  have even := paired_count T u (mt CharTwo.add_eq_zero.mp an) closed
  have bound : T.card ≤ s := (card_filter_le _ _).trans c
  have aa : a ∈ T := mem_filter.mpr ⟨ar,by rw [show u+a = 1 by unfold u; rw [add_right_comm,CharTwo.add_self_eq_zero,zero_add]]; exact one⟩
  have oo : 1 ∈ T := mem_filter.mpr ⟨one,by simpa [u,CharTwo.add_cancel_right] using ar⟩
  apply le_trans (b := ((T.erase a).erase 1).card)
  · apply card_le_card_of_injOn Prod.snd
    · intro z hz
      obtain ⟨hz',e⟩ := mem_filter.mp hz
      obtain ⟨⟨_,b1,ab⟩,_,b2,b3⟩ := h z hz'
      refine mem_erase.mpr ⟨b1,mem_erase.mpr ⟨e ▸ Ne.symm ab,
        mem_filter.mpr ⟨(Rh _).mpr b2,(Rh _).mpr ?_⟩⟩⟩
      rw [show u + z.2 = z.1 + z.2 + 1 by unfold u; rw [e,add_right_comm]]
      exact b3
    · intro z hz w hw e
      exact Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm) e
  · rw [card_erase_of_mem (mem_erase.mpr ⟨an.symm,oo⟩),card_erase_of_mem aa]
    rw [Nat.odd_iff] at os
    omega

theorem base_root {q s : ℕ} (hq : 2 ≤ q) (hs : 0 < s) {a : Kbar}
    (ha : a^s = 1) (hf : a^q = a) : a ^ Nat.gcd s (q-1) = 1 := by
  have n : a ≠ 0 := fun e => by simp [e,zero_pow hs.ne'] at ha
  apply pow_gcd_eq_one.mpr
  refine ⟨ha,mul_right_cancel₀ n ?_⟩
  rw [← pow_succ,Nat.sub_add_cancel (by omega),hf,one_mul]

theorem on_count {d : ℕ} (hd : 0 < d) (t : Finset Pair)
    (h : ∀ z ∈ t, ¬ Off z ∧ z ≠ (1,1) ∧ z.1^d = 1 ∧ z.2^d = 1) :
    t.card ≤ 3*(d-1) := by
  classical
  obtain ⟨R,c,Rh⟩ := root_set hd
  let T := R.erase 1
  have ct : T.card ≤ d-1 := by
    unfold T
    rw [card_erase_of_mem ((Rh 1).mpr (one_pow _))]
    omega
  let A := T.image fun a => ((1:Kbar),a)
  let B := T.image fun a => (a,(1:Kbar))
  let C := T.image fun a => (a,a)
  have sub : t ⊆ A ∪ B ∪ C := by
    rintro ⟨a,b⟩ hz
    obtain ⟨no,ne,ha,hb⟩ := h _ hz
    simp only [Off] at no
    by_cases x : a = 1
    · subst a
      have nb : b ≠ 1 := fun e => ne (by rw [e])
      exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _
        (show b ∈ T from mem_erase.mpr ⟨nb,(Rh b).mpr hb⟩)))
    have at' : a ∈ T := mem_erase.mpr ⟨x,(Rh _).mpr ha⟩
    by_cases y : b = 1
    · subst b
      exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ at'))
    have ab : a = b := by_contra fun e => no ⟨x,y,e⟩
    subst b
    exact mem_union_right _ (mem_image_of_mem _ at')
  have aa : A.card ≤ T.card := card_image_le
  have bb : B.card ≤ T.card := card_image_le
  have cc : C.card ≤ T.card := card_image_le
  have t1 := card_union_le A B
  have t2 := card_union_le (A ∪ B) C
  have t3 := card_le_card sub
  omega

end A64390

namespace A64390
open Finset

theorem mixed_gap {q s d : ℕ} (hq : 2 ≤ q) (hs : 3 ≤ s)
    (small : 3*d ≤ s) (bound : d ≤ q-1) :
    (q-2)^2 + 3*(d-1)*q^2 + (s-1)*(s-3)*q^2 + (d-1)^2*(2*q+1) < (q*s-2)^2 := by
  have h : (d-1)^2*(2*q+1) ≤ 3*(d-1)*q^2 := by
    calc
      _ = (d-1)*((d-1)*(2*q+1)) := by ring
      _ ≤ (d-1)*(q*(3*q)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
      _ = _ := by ring
  have t : 6*(d-1)*q^2 ≤ 2*(s-3)*q^2 := Nat.mul_le_mul_right _ (by omega)
  have u : (q-2)^2 + 2*(s-3)*q^2 + (s-1)*(s-3)*q^2 < (q*s-2)^2 := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hq
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hs
    have e : (2+a)*(3+b)-2 = 4 + 2*b + a*(3+b) := by
      rw [show (2+a)*(3+b) = 2+(4+2*b+a*(3+b)) by ring,Nat.add_sub_cancel_left]
    rw [e,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,
      show 3+b-1 = 2+b by omega]
    ring_nf
    omega
  linarith only [t,u,h]

open scoped Classical in
noncomputable def cost (q : ℕ) (z : Pair) : ℕ :=
  (if z = (1,1) then (q-2)^2 else 0) +
  (if ¬ Off z ∧ z ≠ (1,1) ∧ InBase q z then q^2 else 0) +
  (if Off z then q^2 else 0) +
  (if Off z ∧ InBase q z then 2*q+1 else 0)

theorem cost_gap {r s : ℕ} (hr : 0 < r) (os : Odd s) (hs : 3 ≤ s)
    (ne : s ≠ 2^r-1) (t : Finset Pair)
    (sing : ∀ z ∈ t, Singular (2^r*s+1) z.1 z.2) :
    (∑ z ∈ t, cost (2^r) z) < (2^r*s-2)^2 := by
  classical
  let q := 2^r
  let d := Nat.gcd s (q-1)
  have hq : 2 ≤ q := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hr
  have sp : 0 < s := by omega
  have dp : 0 < d := Nat.gcd_pos_of_pos_left _ sp
  have roots (z) (hz : z ∈ t) := (singular_iff hr _ _).mp (sing z hz)
  have both (z) (hz : z ∈ t) (hb : InBase q z) : z.1^d = 1 ∧ z.2^d = 1 :=
    ⟨base_root hq sp (roots z hz).1 hb.1,base_root hq sp (roots z hz).2.1 hb.2⟩
  let A := t.filter fun z => z = (1,1)
  let B := t.filter fun z => ¬ Off z ∧ z ≠ (1,1) ∧ InBase q z
  let C := t.filter Off
  let D := t.filter fun z => Off z ∧ InBase q z
  have ca : A.card ≤ 1 := card_le_one.mpr fun _ ha _ hb =>
    (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  have cb : B.card ≤ 3*(d-1) := by
    apply on_count dp
    intro z hz
    obtain ⟨hz',h1,h2,h3⟩ := mem_filter.mp hz
    exact ⟨h1,h2,both z hz' h3⟩
  have cc : C.card ≤ (s-1)*(s-3) := by
    apply off_count os hs
    intro z hz
    obtain ⟨hz',h⟩ := mem_filter.mp hz
    exact ⟨h,roots z hz'⟩
  have e : (∑ z ∈ t, cost q z) = A.card*(q-2)^2 + B.card*q^2 +
      C.card*q^2 + D.card*(2*q+1) := by
    simp only [cost,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul]
    rw [mul_add D.card (2*q) 1]
  change (∑ z ∈ t, cost q z) < (q*s-2)^2
  rw [e]
  have a : A.card*(q-2)^2 ≤ (q-2)^2 := by simpa using Nat.mul_le_mul_right ((q-2)^2) ca
  have b := Nat.mul_le_mul_right (q^2) cb
  have c := Nat.mul_le_mul_right (q^2) cc
  by_cases dvd : s ∣ q-1
  · have de : d = s := Nat.gcd_eq_left dvd
    rw [de] at b
    have cd : D.card ≤ (s-1)*(s-3) := le_trans (card_le_card
      (show D ⊆ C from fun _ h => mem_filter.mpr
        ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩)) cc
    apply lt_of_le_of_lt _ (multiplicity_gap hs (proper_gap hr hs dvd ne))
    change _ ≤ (q-2)^2 + 3*(s-1)*q^2 + (s-1)*(s-3)*(q+1)^2
    linarith only [a,b,c,Nat.mul_le_mul_right (2*q+1) cd]
  · have cd : D.card ≤ (d-1)^2 := by
      obtain ⟨R,le,hR⟩ := root_set dp
      have sub : D ⊆ (R.erase 1) ×ˢ (R.erase 1) := by
        intro z hz
        obtain ⟨hz',⟨x,y,_⟩,hf⟩ := mem_filter.mp hz
        obtain ⟨i,j⟩ := both z hz' hf
        exact mem_product.mpr ⟨mem_erase.mpr ⟨x,(hR _).mpr i⟩,
          mem_erase.mpr ⟨y,(hR _).mpr j⟩⟩
      apply le_trans (card_le_card sub)
      rw [card_product,card_erase_of_mem ((hR 1).mpr (one_pow _)),sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    have dq : d ∣ q-1 := Nat.gcd_dvd_right _ _
    have small : 3*d ≤ s := by
      obtain ⟨v,hv⟩ := (show d ∣ s from Nat.gcd_dvd_left _ _)
      have ov := os.of_dvd_nat (show v ∣ s by rw [hv]; exact dvd_mul_left _ _)
      have nv : v ≠ 1 := fun h => dvd (by rw [hv,h,mul_one]; exact dq)
      rw [Nat.odd_iff] at ov
      rw [hv,mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a b) c)
      (Nat.mul_le_mul_right _ cd)) (mixed_gap hq hs small (Nat.le_of_dvd (by omega) dq))


/-- An upper bound on intersections of distinct geometric components.
At ordinary points use component multiplicities. At a repeated tangent with
two branches and q ≥ 4 one may assign q/2 to each branch. -/
def LocalIntersections : Prop :=
  ∀ r s : ℕ, 0 < r → Odd s → 3 ≤ s → s ≠ 2^r-1 →
    ∀ {I : Type} [Fintype I] (D : Components (2^r*s+1) I),
      ∃ (t : Finset Pair) (v : I → ↥t → ℕ),
        (∀ z ∈ t, Singular (2^r*s+1) z.1 z.2) ∧
        (∀ i j, i ≠ j → (D.f i).totalDegree * (D.f j).totalDegree ≤
          ∑ p, v i p * v j p) ∧
        (∀ p, (∑ i, v i p)^2 ≤ cost (2^r) p.val)

theorem factors_of_intersections (geom : LocalIntersections) : Factors := by
  intro r s hr os hs ne
  obtain ⟨I,inst,⟨D⟩⟩ := decomposition hr (show 0 < s by omega)
  obtain ⟨σ,deg,desc⟩ := D.action
  obtain ⟨t,v,sing,inter,localCost⟩ := geom r s hr os hs ne D
  have gap : (∑ p, (∑ i, v i p)^2) < (∑ i, (D.f i).totalDegree)^2 := by
    apply lt_of_le_of_lt (sum_le_sum (fun p _ => localCost p))
    rw [Components.degree_sum hr (show 0 < s by omega) D]
    change (∑ p ∈ t.attach, cost (2^r) p.val) < _
    rw [sum_attach t (cost (2^r))]
    exact cost_gap hr os hs ne t sing
  obtain ⟨i,h⟩ := fixed_of_upper σ _ v deg inter gap
  exact desc i h

open OMA.S_oeis_a064390 in
theorem reduced_classification (grow : Growth) (geom : LocalIntersections) (m : ℕ)
    (hm : 0 < m) (hp : ¬ ∃ j : ℕ, m = 2 ^ j) :
    Exceptional m ↔ ∃ i n : ℕ, m = 2 ^ i * (2 ^ n + 1) ∨ m = 2 ^ i * (4 ^ n - 2 ^ n + 1) :=
  classification grow (factors_of_intersections geom) m hm hp

end A64390

namespace A64390
open MvPolynomial Module

noncomputable abbrev space (n : ℕ) := restrictTotalDegree Bool Kbar n

theorem space_dim (n : ℕ) : finrank Kbar (space n) * 2 = (n+1)*(n+2) := by
  let S := {d : Bool →₀ ℕ | (d.sum fun _ e => e) ≤ n}
  have mem (d : Bool →₀ ℕ) : d ∈ S ↔ d true + d false ≤ n := by
    change (d.sum fun _ e => e) ≤ n ↔ _
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fintype.sum_bool]
  let e : ↥S ≃ Σ i : Fin (n+1), Fin (i.val+1) := {
    toFun := fun d => ⟨⟨d.val true+d.val false,Nat.lt_succ_of_le ((mem _).mp d.property)⟩,
      ⟨d.val true,by dsimp; omega⟩⟩
    invFun := fun ⟨i,j⟩ => ⟨Finsupp.equivFunOnFinite.symm
      (fun b => if b then j.val else i.val-j.val), (mem _).mpr (by
        simp; omega)⟩
    left_inv := by
      intro d
      apply Subtype.ext
      ext b
      cases b <;> simp
    right_inv := by
      rintro ⟨i,j⟩
      apply Sigma.ext
      · apply Fin.ext
        simp
        omega
      · exact (Fin.heq_ext_iff (by simp; omega)).mpr (by simp) }
  change finrank Kbar (restrictSupport Kbar S) * 2 = _
  rw [finrank_eq_nat_card_basis (basisRestrictSupport Kbar S),Nat.card_congr e,Nat.card_sigma]
  simp only [Nat.card_fin,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one,add_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) (n+1),Finset.sum_range_id_mul_two]
  simp only [Nat.add_sub_cancel]
  ring

noncomputable def multiples (f : Geom) (k : ℕ) : Submodule Kbar Geom :=
  (space k).map (LinearMap.mulLeft Kbar f)

instance finite_multiples (f : Geom) (k : ℕ) : Module.Finite Kbar (multiples f k) := by
  unfold multiples
  infer_instance

theorem multiples_dim {f : Geom} (hf : f ≠ 0) (k : ℕ) :
    finrank Kbar (multiples f k) * 2 = (k+1)*(k+2) := by
  have inj : Function.Injective (LinearMap.mulLeft Kbar f) :=
    fun _ _ e => mul_left_cancel₀ hf e
  rw [multiples,← (Submodule.equivMapOfInjective _ inj (space k)).finrank_eq]
  exact space_dim k

/-- Homogenized multiples of two forms leave at least the product of the
degrees as codimension. The common multiples supply the required relations. -/
theorem bezout_codim {f g : Geom} (hf : f ≠ 0) (hg : g ≠ 0) (k : ℕ) :
    finrank Kbar (multiples f (g.totalDegree+k) ⊔ multiples g (f.totalDegree+k) :
      Submodule Kbar Geom) + f.totalDegree*g.totalDegree ≤
      finrank Kbar (space (f.totalDegree+g.totalDegree+k)) := by
  have sub : multiples (f*g) k ≤
      multiples f (g.totalDegree+k) ⊓ multiples g (f.totalDegree+k) := by
    rintro _ ⟨p,hp,rfl⟩
    have h := (mem_restrictTotalDegree _ _ _).mp hp
    constructor
    · refine ⟨g*p,(mem_restrictTotalDegree _ _ _).mpr
        ((totalDegree_mul _ _).trans (Nat.add_le_add_left h _)),?_⟩
      exact (mul_assoc f g p).symm
    · refine ⟨f*p,(mem_restrictTotalDegree _ _ _).mpr
        ((totalDegree_mul _ _).trans (Nat.add_le_add_left h _)),?_⟩
      change g*(f*p) = f*g*p
      ring
  have u := Submodule.finrank_mono sub
  have v := Submodule.finrank_sup_add_finrank_inf_eq
    (multiples f (g.totalDegree+k)) (multiples g (f.totalDegree+k))
  have w := space_dim (f.totalDegree+g.totalDegree+k)
  have a := multiples_dim hf (g.totalDegree+k)
  have b := multiples_dim hg (f.totalDegree+k)
  have c := multiples_dim (mul_ne_zero hf hg) k
  linarith only [u,v,w,a,b,c]

end A64390

namespace A64390
open MvPolynomial Module

theorem bounded_representatives (f g : Geom) (W : Submodule Kbar Geom) (n : ℕ)
    (span : ∀ p : Geom, ∃ a b, p - (f*a+g*b) ∈ W) :
    ∃ k : ℕ, space n ≤ (multiples f (g.totalDegree+k) ⊔ multiples g (f.totalDegree+k)) ⊔ W := by
  let M (k : ℕ) := (multiples f (g.totalDegree+k) ⊔ multiples g (f.totalDegree+k)) ⊔ W
  have sm : Monotone space := by
    intro i j h p hp
    exact (mem_restrictTotalDegree _ _ _).mpr (((mem_restrictTotalDegree _ _ _).mp hp).trans h)
  have mon : Monotone M := fun i j h => sup_le_sup (sup_le_sup
    (Submodule.map_mono (sm (Nat.add_le_add_left h g.totalDegree)))
    (Submodule.map_mono (sm (Nat.add_le_add_left h f.totalDegree)))) le_rfl
  have le : space n ≤ sSup (Set.range M) := by
    rw [sSup_range]
    intro p _
    obtain ⟨a,b,hab⟩ := span p
    apply (Submodule.mem_iSup_of_directed M mon.directed_le).mpr
    refine ⟨a.totalDegree+b.totalDegree,Submodule.mem_sup.mpr
      ⟨f*a+g*b,Submodule.mem_sup.mpr ⟨f*a,⟨a,(mem_restrictTotalDegree _ _ _).mpr
        (by omega),rfl⟩,g*b,⟨b,(mem_restrictTotalDegree _ _ _).mpr (by omega),rfl⟩,rfl⟩,
        _,hab,add_sub_cancel _ _⟩⟩
  have compact := (Submodule.fg_iff_compact (space n)).mp
    (Module.Finite.iff_fg.mp inferInstance)
  obtain ⟨_,⟨k,rfl⟩,hk⟩ :=
    (CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le _ _).mp compact _
      (Set.range_nonempty M) mon.directed_le.directedOn_range le
  exact ⟨k,hk⟩

def AxisRelations (f g : Geom) (n : ℕ) : Prop :=
  ∀ i : Bool, ∃ a b : Geom, X i^n + 1 = f*a + g*b ∧
    f.totalDegree + a.totalDegree ≤ n ∧ g.totalDegree + b.totalDegree ≤ n

/-- A pair of bounded relations rules out lost intersections at infinity. -/
theorem bezout_lower {f g : Geom} (hf : f ≠ 0) (hg : g ≠ 0)
    {n : ℕ} (hn : 0 < n) (axes : AxisRelations f g n)
    (W : Submodule Kbar Geom) [Module.Finite Kbar W]
    (span : ∀ p : Geom, ∃ a b, p - (f*a+g*b) ∈ W) :
    f.totalDegree * g.totalDegree ≤ finrank Kbar W := by
  obtain ⟨k,hk⟩ := bounded_representatives f g W (2*n) span
  let N := f.totalDegree+g.totalDegree+k
  let U := multiples f (g.totalDegree+k) ⊔ multiples g (f.totalDegree+k)
  have mono (m : ℕ) (d : Bool →₀ ℕ) (hd : Finsupp.degree d = m) (le : m ≤ N)
      (c : Kbar) : monomial d c ∈ U ⊔ W := by
    induction m using Nat.strong_induction_on generalizing d with
    | h m ih =>
      by_cases sm : m ≤ 2*n
      · exact hk ((mem_restrictTotalDegree _ _ _).mpr
          ((totalDegree_monomial_le d c).trans (hd.le.trans sm)))
      have big : ∃ i, n ≤ d i := by
        change (d.sum fun _ e => e) = m at hd
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fintype.sum_bool] at hd
        by_contra! h
        have := h true
        have := h false
        omega
      obtain ⟨i,hi⟩ := big
      let e := d - Finsupp.single i n
      have de : Finsupp.single i n + e = d := add_tsub_cancel_of_le
        (Finsupp.single_le_iff.mpr hi)
      have he := congrArg Finsupp.degree de
      rw [map_add,Finsupp.degree_single,hd] at he
      let p : Geom := monomial e c
      have dp : p.totalDegree ≤ Finsupp.degree e := totalDegree_monomial_le _ _
      obtain ⟨a,b,eq,da,db⟩ := axes i
      have rel : (X i^n + 1)*p ∈ U := by
        unfold N at le
        rw [eq,add_mul,mul_assoc,mul_assoc]
        exact Submodule.mem_sup.mpr ⟨_,⟨a*p,(mem_restrictTotalDegree _ _ _).mpr
          ((totalDegree_mul _ _).trans (by omega)),rfl⟩,_,⟨b*p,(mem_restrictTotalDegree _ _ _).mpr
          ((totalDegree_mul _ _).trans (by omega)),rfl⟩,rfl⟩
      have low : p ∈ U ⊔ W := ih (Finsupp.degree e) (by omega) e rfl (by omega)
      have id : (X i^n + 1)*p - p = monomial d c := by
        rw [add_mul,one_mul,add_sub_cancel_right,X_pow_eq_monomial]
        unfold p
        rw [monomial_mul,de,one_mul]
      rw [← id]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left rel) low
  have sub : space N ≤ U ⊔ W := by
    intro p hp
    rw [p.as_sum]
    apply Submodule.sum_mem
    intro d hd
    exact mono _ _ rfl ((le_totalDegree hd).trans ((mem_restrictTotalDegree _ _ _).mp hp)) _
  have a : finrank Kbar U + f.totalDegree*g.totalDegree ≤ finrank Kbar (space N) :=
    bezout_codim hf hg k
  have b := Submodule.finrank_mono sub
  have c := Submodule.finrank_sup_add_finrank_inf_eq U W
  exact Nat.le_of_add_le_add_left (a.trans (b.trans (le_trans (Nat.le_add_right _ _) c.le)))

end A64390

namespace A64390
open MvPolynomial Module

noncomputable def polar (i : Bool) (d : ℕ) (p : Geom) :=
  (d : Geom)*p - (X true*pderiv true p + X false*pderiv false p) + pderiv i p

theorem polar_mul (i : Bool) (f g : Geom) (d e : ℕ) :
    polar i (d+e) (f*g) = f*polar i e g + g*polar i d f := by
  simp only [polar,Nat.cast_add,pderiv_mul]
  ring

theorem monomial_Euler (i : Bool) (d : Bool →₀ ℕ) (c : Kbar) :
    X i*pderiv i (monomial d c) = (d i : Geom)*monomial d c := by
  rw [pderiv_monomial]
  by_cases h : d i = 0
  · simp [h]
  have e := add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (show 1 ≤ d i by omega))
  rw [← C_eq_coe_nat,C_mul_monomial]
  conv_lhs => lhs; rw [← pow_one (X i),X_pow_eq_monomial]
  rw [monomial_mul,e,one_mul,mul_comm]

theorem polar_degree (i : Bool) (p : Geom) :
    (polar i p.totalDegree p).totalDegree ≤ p.totalDegree - 1 := by
  unfold polar
  apply (totalDegree_add _ _).trans
  refine max_le ?_ (deriv_degree _ _)
  let n := p.totalDegree
  have aux (d : Bool →₀ ℕ) (hd : d ∈ p.support) (c : Kbar) :
      totalDegree ((n : Geom)*monomial d c -
        (X true*pderiv true (monomial d c) + X false*pderiv false (monomial d c))) ≤ n-1 := by
    have u : d true + d false ≤ n := by
      have v := le_totalDegree hd
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fintype.sum_bool] at v
      exact v
    rw [monomial_Euler,monomial_Euler,← add_mul,← Nat.cast_add,← sub_mul]
    rcases u.eq_or_lt with e | lt
    · rw [e,sub_self,zero_mul,totalDegree_zero]; omega
    rw [← C_eq_coe_nat,← C_eq_coe_nat,← map_sub,C_mul_monomial]
    apply (totalDegree_monomial_le _ _).trans
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fintype.sum_bool]
    exact Nat.le_sub_one_of_lt lt
  change totalDegree ((n : Geom)*p - (X true*pderiv true p + X false*pderiv false p)) ≤ n-1
  conv_lhs => rw [p.as_sum,map_sum,map_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact totalDegree_finsetSum_le (fun d h => aux d h _)

theorem top_polar {r s : ℕ} (hr : 0 < r) (i : Bool) :
    polar i (2^r*s+1) (extendPlane (topPoly (2^r*s+1))) = X i^(2^r*s)+1 := by
  let n := 2^r*s
  let a := (X true : Geom)
  let b := (X false : Geom)
  let c := a+b+1
  have hn : ((n+1 : ℕ) : Geom) = 1 := by
    simp [n,CharTwo.two_eq_zero,zero_pow hr.ne']
  have e (j : Bool) : pderiv j (extendPlane (topPoly (n+1))) = X j^n + c^n := by
    cases j <;> simp [extendPlane,topPoly,hn,c,a,b,pderiv_X]
  have f : extendPlane (topPoly (n+1)) = a^n*a + (b^n*b + (1+c^n*c)) := by
    simp only [extendPlane,topPoly,map_add,map_pow,map_one,map_X]
    simp only [pow_succ,a,b,c]
  change polar i (n+1) (extendPlane (topPoly (n+1))) = X i^n+1
  rw [polar,e,e,e,f,hn]
  generalize c^n = u
  unfold c a b
  ring_nf
  simp [CharTwo.two_eq_zero]

end A64390

namespace A64390
open MvPolynomial Module

theorem positive_degree {p : Geom} (hp : Irreducible p) : 0 < p.totalDegree := by
  by_contra! h
  have e := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
  have ne : coeff 0 p ≠ 0 := fun z => hp.ne_zero (e.trans (by rw [z,map_zero]))
  exact hp.not_isUnit (isUnit_iff_totalDegree_of_isReduced.mpr
    ⟨isUnit_iff_ne_zero.mpr ne,Nat.eq_zero_of_le_zero h⟩)

theorem component_axes {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {I : Type} [Fintype I]
    (D : Components (2^r*s+1) I) (i j : I) (ne : i ≠ j) :
    AxisRelations (D.f i) (D.f j) (2^r*s) := by
  let F := extendPlane (topPoly (2^r*s+1))
  have dv (l) : D.f l ∣ F := by
    unfold F
    rw [curve_spec,map_mul]
    exact dvd_mul_of_dvd_right (D.divides l) _
  obtain ⟨p,hp⟩ := dv i
  have nd : ¬ D.f j ∣ D.f i :=
    fun e => ne.symm (D.distinct j i ((D.irred j).associated_of_dvd (D.irred i) e))
  have h := dv j
  rw [hp] at h
  obtain ⟨b,hb⟩ := ((D.irred j).prime.dvd_or_dvd h).resolve_left nd
  have fn : F ≠ 0 := (geometric_squarefree hr hs).ne_zero
  rw [hp] at fn
  have pn := right_ne_zero_of_mul fn
  have bn : b ≠ 0 := right_ne_zero_of_mul (hb ▸ pn : D.f j*b ≠ 0)
  have deg : (D.f i).totalDegree + p.totalDegree = 2^r*s+1 := by
    rw [← totalDegree_mul_of_isDomain (D.irred i).ne_zero pn,← hp]
    exact top_degree hr hs
  have ep : p.totalDegree = (D.f j).totalDegree + b.totalDegree := by
    rw [hb,totalDegree_mul_of_isDomain (D.irred j).ne_zero bn]
  intro l
  refine ⟨polar l p.totalDegree p,b*polar l (D.f i).totalDegree (D.f i),?_,?_,?_⟩
  · have t : polar l (2^r*s+1) F = X l^(2^r*s)+1 := top_polar hr l
    rw [hp] at t
    conv_lhs at t => arg 2; rw [← deg]
    rw [polar_mul] at t
    rw [← t,← mul_assoc,hb]
  · have := positive_degree (D.irred j)
    have := polar_degree l p
    omega
  · have := positive_degree (D.irred i)
    have a := polar_degree l (D.f i)
    have u := totalDegree_mul b (polar l (D.f i).totalDegree (D.f i))
    omega

theorem component_lower {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {I : Type} [Fintype I]
    (D : Components (2^r*s+1) I) (i j : I) (ne : i ≠ j)
    (W : Submodule Kbar Geom) [Module.Finite Kbar W]
    (span : ∀ p : Geom, ∃ a b, p - (D.f i*a+D.f j*b) ∈ W) :
    (D.f i).totalDegree * (D.f j).totalDegree ≤ finrank Kbar W :=
  bezout_lower (D.irred i).ne_zero (D.irred j).ne_zero (by positivity)
    (component_axes hr hs D i j ne) W span

end A64390

namespace A64390
open MvPolynomial Module Finset

def coords (z : Pair) (i : Bool) := if i then z.1 else z.2

theorem coords_eq (x : Bool → Kbar) : coords (x true,x false) = x := by
  funext i
  cases i <;> rfl

/-- Bound the number of representatives modulo any thickening supported at z. -/
def LocalBound (J : Ideal Geom) (z : Pair) (b : ℕ) : Prop :=
  ∀ A : Ideal Geom, J ≤ A → (∀ i, X i - C (coords z i) ∈ A.radical) →
    ∃ W : Submodule Kbar Geom, Module.Finite Kbar W ∧ finrank Kbar W ≤ b ∧
      ∀ p : Geom, ∃ w ∈ W, p-w ∈ A

theorem isolate (t : Finset Pair) (z : ↥t) :
    ∃ e : Geom, eval (coords z) e ≠ 0 ∧ ∀ w : ↥t, w ≠ z → eval (coords w) e = 0 := by
  classical
  let l (w : ↥t) : Geom := if z.val.1 = w.val.1 then X false - C w.val.2
    else X true - C w.val.1
  refine ⟨∏ w ∈ univ.erase z, l w,?_,?_⟩
  · rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro w hw
    have n := (mem_erase.mp hw).1
    by_cases h : z.val.1 = w.val.1
    · have y : z.val.2 ≠ w.val.2 := fun e => n (Subtype.ext (Prod.ext h e)).symm
      simp [l,h,coords,sub_ne_zero.mpr y]
    · simp [l,h,coords,sub_ne_zero.mpr h]
  · intro w h
    rw [map_prod]
    apply prod_eq_zero (mem_erase.mpr ⟨h,mem_univ w⟩)
    unfold l
    split <;> simp [coords]

theorem isolate_ideal {J : Ideal Geom} {t : Finset Pair}
    (cover : ∀ x ∈ zeroLocus Kbar J, (x true,x false) ∈ t) (z : ↥t) :
    ∃ e : Geom, eval (coords z) e ≠ 0 ∧
      ∀ i, X i - C (coords z i) ∈ (Submodule.colon J {e}).radical := by
  obtain ⟨u,un,uz⟩ := isolate t z
  let l (i : Bool) : Geom := X i - C (coords z i)
  have rad (i) : l i * u ∈ J.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := Kbar)]
    apply mem_vanishingIdeal_iff.mpr
    intro x hx
    let w : ↥t := ⟨(x true,x false),cover x hx⟩
    rw [aeval_eq_eval,← coords_eq x]
    change eval (coords w) (l i * u) = 0
    rw [map_mul]
    by_cases e : w = z
    · simp [e,l]
    · rw [uz w e,mul_zero]
  choose n hn using fun i => Ideal.mem_radical_iff.mp (rad i)
  let N := n true + n false
  refine ⟨u^N,by rw [map_pow]; exact pow_ne_zero _ un,?_⟩
  intro i
  have le : n i ≤ N := by cases i <;> unfold N <;> omega
  apply Ideal.mem_radical_iff.mpr
  refine ⟨N,Submodule.mem_colon_singleton.mpr ?_⟩
  change l i ^ N * u ^ N ∈ J
  rw [← mul_pow]
  exact J.mem_of_dvd (pow_dvd_pow _ le) (hn i)

theorem patch {J : Ideal Geom} {t : Finset Pair} (b : ↥t → ℕ)
    (cover : ∀ x ∈ zeroLocus Kbar J, (x true,x false) ∈ t)
    (bounds : ∀ z, LocalBound J z.val (b z)) :
    ∃ W : Submodule Kbar Geom, Module.Finite Kbar W ∧ finrank Kbar W ≤ ∑ z, b z ∧
      ∀ p : Geom, ∃ w ∈ W, p-w ∈ J := by
  classical
  choose e en eh using isolate_ideal cover
  have top : (J ⊔ Ideal.span (Set.range e) : Ideal Geom) = ⊤ := by
    rw [← Ideal.radical_eq_top,← vanishingIdeal_zeroLocus_eq_radical (K := Kbar),
      Ideal.eq_top_iff_one]
    apply mem_vanishingIdeal_iff.mpr
    intro x hx
    have h := mem_zeroLocus_iff.mp hx
    have hx' : x ∈ zeroLocus Kbar J :=
      mem_zeroLocus_iff.mpr fun p hp => h p (Submodule.mem_sup_left hp)
    let z : ↥t := ⟨(x true,x false),cover x hx'⟩
    have hz := h (e z) (Submodule.mem_sup_right (Ideal.subset_span (Set.mem_range_self z)))
    rw [aeval_eq_eval,← coords_eq x] at hz
    exact (en z hz).elim
  obtain ⟨a,ha,r,hr,ar⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp top)
  obtain ⟨c,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hr
  have sub (z) : J ≤ Submodule.colon J {e z} :=
    fun p hp => Submodule.mem_colon_singleton.mpr (J.mul_mem_right _ hp)
  choose V fv small reduce using fun z => bounds z _ (sub z) (eh z)
  let L : (∀ z, V z) →ₗ[Kbar] Geom := LinearMap.lsum Kbar (fun z => ↥(V z)) Kbar
    (fun z => (LinearMap.mulLeft Kbar (c z * e z)).comp (V z).subtype)
  refine ⟨L.range,inferInstance, L.finrank_range_le.trans ?_,?_⟩
  · rw [finrank_pi_fintype]
    exact sum_le_sum fun z _ => small z
  intro p
  choose w hw diff using fun z => reduce z p
  let v : ∀ z, V z := fun z => ⟨w z,hw z⟩
  refine ⟨L v,LinearMap.mem_range_self _ _,?_⟩
  have id : p - L v = a*p + ∑ z, c z*((p-w z)*e z) := by
    unfold L
    rw [LinearMap.lsum_apply,LinearMap.sum_apply]
    change p - (∑ z, c z * e z * w z) = _
    have t := congrArg (· * p) ar
    rw [add_mul,sum_mul,one_mul] at t
    conv_lhs => lhs; rw [← t]
    rw [add_sub_assoc,← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro z _
    ring
  rw [id]
  exact J.add_mem (J.mul_mem_right _ ha) (J.sum_mem fun z _ =>
    J.mul_mem_left _ (Submodule.mem_colon_singleton.mp (diff z)))

end A64390

namespace A64390
open MvPolynomial Module Finset

theorem component_singular {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {I : Type} [Fintype I]
    (D : Components (2^r*s+1) I) (i j : I) (ne : i ≠ j) (x : Bool → Kbar)
    (hx : x ∈ zeroLocus Kbar (Ideal.span {D.f i,D.f j})) :
    Singular (2^r*s+1) (x true) (x false) := by
  let n := 2^r*s
  have van (p) (hp : p ∈ Ideal.span ({D.f i,D.f j} : Set Geom)) : eval x p = 0 := by
    rw [← aeval_eq_eval]
    exact mem_zeroLocus_iff.mp hx p hp
  have hi := van (D.f i) (Ideal.subset_span (by simp))
  have hj := van (D.f j) (Ideal.subset_span (by simp))
  have e (l) : x l ^ n = 1 := by
    obtain ⟨a,b,h,_,_⟩ := component_axes hr hs D i j ne l
    have f := congrArg (eval x) h
    simp only [map_add,map_one,map_pow,eval_X,map_mul,hi,hj,zero_mul,zero_add] at f
    exact CharTwo.add_eq_zero.mp f
  have red (u : Kbar) (hu : u^n = 1) : u^s = 1 := by
    unfold n at hu
    rw [mul_comm,pow_mul] at hu
    exact (iterateFrobenius Kbar 2 r).injective (hu.trans (map_one _).symm)
  apply (singular_iff hr _ _).mpr
  refine ⟨red _ (e true),red _ (e false),red _ ?_⟩
  have dv : D.f i ∣ extendPlane (topPoly (n+1)) := by
    rw [curve_spec,map_mul]
    exact dvd_mul_of_dvd_right (D.divides i) _
  obtain ⟨t,ht⟩ := dv
  have u := e true
  have g : D.f j ∣ t := by
    have w : D.f j ∣ extendPlane (topPoly (n+1)) := by
      rw [curve_spec,map_mul]
      exact dvd_mul_of_dvd_right (D.divides j) _
    rw [ht] at w
    exact ((D.irred j).prime.dvd_or_dvd w).resolve_left fun l =>
      ne.symm (D.distinct j i ((D.irred j).associated_of_dvd (D.irred i) l))
  obtain ⟨b,hb⟩ := g
  have hn : ((n+1 : ℕ) : Geom) = 1 := by simp [n,CharTwo.two_eq_zero,zero_pow hr.ne']
  have t' : pderiv true (extendPlane (topPoly (n+1))) =
      X true^n + (X true+X false+1)^n := by
    simp [extendPlane,topPoly,hn,pderiv_X]
  have v := congrArg (eval x) t'
  rw [ht,hb,pderiv_mul] at v
  simp only [map_add,map_mul,map_one,map_pow,eval_X,hi,hj,zero_mul,mul_zero,zero_add,u] at v
  exact (CharTwo.add_eq_zero.mp v.symm).symm

end A64390

namespace A64390
open MvPolynomial Module Finset

/-- The remaining local assertion concerns one singular point at a time. -/
def JetBounds : Prop :=
  ∀ r s : ℕ, 0 < r → Odd s → 3 ≤ s → s ≠ 2^r-1 →
    ∀ {I : Type} [Fintype I] (D : Components (2^r*s+1) I),
    ∀ z : Pair, Singular (2^r*s+1) z.1 z.2 →
    ∃ w : I → ℕ, (∑ i, w i)^2 ≤ cost (2^r) z ∧
      ∀ i j, i ≠ j → LocalBound (Ideal.span {D.f i,D.f j}) z (w i * w j)

theorem intersections_of_jets (jets : JetBounds) : LocalIntersections := by
  classical
  intro r s hr os hs ne I inst D
  have sp : 0 < s := by omega
  obtain ⟨R,_,hR⟩ := root_set sp
  let t := (R ×ˢ R).filter fun z => Singular (2^r*s+1) z.1 z.2
  have sing (z) (hz : z ∈ t) := (mem_filter.mp hz).2
  choose w hw hb using fun z : ↥t => jets r s hr os hs ne D z.val (sing _ z.property)
  refine ⟨t,fun i z => w z i,sing,?_,hw⟩
  intro i j h
  let J : Ideal Geom := Ideal.span {D.f i,D.f j}
  have cover (x) (hx : x ∈ zeroLocus Kbar J) : (x true,x false) ∈ t := by
    have u := component_singular hr sp D i j h x hx
    obtain ⟨a,b,_⟩ := (singular_iff hr _ _).mp u
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(hR _).mpr a,(hR _).mpr b⟩,u⟩
  obtain ⟨W,fw,dim,red⟩ := patch (fun z => w z i * w z j) cover (fun z => hb z i j h)
  apply le_trans (component_lower hr sp D i j h W ?_) dim
  intro p
  obtain ⟨u,hu,e⟩ := red p
  obtain ⟨a,b,ab⟩ := Ideal.mem_span_pair.mp e
  refine ⟨a,b,?_⟩
  rw [mul_comm (D.f i),mul_comm (D.f j),ab,sub_sub_cancel]
  exact hu

theorem factors_of_jets (jets : JetBounds) : Factors :=
  factors_of_intersections (intersections_of_jets jets)

open OMA.S_oeis_a064390 in
theorem classification_of_jets (grow : Growth) (jets : JetBounds) (m : ℕ)
    (hm : 0 < m) (hp : ¬ ∃ j : ℕ, m = 2 ^ j) :
    Exceptional m ↔ ∃ i n : ℕ, m = 2 ^ i * (2 ^ n + 1) ∨ m = 2 ^ i * (4 ^ n - 2 ^ n + 1) :=
  classification grow (factors_of_jets jets) m hm hp

end A64390

namespace A64390
open MvPolynomial Finset Module

noncomputable abbrev part (n : ℕ) : Geom →ₗ[Kbar] Geom := homogeneousComponent n

def Low (p : Geom) (a : ℕ) : Prop := ∀ i < a, part i p = 0

structure Lead (p : Geom) (a : ℕ) : Prop where
  low : Low p a
  ne : part a p ≠ 0

variable {p f g : Geom} {a b n : ℕ}

theorem part_hom (h : p.IsHomogeneous a) (i : ℕ) :
    part i p = if i = a then p else 0 := homogeneousComponent_of_mem h

theorem Low.add (h : Low f a) (k : Low g a) : Low (f+g) a := by
  intro i hi
  rw [map_add,h i hi,k i hi,add_zero]

theorem Low.step (h : Low p a) (e : part a p = 0) : Low p (a+1) := by
  intro i hi
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|l
  · exact e
  exact h i l

theorem Low.hom (h : p.IsHomogeneous a) : Low p a := by
  intro i hi
  rw [part_hom h,if_neg hi.ne]

theorem lead_exists (h : p ≠ 0) : ∃ a, Lead p a := by
  classical
  have e : ∃ a, part a p ≠ 0 := by
    by_contra! he
    exact h ((sum_homogeneousComponent p).symm.trans (sum_eq_zero fun i _ => he i))
  exact ⟨Nat.find e,fun i hi => not_not.mp (Nat.find_min e hi),Nat.find_spec e⟩

theorem Lead.unique (h : Lead p a) (k : Lead p b) : a = b :=
  le_antisymm (le_of_not_gt fun l => k.ne (h.low b l)) (le_of_not_gt fun l => h.ne (k.low a l))

theorem part_mul_hom (h : f.IsHomogeneous a) (g : Geom) (n : ℕ) :
    part n (f*g) = if a ≤ n then f * part (n-a) g else 0 := by
  conv_lhs => rw [← sum_homogeneousComponent g,mul_sum,map_sum]
  simp only [fun i => part_hom (h.mul (homogeneousComponent_isHomogeneous i g)) n]
  split
  next hn =>
    rw [sum_eq_single (n-a)]
    · rw [if_pos (by omega)]
    · intro i _ hi
      rw [if_neg (by omega)]
    · intro hi
      rw [mem_range] at hi
      rw [homogeneousComponent_eq_zero _ g (show g.totalDegree < n-a by omega),mul_zero,ite_self]
  next hn => exact sum_eq_zero fun i _ => if_neg (by omega)

theorem part_mul (f g : Geom) (n : ℕ) :
    part n (f*g) = ∑ i ∈ range (n+1), part i f * part (n-i) g := by
  conv_lhs => rw [← sum_homogeneousComponent f,sum_mul,map_sum]
  simp only [fun i => part_mul_hom (homogeneousComponent_isHomogeneous i f) g n]
  rw [← sum_filter]
  apply sum_subset
  · exact fun i hi => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)
  intro i hi hn
  rw [mem_range] at hi
  simp only [mem_filter,mem_range,not_and] at hn
  rw [homogeneousComponent_eq_zero i f (by omega),zero_mul]

theorem Low.mul (h : Low f a) (k : Low g b) : Low (f*g) (a+b) := by
  intro n hn
  rw [part_mul]
  apply sum_eq_zero
  intro i hi
  rw [mem_range] at hi
  by_cases l : i < a
  · rw [h i l,zero_mul]
  rw [k (n-i) (by omega),mul_zero]

theorem Low.first (h : Low f a) (k : Low g b) :
    part (a+b) (f*g) = part a f * part b g := by
  rw [part_mul,sum_eq_single a,Nat.add_sub_cancel_left]
  · intro i hi ne
    rw [mem_range] at hi
    rcases lt_or_gt_of_ne ne with e|e
    · rw [h i e,zero_mul]
    rw [k _ (by omega),mul_zero]
  simp

theorem Low.second (h : Low f a) (k : Low g b) :
    part (a+b+1) (f*g) = part a f * part (b+1) g + part (a+1) f * part b g := by
  rw [part_mul,← sum_subset (show ({a,a+1} : Finset ℕ) ⊆ range (a+b+1+1) by intro i hi; simp at hi ⊢; omega)
    (f := fun i => part i f * part (a+b+1-i) g) ?_]
  · simp [show a+b+1-a = b+1 by omega,show a+b+1-(a+1) = b by omega]
  intro i hi hn
  simp at hi hn
  by_cases l : i < a
  · rw [h i l,zero_mul]
  rw [k _ (by omega),mul_zero]

theorem Lead.mul (h : Lead f a) (k : Lead g b) : Lead (f*g) (a+b) :=
  ⟨h.low.mul k.low,by rw [h.low.first k.low]; exact mul_ne_zero h.ne k.ne⟩

end A64390

namespace A64390
open MvPolynomial Finset Module

theorem rank_step (P : Submodule Kbar Geom) [FiniteDimensional Kbar P] (n : ℕ) :
    finrank Kbar (P.map (part n)) + finrank Kbar (P ⊓ LinearMap.ker (part n) :
      Submodule Kbar Geom) = finrank Kbar P := by
  have e := ((part n).domRestrict P).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict] at e
  rw [← (Submodule.submoduleOfEquivOfLe (show P ⊓ LinearMap.ker (part n) ≤ P from
    inf_le_left)).finrank_eq]
  unfold Submodule.submoduleOf
  rw [Submodule.comap_inf,Submodule.comap_subtype_eq_top.mpr (le_refl P),top_inf_eq]
  exact e

theorem rank_lift {N : ℕ} (P B : Submodule Kbar Geom) [FiniteDimensional Kbar P]
    [FiniteDimensional Kbar B] (n k : ℕ) (nk : N < n+k)
    (deg : P ≤ space N) (lo : ∀ p ∈ P, Low p n)
    (lift : ∀ i ≥ n, ∀ p ∈ P, ∃ q ∈ B, Low q i ∧ part i q = part i p) :
    finrank Kbar P ≤ finrank Kbar B := by
  induction k generalizing n P B with
  | zero =>
    have e : P = ⊥ := by
      apply le_bot_iff.mp
      intro p hp
      change p = 0
      rw [← sum_homogeneousComponent p]
      apply sum_eq_zero
      intro i hi
      have ht := (mem_restrictTotalDegree _ _ _).mp (deg hp)
      rw [mem_range] at hi
      exact lo p hp i (by omega)
    rw [e]; simp
  | succ k ih =>
    rw [← rank_step P n,← rank_step B n]
    apply Nat.add_le_add
    · apply Submodule.finrank_mono
      rintro _ ⟨p,hp,rfl⟩
      obtain ⟨q,hq,_,e⟩ := lift n le_rfl p hp
      exact ⟨q,hq,e⟩
    apply ih _ _ (n+1) (by omega) (inf_le_left.trans deg)
    · exact fun p hp => (lo p hp.1).step hp.2
    intro i hi p hp
    obtain ⟨q,hq,l,e⟩ := lift i (by omega) p hp.1
    exact ⟨q,⟨hq,l n hi⟩,l,e⟩

theorem cut {A : Ideal Geom} {u v N : ℕ} (hu : (X true : Geom)^u ∈ A)
    (hv : (X false : Geom)^v ∈ A) (h : u+v ≤ N) (p : Geom) :
    ∃ w ∈ space N, p-w ∈ A ∧ ∀ i ≤ N, part i w = part i p := by
  let w := ∑ i ∈ range (N+1), part i p
  have hw (i) (hi : i ≤ N) : part i w = part i p := by
    simp [w,map_sum,fun j => part_hom (homogeneousComponent_isHomogeneous j p) i,hi]
  refine ⟨w,(mem_restrictTotalDegree _ _ _).mpr (totalDegree_finsetSum_le <|
    fun i hi => (homogeneousComponent_isHomogeneous i p).totalDegree_le.trans
      (Nat.le_of_lt_succ (mem_range.mp hi))),?_,hw⟩
  generalize e : p-w = t
  have l : Low t (N+1) := by
    intro i hi
    rw [← e,map_sub,hw i (by omega),sub_self]
  rw [t.as_sum]
  apply Ideal.sum_mem
  intro d hd
  have big : N < Finsupp.degree d := by
    by_contra! he
    have hh := congrArg (coeff d) (l _ (Nat.lt_succ_of_le he))
    simp [part,coeff_homogeneousComponent,mem_support_iff.mp hd] at hh
  change N < d.sum (fun _ i => i) at big
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fintype.sum_bool] at big
  have aux (i : Bool) (a : ℕ) (ha : X i ^ a ∈ A) (hle : a ≤ d i) :
      monomial d (coeff d t) ∈ A := by
    obtain ⟨c,hc⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr hle)
    rw [hc,add_comm,monomial_add_single]
    exact A.mul_mem_left _ ha
  by_cases e' : u ≤ d true
  · exact aux _ _ hu e'
  exact aux _ _ hv (by omega)

end A64390

namespace A64390
open MvPolynomial Finset Module

theorem lift_part {a n : ℕ} {f : Geom} (h : Low f a) (p : Geom) :
    ∃ q : Geom, f ∣ q ∧ Low q n ∧ part n q = part n (part a f * p) := by
  rw [part_mul_hom (homogeneousComponent_isHomogeneous a f)]
  split
  next hn =>
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hn
    have l := homogeneousComponent_isHomogeneous b p
    refine ⟨f * part b p,dvd_mul_right _ _,h.mul (Low.hom l),?_⟩
    rw [h.first (Low.hom l),part_hom l,if_pos rfl,Nat.add_sub_cancel_left]
  next => exact ⟨0,dvd_zero _,fun i _ => map_zero _,map_zero _⟩

theorem initial_dim {f g : Geom} {a b : ℕ} (hf : Lead f a) (hg : Lead g b)
    (cp : IsRelPrime (part a f) (part b g)) (k : ℕ) :
    finrank Kbar (space (a+b+k)) ≤
    finrank Kbar (multiples (part a f) (b+k) ⊔ multiples (part b g) (a+k) :
      Submodule Kbar Geom) + a*b := by
  let F := part a f
  let G := part b g
  have sub : multiples F (b+k) ⊓ multiples G (a+k) ≤ multiples (F*G) k := by
    rintro _ ⟨⟨p,hp,rfl⟩,⟨q,_,eq⟩⟩
    change G*q = F*p at eq
    obtain ⟨t,rfl⟩ := cp.symm.dvd_of_dvd_mul_left (show G ∣ F*p from ⟨q,eq.symm⟩)
    refine ⟨t,(mem_restrictTotalDegree _ _ _).mpr ?_,mul_assoc F G t⟩
    by_cases h : t = 0
    · simp [h]
    have d := (mem_restrictTotalDegree _ _ _).mp hp
    rw [totalDegree_mul_of_isDomain hg.ne h,
      (homogeneousComponent_isHomogeneous b g).totalDegree hg.ne] at d
    omega
  have u := Submodule.finrank_mono sub
  have v := Submodule.finrank_sup_add_finrank_inf_eq (multiples F (b+k)) (multiples G (a+k))
  have w := space_dim (a+b+k)
  have x := multiples_dim hf.ne (b+k)
  have y := multiples_dim hg.ne (a+k)
  have z := multiples_dim (mul_ne_zero hf.ne hg.ne) k
  unfold F G at u v
  linarith only [u,v,w,x,y,z]

def Spans (A : Ideal Geom) (b : ℕ) : Prop :=
  ∃ W : Submodule Kbar Geom, Module.Finite Kbar W ∧ finrank Kbar W ≤ b ∧
    ∀ p : Geom, ∃ w ∈ W, p-w ∈ A

theorem ordinary {A : Ideal Geom} (rad : ∀ i, X i ∈ A.radical)
    {f g : Geom} (mf : f ∈ A) (mg : g ∈ A) {a b : ℕ} (hf : Lead f a) (hg : Lead g b)
    (cp : IsRelPrime (part a f) (part b g)) : Spans A (a*b) := by
  obtain ⟨u,hu⟩ := rad true
  obtain ⟨v,hv⟩ := rad false
  let N := a+b+(u+v)
  have cut' := cut hu hv (show u+v ≤ N by unfold N; omega)
  let B := space N ⊓ A.restrictScalars Kbar
  let P := multiples (part a f) (b+(u+v)) ⊔ multiples (part b g) (a+(u+v))
  have bd {c j : ℕ} (h : c+j = N) (p : Geom) : multiples (part c p) j ≤ space N := by
    rintro _ ⟨x,hx,rfl⟩
    exact (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul _ _).trans
      ((Nat.add_le_add (homogeneousComponent_isHomogeneous c p).totalDegree_le
        ((mem_restrictTotalDegree _ _ _).mp hx)).trans_eq h))
  have deg : P ≤ space N := sup_le (bd (by unfold N; omega) _) (bd (by unfold N; omega) _)
  have rank : finrank Kbar P ≤ finrank Kbar B := by
    apply rank_lift P B 0 (N+1) (by omega) deg (by intro p _ i hi; omega)
    intro i _ p hp
    obtain ⟨_,⟨x,_,rfl⟩,_,⟨y,_,rfl⟩,e⟩ := Submodule.mem_sup.mp hp
    obtain ⟨s,ds,ls,es⟩ := lift_part (n := i) hf.low x
    obtain ⟨t,dt,lt,et⟩ := lift_part (n := i) hg.low y
    by_cases hi : i ≤ N
    · obtain ⟨w,hw,ew,cw⟩ := cut' (s+t)
      have ma := A.add_mem (A.mem_of_dvd ds mf) (A.mem_of_dvd dt mg)
      refine ⟨w,⟨hw,by change w ∈ A; simpa using A.sub_mem ma ew⟩,?_,?_⟩
      · intro j hj
        rw [cw j (by omega),(ls.add lt) j hj]
      rw [cw i hi,← e,map_add,es,et,map_add]
      rfl
    refine ⟨0,B.zero_mem,fun j _ => map_zero _,?_⟩
    rw [map_zero]
    exact (homogeneousComponent_eq_zero i p (lt_of_le_of_lt
      ((mem_restrictTotalDegree _ _ _).mp (deg hp)) (by omega))).symm
  obtain ⟨V,hV⟩ := B.exists_isCompl
  let W := V ⊓ space N
  have eq : B ⊔ W = space N := by
    rw [show W = _ from rfl,← sup_inf_assoc_of_le V (show B ≤ space N from inf_le_left),
      hV.sup_eq_top,top_inf_eq]
  refine ⟨W,inferInstance,?_,?_⟩
  · have d := Submodule.finrank_sup_add_finrank_inf_eq B W
    rw [eq,(hV.disjoint.mono_right (show W ≤ V from inf_le_left)).eq_bot,finrank_bot] at d
    have e : finrank Kbar (space N) ≤ finrank Kbar P + a*b := initial_dim hf hg cp (u+v)
    apply Nat.le_of_add_le_add_left (a := finrank Kbar B)
    rw [← d,add_zero]
    exact e.trans (Nat.add_le_add_right rank _)
  intro p
  obtain ⟨q,hq,eq',_⟩ := cut' p
  rw [← eq] at hq
  obtain ⟨t,ht,w,hw,rfl⟩ := Submodule.mem_sup.mp hq
  exact ⟨w,hw,by convert A.add_mem eq' (show t ∈ A from ht.2) using 1; ring⟩

end A64390

namespace A64390
open MvPolynomial Finset Module

noncomputable def shift (z : Pair) : Geom →ₐ[Kbar] Geom :=
  aeval fun i => X i + C (coords z i)

theorem shift_twice (z : Pair) (p : Geom) : shift z (shift z p) = p := by
  have e : (shift z).comp (shift z) = AlgHom.id Kbar Geom := by
    ext i
    simp [shift,add_assoc,CharTwo.add_self_eq_zero]
  exact DFunLike.congr_fun e p

theorem Low.pow {p : Geom} {a : ℕ} (h : Low p a) (n : ℕ) : Low (p^n) (a*n) := by
  induction n with
  | zero => simp [Low]
  | succ n ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul h

theorem Low.right {p : Geom} {a : ℕ} (h : Low p a) (g : Geom) : Low (p*g) a := by
  exact h.mul (show Low g 0 by simp [Low])

theorem odd_expand (t L : Geom) (n : ℕ) :
    ∃ w : Geom, (t+L)^(2*n+1) = t^(2*n+1)+L*t^(2*n)+L^2*w := by
  obtain ⟨w,hw⟩ : L^2 ∣ (t^2+L^2)^n - (t^2)^n :=
    dvd_trans (by simp) (sub_dvd_pow_sub_pow (t^2+L^2) (t^2) n)
  refine ⟨w*(t+L),?_⟩
  rw [pow_succ,pow_mul,CharTwo.add_sq,sub_eq_iff_eq_add.mp hw,pow_succ,pow_mul]
  ring

noncomputable def coeffQ (q : ℕ) (t : Kbar) := (t⁻¹)^q

theorem term_expand {r s : ℕ} (hr : 0 < r) (os : Odd s) {t : Kbar} (ht : t^s = 1)
    {L : Geom} (hL : L.IsHomogeneous 1) :
    ∃ w : Geom, Low w (2^r+2) ∧
    (C t+L)^(2^r*s+1) = (C t+L) + C (t*coeffQ (2^r) t) * L^(2^r) +
      C (coeffQ (2^r) t) * L^(2^r+1) + w := by
  obtain ⟨n,rfl⟩ := os
  obtain ⟨u,hu⟩ := odd_expand (C t) L n
  have ht' : t^(2*n) = t⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ,ht])
  rw [← map_pow,ht,map_one,← map_pow,ht'] at hu
  refine ⟨(L^2*u)^(2^r)*(C t+L),?_,?_⟩
  · have h := ((((Low.hom hL).pow 2).right u).pow (2^r)).right (C t+L)
    have ge : 2 ≤ 2^r := by simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hr
    exact fun i hi => h i (by omega)
  rw [pow_succ,Nat.mul_comm (2^r),pow_mul,hu,add_pow_char_pow _ _ 2,
    add_pow_char_pow _ _ 2,one_pow,mul_pow,← map_pow, map_mul]
  unfold coeffQ
  ring

noncomputable def form (a b c : Kbar) (n : ℕ) : Geom :=
  C a * X true ^ n + (C b * X false ^ n + C c * (X true+X false)^n)

theorem form_hom (a b c : Kbar) (n : ℕ) : (form a b c n).IsHomogeneous n := by
  have h (L : Geom) (u : Kbar) (hl : L.IsHomogeneous 1) :
      (C u * L^n).IsHomogeneous n := by simpa using (hl.pow n).C_mul u
  exact (h _ _ (isHomogeneous_X Kbar _)).add ((h _ _ (isHomogeneous_X Kbar _)).add
    (h _ _ ((isHomogeneous_X Kbar _).add (isHomogeneous_X Kbar _))))

noncomputable def tangent (q : ℕ) (x y : Kbar) :=
  let l := x+y+1
  form (x*coeffQ q x) (y*coeffQ q y) (l*coeffQ q l) q

noncomputable def nextForm (q : ℕ) (x y : Kbar) :=
  form (coeffQ q x) (coeffQ q y) (coeffQ q (x+y+1)) (q+1)

theorem taylor_top {r s : ℕ} (hr : 0 < r) (os : Odd s) {x y : Kbar}
    (hs : Singular (2^r*s+1) x y) :
    let P := shift (x,y) (extendPlane (topPoly (2^r*s+1)))
    Low P (2^r) ∧ part (2^r) P = tangent (2^r) x y ∧
      part (2^r+1) P = nextForm (2^r) x y := by
  obtain ⟨hx,hy,hl⟩ := (singular_iff hr _ _).mp hs
  obtain ⟨u,lu,eu⟩ := term_expand hr os hx (isHomogeneous_X Kbar true)
  obtain ⟨v,lv,ev⟩ := term_expand hr os hy (isHomogeneous_X Kbar false)
  obtain ⟨w,lw,ew⟩ := term_expand hr os hl ((isHomogeneous_X Kbar true).add (isHomogeneous_X Kbar false))
  let q := 2^r
  have e : shift (x,y) (extendPlane (topPoly (2^r*s+1))) =
      tangent q x y + nextForm q x y + (u+(v+w)) := by
    simp only [shift,extendPlane,topPoly,map_pow,map_add,map_one,map_X,aeval_X,coords,
      if_true,Bool.false_eq_true,if_false]
    rw [add_comm (X true),add_comm (X false),
      show C x + X true + (C y + X false) + 1 = (C (x+y+1) + (X true + X false) : Geom)
        by rw [map_add,map_add,map_one]; ring,eu,ev,ew]
    simp only [tangent,nextForm,form,q,map_add,map_one]
    ring_nf
    simp [CharTwo.two_eq_zero]
  have h : (tangent q x y).IsHomogeneous q := form_hom _ _ _ _
  have k : (nextForm q x y).IsHomogeneous (q+1) := form_hom _ _ _ _
  have l : Low (u+(v+w)) (q+2) := lu.add (lv.add lw)
  dsimp only
  rw [e]
  change Low _ q ∧ part q _ = _ ∧ part (q+1) _ = _
  generalize u+(v+w) = t at l ⊢
  simp only [Low,map_add,part_hom h,part_hom k]
  exact ⟨fun i hi => by rw [if_neg hi.ne,if_neg (by omega),l i (by omega)]; simp,
    by rw [l q (by omega)]; simp [q],by rw [l (q+1) (by omega)]; simp [q]⟩

end A64390

namespace A64390
open MvPolynomial

theorem next_squarefree {r : ℕ} (hr : 0 < r) {x y : Kbar}
    (hx : x ≠ 0) (hy : y ≠ 0) (hl : x+y+1 ≠ 0) :
    Squarefree (nextForm (2^r) x y) := by
  let l := x+y+1
  let q := 2^r
  let U := (X true : Geom)
  let V := (X false : Geom)
  let W := (U+V)^q
  have hq : ((2^r+1 : ℕ) : Geom) = 1 := by simp [CharTwo.two_eq_zero,zero_pow hr.ne']
  intro p hp
  have d (i) : p ∣ pderiv i (nextForm (2^r) x y) := by
    obtain ⟨t,ht⟩ := hp
    rw [ht,pderiv_mul,pderiv_mul]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_add (dvd_mul_left _ _) (dvd_mul_right _ _)) _)
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have scale (t : Kbar) (ht : t ≠ 0) (A : Geom)
      (e : p ∣ C (coeffQ q t)*A + C (coeffQ q l)*W) :
      p ∣ A + C ((t/l)^q)*W := by
    have v := dvd_mul_of_dvd_right e (C (t^q))
    rwa [mul_add,← mul_assoc,← mul_assoc,← map_mul,← map_mul,coeffQ,coeffQ,
      ← mul_pow,← mul_pow,mul_inv_cancel₀ ht,one_pow,map_one,one_mul,← div_eq_mul_inv] at v
  have a := scale x hx (U^q) (by simpa [nextForm,form,pderiv_X,hq,q,l,U,V,W] using d true)
  have b := scale y hy (V^q) (by simpa [nextForm,form,pderiv_X,hq,q,l,U,V,W] using d false)
  have ab := dvd_add a b
  rw [add_add_add_comm,← add_pow_char_pow U V 2 r,← add_mul,← map_add,
    ← add_pow_char_pow (x/l) (y/l) 2 r] at ab
  have t : 1+(x/l+y/l) = l⁻¹ := by
    rw [← add_div,one_add_div (show l ≠ 0 from hl)]
    simp [l,add_right_comm (x+y) 1,CharTwo.add_self_eq_zero]
  have ew : p ∣ W := by
    have u : IsUnit (C ((l⁻¹)^q) : Geom) :=
      (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hl))).map C
    apply (u.dvd_mul_left).mp
    rw [← t,add_pow_char_pow _ _ 2 r,one_pow,map_add,map_one,add_mul,one_mul]
    exact ab
  have pu := (dvd_add_left (dvd_mul_of_dvd_right ew _)).mp a
  have pv := (dvd_add_left (dvd_mul_of_dvd_right ew _)).mp b
  have np := ne_zero_of_dvd_ne_zero (pow_ne_zero q (X_ne_zero true)) pu
  have dg (i : Bool) : degreeOf i p = 0 := by
    have dv : p ∣ X (!i) ^ q := by cases i; exact pu; exact pv
    obtain ⟨t,ht⟩ := dv
    have e : p*t ≠ 0 := ht ▸ pow_ne_zero q (X_ne_zero _)
    have bound := degreeOf_pow_le i (X (!i) : Geom) q
    rw [ht,degreeOf_mul_eq np (right_ne_zero_of_mul e)] at bound
    cases i <;> simp [degreeOf_X] at bound <;> omega
  have eq : p = C (coeff 0 p) := by
    ext d
    by_cases hd : d = 0
    · simp [hd]
    have nd : d ∉ p.support := fun hm => hd (Finsupp.ext fun i =>
      Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp (dg i).le d hm))
    simp [coeff_C,Ne.symm hd,notMem_support_iff.mp nd]
  rw [eq] at np ⊢
  exact (isUnit_iff_ne_zero.mpr (fun h => np (by rw [h,map_zero]))).map C

end A64390

namespace A64390
open MvPolynomial

theorem linear_prime {L : Geom} (h : L.IsHomogeneous 1) (ne : L ≠ 0) :
    Irreducible L := by
  apply irreducible_of_totalDegree_eq_one (h.totalDegree ne)
  intro x hx
  apply isUnit_iff_ne_zero.mpr
  rintro rfl
  exact ne (eq_zero_iff.mpr fun i => zero_dvd_iff.mp (hx i))

theorem tangent_power {r : ℕ} {x y : Kbar} (ne : tangent (2^r) x y ≠ 0) :
    ∃ L : Geom, Irreducible L ∧ L.totalDegree = 1 ∧ tangent (2^r) x y = L^(2^r) := by
  have aux (a b c : Kbar) : ∃ L : Geom, L.IsHomogeneous 1 ∧ form a b c (2^r) = L^(2^r) := by
    have h : 0 < 2^r := by positivity
    obtain ⟨u,rfl⟩ := IsAlgClosed.exists_pow_nat_eq a h
    obtain ⟨v,rfl⟩ := IsAlgClosed.exists_pow_nat_eq b h
    obtain ⟨w,rfl⟩ := IsAlgClosed.exists_pow_nat_eq c h
    refine ⟨C u*X true+(C v*X false+C w*(X true+X false)),
      ((isHomogeneous_X Kbar true).C_mul u).add (((isHomogeneous_X Kbar false).C_mul v).add
        (((isHomogeneous_X Kbar true).add (isHomogeneous_X Kbar false)).C_mul w)),?_⟩
    simp only [form,add_pow_char_pow _ _ 2,mul_pow,map_pow]
  obtain ⟨L,hl,e⟩ := (show ∃ L : Geom, L.IsHomogeneous 1 ∧ tangent (2^r) x y = L^(2^r)
    from aux _ _ _)
  have h : L ≠ 0 := by rintro rfl; exact ne (e.trans (zero_pow (by positivity)))
  exact ⟨L,linear_prime hl h,hl.totalDegree h,e⟩

theorem tangent_base {r : ℕ} {x y : Kbar} (hx : x ≠ 0) (hy : y ≠ 0)
    (hl : x+y+1 ≠ 0) (e : tangent (2^r) x y = 0) : InBase (2^r) (x,y) := by
  let l := x+y+1
  let a := l*coeffQ (2^r) l
  have eq (t : Kbar) (ht : t ≠ 0) (et : t * coeffQ (2^r) t = a) :
      t = a*t^(2^r) := by rw [← et,coeffQ,inv_pow,mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ ht),mul_one]
  have u := eq x hx (by
    have h := congrArg (eval (fun i : Bool => if i then (1 : Kbar) else 0)) e
    simpa [tangent,form,CharTwo.add_eq_zero,a,l] using h)
  have v := eq y hy (by
    have h := congrArg (eval (fun i : Bool => if i then (0 : Kbar) else 1)) e
    simpa [tangent,form,CharTwo.add_eq_zero,a,l] using h)
  have w := eq l hl rfl
  have h : a = 1 := by
    have t : l^(2^r) = x^(2^r)+y^(2^r)+1 := by simp [l,add_pow_char_pow _ _ 2]
    rw [t,mul_add,mul_add,mul_one,← u,← v] at w
    exact (add_left_cancel w).symm
  rw [h,one_mul] at u v
  exact ⟨u.symm,v.symm⟩

theorem cubic_identity (x y l : Kbar) :
    y*l*(y+l)^3 + x*l*(x+l)^3 + x*y*(x+y)^3 =
      (x+y)*(x+l)*(y+l)*(x+y+l)^2 := by
  grind

end A64390

namespace A64390
open MvPolynomial

theorem cubic_avoid {x y : Kbar} (hx : x ≠ 0) (hy : y ≠ 0) (hl : x+y+1 ≠ 0)
    (off : Off (x,y)) {L : Geom} (e : tangent 2 x y = L^2) :
    ¬ L ∣ nextForm 2 x y := by
  let l := x+y+1
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (x*(y+l)) (by decide : 0 < 2)
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (y*(x+l)) (by decide : 0 < 2)
  have hc : (a+b)^2 = l*(x+y) := by rw [CharTwo.add_sq,ha,hb]; grind
  let E := eval (fun i : Bool => if i then a else b)
  have el : E L = 0 := by
    by_contra ne
    apply pow_ne_zero 2 ne
    rw [← map_pow,← e]
    change E (form _ _ (l*coeffQ 2 l) 2) = _
    simp only [E,form,coeffQ,map_add,map_mul,map_pow,eval_X,eval_C,if_true,
      Bool.false_eq_true,if_false,ha,hb,hc]
    have hn : l ≠ 0 := hl
    field_simp
    grind
  intro hd
  have z := zero_dvd_iff.mp (el ▸ map_dvd E hd : 0 ∣ E (nextForm 2 x y))
  have sq (t c d : Kbar) (ht : t ≠ 0) (hc' : c^2 = t*d) :
      (t⁻¹^2*c^3)^2 = d^3/t := by
    rw [mul_pow,← pow_mul c,mul_comm 3 2,pow_mul c,hc']
    field_simp
  change E (form _ _ (coeffQ 2 l) 3) = 0 at z
  have zz := congrArg (· ^ 2) z
  simp only [E,form,coeffQ,map_add,map_mul,map_pow,eval_X,eval_C,if_true,
    Bool.false_eq_true,if_false,CharTwo.add_sq,sq _ _ _ hx ha,sq _ _ _ hy hb,
    sq l (a+b) (x+y) hl hc,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at zz
  have hn : l ≠ 0 := hl
  have h : y*l*(y+l)^3 + x*l*(x+l)^3 + x*y*(x+y)^3 = 0 := by
    field_simp at zz
    grind
  rw [cubic_identity,show x+y+l = 1 by unfold l; rw [CharTwo.add_cancel_left],one_pow,mul_one] at h
  obtain ⟨h1,h2,h3⟩ := off
  change x ≠ 1 at h1
  change y ≠ 1 at h2
  change x ≠ y at h3
  rw [show x+l = y+1 by simp [l,add_assoc,CharTwo.add_cancel_left],
    show y+l = x+1 by rw [show l = y+(x+1) by unfold l; ring,CharTwo.add_cancel_left]] at h
  simp [mul_eq_zero,CharTwo.add_eq_zero,h1,h2,h3] at h

end A64390

namespace A64390
open MvPolynomial

variable {f g h L : Geom} {a b c q : ℕ}

theorem Lead.not_unit (hf : Lead f a) (ha : 0 < a) : ¬IsUnit (part a f) := by
  intro u
  have d := (isUnit_iff_totalDegree_of_isReduced.mp u).2
  exact ha.ne' (((homogeneousComponent_isHomogeneous a f).totalDegree hf.ne).symm.trans d)

theorem line_dvd (il : Irreducible L) (dv : f ∣ L^q) (nu : ¬IsUnit f) : L ∣ f := by
  by_contra n
  exact nu (((il.isRelPrime_iff_not_dvd.mpr n).symm.pow_right).isUnit_of_dvd dv)

theorem double_dvd (il : Irreducible L) (dl : L.totalDegree = 1) (hf : Lead f a)
    (dv : part a f ∣ L^q) (ha : 1 < a) : L*L ∣ part a f := by
  obtain ⟨p,hp⟩ := line_dvd il dv (hf.not_unit (by omega))
  rw [hp]
  apply mul_dvd_mul_left
  apply line_dvd il (dvd_trans (dvd_mul_left p L) (hp ▸ dv : L*p ∣ L^q))
  intro u
  have e := (homogeneousComponent_isHomogeneous a f).totalDegree hf.ne
  change totalDegree (part a f) = a at e
  rw [hp,totalDegree_mul_of_isDomain il.ne_zero u.ne_zero,dl,
    (isUnit_iff_totalDegree_of_isReduced.mp u).2] at e
  omega

theorem smooth_bound (hf : Lead f 1) (hg : Lead g b) (hb : 0 < b)
    (dv : part 1 f ∣ part b g)
    (nd : ¬ part 1 f * part 1 f ∣ part (1+b+1) (f*g))
    {A : Ideal Geom} (rad : ∀ i, X i ∈ A.radical) (mf : f ∈ A) (mg : g ∈ A) :
    Spans A (1+b) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hb
  subst b
  obtain ⟨t,ht⟩ := dv
  let F := part 1 f
  have hT : part (1+k) g = F * part k t := by
    have e := congrArg (part (1+k)) ht
    rw [part_hom (homogeneousComponent_isHomogeneous _ g),if_pos rfl,
      part_mul_hom (homogeneousComponent_isHomogeneous _ f),if_pos (by omega),
      Nat.add_sub_cancel_left] at e
    exact e
  let u := g + f * part k t
  have lt := homogeneousComponent_isHomogeneous k t
  have et : part k (part k t) = part k t := by rw [part_hom lt,if_pos rfl]
  have lu : Low u (1+k+1) := by
    apply (hg.low.add (hf.low.mul (Low.hom lt))).step
    rw [map_add,hf.low.first (Low.hom lt),et,hT]
    exact CharTwo.add_self_eq_zero _
  have nu : ¬ F ∣ part (1+k+1) u := by
    intro e
    have hu : part (1+k+1) u = part (1+k+1) g + part 2 f * part k t := by
      unfold u
      rw [map_add,hf.low.second (Low.hom lt),et,part_hom lt (k+1),if_neg (by omega),
        mul_zero,zero_add]
    apply nd
    rw [hu] at e
    rw [hf.low.second hg.low,hT,show part (1+1) f * (F * part k t) =
      F * (part 2 f * part k t) by ring,← mul_add]
    exact mul_dvd_mul_left _ e
  have il := linear_prime (homogeneousComponent_isHomogeneous 1 f) hf.ne
  have hu : Lead u (1+k+1) := ⟨lu,fun he => nu (by rw [he]; exact dvd_zero _)⟩
  have sp := ordinary rad mf (A.add_mem mg (A.mul_mem_right (part k t) mf)) hf hu
    (il.isRelPrime_iff_not_dvd.mpr nu)
  rwa [one_mul,add_comm (1+k)] at sp

theorem repeated_pair (hf : Lead f a) (hg : Lead g b) (hh : Lead h c)
    (ha : 0 < a) (hb : 0 < b)
    (il : Irreducible L) (dl : L.totalDegree = 1)
    (eq : part (a+b+c) (f*g*h) = L^q) (sf : Squarefree (part (a+b+c+1) (f*g*h))) :
    c = 0 ∧ L ∣ part (a+b+c+1) (f*g*h) ∧
    ∀ A : Ideal Geom, (∀ i, X i ∈ A.radical) → f ∈ A → g ∈ A → Spans A (a+b) := by
  rw [(hf.mul hg).low.first hh.low,hf.low.first hg.low] at eq
  have df : part a f ∣ L^q := eq ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have dg : part b g ∣ L^q := eq ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have dh : part c h ∣ L^q := eq ▸ dvd_mul_left _ _
  have lf := line_dvd il df (hf.not_unit ha)
  have lg := line_dvd il dg (hg.not_unit hb)
  have e := (hf.mul hg).low.second hh.low
  rw [hf.low.first hg.low] at e
  have d : L ∣ part (a+b+1) (f*g) := by
    rw [hf.low.second hg.low]
    exact dvd_add (dvd_mul_of_dvd_left lf _) (dvd_mul_of_dvd_right lg _)
  have nd : ¬ L*L ∣ part (a+b+1) (f*g) * part c h := by
    intro t
    apply il.not_isUnit (sf _ ?_)
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left (mul_dvd_mul lf lg) _) t
  have hc : c = 0 := by
    by_contra hn
    exact nd (mul_dvd_mul d (line_dvd il dh (hh.not_unit (Nat.pos_of_ne_zero hn))))
  refine ⟨hc,?_,?_⟩
  · rw [e]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left lf _) _) (dvd_mul_of_dvd_left d _)
  intro A rad mf mg
  have nd' : ¬ L*L ∣ part (a+b+1) (f*g) := fun dv => nd (dvd_mul_of_dvd_left dv _)
  by_cases ea : a = 1
  · subst a
    have fl := (il.associated_of_dvd (linear_prime (homogeneousComponent_isHomogeneous _ f)
      hf.ne) lf).symm.dvd
    exact smooth_bound hf hg hb (fl.trans lg)
      (fun h => nd' ((mul_dvd_mul lf lf).trans h)) rad mf mg
  by_cases eb : b = 1
  · subst b
    have gl := (il.associated_of_dvd (linear_prime (homogeneousComponent_isHomogeneous _ g)
      hg.ne) lg).symm.dvd
    rw [add_comm a 1,mul_comm f g] at nd'
    rw [add_comm a 1]
    exact smooth_bound hg hf ha (gl.trans lf)
      (fun h => nd' ((mul_dvd_mul lg lg).trans h)) rad mg mf
  exfalso
  apply nd'
  rw [hf.low.second hg.low]
  exact dvd_add (dvd_mul_of_dvd_left (double_dvd il dl hf df (by omega)) _)
    (dvd_mul_of_dvd_right (double_dvd il dl hg dg (by omega)) _)

end A64390

namespace A64390
open MvPolynomial Module Finset

theorem local_shift {f g : Geom} {z : Pair} {b : ℕ}
    (h : ∀ A : Ideal Geom, (∀ i, X i ∈ A.radical) →
      shift z f ∈ A → shift z g ∈ A → Spans A b) :
    LocalBound (Ideal.span {f,g}) z b := by
  intro A le rad
  let B := A.comap (shift z)
  have m (p) (hp : p ∈ A) : shift z p ∈ B := by
    change shift z (shift z p) ∈ A
    rwa [shift_twice]
  have r (i) : X i ∈ B.radical := by
    obtain ⟨n,hn⟩ := rad i
    refine ⟨n,?_⟩
    change shift z (X i ^ n) ∈ A
    simpa only [shift,map_pow,aeval_X,CharTwo.sub_eq_add] using hn
  obtain ⟨W,fw,d,s⟩ := h B r (m _ (le (Ideal.subset_span (by simp))))
    (m _ (le (Ideal.subset_span (by simp))))
  refine ⟨W.map (shift z).toLinearMap,inferInstance,(Submodule.finrank_map_le _ _).trans d,?_⟩
  intro p
  obtain ⟨w,hw,e⟩ := s (shift z p)
  refine ⟨shift z w,⟨w,hw,rfl⟩,?_⟩
  change shift z (shift z p-w) ∈ A at e
  rwa [map_sub,shift_twice] at e

theorem zero_order {f : Geom} (hf : Lead f 0) : IsUnit (part 0 f) := by
  have h := hf.ne
  rw [part,homogeneousComponent_zero] at h ⊢
  exact (isUnit_iff_ne_zero.mpr (fun e => h (by rw [e,map_zero]))).map C

open scoped Classical in
theorem lines_low (z : Pair) : Low (shift z (extendPlane lines))
    (if z = (1,1) then 3 else if Off z then 0 else 1) := by
  classical
  have l (i) := isHomogeneous_X Kbar (i : Bool)
  by_cases he : z = (1,1)
  · subst z
    simp [shift,extendPlane,lines,coords,add_add_add_comm (X true : Geom) 1 (X false) 1,
      add_assoc (X true : Geom) 1 1,add_assoc (X false : Geom) 1 1,CharTwo.add_self_eq_zero]
    exact ((Low.hom ((l true).add (l false))).mul (Low.hom (l true))).mul (Low.hom (l false))
  rw [if_neg he]
  split
  · simp [Low]
  next h =>
    intro i hi
    have ei : i = 0 := by omega
    rw [ei,part,homogeneousComponent_zero,← constantCoeff_eq]
    simp [shift,extendPlane,lines,coords,CharTwo.add_eq_zero]
    unfold Off at h
    tauto

theorem lead_prod {I : Type} (f : I → Geom) (a : I → ℕ) (hf : ∀ i, Lead (f i) (a i))
    (t : Finset I) : Lead (∏ i ∈ t, f i) (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty]
    exact ⟨by simp [Low],by simp [part,homogeneousComponent_zero]⟩
  | @insert i t hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (hf i).mul ih

theorem pair_rest {I : Type} [Fintype I] {P d : Geom} {c : ℕ} {f : I → Geom} {a : I → ℕ}
    (hf : ∀ i, Lead (f i) (a i)) (hd : Lead d c) (e : P = (∏ i, f i)*d)
    (i j : I) (ne : i ≠ j) :
    ∃ h k, P = f i * f j * h ∧ Lead h k ∧
      a i + a j + k = (∑ i, a i) + c ∧ c ≤ k := by
  classical
  let t := (univ.erase i).erase j
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  refine ⟨(∏ x ∈ t, f x)*d,(∑ x ∈ t, a x)+c,?_,(lead_prod f a hf t).mul hd,?_,by omega⟩
  · rw [e,← mul_prod_erase _ f (mem_univ i),← mul_prod_erase _ f hj]
    unfold t
    ring
  rw [← add_sum_erase _ a (mem_univ i),← add_sum_erase _ a hj]
  unfold t
  omega

end A64390

namespace A64390
open MvPolynomial Module Finset

theorem jet_weights {I : Type} [Fintype I] {P d : Geom} {c : ℕ} {f : I → Geom} {a : I → ℕ}
    {r : ℕ} {z : Pair} (hr : 0 < r)
    (hf : ∀ i, Lead (f i) (a i)) (hd : Lead d c) (e : P = (∏ i, f i)*d)
    (hx : z.1 ≠ 0) (hy : z.2 ≠ 0) (hl : z.1+z.2+1 ≠ 0)
    (corner : z = (1,1) → 3 ≤ c) (line : ¬Off z → 1 ≤ c)
    (lo : Low P (2^r)) (ht : part (2^r) P = tangent (2^r) z.1 z.2)
    (hn : part (2^r+1) P = nextForm (2^r) z.1 z.2) :
    ∃ w : I → ℕ, (∑ i, w i)^2 ≤ cost (2^r) z ∧
      ∀ i j, i ≠ j → ∀ A : Ideal Geom, (∀ l, X l ∈ A.radical) →
        f i ∈ A → f j ∈ A → Spans A (w i * w j) := by
  classical
  let q := 2^r
  have sf : Squarefree (part (2^r+1) P) := hn.symm ▸ next_squarefree hr hx hy hl
  have total : Lead P ((∑ i, a i)+c) := e.symm ▸ (lead_prod f a hf univ).mul hd
  by_cases zero : tangent (2^r) z.1 z.2 = 0
  · have base : InBase (2^r) z := tangent_base hx hy hl zero
    have ord := total.unique (show Lead P (2^r+1) from ⟨lo.step (ht.trans zero),sf.ne_zero⟩)
    refine ⟨a,?_,?_⟩
    · by_cases hz : z = (1,1)
      · have v := corner hz
        simp [cost,hz,Off]
        exact Nat.pow_le_pow_left (by omega) _
      by_cases off : Off z
      · simp [cost,hz,off,base]
        apply le_trans (Nat.pow_le_pow_left (show ∑ i, a i ≤ 2^r+1 by omega) 2)
        exact le_of_eq (by ring)
      have v := line off
      simp [cost,hz,off,base]
      exact Nat.pow_le_pow_left (by omega) _
    intro i j ne A rad mi mj
    obtain ⟨h,k,eq,hk,sk,_⟩ := pair_rest hf hd e i j ne
    rw [← ord,← sk,eq,((hf i).mul (hf j)).low.first hk.low,
      (hf i).low.first (hf j).low] at sf
    apply ordinary rad mi mj (hf i) (hf j)
    intro p pi pj
    exact sf _ (dvd_mul_of_dvd_left (mul_dvd_mul pi pj) _)
  obtain ⟨L,il,dl,el⟩ := tangent_power zero
  have pow := ht.trans el
  have ord : (∑ i, a i)+c = q := total.unique ⟨lo,ht.symm ▸ zero⟩
  have pair (i j : I) (ne : i ≠ j) (hi : 0 < a i) (hj : 0 < a j) :
      a i + a j = q ∧ Off z ∧ 4 ≤ q ∧
      ∀ A : Ideal Geom, (∀ l, X l ∈ A.radical) → f i ∈ A → f j ∈ A → Spans A q := by
    obtain ⟨h,k,eq,hk,sk,ck⟩ := pair_rest hf hd e i j ne
    have sum : a i+a j+k = 2^r := sk.trans ord
    have ep : part (a i+a j+k) (f i*f j*h) = L^q := by rw [← eq,sum]; exact pow
    have s' : Squarefree (part (a i+a j+k+1) (f i*f j*h)) := by rw [← eq,sum]; exact sf
    obtain ⟨hk0,dv,sp⟩ := repeated_pair (hf i) (hf j) hk hi hj il dl ep s'
    have off : Off z := by by_contra n; have := line n; omega
    have ij : a i+a j = q := by omega
    refine ⟨ij,off,?_,ij ▸ sp⟩
    by_cases small : r = 1
    · rw [← eq,sum,hn] at dv
      rw [small] at el dv
      exact (cubic_avoid hx hy hl off el dv).elim
    exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 2 ≤ r by omega)
  by_cases has : ∃ i j, i ≠ j ∧ 0 < a i ∧ 0 < a j
  · obtain ⟨i,j,ne,hi,hj⟩ := has
    obtain ⟨ij,off,four,_⟩ := pair i j ne hi hj
    let w := fun x => if 0 < a x then q/2 else 0
    have even : 2 ∣ q := dvd_pow_self 2 hr.ne'
    have wsum : ∑ x, w x ≤ q := by
      have sub : ∑ x ∈ ({i,j} : Finset I), a x = ∑ x, a x := by
        simp [ne,ij]
        have h := sum_le_sum_of_subset (f := a) (subset_univ ({i,j} : Finset I))
        simp [ne,ij] at h
        omega
      have he : ∑ x, w x = ∑ x ∈ ({i,j} : Finset I), w x := by
        symm
        apply sum_subset (subset_univ _)
        intro x _ nx
        have ge := sum_le_sum_of_subset (f := a) (subset_univ (insert x ({i,j} : Finset I)))
        rw [sum_insert nx,sub] at ge
        simp [w,show a x = 0 by omega]
      rw [he]
      simp [w,hi,hj,ne]
      omega
    refine ⟨w,(Nat.pow_le_pow_left wsum 2).trans ?_,?_⟩
    · unfold cost
      rw [if_pos off]
      unfold q
      omega
    intro u v uv A rad mu mv
    by_cases hu : 0 < a u
    · by_cases hv : 0 < a v
      · obtain ⟨W,fw,dim,span⟩ := (pair u v uv hu hv).2.2.2 A rad mu mv
        refine ⟨W,fw,dim.trans ?_,span⟩
        simp only [w,if_pos hu,if_pos hv]
        nlinarith [show q = 2*(q/2) by omega,show 2 ≤ q/2 by omega]
      have hv' : Lead (f v) 0 := (show a v = 0 by omega) ▸ hf v
      simpa [w,hv] using ordinary rad mu mv (hf u) hv' (zero_order hv').isRelPrime_right
    have hu' : Lead (f u) 0 := (show a u = 0 by omega) ▸ hf u
    simpa [w,hu] using ordinary rad mu mv hu' (hf v) (zero_order hu').isRelPrime_left
  refine ⟨fun _ => 0,by simp,?_⟩
  intro i j ne A rad mi mj
  by_cases hi : 0 < a i
  · have hj : a j = 0 := by by_contra n; exact has ⟨i,j,ne,hi,Nat.pos_of_ne_zero n⟩
    have hj' : Lead (f j) 0 := hj ▸ hf j
    simpa using ordinary rad mi mj (hf i) hj' (zero_order hj').isRelPrime_right
  have hi' : Lead (f i) 0 := (show a i = 0 by omega) ▸ hf i
  simpa using ordinary rad mi mj hi' (hf j) (zero_order hi').isRelPrime_left

end A64390

namespace A64390
open MvPolynomial Finset

theorem jetBounds : JetBounds := by
  classical
  intro r s hr os hs _ I inst D z sing
  let m := 2^r*s+1
  let P := shift z (extendPlane (topPoly m))
  let f (i : I) := shift z (D.f i)
  obtain ⟨u,hu⟩ := D.product
  let d := shift z (extendPlane lines) * shift z (u : Geom)
  have e : P = (∏ i, f i)*d := by
    unfold P m
    rw [curve_spec,map_mul,← hu,map_mul,map_mul,map_prod]
    unfold d f
    ring
  have nz (p : Geom) (h : p ≠ 0) : shift z p ≠ 0 := fun t =>
    h ((shift_twice z p).symm.trans (by rw [t,map_zero]))
  have nd : d ≠ 0 := right_ne_zero_of_mul (e ▸ nz _ (geometric_squarefree hr
    (show 0 < s by omega)).ne_zero : (∏ i, f i)*d ≠ 0)
  obtain ⟨c,hc⟩ := lead_exists nd
  choose a ha using fun i => lead_exists (nz _ (D.irred i).ne_zero)
  have bound : (if z = (1,1) then 3 else if Off z then 0 else 1) ≤ c :=
    le_of_not_gt fun h => hc.ne (((lines_low z).right (shift z (u : Geom))) c h)
  have corner (h : z = (1,1)) : 3 ≤ c := by rwa [if_pos h] at bound
  have line (h : ¬ Off z) : 1 ≤ c := by
    rw [if_neg h] at bound
    split at bound <;> omega
  obtain ⟨hx,hy,hl⟩ := (singular_iff hr _ _).mp sing
  have ne (t : Kbar) (h : t^s = 1) : t ≠ 0 := by
    rintro rfl
    simp [zero_pow (show s ≠ 0 by omega)] at h
  obtain ⟨lo,ht,hn⟩ := taylor_top hr os sing
  obtain ⟨w,hw,hb⟩ := jet_weights (z := z) hr ha hc e (ne _ hx) (ne _ hy) (ne _ hl)
    corner line lo ht hn
  exact ⟨w,hw,fun i j h => local_shift (hb i j h)⟩

theorem factors : Factors := factors_of_jets jetBounds

end A64390

namespace A64390
open Finset Module

variable {L : Type} [Field L] [CharP L 2] [Algebra Kbar L]

noncomputable def powerField (L : Type) [Field L] [CharP L 2] (r : ℕ) : Subfield L :=
  (iterateFrobenius L 2 r).fieldRange

def ConstantCore (L : Type) [Field L] [CharP L 2] [Algebra Kbar L] : Prop :=
  ∀ x : L, (∀ r, x ∈ powerField L r) → ∃ c : Kbar, algebraMap Kbar L c = x

omit [Algebra Kbar L] in
theorem power_member (x : L) {k r : ℕ} (h : r ≤ k) : x^(2^k) ∈ powerField L r := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  exact RingHom.mem_fieldRange.mpr ⟨x^(2^n),by rw [iterateFrobenius_def,← pow_mul,
    ← pow_add,Nat.add_comm]⟩

omit [Algebra Kbar L] in
theorem strip_coeff (r : ℕ) {x : L} (h : x ∉ powerField L r) :
    ∃ D : L →ₗ[powerField L r] L, D 1 = 0 ∧ D x ≠ 0 := by
  let K := powerField L r
  have hn : x ∉ Submodule.span K ({1} : Set L) := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨a,rfl⟩
    apply h
    simpa only [Subfield.smul_def,smul_eq_mul,mul_one] using (show ((a : L) ∈ K) from a.property)
  obtain ⟨D,dn,ker⟩ := Submodule.exists_le_ker_of_notMem hn
  let E : L →ₗ[K] L := (Algebra.linearMap K L).comp D
  refine ⟨E,?_,?_⟩
  · have e : D 1 = 0 := ker (Submodule.subset_span (by simp))
    simp [E,e]
  · exact fun e => dn ((algebraMap K L).injective (e.trans (map_zero _).symm))

theorem frob_independent {I : Type} [Fintype I] {f : I → L}
    (core : ConstantCore L) (li : LinearIndependent Kbar f)
    (h : I → L) (ne : ∃ i, h i ≠ 0) :
    ∃ N : ℕ, ∀ k > N, ∑ i, h i * f i ^ (2^k) ≠ 0 := by
  classical
  suffices aux : ∀ t : Finset I, ∀ g : I → L, (∀ i ∉ t, g i = 0) → (∃ i, g i ≠ 0) →
      ∃ N : ℕ, ∀ k > N, ∑ i, g i * f i ^ (2^k) ≠ 0 from
    aux univ h (by simp) ne
  intro t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    intro g hg ng
    obtain ⟨j,hj⟩ := ng
    let a := fun i => (g j)⁻¹ * g i
    have aj : a j = 1 := inv_mul_cancel₀ hj
    have norm (k : ℕ) (e : ∑ i, g i * f i ^ (2^k) = 0) :
        ∑ i, a i * f i ^ (2^k) = 0 := by
      simp only [a,mul_assoc,← mul_sum,e,mul_zero]
    by_cases all : ∀ i r, a i ∈ powerField L r
    · choose c hc using fun i => core (a i) (all i)
      refine ⟨0,fun k _ e => ?_⟩
      choose b hb using fun i => IsAlgClosed.exists_pow_nat_eq (c i)
        (show 0 < 2^k by positivity)
      have van : ∑ i, b i • f i = 0 := by
        apply (iterateFrobenius L 2 k).injective
        rw [map_sum,map_zero]
        simp only [Algebra.smul_def,iterateFrobenius_def,mul_pow,← map_pow,hb,hc]
        exact norm k e
      have bj := Fintype.linearIndependent_iff.mp li b van j
      have z := hc j
      rw [← hb j,bj,zero_pow (by positivity),map_zero,aj] at z
      exact zero_ne_one z
    push Not at all
    obtain ⟨i,r,hi⟩ := all
    obtain ⟨D,d1,di⟩ := strip_coeff r hi
    have jt : j ∈ t := by by_contra l; exact hj (hg j l)
    have sub (i) (hn : i ∉ t.erase j) : D (a i) = 0 := by
      by_cases e : i = j
      · rw [e,aj,d1]
      have ni : i ∉ t := fun m => hn (mem_erase.mpr ⟨e,m⟩)
      simp [a,hg i ni]
    obtain ⟨N,hN⟩ := ih _ (erase_ssubset jt) (fun u => D (a u)) sub ⟨i,di⟩
    refine ⟨N+r,fun k hk e => hN k (by omega) ?_⟩
    have v := congrArg D (norm k e)
    rw [map_sum,map_zero] at v
    have sc (i) : D (a i * f i ^ (2^k)) = D (a i) * f i ^ (2^k) := by
      have u := D.map_smul (⟨_,power_member (f i) (show r ≤ k by omega)⟩ : powerField L r) (a i)
      simpa only [Subfield.smul_def,smul_eq_mul,mul_comm] using u
    simpa only [sc] using v

end A64390

namespace A64390
open Finset Module

structure Filtration (R : Type) [CommRing R] [Algebra Kbar R] where
  V : ℕ → Submodule Kbar R
  n : ℕ
  C : ℕ
  pos : 0 < n
  finite : ∀ i, FiniteDimensional Kbar (V i)
  dim : ∀ i, finrank Kbar (V i) = n*(i+1)
  mono : Monotone V
  one : 1 ∈ V 0
  mul : ∀ {i j} {x y : R}, x ∈ V i → y ∈ V j → x*y ∈ V (i+j+C)
  exhaust : ∀ x, ∃ i, x ∈ V i

namespace Filtration
variable {R : Type} [CommRing R] [IsDomain R] [Algebra Kbar R] (F : Filtration R)

theorem basis_mem (t : ℕ) :
    ∃ f : Fin (F.n*(t+1)) → R, LinearIndependent Kbar f ∧ ∀ i, f i ∈ F.V t := by
  let := F.finite t
  let b := finBasisOfFinrankEq Kbar (F.V t) (F.dim t)
  exact ⟨(F.V t).subtype ∘ b,b.linearIndependent.map' _
    (LinearMap.ker_eq_bot.mpr (F.V t).injective_subtype),fun i => (b i).property⟩

omit [IsDomain R] in
theorem pow_mem {t : ℕ} {x : R} (hx : x ∈ F.V t) (k : ℕ) :
    x^k ∈ F.V ((t+F.C)*k) := by
  induction k with
  | zero => simpa using F.one
  | succ k ih =>
    rw [pow_succ,Nat.mul_succ,← add_assoc]
    exact F.mul ih hx

omit [IsDomain R] in
theorem uniform {I : Type} [Fintype I] (g : I → R) : ∃ t, ∀ i, g i ∈ F.V t := by
  choose a h using fun i => F.exhaust (g i)
  exact ⟨univ.sup a,fun i => F.mono (le_sup (mem_univ i)) (h i)⟩

omit [IsDomain R] in
theorem dependent {I : Type} [Fintype I] {t : ℕ} (f : I → R)
    (hf : ∀ i, f i ∈ F.V t) (big : F.n*(t+1) < Fintype.card I) :
    ∃ a : I → Kbar, ∑ i, a i • f i = 0 ∧ ∃ i, a i ≠ 0 := by
  let := F.finite t
  let u : I → F.V t := fun i => ⟨f i,hf i⟩
  have h : ¬LinearIndependent Kbar f := by
    intro li
    have v : LinearIndependent Kbar u := LinearIndependent.of_comp (F.V t).subtype li
    exact big.not_ge ((F.dim t) ▸ v.fintype_card_le_finrank)
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  exact h

variable [CharP R 2]

include F in
theorem relation {I : Type} [Fintype I] (g : I → R) {r : ℕ}
    (big : 2^r < Fintype.card I) :
    ∃ h : I → R, ∑ i, h i ^ (2^r) * g i = 0 ∧ ∃ i, h i ≠ 0 := by
  obtain ⟨d,hd⟩ := F.uniform g
  let t := F.C*2^r+d+F.C+1
  obtain ⟨b,li,hb⟩ := F.basis_mem t
  have size : F.n*((t+F.C)*2^r+d+F.C+1) <
      Fintype.card (I × Fin (F.n*(t+1))) := by
    rw [Fintype.card_prod,Fintype.card_fin]
    calc
      _ < (2^r+1)*(F.n*(t+1)) := by
        have eq : (t+F.C)*2^r+d+F.C+1 = (2^r+1)*t := by unfold t; ring
        rw [eq,mul_left_comm]
        exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (by omega) F.pos) (Nat.succ_pos _)
      _ ≤ _ := Nat.mul_le_mul_right _ big
  obtain ⟨a,van,⟨i,j⟩,ne⟩ := F.dependent
    (fun p : I × Fin (F.n*(t+1)) => b p.2 ^ (2^r) * g p.1)
    (fun p => F.mul (F.pow_mem (hb p.2) _) (hd p.1)) size
  choose c hc using fun p => IsAlgClosed.exists_pow_nat_eq (a p) (show 0 < 2^r by positivity)
  refine ⟨fun i => ∑ j, c (i,j) • b j,?_,i,?_⟩
  · rw [Fintype.sum_prod_type] at van
    simp only [← iterateFrobenius_def (R := R) 2 r,map_sum,sum_mul,Algebra.smul_def]
    simp only [iterateFrobenius_def,mul_pow,← map_pow,hc,mul_assoc]
    simpa only [Algebra.smul_def] using van
  intro e
  have z := Fintype.linearIndependent_iff.mp li (fun j => c (i,j)) e j
  apply ne
  rw [← hc,z,zero_pow (by positivity)]

end Filtration
end A64390

namespace A64390
open Finset Module Polynomial

theorem const_of_alg {K : Type} [Field K] [Algebra Kbar K] {x : K}
    (hx : IsAlgebraic Kbar x) : ∃ c : Kbar, algebraMap Kbar K c = x := by
  have h := IsAlgClosed.degree_eq_one_of_irreducible Kbar (minpoly.irreducible hx.isIntegral)
  have e := minpoly.aeval Kbar x
  rw [eq_X_add_C_of_degree_eq_one h,minpoly.monic hx.isIntegral,C_1,one_mul,aeval_add,
    aeval_X,aeval_C,add_eq_zero_iff_eq_neg] at e
  exact ⟨_,(map_neg _ _).trans e.symm⟩

theorem power_family {K : Type} [Field K] [Algebra Kbar K] {x : K}
    (hx : Transcendental Kbar x) : LinearIndependent Kbar (fun i : ℕ => x^i) := by
  have h := (basisMonomials Kbar).linearIndependent.map' (aeval x).toLinearMap
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hx))
  simpa [coe_basisMonomials,Function.comp_def,← X_pow_eq_monomial] using h

namespace Filtration

variable {R L : Type} [CommRing R] [IsDomain R] [Algebra Kbar R] [Field L]
  [Algebra Kbar L] [Algebra R L] [IsScalarTower Kbar R L] [IsFractionRing R L]
  (F : Filtration R)

omit [Algebra Kbar L] [IsScalarTower Kbar R L] in
theorem scale_frac (x : L) : ∃ t a b, a ∈ F.V t ∧ b ∈ F.V t ∧
    algebraMap R L b ≠ 0 ∧ algebraMap R L a = algebraMap R L b * x := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective R x
  have ne := (map_ne_zero_iff _ (IsFractionRing.injective R L)).mpr
    (nonZeroDivisors.ne_zero hb)
  obtain ⟨u,hu⟩ := F.exhaust a
  obtain ⟨v,hv⟩ := F.exhaust b
  exact ⟨max u v,a,b,F.mono (le_max_left _ _) hu,F.mono (le_max_right _ _) hv,ne,
    (mul_div_cancel₀ _ ne).symm⟩

omit [IsDomain R] [Algebra Kbar L] [IsScalarTower Kbar R L] [IsFractionRing R L] in
theorem frac_family {x : L} {t a b} (ha : a ∈ F.V t) (hb : b ∈ F.V t)
    (he : algebraMap R L a = algebraMap R L b * x) (k j : ℕ) (hj : j ≤ k) :
    ∃ w ∈ F.V ((t+F.C)*k+F.C), algebraMap R L w = (algebraMap R L b)^k*x^j := by
  refine ⟨a^j*b^(k-j),?_,?_⟩
  · have h := F.mul (F.pow_mem ha j) (F.pow_mem hb (k-j))
    rwa [← mul_add,Nat.add_sub_of_le hj] at h
  rw [map_mul,map_pow,map_pow,he,mul_pow,mul_right_comm,← pow_add,Nat.add_sub_of_le hj]

include F in
theorem core [CharP L 2] : ConstantCore L := by
  intro x hx
  apply const_of_alg
  by_contra tr
  obtain ⟨t,a,b,ha,hb,bn,he⟩ := F.scale_frac x
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (F.n*(t+F.C)) (by decide : 1 < (2:ℕ))
  obtain ⟨y,hy⟩ := RingHom.mem_fieldRange.mp (hx r)
  rw [iterateFrobenius_def] at hy
  have yt : Transcendental Kbar y := fun h => tr (hy ▸ h.pow (2^r))
  obtain ⟨s,c,d,hc,hd,dn,ed⟩ := F.scale_frac y
  let M := 2^r
  let u := (s+F.C)*M+F.C+F.C+F.C+1
  let k := F.n*u+1
  let D := (t+F.C)*k+F.C+((s+F.C)*M+F.C)+F.C
  let v := (algebraMap R L b)^k * (algebraMap R L d)^M
  have vn : v ≠ 0 := mul_ne_zero (pow_ne_zero _ bn) (pow_ne_zero _ dn)
  have mp : 0 < M := by unfold M; positivity
  have fam (i : Fin (M*k)) : ∃ w ∈ F.V D, algebraMap R L w = v*y^i.val := by
    obtain ⟨p,hp,ep⟩ := F.frac_family ha hb he k (i.val/M)
      (Nat.le_of_lt (by rw [Nat.div_lt_iff_lt_mul mp,mul_comm k M]; exact i.isLt))
    obtain ⟨q,hq,eq⟩ := F.frac_family hc hd ed M (i.val%M) (Nat.mod_lt _ mp).le
    refine ⟨p*q,F.mul hp hq,?_⟩
    rw [map_mul,ep,eq,← hy,← pow_mul,mul_mul_mul_comm,← pow_add,Nat.div_add_mod]
  choose w hw ew using fam
  have big : F.n*(D+1) < Fintype.card (Fin (M*k)) := by
    rw [Fintype.card_fin,show D+1 = (t+F.C)*k+u by unfold D u; ring,mul_add,← mul_assoc]
    have h : F.n*(t+F.C)+1 ≤ M := hr
    have h' := Nat.mul_le_mul_right k h
    rw [add_mul,one_mul] at h'
    exact lt_of_lt_of_le (Nat.add_lt_add_left (show F.n*u < k by omega) _) h'
  obtain ⟨z,hz,i,hi⟩ := F.dependent w hw big
  have eq := congrArg (IsScalarTower.toAlgHom Kbar R L) hz
  rw [map_sum,map_zero] at eq
  simp only [map_smul,IsScalarTower.coe_toAlgHom',ew,← mul_smul_comm,← mul_sum] at eq
  exact hi (Fintype.linearIndependent_iff.mp
    ((power_family yt).comp (fun j : Fin (M*k) => j.val) Fin.val_injective)
    z ((mul_eq_zero.mp eq).resolve_left vn) i)

end Filtration
end A64390

namespace A64390.Filtration
open Finset Module

variable {R : Type} [CommRing R] [IsDomain R] [Algebra Kbar R] (F : Filtration R)

omit [IsDomain R] in
theorem interpolate (t : Finset (R →ₐ[Kbar] Kbar)) :
    ∃ d, ∀ y : ↥t → Kbar, ∃ x ∈ F.V d, ∀ i : ↥t, i.val x = y i := by
  classical
  have sep (i j : ↥t) : ∃ x : R, i.val x = 1 ∧ (j ≠ i → j.val x = 0) := by
    by_cases h : j = i
    · exact ⟨1,map_one _,fun n => (n h).elim⟩
    obtain ⟨x,ne⟩ : ∃ x, i.val x ≠ j.val x := by
      by_contra! e
      exact h (Subtype.ext (AlgHom.ext fun x => (e x).symm))
    refine ⟨(i.val x - j.val x)⁻¹ • (x - algebraMap Kbar R (j.val x)),?_,?_⟩
    · simp [inv_mul_cancel₀ (sub_ne_zero.mpr ne)]
    · simp
  choose w hw he using sep
  let e (i : ↥t) := ∏ j, w i j
  obtain ⟨d,hd⟩ := F.uniform e
  refine ⟨d,fun y => ⟨∑ i, y i • e i,(F.V d).sum_mem fun i _ => (F.V d).smul_mem _ (hd i),?_⟩⟩
  intro i
  rw [map_sum,sum_eq_single i]
  · simp [e,hw]
  · intro j _ n
    rw [map_smul,show i.val (e j) = 0 by
      rw [show e j = _ from rfl,map_prod]
      exact prod_eq_zero (mem_univ i) (he j i n.symm),smul_zero]
  simp

theorem count_zeros {a : R} {d : ℕ} (ha : a ∈ F.V d) (ne : a ≠ 0)
    (t : Finset (R →ₐ[Kbar] Kbar)) (van : ∀ x ∈ t, x a = 0) :
    t.card ≤ F.n*(d+F.C) := by
  obtain ⟨k,hk⟩ := F.interpolate t
  let W := F.V (d+k+F.C)
  let E : W →ₗ[Kbar] (↥t → Kbar) := LinearMap.pi fun i => i.val.toLinearMap.domRestrict W
  have sur : Function.Surjective E := by
    intro y
    obtain ⟨x,hx,ex⟩ := hk y
    exact ⟨⟨x,F.mono (by omega : k ≤ d+k+F.C) hx⟩,funext ex⟩
  let m : F.V k →ₗ[Kbar] W := LinearMap.codRestrict W
    ((LinearMap.mulLeft Kbar a).domRestrict (F.V k)) (fun x => F.mul ha x.property)
  have sub (x : F.V k) : m x ∈ E.ker := by
    apply LinearMap.mem_ker.mpr
    ext i
    change i.val (a*x.val) = 0
    rw [map_mul,van _ i.property,zero_mul]
  let H := m.codRestrict E.ker sub
  have inj : Function.Injective H := fun x y e =>
    Subtype.ext (mul_left_cancel₀ ne (congrArg (fun u : E.ker => u.val.val) e))
  let : FiniteDimensional Kbar W := F.finite _
  have l := LinearMap.finrank_le_finrank_of_injective inj
  have b := E.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_pi,Fintype.card_coe] at b
  change t.card + _ = finrank Kbar (F.V _) at b
  rw [F.dim] at b l
  linarith

variable [CharP R 2]

include F in
theorem eventually_nonzero {I : Type} [Fintype I] (h f : I → R)
    (ne : ∃ i, h i ≠ 0) (li : LinearIndependent Kbar f) :
    ∃ N : ℕ, ∀ k > N, ∑ i, h i * f i^(2^k) ≠ 0 := by
  let L := FractionRing R
  let E := IsScalarTower.toAlgHom Kbar R L
  have inj : Function.Injective E := IsFractionRing.injective R L
  have ln := li.map' E.toLinearMap (LinearMap.ker_eq_bot.mpr inj)
  obtain ⟨i,hi⟩ := ne
  obtain ⟨N,hN⟩ := frob_independent (F.core (L := L)) ln (E ∘ h)
    ⟨i,(map_ne_zero_iff E inj).mpr hi⟩
  refine ⟨N,fun k hk e => hN k hk ?_⟩
  simpa only [map_sum,map_mul,map_pow,map_zero,Function.comp_apply,AlgHom.toLinearMap_apply]
    using congrArg E e

theorem upper {I : Type} [Fintype I] {f : I → R} (g : I → R) {r B : ℕ}
    (li : LinearIndependent Kbar f) (hf : ∀ i, f i ∈ F.V B) (big : 2^r < Fintype.card I) :
    ∃ N D : ℕ, ∀ k > N, ∀ t : Finset (R →ₐ[Kbar] Kbar),
      (∀ x ∈ t, ∀ i, x (f i) ^ (2^(k+r)) = x (g i)) →
        t.card ≤ F.n*(B+F.C)*2^k+D := by
  obtain ⟨h,rel,ne⟩ := F.relation g big
  obtain ⟨d,hd⟩ := F.uniform h
  obtain ⟨N,hN⟩ := F.eventually_nonzero h f ne li
  refine ⟨N,F.n*(d+F.C+F.C),?_⟩
  intro k hk t twist
  have v (x) (hx : x ∈ t) : x (∑ i, h i * f i^(2^k)) = 0 := by
    apply (iterateFrobenius Kbar 2 r).injective
    rw [map_zero,map_sum,map_sum]
    have e := congrArg x rel
    rw [map_zero,map_sum] at e
    simp only [map_mul,map_pow,iterateFrobenius_def,← pow_mul,← pow_add,add_comm r k,twist x hx]
    simpa only [map_mul,map_pow] using e
  have m := (F.V (d+(B+F.C)*2^k+F.C)).sum_mem
    (t := univ) (fun i _ => F.mul (hd i) (F.pow_mem (hf i) (2^k)))
  exact (F.count_zeros m (hN k hk) t v).trans_eq (by ring)

end A64390.Filtration

namespace A64390.Filtration
open Finset Module

variable {R : Type} [CommRing R] [IsDomain R] [Algebra Kbar R] [CharP R 2]
  (F : Filtration R)

theorem uniform_upper {U : Type} (g : U → R → R)
    (orb : ∀ x : R, (Set.range fun u => g u x).Finite) (r : ℕ) :
    ∃ N D : ℕ, ∀ k > N, ∀ u, ∀ t : Finset (R →ₐ[Kbar] Kbar),
      (∀ x ∈ t, ∀ a, x a ^ (2^(k+r)) = x (g u a)) →
        t.card ≤ 2^(k+r)+F.n*F.C*2^k+D := by
  classical
  let B := 2^r / F.n
  obtain ⟨f,li,hf⟩ := F.basis_mem B
  have big : 2^r < Fintype.card (Fin (F.n*(B+1))) := by
    rw [Fintype.card_fin,mul_comm,← Nat.div_lt_iff_lt_mul F.pos]
    exact Nat.lt_succ_self _
  let S := fun i => Set.range fun u => g u (f i)
  let T := ∀ i, ↥(S i)
  let fi (i) : Fintype ↥(S i) := (orb (f i)).fintype
  choose N D h using fun v : T => F.upper (fun i => (v i).val) li hf big
  refine ⟨univ.sup N,univ.sup D,?_⟩
  intro k hk u t ht
  let v : T := fun i => ⟨g u (f i),u,rfl⟩
  have b := h v k (lt_of_le_of_lt (le_sup (mem_univ v)) hk) t (fun x hx i => ht x hx (f i))
  apply b.trans
  rw [mul_add,add_mul,pow_add,mul_comm (2^k)]
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)) _) (le_sup (mem_univ v))

include F in
theorem twist_estimate {I : Type} [Fintype I] (e : I) (g : ℕ → I → R → R)
    (orb : ∀ x : R, (Set.range fun u : ℕ × I => g u.1 u.2 x).Finite) (bad B : ℕ) :
    ∃ N : ℕ, ∀ k > N, ∀ t : Finset (R →ₐ[Kbar] Kbar),
      Fintype.card I * 2^k ≤ t.card + bad →
      (∀ x ∈ t, ∃ i, ∀ a, x a ^ (2^k) = x (g k i a)) →
      ∃ s : Finset (R →ₐ[Kbar] Kbar), B < s.card ∧ ∀ x ∈ s, ∀ a, x a ^ (2^k) = x (g k e a) := by
  classical
  let n := Fintype.card I - 1
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (n*(F.n*F.C)) (by decide : 1 < (2:ℕ))
  obtain ⟨N,D,hD⟩ := F.uniform_upper (fun u : ℕ × I => g u.1 u.2) orb r
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (bad+n*D+B) (by decide : 1 < (2:ℕ))
  refine ⟨N+m+r,?_⟩
  intro l hl t ht h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show r ≤ l by omega)
  rw [add_comm r k] at ht h ⊢
  have : Nonempty I := ⟨e⟩
  choose! i hi using h
  let err := F.n*F.C*2^k+D
  have up (j) (_ : j ≠ e) : (t.filter fun x => i x = j).card ≤ 2^(k+r) + err := by
    unfold err
    rw [← add_assoc]
    apply hD k (by omega) (k+r,j)
    intro x hx a
    obtain ⟨xt,eq⟩ := mem_filter.mp hx
    exact eq ▸ hi x xt a
  have big : bad + n * err + 1*B < 2^(k+r) := by
    have w := hm.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show m ≤ k by omega))
    have u := Nat.mul_le_mul_right (2^k) (show n*(F.n*F.C)+1 ≤ 2^r from hr)
    unfold err
    rw [pow_add]
    linarith only [w,u]
  have h' := twist_lower t i e id _ err bad 1 B ht up (by
    intro y
    apply card_le_one.mpr
    intro x hx z hz
    exact (mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm) big
  refine ⟨t.filter (fun x => i x = e),by simpa using h',?_⟩
  intro x hx a
  obtain ⟨xt,eq⟩ := mem_filter.mp hx
  exact eq ▸ hi x xt a

end A64390.Filtration

namespace A64390
open Finset

abbrev Place (R : Type) [CommRing R] [Algebra Kbar R] := R →ₐ[Kbar] Kbar

structure Cover (R G : Type) [CommRing R] [Algebra Kbar R] [Group G] where
  F : Filtration R
  X : R
  act : G →* (R ≃ₐ[Kbar] R)
  faithful : Function.Injective act
  fixed : ∀ i, act i X = X
  inv : ∀ a, (∀ i, act i a = a) → ∀ u v : Place R, u X = v X → u a = v a
  above : ∀ x : Kbar, ∃ u : Place R, u X = x
  σ : ℕ → R →+* R
  constant : ∀ k c, σ k (algebraMap Kbar R c) = algebraMap Kbar R (c^(2^k))
  base : ∀ k, σ k X = X
  finite : ∀ a, (Set.range fun k => σ k a).Finite

namespace Cover
variable {R G : Type} [CommRing R] [Algebra Kbar R] [Group G] [Fintype G]
  (C : Cover R G)

theorem transitive (u v : Place R) (h : u C.X = v C.X) :
    ∃ i, ∀ a, v a = u (C.act i a) := by
  classical
  by_contra! n
  let P := univ.image (fun i => u.comp (C.act i).toAlgHom)
  let Q := univ.image (fun i => v.comp (C.act i).toAlgHom)
  have dis (i : G) : v.comp (C.act i).toAlgHom ∉ P := by
    intro hi
    obtain ⟨j,_,e⟩ := mem_image.mp hi
    obtain ⟨a,ne⟩ := n (j*i⁻¹)
    have eq := DFunLike.congr_fun e (C.act i⁻¹ a)
    change u (C.act j (C.act i⁻¹ a)) = v (C.act i (C.act i⁻¹ a)) at eq
    rw [map_mul,AlgEquiv.mul_apply]
      at ne
    simp [map_inv] at eq ne
    exact ne eq.symm
  obtain ⟨_,interp⟩ := C.F.interpolate (P ∪ Q)
  obtain ⟨a,_,ha⟩ := interp fun x => if x.val ∈ P then 0 else 1
  let w := ∏ i, C.act i a
  have hw (i) : C.act i w = w := by
    unfold w
    rw [map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft i) _ _ fun j => by simp
  have e := C.inv w hw u v h
  unfold w at e
  rw [map_prod,map_prod,prod_eq_zero (mem_univ 1) (show u (C.act 1 a) = 0 from
    (ha ⟨_,mem_union_left Q (mem_image_of_mem _ (mem_univ 1))⟩).trans
      (if_pos (mem_image_of_mem _ (mem_univ 1))))] at e
  exact zero_ne_one (e.trans (prod_eq_one fun i _ =>
    (ha ⟨_,mem_union_right P (mem_image_of_mem _ (mem_univ i))⟩).trans (if_neg (dis i))))

theorem twisted (k : ℕ) (u : Place R) (h : u C.X ^ (2^k) = u C.X) :
    ∃ i, ∀ a, u a ^ (2^k) = u (C.σ k (C.act i a)) := by
  let F := iterateFrobeniusEquiv Kbar 2 k
  let v : Place R := {
    toRingHom := F.symm.toRingHom.comp (u.toRingHom.comp (C.σ k))
    commutes' := by
      intro c
      change F.symm (u (C.σ k (algebraMap Kbar R c))) = _
      rw [C.constant,u.commutes]
      exact F.symm_apply_apply c }
  have hv : v C.X = u C.X := by
    change F.symm (u (C.σ k C.X)) = _
    rw [C.base]
    exact F.symm_apply_eq.mpr h.symm
  obtain ⟨i,hi⟩ := C.transitive v u hv
  exact ⟨i,fun a => (congrArg F (hi a)).trans (F.apply_symm_apply _)⟩

theorem finite_twist (a : R) :
    (Set.range fun u : ℕ × G => C.σ u.1 (C.act u.2 a)).Finite := by
  apply (Set.finite_iUnion (fun g : G => C.finite (C.act g a))).subset
  rintro _ ⟨⟨k,g⟩,rfl⟩
  exact Set.mem_iUnion.mpr ⟨g,k,rfl⟩

end Cover
end A64390

namespace A64390.Cover
open Finset

variable {R G : Type} [CommRing R] [IsDomain R] [Algebra Kbar R] [Group G] [Fintype G]
  (C : Cover R G)

theorem separator : ∃ w : R, w ≠ 0 ∧ ∀ u : Place R, u w ≠ 0 →
    Function.Injective (fun i => u.comp (C.act i).toAlgHom) := by
  classical
  have h (i j : G) : ∃ a, i ≠ j → C.act i a ≠ C.act j a := by
    by_cases e : i = j
    · exact ⟨0,fun n => (n e).elim⟩
    by_contra! n
    exact e (C.faithful (AlgEquiv.ext fun a => (n a).2))
  choose a ha using h
  let d (i j : G) := if i = j then 1 else C.act i (a i j) - C.act j (a i j)
  refine ⟨∏ i, ∏ j, d i j,prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j _ => ?_,?_⟩
  · unfold d
    split
    · exact one_ne_zero
    next e => exact sub_ne_zero.mpr (ha _ _ e)
  intro u hu i j e
  by_contra n
  simp only [map_prod] at hu
  have v := prod_ne_zero_iff.mp (prod_ne_zero_iff.mp hu i (mem_univ i)) j (mem_univ j)
  rw [show d i j = _ from if_neg n,map_sub,ne_eq,sub_eq_zero] at v
  exact v (DFunLike.congr_fun e (a i j))

omit [IsDomain R] in
theorem fiber (s : Finset (Place R)) (x : Kbar) (h : ∀ u ∈ s, u C.X = x) :
    s.card ≤ Fintype.card G := by
  classical
  obtain ⟨v,hv⟩ := C.above x
  have sub : s ⊆ univ.image (fun i => v.comp (C.act i).toAlgHom) := by
    intro u hu
    obtain ⟨i,hi⟩ := C.transitive v u (hv.trans (h u hu).symm)
    exact mem_image.mpr ⟨i,mem_univ _,AlgHom.ext fun a => (hi a).symm⟩
  exact (card_le_card sub).trans (card_image_le.trans (card_univ.le))

theorem fiber_count :
    ∃ bad, ∀ s : Finset Kbar, ∃ t : Finset (Place R),
      Fintype.card G * s.card ≤ t.card + bad ∧ ∀ u ∈ t, u C.X ∈ s := by
  classical
  obtain ⟨w,ne,sep⟩ := C.separator
  obtain ⟨d,hd⟩ := C.F.exhaust w
  choose v hv using C.above
  have inj : Function.Injective v := Function.LeftInverse.injective (g := fun u : Place R => u C.X) hv
  refine ⟨Fintype.card G * (C.F.n * (d+C.F.C)),?_⟩
  intro s
  let good := s.filter fun x => v x w ≠ 0
  let bad := s.filter fun x => v x w = 0
  have size : bad.card ≤ C.F.n * (d+C.F.C) := by
    rw [← card_image_of_injective bad inj]
    apply C.F.count_zeros hd ne
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact (mem_filter.mp hx).2
  let E := fun p : G × Kbar => (v p.2).comp (C.act p.1).toAlgHom
  have val (p : G × Kbar) : E p C.X = p.2 := by
    change v p.2 (C.act p.1 C.X) = _
    rw [C.fixed,hv]
  refine ⟨(univ ×ˢ good).image E,?_,?_⟩
  · have eq : Set.InjOn E ↑((univ : Finset G) ×ˢ good) := by
      rintro ⟨i,x⟩ hx ⟨j,y⟩ _ he
      have xy : x = y := (val (i,x)).symm.trans ((congrArg (fun e : Place R => e C.X) he).trans
        (val (j,y)))
      subst y
      exact Prod.ext (sep (v x) (mem_filter.mp (mem_product.mp hx).2).2 he) rfl
    rw [card_image_iff.mpr eq,card_product,card_univ,← mul_add]
    have sum : bad.card + good.card = s.card := card_filter_add_card_filter_not _
    exact Nat.mul_le_mul_left _ (by omega)
  intro u hu
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
  rw [val]
  exact (mem_filter.mp (mem_product.mp hp).2).1

variable [CharP R 2]

theorem many (B : ℕ) :
    ∃ N : ℕ, ∀ k > N, ∀ s : Finset Kbar, s.card = 2^k → (∀ x ∈ s, x^(2^k) = x) →
      ∃ t : Finset (Place R), B < t.card ∧ ∀ u ∈ t, ∀ a, u a ^ (2^k) = u (C.σ k a) := by
  obtain ⟨bad,h⟩ := C.fiber_count
  obtain ⟨N,hN⟩ := C.F.twist_estimate (1 : G) (fun k i a => C.σ k (C.act i a))
    C.finite_twist bad B
  refine ⟨N,?_⟩
  intro k hk s hs fix
  obtain ⟨t,ht,sub⟩ := h s
  rw [hs] at ht
  simpa using hN k hk t ht fun u hu => C.twisted k u (fix _ (sub _ hu))

end A64390.Cover

namespace A64390
open Finset Polynomial

theorem ground_field {k : ℕ} (hk : 0 < k) :
    ∃ E : GaloisField 2 k →ₐ[ZMod 2] Kbar, ∃ s : Finset Kbar,
      s.card = 2^k ∧ (∀ x ∈ s, x^(2^k) = x) ∧
      ∀ x : Kbar, x^(2^k) = x → ∃ y, E y = x := by
  classical
  let K := GaloisField 2 k
  let _ : Fintype K := Fintype.ofFinite K
  let E : K →ₐ[ZMod 2] Kbar := IsAlgClosed.lift
  let s := univ.image E
  have card : Fintype.card K = 2^k := by rw [← Nat.card_eq_fintype_card,GaloisField.card 2 k hk.ne']
  have cs : s.card = 2^k := (card_image_of_injective _ E.injective).trans (card_univ.trans card)
  have fix (x) (hx : x ∈ s) : x^(2^k) = x := by
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    rw [← map_pow,← card,FiniteField.pow_card]
  refine ⟨E,s,cs,fix,?_⟩
  let p : Kbar[X] := X^(2^k)-X
  have deg : p.natDegree = 2^k := by
    rw [show p = _ from rfl,natDegree_sub_eq_left_of_natDegree_lt,natDegree_X_pow]
    rw [natDegree_X,natDegree_X_pow]
    exact one_lt_pow₀ (by decide) hk.ne'
  have np : p ≠ 0 := by intro e; rw [e,natDegree_zero] at deg; exact (by positivity : 0 < 2^k).ne deg
  have mem (x : Kbar) : x ∈ p.roots.toFinset ↔ x^(2^k) = x := by
    rw [Multiset.mem_toFinset,mem_roots np]
    simp [p,IsRoot,sub_eq_zero]
  have eq : s = p.roots.toFinset := eq_of_subset_of_card_le
    (fun x hx => (mem x).mpr (fix x hx)) (by
      rw [cs,← deg]
      exact p.roots.toFinset_card_le.trans (card_roots' p))
  intro x hx
  obtain ⟨y,_,hy⟩ := mem_image.mp (show x ∈ s by rw [eq]; exact (mem x).mpr hx)
  exact ⟨y,hy⟩

theorem map_pair {K : Type} [Field K] [Algebra (ZMod 2) K]
    (E : K →ₐ[ZMod 2] Kbar) (x y : K) (p : Plane) :
    E (atPair x y p) = atPair (E x) (E y) p := by
  have e : E.comp (atPair x y) = atPair (E x) (E y) := by
    ext i
    cases i <;> simp [atPair]
  exact DFunLike.congr_fun e p

def HasCover (p : Plane) : Prop :=
  ∃ (R G : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra Kbar R) (_ : CharP R 2)
    (_ : Group G) (_ : Fintype G) (C : Cover R G) (y z : R) (swap : Bool),
    z ≠ 0 ∧ (∀ k, C.σ k y = y) ∧ (∀ k, C.σ k z = z) ∧
      ∀ u : Place R, u z ≠ 0 →
        atPair (if swap then u y / u z else u C.X) (if swap then u C.X else u y / u z) p = 0

def CurveCovers : Prop := ∀ p : Plane, Absolute p → HasCover p

theorem growth_of_covers (covers : CurveCovers) : Growth := by
  classical
  intro p hp B
  obtain ⟨R,G,_,_,_,_,_,_,C,y,z,swap,nz,fy,fz,curve⟩ := covers p hp
  obtain ⟨d,hd⟩ := C.F.exhaust z
  let bad := C.F.n*(d+C.F.C)
  obtain ⟨N,hN⟩ := C.many (bad + Fintype.card G * B)
  refine ⟨N,?_⟩
  intro k hk
  obtain ⟨E,s,cs,fix,back⟩ := ground_field (k := k) (by omega)
  obtain ⟨t,ht,tw⟩ := hN k hk s cs fix
  let good := t.filter fun u => u z ≠ 0
  have big : Fintype.card G * B < good.card := by
    have h : (t.filter fun u => u z = 0).card ≤ bad :=
      C.F.count_zeros hd nz _ fun _ hu => (mem_filter.mp hu).2
    have e : (t.filter fun u => u z = 0).card + good.card = t.card :=
      card_filter_add_card_filter_not _
    omega
  have xs : B < (good.image fun u => u C.X).card := by
    have w := card_le_mul_card_image_of_maps_to (s := good)
      (t := good.image fun u => u C.X) (f := fun u => u C.X)
      (fun _ hu => mem_image_of_mem _ hu) (Fintype.card G)
      (fun x _ => C.fiber _ x fun _ hu => (mem_filter.mp hu).2)
    exact lt_of_not_ge fun h => big.not_ge (w.trans (Nat.mul_le_mul_left _ h))
  have point (x) (hx : x ∈ good.image fun u => u C.X) :
      ∃ a b, E a = x ∧ atPair (if swap then b else a) (if swap then a else b) p = 0 := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨ut,uz⟩ := mem_filter.mp hu
    obtain ⟨a,ea⟩ := back (u C.X) ((tw u ut _).trans (congrArg u (C.base k)))
    obtain ⟨b,eb⟩ := back (u y/u z) (by rw [div_pow,tw u ut,tw u ut,fy,fz])
    refine ⟨a,b,ea,E.injective ?_⟩
    change E _ = E 0
    rw [map_pair,map_zero,apply_ite E,apply_ite E,ea,eb]
    exact curve u uz
  choose! a b ea ok using point
  let X := good.image fun u => u C.X
  let f := fun x => (if swap then b x else a x,if swap then a x else b x)
  have inj : Set.InjOn f ↑X := by
    intro x hx y hy eq
    have e : a x = a y := by
      unfold f at eq
      by_cases h : swap = true <;> simp [h] at eq <;> tauto
    exact (ea x hx).symm.trans ((congrArg E e).trans (ea y hy))
  refine ⟨X.image f,by rw [card_image_iff.mpr inj]; exact xs,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact ok x hx

open OMA.S_oeis_a064390 in
theorem classification_of_covers (c : CurveCovers) (m : ℕ)
    (hm : 0 < m) (hp : ¬ ∃ j : ℕ, m = 2 ^ j) :
    Exceptional m ↔ ∃ i n : ℕ, m = 2 ^ i * (2 ^ n + 1) ∨ m = 2 ^ i * (4 ^ n - 2 ^ n + 1) :=
  classification (growth_of_covers c) factors m hm hp

end A64390

namespace A64390
open Finset Module Polynomial

variable {R : Type} [CommRing R] [Algebra Kbar R] [CharP R 2]

theorem normalized_filtration (V : ℕ → Submodule Kbar R) (n C : ℕ) (hn : 0 < n)
    (fin : ∀ t, FiniteDimensional Kbar (V t)) (dim : ∀ t, finrank Kbar (V t) = n*(t+1))
    (mono : Monotone V)
    (mul : ∀ {i j} {x y : R}, x ∈ V i → y ∈ V j → x*y ∈ V (i+j+C))
    (ex : ∀ x, ∃ i, x ∈ V i) (u : Place R) (b : R) (hb : b ∈ V 0) (hu : u b = 1) :
    Nonempty (Filtration R) := by
  let a := 1+b
  let T : R →ₗ[Kbar] R := LinearMap.id + u.toLinearMap.smulRight a
  have app (x) : T x = x + u x • a := rfl
  have inv (x) : T (T x) = x := by
    have ua : u a = 0 := by simp [a,hu,CharTwo.add_self_eq_zero]
    rw [app,app,map_add,map_smul,ua,smul_zero,add_zero,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have inj := Function.LeftInverse.injective (g := T) inv
  obtain ⟨d,hd⟩ := ex a
  have bound {t x} (hx : x ∈ V t) : T x ∈ V (t+d) := by
    rw [app]
    exact (V _).add_mem (mono (by omega : t ≤ t+d) hx)
      ((V _).smul_mem _ (mono (by omega : d ≤ t+d) hd))
  refine ⟨⟨fun t => (V t).map T,n,d+d+C+d,hn,fun t => ?_,fun t => ?_,
    fun _ _ h => Submodule.map_mono (mono h),⟨b,hb,?_⟩,?_,?_⟩⟩
  · let := fin t
    infer_instance
  · rw [← (Submodule.equivMapOfInjective T inj _).finrank_eq,dim]
  · rw [app,hu,one_smul,show a = 1+b from rfl,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  · rintro i j _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    refine ⟨_,?_,inv _⟩
    apply mono _ (bound (mul (bound hx) (bound hy)))
    omega
  intro x
  obtain ⟨i,h⟩ := ex (T x)
  exact ⟨i,T x,h,inv x⟩

variable [Algebra Kbar[X] R] [IsScalarTower Kbar Kbar[X] R]
  {I : Type} [Fintype I] (b : Basis I Kbar[X] R)

noncomputable def polySpace (t : ℕ) : Submodule Kbar R :=
  (Submodule.pi Set.univ (fun _ : I => degreeLT Kbar (t+1))).comap
    (b.equivFun.restrictScalars Kbar).toLinearMap

omit [CharP R 2] in
theorem polySpace_mem (t : ℕ) (x : R) :
    x ∈ polySpace b t ↔ ∀ i, (b.repr x i).natDegree ≤ t := by
  have le (a : WithBot ℕ) : a < (t : WithBot ℕ)+1 ↔ a ≤ t := by
    cases a with
    | bot => simp
    | coe v => rw [← Nat.cast_succ]; exact WithBot.coe_lt_coe.trans (Nat.lt_succ_iff.trans WithBot.coe_le_coe.symm)
  simp [polySpace,Submodule.mem_pi,mem_degreeLT,natDegree_le_iff_degree_le,le]

omit [CharP R 2] in
theorem polySpace_dim (t : ℕ) : FiniteDimensional Kbar (polySpace b t) ∧
    finrank Kbar (polySpace b t) = Fintype.card I * (t+1) := by
  let W := degreeLT Kbar (t+1)
  let e : polySpace b t ≃ₗ[Kbar] (I → W) := {
    toFun := fun x i => ⟨b.equivFun x i, x.property i (Set.mem_univ _)⟩
    invFun := fun y => ⟨b.equivFun.symm (fun i => (y i).val),by
      change ∀ i ∈ Set.univ, b.equivFun (b.equivFun.symm _) i ∈ W
      rw [LinearEquiv.apply_symm_apply]
      exact fun i _ => (y i).property⟩
    left_inv := by intro x; apply Subtype.ext; exact b.equivFun.symm_apply_apply _
    right_inv := by
      intro y
      funext i
      apply Subtype.ext
      exact congrFun (b.equivFun.apply_symm_apply (fun j => (y j).val)) i
    map_add' := by intro x y; ext i : 2; simp
    map_smul' := by
      intro c x
      funext i
      apply Subtype.ext
      exact congrFun ((b.equivFun.restrictScalars Kbar).map_smul c x.val) i }
  let e' := e.trans (LinearEquiv.piCongrRight fun _ => degreeLTEquiv Kbar (t+1))
  refine ⟨Module.Finite.of_injective e'.toLinearMap e'.injective,?_⟩
  rw [e'.finrank_eq,finrank_pi_fintype]
  simp

end A64390

namespace A64390
open Finset Module Polynomial

variable {R : Type} [CommRing R] [Algebra Kbar R] [CharP R 2]
  [Algebra Kbar[X] R] [IsScalarTower Kbar Kbar[X] R]

theorem basis_filtration {I : Type} [Fintype I] (b : Basis I Kbar[X] R) (u : Place R) :
    Nonempty (Filtration R) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, u (b i) ≠ 0 := by
    by_contra! h
    have e := congrArg u (b.sum_repr 1)
    simp [Algebra.smul_def,h] at e
  obtain ⟨c,hc⟩ := (Set.finite_range (fun p : I × I × I =>
    (b.repr (b p.1 * b p.2.1) p.2.2).natDegree)).bddAbove
  refine normalized_filtration (polySpace b) (Fintype.card I) c
    (Fintype.card_pos_iff.mpr ⟨i⟩) (fun t => (polySpace_dim b t).1)
    (fun t => (polySpace_dim b t).2) ?_ ?_ ?_ u ((u (b i))⁻¹ • b i) ?_ ?_
  · intro i j h x hx
    exact (polySpace_mem b j x).mpr fun l => ((polySpace_mem b i x).mp hx l).trans h
  · intro t s x y hx hy
    apply (polySpace_mem b _ _).mpr
    intro k
    conv_lhs => rw [← b.sum_repr x,← b.sum_repr y,sum_mul]
    simp only [Finset.mul_sum,map_sum,Finsupp.finsetSum_apply]
    apply natDegree_sum_le_of_forall_le
    intro p _
    apply natDegree_sum_le_of_forall_le
    intro q _
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,map_smul,Finsupp.smul_apply,smul_eq_mul]
    apply natDegree_mul_le.trans
    apply Nat.add_le_add
    · apply natDegree_mul_le.trans
      exact Nat.add_le_add ((polySpace_mem b t x).mp hx p) ((polySpace_mem b s y).mp hy q)
    exact hc ⟨(p,q,k),rfl⟩
  · intro x
    obtain ⟨d,hd⟩ := (Set.finite_range (fun j => (b.repr x j).natDegree)).bddAbove
    exact ⟨d,(polySpace_mem b _ x).mpr fun j => hd ⟨j,rfl⟩⟩
  · apply Submodule.smul_mem
    apply (polySpace_mem b _ _).mpr
    intro j
    rw [Basis.repr_self,Finsupp.single_apply]
    split <;> simp
  simp [inv_mul_cancel₀ hi]

theorem free_filtration [Module.Free Kbar[X] R] [Module.Finite Kbar[X] R] (u : Place R) :
    Nonempty (Filtration R) := basis_filtration (finBasis Kbar[X] R) u

end A64390

namespace A64390
open Polynomial

variable {R : Type} [CommRing R] [Algebra Kbar R] [Algebra Kbar[X] R]
  [IsScalarTower Kbar Kbar[X] R] [Module.Finite Kbar[X] R]

theorem above_exists [FaithfulSMul Kbar[X] R] (x : Kbar) :
    ∃ u : Place R, u (algebraMap Kbar[X] R X) = x := by
  let P := RingHom.ker (aeval (R := Kbar) x)
  have pm : P.IsMaximal := RingHom.ker_isMaximal_of_surjective _
    (fun y => ⟨C y,aeval_C _ _⟩)
  obtain ⟨Q,hQ,h⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := R) P
  let := Ideal.Quotient.field Q
  have : Algebra.FiniteType Kbar R := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType Kbar Kbar[X]) inferInstance
  have := finite_of_finite_type_of_isJacobsonRing Kbar (R ⧸ Q)
  let u : Place R := IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ Kbar Q)
  have mem : X-C x ∈ P := by rw [show P = _ from rfl,RingHom.mem_ker]; simp
  rw [Ideal.over_def Q P] at mem
  have van : Ideal.Quotient.mk Q (algebraMap Kbar[X] R (X-C x)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr mem
  have e : u (algebraMap Kbar[X] R (X-C x)) = 0 := by
    change (IsAlgClosed.lift : (R ⧸ Q) →ₐ[Kbar] Kbar) (Ideal.Quotient.mk Q _) = 0
    rw [van,map_zero]
  rw [map_sub,show C x = algebraMap Kbar Kbar[X] x from rfl,← IsScalarTower.algebraMap_apply Kbar Kbar[X] R,map_sub,u.commutes,
    sub_eq_zero] at e
  exact ⟨u,e⟩

theorem finite_poly_image {A B : Type} [CommRing A] [CommRing B]
    (f : ℕ → A →+* B) (h : ∀ a, (Set.range fun i => f i a).Finite) (p : A[X]) :
    (Set.range fun i => p.map (f i)).Finite := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    apply (hp.image2 (· + ·) hq).subset
    rintro _ ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,_,⟨i,rfl⟩,(Polynomial.map_add _).symm⟩
  | monomial n a =>
    apply ((h a).image fun b => monomial n b).subset
    rintro _ ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,by simp⟩

theorem integral_orbit {A B : Type} [CommRing A] [CommRing B] [IsDomain B] [Algebra A B]
    (f : ℕ → B →+* B) (h : ∀ a, (Set.range fun i => f i (algebraMap A B a)).Finite)
    (x : B) (hx : IsIntegral A x) : (Set.range fun i => f i x).Finite := by
  obtain ⟨p,mon,e⟩ := hx
  let g := fun i => (f i).comp (algebraMap A B)
  let S := Set.range fun i => p.map (g i)
  have fs : S.Finite := finite_poly_image g h p
  have roots (q : B[X]) (hq : q ∈ S) : {x | q.IsRoot x}.Finite := by
    obtain ⟨i,rfl⟩ := hq
    exact finite_setOfPred_isRoot (mon.map _).ne_zero
  apply (fs.biUnion roots).subset
  rintro _ ⟨i,rfl⟩
  refine Set.mem_biUnion ⟨i,rfl⟩ ?_
  change (p.map (g i)).eval (f i x) = 0
  rw [eval_map,← hom_eval₂,e,map_zero]

end A64390

namespace A64390
open Polynomial

theorem finite_frobenius (x : Kbar) : (Set.range fun k : ℕ => x^(2^k)).Finite := by
  apply integral_orbit (A := ZMod 2) (fun k => iterateFrobenius Kbar 2 k) _
    x (Algebra.IsIntegral.isIntegral x)
  intro a
  have e (k) : iterateFrobenius Kbar 2 k (algebraMap (ZMod 2) Kbar a) =
      algebraMap (ZMod 2) Kbar a := by
    rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) a with rfl | rfl <;> simp
  simp only [e,Set.finite_range_const]

variable {R : Type} [CommRing R] [Algebra Kbar R] [Algebra Kbar[X] R]
  [IsScalarTower Kbar Kbar[X] R] [Module.Finite Kbar[X] R] [IsDomain R]

theorem finite_lift (σ : ℕ → R →+* R)
    (c : ∀ k x, σ k (algebraMap Kbar R x) = algebraMap Kbar R (x^(2^k)))
    (h : ∀ k, σ k (algebraMap Kbar[X] R X) = algebraMap Kbar[X] R X)
    (a : R) : (Set.range fun k => σ k a).Finite := by
  apply integral_orbit (A := Kbar[X]) σ _ a (Algebra.IsIntegral.isIntegral a)
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    apply (hp.image2 (· + ·) hq).subset
    rintro _ ⟨k,rfl⟩
    exact ⟨_,⟨k,rfl⟩,_,⟨k,rfl⟩,by simp⟩
  | monomial n x =>
    apply ((finite_frobenius x).image fun y => algebraMap Kbar R y *
      (algebraMap Kbar[X] R X)^n).subset
    rintro _ ⟨k,rfl⟩
    refine ⟨_,⟨k,rfl⟩,?_⟩
    dsimp only
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,
      show C x = algebraMap Kbar Kbar[X] x from rfl,
      ← IsScalarTower.algebraMap_apply Kbar Kbar[X] R,map_mul,map_pow,map_pow (σ k),c,h,map_pow]

variable [Module.Free Kbar[X] R] [CharP R 2] [FaithfulSMul Kbar[X] R]
  {G : Type} [Group G]

theorem make_cover (ρ : G →* (R ≃ₐ[Kbar] R)) (inj : Function.Injective ρ)
    (fixed : ∀ i, ρ i (algebraMap Kbar[X] R X) = algebraMap Kbar[X] R X)
    (inv : ∀ a, (∀ i, ρ i a = a) → ∃ p, algebraMap Kbar[X] R p = a)
    (σ : ℕ → R →+* R)
    (c : ∀ k x, σ k (algebraMap Kbar R x) = algebraMap Kbar R (x^(2^k)))
    (h : ∀ k, σ k (algebraMap Kbar[X] R X) = algebraMap Kbar[X] R X) :
    ∃ C : Cover R G, C.X = algebraMap Kbar[X] R X ∧ C.σ = σ := by
  obtain ⟨u,_⟩ := above_exists (R := R) 0
  obtain ⟨F⟩ := free_filtration u
  refine ⟨⟨F,_,ρ,inj,fixed,?_,above_exists,σ,c,h,finite_lift σ c h⟩,rfl,rfl⟩
  intro a ha x y e
  obtain ⟨p,rfl⟩ := inv a ha
  clear ha
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | monomial n t =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,
      show C t = algebraMap Kbar Kbar[X] t from rfl,
      ← IsScalarTower.algebraMap_apply Kbar Kbar[X] R,map_mul,map_pow,map_mul,map_pow,
      x.commutes,y.commutes,e]

end A64390

namespace A64390
open Polynomial Module

abbrev BaseRing := Polynomial Kbar

variable {K L : Type} [Field K] [Field L] [Algebra BaseRing K] [IsFractionRing BaseRing K]
  [Algebra BaseRing L] [Algebra K L] [IsScalarTower BaseRing K L]
  [FiniteDimensional K L] [IsGalois K L]

theorem restrict_action {R : Type} [CommRing R] [Algebra BaseRing R]
    [Algebra Kbar R] [IsScalarTower Kbar BaseRing R] [Algebra R L] [IsFractionRing R L]
    [IsIntegralClosure R BaseRing L] [IsScalarTower BaseRing R L] :
    ∃ ρ : (L ≃ₐ[K] L) →* (R ≃ₐ[Kbar] R), Function.Injective ρ ∧
      (∀ i, ρ i (algebraMap BaseRing R X) = algebraMap BaseRing R X) ∧
      ∀ a, (∀ i, ρ i a = a) → ∃ p, algebraMap BaseRing R p = a := by
  let e := galRestrict BaseRing K L R
  refine ⟨(AlgEquiv.restrictScalarsHom Kbar).comp e.toMonoidHom,
    (AlgEquiv.restrictScalars_injective Kbar).comp e.injective,
    fun i => (e i).commutes X,?_⟩
  exact (Algebra.isInvariant_of_isGalois BaseRing K L R).1

noncomputable def twistPoly (k : ℕ) : BaseRing →+* BaseRing :=
  mapRingHom (iterateFrobenius Kbar 2 k)

noncomputable abbrev Integers (L : Type) [Field L] [Algebra BaseRing L] := integralClosure BaseRing L

theorem restrict_twist (σ : ℕ → L →+* L)
    (e : ∀ k p, σ k (algebraMap BaseRing L p) = algebraMap BaseRing L (twistPoly k p)) :
    ∃ τ : ℕ → (Integers L) →+* (Integers L),
      ∀ k (x : Integers L), (τ k x).val = σ k x.val := by
  have m (k) (x : Integers L) : σ k x.val ∈ Integers L :=
    IsIntegral.map_of_comp_eq (twistPoly k) (σ k) (RingHom.ext fun p => (e k p).symm)
      (show IsIntegral BaseRing x.val from x.property)
  exact ⟨fun k => ((σ k).comp (Integers L).val.toRingHom).codRestrict (Integers L) (m k),
    fun _ _ => rfl⟩

instance integers_char [CharP L 2] : CharP (Integers L) 2 where
  cast_eq_zero_iff n := by
    have inj : Function.Injective (Integers L).val := fun _ _ e => Subtype.ext e
    rw [← inj.eq_iff,map_natCast,map_zero]
    exact CharP.cast_eq_zero_iff L 2 n

include K in
theorem galois_cover [CharP L 2] [Algebra Kbar (Integers L)]
    [IsScalarTower Kbar BaseRing (Integers L)] (σ : ℕ → L →+* L)
    (e : ∀ k p, σ k (algebraMap BaseRing L p) = algebraMap BaseRing L (twistPoly k p)) :
    ∃ c : Cover (Integers L) (L ≃ₐ[K] L), c.X.val = algebraMap BaseRing L X ∧
      ∀ k (x : Integers L), (c.σ k x).val = σ k x.val := by
  let R := Integers L
  have : IsFractionRing R L :=
    IsIntegralClosure.isFractionRing_of_finite_extension BaseRing K L R
  have : IsTorsionFree BaseRing L := IsTorsionFree.trans K
  have : Module.Finite BaseRing R := IsIntegralClosure.finite BaseRing K L R
  have : Module.Free BaseRing R := IsIntegralClosure.module_free BaseRing K L R
  obtain ⟨ρ,inj,fixed,inv⟩ := restrict_action (K := K) (L := L) (R := R)
  obtain ⟨τ,hτ⟩ := restrict_twist σ e
  have t (k p) : τ k (algebraMap BaseRing R p) = algebraMap BaseRing R (twistPoly k p) := by
    apply Subtype.ext
    rw [hτ]
    exact e k p
  have con (k x) : τ k (algebraMap Kbar R x) = algebraMap Kbar R (x^(2^k)) := by
    rw [IsScalarTower.algebraMap_apply Kbar BaseRing R,
      IsScalarTower.algebraMap_apply Kbar BaseRing R,t]
    change algebraMap BaseRing R ((C x).map _) = algebraMap BaseRing R (C _)
    rw [map_C]
    rfl
  have base (k) : τ k (algebraMap BaseRing R X) = algebraMap BaseRing R X := by
    rw [t]
    simp [twistPoly]
  obtain ⟨c,hc,eq⟩ := make_cover ρ inj fixed inv τ con base
  exact ⟨c,by rw [hc]; rfl,by rw [eq]; exact hτ⟩

end A64390

namespace A64390

variable {L R : Type} [Field L] [CommRing R] [Algebra Kbar R]
  (ι : R →+* L) (u : Place R)

def Spec (a : L) (b : Kbar) : Prop :=
  ∃ c d, u d ≠ 0 ∧ ι d * a = ι c ∧ u d * b = u c

theorem Spec.add {a a' : L} {b b' : Kbar} (p : Spec ι u a b) (q : Spec ι u a' b') :
    Spec ι u (a+a') (b+b') := by
  obtain ⟨c,d,nd,e,h⟩ := p
  obtain ⟨f,g,ng,i,j⟩ := q
  refine ⟨g*c+d*f,d*g,by rw [map_mul]; exact mul_ne_zero nd ng,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,← e,← i]
    ring
  rw [map_add,map_mul,map_mul,map_mul,← h,← j]
  ring

theorem Spec.mul {a a' : L} {b b' : Kbar} (p : Spec ι u a b) (q : Spec ι u a' b') :
    Spec ι u (a*a') (b*b') := by
  obtain ⟨c,d,nd,e,h⟩ := p
  obtain ⟨f,g,ng,i,j⟩ := q
  exact ⟨c*f,d*g,by rw [map_mul]; exact mul_ne_zero nd ng,
    by rw [map_mul,map_mul,mul_mul_mul_comm,e,i],by rw [map_mul,map_mul,mul_mul_mul_comm,h,j]⟩

theorem spec_val (x : R) : Spec ι u (ι x) (u x) :=
  ⟨x,1,by simp,by simp,by simp⟩

theorem spec_pair [Algebra (ZMod 2) L] (inj : Function.Injective ι)
    {a a' : L} {b b' : Kbar} (ha : Spec ι u a b) (hb : Spec ι u a' b')
    (p : Plane) (h : atPair a a' p = 0) : atPair b b' p = 0 := by
  have e : Spec ι u (atPair a a' p) (atPair b b' p) := by
    clear h
    induction p using MvPolynomial.induction_on with
    | C r =>
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) r with rfl|rfl
      · simpa using spec_val ι u 0
      simpa using spec_val ι u 1
    | add p q hp hq => rw [map_add,map_add]; exact hp.add _ _ hq
    | mul_X p i hp =>
      rw [map_mul,map_mul]
      apply Spec.mul _ _ hp
      cases i
      · simpa [atPair] using hb
      simpa [atPair] using ha
  rw [h] at e
  obtain ⟨c,d,nd,eq,ev⟩ := e
  have ec := inj (eq.symm.trans (by rw [mul_zero,map_zero]))
  rw [ec,map_zero] at ev
  exact (mul_eq_zero.mp ev).resolve_left nd

end A64390

namespace A64390
open Finset Polynomial Module

theorem twist_comp (k j : ℕ) (p : BaseRing) :
    twistPoly k (twistPoly j p) = twistPoly (j+k) p := by
  change (p.map _).map _ = p.map _
  rw [Polynomial.map_map]
  apply congrArg (fun f => p.map f)
  ext x
  simp [iterateFrobenius_def,pow_add,pow_mul]

theorem invariant_multiple (p : BaseRing) (hp : p ≠ 0) :
    ∃ d : BaseRing, d ≠ 0 ∧ p ∣ d ∧ ∀ k, twistPoly k d = d := by
  classical
  have fin : (Set.range fun k => twistPoly k p).Finite :=
    finite_poly_image (fun k => iterateFrobenius Kbar 2 k) finite_frobenius p
  let s := fin.toFinset
  have mem (u) : u ∈ s ↔ ∃ k, twistPoly k p = u := fin.mem_toFinset
  have inj (k) : Function.Injective (twistPoly k) :=
    Polynomial.map_injective _ (iterateFrobenius Kbar 2 k).injective
  refine ⟨∏ u ∈ s, u,prod_ne_zero_iff.mpr ?_,dvd_prod_of_mem _ ?_,?_⟩
  · intro u hu
    obtain ⟨k,rfl⟩ := (mem u).mp hu
    exact (map_ne_zero_iff _ (inj k)).mpr hp
  · apply (mem p).mpr
    exact ⟨0,by simp [twistPoly]⟩
  intro k
  have e : s.image (twistPoly k) = s := by
    apply eq_of_subset_of_card_le _ (card_image_of_injective s (inj k)).ge
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    obtain ⟨j,rfl⟩ := (mem v).mp hv
    exact (mem _).mpr ⟨j+k,(twist_comp k j p).symm⟩
  rw [map_prod]
  exact (prod_image (f := fun x => x) (inj k).injOn).symm.trans
    (congrArg (fun t : Finset BaseRing => ∏ u ∈ t, u) e)

end A64390

namespace A64390
open Polynomial Module

def FieldModel (p : Plane) : Prop :=
  ∃ (K L : Type) (_ : Field K) (_ : Field L) (_ : Algebra BaseRing K)
    (_ : IsFractionRing BaseRing K) (_ : Algebra BaseRing L) (_ : Algebra K L)
    (_ : IsScalarTower BaseRing K L) (_ : FiniteDimensional K L) (_ : IsGalois K L)
    (_ : CharP L 2) (_ : Algebra (ZMod 2) L)
    (σ : ℕ → L →+* L) (y : L) (swap : Bool),
    (∀ k a, σ k (algebraMap BaseRing L a) = algebraMap BaseRing L (twistPoly k a)) ∧
    (∀ k, σ k y = y) ∧
    atPair (if swap then y else algebraMap BaseRing L X)
      (if swap then algebraMap BaseRing L X else y) p = 0

def FieldModels : Prop := ∀ p : Plane, Absolute p → FieldModel p

set_option maxHeartbeats 600000 in
theorem cover_of_field {p : Plane} (h : FieldModel p) : HasCover p := by
  classical
  obtain ⟨K,L,_,_,_,_,_,_,_,_,_,_,_,σ,y,swap,se,sy,zero⟩ := h
  let R := Integers L
  let _ : Algebra Kbar R := Algebra.compHom R (algebraMap Kbar BaseRing)
  have : IsScalarTower Kbar BaseRing R := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨c,cx,cσ⟩ := galois_cover (K := K) σ se
  have := IsLocalization.isAlgebraic K (nonZeroDivisors BaseRing)
  have : Algebra.IsAlgebraic BaseRing L := Algebra.IsAlgebraic.trans BaseRing K L
  obtain ⟨a,na,ha⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := BaseRing) y).exists_integral_multiple
  obtain ⟨d,nd,⟨b,hb⟩,fd⟩ := invariant_multiple a na
  let j := algebraMap BaseRing L
  have int : IsIntegral BaseRing (j d*y) := by
    rw [hb,map_mul,mul_right_comm]
    rw [Algebra.smul_def] at ha
    exact ha.mul (isIntegral_algebraMap)
  let Y : R := ⟨j d*y,int⟩
  let Z : R := algebraMap BaseRing R d
  have nz : j d ≠ 0 := by
    unfold j
    rw [IsScalarTower.algebraMap_apply BaseRing K L]
    exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective BaseRing K)).mpr nd)
  have fz (k) : σ k (j d) = j d := (se k d).trans (congrArg j (fd k))
  refine ⟨R,(L ≃ₐ[K] L),inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,c,Y,Z,swap,fun e => nz (congrArg Subtype.val e),
    fun k => Subtype.ext ((cσ k Y).trans ?_),fun k => Subtype.ext ((cσ k Z).trans (fz k)),?_⟩
  · change σ k (j d*y) = j d*y
    rw [map_mul,fz,sy]
  intro u uz
  let ι : R →+* L := R.val.toRingHom
  have sx : Spec ι u (j X) (u c.X) := by
    rw [show j X = ι c.X from cx.symm]
    exact spec_val _ _ _
  have ty : Spec ι u y (u Y/u Z) :=
    ⟨Y,Z,uz,rfl,mul_div_cancel₀ _ uz⟩
  apply spec_pair ι u (fun _ _ e => Subtype.ext e) _ _ p zero
  · cases swap
    · exact sx
    · exact ty
  cases swap
  · exact ty
  · exact sx

theorem growth_of_fields (fields : FieldModels) : Growth :=
  growth_of_covers fun p h => cover_of_field (fields p h)

open OMA.S_oeis_a064390 in
theorem classification_of_fields (fields : FieldModels) (m : ℕ)
    (hm : 0 < m) (hp : ¬ ∃ j : ℕ, m = 2 ^ j) :
    Exceptional m ↔ ∃ i n : ℕ, m = 2 ^ i * (2 ^ n + 1) ∨ m = 2 ^ i * (4 ^ n - 2 ^ n + 1) :=
  classification (growth_of_fields fields) factors m hm hp

end A64390

namespace A64390
open Polynomial Module

theorem lift_split {K L : Type} [Field K] [Field L] (f : K[X]) (i : K →+* L)
    (h : (f.map i).Splits) :
    ∃ φ : f.SplittingField →+* L, ∀ a, φ (algebraMap K f.SplittingField a) = i a := by
  let _ := i.toAlgebra
  let g := SplittingField.lift (L := L) f h
  exact ⟨g.toRingHom,g.commutes⟩

theorem lifted_root {K : Type} [Field K] {f : K[X]} (ir : Irreducible f)
    (y : f.SplittingField) (hy : aeval y f = 0) (t : K →+* K) (fixed : f.map t = f) :
    ∃ σ : f.SplittingField →+* f.SplittingField,
      (∀ a, σ (algebraMap K _ a) = algebraMap K _ (t a)) ∧ σ y = y := by
  let L := f.SplittingField
  let j := algebraMap K L
  have sp : (f.map (j.comp t)).Splits := by
    rw [← Polynomial.map_map,fixed]
    exact SplittingField.splits f
  obtain ⟨φ,hφ⟩ := lift_split f (j.comp t) sp
  have eq : φ.comp j = j.comp t := RingHom.ext hφ
  have ey : aeval (φ y) f = 0 := by
    change eval₂ j (φ y) f = 0
    have e : f.map (φ.comp j) = f.map j := by rw [eq,← Polynomial.map_map,fixed]
    rw [← eval_map,← e,eval_map,← hom_eval₂]
    exact (congrArg φ hy).trans (map_zero φ)
  have cr : IsConjRoot K y (φ y) :=
    (minpoly.eq_of_irreducible ir hy).symm.trans (minpoly.eq_of_irreducible ir ey)
  obtain ⟨g,hg⟩ := cr.exists_algEquiv
  exact ⟨g.toAlgHom.toRingHom.comp φ,fun a => (congrArg g (hφ a)).trans (g.commutes _),hg⟩

noncomputable abbrev FuncK := FractionRing BaseRing
noncomputable abbrev embedBase := algebraMap BaseRing FuncK

noncomputable def twistK (k : ℕ) : FuncK →+* FuncK :=
  IsFractionRing.lift (g := embedBase.comp (twistPoly k))
    ((IsFractionRing.injective BaseRing FuncK).comp
      (Polynomial.map_injective _ (iterateFrobenius Kbar 2 k).injective))

theorem twistK_base (k : ℕ) (p : BaseRing) :
    twistK k (embedBase p) = embedBase (twistPoly k p) :=
  IsFractionRing.lift_algebraMap _ _

theorem model_lift (p : Plane) (f : FuncK[X]) (swap : Bool) (ir : Irreducible f)
    (sep : f.Separable) (fixed : ∀ k, f.map (twistK k) = f)
    (value : ∀ (L : Type) [Field L] [Algebra FuncK L] [CharP L 2] [Algebra (ZMod 2) L]
      (y : L), aeval y f = 0 →
      let x := algebraMap FuncK L (embedBase X)
      atPair (if swap then y else x) (if swap then x else y) p = 0) :
    FieldModel p := by
  let L := f.SplittingField
  have gal : IsGalois FuncK L := IsGalois.of_separable_splitting_field sep
  have : IsScalarTower BaseRing FuncK L := by infer_instance
  have : CharP L 2 := by infer_instance
  let _ := ZMod.algebra L 2
  obtain ⟨y,hy⟩ := (SplittingField.splits f).exists_eval_eq_zero
    (by rw [degree_map]; exact ne_of_gt (degree_pos_of_irreducible ir))
  rw [eval_map,← aeval_def] at hy
  choose σ hs hy' using fun k => lifted_root ir y hy (twistK k) (fixed k)
  refine ⟨FuncK,L,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,gal,inferInstance,inferInstance,
    σ,y,swap,?_,hy',value L y hy⟩
  intro k a
  exact (hs k (embedBase a)).trans (congrArg (algebraMap FuncK L) (twistK_base k a))

end A64390

namespace A64390
open MvPolynomial Finset

theorem has_partial {p : Geom} (hp : Irreducible p) : ∃ i, pderiv i p ≠ 0 := by
  classical
  by_contra! h
  have even (d : Bool →₀ ℕ) (hd : d ∈ p.support) (i : Bool) : 2 ∣ d i := by
    apply (CharP.cast_eq_zero_iff Kbar 2 _).mp
    have e : coeff d (X i * pderiv i p) = (d i : Kbar) * coeff d p := by
      conv_lhs => rw [p.as_sum,map_sum,mul_sum,coeff_sum]
      simp only [monomial_Euler,← C_eq_coe_nat,C_mul_monomial,coeff_monomial]
      simp [hd]
    rw [h,mul_zero,coeff_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_right (mem_support_iff.mp hd)
  have root (d : Bool →₀ ℕ) (hd : d ∈ p.support) : ∃ z : Geom, monomial d (coeff d p) = z^2 := by
    let c := Finsupp.equivFunOnFinite.symm (fun i => d i / 2)
    have dc : c+c = d := by
      ext i
      have := even d hd i
      simp [c]
      omega
    obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (coeff d p) (by decide : 0 < 2)
    exact ⟨monomial c v,by rw [sq,monomial_mul,dc,← sq,hv]⟩
  choose! z hz using root
  have e : p = (∑ d ∈ p.support, z d)^2 := by
    conv_lhs => rw [p.as_sum]
    rw [← frobenius_def, map_sum]
    exact sum_congr rfl hz
  rw [sq] at e
  have u := hp.isUnit_or_isUnit e
  exact hp.not_isUnit (e.symm ▸ (u.elim id id).mul (u.elim id id))

end A64390

namespace A64390
open Polynomial

noncomputable def present (i : Bool) : Geom →+* BaseRing[X] :=
  MvPolynomial.eval₂Hom (C.comp C) fun j => if j = i then X else C X

noncomputable def unpack (i : Bool) : BaseRing[X] →+* Geom :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X (!i))) (MvPolynomial.X i)

theorem present_equiv (i : Bool) : ∃ e : Geom ≃+* BaseRing[X], ⇑e = present i := by
  have left : (unpack i).comp (present i) = RingHom.id Geom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [present,unpack]
    intro j
    cases i <;> cases j <;> simp [present,unpack]
  have right : (present i).comp (unpack i) = RingHom.id BaseRing[X] := by
    apply Polynomial.ringHom_ext
    · have e : ((present i).comp (unpack i)).comp C = (RingHom.id BaseRing[X]).comp C := by
        apply Polynomial.ringHom_ext
        · intro a
          simp [present,unpack]
        cases i <;> simp [present,unpack]
      exact DFunLike.congr_fun e
    simp [present,unpack]
  exact ⟨RingEquiv.ofRingHom (present i) (unpack i) right left,rfl⟩

theorem present_deriv (i : Bool) (p : Geom) :
    derivative (present i p) = present i (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [present]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p j hp =>
    rw [map_mul,derivative_mul,hp,MvPolynomial.pderiv_mul,map_add,map_mul,map_mul]
    cases i <;> cases j <;> simp [present,MvPolynomial.pderiv_X]

end A64390

namespace A64390
open Polynomial

noncomputable def project (i : Bool) : Plane →+* FuncK[X] :=
  (mapRingHom embedBase).comp ((present i).comp extendPlane)

theorem project_X (i j : Bool) :
    project i (MvPolynomial.X j) = if j = i then X else C (embedBase X) := by
  by_cases e : j = i <;> simp [project,present,extendPlane,e]

theorem project_twist (i : Bool) (k : ℕ) (p : Plane) :
    (project i p).map (twistK k) = project i p := by
  have e : (mapRingHom (twistK k)).comp (project i) = project i := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) r with rfl|rfl <;> simp
    intro j
    by_cases eq : j = i <;> simp [project_X,eq,twistK_base,twistPoly]
  exact DFunLike.congr_fun e p

theorem project_value (i : Bool) (p : Plane) (L : Type) [Field L] [Algebra FuncK L]
    [CharP L 2] [Algebra (ZMod 2) L] (y : L) :
    let x := algebraMap FuncK L (embedBase X)
    atPair (if i then y else x) (if i then x else y) p = aeval y (project i p) := by
  let x := algebraMap FuncK L (embedBase X)
  have e : (atPair (if i then y else x) (if i then x else y)).toRingHom =
      (aeval y).toRingHom.comp (project i) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) r with rfl|rfl <;> simp
    intro j
    cases i <;> cases j <;> simp [atPair,project_X,x]
  exact DFunLike.congr_fun e p

theorem fields : FieldModels := by
  intro p hp
  have ir : Irreducible (extendPlane p) := hp
  obtain ⟨i,hi⟩ := has_partial ir
  obtain ⟨e,he⟩ := present_equiv i
  have inj : Function.Injective (present i) := he ▸ e.injective
  let f := present i (extendPlane p)
  have h : Irreducible f := by
    change Irreducible (present i (extendPlane p))
    rw [← he]
    exact (MulEquiv.irreducible_iff e.toMulEquiv).mpr ir
  have df : derivative f ≠ 0 := by
    rw [show f = _ from rfl,present_deriv]
    exact (map_ne_zero_iff _ inj).mpr hi
  have prim := h.isPrimitive (by
    intro n
    have eq := eq_C_of_natDegree_eq_zero n
    exact df (by rw [eq,derivative_C]))
  have ir' : Irreducible (project i p) :=
    (prim.irreducible_iff_irreducible_map_fraction_map (K := FuncK)).mp h
  refine model_lift p (project i p) i ir' ?_ (fun k => project_twist i k p) ?_
  · apply (separable_iff_derivative_ne_zero ir').mpr
    change derivative (f.map embedBase) ≠ 0
    rw [derivative_map]
    exact (map_ne_zero_iff (mapRingHom embedBase)
      (Polynomial.map_injective _ (IsFractionRing.injective BaseRing FuncK))).mpr df
  intro L _ _ _ _ y hy
  exact (project_value i p L y).trans hy

theorem growth : Growth := growth_of_fields fields

end A64390

theorem OMA.solution : type_of% @OMA.S_oeis_a064390.main :=
  A64390.classification_of_jets A64390.growth A64390.jetBounds
