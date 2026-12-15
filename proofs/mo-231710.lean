import OMAStatements.S_mo_231710

open OMA.S_mo_231710
namespace Stability

variable {E : Type*} {A : Set E}

lemma diff_trans {s t w : Set E} (hst : (symmDiff s t).Finite)
    (htw : (symmDiff t w).Finite) : (symmDiff s w).Finite :=
  (hst.union htw).subset (symmDiff_triangle s t w)

lemma diff_finite (u v : AlmostEq A) : (symmDiff u.1 v.1).Finite :=
  diff_trans u.2 (by rw [symmDiff_comm]; exact v.2)

def carries (s t : Set E) : Set (E → E) := {f | ∀ x, x ∈ s ↔ f x ∈ t}

lemma mem_carries (g : Equiv.Perm E) (s t : Set E) :
    (g : E → E) ∈ carries s t ↔ ⇑g '' s = t := by
  have hi (x : E) : g x ∈ ⇑g '' s ↔ x ∈ s := by
    constructor
    · rintro ⟨z, hz, he⟩
      exact g.injective he ▸ hz
    · exact Set.mem_image_of_mem _
  constructor
  · intro h
    ext y
    obtain ⟨x, rfl⟩ := g.surjective y
    exact (hi x).trans (h x)
  · rintro rfl x
    exact (hi x).symm

variable [TopologicalSpace E] [DiscreteTopology E] {G : Subgroup (Equiv.Perm E)}

lemma closed_carries (s t : Set E) : IsClosed (carries s t) := by
  unfold carries
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun x =>
    (isClosed_discrete {y : E | x ∈ s ↔ y ∈ t}).preimage (show Continuous (fun f : E → E => f x) from continuous_apply x)

lemma compact_fiber (hc : ∀ e : E, IsCompactPerm {g : Equiv.Perm E | g ∈ G ∧ g e = e})
    (x y : E) : IsCompactPerm {g : Equiv.Perm E | g ∈ G ∧ g x = y} := by
  by_cases h : ∃ p ∈ G, p x = y
  · obtain ⟨p, hp, rfl⟩ := h
    let L : (E → E) → E → E := fun f z => p (f z)
    have hL : Continuous L := continuous_pi fun z =>
      (continuous_of_discreteTopology (f := (p : E → E))).comp (continuous_apply z)
    have he : coeImg {g : Equiv.Perm E | g ∈ G ∧ g x = p x} =
        L '' coeImg {g : Equiv.Perm E | g ∈ G ∧ g x = x} := by
      ext f
      constructor
      · rintro ⟨g, ⟨hg, hx⟩, rfl⟩
        refine ⟨⇑(p⁻¹ * g), ⟨p⁻¹ * g, ⟨G.mul_mem (G.inv_mem hp) hg, ?_⟩, rfl⟩, ?_⟩
        · simp [hx]
        · funext z
          simp [L]
      · rintro ⟨_, ⟨g, ⟨hg, hx⟩, rfl⟩, rfl⟩
        exact ⟨p * g, ⟨G.mul_mem hp hg, by simp [hx]⟩, rfl⟩
    unfold IsCompactPerm
    rw [he]
    exact IsCompact.image (hc x) hL
  · have he : {g : Equiv.Perm E | g ∈ G ∧ g x = y} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun g hg => h ⟨g, hg⟩
    simp [he, IsCompactPerm, coeImg]

theorem compact_edge (hc : ∀ e : E, IsCompactPerm {g : Equiv.Perm E | g ∈ G ∧ g e = e})
    {u v : AlmostEq A} (hne : u ≠ v) : IsCompactPerm (edgeStab G u v) := by
  obtain ⟨x, hx⟩ := Set.symmDiff_nonempty.mpr (show u.1 ≠ v.1 from
    fun h => hne (Subtype.ext h))
  let K := ⋃ y ∈ symmDiff u.1 v.1, coeImg {g : Equiv.Perm E | g ∈ G ∧ g x = y}
  have hK : IsCompact K := (diff_finite u v).isCompact_biUnion fun y _ =>
    compact_fiber hc x y
  let C := (carries u.1 u.1 ∩ carries v.1 v.1) ∪ (carries u.1 v.1 ∩ carries v.1 u.1)
  have hC : IsClosed C := ((closed_carries _ _).inter (closed_carries _ _)).union
    ((closed_carries _ _).inter (closed_carries _ _))
  have he : coeImg (edgeStab G u v) = K ∩ C := by
    ext f
    constructor
    · rintro ⟨g, ⟨hg, h⟩, rfl⟩
      have hi : ⇑g '' symmDiff u.1 v.1 = symmDiff u.1 v.1 := by
        rw [Set.image_symmDiff g.injective]
        rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rw [hu, hv]
        · rw [hu, hv, symmDiff_comm]
      have hy := Set.mem_image_of_mem (g : E → E) hx
      rw [hi] at hy
      refine ⟨Set.mem_iUnion₂.mpr ⟨g x, hy, g, ⟨hg, rfl⟩, rfl⟩, ?_⟩
      simpa only [C, Set.mem_union, Set.mem_inter_iff, mem_carries] using h
    · rintro ⟨hk, h⟩
      obtain ⟨y, _, g, ⟨hg, _⟩, rfl⟩ := Set.mem_iUnion₂.mp hk
      refine ⟨g, ⟨hg, ?_⟩, rfl⟩
      simpa only [C, Set.mem_union, Set.mem_inter_iff, mem_carries] using h
  unfold IsCompactPerm
  rw [he]
  exact hK.inter_right hC

end Stability

open OMA.S_mo_231710
namespace Stability

variable {E : Type*} [TopologicalSpace E] [DiscreteTopology E]
  {A : Set E} {G : Subgroup (Equiv.Perm E)}

def changes (G : Subgroup (Equiv.Perm E)) (A : Set E) : Set E :=
  {x | ∃ g ∈ G, ¬ (x ∈ A ↔ g x ∈ A)}

lemma eventually_good (hc : IsCompactPerm (G : Set (Equiv.Perm E)))
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    {x : ℕ → E} (hx : Function.Injective x) (p : Equiv.Perm E) (hp : p ∈ G) :
    ∃ n : ℕ, ∀ i ≥ n, ∀ f ∈ coeImg (G : Set (Equiv.Perm E)),
      f (x i) ∈ A ↔ p (f (x i)) ∈ A := by
  let K := coeImg (G : Set (Equiv.Perm E))
  let D := symmDiff (⇑p⁻¹ '' A) A
  have hd : D.Finite := ha _ (G.inv_mem hp)
  have hfin : (⋃ y ∈ D, (fun f : E → E => f y) '' K).Finite :=
    hd.biUnion fun y _ =>
      (IsCompact.image hc (show Continuous (fun f : E → E => f y) from
        continuous_apply y)).finite_of_discrete
  obtain ⟨n, hn⟩ := (hfin.preimage hx.injOn).bddAbove
  refine ⟨n + 1, ?_⟩
  rintro i hi _ ⟨q, hq, rfl⟩
  have hnot : q (x i) ∉ D := by
    intro hy
    have hle : i ≤ n := hn (Set.mem_iUnion₂.mpr
      ⟨q (x i), hy, ⇑q⁻¹, ⟨q⁻¹, G.inv_mem hq, rfl⟩, by simp⟩)
    exact (Nat.not_succ_le_self n) (hi.trans hle)
  have hiff : q (x i) ∈ ⇑p⁻¹ '' A ↔ p (q (x i)) ∈ A := by
    constructor
    · rintro ⟨a, ha', he⟩
      rw [← he]
      simpa using ha'
    · exact fun hy => ⟨_, hy, by simp⟩
  rw [← hiff]
  rw [show D = symmDiff (⇑p⁻¹ '' A) A from rfl, Set.mem_symmDiff] at hnot
  exact ⟨fun h => Classical.byContradiction fun h' => hnot (.inr ⟨h, h'⟩),
    fun h => Classical.byContradiction fun h' => hnot (.inl ⟨h, h'⟩)⟩

theorem finite_changes (hc : IsCompactPerm (G : Set (Equiv.Perm E)))
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite) : (changes G A).Finite := by
  by_contra hinf
  let seq := Set.Infinite.natEmbedding (changes G A) hinf
  let x : ℕ → E := fun i => (seq i).1
  have hx : Function.Injective x := Subtype.val_injective.comp seq.injective
  let K := coeImg (G : Set (Equiv.Perm E))
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  have hid : id ∈ K := ⟨1, G.one_mem, rfl⟩
  let : Nonempty K := ⟨⟨id, hid⟩⟩
  let F (n : ℕ) : Set K := {f | ∀ i ≥ n, x i ∈ A ↔ f.1 (x i) ∈ A}
  have hclosed (n : ℕ) : IsClosed (F n) := by
    unfold F
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun _ => ?_
    have he : Continuous (fun f : K => f.1 (x i)) :=
      (show Continuous (fun f : E → E => f (x i)) from continuous_apply _).comp
        continuous_subtype_val
    exact (isClosed_discrete {y : E | x i ∈ A ↔ y ∈ A}).preimage he
  have hcover : ⋃ n, F n = Set.univ := by
    refine Set.eq_univ_of_forall ?_
    rintro ⟨_, g, hg, rfl⟩
    obtain ⟨n, hn⟩ := eventually_good hc ha hx g hg
    exact Set.mem_iUnion.mpr ⟨n, fun i hi => hn i hi id hid⟩
  obtain ⟨n, ⟨_, p, hp, rfl⟩, hpF⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  have hopen : Set.univ ⊆ ⋃ m, interior (F m) := by
    rintro ⟨_, g, hg, rfl⟩ _
    let k := p * g⁻¹
    have hk : k ∈ G := G.mul_mem hp (G.inv_mem hg)
    obtain ⟨m, hm⟩ := eventually_good hc ha hx k hk
    have hl (f : K) : (fun z => k (f.1 z)) ∈ K := by
      obtain ⟨_, q, hq, rfl⟩ := f
      exact ⟨k * q, G.mul_mem hk hq, rfl⟩
    let L : K → K := fun f => ⟨_, hl f⟩
    have hL : Continuous L := by
      refine Continuous.subtype_mk (continuous_pi fun z => ?_) _
      exact (continuous_of_discreteTopology (f := (k : E → E))).comp
        ((show Continuous (fun f : E → E => f z) from continuous_apply z).comp
          continuous_subtype_val)
    refine Set.mem_iUnion.mpr ⟨max n m, mem_interior.mpr
      ⟨L ⁻¹' interior (F n), ?_, isOpen_interior.preimage hL, ?_⟩⟩
    · intro f hf i hi
      have hh : L f ∈ F n := interior_subset hf
      exact (hh i (le_trans (le_max_left _ _) hi)).trans
        (hm i (le_trans (le_max_right _ _) hi) f.1 f.2).symm
    · have he : L ⟨⇑g, g, hg, rfl⟩ = ⟨⇑p, p, hp, rfl⟩ := by
        apply Subtype.ext
        funext z
        simp [L, k]
      exact Set.mem_preimage.mpr (he.symm ▸ hpF)
  have hmono : Monotone F := fun _ _ h _ hf i hi => hf i (h.trans hi)
  obtain ⟨m, hm⟩ := isCompact_univ.elim_directed_cover (fun j => interior (F j))
    (fun _ => isOpen_interior) hopen (show Monotone (fun j => interior (F j)) from
      fun _ _ h => interior_mono (hmono h)).directed_le
  obtain ⟨g, hg, hbad⟩ := (seq m).2
  have hf : (⟨⇑g, g, hg, rfl⟩ : K) ∈ F m := interior_subset (hm (Set.mem_univ _))
  exact hbad (hf m le_rfl)

end Stability

open OMA.S_mo_231710
namespace Stability

variable {E : Type*} {A : Set E} {G : Subgroup (Equiv.Perm E)}

def Invariant (G : Subgroup (Equiv.Perm E)) (T : SimpleGraph (AlmostEq A)) : Prop :=
  ∀ g ∈ G, ∀ u v u' v' : AlmostEq A, u'.1 = ⇑g '' u.1 → v'.1 = ⇑g '' v.1 →
    T.Adj u v → T.Adj u' v'

def HasTree (G : Subgroup (Equiv.Perm E)) (A : Set E) : Prop :=
  ∃ T : SimpleGraph (AlmostEq A), T.IsTree ∧ Invariant G T

lemma fixed_of_finite_changes (h : (changes G A).Finite) :
    ∃ w : AlmostEq A, ∀ g ∈ G, ⇑g '' w.1 = w.1 := by
  let B := {x | ∀ g ∈ G, g x ∈ A}
  have hb : (symmDiff B A).Finite := by
    apply h.subset
    intro x hx
    rcases Set.mem_symmDiff.mp hx with ⟨hx, hn⟩ | ⟨hx, hn⟩
    · exact (hn (hx 1 G.one_mem)).elim
    · by_contra hh
      exact hn fun g hg => Classical.byContradiction fun h' =>
        hh ⟨g, hg, fun e => h' (e.mp hx)⟩
  refine ⟨⟨B, hb⟩, fun g hg => (mem_carries g B B).mp ?_⟩
  intro x
  constructor
  · exact fun hx p hp => hx (p * g) (G.mul_mem hp hg)
  · intro hx p hp
    simpa using hx (p * g⁻¹) (G.mul_mem hp (G.inv_mem hg))

lemma star_of_fixed (w : AlmostEq A) (hw : ∀ g ∈ G, ⇑g '' w.1 = w.1) :
    HasTree G A := by
  refine ⟨SimpleGraph.starGraph w, SimpleGraph.isTree_starGraph w, ?_⟩
  intro g hg u v u' v' hu hv hadj
  obtain ⟨hne, h⟩ := SimpleGraph.starGraph_adj.mp hadj
  apply SimpleGraph.starGraph_adj.mpr
  constructor
  · intro he
    apply hne
    exact Subtype.ext (Set.image_injective.mpr g.injective
      (hu.symm.trans ((congrArg Subtype.val he).trans hv)))
  · rcases h with rfl | rfl
    · exact Or.inl (Subtype.ext (hu.trans (hw g hg)))
    · exact Or.inr (Subtype.ext (hv.trans (hw g hg)))

lemma image_finite (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (g : Equiv.Perm E) (hg : g ∈ G) (w : AlmostEq A) :
    (symmDiff (⇑g '' w.1) A).Finite := by
  apply diff_trans _ (ha g hg)
  rw [← Set.image_symmDiff g.injective]
  exact w.2.image _

lemma tree_of_finite_orbit (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (w : AlmostEq A)
    (h : ((fun g : Equiv.Perm E => ⇑g '' w.1) '' (G : Set (Equiv.Perm E))).Finite) :
    HasTree G A := by
  let O := (fun g : Equiv.Perm E => ⇑g '' w.1) '' (G : Set (Equiv.Perm E))
  let B := ⋃ s ∈ O, s
  have hw : w.1 ⊆ B := by
    intro x hx
    exact Set.mem_iUnion₂.mpr ⟨⇑(1 : Equiv.Perm E) '' w.1,
      ⟨1, G.one_mem, rfl⟩, x, hx, rfl⟩
  have hfin : (symmDiff B w.1).Finite := by
    have hu : (⋃ s ∈ O, symmDiff s w.1).Finite := by
      apply h.biUnion
      rintro _ ⟨g, hg, rfl⟩
      exact diff_finite (A := A) ⟨_, image_finite ha g hg w⟩ w
    apply hu.subset
    intro x hx
    rcases Set.mem_symmDiff.mp hx with ⟨hx, hn⟩ | ⟨hx, hn⟩
    · obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨s, hs, .inl ⟨hxs, hn⟩⟩
    · exact (hn (hw hx)).elim
  have hmaps (g : Equiv.Perm E) (hg : g ∈ G) {x : E} (hx : x ∈ B) : g x ∈ B := by
    obtain ⟨_, ⟨p, hp, rfl⟩, y, hy, rfl⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨_, ⟨g * p, G.mul_mem hg hp, rfl⟩, y, hy, rfl⟩
  apply star_of_fixed (G := G) ⟨B, diff_trans hfin w.2⟩
  intro g hg
  apply (mem_carries g B B).mp
  exact fun x => ⟨hmaps g hg, fun hx => by simpa using hmaps g⁻¹ (G.inv_mem hg) hx⟩

variable [TopologicalSpace E] [DiscreteTopology E]

theorem tree_of_compact (hc : IsCompactPerm (G : Set (Equiv.Perm E)))
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite) : HasTree G A := by
  obtain ⟨w, hw⟩ := fixed_of_finite_changes (finite_changes hc ha)
  exact star_of_fixed w hw

theorem finish (hc : ∀ e : E, IsCompactPerm {g : Equiv.Perm E | g ∈ G ∧ g e = e})
    (h : HasTree G A) :
    ∃ T : SimpleGraph (AlmostEq A), T.IsTree ∧ Invariant G T ∧
      ∀ u v : AlmostEq A, T.Adj u v → IsCompactPerm (edgeStab G u v) := by
  obtain ⟨T, ht, hi⟩ := h
  exact ⟨T, ht, hi, fun _ _ hadj => compact_edge hc hadj.ne⟩

end Stability

namespace Stability
open SimpleGraph

variable {V W : Type*}

def attach (T : SimpleGraph V) (i : V → W) (q : W → V) : SimpleGraph W where
  Adj x y := x ≠ y ∧ (y = i (q x) ∨ x = i (q y) ∨
    (x = i (q x) ∧ y = i (q y) ∧ T.Adj (q x) (q y)))
  symm := ⟨by
    rintro x y ⟨hne, h | h | ⟨hx, hy, ha⟩⟩
    · exact ⟨hne.symm, .inr (.inl h)⟩
    · exact ⟨hne.symm, .inl h⟩
    · exact ⟨hne.symm, .inr (.inr ⟨hy, hx, ha.symm⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma project_reachable {R : SimpleGraph W} {T : SimpleGraph V} (q : W → V)
    (h : ∀ x y, R.Adj x y → T.Reachable (q x) (q y))
    {x y : W} (hr : R.Reachable x y) : T.Reachable (q x) (q y) := by
  rw [reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact .rfl
  | tail _ ha ih => exact ih.trans (h _ _ ha)

variable {i : V → W} {q : W → V} {T : SimpleGraph V}

lemma leaf_bridge (hi : Function.LeftInverse q i) (x : W) (hx : x ≠ i (q x)) :
    (attach T i q).IsBridge s(x, i (q x)) := by
  rw [isBridge_iff]
  intro h
  obtain ⟨y, hy⟩ := h.nonempty_neighborSet_left hx
  obtain ⟨ha, he⟩ := deleteEdges_adj.mp hy
  rcases ha.2 with hxy | hxy | hxy
  · exact he (by rw [hxy]; exact Set.mem_singleton _)
  · apply hx
    rw [hxy, hi]
  · exact hx hxy.1

lemma attach_tree (ht : T.IsTree) (hi : Function.LeftInverse q i) :
    (attach T i q).IsTree := by
  let R := attach T i q
  have hr (x : W) : R.Reachable x (i (q x)) := by
    by_cases hx : x = i (q x)
    · exact hx ▸ (Reachable.rfl : R.Reachable x x)
    · exact Adj.reachable (G := R) ⟨hx, Or.inl rfl⟩
  have he (a b : V) (hab : T.Adj a b) : R.Reachable (i a) (i b) := by
    apply Adj.reachable
    refine ⟨hi.injective.ne hab.ne, Or.inr (Or.inr ?_)⟩
    rw [hi a, hi b]
    exact ⟨rfl, rfl, hab⟩
  have : Nonempty W := ht.connected.nonempty.map i
  refine ⟨⟨fun x y => (hr x).trans ((project_reachable i he (ht.connected (q x) (q y))).trans
    (hr y).symm)⟩, ?_⟩
  refine isAcyclic_iff_forall_adj_isBridge.mpr ?_
  intro x y h
  rcases h with ⟨hne, hxy | hxy | ⟨hx, hy, ha⟩⟩
  · subst y
    exact leaf_bridge hi x hne
  · subst x
    rw [Sym2.eq_swap]
    exact leaf_bridge hi y hne.symm
  · have hb := isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic ha
    rw [isBridge_iff] at hb ⊢
    intro hreach
    apply hb
    refine project_reachable q ?_ hreach
    intro u v huv
    obtain ⟨h₁, h₂⟩ := deleteEdges_adj.mp huv
    rcases h₁.2 with huv | huv | ⟨hu, hv, huv⟩
    · rw [huv, hi]
    · rw [huv, hi]
    · apply Adj.reachable
      refine deleteEdges_adj.mpr ⟨huv, fun heq => h₂ ?_⟩
      rw [Set.mem_singleton_iff] at heq ⊢
      simpa only [Sym2.map_mk, ← hu, ← hv, ← hx, ← hy] using congrArg (Sym2.map i) heq

end Stability

open OMA.S_mo_231710
namespace Stability

variable {H V W : Type*} [Group H]

theorem choose_equivariant [MulAction H W] [MulAction H V]
    (h : ∀ x : W, ∃ y : V, ∀ g : H, g • x = x → g • y = y) :
    ∃ q : W → V, ∀ g : H, ∀ x, q (g • x) = g • q x := by
  let s := MulAction.orbitRel H W
  let r (x : W) := (Quotient.mk s x).out
  have hr (g : H) (x : W) : r (g • x) = r x :=
    congrArg Quotient.out (show Quotient.mk s (g • x) = Quotient.mk s x from
      Quotient.sound ⟨g, rfl⟩)
  have ht (x : W) : ∃ g : H, g • r x = x :=
    Quotient.exact (Quotient.out_eq (Quotient.mk s x)).symm
  choose t ht using ht
  choose w hw using h
  refine ⟨fun x => t x • w (r x), ?_⟩
  intro g x
  change t (g • x) • w (r (g • x)) = g • t x • w (r x)
  rw [hr, ← mul_smul, eq_comm, ← inv_smul_eq_iff, ← mul_smul]
  apply hw
  rw [mul_smul, inv_smul_eq_iff, mul_smul, ht, ← hr g x, ht]

theorem tree_extension [MulAction H W] [MulAction H V]
    {T : SimpleGraph V} (ht : T.IsTree)
    (ha : ∀ g : H, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y))
    (i : V → W) (hi : Function.Injective i) (he : ∀ g : H, ∀ x, i (g • x) = g • i x)
    (hf : ∀ x : W, ∃ y : V, ∀ g : H, g • x = x → g • y = y) :
    ∃ R : SimpleGraph W, R.IsTree ∧ ∀ g : H, ∀ x y, R.Adj x y → R.Adj (g • x) (g • y) := by
  classical
  obtain ⟨p, hp⟩ := choose_equivariant hf
  let q (x : W) := if h : ∃ y, i y = x then h.choose else p x
  have hq : Function.LeftInverse q i := by
    intro v
    have h : ∃ y, i y = i v := ⟨_, rfl⟩
    exact (dif_pos h).trans (hi h.choose_spec)
  have hm (g : H) (x : W) : q (g • x) = g • q x := by
    by_cases h : ∃ y, i y = x
    · obtain ⟨y, rfl⟩ := h
      rw [← he, hq, hq]
    · have h' : ¬∃ y, i y = g • x := by
        rintro ⟨y, hy⟩
        exact h ⟨g⁻¹ • y, by rw [he, hy, inv_smul_smul]⟩
      simp only [q, dif_neg h', dif_neg h, hp]
  refine ⟨attach T i q, attach_tree ht hq, ?_⟩
  intro g x y h
  refine ⟨(MulAction.injective g).ne h.1, ?_⟩
  rw [hm, hm, he, he]
  rcases h.2 with hxy | hxy | ⟨hx, hy, hxy⟩
  · exact Or.inl (congrArg (g • ·) hxy)
  · exact Or.inr (Or.inl (congrArg (g • ·) hxy))
  · exact Or.inr (Or.inr ⟨congrArg (g • ·) hx, congrArg (g • ·) hy, ha g _ _ hxy⟩)

variable {E : Type*} {A : Set E} {G : Subgroup (Equiv.Perm E)}

abbrev vertexAction (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite) :
    MulAction G (AlmostEq A) where
  smul g w := ⟨_, image_finite ha g.1 g.2 w⟩
  one_smul w := Subtype.ext (Set.image_id w.1)
  mul_smul g h w := Subtype.ext (Set.image_image (⇑g.1) (⇑h.1) w.1).symm

theorem transfer [MulAction G V] (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    {T : SimpleGraph V} (ht : T.IsTree)
    (hinv : ∀ g : G, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y))
    (i : V → AlmostEq A) (hi : Function.Injective i)
    (he : ∀ g : G, ∀ x, (i (g • x)).1 = ⇑g.1 '' (i x).1)
    (hf : ∀ w : AlmostEq A, ∃ y : V, ∀ g : G, ⇑g.1 '' w.1 = w.1 → g • y = y) :
    HasTree G A := by
  let := vertexAction ha
  obtain ⟨R, htR, hr⟩ := tree_extension ht hinv i hi
    (fun g x => Subtype.ext (he g x)) (fun w => by
      obtain ⟨y, hy⟩ := hf w
      exact ⟨y, fun g h => hy g (congrArg Subtype.val h)⟩)
  refine ⟨R, htR, ?_⟩
  intro g hg u v u' v' hu hv huv
  rw [show u' = (⟨g, hg⟩ : G) • u from Subtype.ext hu,
    show v' = (⟨g, hg⟩ : G) • v from Subtype.ext hv]
  exact hr _ _ _ huv

end Stability

open OMA.S_mo_231710
namespace Stability

variable {E V : Type*} {A : Set E} {G : Subgroup (Equiv.Perm E)}
  {T : SimpleGraph V} {π : E → V} {R : ℕ} {b : V → AlmostEq A}

lemma far_agreement
    (hb : ∀ x y, T.Adj x y → ∀ e ∈ symmDiff (b x).1 (b y).1, T.dist (π e) x ≤ R)
    {x y : V} (p : T.Walk x y) (e : E) (h : R + p.length < T.dist (π e) y) :
    e ∈ (b x).1 ↔ e ∈ (b y).1 := by
  induction p with
  | nil => exact Iff.rfl
  | @cons u v w h₁ p ih =>
    rw [SimpleGraph.Walk.length_cons] at h
    have hd : R < T.dist (π e) u := by
      have ht := (h₁.reachable.trans p.reachable).dist_triangle_right (π e)
      have hl := SimpleGraph.dist_le (SimpleGraph.Walk.cons h₁ p)
      rw [SimpleGraph.Walk.length_cons] at hl
      omega
    refine Iff.trans ?_ (ih (by omega))
    constructor
    · exact fun hu => Classical.byContradiction fun hv =>
        hd.not_ge (hb u v h₁ e (.inl ⟨hu, hv⟩))
    · exact fun hv => Classical.byContradiction fun hu =>
        hd.not_ge (hb u v h₁ e (.inr ⟨hv, hu⟩))

lemma distinguish
    (ht : T.Connected)
    (hb : ∀ x y, T.Adj x y → ∀ e ∈ symmDiff (b x).1 (b y).1, T.dist (π e) x ≤ R)
    {M : V → Set E} {r : V → ℕ}
    (hbound : ∀ x, ∀ e ∈ M x, T.dist (π e) x ≤ r x)
    (hfar : ∀ x y, x ≠ y → R < r x → ∃ e ∈ M x,
      T.dist (π e) y = r x + T.dist x y)
    {x y : V} (hne : x ≠ y) (hr : R < r x) (hle : r y ≤ r x) :
    symmDiff (M x) (b x).1 ≠ symmDiff (M y) (b y).1 := by
  obtain ⟨e, hx, he⟩ := hfar x y hne hr
  obtain ⟨p, hp⟩ := ht.exists_walk_length_eq_dist x y
  have hpos := ht.pos_dist_of_ne hne
  have hy : e ∉ M y := by
    intro h
    have := hbound y e h
    omega
  have hh := far_agreement hb p e (by omega)
  intro heq
  have he' := Set.ext_iff.mp heq e
  simp only [Set.mem_symmDiff, hx, hy, hh] at he'
  tauto

theorem marked_transfer [MulAction G V]
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (ht : T.IsTree) (hinv : ∀ g : G, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y))
    (hf : ∀ w : AlmostEq A, ∃ y : V, ∀ g : G, ⇑g.1 '' w.1 = w.1 → g • y = y)
    (he : ∀ g : G, ∀ x, (b (g • x)).1 = ⇑g.1 '' (b x).1)
    (hb : ∀ x y, T.Adj x y → ∀ e ∈ symmDiff (b x).1 (b y).1, T.dist (π e) x ≤ R)
    {M : V → Set E} {r : V → ℕ} (hm : ∀ x, (M x).Finite)
    (hM : ∀ g : G, ∀ x, M (g • x) = ⇑g.1 '' M x)
    (hbound : ∀ x, ∀ e ∈ M x, T.dist (π e) x ≤ r x)
    (hfar : ∀ x y, x ≠ y → R < r x → ∃ e ∈ M x,
      T.dist (π e) y = r x + T.dist x y)
    (hsmall : ∀ x, r x ≤ R → M x = ∅)
    (hsep : ∀ x y, r x ≤ R → r y ≤ R → b x = b y → x = y) :
    HasTree G A := by
  have hfin (x : V) : (symmDiff (symmDiff (M x) (b x).1) A).Finite := by
    apply diff_trans _ (b x).2
    rw [symmDiff_symmDiff_cancel_right]
    exact hm x
  let i (x : V) : AlmostEq A := ⟨_, hfin x⟩
  refine transfer ha ht hinv i ?_ ?_ hf
  · intro x y h
    have hi : symmDiff (M x) (b x).1 = symmDiff (M y) (b y).1 := congrArg Subtype.val h
    by_contra hne
    have hn (hx : R < r x) (hl : r y ≤ r x) :=
      distinguish ht.connected hb hbound hfar hne hx hl hi
    have hn' (hy : R < r y) (hl : r x ≤ r y) :=
      distinguish ht.connected hb hbound hfar (Ne.symm hne) hy hl hi.symm
    have hxy : r x ≤ R ∧ r y ≤ R := by
      rcases le_total (r x) (r y) with hle | hle
      · have hy := le_of_not_gt fun hgt => hn' hgt hle
        exact ⟨hle.trans hy, hy⟩
      · have hx := le_of_not_gt fun hgt => hn hgt hle
        exact ⟨hx, hle.trans hx⟩
    obtain ⟨hx, hy⟩ := hxy
    apply hne
    apply hsep x y hx hy
    apply Subtype.ext
    rw [hsmall x hx, hsmall y hy] at hi
    exact symmDiff_right_injective ∅ hi
  · intro g x
    change symmDiff (M (g • x)) (b (g • x)).1 = ⇑g.1 '' symmDiff (M x) (b x).1
    rw [hM, he, Set.image_symmDiff g.1.injective]

end Stability

open OMA.S_mo_231710
namespace Stability
open SimpleGraph

def axis : SimpleGraph ℤ where
  Adj m n := m + 1 = n ∨ n + 1 = m
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by intro x h; omega⟩

lemma axis_bridge (a : ℤ) : axis.IsBridge s(a, a + 1) := by
  rw [isBridge_iff, reachable_iff_reflTransGen]
  intro h
  have aux (b : ℤ) (hp : Relation.ReflTransGen
      (axis.deleteEdges {s(a, a + 1)}).Adj a b) : b ≤ a := by
    induction hp with
    | refl => exact le_rfl
    | @tail u v _ ha ih =>
      obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp ha
      change u + 1 = v ∨ v + 1 = u at hadj
      by_contra hn
      have hu : u = a := by omega
      have hv : v = a + 1 := by omega
      exact hne (by rw [hu, hv]; exact Set.mem_singleton _)
  exact (by have := aux _ h; omega)

lemma axis_tree : axis.IsTree := by
  refine ⟨(connected_iff_exists_forall_reachable axis).mpr ⟨0, ?_⟩,
    isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
  · intro n
    induction n using Int.induction_on with
    | zero => exact .rfl
    | succ n ih => exact ih.trans (Adj.reachable (Or.inl (by omega)))
    | pred n ih => exact ih.trans (Adj.reachable (Or.inr (by omega)))
  · intro x y h
    rcases h with h | h
    · rw [← h]
      exact axis_bridge x
    · rw [← h, Sym2.eq_swap]
      exact axis_bridge y

variable {E : Type*} {A : Set E} {G : Subgroup (Equiv.Perm E)}

abbrev translations (χ : G → ℤ) (hm : ∀ g h, χ (g * h) = χ g + χ h) :
    MulAction G ℤ where
  smul g z := χ g + z
  one_smul z := by
    have h := hm 1 1
    rw [one_mul] at h
    change χ 1 + z = z
    omega
  mul_smul g h z := by
    change χ (g * h) + z = χ g + (χ h + z)
    rw [hm, add_assoc]

theorem tree_from_character (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (χ : G → ℤ) (hm : ∀ g h, χ (g * h) = χ g + χ h) (hs : Function.Surjective χ)
    (w : AlmostEq A) (hw : ∀ g : G, χ g = 0 → ⇑g.1 '' w.1 = w.1)
    (hf : ∀ x : AlmostEq A, ∀ g : G, ⇑g.1 '' x.1 = x.1 → χ g = 0) :
    HasTree G A := by
  let tr := translations χ hm
  let act := vertexAction ha
  choose s hs using hs
  have hdiff (g h : G) : χ (g⁻¹ * h) = χ h - χ g := by
    have hh := hm g (g⁻¹ * h)
    rw [mul_inv_cancel_left] at hh
    omega
  have heq (g h : G) : g • w = h • w ↔ χ g = χ h := by
    rw [eq_comm, ← inv_smul_eq_iff, ← mul_smul]
    constructor
    · intro h'
      have hh := hf w (g⁻¹ * h) (congrArg Subtype.val h')
      rw [hdiff] at hh
      omega
    · intro h'
      exact Subtype.ext (hw _ (by rw [hdiff, h', sub_self]))
  let i : ℤ → AlmostEq A := fun n => s n • w
  refine transfer ha axis_tree ?_ i ?_ ?_ ?_
  · intro g x y h
    change x + 1 = y ∨ y + 1 = x at h
    change χ g + x + 1 = χ g + y ∨ χ g + y + 1 = χ g + x
    omega
  · intro x y h
    simpa only [hs] using (heq (s x) (s y)).mp h
  · intro g x
    have h : s (χ g + x) • w = g • s x • w := by
      rw [← mul_smul, heq, hm, hs, hs]
    exact congrArg Subtype.val h
  · intro x
    refine ⟨0, fun g hg => ?_⟩
    change χ g + 0 = 0
    rw [hf x g hg, add_zero]

end Stability

open OMA.S_mo_231710
namespace Stability

variable {E : Type*} {A : Set E} {G K : Subgroup (Equiv.Perm E)}

lemma finite_orbit_of_changes (h : (changes K A).Finite) :
    ((fun p : Equiv.Perm E => ⇑p '' A) '' (K : Set (Equiv.Perm E))).Finite := by
  apply (h.powerset.image (fun s => symmDiff s A)).subset
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨symmDiff (⇑p '' A) A, ?_, symmDiff_symmDiff_cancel_right _ _⟩
  intro x hx
  refine ⟨p⁻¹, K.inv_mem hp, ?_⟩
  rw [p.image_eq_preimage_symm, Set.mem_symmDiff, Set.mem_preimage] at hx
  rintro he
  exact hx.elim (fun h' => h'.2 (he.mpr h'.1)) (fun h' => h'.2 (he.mp h'.1))

lemma chi_zpow {H : Type*} [Group H] (χ : H → ℤ)
    (hm : ∀ g h, χ (g * h) = χ g + χ h) (g : H) (j : ℤ) :
    χ (g ^ j) = χ g * j := by
  have h1 : χ 1 = 0 := by simpa using (hm 1 1).symm
  have hinv : χ g⁻¹ = -χ g := by
    have h := hm g⁻¹ g
    rw [inv_mul_cancel, h1] at h
    omega
  induction j using Int.induction_on with
  | zero => simp [h1]
  | succ n ih => rw [zpow_add, zpow_one, hm, ih, mul_add, mul_one]
  | pred n ih => rw [zpow_sub_one, hm, hinv, ih, mul_sub, mul_one, sub_eq_add_neg]

variable [TopologicalSpace E] [DiscreteTopology E]

theorem compact_by_cyclic (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (χ : G → ℤ) (hm : ∀ g h, χ (g * h) = χ g + χ h) (hs : Function.Surjective χ)
    (hle : K ≤ G) (hk : ∀ g : G, g.1 ∈ K ↔ χ g = 0)
    (hc : IsCompactPerm (K : Set (Equiv.Perm E))) : HasTree G A := by
  by_cases hf : ∀ x : AlmostEq A, ∀ g : G, ⇑g.1 '' x.1 = x.1 → χ g = 0
  · obtain ⟨w, hw⟩ := fixed_of_finite_changes (finite_changes hc
      (A := A) (fun g hg => ha g (hle hg)))
    exact tree_from_character ha χ hm hs w (fun g hg => hw _ ((hk g).mpr hg)) hf
  push Not at hf
  obtain ⟨w, g, hg, hn⟩ := hf
  have hw (p : Equiv.Perm E) (hp : p ∈ K) : (symmDiff (⇑p '' w.1) w.1).Finite :=
    diff_finite (A := A) ⟨_, image_finite ha p (hle hp) w⟩ w
  have ho := finite_orbit_of_changes (finite_changes hc hw)
  let O := (fun p : Equiv.Perm E => ⇑p '' w.1) '' (K : Set (Equiv.Perm E))
  choose s hs using hs
  apply tree_of_finite_orbit ha w
  have hu : (⋃ j ∈ Set.Ico (0 : ℤ) |χ g|,
      (fun B => ⇑(s j).1 '' B) '' O).Finite :=
    (Set.finite_Ico _ _).biUnion fun _ _ => ho.image _
  apply hu.subset
  rintro _ ⟨p, hp, rfl⟩
  let b : G := ⟨p, hp⟩
  let r := χ b % χ g
  let d := χ b / χ g
  let k := (s r)⁻¹ * b * (g ^ d)⁻¹
  have he : s r * (k * g ^ d) = b := by simp [k]
  have hmem : k.1 ∈ K := by
    apply (hk k).mpr
    have h := congrArg χ he
    rw [hm, hm, hs, chi_zpow χ hm] at h
    have hdiv : r + χ g * d = χ b := Int.emod_add_mul_ediv _ _
    omega
  have hr : r ∈ Set.Ico (0 : ℤ) |χ g| := ⟨Int.emod_nonneg _ hn, Int.emod_lt_abs _ hn⟩
  refine Set.mem_iUnion₂.mpr ⟨r, hr, ⇑k.1 '' w.1, ⟨k.1, hmem, rfl⟩, ?_⟩
  let := vertexAction ha
  have hpow : (g ^ d) • w = w :=
    MulAction.mem_fixedBy_zpow (g := g) (a := w) (Subtype.ext hg) d
  have hact : s r • k • w = b • w := by
    calc
      _ = s r • k • (g ^ d) • w := by rw [hpow]
      _ = b • w := by rw [← mul_smul k, ← mul_smul, he]
  exact congrArg Subtype.val hact

end Stability

open OMA.S_mo_231710
namespace Stability

variable {E : Type*} {G : Subgroup (Equiv.Perm E)}

def pointGroup (G : Subgroup (Equiv.Perm E)) (e : E) : Subgroup (Equiv.Perm E) where
  carrier := {p | p ∈ G ∧ p e = e}
  one_mem' := ⟨G.one_mem, rfl⟩
  mul_mem' := fun {_ _} h k => ⟨G.mul_mem h.1 k.1, by rw [Equiv.Perm.mul_apply, k.2, h.2]⟩
  inv_mem' := fun {p} h => ⟨G.inv_mem h.1, p.injective (by simp [h.2])⟩

def suborbit (G : Subgroup (Equiv.Perm E)) (e x : E) : Set E :=
  {y | ∃ p ∈ pointGroup G e, p x = y}

def approx (G : Subgroup (Equiv.Perm E)) (f : E → E) : Prop :=
  ∀ F : Set E, F.Finite → ∃ p ∈ G, ∀ x ∈ F, p x = f x

def completion (G : Subgroup (Equiv.Perm E)) : Subgroup (Equiv.Perm E) where
  carrier := {g | approx G g}
  one_mem' := fun _ _ => ⟨1, G.one_mem, fun _ _ => rfl⟩
  mul_mem' := by
    intro g h hg hh F hF
    obtain ⟨p, hp, he⟩ := hg (⇑h '' F) (hF.image _)
    obtain ⟨q, hq, hd⟩ := hh F hF
    refine ⟨p * q, G.mul_mem hp hq, ?_⟩
    intro x hx
    rw [Equiv.Perm.mul_apply, hd x hx]
    exact he _ (Set.mem_image_of_mem _ hx)
  inv_mem' := by
    intro g hg F hF
    obtain ⟨p, hp, he⟩ := hg (⇑g⁻¹ '' F) (hF.image _)
    refine ⟨p⁻¹, G.inv_mem hp, fun x hx => p.injective ?_⟩
    rw [he _ (Set.mem_image_of_mem _ hx)]
    simp

lemma le_completion (G : Subgroup (Equiv.Perm E)) : G ≤ completion G :=
  fun p hp _ _ => ⟨p, hp, fun _ _ => rfl⟩

lemma approx_point {e : E} {f : E → E} (hf : approx G f) (he : f e = e) :
    approx (pointGroup G e) f := by
  intro F hF
  obtain ⟨p, hp, ha⟩ := hf (insert e F) (hF.insert e)
  exact ⟨p, ⟨hp, (ha e (Set.mem_insert _ _)).trans he⟩,
    fun x hx => ha x (Set.mem_insert_of_mem _ hx)⟩

lemma approx_bijective {e : E} (ho : ∀ x, (suborbit G e x).Finite)
    {f : E → E} (hf : approx (pointGroup G e) f) : Function.Bijective f := by
  constructor
  · intro x y hxy
    obtain ⟨p, _, h⟩ := hf {x, y} (Set.toFinite _)
    exact p.injective (by rw [h x (by simp), h y (by simp), hxy])
  · intro y
    obtain ⟨p, hp, h⟩ := hf _ (ho y)
    have hy : p⁻¹ y ∈ suborbit G e y := ⟨p⁻¹, (pointGroup G e).inv_mem hp, rfl⟩
    exact ⟨p⁻¹ y, by rw [← h _ hy]; simp⟩

variable [TopologicalSpace E] [DiscreteTopology E]

lemma approx_closure {S : Set (Equiv.Perm E)} (hS : ∀ g ∈ S, g ∈ completion G)
    {f : E → E} (hf : f ∈ closure (coeImg S)) : approx G f := by
  intro F hF
  let U := ⋂ x ∈ F, {p : E → E | p x = f x}
  have hu : IsOpen U := hF.isOpen_biInter fun x _ =>
    (isOpen_discrete {f x}).preimage (show Continuous (fun p : E → E => p x)
      from continuous_apply x)
  obtain ⟨_, hh, g, hg, rfl⟩ :=
    mem_closure_iff.mp hf U hu (Set.mem_iInter₂.mpr fun _ _ => rfl)
  obtain ⟨p, hp, he⟩ := hS g hg F hF
  exact ⟨p, hp, fun x hx => (he x hx).trans (Set.mem_iInter₂.mp hh x hx)⟩

lemma closed_completion (G : Subgroup (Equiv.Perm E)) : IsClosedPerm (completion G) :=
  fun _ h => approx_closure (fun _ hg => hg) h

lemma compact_completion {e : E} (ho : ∀ x, (suborbit G e x).Finite) :
    IsCompactPerm {p : Equiv.Perm E | p ∈ completion G ∧ p e = e} := by
  let S := {p : Equiv.Perm E | p ∈ completion G ∧ p e = e}
  have hs (p : Equiv.Perm E) (hp : p ∈ S) : p ∈ completion (pointGroup G e) :=
    approx_point hp.1 hp.2
  have hc : IsClosed (coeImg S) := by
    apply isClosed_of_closure_subset
    intro f hf
    have ha := approx_closure hs hf
    let p := Equiv.ofBijective f (approx_bijective ho ha)
    obtain ⟨q, hq, he⟩ := ha {e} (Set.finite_singleton _)
    have hp : p e = e := (he e (Set.mem_singleton _)).symm.trans hq.2
    exact ⟨p, ⟨fun F hF => by
      obtain ⟨g, hg, hh⟩ := ha F hF
      exact ⟨g, hg.1, hh⟩, hp⟩, rfl⟩
  apply (Pi.isCompact_iff_of_isClosed hc).mpr
  intro x
  apply Set.Finite.isCompact
  apply (ho x).subset
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  obtain ⟨q, hq, he⟩ := hs p hp {x} (Set.finite_singleton _)
  exact ⟨q, hq, he x (Set.mem_singleton _)⟩

end Stability

open OMA.S_mo_231710
namespace Stability

universe u
variable {E : Type*} {A : Set E} {G : Subgroup (Equiv.Perm E)}

lemma finite_defect_of_approx {K : Subgroup (Equiv.Perm E)}
    (hc : (changes K A).Finite) (p : Equiv.Perm E) (hp : p ∈ completion K) :
    (symmDiff (⇑p '' A) A).Finite := by
  apply hc.subset
  intro x hx
  obtain ⟨q, hq, he⟩ := (completion K).inv_mem hp {x} (Set.finite_singleton _)
  refine ⟨q, hq, ?_⟩
  rw [he x (Set.mem_singleton _)]
  rw [p.image_eq_preimage_symm, Set.mem_symmDiff, Set.mem_preimage] at hx
  intro h
  exact hx.elim (fun h' => h'.2 (h.mpr h'.1)) (fun h' => h'.2 (h.mp h'.1))

lemma completion_preserves (hm : ∀ e, (changes (pointGroup G e) A).Finite)
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (p : Equiv.Perm E) (hp : p ∈ completion G) : (symmDiff (⇑p '' A) A).Finite := by
  cases isEmpty_or_nonempty E with
  | inl _ => exact Set.toFinite _
  | inr h =>
    obtain ⟨e⟩ := h
    obtain ⟨q, hq, he⟩ := hp {e} (Set.finite_singleton _)
    have hqe : (q⁻¹ * p) e = e := by
      rw [Equiv.Perm.mul_apply, ← he e (Set.mem_singleton _)]
      simp
    have hq' := (completion G).mul_mem ((completion G).inv_mem (le_completion G hq)) hp
    have h := finite_defect_of_approx (hm e) (q⁻¹ * p) (approx_point hq' hqe)
    have hi := h.image (q : E → E)
    rw [Set.image_symmDiff q.injective] at hi
    have heq : ⇑q '' (⇑(q⁻¹ * p) '' A) = ⇑p '' A := by
      rw [Set.image_image]
      simp
    rw [heq] at hi
    exact diff_trans hi (ha q hq)

lemma point_conditions [TopologicalSpace E] [DiscreteTopology E]
    (hc : ∀ e : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p e = e})
    (ha : ∀ p ∈ G, (symmDiff (⇑p '' A) A).Finite) :
    (∀ e x, (suborbit G e x).Finite) ∧ ∀ e, (changes (pointGroup G e) A).Finite := by
  constructor
  · intro e x
    have hf := (IsCompact.image (hc e)
      (show Continuous (fun f : E → E => f x) from continuous_apply x)).finite_of_discrete
    apply hf.subset
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨⇑p, ⟨p, hp, rfl⟩, rfl⟩
  · exact fun e => finite_changes (G := pointGroup G e) (hc e) fun p hp => ha p hp.1

def Combinatorial : Prop :=
  ∀ (E : Type u) (G : Subgroup (Equiv.Perm E)) (A : Set E),
    (∀ e x, (suborbit G e x).Finite) →
    (∀ e, (changes (pointGroup G e) A).Finite) →
    (∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite) → HasTree G A

theorem reduction : (
    ∀ (E : Type u) [TopologicalSpace E] [DiscreteTopology E]
      (G : Subgroup (Equiv.Perm E)), IsClosedPerm G → ∀ E' : Set E,
      (∀ e : E, IsCompactPerm {g : Equiv.Perm E | g ∈ G ∧ g e = e}) →
      (∀ g ∈ G, (symmDiff (⇑g '' E') E').Finite) →
    ∃ T : SimpleGraph (AlmostEq E'), T.IsTree ∧
      (∀ g ∈ G, ∀ u v u' v' : AlmostEq E', u'.1 = ⇑g '' u.1 → v'.1 = ⇑g '' v.1 →
        T.Adj u v → T.Adj u' v') ∧
      ∀ u v : AlmostEq E', T.Adj u v → IsCompactPerm (edgeStab G u v) ) ↔ Combinatorial.{u} := by
  constructor
  · intro h E G A ho hm ha
    let : TopologicalSpace E := ⊥
    have : DiscreteTopology E := ⟨rfl⟩
    obtain ⟨T, ht, hi, _⟩ := h E (completion G) (closed_completion G) A
      (fun e => compact_completion (ho e)) (completion_preserves hm ha)
    exact ⟨T, ht, fun g hg => hi g (le_completion G hg)⟩
  · intro h E _ _ G _ A hc ha
    obtain ⟨ho, hm⟩ := point_conditions hc ha
    exact finish hc (h E G A ho hm ha)

end Stability

namespace Stability

variable {V : Type*}

def crossing (R : Set (V × V)) (P : Set V) :=
  {e ∈ R | ¬ (e.1 ∈ P ↔ e.2 ∈ P)}

lemma crossing_finite {R : Set (V × V)} (h : R.Finite) (P : Set V) :
    (crossing R P).Finite := h.subset fun _ he => he.1

lemma crossing_diff {R : Set (V × V)} (h : R.Finite) (P Q : Set V) :
    (crossing R (P \ Q)).ncard + (crossing R (Q \ P)).ncard ≤
      (crossing R P).ncard + (crossing R Q).ncard := by
  rw [← Set.ncard_union_add_ncard_inter _ _ (crossing_finite h _) (crossing_finite h _),
    ← Set.ncard_union_add_ncard_inter (crossing R P) _ (crossing_finite h _) (crossing_finite h _)]
  apply Nat.add_le_add
  · apply Set.ncard_le_ncard _ ((crossing_finite h P).union (crossing_finite h Q))
    intro e
    simp only [crossing, Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff]
    tauto
  · apply Set.ncard_le_ncard _ ((crossing_finite h P).inter_of_left _)
    intro e
    simp only [crossing, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff]
    tauto

def Atom (R : Set (V × V)) (P : Set V) : Prop :=
  P.Finite ∧ (crossing R P).Nonempty ∧
  ∀ Q : Set V, Q.Finite → (crossing R Q).Nonempty →
    (crossing R P).ncard ≤ (crossing R Q).ncard ∧
    ((crossing R Q).ncard ≤ (crossing R P).ncard → P.ncard ≤ Q.ncard)

variable {R : Set (V × V)} {P Q : Set V}

lemma exists_atom (hp : P.Finite) (hc : (crossing R P).Nonempty) :
    ∃ U, Atom R U := by
  classical
  have h : ∃ n, ∃ T : Set V, T.Finite ∧ (crossing R T).Nonempty ∧
      (crossing R T).ncard = n := ⟨_, P, hp, hc, rfl⟩
  obtain ⟨T, ht, hct, hnt⟩ := Nat.find_spec h
  have k : ∃ n, ∃ U : Set V, U.Finite ∧ (crossing R U).Nonempty ∧
      (crossing R U).ncard = Nat.find h ∧ U.ncard = n := ⟨_, T, ht, hct, hnt, rfl⟩
  obtain ⟨U, hu, hcu, hnu, heu⟩ := Nat.find_spec k
  refine ⟨U, hu, hcu, fun Q hq hcq => ?_⟩
  rw [hnu, heu]
  have hl := Nat.find_min' h (m := (crossing R Q).ncard) ⟨Q, hq, hcq, rfl⟩
  exact ⟨hl, fun hh => Nat.find_min' k ⟨Q, hq, hcq, le_antisymm hh hl, rfl⟩⟩

lemma Atom.diff_bound (hp : Atom R P) (x : V) (hx : x ∈ P) (hx' : x ∈ Q)
    (y : V) (hy : y ∈ P) (hy' : y ∉ Q) :
    (crossing R P).ncard < (crossing R (P \ Q)).ncard := by
  have hlt : ∀ S : Set V, S ⊂ P → (crossing R S).Nonempty →
      (crossing R P).ncard < (crossing R S).ncard := by
    intro S hs hc
    exact lt_of_not_ge fun h => (Set.ncard_lt_ncard hs hp.1).not_ge
      ((hp.2.2 S (hp.1.subset hs.1) hc).2 h)
  apply hlt _ ⟨Set.sdiff_subset, fun h => (h hx).2 hx'⟩
  by_contra hn
  have he : crossing R (P ∩ Q) = crossing R P := by
    ext e
    have hh : e ∈ R → (e.1 ∈ P \ Q ↔ e.2 ∈ P \ Q) :=
      fun h => Classical.byContradiction fun bad => hn ⟨e, h, bad⟩
    simp only [crossing, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_sdiff] at hh ⊢
    tauto
  have h := hlt (P ∩ Q) ⟨Set.inter_subset_left, fun h => hy' (h hy).2⟩
    (he.symm ▸ hp.2.1)
  rw [he] at h
  exact lt_irrefl _ h

lemma Atom.unique (hr : R.Finite) (hp : Atom R P) (hq : Atom R Q)
    (x : V) (hx : x ∈ P) (hx' : x ∈ Q) : P = Q := by
  have hh := hp.2.2 Q hq.1 hq.2.1
  have hk := hq.2.2 P hp.1 hp.2.1
  by_contra hn
  have h1 : ¬ P ⊆ Q := fun h => hn (Set.eq_of_subset_of_ncard_le h (hk.2 hh.1) hq.1)
  have h2 : ¬ Q ⊆ P := fun h => hn (Set.eq_of_subset_of_ncard_le h (hh.2 hk.1) hp.1).symm
  obtain ⟨y, hy, hy'⟩ := Set.not_subset.mp h1
  obtain ⟨z, hz, hz'⟩ := Set.not_subset.mp h2
  exact (crossing_diff hr P Q).not_gt (Nat.add_lt_add
    (hp.diff_bound x hx hx' y hy hy') (hq.diff_bound x hx' hx z hz hz'))

end Stability

namespace Stability

variable {H V : Type*} [Group H] [MulAction H V]

def pairs (H : Type*) [Group H] [MulAction H V] (b c : V) : Set (V × V) :=
  Set.range fun g : H => (g • b, g • c)

variable {b c : V} {P : Set V}

lemma crossing_translate (g : H) (b c : V) (P : Set V) :
    (crossing (pairs H b c) ((g • ·) '' P)).ncard =
      (crossing (pairs H b c) P).ncard := by
  let f : V × V → V × V := fun e => (g • e.1, g • e.2)
  have hi : Function.Injective f :=
    fun _ _ h => Prod.ext (MulAction.injective g (congrArg Prod.fst h))
      (MulAction.injective g (congrArg Prod.snd h))
  suffices crossing (pairs H b c) ((g • ·) '' P) = f '' crossing (pairs H b c) P by
    rw [this, Set.ncard_image_of_injective _ hi]
  ext e
  constructor
  · rintro ⟨⟨p, rfl⟩, h⟩
    refine ⟨_, ⟨⟨g⁻¹ * p, rfl⟩, ?_⟩, ?_⟩
    · simp only [Set.mem_image_iff_of_inverse (inv_smul_smul g)
        (smul_inv_smul g)] at h
      simpa only [mul_smul] using h
    · simp [f, mul_smul]
  · rintro ⟨_, ⟨⟨p, rfl⟩, h⟩, rfl⟩
    refine ⟨⟨g * p, by simp [f, mul_smul]⟩, ?_⟩
    simpa only [f, Set.mem_image_iff_of_inverse (inv_smul_smul g) (smul_inv_smul g), inv_smul_smul] using h

lemma Atom.translate (hr : (pairs H b c).Finite)
    (hp : Atom (pairs H b c) P) (g : H) :
    Atom (pairs H b c) ((g • ·) '' P) := by
  refine ⟨hp.1.image _, ?_, fun Q hq hc => ?_⟩
  · rw [← Set.ncard_pos (crossing_finite hr _), crossing_translate]
    exact (Set.ncard_pos (crossing_finite hr _)).mpr hp.2.1
  · rw [crossing_translate, Set.ncard_image_of_injective _ (MulAction.injective g)]
    exact hp.2.2 Q hq hc

theorem incident_bound (hr : (pairs H b c).Finite)
    (hbc : ∃ g : H, g • b = c) (hp : P.Finite)
    (hc : (crossing (pairs H b c) P).Nonempty) :
    (crossing (pairs H b c) {b}).ncard ≤ (crossing (pairs H b c) P).ncard := by
  obtain ⟨U, hu⟩ := exists_atom hp hc
  obtain ⟨_, ⟨p, rfl⟩, he⟩ := hu.2.1
  change ¬ (p • b ∈ U ↔ p • c ∈ U) at he
  obtain ⟨k, hk⟩ : ∃ k : H, k • b ∈ U := by
    obtain ⟨g, hg⟩ := hbc
    by_cases h : p • b ∈ U
    · exact ⟨p, h⟩
    · exact ⟨p * g, by rw [mul_smul, hg]; tauto⟩
  let Q := (k⁻¹ • ·) '' U
  have hq := hu.translate hr k⁻¹
  have hb : b ∈ Q := ⟨_, hk, inv_smul_smul k b⟩
  have hs : crossing (pairs H b c) {b} ⊆ crossing (pairs H b c) Q := by
    rintro _ ⟨⟨a, rfl⟩, hn⟩
    refine ⟨⟨a, rfl⟩, fun h => ?_⟩
    change ¬ (a • b = b ↔ a • c = b) at hn
    change a • b ∈ Q ↔ a • c ∈ Q at h
    have both : a • b ∈ Q ∧ a • c ∈ Q := by
      by_cases hh : a • b = b
      · exact ⟨hh.symm ▸ hb, h.mp (hh.symm ▸ hb)⟩
      · have h' : a • c = b := by tauto
        exact ⟨h.mpr (h'.symm ▸ hb), h'.symm ▸ hb⟩
    let t := p * a⁻¹
    have h1 : p • b ∈ (t • ·) '' Q := ⟨_, both.1, by simp [t,mul_smul]⟩
    have h2 : p • c ∈ (t • ·) '' Q := ⟨_, both.2, by simp [t,mul_smul]⟩
    apply he
    constructor
    · intro hu'
      rw [hu.unique hr (hq.translate hr t) _ hu' h1]
      exact h2
    · intro hu'
      rw [hu.unique hr (hq.translate hr t) _ hu' h2]
      exact h1
  exact (Set.ncard_le_ncard hs (crossing_finite hr Q)).trans (hq.2.2 P hp hc).1

lemma neighbors_incident (hr : (pairs H b c).Finite) (hne : b ≠ c) :
    {v | (b, v) ∈ pairs H b c}.ncard ≤ (crossing (pairs H b c) {b}).ncard := by
  apply Set.ncard_le_ncard_of_injOn (fun v => (b,v)) _ (fun _ _ _ _ h => congrArg Prod.snd h)
    (crossing_finite hr _)
  intro v hv
  refine ⟨hv, fun h => ?_⟩
  obtain ⟨p,hp⟩ := hv
  have he : v = b := h.mp rfl
  exact hne (MulAction.injective p ((congrArg Prod.fst hp).trans
    (he.symm.trans (congrArg Prod.snd hp).symm)))

theorem orbit_cut_bound (hr : (pairs H b c).Finite)
    (hbc : ∃ g : H, g • b = c) (hp : P.Finite)
    (hc : (crossing (pairs H b c) P).Nonempty) :
    {v | (b, v) ∈ pairs H b c}.ncard ≤ (crossing (pairs H b c) P).ncard := by
  have hn : b ≠ c := by
    rintro rfl
    obtain ⟨_,⟨p,rfl⟩,h⟩ := hc
    exact h Iff.rfl
  exact (neighbors_incident hr hn).trans (incident_bound hr hbc hp hc)

end Stability

namespace Stability

variable {H V : Type*} [Group H] [MulAction H V] {b c : V} {P : Set V}

def remote (R : Set (V × V)) (P : Set V) (b : V) :=
  {e ∈ crossing R P | e.1 ≠ b ∧ e.2 ≠ b}

lemma split_bound (hr : (pairs H b c).Finite)
    (hbc : ∃ g : H, g • b = c) (hp : P.Finite)
    (hb : b ∉ P) (hc : c ∈ P)
    (hv : ∃ v, (b,v) ∈ pairs H b c ∧ v ≠ b ∧ v ∉ P) :
    {v | (b, v) ∈ pairs H b c}.ncard ≤ 2 * (remote (pairs H b c) P b).ncard := by
  let R := pairs H b c
  let X := crossing R P
  let Y := crossing R (insert b P)
  let I := crossing R {b}
  let Z := remote R P b
  have hx : X.Nonempty := ⟨(b,c), ⟨1, by simp⟩, fun h => hb (h.mpr hc)⟩
  obtain ⟨v, hv, hne, hnv⟩ := hv
  have hy : Y.Nonempty := ⟨(b,v), hv, fun h =>
    (h.mp (Set.mem_insert _ _)).elim hne hnv⟩
  have hnf : b ≠ c := fun h => hb (h.symm ▸ hc)
  have hi : I.Finite := crossing_finite hr _
  have hz : Z.Finite := hr.subset fun _ h => h.1.1
  have hu : X ∪ Y ⊆ I ∪ Z := by
    intro e
    simp only [X,Y,I,Z,remote,crossing,Set.mem_union,Set.mem_ofPred_eq,
      Set.mem_insert_iff,Set.mem_singleton_iff]
    have ha : e.1 = b → e.1 ∉ P := fun h => h.symm ▸ hb
    have hc' : e.2 = b → e.2 ∉ P := fun h => h.symm ▸ hb
    tauto
  have ht : X ∩ Y ⊆ Z := by
    intro e
    simp only [X,Y,Z,remote,crossing,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_insert_iff]
    have ha : e.1 = b → e.1 ∉ P := fun h => h.symm ▸ hb
    have hc' : e.2 = b → e.2 ∉ P := fun h => h.symm ▸ hb
    tauto
  have h1 : I.ncard ≤ X.ncard := incident_bound hr hbc hp hx
  have h2 : I.ncard ≤ Y.ncard := incident_bound hr hbc (hp.insert _) hy
  have h3 := (Set.ncard_le_ncard hu (hi.union hz)).trans (Set.ncard_union_le _ _)
  have h4 := Set.ncard_le_ncard ht hz
  have h5 := Set.ncard_union_add_ncard_inter X Y (crossing_finite hr _) (crossing_finite hr _)
  apply (neighbors_incident hr hnf).trans
  change I.ncard ≤ 2 * Z.ncard
  omega

end Stability

open OMA.S_mo_231710
open scoped Pointwise
namespace Stability

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E}

def images (G : Subgroup (Equiv.Perm E)) (A : Set E) :=
  (fun p : Equiv.Perm E => ⇑p '' A) '' (G : Set (Equiv.Perm E))

lemma stage_bound {X : Type*} {s : Set X} (hs : s.Finite) {P : ℕ → X → Prop}
    (hm : ∀ i j, i ≤ j → ∀ x, P i x → P j x)
    (h : ∀ x ∈ s, ∃ n, P n x) : ∃ n, ∀ x ∈ s, P n x := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨m, ha⟩ := h a (Set.mem_insert _ _)
    obtain ⟨n, hs⟩ := ih fun x hx => h x (Set.mem_insert_of_mem _ hx)
    refine ⟨max m n, ?_⟩
    rintro x (rfl | hx)
    · exact hm _ _ (le_max_left _ _) _ ha
    · exact hm _ _ (le_max_right _ _) _ (hs x hx)

structure Exhaustion (G : Subgroup (Equiv.Perm E)) where
  K : ℕ → Subgroup (Equiv.Perm E)
  mono : Monotone K
  sub : ∀ n, K n ≤ G
  cover : ∀ g ∈ G, ∃ n, g ∈ K n
  points : ∀ e, ∃ n, pointGroup G e ≤ K n

variable (L : Exhaustion G)

lemma Exhaustion.bound {x : E} {S : Set (Equiv.Perm E)} (hs : S ⊆ G)
    (hf : ((fun g : Equiv.Perm E => g x) '' S).Finite) :
    ∃ n, S ⊆ L.K n := by
  obtain ⟨m, hm⟩ := L.points x
  obtain ⟨n, hn⟩ := stage_bound hf (P := fun n y => ∃ p ∈ L.K n, p x = y)
    (fun i j hij y ⟨p, hp, he⟩ => ⟨p, L.mono hij hp, he⟩) (by
      rintro y ⟨q, hq, rfl⟩
      obtain ⟨i, hi⟩ := L.cover q (hs hq)
      exact ⟨i, q, hi, rfl⟩)
  refine ⟨max m n, fun g hg => ?_⟩
  obtain ⟨p, hp, he⟩ := hn (g x) ⟨g, hg, rfl⟩
  have ht : p⁻¹ * g ∈ pointGroup G x :=
    ⟨G.mul_mem (G.inv_mem (L.sub n hp)) (hs hg), by simp [← he]⟩
  simpa using (L.K (max m n)).mul_mem (L.mono (le_max_right m n) hp)
    (L.mono (le_max_left m n) (hm ht))

variable {b c : Set E}

lemma Exhaustion.finite_neighbors (ho : ∀ n, (images (L.K n) b).Finite)
    (hbc : ∃ g : G, g • b = c) {P : Set (Set E)}
    (hb : ¬ (b ∈ P ↔ c ∈ P)) (hf : (crossing (pairs G b c) P).Finite) :
    {v | (b, v) ∈ pairs G b c}.Finite := by
  by_contra hinf
  obtain ⟨s, hs, hsf, hsn⟩ := Set.Infinite.exists_subset_ncard_eq hinf
    ((crossing (pairs G b c) P).ncard + 1)
  obtain ⟨g, hg⟩ := hbc
  obtain ⟨m, hm⟩ := L.cover g.1 g.2
  obtain ⟨l, hl⟩ := stage_bound hsf (P := fun n v => (b, v) ∈ pairs (L.K n) b c)
    (by
      rintro i j hij v ⟨p, he⟩
      exact ⟨⟨p.1, L.mono hij p.2⟩, he⟩) (by
      intro v hv
      obtain ⟨p, he⟩ := hs hv
      obtain ⟨i, hi⟩ := L.cover p.1 p.2
      exact ⟨i, ⟨p.1, hi⟩, he⟩)
  let n := max m l
  let q : L.K n := ⟨g.1, L.mono (le_max_left _ _) hm⟩
  have hq : q • b = c := hg
  let O := images (L.K n) b
  have ht (p : L.K n) : p • b ∈ O := ⟨p.1, p.2, rfl⟩
  have ht' (p : L.K n) : p • c ∈ O := by rw [← hq, ← mul_smul]; exact ht _
  have hr : pairs (L.K n) b c ⊆ O ×ˢ O := by
    rintro _ ⟨p, rfl⟩
    exact ⟨ht p, ht' p⟩
  have hr' := ((ho n).prod (ho n)).subset hr
  have hh : (crossing (pairs (L.K n) b c) (P ∩ O)).Nonempty := by
    have h1 : b ∈ O := by simpa using ht 1
    have h2 : c ∈ O := by simpa using ht' 1
    exact ⟨(b,c), ⟨1, by simp⟩, by simpa [h1, h2] using hb⟩
  have hu : crossing (pairs (L.K n) b c) (P ∩ O) ⊆ crossing (pairs G b c) P := by
    rintro _ ⟨⟨p, rfl⟩, h⟩
    exact ⟨⟨⟨p.1, L.sub n p.2⟩, rfl⟩, by simpa [ht p, ht' p] using h⟩
  have hs' : s ⊆ {v | (b, v) ∈ pairs (L.K n) b c} := by
    intro v hv
    obtain ⟨p, he⟩ := hl v hv
    exact ⟨⟨p.1, L.mono (le_max_right _ _) p.2⟩, he⟩
  have hv : {v | (b, v) ∈ pairs (L.K n) b c} ⊆ O := fun _ h => (hr h).2
  have hn := (Set.ncard_le_ncard hs' ((ho n).subset hv)).trans
    ((orbit_cut_bound hr' ⟨q, hq⟩ ((ho n).inter_of_right P) hh).trans
      (Set.ncard_le_ncard hu hf))
  omega

end Stability

open OMA.S_mo_231710
open scoped Pointwise
namespace Stability

variable {E : Type*} [TopologicalSpace E] [DiscreteTopology E]
  {G : Subgroup (Equiv.Perm E)} {A : Set E}

lemma compact_images (hc : IsCompactPerm (G : Set (Equiv.Perm E)))
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite) (b : AlmostEq A) :
    (images G b.1).Finite :=
  finite_orbit_of_changes (finite_changes hc fun p hp =>
    diff_finite (A := A) ⟨_, image_finite ha p hp b⟩ b)

lemma finite_fiber_images
    (hc : ∀ e : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p e = e})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite) (b : AlmostEq A) (a x : E) :
    {v | ∃ p : G, p.1 a = x ∧ p • b.1 = v}.Finite := by
  by_cases h : ∃ q : G, q.1 a = x
  · obtain ⟨q, rfl⟩ := h
    have hf := compact_images (G := pointGroup G a) (hc a) (A := A)
      (fun g hg => ha g hg.1) b
    apply (hf.image (fun s : Set E => q • s)).subset
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨(q⁻¹ * p) • b.1, ⟨(q⁻¹ * p).1, ⟨(q⁻¹ * p).2, ?_⟩, rfl⟩, by simpa only [mul_inv_cancel_left] using (mul_smul q (q⁻¹ * p) b.1).symm⟩
    change (q.1⁻¹ * p.1) a = a
    simp [hp]
  · apply Set.finite_empty.subset
    rintro _ ⟨p, hp, _⟩
    exact (h ⟨p, hp⟩).elim

lemma coordinate_boundary
    (hc : ∀ e : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p e = e})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite) (b c : AlmostEq A) (x : E) :
    (crossing (pairs G b.1 c.1) {s | x ∈ s}).Finite := by
  let F (a : E) (u : AlmostEq A) := {v | ∃ p : G, p.1 a = x ∧ p • u.1 = v}
  have hf : (⋃ a ∈ symmDiff b.1 c.1, F a b ×ˢ F a c).Finite :=
    (diff_finite b c).biUnion fun a _ =>
      (finite_fiber_images hc ha b a x).prod (finite_fiber_images hc ha c a x)
  apply hf.subset
  rintro _ ⟨⟨p, rfl⟩, h⟩
  change ¬ (x ∈ ⇑p.1 '' b.1 ↔ x ∈ ⇑p.1 '' c.1) at h
  have hx : x ∈ ⇑p.1 '' symmDiff b.1 c.1 := by
    rw [Set.image_symmDiff p.1.injective, Set.mem_symmDiff]
    tauto
  obtain ⟨a, ha', he⟩ := hx
  exact Set.mem_iUnion₂.mpr ⟨a, ha', ⟨p, he, rfl⟩, p, he, rfl⟩

theorem stabilizer_stage (L : Exhaustion G)
    (hk : ∀ n, IsCompactPerm (L.K n : Set (Equiv.Perm E)))
    (hc : ∀ e : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p e = e})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite) (b : AlmostEq A)
    (hg : ∃ g : G, g • b.1 ≠ b.1) :
    ∃ n, ∀ p : G, p • b.1 = b.1 → p.1 ∈ L.K n := by
  obtain ⟨g, hg⟩ := hg
  let c : AlmostEq A := ⟨g • b.1, image_finite ha g.1 g.2 b⟩
  obtain ⟨x, hx⟩ := Set.symmDiff_nonempty.mpr (show b.1 ≠ c.1 from Ne.symm hg)
  have hx' : ¬ (x ∈ b.1 ↔ x ∈ c.1) := by rw [Set.mem_symmDiff] at hx; tauto
  have hf := L.finite_neighbors (fun n => compact_images (hk n)
    (fun p hp => ha p (L.sub n hp)) b) ⟨g, rfl⟩ hx' (coordinate_boundary hc ha b c x)
  have hu : (⋃ v ∈ {v | (b.1, v) ∈ pairs G b.1 c.1}, symmDiff b.1 v).Finite := by
    apply hf.biUnion
    rintro v ⟨p, hp⟩
    have he : p • c.1 = v := congrArg Prod.snd hp
    rw [← he]
    exact diff_finite b ⟨_, image_finite ha p.1 p.2 c⟩
  let S := {p : Equiv.Perm E | p ∈ G ∧ ⇑p '' b.1 = b.1}
  have hs : ((fun p : Equiv.Perm E => p x) '' S).Finite := by
    apply hu.subset
    rintro _ ⟨p, ⟨hp, he⟩, rfl⟩
    let q : G := ⟨p, hp⟩
    have h := Set.mem_image_of_mem (p : E → E) hx
    rw [Set.image_symmDiff p.injective, he] at h
    exact Set.mem_iUnion₂.mpr ⟨q • c.1, ⟨q, Prod.ext he rfl⟩, h⟩
  obtain ⟨n, hn⟩ := L.bound (fun _ hp => hp.1) hs
  exact ⟨n, fun p hp => hn ⟨p.2, hp⟩⟩

end Stability

namespace Stability
open SimpleGraph Relation

variable {V : Type*} {R : V → V → Prop}

def ascending (R : V → V → Prop) (l : V → ℕ) (hl : ∀ x y, R x y → l x < l y) :
    SimpleGraph V where
  Adj x y := R x y ∨ R y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => (lt_irrefl _ (hl x x (h.elim id id)))⟩

lemma ascending_acyclic (l : V → ℕ) (hl : ∀ x y, R x y → l x < l y)
    (hu : ∀ x y z, R x y → R x z → y = z) : (ascending R l hl).IsAcyclic := by
  suffices h : ∀ x y, R x y → (ascending R l hl).IsBridge s(x,y) by
    refine isAcyclic_iff_forall_adj_isBridge.mpr ?_
    rintro x y (hx | hx)
    · exact h x y hx
    · rw [Sym2.eq_swap]
      exact h y x hx
  intro x y hxy
  rw [isBridge_iff, reachable_iff_reflTransGen]
  have step (a b : V) (hab : R a b) (hn : s(a,b) ∉ ({s(x,y)} : Set (Sym2 V))) :
      ReflTransGen R a x ↔ ReflTransGen R b x := by
    refine ⟨fun h => ?_, fun h => h.head hab⟩
    rcases h.cases_head with rfl | ⟨c,hc,hcx⟩
    · exact (hn (by rw [hu a b y hab hxy]; exact Set.mem_singleton _)).elim
    · rwa [hu a b c hab hc]
  have aux (v : V) (h : ReflTransGen ((ascending R l hl).deleteEdges {s(x,y)}).Adj x v) :
      ReflTransGen R v x := by
    induction h with
    | refl => exact .refl
    | @tail a b _ he ih =>
      obtain ⟨ha | ha, hn⟩ := deleteEdges_adj.mp he
      · exact (step a b ha hn).mp ih
      · exact (step b a ha (by rwa [show s(b,a) = s(a,b) from Sym2.eq_swap])).mpr ih
  have mono (v : V) (h : ReflTransGen R y v) : l y ≤ l v := by
    induction h with
    | refl => exact le_rfl
    | tail _ he ih => exact ih.trans (hl _ _ he).le
  exact fun h => (hl x y hxy).not_ge (mono x (aux y h))

variable {H : Type*} [Group H] [MulAction H V]

def tower (H : Type*) [Group H] [MulAction H V] (w : ℕ → V) : SubMulAction H V where
  carrier := {x | ∃ n, ∃ g : H, g • w n = x}
  smul_mem' := by
    rintro g _ ⟨n,p,rfl⟩
    exact ⟨n,g*p,mul_smul g p _⟩

def node (w : ℕ → V) (g : H) (n : ℕ) : tower H w :=
  ⟨g • w n, n, g, rfl⟩

def rises (w : ℕ → V) (x y : tower H w) :=
  ∃ n, ∃ g : H, x = node w g n ∧ y = node w g (n+1)

theorem tower_tree (w : ℕ → V)
    (hd : ∀ g : H, ∀ n m, g • w n = w m → n = m)
    (hm : ∀ g : H, ∀ n, g • w n = w n → g • w (n+1) = w (n+1))
    (hc : ∀ g : H, ∃ n, g • w n = w n)
    (hf : ∀ v : V, ∃ n, ∀ g : H, g • v = v → g • w n = w n) :
    ∃ T : SimpleGraph V, T.IsTree ∧ ∀ g : H, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y) := by
  have repr (x : tower H w) : ∃ n, ∃ g : H, x = node w g n := by
    obtain ⟨n,g,hg⟩ := x.2
    exact ⟨n,g,Subtype.ext hg.symm⟩
  choose l t ht using repr
  have he {g p : H} {n m : ℕ} (h : node w g n = node w p m) :
      (p⁻¹ * g) • w n = w m := by
    rw [mul_smul, inv_smul_eq_iff]
    exact congrArg Subtype.val h
  have lev (g : H) (n : ℕ) : l (node w g n) = n := hd _ _ _ (he (ht _).symm)
  have hl (x y : tower H w) (h : rises w x y) : l x < l y := by
    obtain ⟨n,g,rfl,rfl⟩ := h
    rw [lev, lev]
    exact Nat.lt_succ_self _
  have hu (x y z : tower H w) (hy : rises w x y) (hz : rises w x z) : y = z := by
    obtain ⟨n,g,rfl,rfl⟩ := hy
    obtain ⟨m,p,h,rfl⟩ := hz
    have hh := he h
    obtain rfl := hd _ _ _ hh
    have eq := hm _ _ hh
    rw [mul_smul, inv_smul_eq_iff] at eq
    exact Subtype.ext eq
  let T := ascending (rises (H := H) w) l hl
  have path (g : H) (n : ℕ) : T.Reachable (node w g 0) (node w g n) := by
    induction n with
    | zero => exact .rfl
    | succ n ih => exact ih.trans (Adj.reachable (.inl ⟨n,g,rfl,rfl⟩))
  have conn : T.Connected := by
    refine (connected_iff_exists_forall_reachable T).mpr ⟨node w 1 0, fun x => ?_⟩
    obtain ⟨n,g,rfl⟩ := (show ∃ n, ∃ g : H, x = node w g n from ⟨_,_,ht x⟩)
    obtain ⟨m,hm'⟩ := hc g
    have h : node w 1 m = node w g m := Subtype.ext ((one_smul H _).trans hm'.symm)
    have h1 := path 1 m
    rw [h] at h1
    exact h1.trans ((path g m).symm.trans (path g n))
  have inv (g : H) (x y : tower H w) (h : rises w x y) : rises w (g • x) (g • y) := by
    obtain ⟨n,p,rfl,rfl⟩ := h
    exact ⟨n,g*p,Subtype.ext (mul_smul _ _ _).symm,Subtype.ext (mul_smul _ _ _).symm⟩
  refine tree_extension (H := H) (T := T) ⟨conn, ascending_acyclic l hl hu⟩
    (fun g x y h => Or.imp (inv g x y) (inv g y x) h) Subtype.val Subtype.val_injective
    (fun _ _ => rfl) ?_
  intro v
  obtain ⟨n,hn⟩ := hf v
  exact ⟨⟨w n,n,1,one_smul H _⟩, fun g hg => Subtype.ext (hn g hg)⟩

end Stability

open OMA.S_mo_231710 MulAction

namespace Stability

variable {H V : Type*} [Group H] [MulAction H V]

lemma no_growth (g : H) (v : V) (hf : (Set.range fun n : ℕ => g ^ n • v).Finite) :
    ¬ stabilizer H v < stabilizer H (g • v) := by
  intro h
  have hlt (n : ℕ) : stabilizer H (g ^ n • v) < stabilizer H (g ^ (n+1) • v) := by
    rw [pow_succ, mul_smul, stabilizer_smul_eq_stabilizer_map_conj (g ^ n),
      stabilizer_smul_eq_stabilizer_map_conj (g ^ n)]
    exact (Subgroup.map_lt_map_iff_of_injective
      (f := (MulAut.conj (g ^ n)).toMonoidHom) (MulAut.conj (g ^ n)).injective).mpr h
  apply hf.not_infinite
  apply Set.infinite_range_of_injective
  exact fun _ _ he => (strictMono_nat_of_lt_succ hlt).injective (congrArg (stabilizer H) he)

lemma cofinal_tree (K : ℕ → Set H) (hm : Monotone K)
    (hc : ∀ g, ∃ n, g ∈ K n)
    (ho : ∀ (g : H) (v : V), (Set.range fun n : ℕ => g ^ n • v).Finite)
    (ha : ∀ n, ∃ v : V, ∀ g ∈ K n, g • v = v)
    (hb : ∀ v : V, ∃ n, ∀ g : H, g • v = v → g ∈ K n)
    (hn : ∀ v : V, ∃ g : H, g • v ≠ v) :
    ∃ T : SimpleGraph V, T.IsTree ∧ ∀ g : H, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y) := by
  choose a ha using ha
  have next (n : ℕ) : ∃ m, n < m ∧ stabilizer H (a n) < stabilizer H (a m) := by
    obtain ⟨i, hi⟩ := hb (a n)
    obtain ⟨g, hg⟩ := hn (a n)
    obtain ⟨j, hj⟩ := hc g
    let m := max (n+1) (max i j)
    have hi' : i ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
    have hj' : j ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
    refine ⟨m, Nat.lt_of_succ_le (le_max_left _ _), lt_of_le_not_ge ?_ ?_⟩
    · exact fun p hp => ha m p (hm hi' (hi p hp))
    · intro h
      have hg' : g ∈ stabilizer H (a m) := ha m g (hm hj' hj)
      exact hg (h hg')
  choose f hlt hs using next
  let d : ℕ → ℕ := Nat.rec 0 (fun _ i => f i)
  have hd : StrictMono d := strictMono_nat_of_lt_succ fun n => hlt (d n)
  let w (n : ℕ) := a (d n)
  have hw : StrictMono (fun n => stabilizer H (w n)) :=
    strictMono_nat_of_lt_succ fun n => hs (d n)
  have fixed (g : H) (n : ℕ) (hg : g ∈ K n) : g • w n = w n :=
    ha (d n) g (hm (hd.id_le n) hg)
  apply tower_tree w
  · intro g n m he
    rcases lt_trichotomy n m with h | h | h
    · exact False.elim (no_growth g (w n) (ho _ _) (by rw [he]; exact hw h))
    · exact h
    · have he' : g⁻¹ • w m = w n := inv_smul_eq_iff.mpr he.symm
      exact False.elim (no_growth g⁻¹ (w m) (ho _ _) (by rw [he']; exact hw h))
  · intro g n h
    exact (hw (Nat.lt_succ_self n)).le (show g ∈ stabilizer H (w n) from h)
  · intro g
    obtain ⟨n, h⟩ := hc g
    exact ⟨n, fixed g n h⟩
  · intro v
    obtain ⟨n, h⟩ := hb v
    exact ⟨n, fun g hg => fixed g n (h g hg)⟩

variable {E : Type*} [TopologicalSpace E] [DiscreteTopology E]
  {G : Subgroup (Equiv.Perm E)} {A : Set E}

theorem exhaustion_tree (L : Exhaustion G)
    (hk : ∀ n, IsCompactPerm (L.K n : Set (Equiv.Perm E)))
    (hc : ∀ e : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p e = e})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite) : HasTree G A := by
  let := vertexAction ha
  by_cases hn : ∀ v : AlmostEq A, ∃ g : G, g • v ≠ v
  · let K (n : ℕ) := {g : G | g.1 ∈ L.K n}
    have ho (g : G) (v : AlmostEq A) : (Set.range fun n : ℕ => g ^ n • v).Finite := by
      obtain ⟨n, hg⟩ := L.cover g.1 g.2
      have h := compact_images (hk n) (fun p hp => ha p (L.sub n hp)) v
      apply (h.preimage (f := fun w : AlmostEq A => w.1) Subtype.val_injective.injOn).subset
      rintro _ ⟨m, rfl⟩
      exact ⟨g.1 ^ m, (L.K n).pow_mem hg m, rfl⟩
    have hu (n : ℕ) : ∃ v : AlmostEq A, ∀ g ∈ K n, g • v = v := by
      obtain ⟨v,hv⟩ := fixed_of_finite_changes (finite_changes (hk n)
        (fun p hp => ha p (L.sub n hp)))
      exact ⟨v, fun g hg => Subtype.ext (hv _ hg)⟩
    have hb (v : AlmostEq A) : ∃ n, ∀ g : G, g • v = v → g ∈ K n := by
      obtain ⟨p,hp⟩ := hn v
      obtain ⟨n,h⟩ := stabilizer_stage L hk hc ha v ⟨p, fun he => hp (Subtype.ext he)⟩
      exact ⟨n, fun g hg => h g (congrArg Subtype.val hg)⟩
    obtain ⟨T,ht,hi⟩ := cofinal_tree K (fun _ _ hij _ hg => L.mono hij hg)
      (fun g => L.cover _ g.2) ho hu hb hn
    refine ⟨T,ht,fun g hg x y x' y' hx hy h => ?_⟩
    rw [show x' = (⟨g,hg⟩ : G) • x from Subtype.ext hx,
      show y' = (⟨g,hg⟩ : G) • y from Subtype.ext hy]
    exact hi _ _ _ h
  · push Not at hn
    obtain ⟨v,hv⟩ := hn
    exact star_of_fixed v fun g hg => congrArg Subtype.val (hv ⟨g,hg⟩)

end Stability

open OMA.S_mo_231710
namespace Stability

variable {E : Type*} [TopologicalSpace E] [DiscreteTopology E]
  {G : Subgroup (Equiv.Perm E)} {A : Set E}

lemma compact_stage (K : ℕ → Subgroup (Equiv.Perm E))
    (hm : Monotone K) (hk : ∀ n, IsCompactPerm (K n : Set (Equiv.Perm E)))
    (S : Subgroup (Equiv.Perm E)) (hs : IsCompactPerm (S : Set (Equiv.Perm E)))
    (hu : ∀ g ∈ S, ∃ n, g ∈ K n) : ∃ n, S ≤ K n := by
  let X := coeImg (S : Set (Equiv.Perm E))
  let : CompactSpace X := isCompact_iff_compactSpace.mp hs
  let : Nonempty X := ⟨⟨⇑(1 : Equiv.Perm E), 1, S.one_mem, rfl⟩⟩
  let F (n : ℕ) : Set X := Subtype.val ⁻¹' coeImg (K n : Set (Equiv.Perm E))
  have hclosed (n : ℕ) : IsClosed (F n) :=
    (IsCompact.isClosed (hk n)).preimage continuous_subtype_val
  have mem (n : ℕ) (g : Equiv.Perm E) (hg : g ∈ S) :
      (⟨⇑g, g, hg, rfl⟩ : X) ∈ F n ↔ g ∈ K n := by
    constructor
    · rintro ⟨q, hq, he⟩
      have h : q = g := Equiv.ext (congrFun he)
      exact h ▸ hq
    · exact fun h => ⟨g, h, rfl⟩
  have hcover : ⋃ n, F n = Set.univ := by
    refine Set.eq_univ_of_forall ?_
    rintro ⟨_, g, hg, rfl⟩
    obtain ⟨n, hn⟩ := hu g hg
    exact Set.mem_iUnion.mpr ⟨n, (mem n g hg).mpr hn⟩
  obtain ⟨n, ⟨_, p, hp, rfl⟩, hpn⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  have hopen : Set.univ ⊆ ⋃ m, interior (F m) := by
    rintro ⟨_, g, hg, rfl⟩ _
    let k := p * g⁻¹
    have hks : k ∈ S := S.mul_mem hp (S.inv_mem hg)
    obtain ⟨m, hkm⟩ := hu k hks
    have hl (f : X) : (fun z => k (f.1 z)) ∈ X := by
      obtain ⟨_, q, hq, rfl⟩ := f
      exact ⟨k * q, S.mul_mem hks hq, rfl⟩
    let L : X → X := fun f => ⟨_, hl f⟩
    have hL : Continuous L := by
      refine Continuous.subtype_mk (continuous_pi fun z => ?_) _
      exact (continuous_of_discreteTopology (f := (k : E → E))).comp
        ((show Continuous (fun f : E → E => f z) from continuous_apply z).comp
          continuous_subtype_val)
    refine Set.mem_iUnion.mpr ⟨max n m, mem_interior.mpr
      ⟨L ⁻¹' interior (F n), ?_, isOpen_interior.preimage hL, ?_⟩⟩
    · rintro ⟨_, q, hq, rfl⟩ hq'
      have ht : k * q ∈ K n := (mem n _ (S.mul_mem hks hq)).mp (interior_subset hq')
      apply (mem _ _ hq).mpr
      simpa using (K (max n m)).mul_mem
        ((K (max n m)).inv_mem (hm (le_max_right n m) hkm)) (hm (le_max_left n m) ht)
    · have he : L ⟨⇑g, g, hg, rfl⟩ = ⟨⇑p, p, hp, rfl⟩ := by
        apply Subtype.ext
        funext z
        simp [L, k]
      exact Set.mem_preimage.mpr (he.symm ▸ hpn)
  have hmono : Monotone F := by
    rintro i j hij ⟨_, g, hg, rfl⟩ hi
    exact (mem _ _ hg).mpr (hm hij ((mem _ _ hg).mp hi))
  obtain ⟨m, hm'⟩ := isCompact_univ.elim_directed_cover (fun j => interior (F j))
    (fun _ => isOpen_interior) hopen (show Monotone (fun j => interior (F j)) from
      fun _ _ h => interior_mono (hmono h)).directed_le
  exact ⟨m, fun g hg => (mem _ _ hg).mp (interior_subset (hm' (Set.mem_univ _)))⟩

theorem compact_union (K : ℕ → Subgroup (Equiv.Perm E))
    (hm : Monotone K) (hk : ∀ n, IsCompactPerm (K n : Set (Equiv.Perm E)))
    (hs : ∀ n, K n ≤ G) (hu : ∀ g ∈ G, ∃ n, g ∈ K n)
    (hc : ∀ e : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p e = e})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite) :
    ∃ T : SimpleGraph (AlmostEq A), T.IsTree ∧ Invariant G T ∧
      ∀ u v : AlmostEq A, T.Adj u v → IsCompactPerm (edgeStab G u v) := by
  have hp (e : E) : ∃ n, pointGroup G e ≤ K n :=
    compact_stage K hm hk (pointGroup G e) (hc e) (fun g hg => hu g hg.1)
  exact finish hc (exhaustion_tree ⟨K, hm, hs, hu, hp⟩ hk hc ha)

end Stability

open OMA.S_mo_231710
namespace Stability

variable {E : Type*} {A : Set E} {G : Subgroup (Equiv.Perm E)}

def mark (G : Subgroup (Equiv.Perm E)) (A : Set E) (e : E) : Set E :=
  insert e (changes (pointGroup G e) A)

def frame (D : Set E) (p : Equiv.Perm E) : D → E := fun x => p x

lemma frame_agree (e : E) (p q : Equiv.Perm E) (hp : p ∈ G) (hq : q ∈ G)
    (he : frame (mark G A e) p = frame (mark G A e) q) : ⇑p '' A = ⇑q '' A := by
  have hu (x : E) (hx : x ∈ mark G A e) : (q⁻¹ * p) x = x := by
    have h : p x = q x := congrFun he ⟨x, hx⟩
    simp [h]
  have hk : q⁻¹ * p ∈ pointGroup G e :=
    ⟨G.mul_mem (G.inv_mem hq) hp, hu e (Set.mem_insert _ _)⟩
  have hA : ⇑(q⁻¹ * p) '' A = A := by
    apply (mem_carries _ _ _).mp
    intro x
    by_cases h : x ∈ changes (pointGroup G e) A
    · rw [hu x (Set.mem_insert_of_mem _ h)]
    · exact Classical.byContradiction fun hn => h ⟨_, hk, hn⟩
  calc
    _ = ⇑q '' (⇑(q⁻¹ * p) '' A) := by rw [Set.image_image]; simp
    _ = _ := by rw [hA]

lemma finite_transporter_eval (ho : ∀ e x, (suborbit G e x).Finite) (a b z : E) :
    {y | ∃ p ∈ G, p a = b ∧ p z = y}.Finite := by
  by_cases h : ∃ q ∈ G, q a = b
  · obtain ⟨q, hq, rfl⟩ := h
    apply ((ho a z).image (q : E → E)).subset
    rintro _ ⟨p, hp, he, rfl⟩
    refine ⟨(q⁻¹ * p) z, ⟨q⁻¹ * p, ⟨G.mul_mem (G.inv_mem hq) hp, ?_⟩, rfl⟩, ?_⟩
    · simp [he]
    · simp
  · apply Set.finite_empty.subset
    rintro _ ⟨p, hp, he, _⟩
    exact (h ⟨p, hp, he⟩).elim

def framePairs (G : Subgroup (Equiv.Perm E)) (D : Set E) (s : Equiv.Perm E) (a b : E) :
    Set ((D → E) × (D → E)) :=
  {v | ∃ p ∈ G, p a = b ∧ v = (frame D p, frame D (p * s))}

lemma finite_framePairs (ho : ∀ e x, (suborbit G e x).Finite) {D : Set E} (hd : D.Finite)
    (s : Equiv.Perm E) (a b : E) : (framePairs G D s a b).Finite := by
  have : Finite D := hd.to_subtype
  let T (z : E) := {y | ∃ p ∈ G, p a = b ∧ p z = y}
  have hT (z : E) : (T z).Finite := finite_transporter_eval ho a b z
  have h1 : {f : D → E | ∀ i : D, f i ∈ T i.1}.Finite := Set.Finite.pi' (t := fun i : D => T i.1) fun i => hT i.1
  have h2 : {f : D → E | ∀ i : D, f i ∈ T (s i.1)}.Finite := Set.Finite.pi' (t := fun i : D => T (s i.1)) fun i => hT (s i.1)
  apply (h1.prod h2).subset
  rintro _ ⟨p, hp, he, rfl⟩
  exact ⟨fun _ => ⟨p, hp, he, rfl⟩, fun _ => ⟨p, hp, he, rfl⟩⟩

theorem finite_boundary (ho : ∀ e x, (suborbit G e x).Finite)
    (hm : ∀ e, (changes (pointGroup G e) A).Finite)
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (e x : E) {S : Set (Equiv.Perm E)} (hs : S.Finite) (hS : S ⊆ G) :
    let D := mark G A e
    {v : (D → E) × (D → E) | ∃ s ∈ S, ∃ p ∈ G,
      x ∈ symmDiff (⇑(p * s) '' A) (⇑p '' A) ∧ v = (frame D p, frame D (p * s))}.Finite := by
  let D := mark G A e
  have hd : D.Finite := (hm e).insert e
  have hf : (⋃ s ∈ S, ⋃ a ∈ symmDiff (⇑s '' A) A, framePairs G D s a x).Finite :=
    hs.biUnion fun s hs' => (ha s (hS hs')).biUnion fun a _ => finite_framePairs ho hd s a x
  apply hf.subset
  rintro _ ⟨s, hs', p, hp, hx, rfl⟩
  have he : ⇑(p * s) '' A = ⇑p '' (⇑s '' A) := (Set.image_image ⇑p ⇑s A).symm
  rw [he, ← Set.image_symmDiff p.injective] at hx
  obtain ⟨a, ha', he'⟩ := hx
  exact Set.mem_iUnion₂.mpr ⟨s, hs', Set.mem_iUnion₂.mpr ⟨a, ha', p, hp, he', rfl⟩⟩

end Stability

open OMA.S_mo_231710
open scoped Pointwise
namespace Stability

variable {E : Type*} {A D : Set E} {G : Subgroup (Equiv.Perm E)}

structure Block (G : Subgroup (Equiv.Perm E)) (A D : Set E) : Prop where
  small : D.Countable
  hits : ∀ p : G, ∀ x ∈ D, p.1 x ∈ D → p • D = D
  outside : ∀ p : G, p • D = D → ∀ x ∉ D, x ∈ p • A ↔ x ∈ A
  split : ∀ F : Set E, F.Finite → ∃ x ∈ D, ∃ y ∈ D,
    x ∉ F ∧ y ∉ F ∧ x ∈ A ∧ y ∉ A ∧ ∃ q : G, q.1 y = x

lemma split_points (hn : ¬ HasTree G A) (F : Set E) (hf : F.Finite) :
    ∃ x y, x ∉ F ∧ y ∉ F ∧ x ∈ A ∧ y ∉ A ∧ ∃ q : G, q.1 y = x := by
  by_contra h
  let B := {y | ∃ q : G, q.1 y ∈ A ∧ q.1 y ∉ F}
  have hb : (symmDiff B A).Finite := by
    apply hf.subset
    intro y hy
    by_contra hny
    rcases Set.mem_symmDiff.mp hy with ⟨⟨q, hq, hq'⟩, hya⟩ | ⟨hya, hn'⟩
    · exact h ⟨_, y, hq', hny, hq, hya, q, rfl⟩
    · exact hn' ⟨1,hya,hny⟩
  apply hn
  apply star_of_fixed (G := G) ⟨B,hb⟩
  intro g hg
  apply (mem_carries _ _ _).mp
  intro x
  constructor
  · rintro ⟨q, hq, hq'⟩
    exact ⟨⟨q.1 * g⁻¹,G.mul_mem q.2 (G.inv_mem hg)⟩, by simpa using hq, by simpa using hq'⟩
  · rintro ⟨q, hq, hq'⟩
    exact ⟨⟨q.1 * g,G.mul_mem q.2 hg⟩, hq,hq'⟩

variable [TopologicalSpace E] [DiscreteTopology E]

lemma block_step
    (hc : ∀ e : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p e = e})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (hn : ¬ HasTree G A) (S : Set E) (hs : S.Countable) :
    ∃ T : Set E, T.Countable ∧ S ⊆ T ∧
      (∀ p : G, ∀ x ∈ S, p.1 x ∈ S → p • S ⊆ T ∧ symmDiff (p • A) A ⊆ T) ∧
      ∀ F : Set E, F.Finite → F ⊆ S → ∃ x ∈ T, ∃ y ∈ T,
        x ∉ F ∧ y ∉ F ∧ x ∈ A ∧ y ∉ A ∧ ∃ q : G, q.1 y = x := by
  have ho := (point_conditions hc ha).1
  let I := {F : Set E | F.Finite ∧ F ⊆ S}
  have hi : I.Countable := Set.countable_ofPred_finite_subset hs
  have hch (F : I) := split_points hn F.1 F.2.1
  choose a b hab using hch
  let W := ⋃ i : I, ({a i, b i} : Set E)
  have hw : W.Countable := by
    let : Countable I := hi.to_subtype
    exact Set.countable_iUnion fun _ => (Set.toFinite _).countable
  let U := ⋃ x ∈ S, ⋃ y ∈ S, ⋃ z ∈ S, {w | ∃ p ∈ G, p x = y ∧ p z = w}
  have hu : U.Countable := hs.biUnion fun x _ => hs.biUnion fun y _ =>
    hs.biUnion fun z _ => (finite_transporter_eval ho x y z).countable
  let V (x y : E) := {v | ∃ p : G, p.1 x = y ∧ p • A = v}
  have hv (x y : E) : (V x y).Finite :=
    finite_fiber_images hc ha ⟨A,by simp⟩ x y
  let Z := ⋃ x ∈ S, ⋃ y ∈ S, ⋃ v ∈ V x y, symmDiff v A
  have hz : Z.Countable := by
    refine hs.biUnion fun x _ => hs.biUnion fun y _ => ((hv x y).biUnion ?_).countable
    rintro _ ⟨p,_,rfl⟩
    exact ha _ p.2
  refine ⟨S ∪ W ∪ U ∪ Z, ((hs.union hw).union hu).union hz, fun _ h =>
    .inl (.inl (.inl h)), ?_, ?_⟩
  · intro p x hx hy
    constructor
    · rintro _ ⟨z,hz',rfl⟩
      exact .inl (.inr (Set.mem_iUnion₂.mpr ⟨x,hx,Set.mem_iUnion₂.mpr
        ⟨_,hy,Set.mem_iUnion₂.mpr ⟨z,hz',p.1,p.2,rfl,rfl⟩⟩⟩))
    · exact fun _ h => .inr (Set.mem_iUnion₂.mpr ⟨x,hx,Set.mem_iUnion₂.mpr
        ⟨_,hy,Set.mem_iUnion₂.mpr ⟨_,⟨p,rfl,rfl⟩,h⟩⟩⟩)
  · intro F hf hfs
    let i : I := ⟨F,hf,hfs⟩
    have hw' : {a i,b i} ⊆ S ∪ W ∪ U ∪ Z := fun _ h =>
      .inl (.inl (.inr (Set.mem_iUnion.mpr ⟨i,h⟩)))
    exact ⟨a i,hw' (by simp),b i,hw' (by simp),hab i⟩

theorem exists_block
    (hc : ∀ e : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p e = e})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (hn : ¬ HasTree G A) : ∃ D, Block G A D := by
  let C := {S : Set E // S.Countable}
  have he (S : C) := block_step hc ha hn S.1 S.2
  choose f hf using he
  let d : ℕ → C := Nat.rec ⟨∅,Set.countable_empty⟩ (fun _ S => ⟨f S,(hf S).1⟩)
  let s (i : ℕ) := (d i).1
  have hm : Monotone s := monotone_nat_of_le_succ fun n => (hf (d n)).2.1
  let B := ⋃ i, s i
  have stage {F : Set E} (h : F.Finite) (hs : F ⊆ B) : ∃ n, F ⊆ s n :=
    stage_bound h (P := fun n x => x ∈ s n) (fun _ _ hij _ hx => hm hij hx)
      (fun _ hx => Set.mem_iUnion.mp (hs hx))
  have hstep (p : G) (x : E) (hx : x ∈ B) (hy : p.1 x ∈ B) :
      p • B ⊆ B ∧ symmDiff (p • A) A ⊆ B := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
    have h (n : ℕ) (hin : i ≤ n) (hjn : j ≤ n) :
        p • s n ⊆ s (n+1) ∧ symmDiff (p • A) A ⊆ s (n+1) :=
      (hf (d n)).2.2.1 p x (hm hin hi) (hm hjn hj)
    constructor
    · rintro _ ⟨z,hz,rfl⟩
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hz
      let n := max (max i j) k
      have hl : max i j ≤ n := le_max_left _ _
      exact Set.mem_iUnion.mpr ⟨n+1, (h n ((le_max_left _ _).trans hl)
        ((le_max_right _ _).trans hl)).1 ⟨z,hm (le_max_right _ _) hk,rfl⟩⟩
    · exact fun _ hz => Set.mem_iUnion.mpr
        ⟨max i j + 1,(h _ (le_max_left i j) (le_max_right i j)).2 hz⟩
  have hsplit (F : Set E) (hF : F.Finite) : ∃ x ∈ B, ∃ y ∈ B,
      x ∉ F ∧ y ∉ F ∧ x ∈ A ∧ y ∉ A ∧ ∃ q : G, q.1 y = x := by
    obtain ⟨n,h⟩ := stage (hF.inter_of_left B) Set.inter_subset_right
    obtain ⟨x,hx,y,hy,hx',hy',heq⟩ := (hf (d n)).2.2.2 _ (hF.inter_of_left B) h
    have hxB : x ∈ B := Set.mem_iUnion.mpr ⟨n+1,hx⟩
    have hyB : y ∈ B := Set.mem_iUnion.mpr ⟨n+1,hy⟩
    exact ⟨x,hxB,y,hyB,fun h => hx' ⟨h,hxB⟩,fun h => hy' ⟨h,hyB⟩,heq⟩
  refine ⟨B, Set.countable_iUnion fun i => (d i).2, ?_, ?_, hsplit⟩
  · intro p x hx hy
    have h1 := (hstep p x hx hy).1
    have h2 := (hstep p⁻¹ (p.1 x) hy (by change p.1⁻¹ (p.1 x) ∈ B; simpa)).1
    refine Set.Subset.antisymm h1 fun z hz => ⟨p.1⁻¹ z, h2 ⟨z,hz,rfl⟩, ?_⟩
    change p.1 (p.1⁻¹ z) = z
    simp
  · intro p hp x hx
    obtain ⟨y,hy,_⟩ := hsplit ∅ Set.finite_empty
    have hpy : p.1 y ∈ B := hp ▸ (show p.1 y ∈ p • B from ⟨y,hy,rfl⟩)
    have hn' : x ∉ symmDiff (p • A) A := fun h => hx ((hstep p y hy hpy).2 h)
    rw [Set.mem_symmDiff] at hn'
    tauto

end Stability

open OMA.S_mo_231710
open scoped Pointwise
namespace Stability

variable {E : Type*} {A D : Set E} {G : Subgroup (Equiv.Perm E)}

lemma perm_mem (p : G) (x : E) (B : Set E) : x ∈ p • B ↔ p.1⁻¹ x ∈ B :=
  Set.mem_image_iff_of_inverse p.1.left_inv p.1.right_inv

lemma Block.agree (h : Block G A D) {x : E} (hx : x ∈ D)
    {g p : G} (he : g • D = p • D) (hn : p • D ≠ D) :
    x ∈ g • A ↔ x ∈ p • A := by
  have ho : p.1⁻¹ x ∉ D := fun hh => hn (h.hits p _ hh (by simpa))
  have hs : (p⁻¹ * g) • D = D := by rw [mul_smul, he, inv_smul_smul]
  have hh := h.outside _ hs _ ho
  rw [show g • A = p • ((p⁻¹ * g) • A) by rw [← mul_smul, mul_inv_cancel_left],
    perm_mem, perm_mem p x A]
  exact hh

def shade (G : Subgroup (Equiv.Perm E)) (A D : Set E) (x : E) : Set (Set E) :=
  {B | B ≠ D ∧ ∃ p : G, B = p • D ∧ x ∈ p • A}

lemma Block.shade_iff (h : Block G A D) {x : E} (hx : x ∈ D)
    {p : G} (hp : p • D ≠ D) : p • D ∈ shade G A D x ↔ x ∈ p • A := by
  constructor
  · rintro ⟨_,g,he,hg⟩
    exact (h.agree hx he.symm hp).mp hg
  · exact fun hh => ⟨hp,p,rfl,hh⟩

lemma Block.unbounded (h : Block G A D)
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    {p : G} (hp : p • D ≠ D) :
    {v | (D, v) ∈ pairs G D (p • D)}.Infinite := by
  let O := {v | (D, v) ∈ pairs G D (p • D)}
  have chooseRep (v : O) : ∃ r : G, r • D = v.1 := by
    obtain ⟨g,hg⟩ := v.2
    exact ⟨g * p,(mul_smul g p D).trans (congrArg Prod.snd hg)⟩
  choose r hr using chooseRep
  intro hf
  let : Finite O := hf.to_subtype
  let F := ⋃ v : O, symmDiff (r v • A) A
  have hF : F.Finite := Set.finite_iUnion fun v => ha _ (r v).2
  obtain ⟨x,hx,y,hy,hx',hy',hxa,hya,q,hq⟩ := h.split _ hF
  have hqd := h.hits q y hy (hq.symm ▸ hx)
  have key (g : G) (hg : g • D = D) (z : E) (hz : z ∈ D) (hz' : z ∉ F) :
      z ∈ g • p • A ↔ z ∈ A := by
    let v : O := ⟨g • p • D,g,Prod.ext hg rfl⟩
    have hn : (g * p) • D ≠ D := by
      rw [mul_smul]
      exact fun he => hp (MulAction.injective g (he.trans hg.symm))
    have hm : z ∉ symmDiff (r v • A) A := fun h' => hz' (Set.mem_iUnion.mpr ⟨v,h'⟩)
    rw [Set.mem_symmDiff] at hm
    rw [← mul_smul, ← h.agree hz ((hr v).trans (mul_smul g p D).symm) hn]
    tauto
  have hn : y ∉ p • A := by
    have ht := key 1 (one_smul _ _) y hy hy'
    rw [one_smul] at ht
    exact fun h' => hya (ht.mp h')
  have ht := (key q hqd x hx hx').mpr hxa
  rw [perm_mem, ← hq] at ht
  exact hn (by simpa using ht)

lemma Block.finite_images (h : Block G A D) (K : Subgroup (Equiv.Perm E))
    (hs : K ≤ G) {B : Set E} (hb : ∃ p : G, p • D = B)
    (hk : ∀ x : E, ((fun g : Equiv.Perm E => g x) '' (K : Set (Equiv.Perm E))).Finite) :
    (images K B).Finite := by
  obtain ⟨p,rfl⟩ := hb
  obtain ⟨x,hx,_⟩ := h.split ∅ Set.finite_empty
  let T := (fun g : Equiv.Perm E => g (p.1 x)) '' (K : Set (Equiv.Perm E))
  have pick (y : T) : ∃ g : G, g.1 x = y.1 := by
    obtain ⟨g,hg,he⟩ := y.2
    exact ⟨(⟨g,hs hg⟩ : G) * p,he⟩
  choose r hr using pick
  let : Finite T := (hk (p.1 x)).to_subtype
  apply (Set.finite_range fun y : T => r y • D).subset
  rintro _ ⟨g,hg,rfl⟩
  let q : G := ⟨g,hs hg⟩
  let y : T := ⟨g (p.1 x),g,hg,rfl⟩
  have he : (r y).1 x = (q * p).1 x := hr y
  have hh : ((q * p)⁻¹ * r y).1 x ∈ D := by
    change (q * p).1⁻¹ ((r y).1 x) ∈ D
    rw [he]
    simpa
  have ht := h.hits _ x hx hh
  rw [mul_smul, inv_smul_eq_iff, mul_smul] at ht
  exact ⟨y,ht⟩

end Stability

open OMA.S_mo_231710
open scoped Pointwise
namespace Stability

variable {E : Type*} {A D : Set E} {G : Subgroup (Equiv.Perm E)}

lemma Block.fiber_finite (h : Block G A D) (ho : ∀ e x, (suborbit G e x).Finite)
    (g : G) (a x : E) : {v | ∃ r : G, r.1 a = x ∧ (r*g) • D = v}.Finite := by
  obtain ⟨z,hz,_⟩ := h.split ∅ Set.finite_empty
  let T := {y | ∃ p ∈ G, p a = x ∧ p (g.1 z) = y}
  have pick (y : T) : ∃ p : G, p.1 z = y.1 := by
    obtain ⟨p,hp,_,he⟩ := y.2
    exact ⟨(⟨p,hp⟩ : G) * g,he⟩
  choose r hr using pick
  let : Finite T := (finite_transporter_eval ho a x (g.1 z)).to_subtype
  apply (Set.finite_range fun y : T => r y • D).subset
  rintro _ ⟨p,hp,rfl⟩
  let y : T := ⟨p.1 (g.1 z),p.1,p.2,hp,rfl⟩
  have he : (r y).1 z = (p * g).1 z := hr y
  have hh : ((p * g)⁻¹ * r y).1 z ∈ D := by
    change (p * g).1⁻¹ ((r y).1 z) ∈ D
    rw [he]
    simpa
  have ht := h.hits _ z hz hh
  rw [mul_smul, inv_smul_eq_iff] at ht
  exact ⟨y,ht⟩

lemma Block.remote_finite (h : Block G A D) (ho : ∀ e x, (suborbit G e x).Finite)
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (p : G) {x : E} (hx : x ∈ D) :
    (remote (pairs G D (p • D)) (shade G A D x) D).Finite := by
  let F (a : E) (g : G) := {v | ∃ r : G, r.1 a = x ∧ (r*g) • D = v}
  have hf : (⋃ a ∈ symmDiff (p • A) A, F a 1 ×ˢ F a p).Finite :=
    (show (symmDiff (p • A) A).Finite from ha _ p.2).biUnion fun a _ =>
      (h.fiber_finite ho 1 a x).prod (h.fiber_finite ho p a x)
  apply hf.subset
  rintro _ ⟨⟨⟨r,rfl⟩,hne⟩,h1,h2⟩
  have h3 : (r*p) • D ≠ D := by rw [mul_smul]; exact h2
  change ¬ (r • D ∈ shade G A D x ↔ r • p • D ∈ shade G A D x) at hne
  rw [← mul_smul, h.shade_iff hx h1, h.shade_iff hx h3, mul_smul, perm_mem, perm_mem] at hne
  have he : r.1⁻¹ x ∈ symmDiff (p • A) A := by rw [Set.mem_symmDiff]; tauto
  exact Set.mem_iUnion₂.mpr ⟨_,he,⟨r,by simp,by rw [mul_one]⟩,r,by simp,mul_smul _ _ _⟩

lemma Block.degree_bound (h : Block G A D) (p q : G) (hp : p • D ≠ D) (hq : q • D = D)
    {x : E} (hx : x ∈ D) (h1 : x ∈ p • A) (h2 : x ∉ q • p • A)
    (hf : (remote (pairs G D (p • D)) (shade G A D x) D).Finite)
    (K : Subgroup (Equiv.Perm E)) (hs : K ≤ G) (hpk : p.1 ∈ K) (hqk : q.1 ∈ K)
    (hk : ∀ z : E, ((fun g : Equiv.Perm E => g z) '' (K : Set (Equiv.Perm E))).Finite) :
    {v | (D, v) ∈ pairs K D (p • D)}.ncard ≤
      2 * (remote (pairs G D (p • D)) (shade G A D x) D).ncard := by
  let O := images K D
  let P := shade G A D x ∩ O
  have hO : O.Finite := h.finite_images K hs ⟨1,one_smul _ _⟩ hk
  let r : K := ⟨p.1,hpk⟩
  have he : r • D = p • D := rfl
  have hmem (g : K) : g • D ∈ O := ⟨g.1,g.2,rfl⟩
  have hmem' (g : K) : g • p • D ∈ O := by rw [← he, ← mul_smul]; exact hmem _
  have hr : pairs K D (p • D) ⊆ O ×ˢ O := by
    rintro _ ⟨g,rfl⟩
    exact ⟨hmem g,hmem' g⟩
  have hu : remote (pairs K D (p • D)) P D ⊆ remote (pairs G D (p • D)) (shade G A D x) D := by
    rintro _ ⟨⟨⟨g,rfl⟩,hbad⟩,hn⟩
    refine ⟨⟨⟨⟨g.1,hs g.2⟩,rfl⟩,?_⟩,hn⟩
    simpa only [P,Set.mem_inter_iff,hmem g,hmem' g,and_true] using hbad
  have hq' : (q*p) • D ≠ D := by
    rw [mul_smul]
    exact fun hh => hp (MulAction.injective q (hh.trans hq.symm))
  refine le_trans (split_bound ((hO.prod hO).subset hr) ⟨r,he⟩ (hO.inter_of_right _)
    (fun hh => hh.1.1 rfl) ⟨(h.shade_iff hx hp).mpr h1,hmem r⟩ ?_)
    (Nat.mul_le_mul_left _ (Set.ncard_le_ncard hu hf))
  refine ⟨(q*p) • D,⟨⟨q.1,hqk⟩,Prod.ext hq (mul_smul q p D).symm⟩,hq',fun hh => h2 ?_⟩
  rw [← mul_smul]
  exact (h.shade_iff hx hq').mp hh.1

end Stability

open OMA.S_mo_231710
open scoped Pointwise
namespace Stability

variable {E : Type*} {A D : Set E} {G : Subgroup (Equiv.Perm E)}

def FiniteOrbits (K : Subgroup (Equiv.Perm E)) : Prop :=
  ∀ z : E, ((fun g : Equiv.Perm E => g z) '' (K : Set (Equiv.Perm E))).Finite

def LocallyFiniteOrbits (G : Subgroup (Equiv.Perm E)) : Prop :=
  ∀ S : Set (Equiv.Perm E), S.Finite → S ⊆ G →
    ∃ K : Subgroup (Equiv.Perm E), K ≤ G ∧ S ⊆ K ∧ FiniteOrbits K

theorem Block.fixed (h : Block G A D) (ho : ∀ e x, (suborbit G e x).Finite)
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (hl : LocallyFiniteOrbits G) (p : G) : p • D = D := by
  by_contra hp
  obtain ⟨x,hx,y,hy,hx',hy',hxa,hya,q,hq⟩ := h.split _ (ha _ p.2)
  have hqd := h.hits q y hy (hq.symm ▸ hx)
  have h1 : x ∈ p • A := Classical.byContradiction fun hn => hx' (.inr ⟨hxa,hn⟩)
  have h2 : x ∉ q • p • A := by
    rw [perm_mem, ← hq]
    intro h'
    have hyA : y ∈ p • A := by simpa using h'
    exact hy' (.inl ⟨hyA,hya⟩)
  have hf := h.remote_finite ho ha p hx
  let N := 2 * (remote (pairs G D (p • D)) (shade G A D x) D).ncard
  obtain ⟨s,hs,hsf,hsn⟩ := (h.unbounded ha hp).exists_subset_ncard_eq (N+1)
  have hw (v : s) : ∃ g : G, (g • D, g • p • D) = (D,v.1) := hs v.2
  choose r hr using hw
  let : Finite s := hsf.to_subtype
  let S := insert p.1 (insert q.1 (Set.range fun v : s => (r v).1))
  have hs' : S ⊆ G := by
    rintro _ (rfl | rfl | ⟨v,rfl⟩)
    · exact p.2
    · exact q.2
    · exact (r v).2
  obtain ⟨K,hk,hu,hf'⟩ := hl S (((Set.finite_range _).insert _).insert _) hs'
  have hpk : p.1 ∈ K := hu (Set.mem_insert _ _)
  have hqk : q.1 ∈ K := hu (.inr (Set.mem_insert _ _))
  have hm : s ⊆ {v | (D,v) ∈ pairs K D (p • D)} := by
    intro v hv
    let i : s := ⟨v,hv⟩
    exact ⟨⟨(r i).1,hu (.inr (.inr ⟨i,rfl⟩))⟩,hr i⟩
  have hb : {v | (D,v) ∈ pairs K D (p • D)} ⊆ images K (p • D) := by
    rintro v ⟨g,hg⟩
    exact ⟨g.1,g.2,congrArg Prod.snd hg⟩
  have ht : s.ncard ≤ N := (Set.ncard_le_ncard hm
    ((h.finite_images K hk ⟨p,rfl⟩ hf').subset hb)).trans
      (h.degree_bound p q hp hqd hx h1 h2 hf K hk hpk hqk hf')
  omega

variable [TopologicalSpace E] [DiscreteTopology E]

theorem countable_orbit_of_local
    (hc : ∀ e : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p e = e})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (hl : LocallyFiniteOrbits G) (hn : ¬ HasTree G A) :
    ∃ x : E, ((fun g : Equiv.Perm E => g x) '' (G : Set (Equiv.Perm E))).Countable := by
  obtain ⟨D,h⟩ := exists_block hc ha hn
  obtain ⟨x,hx,_⟩ := h.split ∅ Set.finite_empty
  refine ⟨x,h.small.mono ?_⟩
  rintro _ ⟨p,hp,rfl⟩
  rw [← h.fixed (point_conditions hc ha).1 ha hl ⟨p,hp⟩]
  exact ⟨x,hx,rfl⟩

end Stability

open OMA.S_mo_231710
namespace Stability

variable {E : Type*} [TopologicalSpace E] [DiscreteTopology E]
  {G : Subgroup (Equiv.Perm E)} {A : Set E}

def ExpandCompact (G : Subgroup (Equiv.Perm E)) : Prop :=
  ∀ K : Subgroup (Equiv.Perm E), K ≤ G → IsCompactPerm (K : Set (Equiv.Perm E)) →
    ∀ p ∈ G, ∃ L : Subgroup (Equiv.Perm E), L ≤ G ∧
      IsCompactPerm (L : Set (Equiv.Perm E)) ∧ K ≤ L ∧ p ∈ L

lemma ExpandCompact.local_finite (he : ExpandCompact G) : LocallyFiniteOrbits G := by
  intro S hf hs
  have h : ∃ K : Subgroup (Equiv.Perm E), K ≤ G ∧ S ⊆ K ∧
      IsCompactPerm (K : Set (Equiv.Perm E)) := by
    induction S, hf using Set.Finite.induction_on with
    | empty =>
      refine ⟨⊥, bot_le, Set.empty_subset _, ?_⟩
      simp [IsCompactPerm,coeImg]
    | @insert p S _ _ ih =>
      obtain ⟨K,hk,hk',hc⟩ := ih fun _ h => hs (Set.mem_insert_of_mem _ h)
      obtain ⟨L,hl,hc',hle,hp⟩ := he K hk hc p (hs (Set.mem_insert _ _))
      exact ⟨L,hl,Set.insert_subset hp (fun _ h => hle (hk' h)),hc'⟩
  obtain ⟨K,hk,hk',hc⟩ := h
  refine ⟨K,hk,hk',fun z => ?_⟩
  have hf' := (IsCompact.image hc (show Continuous (fun f : E → E => f z) from
    continuous_apply z)).finite_of_discrete
  apply hf'.subset
  rintro _ ⟨g,hg,rfl⟩
  exact ⟨⇑g,⟨g,hg,rfl⟩,rfl⟩

omit [DiscreteTopology E] in
lemma ExpandCompact.sequence (he : ExpandCompact G)
    (hc : ∀ e : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p e = e})
    (x : E) (hx : ((fun g : Equiv.Perm E => g x) '' (G : Set (Equiv.Perm E))).Countable) :
    ∃ K : ℕ → Subgroup (Equiv.Perm E), Monotone K ∧
      (∀ n, IsCompactPerm (K n : Set (Equiv.Perm E))) ∧
      (∀ n, K n ≤ G) ∧ ∀ g ∈ G, ∃ n, g ∈ K n := by
  obtain ⟨f,hf⟩ := hx.exists_eq_range ⟨x,1,G.one_mem,rfl⟩
  have hp (n : ℕ) : ∃ g ∈ G, g x = f n :=
    (show f n ∈ (fun g : Equiv.Perm E => g x) '' (G : Set (Equiv.Perm E)) by
      rw [hf]; exact ⟨n,rfl⟩)
  choose p hp hpx using hp
  let C := {K : Subgroup (Equiv.Perm E) // K ≤ G ∧ IsCompactPerm (K : Set (Equiv.Perm E))}
  have step (n : ℕ) (K : C) : ∃ L : C, K.1 ≤ L.1 ∧ p n ∈ L.1 := by
    obtain ⟨L,hl,hc',hk,hp'⟩ := he K.1 K.2.1 K.2.2 (p n) (hp n)
    exact ⟨⟨L,hl,hc'⟩,hk,hp'⟩
  choose a ha using step
  let d : ℕ → C := Nat.rec ⟨pointGroup G x,fun _ h => h.1,hc x⟩ a
  let K (n : ℕ) := (d n).1
  have hm : Monotone K := monotone_nat_of_le_succ fun n => (ha n (d n)).1
  refine ⟨K,hm,fun n => (d n).2.2,fun n => (d n).2.1,fun g hg => ?_⟩
  obtain ⟨n,hn⟩ := Set.mem_range.mp (hf ▸
    (show g x ∈ (fun g : Equiv.Perm E => g x) '' (G : Set (Equiv.Perm E)) from ⟨g,hg,rfl⟩))
  have h1 : p n ∈ K (n+1) := (ha n (d n)).2
  have h2 : (p n)⁻¹ * g ∈ K 0 := by
    change _ ∈ pointGroup G x
    exact ⟨G.mul_mem (G.inv_mem (hp n)) hg, by simp [← hn, ← hpx n]⟩
  exact ⟨n+1, by simpa using (K (n+1)).mul_mem h1 (hm (Nat.zero_le (n+1)) h2)⟩

theorem locally_elliptic (he : ExpandCompact G)
    (hc : ∀ e : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p e = e})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite) :
    ∃ T : SimpleGraph (AlmostEq A), T.IsTree ∧ Invariant G T ∧
      ∀ u v : AlmostEq A, T.Adj u v → IsCompactPerm (edgeStab G u v) := by
  by_cases ht : HasTree G A
  · exact finish hc ht
  obtain ⟨x,hx⟩ := countable_orbit_of_local hc ha he.local_finite ht
  obtain ⟨K,hm,hk,hs,hu⟩ := he.sequence hc x hx
  exact compact_union K hm hk hs hu hc ha

end Stability

open OMA.S_mo_231710
namespace Stability

variable {E : Type*} [TopologicalSpace E] [DiscreteTopology E]
  {G : Subgroup (Equiv.Perm E)} {A : Set E}

def joint (G : Subgroup (Equiv.Perm E)) (u v : AlmostEq A) :
    Subgroup (Equiv.Perm E) where
  carrier := {g | g ∈ G ∧ ⇑g '' u.1 = u.1 ∧ ⇑g '' v.1 = v.1}
  one_mem' := ⟨G.one_mem,Set.image_id _,Set.image_id _⟩
  mul_mem' := by
    rintro p q ⟨hp,hu,hv⟩ ⟨hq,hu',hv'⟩
    have h (s : Set E) : ⇑(p * q) '' s = ⇑p '' (⇑q '' s) := (Set.image_image ⇑p ⇑q s).symm
    exact ⟨G.mul_mem hp hq,by rw [h,hu',hu],by rw [h,hv',hv]⟩
  inv_mem' := by
    rintro p ⟨hp,hu,hv⟩
    have h (s : Set E) (hs : ⇑p '' s = s) : ⇑p⁻¹ '' s = s := by
      calc
        _ = ⇑p⁻¹ '' (⇑p '' s) := congrArg (Set.image ⇑p⁻¹) hs.symm
        _ = _ := by rw [Set.image_image]; simp
    exact ⟨G.inv_mem hp,h _ hu,h _ hv⟩

lemma compact_joint (hc : ∀ e : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p e = e})
    {u v : AlmostEq A} (h : u ≠ v) :
    IsCompactPerm (joint G u v : Set (Equiv.Perm E)) := by
  have he : coeImg (joint G u v : Set (Equiv.Perm E)) =
      coeImg (edgeStab G u v) ∩ (carries u.1 u.1 ∩ carries v.1 v.1) := by
    ext f
    constructor
    · rintro ⟨g,⟨hg,hu,hv⟩,rfl⟩
      exact ⟨⟨g,⟨hg,.inl ⟨hu,hv⟩⟩,rfl⟩,(mem_carries _ _ _).mpr hu,(mem_carries _ _ _).mpr hv⟩
    · rintro ⟨⟨g,hg,rfl⟩,hu,hv⟩
      exact ⟨g,⟨hg.1,(mem_carries _ _ _).mp hu,(mem_carries _ _ _).mp hv⟩,rfl⟩
  unfold IsCompactPerm
  rw [he]
  exact IsCompact.inter_right (compact_edge hc h) ((closed_carries _ _).inter (closed_carries _ _))

def LocalFixed (G : Subgroup (Equiv.Perm E)) (A : Set E) (e : E) : Prop :=
  ∀ S : Set (Equiv.Perm E), S.Finite → S ⊆ G →
    ∃ v : AlmostEq A, ∀ g ∈ G, g e = e ∨ g ∈ S → ⇑g '' v.1 = v.1

lemma LocalFixed.enlarge {e : E} (hl : LocalFixed G A e)
    (K : Subgroup (Equiv.Perm E)) (hs : K ≤ G) (hk : IsCompactPerm (K : Set (Equiv.Perm E)))
    {p q : Equiv.Perm E} (hp : p ∈ G) (hq : q ∈ G) :
    ∃ v : AlmostEq A, (∀ g ∈ K, ⇑g '' v.1 = v.1) ∧ ⇑p '' v.1 = v.1 ∧ ⇑q '' v.1 = v.1 := by
  let f := fun g : Equiv.Perm E => g e
  have hf : (f '' (K : Set (Equiv.Perm E))).Finite := by
    apply ((IsCompact.image hk (show Continuous (fun g : E → E => g e) from
      continuous_apply e)).finite_of_discrete).subset
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨⇑g,⟨g,hg,rfl⟩,rfl⟩
  obtain ⟨T,ht,hf',he⟩ := hf.exists_subset_finite_image_eq (s := (K : Set (Equiv.Perm E)))
    (f := f) (Set.Subset.refl _)
  obtain ⟨v,hv⟩ := hl (insert p (insert q T)) ((hf'.insert _).insert _)
    (Set.insert_subset hp (Set.insert_subset hq (fun _ h => hs (ht h))))
  refine ⟨v,?_,hv p hp (.inr (.inl rfl)),hv q hq (.inr (.inr (.inl rfl)))⟩
  intro g hg
  have hm : g e ∈ f '' T := by rw [he]; exact ⟨g,hg,rfl⟩
  obtain ⟨r,hr,hr'⟩ := hm
  change r e = g e at hr'
  have hrg := hs (ht hr)
  have h1 := hv r hrg (.inr (.inr (.inr hr)))
  have h2 := hv (r⁻¹*g) (G.mul_mem (G.inv_mem hrg) (hs hg)) (.inl (by simp [← hr']))
  calc
    _ = ⇑r '' (⇑(r⁻¹*g) '' v.1) := by rw [Set.image_image]; simp
    _ = _ := by rw [h2,h1]

theorem local_fixed_tree {e : E} (hl : LocalFixed G A e)
    (hc : ∀ e : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p e = e})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite) : HasTree G A := by
  by_contra hn
  have he : ExpandCompact G := by
    intro K hs hk p hp
    obtain ⟨u,hu,hpu,_⟩ := hl.enlarge K hs hk hp hp
    have hm : ∃ q ∈ G, ⇑q '' u.1 ≠ u.1 := by
      by_contra! h
      exact hn (star_of_fixed u h)
    obtain ⟨q,hq,hqu⟩ := hm
    obtain ⟨v,hv,hpv,hqv⟩ := hl.enlarge K hs hk hp hq
    have hne : u ≠ v := by rintro rfl; exact hqu hqv
    exact ⟨joint G u v,fun _ h => h.1,compact_joint hc hne,
      fun g hg => ⟨hs hg,hu g hg,hv g hg⟩,hp,hpu,hpv⟩
  obtain ⟨T,ht,hi,_⟩ := locally_elliptic he hc ha
  exact hn ⟨T,ht,hi⟩

universe u

def Remaining : Prop :=
  ∀ (E : Type u) [TopologicalSpace E] [DiscreteTopology E] (G : Subgroup (Equiv.Perm E)),
    IsClosedPerm G → ∀ A : Set E,
    (∀ e : E, IsCompactPerm {g : Equiv.Perm E | g ∈ G ∧ g e = e}) →
    (∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite) →
    Nonempty E → (∀ e : E, ¬ LocalFixed G A e) → HasTree G A

theorem remaining_iff : (
    ∀ (E : Type u) [TopologicalSpace E] [DiscreteTopology E]
      (G : Subgroup (Equiv.Perm E)), IsClosedPerm G → ∀ E' : Set E,
      (∀ e : E, IsCompactPerm {g : Equiv.Perm E | g ∈ G ∧ g e = e}) →
      (∀ g ∈ G, (symmDiff (⇑g '' E') E').Finite) →
    ∃ T : SimpleGraph (AlmostEq E'), T.IsTree ∧ Invariant G T ∧
      ∀ u v : AlmostEq E', T.Adj u v → IsCompactPerm (edgeStab G u v)) ↔ Remaining.{u} := by
  constructor
  · intro h E _ _ G hG A hc ha _ _
    obtain ⟨T,ht,hi,_⟩ := h E G hG A hc ha
    exact ⟨T,ht,hi⟩
  · intro h E _ _ G hG A hc ha
    apply finish hc
    cases isEmpty_or_nonempty E with
    | inl _ =>
      obtain ⟨v,hv⟩ := fixed_of_finite_changes (Set.toFinite (changes G A))
      exact star_of_fixed v hv
    | inr he =>
      by_cases hl : ∃ e, LocalFixed G A e
      · obtain ⟨_,hl⟩ := hl
        exact local_fixed_tree hl hc ha
      · exact h E G hG A hc ha he (not_exists.mp hl)

end Stability

namespace Stability.Cuts
open SimpleGraph

variable {V E : Type*} {f : V → Set E}

def Nested (X : Set (Set E)) : Prop :=
  ∀ i j : E, (∃ u ∈ X, i ∈ u ∧ j ∈ u) → (∃ u ∈ X, i ∈ u ∧ j ∉ u) →
    (∃ u ∈ X, i ∉ u ∧ j ∈ u) → (∃ u ∈ X, i ∉ u ∧ j ∉ u) → False

def Mid (f : V → Set E) (x z y : V) : Prop :=
  ∀ i, (i ∈ f x ↔ i ∈ f y) → (i ∈ f x ↔ i ∈ f z)

lemma Mid.symm {x y z : V} (h : Mid f x z y) : Mid f y z x :=
  fun i hi => hi.trans (h i hi.symm)

def graph (f : V → Set E) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∀ z, Mid f x z y → z = x ∨ z = y
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun z hz => (h.2 z hz.symm).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

structure System (f : V → Set E) : Prop where
  inj : Function.Injective f
  fin : ∀ x y, (symmDiff (f x) (f y)).Finite
  nest : Nested (Set.range f)
  med : ∀ x y z, ∃ w, Mid f x w y ∧ Mid f x w z ∧ Mid f y w z

noncomputable def gap (f : V → Set E) (x y : V) := (symmDiff (f x) (f y)).ncard

lemma gap_comm (f : V → Set E) (x y : V) : gap f x y = gap f y x := by
  unfold gap
  rw [symmDiff_comm]

variable {x y z u v : V}

lemma System.lt (s : System f) (h : Mid f x z y) (hn : z ≠ y) :
    gap f x z < gap f x y := by
  apply Set.ncard_lt_ncard _ (s.fin x y)
  constructor
  · intro i hi
    simp only [Set.mem_symmDiff] at *
    specialize h i
    tauto
  · intro hsub
    apply hn
    apply s.inj
    ext i
    specialize h i
    specialize hsub (a := i)
    simp only [Set.mem_symmDiff] at hsub
    tauto

lemma System.reach (s : System f) (x y : V) : (graph f).Reachable x y := by
  by_cases he : x = y
  · rw [he]
  by_cases h : ∀ z, Mid f x z y → z = x ∨ z = y
  · exact Adj.reachable ⟨he,h⟩
  push Not at h
  obtain ⟨z,hz,hx,hy⟩ := h
  exact (s.reach x z).trans (s.reach z y)
termination_by gap f x y
decreasing_by
  · exact s.lt hz hy
  · rw [gap_comm f z, gap_comm f x]
    exact s.lt hz.symm hx

lemma System.project (s : System f) (h : (graph f).Adj x y) {i : E}
    (hi : i ∈ f x) (hj : i ∉ f y) (hu : i ∈ f u) : Mid f y x u := by
  obtain ⟨w,h₁,h₂,h₃⟩ := s.med x y u
  rcases h.2 w h₁ with rfl | rfl
  · exact h₃
  · exact (hj ((h₂ i (iff_of_true hi hu)).mp hi)).elim

lemma System.matching (s : System f) (h : (graph f).Adj x y) (k : (graph f).Adj u v)
    {i : E} (hx : i ∈ f x) (hy : i ∉ f y) (hu : i ∈ f u) (hv : i ∉ f v) :
    x = u := by
  have h₁ := s.project h hx hy hu
  have h₂ := s.project k hu hv hx
  apply s.inj
  ext j
  have aux (a b c d : V) (ha : i ∈ f a) (hb : i ∉ f b)
      (hc : i ∈ f c) (hd : i ∉ f d) (hp : Mid f b a c) (hq : Mid f d c a)
      (haj : j ∈ f a) (hcj : j ∉ f c) : False := by
    have hbj : j ∈ f b := by specialize hp j; tauto
    have hdj : j ∉ f d := by specialize hq j; tauto
    exact s.nest i j ⟨_,⟨a,rfl⟩,ha,haj⟩ ⟨_,⟨c,rfl⟩,hc,hcj⟩
      ⟨_,⟨b,rfl⟩,hb,hbj⟩ ⟨_,⟨d,rfl⟩,hd,hdj⟩
  exact ⟨fun hj => Classical.byContradiction (aux x y u v hx hy hu hv h₁ h₂ hj),
    fun hj => Classical.byContradiction (aux u v x y hu hv hx hy h₂ h₁ hj)⟩

lemma System.edge (s : System f) (h : (graph f).Adj x y) (k : (graph f).Adj u v)
    {i : E} (hx : i ∈ f x) (hy : i ∉ f y) (hu : i ∈ f u) (hv : i ∉ f v) :
    s(u,v) = s(x,y) := by
  have he := s.matching h k hx hy hu hv
  subst u
  have h₁ : Mid f x y v := by
    obtain ⟨w,hw,hm,hw'⟩ := s.med x y v
    rcases h.2 w hw with rfl | rfl
    · exact (hy ((hw' i (iff_of_false hy hv)).mpr hx)).elim
    · exact hm
  rcases k.2 y h₁ with he | he
  · exact (h.ne he.symm).elim
  · rw [he]

lemma System.bridge (s : System f) (h : (graph f).Adj x y)
    {i : E} (hx : i ∈ f x) (hy : i ∉ f y) : (graph f).IsBridge s(x,y) := by
  rw [isBridge_iff, reachable_iff_reflTransGen]
  intro hr
  suffices aux : ∀ w, Relation.ReflTransGen ((graph f).deleteEdges {s(x,y)}).Adj x w →
      i ∈ f w from hy (aux _ hr)
  intro w hw
  induction hw with
  | refl => exact hx
  | tail _ ha ih =>
    obtain ⟨k,hn⟩ := deleteEdges_adj.mp ha
    exact Classical.byContradiction fun hn' => hn (Set.mem_singleton_iff.mpr
      (s.edge h k hx hy ih hn'))

theorem System.tree (s : System f) [Nonempty V] : (graph f).IsTree := by
  refine ⟨⟨s.reach⟩, isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
  intro x y h
  obtain ⟨i,hi⟩ := Set.symmDiff_nonempty.mpr (s.inj.ne h.ne)
  rcases hi with ⟨hx,hy⟩ | ⟨hy,hx⟩
  · exact s.bridge h hx hy
  · rw [Sym2.eq_swap]
    exact s.bridge h.symm hy hx

end Stability.Cuts

open OMA.S_mo_231710
namespace Stability.Cuts

variable {E : Type*} {A : Set E} {X : Set (Set E)}

def Both (X : Set (Set E)) (i j : E) := ∃ u ∈ X, i ∈ u ∧ j ∈ u

def Allowed (X : Set (Set E)) (u : Set E) :=
  ∀ i j, i ∈ u ∨ j ∈ u ∨ Both X i j →
    ∃ a ∈ X, (i ∈ a ↔ i ∈ u) ∧ (j ∈ a ↔ j ∈ u)

lemma allowed_of_mem {u : Set E} (h : u ∈ X) : Allowed X u :=
  fun _ _ _ => ⟨_,h,Iff.rfl,Iff.rfl⟩

lemma Nested.extend {Y : Set (Set E)} (h : Nested X) (hy : ∀ y ∈ Y, Allowed X y) :
    Nested Y := by
  rintro i j ⟨u,hu,hi,hj⟩ ⟨v,hv,hv₁,hv₂⟩ ⟨w,hw,hw₁,hw₂⟩ ⟨t,ht,ht₁,ht₂⟩
  obtain ⟨a,ha,hai,haj⟩ := hy u hu i j (.inl hi)
  have hab : Both X i j := ⟨a,ha,hai.mpr hi,haj.mpr hj⟩
  obtain ⟨b,hb,hbi,hbj⟩ := hy v hv i j (.inr (.inr hab))
  obtain ⟨c,hc,hci,hcj⟩ := hy w hw i j (.inr (.inr hab))
  obtain ⟨d,hd,hdi,hdj⟩ := hy t ht i j (.inr (.inr hab))
  exact h i j hab ⟨b,hb,hbi.mpr hv₁,mt hbj.mp hv₂⟩
    ⟨c,hc,mt hci.mp hw₁,hcj.mpr hw₂⟩ ⟨d,hd,mt hdi.mp ht₁,mt hdj.mp ht₂⟩

def majority (a b c : Set E) := (a ∩ b) ∪ (b ∩ c) ∪ (c ∩ a)

lemma vote {a b c : Set E} {i : E} (h : i ∈ a ↔ i ∈ b) :
    i ∈ a ↔ i ∈ majority a b c := by
  simp only [majority,Set.mem_inter_iff,Set.mem_union]
  tauto

lemma two_votes (a b c : Set E) (i : E) :
    let P := fun x : Set E => (i ∈ x ↔ i ∈ majority a b c)
    (P a ∧ P b) ∨ (P b ∧ P c) ∨ (P c ∧ P a) := by
  simp only [majority,Set.mem_inter_iff,Set.mem_union]
  by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;> by_cases hc : i ∈ c <;> simp [*]

lemma allowed_majority {a b c : Set E} (ha : Allowed X a) (hb : Allowed X b)
    (hc : Allowed X c) : Allowed X (majority a b c) := by
  intro i j h
  suffices aux : ∃ y, Allowed X y ∧ (i ∈ y ↔ i ∈ majority a b c) ∧
      (j ∈ y ↔ j ∈ majority a b c) by
    obtain ⟨y,hy,h₁,h₂⟩ := aux
    rw [← h₁,← h₂] at h ⊢
    exact hy i j h
  rcases two_votes a b c i with ⟨ia,ib⟩ | ⟨ib,ic⟩ | ⟨ic,ia⟩ <;>
    rcases two_votes a b c j with ⟨ja,jb⟩ | ⟨jb,jc⟩ | ⟨jc,ja⟩ <;>
    first | exact ⟨a,ha,ia,ja⟩ | exact ⟨b,hb,ib,jb⟩ | exact ⟨c,hc,ic,jc⟩

lemma finite_majority (a b c : AlmostEq A) : (symmDiff (majority a.1 b.1 c.1) A).Finite := by
  apply (a.2.union b.2).subset
  intro i hi
  simp only [Set.mem_union,Set.mem_symmDiff,majority,Set.mem_inter_iff] at hi ⊢
  tauto

abbrev Hull (A : Set E) (X : Set (Set E)) :=
  {w : AlmostEq A // Allowed X w.1}

def label (w : Hull A X) := w.val.val

lemma label_inj : Function.Injective (label (A := A) (X := X)) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

def median (x y z : Hull A X) : Hull A X :=
  ⟨⟨_,finite_majority x.val y.val z.val⟩,allowed_majority x.property y.property z.property⟩

theorem hull_system (A : Set E) (hn : Nested X) : System (label (A := A) (X := X)) where
  inj := label_inj
  fin x y := diff_finite x.val y.val
  nest := hn.extend (by rintro _ ⟨w,rfl⟩; exact w.property)
  med x y z := by
    refine ⟨median x y z,fun i hi => vote hi,?_,?_⟩
    · intro i hi
      change i ∈ label x ↔ i ∈ majority (label x) (label y) (label z)
      simp only [majority,Set.mem_union,Set.mem_inter_iff]
      clear * - hi
      tauto
    · intro i hi
      change i ∈ label y ↔ i ∈ majority (label x) (label y) (label z)
      simp only [majority,Set.mem_union,Set.mem_inter_iff]
      clear * - hi
      tauto

lemma comparable (hX : ∀ u ∈ X, (symmDiff u A).Finite) (x y : Hull A X) (h : (graph label).Adj x y) :
    label x ⊆ label y ∨ label y ⊆ label x := by
  have aux (i j : E) (hi : i ∈ label x) (hi' : i ∉ label y)
      (hj : j ∉ label x) (hj' : j ∈ label y) :
      ¬ Both X i j := by
    rintro ⟨a,ha,hai,haj⟩
    let z : Hull A X := ⟨⟨a,hX _ ha⟩,allowed_of_mem ha⟩
    have hm : Mid label x (median x y z) y := fun _ hk => vote hk
    rcases h.2 _ hm with he | he
    · apply hj
      rw [← he]
      exact .inl (.inr ⟨hj',haj⟩)
    · apply hi'
      rw [← he]
      exact .inr ⟨hai,hi⟩
  let a := label x ∩ label y
  have ha : Allowed X a := by
    intro i j hh
    have get (w : Hull A X) (hi : i ∈ w.val.val ↔ i ∈ a) (hj : j ∈ w.val.val ↔ j ∈ a) :
        ∃ b ∈ X, (i ∈ b ↔ i ∈ a) ∧ (j ∈ b ↔ j ∈ a) := by
      rw [← hi,← hj] at hh ⊢
      exact w.property i j hh
    have rev (hij : Both X i j) : Both X j i := by
      obtain ⟨u,hu,h₁,h₂⟩ := hij
      exact ⟨u,hu,h₂,h₁⟩
    by_cases hx : i ∈ label x → i ∈ label y
    · by_cases hj : j ∈ label x → j ∈ label y
      · exact get x ⟨fun h => ⟨h,hx h⟩,And.left⟩ ⟨fun h => ⟨h,hj h⟩,And.left⟩
      push Not at hj
      by_cases hy : i ∈ label y → i ∈ label x
      · exact get y ⟨fun h => ⟨hy h,h⟩,And.right⟩ ⟨fun h => (hj.2 h).elim,And.right⟩
      push Not at hy
      rcases hh with h | h | h
      · exact (hy.2 h.1).elim
      · exact (hj.2 h.2).elim
      · exact (aux j i hj.1 hj.2 hy.2 hy.1 (rev h)).elim
    push Not at hx
    by_cases hy : j ∈ label y → j ∈ label x
    · exact get y ⟨fun h => (hx.2 h).elim,And.right⟩ ⟨fun h => ⟨hy h,h⟩,And.right⟩
    push Not at hy
    rcases hh with h | h | h
    · exact (hx.2 h.2).elim
    · exact (hy.2 h.1).elim
    · exact (aux i j hx.1 hx.2 hy.2 hy.1 h).elim
  have hf : (symmDiff a A).Finite := by
    apply (x.val.2.union y.val.2).subset
    intro i hi
    change i ∈ symmDiff (label x ∩ label y) A at hi
    change i ∈ symmDiff (label x) A ∪ symmDiff (label y) A
    simp only [Set.mem_symmDiff,Set.mem_inter_iff,Set.mem_union] at hi ⊢
    clear * - hi
    tauto
  let z : Hull A X := ⟨⟨a,hf⟩,ha⟩
  have hm : Mid label x z y := fun _ hk => ⟨fun h => ⟨h,hk.mp h⟩,And.left⟩
  rcases h.2 _ hm with he | he
  · left
    exact fun i hi => (show i ∈ label z from he.symm ▸ hi).2
  · right
    exact fun i hi => (show i ∈ label z from he.symm ▸ hi).1

end Stability.Cuts

namespace Stability.Cuts

variable {V E : Type*} {f : V → Set E} {x y z : V}

lemma System.split (s : System f) (h : Mid f x z y) (w : V) :
    Mid f w z x ∨ Mid f w z y := by
  by_contra! hn
  unfold Mid at hn
  push Not at hn
  obtain ⟨⟨i,hi,hi'⟩,j,hj,hj'⟩ := hn
  have hiy : i ∈ f z ↔ i ∈ f y := by
    have ha := h i
    clear * - ha hi hi'
    tauto
  have hjx : j ∈ f z ↔ j ∈ f x := by
    have ha := h j
    clear * - ha hj hj'
    tauto
  have all (p q : Prop) : ∃ a ∈ Set.range f, (i ∈ a ↔ p) ∧ (j ∈ a ↔ q) := by
    by_cases hp : i ∈ f w ↔ p
    · by_cases hq : j ∈ f w ↔ q
      · exact ⟨_,⟨w,rfl⟩,hp,hq⟩
      · refine ⟨_,⟨x,rfl⟩,hi.symm.trans hp,hjx.symm.trans ?_⟩
        clear * - hj' hq
        tauto
    · have hzp : i ∈ f z ↔ p := by clear * - hi' hp; tauto
      by_cases hq : j ∈ f w ↔ q
      · exact ⟨_,⟨y,rfl⟩,hiy.symm.trans hzp,hj.symm.trans hq⟩
      · refine ⟨_,⟨z,rfl⟩,hzp,?_⟩
        clear * - hj' hq
        tauto
  exact s.nest i j (by simpa using all True True) (by simpa using all True False)
    (by simpa using all False True) (by simpa using all False False)

variable {H : Type*} [Group H] [MulAction H V]

lemma graph_smul (p : Equiv.Perm E) (g : H) (he : ∀ a, f (g • a) = ⇑p '' f a)
    (h : (graph f).Adj x y) : (graph f).Adj (g • x) (g • y) := by
  refine ⟨(MulAction.injective g).ne h.ne,?_⟩
  intro w hw
  obtain ⟨z,rfl⟩ := MulAction.surjective g w
  have hz : Mid f x z y := by
    intro i
    specialize hw (p i)
    have hm (a : V) : p i ∈ f (g • a) ↔ i ∈ f a := by
      rw [he]
      exact (mem_carries p _ _).mpr rfl i |>.symm
    simpa only [hm] using hw
  rcases h.2 z hz with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

theorem System.fixed (s : System f)
    (hc : ∀ a b, (graph f).Adj a b → f a ⊆ f b ∨ f b ⊆ f a)
    (he : ∀ g : H, ∀ a b, gap f (g • a) (g • b) = gap f a b)
    (ho : ∀ g : H, ∀ a b, f a ⊆ f b → f (g • a) ⊆ f (g • b))
    (w : V) (hb : ∃ n, ∀ g : H, gap f (g • w) w ≤ n) :
    ∃ a : V, ∀ g : H, g • a = a := by
  classical
  let B (n : ℕ) (a : V) := ∀ g : H, gap f (g • w) a ≤ n
  have hex : ∃ n, ∃ a, B n a := by
    obtain ⟨n,hn⟩ := hb
    exact ⟨n,w,hn⟩
  let n := Nat.find hex
  obtain ⟨a,ha⟩ := Nat.find_spec hex
  have hadj (u v : V) (hu : B n u) (hv : B n v) (hne : u ≠ v) : (graph f).Adj u v := by
    refine ⟨hne,fun z hz => ?_⟩
    by_contra! hn
    have hlt (g : H) : gap f (g • w) z < n := by
      rcases s.split hz (g • w) with h | h
      · exact (s.lt h hn.1).trans_le (hu g)
      · exact (s.lt h hn.2).trans_le (hv g)
    have hp := hlt 1
    have hl : n ≤ n - 1 := Nat.find_min' hex ⟨z,fun g => by have := hlt g; omega⟩
    omega
  have least : ∃ b, B n b ∧ ∀ c, B n c → f b ⊆ f c := by
    by_cases h : ∀ c, B n c → f a ⊆ f c
    · exact ⟨a,ha,h⟩
    push Not at h
    obtain ⟨b,hb,hn⟩ := h
    have hne : a ≠ b := by rintro rfl; exact hn (Set.Subset.refl _)
    have hba := (hc a b (hadj a b ha hb hne)).resolve_left hn
    refine ⟨b,hb,fun c hC => ?_⟩
    by_contra hbc
    have hcb := (hc b c (hadj b c hb hC (by rintro rfl; exact hbc (Set.Subset.refl _)))).resolve_left hbc
    have hac : a ≠ c := by rintro rfl; exact hbc hba
    have hm : Mid f a b c := fun i hi => ⟨fun hi' => hcb (hi.mp hi'),fun hi' => hba hi'⟩
    rcases (hadj a c ha hC hac).2 b hm with h | h
    · exact hne h.symm
    · apply hbc; rw [h]
  obtain ⟨b,hb,hm⟩ := least
  have hsub (g : H) : f b ⊆ f (g • b) := by
    apply hm
    intro k
    simpa only [mul_smul, smul_inv_smul] using
      (he g ((g⁻¹ * k) • w) b).trans_le (hb (g⁻¹ * k))
  exact ⟨b, fun g => s.inj (Set.Subset.antisymm
    (by simpa using ho g _ _ (hsub g⁻¹)) (hsub g))⟩

end Stability.Cuts

open OMA.S_mo_231710
namespace Stability.Cuts

variable {E : Type*} {A : Set E} {X : Set (Set E)} {G : Subgroup (Equiv.Perm E)}

def Stable (G : Subgroup (Equiv.Perm E)) (X : Set (Set E)) :=
  ∀ g ∈ G, ∀ u ∈ X, ⇑g '' u ∈ X

lemma image_at (p : Equiv.Perm E) (i : E) (u : Set E) :
    p i ∈ ⇑p '' u ↔ i ∈ u := ((mem_carries p u _).mpr rfl i).symm

lemma Stable.map (h : Stable G X) {g : Equiv.Perm E} (hg : g ∈ G) {u : Set E}
    (hu : Allowed X u) : Allowed X (⇑g '' u) := by
  intro i j
  obtain ⟨i,rfl⟩ := g.surjective i
  obtain ⟨j,rfl⟩ := g.surjective j
  rw [image_at,image_at]
  intro hh
  have hb : Both X (g i) (g j) → Both X i j := by
    rintro ⟨a,ha,hi,hj⟩
    exact ⟨_,h _ (G.inv_mem hg) a ha,
      ⟨g i,hi,by simp⟩,⟨g j,hj,by simp⟩⟩
  obtain ⟨a,ha,hi,hj⟩ := hu i j (hh.imp_right (Or.imp_right hb))
  exact ⟨_,h _ hg a ha,(image_at g i a).trans hi,(image_at g j a).trans hj⟩

abbrev hullAction (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite) (hs : Stable G X) :
    MulAction G (Hull A X) where
  smul g x := ⟨⟨_,image_finite ha g.1 g.2 x.val⟩,hs.map g.2 x.property⟩
  one_smul x := label_inj (Set.image_id (label x))
  mul_smul g h x := label_inj (Set.image_image ⇑g.1 ⇑h.1 (label x)).symm

lemma System.hull_fixed (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite) (hs : Stable G X)
    (hX : ∀ u ∈ X, (symmDiff u A).Finite)
    (s : System (label (A := A) (X := X))) (w : Hull A X) (u : AlmostEq A) :
    letI := hullAction ha hs
    ∃ v : Hull A X, ∀ g : G, ⇑g.val '' u.val = u.val → g • v = v := by
  let := hullAction ha hs
  let := vertexAction ha
  let H := MulAction.stabilizer G u
  have he (g : H) (v : Hull A X) : label (g • v) = ⇑g.val.val '' label v := rfl
  have hd (g : H) (a b : Hull A X) : gap label (g • a) (g • b) = gap label a b := by
    unfold gap
    rw [he,he,← Set.image_symmDiff g.val.val.injective,Set.ncard_image_of_injective _
      g.val.val.injective]
  have ho (g : H) (a b : Hull A X) (hab : label a ⊆ label b) :
      label (g • a) ⊆ label (g • b) := by
    rw [he,he]
    exact Set.image_mono hab
  have hb : ∃ n, ∀ g : H, gap label (g • w) w ≤ n := by
    let D := symmDiff (label w) u.val
    have hf : D.Finite := diff_finite w.val u
    refine ⟨D.ncard + D.ncard, fun g => ?_⟩
    let p := g.val.val
    have hp : ⇑p '' u.val = u.val :=
      congrArg Subtype.val (show g.val • u = u from g.property)
    have hsub : symmDiff (label (g • w)) (label w) ⊆ ⇑p '' D ∪ D := by
      unfold D
      rw [he,Set.image_symmDiff p.injective,hp,symmDiff_comm (label w) u.val]
      exact symmDiff_triangle _ _ _
    exact (Set.ncard_le_ncard hsub ((hf.image _).union hf)).trans
      ((Set.ncard_union_le _ _).trans (by rw [Set.ncard_image_of_injective _ p.injective]))
  obtain ⟨v,hv⟩ := s.fixed (comparable hX) hd ho w hb
  exact ⟨v,fun g hg => hv ⟨g,Subtype.ext hg⟩⟩

theorem nested_tree (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (hs : Stable G X) (hX : ∀ u ∈ X, (symmDiff u A).Finite)
    (hx : X.Nonempty) (hn : Nested X) : HasTree G A := by
  obtain ⟨a,h⟩ := hx
  let w : Hull A X := ⟨⟨a,hX _ h⟩,allowed_of_mem h⟩
  let : Nonempty (Hull A X) := ⟨w⟩
  let := hullAction ha hs
  have s := hull_system A hn
  apply transfer ha s.tree _ (fun x => x.val) Subtype.val_injective (fun _ _ => rfl)
    (s.hull_fixed ha hs hX w)
  exact fun g _ _ => graph_smul g.val g (fun _ => rfl)

def orbit (G : Subgroup (Equiv.Perm E)) (A : Set E) :=
  {u | ∃ g ∈ G, ⇑g '' A = u}

theorem orbit_tree (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (u : AlmostEq A) (hn : Nested (orbit G u.val)) : HasTree G A := by
  refine nested_tree (X := orbit G u.val) ha ?_ ?_ ⟨_,1,G.one_mem,rfl⟩ hn
  · rintro g hg _ ⟨k,hk,rfl⟩
    exact ⟨g*k,G.mul_mem hg hk,(Set.image_image ⇑g ⇑k u.val).symm⟩
  · rintro _ ⟨g,hg,rfl⟩
    exact image_finite ha g hg u

end Stability.Cuts

namespace Stability.Cuts
open Filter

variable {I V : Type*}

lemma cover_count (S T : I → Set V) (hs : ∀ i, (S i).Finite) (ht : ∀ i, (T i).Finite)
    (p : I → V → V) (hi : ∀ i, Function.Injective (p i))
    (hm : ∀ i, Set.MapsTo (p i) (S i) (T i))
    (hc : ∀ i j x, x ∈ S i → p i x ∈ T j → x ∈ S j)
    (F : Finset I) : (⋃ i ∈ F, S i).ncard ≤ (⋃ i ∈ F, T i).ncard := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F _ ih =>
    simp only [Finset.set_biUnion_insert]
    erw [← Set.ncard_sdiff_add_ncard _ _ (hs i) (F.finite_toSet.biUnion (fun j _ => hs j)),
        ← Set.ncard_sdiff_add_ncard _ _ (ht i) (F.finite_toSet.biUnion (fun j _ => ht j))]
    refine Nat.add_le_add (Set.ncard_le_ncard_of_injOn (p i) ?_ (hi i).injOn (ht i).sdiff) ih
    intro x hx
    refine ⟨hm i hx.1,fun h => hx.2 ?_⟩
    obtain ⟨j,hj,hxj⟩ := Set.mem_iUnion₂.mp h
    exact Set.mem_iUnion₂.mpr ⟨j,hj,hc i j x hx.1 hxj⟩

lemma lock_value (U : Ultrafilter ℕ) (f : ℕ → V) :
    ∀ᶠ n in U, ∀ v, (∀ᶠ m in U, f m = v) → f n = v := by
  by_cases h : ∃ v, ∀ᶠ m in U, f m = v
  · obtain ⟨v,hv⟩ := h
    filter_upwards [hv] with n hn w hw
    obtain ⟨m,hm,h'⟩ := (hv.and hw).exists
    exact hn.trans (hm.symm.trans h')
  exact Eventually.of_forall fun _ v hv => (h ⟨v,hv⟩).elim

structure Neighborhoods (V : Type*) where
  ball : ℕ → V → Set V
  finite : ∀ k x, (ball k x).Finite
  reverse : ∀ k x, {y | x ∈ ball k y}.Finite

namespace Neighborhoods

variable (B : Neighborhoods V)

noncomputable def volume (x : I → V) : Lex (ℕ → ℕ) :=
  toLex fun k => (⋃ i, B.ball k (x i)).ncard

def Preserves (p : Equiv.Perm V) :=
  ∀ k x y, p y ∈ B.ball k (p x) ↔ y ∈ B.ball k x

lemma compare_volumes [Finite I] (x y : I → V) (p : I → Equiv.Perm V)
    (hp : ∀ i, B.Preserves (p i)) (hy : ∀ i, p i (x i) = y i) (k : ℕ)
    (hc : ∀ i j z, z ∈ B.ball k (x i) → p i z ∈ B.ball k (y j) → z ∈ B.ball k (x j)) :
    B.volume x k ≤ B.volume y k := by
  let := Fintype.ofFinite I
  have h := cover_count (fun i => B.ball k (x i)) (fun i => B.ball k (y i))
    (fun _ => B.finite _ _) (fun _ => B.finite _ _) (fun i => ⇑(p i))
    (fun i => (p i).injective) (fun i z hz => by rw [← hy i]; exact (hp i _ _ _).mpr hz)
    hc Finset.univ
  simpa [volume] using h

lemma stabilize [Finite I] (U : Ultrafilter ℕ) (x : ℕ → I → V)
    (p : ℕ → I → Equiv.Perm V) (hp : ∀ n i, B.Preserves (p n i))
    (ht : ∀ᶠ n in U, ∀ i, p n i (x 0 i) = x n i) :
    ∀ᶠ n in U, ∀ k, ∀ᶠ m in U, B.volume (x n) k ≤ B.volume (x m) k := by
  let r (i j : I) (m : ℕ) := (p m i).symm (x m j)
  have h : ∀ᶠ n in U, ∀ i j : I, ∀ v, (∀ᶠ m in U, r i j m = v) → r i j n = v :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => lock_value U (r i j)
  filter_upwards [h,ht] with n hn hn' k
  have hs : ∀ᶠ m in U, ∀ i j : I, ∀ z ∈ B.ball k (x n i),
      (p n i).symm z ∈ B.ball k (r i j m) → (p n i).symm z ∈ B.ball k (r i j n) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (eventually_all_finite (B.finite _ _)).mpr fun z _ => ?_
    by_cases hz : (p n i).symm z ∈ B.ball k (r i j n)
    · exact Eventually.of_forall fun _ _ => hz
    apply Eventually.mono (p := fun m => (p n i).symm z ∉ B.ball k (r i j m))
    · apply Ultrafilter.eventually_not.mpr
      intro he
      have he' : ∀ᶠ m in U, ∃ v ∈ {y | (p n i).symm z ∈ B.ball k y}, r i j m = v :=
        he.mono fun _ hm => ⟨_,hm,rfl⟩
      obtain ⟨v,hv,hv'⟩ := (Ultrafilter.eventually_exists_mem_iff (B.reverse _ _)).mp he'
      exact hz (by rw [hn i j v hv']; exact hv)
    exact fun _ hm hh => (hm hh).elim
  filter_upwards [ht,hs] with m hm hm'
  apply B.compare_volumes _ _ (fun i => (p n i).symm.trans (p m i)) _ _ k
  · intro i j z hz hz'
    have eq (l : ℕ) : (p l i) (r i j l) = x l j := Equiv.apply_symm_apply _ _
    have aux := hm' i j z hz ((hp m i k _ _).mp (by rw [eq]; exact hz'))
    simpa only [eq,Equiv.apply_symm_apply] using (hp n i k _ _).mpr aux
  · intro i l a b
    change p m i _ ∈ B.ball l (p m i _) ↔ _
    rw [hp m i]
    simpa only [Equiv.apply_symm_apply] using
      (hp n i l ((p n i).symm a) ((p n i).symm b)).symm
  · intro i
    simp only [Equiv.trans_apply, ← hn' i, Equiv.symm_apply_apply, hm]

end Neighborhoods
end Stability.Cuts

namespace Stability.Cuts.Neighborhoods
open Filter

variable {I V : Type*} [Finite I] (B : Neighborhoods V)

def Homogeneous := ∀ a b : V, ∃ p : Equiv.Perm V, B.Preserves p ∧ p a = b

def Overlap := ∀ a b : V, ∃ k z, z ∈ B.ball k a ∧ z ∈ B.ball k b

lemma lower (ht : B.Homogeneous) (U : Ultrafilter ℕ) (x : ℕ → I → V) :
    ∀ᶠ n in U, ∀ k, ∀ᶠ m in U, B.volume (x n) k ≤ B.volume (x m) k := by
  choose p hp he using fun n i => ht (x 0 i) (x n i)
  exact B.stabilize U x p hp (Eventually.of_forall he)

lemma stationary (ht : B.Homogeneous) (x : ℕ → I → V)
    (hx : Antitone (fun n => B.volume (x n))) :
    ∃ n, ∀ m ≥ n, B.volume (x m) = B.volume (x n) := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨n,hn⟩ := (B.lower ht U x).exists
  refine ⟨n,fun m h => (hx h).eq_or_lt.resolve_right ?_⟩
  intro hh
  change B.volume (x m) < B.volume (x n) at hh
  obtain ⟨k,hk,hl⟩ := hh
  have hp : ∀ᶠ r in U, ∀ j ∈ Set.Iic k, B.volume (x n) j ≤ B.volume (x r) j :=
    (eventually_all_finite (Set.finite_Iic k)).mpr fun j _ => hn j
  obtain ⟨r,hr,hr'⟩ := (hp.and ((eventually_ge_atTop m).filter_mono
    (Ultrafilter.of_le (atTop : Filter ℕ)))).exists
  have hlt : B.volume (x m) < B.volume (x r) := by
    apply lt_of_not_ge
    intro hle
    rcases hle.eq_or_lt with he | ⟨i,hi,hi'⟩
    · exact hl.not_ge ((hr k Set.self_mem_Iic).trans_eq (congrArg (fun t : Lex (ℕ → ℕ) => t k) he))
    · rcases lt_trichotomy i k with hi₁ | rfl | hi₁
      · exact hi'.not_ge ((hk i hi₁).trans_le (hr i (Set.mem_Iic.mpr hi₁.le)))
      · exact (hi'.trans hl).not_ge (hr i Set.self_mem_Iic)
      · exact hl.not_ge ((hr k Set.self_mem_Iic).trans_eq (hi k hi₁))
  exact hlt.not_ge (hx hr')

def area (x : I → V) (S : Set I) (k : ℕ) := ⋃ i : S, B.ball k (x i)

lemma finite_area (x : I → V) (S : Set I) (k : ℕ) : (B.area x S k).Finite :=
  Set.finite_iUnion fun i => B.finite k (x i)

omit [Finite I] in
lemma divide (x : I → V) (S : Set I) (k : ℕ) :
    B.volume x k = (B.area x S k ∪ B.area x Sᶜ k).ncard := by
  unfold volume area
  simp only [Pi.toLex_apply]
  congr 1
  ext z
  simp only [Set.mem_iUnion,Set.mem_union]
  constructor
  · rintro ⟨i,hi⟩
    by_cases h : i ∈ S
    · exact .inl ⟨⟨i,h⟩,hi⟩
    · exact .inr ⟨⟨i,h⟩,hi⟩
  · rintro (⟨i,hi⟩ | ⟨i,hi⟩) <;> exact ⟨_,hi⟩

lemma rigid (ht : B.Homogeneous) (ho : B.Overlap) (U : Ultrafilter ℕ)
    (x : ℕ → I → V) (hx : ∀ m n, B.volume (x m) = B.volume (x n))
    (i : I) (hi : ∀ m, x m i = x 0 i) :
    ∃ a, ∀ᶠ m in U, x m = a := by
  let S := {j : I | ∃ v, ∀ᶠ m in U, x m j = v}
  have his : i ∈ S := ⟨_,Eventually.of_forall hi⟩
  have hs : ∀ᶠ n in U, ∀ᶠ m in U, ∀ j ∈ S, x m j = x n j := by
    have aux : ∀ᶠ n in U, ∀ j ∈ S, ∀ᶠ m in U, x m j = x n j := by
      refine (eventually_all_finite S.toFinite).mpr fun j hj => ?_
      obtain ⟨v,hv⟩ := hj
      exact hv.mono fun n hn => hn.symm ▸ hv
    exact aux.mono fun _ hn => (eventually_all_finite S.toFinite).mpr hn
  have hv (T : Set I) : ∀ᶠ n in U, ∀ k, ∀ᶠ m in U,
      (B.area (x n) T k).ncard ≤ (B.area (x m) T k).ncard :=
    B.lower ht U (fun m (j : T) => x m j)
  obtain ⟨n,hn,hn₁,hn₂⟩ := (hs.and ((hv S).and (hv Sᶜ))).exists
  refine ⟨x n,?_⟩
  suffices hall : ∀ j, j ∈ S from hn.mono fun _ h => funext fun j => h j (hall j)
  intro j
  by_contra hj
  obtain ⟨k,z,hzi,hzj⟩ := ho (x n i) (x n j)
  have he : ∀ᶠ m in U, Disjoint (B.area (x m) S k) (B.area (x m) Sᶜ k) := by
    have avoid : ∀ᶠ m in U, ∀ t ∈ B.area (x n) S k, ∀ l ∈ Sᶜ, t ∉ B.ball k (x m l) := by
      refine (eventually_all_finite (B.finite_area _ _ _)).mpr fun t _ =>
        (eventually_all_finite (Set.toFinite _)).mpr fun l hl => Ultrafilter.eventually_not.mpr ?_
      intro hm
      have hu : ∀ᶠ m in U, ∃ v ∈ {v | t ∈ B.ball k v}, x m l = v :=
        hm.mono fun _ h => ⟨_,h,rfl⟩
      obtain ⟨v,_,hv'⟩ := (Ultrafilter.eventually_exists_mem_iff (B.reverse _ _)).mp hu
      exact hl ⟨v,hv'⟩
    filter_upwards [hn,avoid] with m hm hav
    apply Set.disjoint_left.mpr
    intro t ht ht'
    obtain ⟨l,hl⟩ := Set.mem_iUnion.mp ht
    obtain ⟨r,hr⟩ := Set.mem_iUnion.mp ht'
    rw [hm l l.property] at hl
    exact hav t (Set.mem_iUnion.mpr ⟨l,hl⟩) r r.property hr
  obtain ⟨m,hm,hm₁,hm₂⟩ := (he.and ((hn₁ k).and (hn₂ k))).exists
  have hne : ¬ Disjoint (B.area (x n) S k) (B.area (x n) Sᶜ k) :=
    fun h => Set.disjoint_left.mp h (Set.mem_iUnion.mpr ⟨⟨i,his⟩,hzi⟩)
      (Set.mem_iUnion.mpr ⟨⟨j,hj⟩,hzj⟩)
  have hlt : B.volume (x n) k < B.volume (x m) k := by
    rw [B.divide _ S,B.divide (x m) S,Set.ncard_union_eq hm
      (B.finite_area _ _ _) (B.finite_area _ _ _)]
    exact (Set.ncard_union_lt (B.finite_area _ _ _) (B.finite_area _ _ _) hne).trans_le
      (Nat.add_le_add hm₁ hm₂)
  rw [hx n m] at hlt
  exact lt_irrefl _ hlt

end Stability.Cuts.Neighborhoods

namespace Stability.Cuts.Neighborhoods
open Filter

variable {I V C W : Type*} (B : Neighborhoods V)

noncomputable def shadow (s : Set V) : Lex (ℕ → ℕ) :=
  toLex fun k => (⋃ v ∈ s, B.ball k v).ncard

lemma shadow_range (x : I → V) : B.shadow (Set.range x) = B.volume x := by
  simp [shadow,volume]

lemma volume_move (x : I → V) {p : Equiv.Perm V} (hp : B.Preserves p) :
    B.volume (p ∘ x) = B.volume x := by
  unfold volume
  apply toLex.injective
  funext k
  have h : (⋃ i, B.ball k ((p ∘ x) i)) = ⇑p '' (⋃ i, B.ball k (x i)) := by
    ext z
    obtain ⟨a,rfl⟩ := p.surjective z
    rw [show p a ∈ ⇑p '' (⋃ i, B.ball k (x i)) ↔ a ∈ (⋃ i, B.ball k (x i)) from
      ((mem_carries p _ _).mpr rfl a).symm]
    simp only [Function.comp_apply,Set.mem_iUnion]
    exact exists_congr fun i => hp k (x i) a
  exact (congrArg Set.ncard h).trans (Set.ncard_image_of_injective _ p.injective)

lemma enumerate_support (s : Set V) (hs : s.Finite) {k : ℕ} (hk : s.ncard = k) :
    ∃ x : Fin k → V, Set.range x = s := by
  let := hs.fintype
  let e := (Fintype.equivFinOfCardEq (α := s) (n := k) (by
    rw [← Nat.card_eq_fintype_card]; exact hk)).symm
  refine ⟨Subtype.val ∘ e,?_⟩
  rw [e.surjective.range_comp,Subtype.range_coe]

lemma normalize [Finite I] (ht : B.Homogeneous) (ho : B.Overlap)
    (x : ℕ → I → V) (hx : ∀ m n, B.volume (x m) = B.volume (x n)) :
    ∃ a : I → V, ∀ᶠ m in Ultrafilter.of (atTop : Filter ℕ),
      ∃ p : Equiv.Perm V, B.Preserves p ∧ p ∘ x m = a := by
  cases isEmpty_or_nonempty I with
  | inl _ =>
    exact ⟨x 0,Eventually.of_forall fun _ => ⟨1,fun _ _ _ => Iff.rfl,funext fun i => isEmptyElim i⟩⟩
  | inr h =>
    obtain ⟨i⟩ := h
    choose p hp he using fun n => ht (x n i) (x 0 i)
    let y (n : ℕ) := p n ∘ x n
    have hy (m n : ℕ) : B.volume (y m) = B.volume (y n) := by
      exact (B.volume_move _ (hp m)).trans ((hx m n).trans (B.volume_move _ (hp n)).symm)
    obtain ⟨a,ha⟩ := B.rigid ht ho (Ultrafilter.of (atTop : Filter ℕ)) y hy i
      (fun n => (he n).trans (he 0).symm)
    exact ⟨a,ha.mono fun m hm => ⟨_,hp m,hm⟩⟩

variable [LinearOrder W]

theorem measure_wf (ht : B.Homogeneous) (ho : B.Overlap)
    (d : C → Set V) (hd : ∀ a, (d a).Finite) (w : C → W)
    (hsize : ∀ a b, w a < w b → (d a).ncard ≤ (d b).ncard)
    (hvol : ∀ a b, w a < w b → (d a).ncard = (d b).ncard →
      B.shadow (d a) ≤ B.shadow (d b))
    (hf : ∀ s : Set V, s.Finite → {t | ∃ a, w a = t ∧
      ∃ p : Equiv.Perm V, B.Preserves p ∧ ⇑p '' d a = s}.Finite) :
    WellFounded (fun a b => w a < w b) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨c,hc⟩
  have hw : StrictAnti (fun n => w (c n)) := strictAnti_nat_of_succ_lt hc
  classical
  have hex : ∃ k, ∃ n, (d (c n)).ncard = k := ⟨_,0,rfl⟩
  obtain ⟨N,hN⟩ := Nat.find_spec hex
  let a (n : ℕ) := c (N + n)
  have hk (n : ℕ) : (d (a n)).ncard = (d (c N)).ncard := by
    refine le_antisymm ?_ (hN.trans_le (Nat.find_min' hex ⟨N+n,rfl⟩))
    cases n with
    | zero => exact le_rfl
    | succ n => exact hsize _ _ (hw (show N < N + (n+1) by omega))
  have hv : Antitone (fun n => B.shadow (d (a n))) := by
    intro m n h
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    exact hvol _ _ (hw (show N + m < N + n by omega)) ((hk n).trans (hk m).symm)
  choose x hx using fun n => enumerate_support _ (hd (a n)) (hk n)
  simp_rw [← hx,B.shadow_range] at hv
  obtain ⟨L,hL⟩ := B.stationary ht x hv
  obtain ⟨b,hb⟩ := B.normalize ht ho (fun n => x (L+n)) (fun m n =>
    (hL _ (Nat.le_add_right L m)).trans (hL _ (Nat.le_add_right L n)).symm)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let T := {t | ∃ z, w z = t ∧ ∃ p : Equiv.Perm V,
    B.Preserves p ∧ ⇑p '' d z = Set.range b}
  have hm : ∀ᶠ n in U, ∃ t ∈ T, w (a (L+n)) = t := by
    filter_upwards [hb] with n hn
    obtain ⟨p,hp,he⟩ := hn
    refine ⟨_,⟨a (L+n),rfl,p,hp,?_⟩,rfl⟩
    rw [← hx,← Set.range_comp,he]
  obtain ⟨t,_,h⟩ := (Ultrafilter.eventually_exists_mem_iff
    (hf _ (Set.finite_range b))).mp hm
  obtain ⟨n,hn⟩ := h.exists
  obtain ⟨m,hm,hgt⟩ := (h.and ((eventually_gt_atTop n).filter_mono
    (Ultrafilter.of_le (atTop : Filter ℕ)))).exists
  exact (hw (show N + (L+n) < N + (L+m) by omega)).ne (hm.trans hn.symm)

end Stability.Cuts.Neighborhoods

namespace Stability.Cuts

variable {V W : Type*} [LinearOrder W]

structure Algebra (C : Set (Set V)) : Prop where
  flip : ∀ a ∈ C, aᶜ ∈ C
  meet : ∀ a ∈ C, ∀ b ∈ C, a ∩ b ∈ C

def Solid (C : Set (Set V)) (w : Set V → W) (a : Set V) :=
  ∀ b ∈ C, ∀ c ∈ C, a = b ∪ c → w b < w a → w c < w a → False

def Thin (C : Set (Set V)) (w : Set V → W) :=
  {a | a ∈ C ∧ Solid C w a ∧ Solid C w aᶜ}

def StrictCuts (C : Set (Set V)) (w : Set V → W) :=
  ∀ a ∈ C, ∀ b ∈ C, (a ∩ b).Nonempty → (aᶜ ∩ bᶜ).Nonempty →
    w a ≤ w (a ∩ bᶜ) → w b ≤ w (aᶜ ∩ b) → False

variable {C : Set (Set V)} {w : Set V → W} {a b : Set V}

lemma flip_thin (hc : Algebra C) (h : a ∈ Thin C w) : aᶜ ∈ Thin C w :=
  ⟨hc.flip a h.1,h.2.2,by rw [compl_compl]; exact h.2.1⟩

lemma Solid.bound (ha : Solid C w a) (hc : Algebra C) (ha' : a ∈ C) (hb : b ∈ C)
    (hle : w (a ∩ b) ≤ w (a ∩ bᶜ)) : w a ≤ w (a ∩ bᶜ) := by
  by_contra! hn
  exact ha _ (hc.meet a ha' b hb) _ (hc.meet a ha' _ (hc.flip b hb))
    (by ext; simp only [Set.mem_inter_iff,Set.mem_union,Set.mem_compl_iff]; tauto)
    (hle.trans_lt hn) hn

lemma thin_corner (hc : Algebra C) (hw : StrictCuts C w)
    (ha : a ∈ Thin C w) (hb : b ∈ Thin C w)
    (h : (a ∩ b).Nonempty) (h' : (aᶜ ∩ bᶜ).Nonempty)
    (h₁ : w (a ∩ b) ≤ w (a ∩ bᶜ)) (h₂ : w (a ∩ b) ≤ w (aᶜ ∩ b)) : False := by
  apply hw _ ha.1 _ hb.1 h h' (ha.2.1.bound hc ha.1 hb.1 h₁)
  rw [Set.inter_comm aᶜ b]
  apply hb.2.1.bound hc hb.1 ha.1
  rwa [Set.inter_comm b a,Set.inter_comm b aᶜ]

def Sides (a : Set V) := ({a,aᶜ} : Set (Set V))

lemma sides_flip (h : b ∈ Sides a) : bᶜ ∈ Sides a := by
  rcases h with rfl | h
  · exact .inr rfl
  · rw [show b = aᶜ from h,compl_compl]
    exact .inl rfl

theorem thin_nested (hc : Algebra C) (hw : StrictCuts C w)
    (ha : a ∈ Thin C w) (hb : b ∈ Thin C w)
    (hx : ∀ u ∈ Sides a, ∀ v ∈ Sides b, (u ∩ v).Nonempty) : False := by
  have hf : (Sides a ×ˢ Sides b).Finite :=
    (Set.finite_singleton _ |>.insert _).prod (Set.finite_singleton _ |>.insert _)
  obtain ⟨⟨u,v⟩,⟨hu,hv⟩,hmin⟩ := Set.exists_min_image _ (fun p => w (p.1 ∩ p.2)) hf
    ⟨(a,b),.inl rfl,.inl rfl⟩
  have get (s t : Set V) (hs : s ∈ Thin C w) (ht : t ∈ Sides s) : t ∈ Thin C w := by
    rcases ht with h | h
    · rwa [show t = s from h]
    · rw [show t = sᶜ from h]
      exact flip_thin hc hs
  exact thin_corner hc hw (get a u ha hu) (get b v hb hv) (hx u hu v hv)
    (hx _ (sides_flip hu) _ (sides_flip hv)) (hmin (u,vᶜ) ⟨hu,sides_flip hv⟩)
    (hmin (uᶜ,v) ⟨sides_flip hu,hv⟩)

theorem thin_generate (C : Set (Set V))
    (hw : WellFounded (fun x y : C => w x.val < w y.val))
    (P : Set V → Prop) (ht : ∀ x ∈ Thin C w, P x)
    (hu : ∀ x y, P x → P y → P (x ∪ y)) (hf : ∀ x, P x → P xᶜ)
    (a : Set V) (ha : a ∈ C) (hs : ∀ x, w xᶜ = w x) : P a := by
  suffices goal : ∀ x : C, P x.val from goal ⟨a,ha⟩
  intro x
  induction x using hw.induction with
  | h x ih =>
    have solid (b : Set V) (he : w b = w x.val) (hn : ¬ P b) : Solid C w b := by
      rintro u hu' v hv rfl h₁ h₂
      exact hn (hu u v (ih ⟨u,hu'⟩ (h₁.trans_eq he)) (ih ⟨v,hv⟩ (h₂.trans_eq he)))
    by_contra hn
    apply hn
    apply ht
    exact ⟨x.property,solid _ rfl hn,solid _ (hs _) fun h => hn (by simpa using hf _ h)⟩

def profiles (N : Set (Set V)) (x : V) : Set N := {a | x ∈ a.val}

theorem thin_profiles (hc : Algebra C) (hw : StrictCuts C w) :
    Nested (Set.range (profiles (Thin C w))) := by
  rintro a b ⟨_,⟨x,rfl⟩,hx,hx'⟩ ⟨_,⟨y,rfl⟩,hy,hy'⟩
    ⟨_,⟨z,rfl⟩,hz,hz'⟩ ⟨_,⟨t,rfl⟩,ht,ht'⟩
  apply thin_nested hc hw a.property b.property
  intro u hu v hv
  change u = a.val ∨ u = a.valᶜ at hu
  change v = b.val ∨ v = b.valᶜ at hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact ⟨x,hx,hx'⟩
  · exact ⟨y,hy,hy'⟩
  · exact ⟨z,hz,hz'⟩
  · exact ⟨t,ht,ht'⟩

end Stability.Cuts

namespace Stability.Cuts

variable {V I : Type*}

def broken (H : I → Set V) (a : Set V) :=
  {i | (H i ∩ a).Nonempty ∧ (H i ∩ aᶜ).Nonempty}

lemma broken_flip (H : I → Set V) (a : Set V) : broken H aᶜ = broken H a := by
  ext i
  simp only [broken,Set.mem_ofPred_eq,compl_compl,and_comm]

lemma broken_sub (H : I → Set V) (a b : Set V) :
    broken H (a ∩ b) ⊆ broken H a ∪ broken H b := by
  rintro i ⟨⟨x,hx,ha,hb⟩,y,hy,h⟩
  by_cases he : y ∈ a
  · exact .inr ⟨⟨x,hx,hb⟩,y,hy,fun h' => h ⟨he,h'⟩⟩
  · exact .inl ⟨⟨x,hx,ha⟩,y,hy,he⟩

lemma broken_ineq (H : I → Set V) (a b : Set V)
    (ha : (broken H a).Finite) (hb : (broken H b).Finite) :
    (broken H (a ∩ bᶜ)).ncard + (broken H (aᶜ ∩ b)).ncard ≤
      (broken H a).ncard + (broken H b).ncard ∧
    (∀ i, i ∈ broken H a ∩ broken H b → i ∉ broken H (a ∩ bᶜ) →
      (broken H (a ∩ bᶜ)).ncard + (broken H (aᶜ ∩ b)).ncard <
        (broken H a).ncard + (broken H b).ncard) := by
  have h₁ := broken_sub H a bᶜ
  have h₂ := broken_sub H aᶜ b
  rw [broken_flip] at h₁ h₂
  have hu := Set.union_subset h₁ h₂
  have hi : broken H (a ∩ bᶜ) ∩ broken H (aᶜ ∩ b) ⊆ broken H a ∩ broken H b := by
    rintro i ⟨⟨⟨x,hx,hxa,hxb⟩,_⟩,⟨y,hy,hya,hyb⟩,_⟩
    exact ⟨⟨⟨x,hx,hxa⟩,y,hy,hya⟩,⟨y,hy,hyb⟩,x,hx,hxb⟩
  have hf := ha.union hb
  have hg := ha.inter_of_left (broken H b)
  rw [← Set.ncard_union_add_ncard_inter _ _ (hf.subset h₁) (hf.subset h₂),
    ← Set.ncard_union_add_ncard_inter _ _ ha hb]
  exact ⟨Nat.add_le_add (Set.ncard_le_ncard hu hf) (Set.ncard_le_ncard hi hg),
    fun i h hn => Nat.add_lt_add_of_le_of_lt (Set.ncard_le_ncard hu hf)
      (Set.ncard_lt_ncard ⟨hi,fun he => hn (he h).1⟩ hg)⟩

abbrev Series := Lex (ℕ → ℕ)

lemma series_le {a b : Series} (h : ∀ k, a k ≤ b k) : a ≤ b := by
  apply le_of_not_gt
  rintro ⟨k,_,hk⟩
  exact hk.not_ge (h k)

lemma strict_pair {a b c d u v x y : Series}
    (h : c + d ≤ a + b) (h' : x + y < u + v)
    (ha : toLex (a,u) ≤ toLex (c,x)) (hb : toLex (b,v) ≤ toLex (d,y)) : False := by
  have h₁ : a < c ∨ a = c ∧ u ≤ x := Prod.Lex.toLex_le_toLex.mp ha
  have h₂ : b < d ∨ b = d ∧ v ≤ y := Prod.Lex.toLex_le_toLex.mp hb
  have hl : b ≤ d := h₂.elim LT.lt.le fun e => e.1.le
  rcases h₁ with hh | ⟨rfl,hux⟩
  · exact (add_lt_add_of_lt_of_le hh hl).not_ge h
  rcases h₂ with hh | ⟨_,hvy⟩
  · exact (add_lt_add_right hh _).not_ge h
  exact h'.not_ge (add_le_add hux hvy)

namespace Neighborhoods

variable (B : Neighborhoods V)

def pairs (k : ℕ) (p : V × V) : Set V :=
  {z | p.2 ∈ B.ball k p.1 ∧ (z = p.1 ∨ z = p.2)}

noncomputable def primary (a : Set V) : Series :=
  toLex fun k => (broken (B.ball (k+1)) a).ncard

noncomputable def secondary (a : Set V) : Series :=
  toLex fun k => (broken (B.pairs k) a).ncard

noncomputable def weight (a : Set V) := toLex (B.primary a,B.secondary a)

lemma weight_flip (a : Set V) : B.weight aᶜ = B.weight a := by
  simp only [weight,primary,secondary,broken_flip]

theorem strict_weight {C : Set (Set V)}
    (hb : ∀ a ∈ C, ∀ k, (broken (B.ball (k+1)) a).Finite)
    (hp : ∀ a ∈ C, ∀ k, (broken (B.pairs k) a).Finite)
    (hall : ∀ x y, ∃ k, y ∈ B.ball k x) : StrictCuts C B.weight := by
  rintro a ha b hh ⟨x,hx,hx'⟩ ⟨y,hy,hy'⟩
  apply strict_pair
  · exact series_le fun k => (broken_ineq _ _ _ (hb a ha k) (hb b hh k)).1
  · obtain ⟨k,hk⟩ := hall x y
    have h₁ : x ∈ B.pairs k (x,y) := ⟨hk,.inl rfl⟩
    have h₂ : y ∈ B.pairs k (x,y) := ⟨hk,.inr rfl⟩
    have h₃ : (x,y) ∉ broken (B.pairs k) (a ∩ bᶜ) := by
      rintro ⟨⟨z,⟨_,hxz | hyz⟩,hza,hzb⟩,_⟩
      · exact hzb (hxz.symm ▸ hx' : z ∈ b)
      · exact hy ((show z = y from hyz) ▸ hza : y ∈ a)
    have hlt := (broken_ineq _ _ _ (hp a ha k) (hp b hh k)).2 (x,y)
      ⟨⟨⟨x,h₁,hx⟩,y,h₂,hy⟩,⟨x,h₁,hx'⟩,y,h₂,hy'⟩ h₃
    apply lt_of_le_of_ne (series_le fun m =>
      (broken_ineq _ _ _ (hp a ha m) (hp b hh m)).1)
    intro he
    exact hlt.ne (congrArg (fun t : Series => t k) he)

end Neighborhoods
end Stability.Cuts

namespace Stability.Cuts.Neighborhoods

variable {V : Type*} {B : Neighborhoods V}

structure Geometry (B : Neighborhoods V) : Prop where
  zero : ∀ x, B.ball 0 x = {x}
  stay : ∀ x, x ∈ B.ball 1 x
  step : ∀ k x y, y ∈ B.ball (k+1) x ↔ ∃ z ∈ B.ball k x, y ∈ B.ball 1 z
  rev : ∀ k x y, y ∈ B.ball k x → x ∈ B.ball k y
  reach : ∀ x y, ∃ k, y ∈ B.ball k x
  transitive : B.Homogeneous

variable (h : B.Geometry)

include h

lemma Geometry.inc (k : ℕ) (x : V) : B.ball k x ⊆ B.ball (k+1) x :=
  fun y hy => (h.step k x y).mpr ⟨y,hy,h.stay y⟩

lemma Geometry.self (k : ℕ) (x : V) : x ∈ B.ball k x := by
  induction k with
  | zero => rw [h.zero]; exact Set.mem_singleton _
  | succ k ih => exact h.inc k x ih

lemma Geometry.overlap : B.Overlap := by
  intro x y
  obtain ⟨k,hk⟩ := h.reach x y
  exact ⟨k,y,hk,h.self k y⟩

lemma Geometry.propagate (P : V → Prop) {x y : V} {k : ℕ}
    (hp : P x) (hy : y ∈ B.ball (k+1) x)
    (hs : ∀ z ∈ B.ball k x, P z → ∀ w ∈ B.ball 1 z, P w) : P y := by
  induction k generalizing y with
  | zero => exact hs _ (h.self _ _) hp _ hy
  | succ k ih =>
    obtain ⟨z,hz,hzy⟩ := (h.step _ _ _).mp hy
    exact hs z hz (ih hz (fun u hu => hs u (h.inc _ _ hu))) _ hzy

lemma Geometry.same (a : Set V) {x y : V} (hy : y ∈ B.ball 1 x)
    (hx : x ∉ broken (B.ball 1) a) : x ∈ a ↔ y ∈ a :=
  ⟨fun ha => Classical.byContradiction fun hn => hx ⟨⟨x,h.stay x,ha⟩,y,hy,hn⟩,
    fun ha => Classical.byContradiction fun hn => hx ⟨⟨y,hy,ha⟩,x,h.stay x,hn⟩⟩

lemma Geometry.expand (k : ℕ) (a : Set V) :
    broken (B.ball (k+1)) a = ⋃ v ∈ broken (B.ball 1) a, B.ball k v := by
  ext x
  constructor
  · rintro ⟨⟨y,hy,ha⟩,z,hz,hb⟩
    by_contra hn
    have aux (t : V) (ht : t ∈ B.ball (k+1) x) : x ∈ a ↔ t ∈ a := by
      apply h.propagate (fun u => x ∈ a ↔ u ∈ a) Iff.rfl ht
      intro u hu he v hv
      exact he.trans (h.same a hv (fun hh => hn (Set.mem_iUnion₂.mpr ⟨u,hh,h.rev _ _ _ hu⟩)))
    exact hb ((aux z hz).mp ((aux y hy).mpr ha))
  · intro hx
    obtain ⟨u,⟨⟨y,hy,ha⟩,z,hz,hb⟩,hu⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨⟨y,(h.step _ _ _).mpr ⟨u,h.rev _ _ _ hu,hy⟩,ha⟩,
      z,(h.step _ _ _).mpr ⟨u,h.rev _ _ _ hu,hz⟩,hb⟩

lemma Geometry.identify : ∀ a, B.primary a = B.shadow (broken (B.ball 1) a) := by
  intro a
  unfold primary shadow
  apply toLex.injective
  exact funext fun k => congrArg Set.ncard (h.expand k a)

lemma Geometry.large {a : Set V} (ha : (broken (B.ball 1) a).Finite) (k : ℕ) :
    (broken (B.ball (k+1)) a).Finite := by
  rw [h.expand]
  exact ha.biUnion fun _ _ => B.finite _ _

lemma Geometry.finite_pairs {a : Set V} (ha : (broken (B.ball 1) a).Finite) (k : ℕ) :
    (broken (B.pairs k) a).Finite := by
  let D := broken (B.ball (k+1)) a
  have hf : D.Finite := h.large ha k
  apply (hf.prod (hf.biUnion fun x _ => B.finite k x)).subset
  rintro ⟨x,y⟩ ⟨⟨z,⟨hy,hz⟩,hza⟩,w,⟨_,hw⟩,hwa⟩
  have aux (v : V) (hv : v = x ∨ v = y) : v ∈ B.ball (k+1) x := by
    rcases hv with rfl | rfl
    · exact h.self _ _
    · exact h.inc _ _ hy
  have hx : x ∈ D := ⟨⟨z,aux _ hz,hza⟩,w,aux _ hw,hwa⟩
  exact ⟨hx,Set.mem_iUnion₂.mpr ⟨x,hx,hy⟩⟩

lemma Geometry.support_inj (v : V) (s : Set V) {a b : Set V}
    (ha : broken (B.ball 1) a = s) (hb : broken (B.ball 1) b = s)
    (he : a ∩ insert v s = b ∩ insert v s) : a = b := by
  have agree (z : V) (hz : z ∈ insert v s) : z ∈ a ↔ z ∈ b := by
    simpa only [Set.mem_inter_iff,hz,and_true] using Set.ext_iff.mp he z
  ext y
  obtain ⟨k,hk⟩ := h.reach v y
  apply h.propagate (fun u => u ∈ a ↔ u ∈ b) (agree v (.inl rfl)) (h.inc _ _ hk)
  intro u _ hu w hw
  by_cases hs : u ∈ s
  · by_cases hws : w ∈ s
    · exact agree w (.inr hws)
    · exact (h.same a (h.rev _ _ _ hw) (by rwa [ha])).trans
        (hu.trans (h.same b (h.rev _ _ _ hw) (by rwa [hb])).symm)
  · exact (h.same a hw (by rwa [ha])).symm.trans (hu.trans (h.same b hw (by rwa [hb])))

lemma Geometry.fibers [Nonempty V] {s : Set V} (hs : s.Finite) :
    {a | broken (B.ball 1) a = s}.Finite := by
  obtain ⟨v⟩ := ‹Nonempty V›
  apply Set.Finite.of_finite_image (f := fun a => a ∩ insert v s)
  · apply (hs.insert v).powerset.subset
    rintro _ ⟨a,_,rfl⟩
    exact Set.inter_subset_right
  · exact fun _ ha _ hb => h.support_inj v s ha hb

end Stability.Cuts.Neighborhoods

namespace Stability.Cuts

variable {I V : Type*}

lemma transport_broken (H : I → Set V) (p : Equiv.Perm V) (q : Equiv.Perm I)
    (h : ∀ i z, p z ∈ H (q i) ↔ z ∈ H i) (a : Set V) :
    broken H (⇑p '' a) = ⇑q '' broken H a := by
  ext i
  obtain ⟨j,rfl⟩ := q.surjective i
  rw [image_at]
  constructor
  · rintro ⟨⟨x,hx,hxa⟩,y,hy,hya⟩
    obtain ⟨x,rfl⟩ := p.surjective x
    obtain ⟨y,rfl⟩ := p.surjective y
    exact ⟨⟨x,(h _ _).mp hx,(image_at _ _ _).mp hxa⟩,y,(h _ _).mp hy,
      fun ha => hya ((image_at _ _ _).mpr ha)⟩
  · rintro ⟨⟨x,hx,hxa⟩,y,hy,hya⟩
    exact ⟨⟨p x,(h _ _).mpr hx,(image_at _ _ _).mpr hxa⟩,p y,(h _ _).mpr hy,
      fun ha => hya ((image_at _ _ _).mp ha)⟩

namespace Neighborhoods

variable {B : Neighborhoods V} {p : Equiv.Perm V}

lemma Preserves.pair (hp : B.Preserves p) (k : ℕ) (i : V × V) (z : V) :
    p z ∈ B.pairs k ((Equiv.prodCongr p p) i) ↔ z ∈ B.pairs k i := by
  change p i.2 ∈ B.ball k (p i.1) ∧ (p z = p i.1 ∨ p z = p i.2) ↔ _
  rw [hp k _ _,p.injective.eq_iff,p.injective.eq_iff]
  rfl

lemma Preserves.cost (hp : B.Preserves p) (a : Set V) :
    B.weight (⇑p '' a) = B.weight a := by
  have hf (k : ℕ) := transport_broken (B.ball k) p p (hp k) a
  let q : Equiv.Perm (V × V) := Equiv.prodCongr p p
  have hg (k : ℕ) := transport_broken (B.pairs k) p q (hp.pair k) a
  simp only [weight,primary,secondary,hf,hg,Set.ncard_image_of_injective _ p.injective,
    Set.ncard_image_of_injective _ q.injective]

variable {C : Set (Set V)}

lemma first_le {a b : Series} (h : a ≤ b) : a 0 ≤ b 0 := by
  rcases h.eq_or_lt with rfl | ⟨k,hk,hl⟩
  · exact le_rfl
  cases k with
  | zero => exact hl.le
  | succ k => exact (hk 0 (Nat.zero_lt_succ k)).le

theorem Geometry.ordered [Nonempty V] (h : B.Geometry)
    (hf : ∀ a ∈ C, (broken (B.ball 1) a).Finite) :
    WellFounded (fun a b : C => B.weight a.val < B.weight b.val) := by
  let d (a : C) := broken (B.ball 1) a.val
  have hv (a b : C) (hab : B.weight a.val < B.weight b.val) :
      B.primary a.val ≤ B.primary b.val :=
    (Prod.Lex.toLex_lt_toLex.mp hab).elim LT.lt.le fun h => h.1.le
  apply B.measure_wf h.transitive h.overlap d (fun a => hf _ a.property)
    (fun a => B.weight a.val)
  · exact fun a b hab => first_le (hv a b hab)
  · intro a b hab _
    simpa only [h.identify,d] using hv a b hab
  · intro s hs
    apply ((h.fibers hs).image B.weight).subset
    rintro _ ⟨a,rfl,q,hq,he⟩
    refine ⟨_,?_,hq.cost a.val⟩
    change broken (B.ball 1) (⇑q '' a.val) = s
    rw [transport_broken _ q q (hq 1)]
    exact he

lemma Preserves.thin (hp : B.Preserves p)
    (hc : ∀ a, a ∈ C ↔ ⇑p '' a ∈ C) (a : Set V) (ha : a ∈ Thin C B.weight) :
    ⇑p '' a ∈ Thin C B.weight := by
  have aux (b : Set V) (hb : Solid C B.weight b) : Solid C B.weight (⇑p '' b) := by
    intro u hu v hv he h₁ h₂
    have surj (s : Set V) : ∃ t, ⇑p '' t = s :=
      ⟨p ⁻¹' s,Set.image_preimage_eq s p.surjective⟩
    obtain ⟨u,rfl⟩ := surj u
    obtain ⟨v,rfl⟩ := surj v
    rw [← Set.image_union] at he
    rw [hp.cost,hp.cost] at h₁ h₂
    exact hb u ((hc u).mpr hu) v ((hc v).mpr hv) (Set.image_injective.mpr p.injective he) h₁ h₂
  refine ⟨(hc a).mp ha.1,aux a ha.2.1,?_⟩
  have he : (⇑p '' a)ᶜ = ⇑p '' aᶜ := by
    ext y
    obtain ⟨x,rfl⟩ := p.surjective y
    simp only [Set.mem_compl_iff,image_at]
  rw [he]
  exact aux _ ha.2.2

theorem Geometry.nested_generators [Nonempty V] (h : B.Geometry) (hc : Algebra C)
    (hf : ∀ a ∈ C, (broken (B.ball 1) a).Finite) :
    ∃ N : Set (Set V), N ⊆ C ∧ (∀ a ∈ N, aᶜ ∈ N) ∧ Nested (Set.range (profiles N)) ∧
      (∀ p : Equiv.Perm V, B.Preserves p → (∀ a, a ∈ C ↔ ⇑p '' a ∈ C) →
        ∀ a ∈ N, ⇑p '' a ∈ N) ∧
      ∀ P : Set V → Prop, (∀ x ∈ N, P x) → (∀ x y, P x → P y → P (x ∪ y)) →
        (∀ x, P x → P xᶜ) → ∀ a ∈ C, P a := by
  have hw := B.strict_weight (C := C) (fun a ha => h.large (hf a ha))
    (fun a ha => h.finite_pairs (hf a ha)) h.reach
  exact ⟨Thin C B.weight,fun _ ha => ha.1,fun _ ha => flip_thin hc ha,thin_profiles hc hw,
    fun _ hp hC => hp.thin hC,fun P ht hu hp a ha =>
      thin_generate C (h.ordered hf) P ht hu hp a ha B.weight_flip⟩

end Neighborhoods
end Stability.Cuts

namespace Stability.Cuts
open scoped Pointwise

variable {V E H : Type*} [Group H] [MulAction H V]

def Reads (f : E → Set V) (S : Set E) (a : Set V) :=
  ∀ x y : V, (∀ i ∈ S, x ∈ f i ↔ y ∈ f i) → (x ∈ a ↔ y ∈ a)

def Local (f : E → Set V) (a : Set V) :=
  ∃ S, S.Finite ∧ Reads f S a

lemma local_one (f : E → Set V) (i : E) : Local f (f i) :=
  ⟨{i},Set.finite_singleton _,fun _ _ h => h i (Set.mem_singleton _)⟩

lemma local_union (f : E → Set V) (x y : Set V) (hx : Local f x) (hy : Local f y) :
    Local f (x ∪ y) := by
  obtain ⟨s,hs,hx⟩ := hx
  obtain ⟨t,ht,hy⟩ := hy
  exact ⟨_,hs.union ht,fun a b h => or_congr
    (hx a b fun _ hi => h _ (.inl hi)) (hy a b fun _ hi => h _ (.inr hi))⟩

lemma local_flip (f : E → Set V) (x : Set V) (hx : Local f x) : Local f xᶜ := by
  obtain ⟨s,hs,hx⟩ := hx
  exact ⟨s,hs,fun a b h => not_congr (hx a b h)⟩

lemma local_algebra (f : E → Set V) : Algebra {a | Local f a} := by
  refine ⟨local_flip f,fun a ha b hb => ?_⟩
  have h := local_flip f _ (local_union f _ _ (local_flip f a ha) (local_flip f b hb))
  change Local f (a ∩ b)
  simpa only [Set.compl_union,compl_compl] using h

lemma broken_local {I : Type*} (K : I → Set V) {f : E → Set V}
    (hf : ∀ i, (broken K (f i)).Finite) {a : Set V} (ha : Local f a) :
    (broken K a).Finite := by
  obtain ⟨S,hS,h⟩ := ha
  apply (hS.biUnion fun i _ => hf i).subset
  rintro i ⟨⟨x,hx,hxa⟩,y,hy,hya⟩
  by_contra hn
  apply hya
  refine (h x y ?_).mp hxa
  intro j hj
  constructor
  · exact fun he => Classical.byContradiction fun hm => hn
      (Set.mem_iUnion₂.mpr ⟨j,hj,⟨x,hx,he⟩,y,hy,hm⟩)
  · exact fun he => Classical.byContradiction fun hm => hn
      (Set.mem_iUnion₂.mpr ⟨j,hj,⟨y,hy,he⟩,x,hx,hm⟩)

variable [MulAction H E] {f : E → Set V}

def Covariant (H : Type*) [Group H] [MulAction H V] [MulAction H E] (f : E → Set V) :=
  ∀ (g : H) i, f (g • i) = g • f i

lemma translate_read {T : Set E} {a : Set V} (h : Reads f T a)
    (hf : Covariant H f) (g : H) : Reads f (g • T) (g • a) := by
  intro x y he
  rw [Set.mem_smul_set_iff_inv_smul_mem,Set.mem_smul_set_iff_inv_smul_mem]
  apply h
  intro i hi
  have hi' : g • i ∈ g • T := Set.smul_mem_smul_set hi
  specialize he (g • i) hi'
  rwa [hf,Set.mem_smul_set_iff_inv_smul_mem,Set.mem_smul_set_iff_inv_smul_mem] at he

lemma local_translate (hf : Covariant H f) (g : H) (a : Set V) :
    Local f a ↔ Local f (g • a) := by
  have aux (p : H) (b : Set V) (h : Local f b) : Local f (p • b) := by
    obtain ⟨T,hT,he⟩ := h
    exact ⟨_,hT.image (p • ·),translate_read he hf p⟩
  exact ⟨aux _ _, fun h => by simpa using aux g⁻¹ _ h⟩

def spread (H : Type*) [Group H] [MulAction H V] (T : Set (Set V)) :=
  {b | ∃ a ∈ T, ∃ g : H, g • a = b}

lemma spread_closed (T : Set (Set V)) (g : H) (a : Set V) (ha : a ∈ spread H T) :
    g • a ∈ spread H T := by
  obtain ⟨b,hb,p,rfl⟩ := ha
  exact ⟨b,hb,g*p,mul_smul g p b⟩

def Decodes (N : Set (Set V)) (a : Set V) :=
  ∃ S : Set (Set V), S.Finite ∧ S ⊆ N ∧ Reads id S a

lemma decode_local {N : Set (Set V)} {a : Set V}
    (ha : Local (fun i : N => i.val) a) : Decodes N a := by
  obtain ⟨T,hT,ht⟩ := ha
  refine ⟨_,hT.image Subtype.val,?_,fun x y h => ht x y fun i hi => h _ ⟨i,hi,rfl⟩⟩
  rintro _ ⟨i,_,rfl⟩
  exact i.property

lemma prune (hf : Covariant H f) {N : Set (Set V)} (hn : ∀ i, Decodes N (f i))
    {D : Set E} (hD : D.Finite)
    (hd : ∀ i, (∃ x y, x ∈ f i ∧ y ∉ f i) → ∃ j ∈ D, ∃ g : H, g • j = i) :
    ∃ T : Set (Set V), T.Finite ∧ T ⊆ N ∧ ∀ i, Decodes (spread H T) (f i) := by
  choose S hs hs' hr using hn
  let T := ⋃ j ∈ D, S j
  refine ⟨T,hD.biUnion (fun j _ => hs j),Set.iUnion₂_subset fun i _ => hs' i,fun i => ?_⟩
  by_cases h : ∃ x y, x ∈ f i ∧ y ∉ f i
  · obtain ⟨j,hj,g,rfl⟩ := hd i h
    rw [hf]
    refine ⟨_,(hs j).image (g • ·),?_,translate_read (hr j) (fun (_ : H) _ => rfl) g⟩
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨a,Set.mem_iUnion₂.mpr ⟨j,hj,ha⟩,g,rfl⟩
  · exact ⟨∅,Set.finite_empty,Set.empty_subset _,fun x y _ =>
      ⟨fun hx => Classical.byContradiction fun hy => h ⟨x,y,hx,hy⟩,
       fun hy => Classical.byContradiction fun hx => h ⟨y,x,hy,hx⟩⟩⟩

end Stability.Cuts

namespace Stability.Cuts
open scoped Pointwise

variable {E V H : Type*} [Group H] [MulAction H E] [MulAction H V] {f : E → Set V}

def Small (H E : Type*) [Group H] [MulAction H E] :=
  ∀ i j t : E, {z | ∃ g : H, g • i = j ∧ g • t = z}.Finite

lemma read_equal (hf : Covariant H f) {a : Set V} {T : Set E} (hr : Reads f T a)
    (p q : H) (he : ∀ i ∈ T, p • i = q • i) : p • a = q • a := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem,Set.mem_smul_set_iff_inv_smul_mem]
  apply hr
  intro i hi
  rw [← Set.mem_smul_set_iff_inv_smul_mem,← Set.mem_smul_set_iff_inv_smul_mem,
    ← hf, ← hf,he i hi]

lemma finite_outputs (hf : Covariant H f) (hs : Small H E) {a : Set V} (ha : Local f a)
    (i j : E) : {b | ∃ g : H, g • i = j ∧ g • a = b}.Finite := by
  obtain ⟨T,ht,hr⟩ := ha
  let : Finite T := ht.to_subtype
  let L (g : H) : T → E := fun t => g • t.val
  let D := {u | ∃ g : H, g • i = j ∧ L g = u}
  have hd : D.Finite := by
    let Z := fun t : T => {z | ∃ g : H, g • i = j ∧ g • t.val = z}
    have hZ : {u : T → E | ∀ t, u t ∈ Z t}.Finite := Set.Finite.pi' (t := Z) fun t => hs _ _ _
    apply hZ.subset
    rintro _ ⟨g,hg,rfl⟩ t
    exact ⟨g,hg,rfl⟩
  let : Finite D := hd.to_subtype
  have ex (u : D) : ∃ g : H, L g = u.val := by
    obtain ⟨g,_,hg⟩ := u.property
    exact ⟨g,hg⟩
  choose p hp using ex
  apply (Set.finite_range fun u => p u • a).subset
  rintro _ ⟨g,hg,rfl⟩
  let u : D := ⟨L g,g,hg,rfl⟩
  exact ⟨u,read_equal hf hr _ _ fun t ht' => congrFun (hp u) ⟨t,ht'⟩⟩

def Responds (f : E → Set V) (R : E → Set (Set V)) (N : Set (Set V)) :=
  ∀ b ∈ N, ∀ x y, x ∈ b → y ∉ b → ∃ i, b ∈ R i ∧ ¬ (x ∈ f i ↔ y ∈ f i)

theorem finite_response (hf : Covariant H f) (hs : Small H E)
    {T : Set (Set V)} (ht : T.Finite) (hl : ∀ a ∈ T, Local f a) :
    ∃ R : E → Set (Set V), (∀ i, (R i).Finite) ∧ Covariant H R ∧
      Responds f R (spread H T) := by
  classical
  choose! D hd hr using hl
  let R (j : E) := ⋃ a ∈ T, ⋃ i ∈ D a, {b | ∃ g : H, g • i = j ∧ g • a = b}
  have move (p : H) (j : E) (b : Set V) (hb : b ∈ R j) : p • b ∈ R (p • j) := by
    obtain ⟨a,ha,h⟩ := Set.mem_iUnion₂.mp hb
    obtain ⟨i,hi,g,rfl,rfl⟩ := Set.mem_iUnion₂.mp h
    exact Set.mem_iUnion₂.mpr ⟨a,ha,Set.mem_iUnion₂.mpr ⟨i,hi,p*g,mul_smul _ _ _,mul_smul _ _ _⟩⟩
  refine ⟨R,fun j => ht.biUnion fun a ha => (hd a ha).biUnion fun i _ =>
    finite_outputs hf hs ⟨D a,hd a ha,hr a ha⟩ i j,?_,?_⟩
  · intro p j
    ext b
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    exact ⟨fun h => by simpa using move p⁻¹ _ _ h,fun h => by simpa using move p _ _ h⟩
  · rintro _ ⟨a,ha,p,rfl⟩ x y hx hy
    by_contra! hn
    apply hy
    apply (translate_read (hr a ha) hf p x y ?_).mp hx
    rintro _ ⟨i,hi,rfl⟩
    exact hn _ (Set.mem_iUnion₂.mpr ⟨a,ha,Set.mem_iUnion₂.mpr ⟨i,hi,p,rfl,rfl⟩⟩)

def row (f : E → Set V) (x : V) := {i | x ∈ f i}

theorem finite_profiles {N : Set (Set V)} {R : E → Set (Set V)}
    (hr : ∀ i, (R i).Finite) (h : Responds f R N)
    {x y : V} (hd : (symmDiff (row f x) (row f y)).Finite) :
    (symmDiff (profiles N x) (profiles N y)).Finite := by
  have ht := hd.biUnion fun i _ => hr i
  apply Set.Finite.of_finite_image (f := fun z : N => z.val) _ Subtype.val_injective.injOn
  apply ht.subset
  rintro _ ⟨z,hz,rfl⟩
  have diff : ∃ i, z.val ∈ R i ∧ ¬ (x ∈ f i ↔ y ∈ f i) := by
    rcases hz with ⟨hx,hy⟩ | ⟨hy,hx⟩
    · exact h z.val z.property x y hx hy
    obtain ⟨i,hi,hn⟩ := h z.val z.property y x hy hx
    exact ⟨i,hi,fun he => hn he.symm⟩
  obtain ⟨i,hi,hn⟩ := diff
  refine Set.mem_iUnion₂.mpr ⟨i,?_,hi⟩
  simp only [Set.mem_symmDiff,row,Set.mem_ofPred_eq]
  clear * - hn
  tauto

end Stability.Cuts

namespace Stability.Cuts
open scoped Pointwise

variable {E V H : Type*} [Group H] [MulAction H E] [MulAction H V] {f : E → Set V}

structure Coding (H : Type*) [Group H] [MulAction H E] [MulAction H V]
    (f : E → Set V) (N : Set (Set V)) : Prop where
  stable : ∀ (g : H) a, a ∈ N → g • a ∈ N
  nest : Nested (Set.range (profiles N))
  decode : ∀ i, Decodes N (f i)
  respond : ∃ R : E → Set (Set V), (∀ i, (R i).Finite) ∧ Covariant H R ∧ Responds f R N
  finite_orbits : ∃ T : Set (Set V), T.Finite ∧ N = spread H T
  local_read : ∀ a ∈ N, Local f a

theorem recode [Nonempty V] {B : Neighborhoods V} (h : B.Geometry)
    (hp : ∀ g : H, B.Preserves (MulAction.toPerm g))
    (hf : Covariant H f) (hs : Small H E) (hb : ∀ i, (broken (B.ball 1) (f i)).Finite)
    {D : Set E} (hD : D.Finite)
    (hd : ∀ i, (∃ x y, x ∈ f i ∧ y ∉ f i) → ∃ j ∈ D, ∃ g : H, g • j = i) :
    ∃ N, Coding H f N := by
  obtain ⟨N,hN,_,hn,hi,hg⟩ := h.nested_generators (local_algebra f)
    (fun _ ha => broken_local _ hb ha)
  have localN (a : Set V) (ha : Local f a) : Decodes N a := by
    apply decode_local
    exact hg _ (fun x hx => local_one (fun i : N => i.val) ⟨x,hx⟩)
      (local_union _) (local_flip _) _ ha
  obtain ⟨T,hT,ht,hu⟩ := prune hf (fun i => localN _ (local_one f i)) hD hd
  have hsub : spread H T ⊆ N := by
    rintro _ ⟨a,ha,g,rfl⟩
    exact hi _ (hp g) (local_translate hf g) _ (ht ha)
  refine ⟨spread H T,spread_closed T,?_,hu,finite_response hf hs hT
    (fun _ ha => hN (ht ha)),⟨T,hT,rfl⟩,fun _ ha => hN (hsub ha)⟩
  rintro a b ⟨_,⟨x,rfl⟩,hx,hx'⟩ ⟨_,⟨y,rfl⟩,hy,hy'⟩
    ⟨_,⟨z,rfl⟩,hz,hz'⟩ ⟨_,⟨t,rfl⟩,ht,ht'⟩
  exact hn ⟨a.val,hsub a.property⟩ ⟨b.val,hsub b.property⟩ ⟨_,⟨x,rfl⟩,hx,hx'⟩
    ⟨_,⟨y,rfl⟩,hy,hy'⟩ ⟨_,⟨z,rfl⟩,hz,hz'⟩ ⟨_,⟨t,rfl⟩,ht,ht'⟩

variable {N : Set (Set V)}

abbrev Coding.action (c : Coding H f N) : MulAction H N where
  smul g a := ⟨g • a.val,c.stable _ _ a.property⟩
  one_smul a := Subtype.ext (one_smul H a.val)
  mul_smul g h a := Subtype.ext (mul_smul g h a.val)

lemma Coding.map (c : Coding H f N) (g : H) (x : V) :
    letI := c.action
    profiles N (g • x) = g • profiles N x := by
  let := c.action
  ext a
  obtain ⟨b,rfl⟩ := MulAction.surjective g a
  rw [Set.smul_mem_smul_set_iff]
  exact Set.smul_mem_smul_set_iff

lemma Coding.finite (c : Coding H f N) {x y : V}
    (hd : (symmDiff (row f x) (row f y)).Finite) :
    (symmDiff (profiles N x) (profiles N y)).Finite := by
  obtain ⟨_,hr,_,hh⟩ := c.respond
  exact finite_profiles hr hh hd

lemma Covariant.row_map (hf : Covariant H f) (g : H) (x : V) :
    row f (g • x) = g • row f x := by
  ext i
  obtain ⟨j,rfl⟩ := MulAction.surjective g i
  rw [Set.smul_mem_smul_set_iff]
  change g • x ∈ f (g • j) ↔ x ∈ f j
  rw [hf,Set.smul_mem_smul_set_iff]

def affected (R : E → Set (Set V)) (N : Set (Set V)) (D : Set E) :=
  {b : N | b.val ∈ ⋃ i ∈ D, R i}

lemma affected_finite {R : E → Set (Set V)} (hr : ∀ i, (R i).Finite) {D : Set E}
    (hd : D.Finite) (N : Set (Set V)) : (affected R N D).Finite :=
  (hd.biUnion fun i _ => hr i).preimage Subtype.val_injective.injOn

lemma response_bound {R : E → Set (Set V)} (hr : Responds f R N) {x y : V}
    {D L : Set E} (hd : symmDiff (row f x) (row f y) ⊆ D ∪ L) :
    symmDiff (profiles N x) (profiles N y) ⊆ affected R N D ∪ affected R N L := by
  intro z hz
  have diff : ∃ i, z.val ∈ R i ∧ ¬ (x ∈ f i ↔ y ∈ f i) := by
    rcases hz with ⟨hx,hy⟩ | ⟨hy,hx⟩
    · exact hr z.val z.property x y hx hy
    obtain ⟨i,hi,hn⟩ := hr z.val z.property y x hy hx
    exact ⟨i,hi,fun he => hn he.symm⟩
  obtain ⟨i,hi,hn⟩ := diff
  have hm : i ∈ symmDiff (row f x) (row f y) := by
    simp only [Set.mem_symmDiff,row,Set.mem_ofPred_eq]
    clear * - hn
    tauto
  rcases hd hm with h | h
  · exact .inl (Set.mem_iUnion₂.mpr ⟨i,h,hi⟩)
  · exact .inr (Set.mem_iUnion₂.mpr ⟨i,h,hi⟩)

end Stability.Cuts

open OMA.S_mo_231710
namespace Stability.Cuts
open scoped Pointwise

variable {H E V : Type*} [Group H] [MulAction H E] [MulAction H V]
    {f : E → Set V} {N : Set (Set V)}

abbrev Core (N : Set (Set V)) (v : V) := Hull (profiles N v) (Set.range (profiles N))

variable (c : Coding H f N) (v : V) (hf : Covariant H f)
    (hd : ∀ x y, (symmDiff (row f x) (row f y)).Finite)

include c in
lemma Coding.affected_map {R : E → Set (Set V)} (hc : Covariant H R)
    (g : H) (D : Set E) :
    letI := c.action
    affected R N (g • D) = g • affected R N D := by
  let := c.action
  ext b
  obtain ⟨b,rfl⟩ := MulAction.surjective g b
  rw [Set.smul_mem_smul_set_iff]
  change g • b.val ∈ ⋃ i ∈ g • D, R i ↔ b.val ∈ ⋃ i ∈ D, R i
  constructor
  · intro h
    obtain ⟨_,⟨j,hj,rfl⟩,h'⟩ := Set.mem_iUnion₂.mp h
    rw [hc,Set.smul_mem_smul_set_iff] at h'
    exact Set.mem_iUnion₂.mpr ⟨j,hj,h'⟩
  · intro h
    obtain ⟨j,hj,h'⟩ := Set.mem_iUnion₂.mp h
    exact Set.mem_iUnion₂.mpr ⟨_,Set.smul_mem_smul_set hj,by rw [hc]; exact Set.smul_mem_smul_set h'⟩

include hf c in
lemma Coding.bounded (u : Set E) (hu : (symmDiff (row f v) u).Finite) :
    ∃ n, ∀ g : H, g • u = u →
      (symmDiff (profiles N (g • v)) (profiles N v)).ncard ≤ n := by
  let := c.action
  obtain ⟨R,hr,hc,hresp⟩ := c.respond
  let D := symmDiff (row f v) u
  have ha := affected_finite hr hu N
  refine ⟨(affected R N D).ncard + (affected R N D).ncard,fun g hg => ?_⟩
  have hsub : symmDiff (row f (g • v)) (row f v) ⊆ (g • D) ∪ D := by
    have he : g • D = symmDiff (row f (g • v)) u := by
      change ⇑(MulAction.toPerm g) '' symmDiff (row f v) u = _
      rw [Set.image_symmDiff (MulAction.toPerm g).injective,hf.row_map]
      exact congrArg (symmDiff (g • row f v)) hg
    rw [he]
    have htri := symmDiff_triangle (row f (g • v)) u (row f v)
    rw [symmDiff_comm u (row f v)] at htri
    exact htri
  have hbound := response_bound hresp hsub
  rw [c.affected_map hc] at hbound
  have hfin : (g • affected R N D).Finite := ha.image (g • ·)
  exact (Set.ncard_le_ncard hbound (hfin.union ha)).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add
      (Set.ncard_image_of_injective _ (MulAction.injective g)).le le_rfl))

include c hd in
lemma Coding.real : ∀ a ∈ Set.range (profiles N), (symmDiff a (profiles N v)).Finite := by
  rintro _ ⟨x,rfl⟩
  exact c.finite (hd x v)

include c hd in
lemma Coding.action_exists :
    letI := c.action
    ∃ _act : MulAction H (Core N v), ∀ (g : H) (x : Core N v),
      label (g • x) = g • label x := by
  let := c.action
  let ρ := MulAction.toPermHom H N
  have hs : Stable ρ.range (Set.range (profiles N)) := by
    rintro _ ⟨g,rfl⟩ _ ⟨y,rfl⟩
    exact ⟨g • y,c.map g y⟩
  have ha : ∀ p ∈ ρ.range, (symmDiff (⇑p '' profiles N v) (profiles N v)).Finite := by
    intro p hp
    exact c.real v hd _ (hs _ hp _ ⟨v,rfl⟩)
  let := hullAction ha hs
  exact ⟨MulAction.compHom _ ρ.rangeRestrict,fun _ _ => rfl⟩

include c hd hf in
theorem Coding.core_tree :
    letI := c.action
    ∃ (_act : MulAction H (Core N v)) (T : SimpleGraph (Core N v)), T.IsTree ∧
      (∀ g : H, ∀ x : Core N v, label (g • x) = g • label x) ∧
      (∀ g : H, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y)) ∧
      ∀ u : Set E, (symmDiff (row f v) u).Finite →
        ∃ y : Core N v, ∀ g : H, g • u = u → g • y = y := by
  let := c.action
  obtain ⟨act,he⟩ := c.action_exists v hd
  let w : Core N v := ⟨⟨_,c.finite (hd v v)⟩,allowed_of_mem ⟨v,rfl⟩⟩
  let : Nonempty (Core N v) := ⟨w⟩
  have s := hull_system (profiles N v) c.nest
  refine ⟨act,graph label,s.tree,he,fun g _ _ => graph_smul (MulAction.toPerm g) g (he g),?_⟩
  intro u hu
  obtain ⟨n,hn⟩ := c.bounded v hf u hu
  let K := MulAction.stabilizer H u
  have hg (g : K) (x : Core N v) :
      label (g • x) = ⇑(MulAction.toPerm g.val) '' label x := he _ _
  have hgap (g : K) (x y : Core N v) : gap label (g • x) (g • y) = gap label x y := by
    unfold gap
    rw [hg,hg,← Set.image_symmDiff (MulAction.toPerm g.val).injective,
      Set.ncard_image_of_injective _ (MulAction.toPerm g.val).injective]
  have hle (g : K) (x y : Core N v) (h : label x ⊆ label y) :
      label (g • x) ⊆ label (g • y) := by
    rw [hg,hg]
    exact Set.image_mono h
  have hb : ∀ g : K, gap label (g • w) w ≤ n := by
    intro g
    have ht := hn g.val g.property
    rw [c.map] at ht
    unfold gap
    rw [hg]
    exact ht
  obtain ⟨y,hy⟩ := s.fixed (comparable (c.real v hd)) hgap hle w ⟨n,hb⟩
  exact ⟨y,fun g h => hy ⟨g,h⟩⟩

theorem realize {G : Subgroup (Equiv.Perm E)} [MulAction G V] {A : Set E}
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (code : Coding G f N) (cov : Covariant G f)
    (rows : ∀ x, (symmDiff (row f x) A).Finite)
    (i : Core N v → AlmostEq A) (hi : Function.Injective i)
    (he : letI := code.action
          ∀ (g : G) (x y : Core N v), label y = g • label x →
            (i y).val = ⇑g.val '' (i x).val) : HasTree G A := by
  let := code.action
  have fin (x y : V) := diff_finite (A := A) ⟨_,rows x⟩ ⟨_,rows y⟩
  obtain ⟨act,T,ht,hm,htg,hfix⟩ := code.core_tree v cov fin
  apply transfer ha ht htg i hi (fun g x => he g x _ (hm g x))
  intro u
  exact hfix u.val (diff_finite (A := A) ⟨_,rows v⟩ u)

end Stability.Cuts

namespace Stability.Cuts

variable {V H : Type*} [Group H] [MulAction H V]

def layer (R : V → V → Prop) : ℕ → V → Set V
  | 0, x => {x}
  | k+1, x => {y | ∃ z ∈ layer R k x, R z y}

variable {R : V → V → Prop}

lemma layer_prepend {x y : V} (hxy : R x y) (k : ℕ) (z : V)
    (hz : z ∈ layer R k y) : z ∈ layer R (k+1) x := by
  induction k generalizing z with
  | zero =>
    have h : z = y := hz
    exact ⟨x,rfl,by rwa [h]⟩
  | succ k ih =>
    obtain ⟨u,hu,huz⟩ := hz
    exact ⟨u,ih u hu,huz⟩

lemma layer_rev (hr : ∀ x y, R x y → R y x) (k : ℕ) (x y : V)
    (hy : y ∈ layer R k x) : x ∈ layer R k y := by
  induction k generalizing y with
  | zero => exact (show y = x from hy).symm
  | succ k ih =>
    obtain ⟨u,hu,huy⟩ := hy
    exact layer_prepend (hr u y huy) k x (ih u hu)

lemma layer_finite (hf : ∀ x, {y | R x y}.Finite) (k : ℕ) (x : V) :
    (layer R k x).Finite := by
  induction k with
  | zero => exact Set.finite_singleton _
  | succ k ih =>
    apply (ih.biUnion fun z _ => hf z).subset
    rintro y ⟨z,hz,hy⟩
    exact Set.mem_iUnion₂.mpr ⟨z,hz,hy⟩

lemma layer_move (hi : ∀ g : H, ∀ x y, R x y → R (g • x) (g • y)) (g : H)
    (k : ℕ) (x y : V) : y ∈ layer R k x → g • y ∈ layer R k (g • x) := by
  intro hy
  induction k generalizing y with
  | zero => exact congrArg (g • ·) (show y = x from hy)
  | succ k ih =>
    obtain ⟨z,hz,hy⟩ := hy
    exact ⟨_,ih _ hz,hi g z y hy⟩

lemma layer_one (x y : V) : y ∈ layer R 1 x ↔ R x y := by
  constructor
  · rintro ⟨z,hz,hy⟩
    rwa [← (show z = x from hz)]
  · exact fun h => ⟨x,rfl,h⟩

theorem geometry_of_relation (ht : ∀ x y : V, ∃ g : H, g • x = y)
    (hi : ∀ g : H, ∀ x y, R x y → R (g • x) (g • y))
    (hf : ∀ x, {y | R x y}.Finite) (hr : ∀ x y, R x y → R y x)
    (hs : ∀ x, R x x) (hc : ∀ x y, Relation.ReflTransGen R x y) :
    ∃ B : Neighborhoods V, B.Geometry ∧
      (∀ g : H, B.Preserves (MulAction.toPerm g)) ∧ ∀ x y, y ∈ B.ball 1 x ↔ R x y := by
  let B : Neighborhoods V := ⟨layer R,layer_finite hf,fun k x =>
    (layer_finite hf k x).subset fun y hy => layer_rev hr k y x hy⟩
  have hp (g : H) : B.Preserves (MulAction.toPerm g) := by
    intro k x y
    refine ⟨fun h => ?_,layer_move hi g k x y⟩
    simpa only [inv_smul_smul] using layer_move hi g⁻¹ k (g • x) (g • y) h
  refine ⟨B,⟨fun _ => rfl,fun x => (layer_one x x).mpr (hs x),?_,layer_rev hr,?_,?_⟩,
    hp,layer_one⟩
  · intro k x y
    exact exists_congr fun z => and_congr_right fun _ => (layer_one z y).symm
  · intro x y
    induction hc x y with
    | refl => exact ⟨0,rfl⟩
    | tail _ h ih =>
      obtain ⟨k,hk⟩ := ih
      exact ⟨k+1,_,hk,h⟩
  · intro x y
    obtain ⟨g,hg⟩ := ht x y
    exact ⟨_,hp g,hg⟩

def moveRel (H : Type*) [Group H] [MulAction H V] (v : V) (D : Set V) (x y : V) :=
  ∃ g : H, ∃ d ∈ D, x = g • v ∧ y = g • d

variable {v : V} {D : Set V}

lemma move_invariant (g : H) (x y : V) (h : moveRel H v D x y) :
    moveRel H v D (g • x) (g • y) := by
  obtain ⟨p,d,hd,rfl,rfl⟩ := h
  exact ⟨g*p,d,hd,(mul_smul _ _ _).symm,(mul_smul _ _ _).symm⟩

lemma move_reach (g : H) {x y : V} (h : Relation.ReflTransGen (moveRel H v D) x y) :
    Relation.ReflTransGen (moveRel H v D) (g • x) (g • y) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (move_invariant g _ _ h)

lemma move_connected (ht : ∀ x : V, ∃ g : H, g • v = x)
    (hr : ∀ x y, moveRel H v D x y → moveRel H v D y x)
    {S : Set H} (hg : Subgroup.closure S = ⊤) (hs : ∀ g ∈ S, g • v ∈ D) :
    ∀ x y, Relation.ReflTransGen (moveRel H v D) x y := by
  let R := moveRel H v D
  have rev {x y} (h : Relation.ReflTransGen R x y) : Relation.ReflTransGen R y x := by
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.head (hr _ _ h)
  have walk (g : H) : Relation.ReflTransGen R v (g • v) := by
    have hm : g ∈ Subgroup.closure S := by rw [hg]; trivial
    induction hm using Subgroup.closure_induction with
    | mem a ha => exact .single ⟨1,_,hs a ha,(one_smul H _).symm,(one_smul H _).symm⟩
    | one => rw [one_smul]
    | mul a b _ _ ha hb =>
      rw [mul_smul]
      exact ha.trans (move_reach a hb)
    | inv a _ ha => simpa using move_reach a⁻¹ (rev ha)
  intro x y
  obtain ⟨p,rfl⟩ := ht x
  obtain ⟨q,rfl⟩ := ht y
  exact (rev (walk p)).trans (walk q)

end Stability.Cuts

namespace Stability.Cuts
open scoped Pointwise
open Relation

variable {H V E : Type*} [Group H] [MulAction H V] [MulAction H E]
    {v : V} {f : E → Set V} {D : Set V}

lemma move_reverse {S : Set H} (hi : ∀ p ∈ S, p⁻¹ ∈ S)
    (hd : D = (fun g : H => g • v) '' S) :
    ∀ x y, moveRel H v D x y → moveRel H v D y x := by
  subst D
  rintro _ _ ⟨g,_,⟨p,hp,rfl⟩,rfl,rfl⟩
  exact ⟨g*p,_,⟨p⁻¹,hi _ hp,rfl⟩,(mul_smul g p v).symm,by rw [mul_smul,smul_inv_smul]⟩

lemma move_finite (hj : ∀ x y : V, {z | ∃ g : H, g • v = x ∧ g • y = z}.Finite)
    (hd : D.Finite) (x : V) : {y | moveRel H v D x y}.Finite := by
  apply (hd.biUnion fun y _ => hj x y).subset
  rintro _ ⟨g,d,h,rfl,rfl⟩
  exact Set.mem_iUnion₂.mpr ⟨d,h,g,rfl,rfl⟩

lemma moved_boundary (hf : Covariant H f)
    (hj : ∀ i j : E, {x | ∃ g : H, g • i = j ∧ g • v = x}.Finite)
    (hd : D.Finite) (ha : ∀ x, (symmDiff (row f v) (row f x)).Finite)
    (B : Neighborhoods V) (he : ∀ x y, y ∈ B.ball 1 x ↔ moveRel H v D x y)
    (i : E) : (broken (B.ball 1) (f i)).Finite := by
  apply (hd.biUnion fun y _ => (ha y).biUnion fun j _ => hj j i).subset
  rintro x ⟨⟨y,hy,hy'⟩,z,hz,hz'⟩
  have h : ∃ w ∈ B.ball 1 x, ¬ (x ∈ f i ↔ w ∈ f i) := by
    by_cases hx : x ∈ f i
    · exact ⟨z,hz,fun hh => hz' (hh.mp hx)⟩
    · exact ⟨y,hy,fun hh => hx (hh.mpr hy')⟩
  obtain ⟨w,hw,hw'⟩ := h
  obtain ⟨g,d,hD,rfl,rfl⟩ := (he x w).mp hw
  obtain ⟨j,rfl⟩ := MulAction.surjective g i
  rw [hf,Set.smul_mem_smul_set_iff,Set.smul_mem_smul_set_iff] at hw'
  refine Set.mem_iUnion₂.mpr ⟨d,hD,Set.mem_iUnion₂.mpr ⟨j,?_,g,rfl,rfl⟩⟩
  simp only [Set.mem_symmDiff,row,Set.mem_ofPred_eq]
  clear * - hw'
  tauto

lemma active_orbits (hf : Covariant H f)
    (hc : ∀ x y, ReflTransGen (moveRel H v D) x y)
    (i : E) (hi : ∃ x y, x ∈ f i ∧ y ∉ f i) :
    ∃ j ∈ ⋃ d ∈ D, symmDiff (row f v) (row f d), ∃ g : H, g • j = i := by
  by_contra hn
  obtain ⟨x,y,hx,hy⟩ := hi
  apply hy
  clear hy
  induction hc x y with
  | refl => exact hx
  | @tail u w _ h ih =>
    obtain ⟨g,d,hD,rfl,rfl⟩ := h
    obtain ⟨j,rfl⟩ := MulAction.surjective g i
    rw [hf,Set.smul_mem_smul_set_iff] at ih ⊢
    exact Classical.byContradiction fun h' => hn
      ⟨j,Set.mem_iUnion₂.mpr ⟨d,hD,.inl ⟨ih,h'⟩⟩,g,rfl⟩

theorem orbit_recode (hs : Small H E) (hf : Covariant H f)
    (ht : ∀ x, ∃ g : H, g • v = x)
    (hv : ∀ x y : V, {z | ∃ g : H, g • v = x ∧ g • y = z}.Finite)
    (hj : ∀ i j : E, {x | ∃ g : H, g • i = j ∧ g • v = x}.Finite)
    (ha : ∀ x, (symmDiff (row f v) (row f x)).Finite)
    {S : Set H} (hg : Subgroup.closure S = ⊤) (ho : (1 : H) ∈ S)
    (hi : ∀ p ∈ S, p⁻¹ ∈ S) (hd : ((fun g : H => g • v) '' S).Finite) :
    ∃ N, Coding H f N := by
  let D := (fun g : H => g • v) '' S
  have : Nonempty V := ⟨v⟩
  have hr := move_reverse (D := D) (v := v) hi rfl
  have hstay (x : V) : moveRel H v D x x := by
    obtain ⟨g,rfl⟩ := ht x
    exact ⟨g,v,⟨1,ho,one_smul H v⟩,rfl,rfl⟩
  have hc := move_connected ht hr hg (fun g h => ⟨g,h,rfl⟩)
  have htrans (x y : V) : ∃ g : H, g • x = y := by
    obtain ⟨g,rfl⟩ := ht x
    obtain ⟨p,rfl⟩ := ht y
    exact ⟨p*g⁻¹,by rw [mul_smul, inv_smul_smul]⟩
  obtain ⟨B,hB,hp,he⟩ := geometry_of_relation htrans move_invariant
    (move_finite hv hd) hr hstay hc
  exact recode hB hp hf hs (moved_boundary hf hj hd ha B he)
    (hd.biUnion fun d _ => ha d) (active_orbits hf hc)

end Stability.Cuts

open OMA.S_mo_231710
open scoped Pointwise
namespace Stability.Cuts

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E} {e : E}

abbrev Space (G : Subgroup (Equiv.Perm E)) (A : Set E) (e : E) :=
  MulAction.orbit G (e,A)

def origin (G : Subgroup (Equiv.Perm E)) (A : Set E) (e : E) : Space G A e :=
  ⟨(e,A),MulAction.mem_orbit_self _⟩

def columns (G : Subgroup (Equiv.Perm E)) (A : Set E) (e : E) (i : E) :
    Set (Space G A e) := {x | i ∈ x.val.2}

lemma col_move : Covariant G (columns G A e) := by
  intro g i
  ext x
  obtain ⟨y,rfl⟩ := MulAction.surjective g x
  rw [Set.smul_mem_smul_set_iff]
  change g • i ∈ g • y.val.2 ↔ i ∈ y.val.2
  exact Set.smul_mem_smul_set_iff

lemma trans_space (x : Space G A e) : ∃ p : G, p • origin G A e = x := by
  obtain ⟨p,hp⟩ := x.property
  exact ⟨p,Subtype.ext hp⟩

lemma row_finite (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite) (x : Space G A e) :
    (symmDiff (row (columns G A e) x) A).Finite := by
  obtain ⟨g,rfl⟩ := trans_space x
  exact ha _ g.property

variable [TopologicalSpace E] [DiscreteTopology E]
  (hc : ∀ i : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p i = i})
  (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)

include hc ha

lemma space_fiber (i j : E) (v : Space G A e) :
    {z | ∃ g : G, g • i = j ∧ g • v = z}.Finite := by
  have hp := finite_transporter_eval (point_conditions hc ha).1 i j v.val.1
  have hq := finite_fiber_images hc ha ⟨_,row_finite ha v⟩ i j
  apply Set.Finite.of_finite_image (f := fun x : Space G A e => x.val) _ Subtype.val_injective.injOn
  apply (hp.prod hq).subset
  rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
  exact ⟨⟨g.val,g.property,hg,rfl⟩,g,hg,rfl⟩

theorem generated_coding (e : E) {S : Set G} (hs : S.Finite)
    (hg : Subgroup.closure ({g : G | g • e = e} ∪ S) = ⊤) :
    ∃ N, Coding G (columns G A e) N := by
  let v := origin G A e
  let K := {g : G | g • e = e}
  let T := K ∪ (S ∪ (fun g : G => g⁻¹) '' S)
  have ht : Subgroup.closure T = ⊤ := by
    apply top_unique
    rw [← hg]
    exact Subgroup.closure_mono (Set.union_subset_union_right K Set.subset_union_left)
  have hi : ∀ g ∈ T, g⁻¹ ∈ T := by
    rintro g (h | h | ⟨p,hp,rfl⟩)
    · left
      exact inv_smul_eq_iff.mpr (show g • e = e from h).symm
    · exact .inr (.inr ⟨g,h,rfl⟩)
    · exact .inr (.inl (by simpa using hp))
  have hd : ((fun g : G => g • v) '' T).Finite := by
    unfold T
    rw [Set.image_union]
    exact (space_fiber hc ha e e v).union ((hs.union (hs.image _)).image _)
  have small : Small G E := by
    intro i j t
    apply (finite_transporter_eval (point_conditions hc ha).1 i j t).subset
    rintro _ ⟨g,h,rfl⟩
    exact ⟨g.val,g.property,h,rfl⟩
  apply orbit_recode (v := v) small col_move trans_space _ (fun i j => space_fiber hc ha i j v)
    _ ht (.inl (one_smul G e)) hi hd
  · intro x y
    apply (space_fiber hc ha e x.val.1 y).subset
    rintro _ ⟨g,h,rfl⟩
    exact ⟨g,congrArg (fun z : Space G A e => z.val.1) h,rfl⟩
  · intro x
    rw [symmDiff_comm]
    exact row_finite ha x

theorem generated_core (e : E) {S : Set G} (hs : S.Finite)
    (hg : Subgroup.closure ({g : G | g • e = e} ∪ S) = ⊤) :
    ∃ (N : Set (Set (Space G A e))) (c : Coding G (columns G A e) N),
      letI := c.action
      ∃ (_act : MulAction G (Core N (origin G A e))) (T : SimpleGraph (Core N (origin G A e))),
        T.IsTree ∧ (∀ g : G, ∀ x : Core N (origin G A e), label (g • x) = g • label x) ∧
        (∀ g : G, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y)) ∧
        ∀ u : AlmostEq A, ∃ y : Core N (origin G A e),
          ∀ g : G, ⇑g.val '' u.val = u.val → g • y = y := by
  obtain ⟨N,c⟩ := generated_coding hc ha e hs hg
  let := c.action
  have hd (x y : Space G A e) := diff_finite (A := A) ⟨_,row_finite ha x⟩ ⟨_,row_finite ha y⟩
  obtain ⟨act,T,ht,he,hi,hf⟩ := c.core_tree (origin G A e) col_move hd
  refine ⟨N,c,act,T,ht,he,hi,fun u => ?_⟩
  exact hf u.val (by rw [symmDiff_comm]; exact u.property)

end Stability.Cuts

namespace Stability.Cuts
open scoped Pointwise

variable {H E V : Type*} [Group H] [MulAction H E] [MulAction H V]
    {f : E → Set V} {N : Set (Set V)}

def Varies (a : Set V) := ∃ x y, x ∈ a ∧ y ∉ a

lemma diff_row {x y : V} {i : E} :
    i ∈ symmDiff (row f x) (row f y) ↔ ¬ (x ∈ f i ↔ y ∈ f i) := by
  simp only [Set.mem_symmDiff,row,Set.mem_ofPred_eq]
  tauto

theorem output_fiber (hf : Covariant H f) (hs : Small H E)
    (hd : ∀ x y, (symmDiff (row f x) (row f y)).Finite)
    {a b : Set V} (ha : Varies a) (hb : Local f b) (i : E) :
    {j | ∃ g : H, g • a = b ∧ g • i = j}.Finite := by
  obtain ⟨x,y,hx,hy⟩ := ha
  obtain ⟨T,ht,hr⟩ := hb
  apply ((hd x y).biUnion fun k _ => ht.biUnion fun l _ => hs k l i).subset
  rintro _ ⟨g,rfl,rfl⟩
  have h : ∃ l ∈ T, ¬ (g • x ∈ f l ↔ g • y ∈ f l) := by
    by_contra! hn
    exact hy (Set.smul_mem_smul_set_iff.mp ((hr _ _ hn).mp (Set.smul_mem_smul_set hx)))
  obtain ⟨l,hl,hn⟩ := h
  obtain ⟨k,rfl⟩ := MulAction.surjective g l
  rw [hf,Set.smul_mem_smul_set_iff,Set.smul_mem_smul_set_iff] at hn
  exact Set.mem_iUnion₂.mpr ⟨k,diff_row.mpr hn,Set.mem_iUnion₂.mpr ⟨_,hl,g,rfl,rfl⟩⟩

def decode (H : Type*) [Group H] [MulAction H E] [MulAction H V]
    (f : E → Set V) (D : Set E) (S : E → Set (Set V)) (u : Set (Set V)) : Set E :=
  {j | (∀ x, x ∈ f j) ∨ ∃ i ∈ D, ∃ g : H, g • i = j ∧ ∃ x ∈ f i,
    ∀ a ∈ S i, x ∈ a ↔ g • a ∈ u}

lemma decode_move (hf : Covariant H f) (D : Set E) (S : E → Set (Set V))
    (u : Set (Set V)) (p : H) :
    decode H f D S (p • u) = p • decode H f D S u := by
  have h (q : H) (t : Set (Set V)) (j : E) (hj : j ∈ decode H f D S t) :
      q • j ∈ decode H f D S (q • t) := by
    rcases hj with h | ⟨i,hi,g,rfl,x,hx,hh⟩
    · left
      intro y
      obtain ⟨z,rfl⟩ := MulAction.surjective q y
      rw [hf,Set.smul_mem_smul_set_iff]
      exact h z
    · right
      refine ⟨i,hi,q*g,mul_smul _ _ _,x,hx,fun a ha => ?_⟩
      rw [mul_smul,Set.smul_mem_smul_set_iff]
      exact hh a ha
  ext j
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  exact ⟨fun hj => by simpa using h p⁻¹ _ _ hj,fun hj => by simpa using h p _ _ hj⟩

lemma varying_reads (c : Coding H f N) (i : E) :
    ∃ S : Set (Set V), S.Finite ∧ (∀ a ∈ S, a ∈ N ∧ Varies a) ∧ Reads id S (f i) := by
  obtain ⟨S,hS,hs,hr⟩ := c.decode i
  refine ⟨{a ∈ S | Varies a},hS.sep _,fun a ha => ⟨hs ha.1,ha.2⟩,?_⟩
  intro x y h
  apply hr
  intro a ha
  by_cases hv : Varies a
  · exact h a ⟨ha,hv⟩
  exact ⟨fun hx => Classical.byContradiction fun hy => hv ⟨x,y,hx,hy⟩,
    fun hy => Classical.byContradiction fun hx => hv ⟨y,x,hy,hx⟩⟩

def Seen (H : Type*) [Group H] [MulAction H E] (f : E → Set V) (D : Set E) :=
  ∀ j, Varies (f j) → ∃ i ∈ D, ∃ g : H, g • i = j

theorem decode_finite (hf : Covariant H f) (hs : Small H E) (c : Coding H f N)
    (hd : ∀ x y, (symmDiff (row f x) (row f y)).Finite)
    {D : Set E} (hD : D.Finite) (hcov : Seen H f D)
    {S : E → Set (Set V)} (hS : ∀ i, (S i).Finite)
    (hvar : ∀ i, ∀ a ∈ S i, a ∈ N ∧ Varies a) (hr : ∀ i, Reads id (S i) (f i))
    (v : V) (u : Set N) (hu : (symmDiff u (profiles N v)).Finite) :
    (symmDiff (decode H f D S (Subtype.val '' u)) (row f v)).Finite := by
  let F := ⋃ i ∈ D, ⋃ a ∈ S i, ⋃ b ∈ symmDiff u (profiles N v),
    {j | ∃ g : H, g • a = b.val ∧ g • i = j}
  have hF : F.Finite := hD.biUnion fun i _ => (hS i).biUnion fun a ha =>
    hu.biUnion fun b _ => output_fiber hf hs hd (hvar i a ha).2 (c.local_read _ b.property) i
  apply hF.subset
  intro j hj
  by_contra hn
  have key (i : E) (hi : i ∈ D) (g : H) (hg : g • i = j) (a : Set V) (ha : a ∈ S i) :
      g⁻¹ • v ∈ a ↔ g • a ∈ Subtype.val '' u := by
    let b : N := ⟨g • a,c.stable g a (hvar i a ha).1⟩
    have h : b ∉ symmDiff u (profiles N v) := fun hb => hn (Set.mem_iUnion₂.mpr
      ⟨i,hi,Set.mem_iUnion₂.mpr ⟨a,ha,Set.mem_iUnion₂.mpr ⟨b,hb,g,rfl,hg⟩⟩⟩)
    have hh : b ∈ profiles N v ↔ b ∈ u := by
      rw [Set.mem_symmDiff] at h
      clear * - h
      tauto
    rw [← Set.mem_smul_set_iff_inv_smul_mem]
    exact hh.trans ⟨fun h => ⟨b,h,rfl⟩,fun ⟨z,hz,he⟩ =>
      (show z = b from Subtype.ext he) ▸ hz⟩
  rcases hj with ⟨h,hv⟩ | ⟨hv,h⟩
  · apply hv
    rcases h with h | ⟨i,hi,g,hg,x,hx,hh⟩
    · exact h v
    change v ∈ f j
    rw [← hg,hf,Set.mem_smul_set_iff_inv_smul_mem]
    exact (hr i x (g⁻¹ • v) fun a ha => (hh a ha).trans (key i hi g hg a ha).symm).mp hx
  · apply h
    by_cases hx : ∀ x, x ∈ f j
    · exact .inl hx
    push Not at hx
    obtain ⟨y,hy⟩ := hx
    obtain ⟨i,hi,g,hg⟩ := hcov j ⟨v,y,hv,hy⟩
    refine .inr ⟨i,hi,g,hg,g⁻¹ • v,?_,key i hi g hg⟩
    rw [← Set.mem_smul_set_iff_inv_smul_mem,← hf,hg]
    exact hv

open OMA.S_mo_231710

theorem Coding.reverse_map (c : Coding H f N) (hf : Covariant H f) (hs : Small H E)
    (hd : ∀ x y, (symmDiff (row f x) (row f y)).Finite)
    {D : Set E} (hD : D.Finite) (hcov : Seen H f D) (v : V) :
    letI := c.action
    ∃ b : Core N v → AlmostEq (row f v), ∀ (p : H) (x y : Core N v),
      label y = p • label x → (b y).val = p • (b x).val := by
  let := c.action
  choose S hS hvar hr using varying_reads c
  let b (x : Core N v) : AlmostEq (row f v) :=
    ⟨_,decode_finite hf hs c hd hD hcov hS hvar hr v (label x) x.val.property⟩
  refine ⟨b,fun p x y hy => ?_⟩
  have hm : Subtype.val '' label y = p • (Subtype.val '' label x) := by
    rw [hy]
    change Subtype.val '' ((fun i : N => p • i) '' label x) =
      (fun i : Set V => p • i) '' (Subtype.val '' label x)
    rw [Set.image_image,Set.image_image]
    rfl
  change Stability.Cuts.decode H f D S (Subtype.val '' label y) = p • Stability.Cuts.decode H f D S (Subtype.val '' label x)
  rw [hm,decode_move hf]

end Stability.Cuts

open OMA.S_mo_231710
open scoped Pointwise
namespace Stability.Cuts

variable {E : Type*} [TopologicalSpace E] [DiscreteTopology E]
    {G : Subgroup (Equiv.Perm E)} {A : Set E}
    (hc : ∀ i : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p i = i})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)

include hc ha

lemma generated_seen (e : E) {S : Set G} (hs : S.Finite)
    (hg : Subgroup.closure ({g : G | g • e = e} ∪ S) = ⊤) :
    ∃ D : Set E, D.Finite ∧ Seen G (columns G A e) D := by
  let L := {g : G | g • e = e} ∪ S
  let D := changes (pointGroup G e) A ∪ ⋃ g ∈ S, symmDiff (g • A) A
  have hD : D.Finite :=
    ((point_conditions hc ha).2 e).union (hs.biUnion fun g _ => ha _ g.property)
  refine ⟨D,hD,fun i hi => ?_⟩
  by_contra hn
  have avoid (g : G) : g • i ∉ D := fun h =>
    hn ⟨_,h,g⁻¹,inv_smul_smul _ _⟩
  have aux (p : G) (hp : p ∈ L) (g : G) : g • i ∈ A ↔ (p * g) • i ∈ A := by
    by_contra h
    rcases hp with hpe | hps
    · exact avoid g (.inl ⟨p.val,⟨p.property,hpe⟩,h⟩)
    · apply avoid (p*g)
      right
      refine Set.mem_iUnion₂.mpr ⟨p,hps,?_⟩
      rw [mul_smul] at h ⊢
      rw [Set.mem_symmDiff,Set.smul_mem_smul_set_iff]
      clear * - h
      tauto
  have step (p : G) : ∀ g : G, g • i ∈ A ↔ (p*g) • i ∈ A := by
    have hp : p ∈ Subgroup.closure L := by rw [show Subgroup.closure L = ⊤ from hg]; trivial
    induction hp using Subgroup.closure_induction with
    | mem p hp => exact aux p hp
    | one => intro g; rw [one_mul]
    | mul p q _ _ hp hq =>
      intro g
      rw [mul_assoc]
      exact (hq g).trans (hp (q*g))
    | inv p _ hp =>
      intro g
      simpa only [mul_inv_cancel_left] using (hp (p⁻¹*g)).symm
  have constant (x : Space G A e) : x ∈ columns G A e i ↔ i ∈ A := by
    obtain ⟨p,rfl⟩ := trans_space x
    change i ∈ p • A ↔ i ∈ A
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    simpa using (step p⁻¹ 1).symm
  obtain ⟨x,y,hx,hy⟩ := hi
  exact hy ((constant y).mpr ((constant x).mp hx))

theorem generated_model (e : E) {S : Set G} (hs : S.Finite)
    (hg : Subgroup.closure ({g : G | g • e = e} ∪ S) = ⊤) :
    ∃ (N : Set (Set (Space G A e))) (_act : MulAction G (Core N (origin G A e)))
      (T : SimpleGraph (Core N (origin G A e))) (b : Core N (origin G A e) → AlmostEq A)
      (q : AlmostEq A → Core N (origin G A e)),
      T.IsTree ∧ (∀ g : G, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y)) ∧
      (∀ g : G, ∀ x, (b (g • x)).val = ⇑g.val '' (b x).val) ∧
      (∀ g : G, ∀ x y : AlmostEq A, y.val = ⇑g.val '' x.val → q y = g • q x) := by
  obtain ⟨N,c,act,T,ht,he,hi,hf⟩ := generated_core hc ha e hs hg
  let := c.action
  have small : Small G E := by
    intro i j t
    apply (finite_transporter_eval (point_conditions hc ha).1 i j t).subset
    rintro _ ⟨g,h,rfl⟩
    exact ⟨g.val,g.property,h,rfl⟩
  obtain ⟨D,hD,hcov⟩ := generated_seen hc ha e hs hg
  have hd (x y : Space G A e) := diff_finite (A := A) ⟨_,row_finite ha x⟩ ⟨_,row_finite ha y⟩
  obtain ⟨b,hb⟩ := c.reverse_map col_move small hd hD hcov (origin G A e)
  let := vertexAction ha
  obtain ⟨q,hq⟩ := choose_equivariant (H := G) (V := Core N (origin G A e))
    (W := AlmostEq A) (fun x => by
      obtain ⟨y,hy⟩ := hf x
      exact ⟨y,fun g h => hy g (congrArg Subtype.val h)⟩)
  refine ⟨N,act,T,b,q,ht,hi,fun g x => hb g x _ (he g x),fun g x y hy => ?_⟩
  rw [show y = g • x from Subtype.ext hy,hq]

end Stability.Cuts

namespace Stability
open OMA.S_mo_231710

universe u

def CrossingRemaining : Prop :=
  ∀ (E : Type u) [TopologicalSpace E] [DiscreteTopology E] (G : Subgroup (Equiv.Perm E)),
    IsClosedPerm G → ∀ A : Set E,
    (∀ e : E, IsCompactPerm {g : Equiv.Perm E | g ∈ G ∧ g e = e}) →
    (∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite) →
    Nonempty E → (∀ e, ¬ LocalFixed G A e) →
    (∀ w : AlmostEq A, ¬ Cuts.Nested (Cuts.orbit G w.val)) → HasTree G A

theorem crossing_iff : Remaining.{u} ↔ CrossingRemaining.{u} := by
  constructor
  · exact fun h E _ _ G hG A hc ha he hl _ => h E G hG A hc ha he hl
  · intro h E _ _ G hG A hc ha he hl
    by_cases ht : ∃ w : AlmostEq A, Cuts.Nested (Cuts.orbit G w.val)
    · obtain ⟨w,hw⟩ := ht
      exact Cuts.orbit_tree ha w hw
    exact h E G hG A hc ha he hl (not_exists.mp ht)

end Stability

open scoped Pointwise
namespace Stability.Cuts

variable {H X I E V : Type*} [Group H] [MulAction H X] [MulAction H I]
    {F : X → Set I}

def Covered (H : Type*) [Group H] {X : Type*} [MulAction H X] (s : Set X) :=
  ∃ D : Set X, D.Finite ∧ ∀ x ∈ s, ∃ y ∈ D, ∃ g : H, g • y = x

lemma Covered.bound {s : Set X} (hc : Covered H s) (d : X → ℕ)
    (he : ∀ (g : H) x, d (g • x) = d x) : ∃ n, ∀ x ∈ s, d x ≤ n := by
  obtain ⟨D,hD,hd⟩ := hc
  obtain ⟨n,hn⟩ := (hD.image d).bddAbove
  refine ⟨n,fun x hx => ?_⟩
  obtain ⟨y,hy,g,rfl⟩ := hd x hx
  rw [he]
  exact hn (Set.mem_image_of_mem d hy)

lemma System.cover (s : System F) (he : ∀ (g : H) x, F (g • x) = g • F x)
    (hc : Covered H (Set.univ : Set I)) :
    Covered H {p : X × X | (graph F).Adj p.1 p.2} := by
  classical
  obtain ⟨D,hD,hd⟩ := hc
  let P (i : I) (p : X × X) := (graph F).Adj p.1 p.2 ∧ i ∈ F p.1 ∧ i ∉ F p.2
  have fin (i : I) : {p | P i p}.Finite := by
    apply Set.Subsingleton.finite
    rintro ⟨x,y⟩ ⟨h,hx,hy⟩ ⟨u,v⟩ ⟨k,hu,hv⟩
    have hm : x = u := s.matching h k hx hy hu hv
    have hn : s(u,v) = s(x,y) := s.edge h k hx hy hu hv
    subst u
    simp_all [h.ne]
  let B := ⋃ i ∈ D, {p | P i p}
  have hB : B.Finite := hD.biUnion fun i _ => fin i
  refine ⟨B ∪ Prod.swap '' B,hB.union (hB.image _),?_⟩
  have aux (x y : X) (h : (graph F).Adj x y) (i : I) (hx : i ∈ F x) (hy : i ∉ F y) :
      ∃ p ∈ B, ∃ g : H, g • p = (x,y) := by
    obtain ⟨j,hj,g,rfl⟩ := hd i trivial
    obtain ⟨a,rfl⟩ := MulAction.surjective g x
    obtain ⟨b,rfl⟩ := MulAction.surjective g y
    have k := graph_smul (MulAction.toPerm g⁻¹) g⁻¹ (he _) h
    rw [inv_smul_smul,inv_smul_smul] at k
    rw [he,Set.smul_mem_smul_set_iff] at hx hy
    exact ⟨(a,b),Set.mem_iUnion₂.mpr ⟨j,hj,k,hx,hy⟩,g,rfl⟩
  rintro ⟨x,y⟩ (h : (graph F).Adj x y)
  obtain ⟨i,hi⟩ := Set.symmDiff_nonempty.mpr (s.inj.ne h.ne)
  rcases hi with ⟨hx,hy⟩ | ⟨hy,hx⟩
  · obtain ⟨p,hp,g,hg⟩ := aux x y h i hx hy
    exact ⟨p,.inl hp,g,hg⟩
  · obtain ⟨p,hp,g,hg⟩ := aux y x h.symm i hy hx
    exact ⟨p.swap,.inr ⟨_,hp,rfl⟩,g,congrArg Prod.swap hg⟩

omit [MulAction H I] in
lemma System.vertices (s : System F) (w : X)
    (hc : Covered H {p : X × X | (graph F).Adj p.1 p.2}) :
    Covered H (Set.univ : Set X) := by
  obtain ⟨D,hD,hd⟩ := hc
  refine ⟨insert w (Prod.fst '' D),(hD.image _).insert _,fun x _ => ?_⟩
  obtain ⟨p⟩ := s.reach x w
  cases p with
  | nil => exact ⟨_,.inl rfl,1,one_smul _ _⟩
  | @cons _ y _ h _ =>
    obtain ⟨z,hz,g,hg⟩ := hd (x,y) h
    exact ⟨z.1,.inr ⟨_,hz,rfl⟩,g,congrArg Prod.fst hg⟩

variable [MulAction H E] [MulAction H V] {f : E → Set V} {N : Set (Set V)}

lemma Coding.cover (c : Coding H f N) :
    letI := c.action
    Covered H (Set.univ : Set N) := by
  let := c.action
  obtain ⟨D,hD,hd⟩ := c.finite_orbits
  refine ⟨Subtype.val ⁻¹' D,hD.preimage Subtype.val_injective.injOn,fun i _ => ?_⟩
  have hi : i.val ∈ spread H D := hd.subset i.property
  obtain ⟨b,hb,g,hg⟩ := hi
  have hb' : b ∈ N := by rw [hd]; exact ⟨_,hb,1,one_smul _ _⟩
  exact ⟨⟨b,hb'⟩,hb,g,Subtype.ext hg⟩

lemma core_varies {v : V} {x y : Core N v} {i : N}
    (hx : i ∈ label x) (hy : i ∉ label y) : Varies i.val := by
  obtain ⟨_,⟨a,rfl⟩,ha,_⟩ := x.property i i (.inl hx)
  have hm := ha.mpr hx
  obtain ⟨_,⟨b,rfl⟩,hb,_⟩ := y.property i i (.inr (.inr ⟨_,⟨a,rfl⟩,hm,hm⟩))
  exact ⟨a,b,hm,mt hb.mp hy⟩

theorem Coding.pair_small (c : Coding H f N) (hf : Covariant H f) (hs : Small H E)
    (hd : ∀ x y, (symmDiff (row f x) (row f y)).Finite)
    {v : V} [MulAction H (Core N v)]
    (he : letI := c.action
          ∀ (g : H) (x : Core N v), label (g • x) = g • label x)
    (x y : Core N v) (hne : x ≠ y) (t : E) :
    {z | ∃ g : H, (g • x = x ∧ g • y = y ∨ g • x = y ∧ g • y = x) ∧ g • t = z}.Finite := by
  let := c.action
  let D := symmDiff (label x) (label y)
  have hD : D.Finite := diff_finite x.val y.val
  obtain ⟨i,hi⟩ := Set.symmDiff_nonempty.mpr (label_inj.ne hne)
  have hv : Varies i.val := by
    rcases hi with ⟨hx,hy⟩ | ⟨hy,hx⟩
    · exact core_varies hx hy
    · exact core_varies hy hx
  apply (hD.biUnion fun j _ => output_fiber hf hs hd hv (c.local_read _ j.property) t).subset
  rintro _ ⟨g,hg,rfl⟩
  have hm : g • D = D := by
    change ⇑(MulAction.toPerm g) '' symmDiff (label x) (label y) = D
    rw [Set.image_symmDiff (MulAction.toPerm g).injective]
    change symmDiff (g • label x) (g • label y) = D
    rw [← he,← he]
    rcases hg with ⟨h,k⟩ | ⟨h,k⟩
    · rw [h,k]
    · rw [h,k,symmDiff_comm]
  exact Set.mem_iUnion₂.mpr ⟨g • i,hm ▸ (show g • i ∈ g • D from Set.smul_mem_smul_set hi),g,rfl,rfl⟩

end Stability.Cuts

namespace Stability.Cuts
variable {H X : Type*} [Group H] [MulAction H X]

def Light (H : Type*) [Group H] (E : Type*) [MulAction H E] {X : Type*}
    [MulAction H X] (x : X) :=
  ∀ t : E, {z | ∃ g : H, g • x = x ∧ g • t = z}.Finite

end Stability.Cuts

namespace Stability.Cuts
variable {H X E : Type*} [Group H] [MulAction H X] [MulAction H E]

lemma Light.move {x : X} (h : Light H E x) (g : H) : Light H E (g • x) := by
  intro t
  apply ((h (g⁻¹ • t)).image (g • ·)).subset
  rintro _ ⟨p,hp,rfl⟩
  refine ⟨_,⟨g⁻¹ * p * g,?_,rfl⟩,?_⟩
  · rw [mul_smul,mul_smul,hp,inv_smul_smul]
  · simp only [mul_smul,smul_inv_smul]

lemma Light.fiber {x : X} (h : Light H E x) (y : X) (i : E) :
    {z | ∃ g : H, g • x = y ∧ g • i = z}.Finite := by
  by_cases he : ∃ g : H, g • x = y
  · obtain ⟨g,rfl⟩ := he
    apply ((h i).image (g • ·)).subset
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨_,⟨g⁻¹*p,by rw [mul_smul,hp,inv_smul_smul],rfl⟩,by simp only [mul_smul,smul_inv_smul]⟩
  · exact Set.finite_empty.subset (by rintro _ ⟨g,hg,_⟩; exact (he ⟨g,hg⟩).elim)

omit [MulAction H E] in
lemma Covered.uniform {s : Set X} (hc : Covered H s)
    (P : X → ℕ → Prop) (hP : ∀ x, ∃ n, P x n)
    (hm : ∀ x n m, n ≤ m → P x n → P x m)
    (he : ∀ (g : H) x n, P x n → P (g • x) n) :
    ∃ n, ∀ x ∈ s, P x n := by
  obtain ⟨D,hD,hd⟩ := hc
  choose d hd' using hP
  obtain ⟨n,hn⟩ := (hD.image d).bddAbove
  refine ⟨n,fun x hx => ?_⟩
  obtain ⟨y,hy,g,rfl⟩ := hd x hx
  exact he g _ _ (hm y _ _ (hn (Set.mem_image_of_mem d hy)) (hd' y))

end Stability.Cuts

namespace Stability.Cuts
open scoped Pointwise

variable {I X E H : Type*} {F : X → Set I} {x y z w : X}

lemma System.add (s : System F) (h : Mid F x z y) :
    gap F x y = gap F x z + gap F z y := by
  have hu : symmDiff (F x) (F y) = symmDiff (F x) (F z) ∪ symmDiff (F z) (F y) := by
    ext i
    specialize h i
    simp only [Set.mem_symmDiff,Set.mem_union]
    tauto
  have hd : Disjoint (symmDiff (F x) (F z)) (symmDiff (F z) (F y)) := by
    rw [Set.disjoint_left]
    intro i
    specialize h i
    simp only [Set.mem_symmDiff]
    tauto
  unfold gap
  rw [hu,Set.ncard_union_eq hd (s.fin _ _) (s.fin _ _)]

lemma Mid.inner (h : Mid F x z y) (k : Mid F x w z) : Mid F x w y :=
  fun i hi => k i (h i hi)

lemma System.chain (s : System F) (h : Mid F x z y) (k : Mid F z y w) (hne : z ≠ y) :
    Mid F x z w ∧ Mid F x y w := by
  have hn : ¬ Mid F w z y := by
    intro m
    exact (s.lt m hne).not_ge (s.lt k.symm hne.symm).le
  have hm := (s.split h w).resolve_right hn
  exact ⟨hm.symm,(hm.inner k.symm).symm⟩

def Deep (F : X → Set I) (π : E → X) (x : X) :=
  ∀ y : X, ∀ n : ℕ, ∃ i, Mid F (π i) x y ∧ n < gap F (π i) x

variable {π : E → X}

lemma System.convex (s : System F) (h : Mid F x z y) (hx : Deep F π x) (hy : Deep F π y) :
    Deep F π z := by
  intro w n
  have aux (a : X) (ha : Deep F π a) (hm : Mid F w z a) :
      ∃ i, Mid F (π i) z w ∧ n < gap F (π i) z := by
    by_cases he : a = z
    · subst a; exact ha w n
    obtain ⟨i,hi,hd⟩ := ha z n
    have ht := s.chain hi hm.symm he
    exact ⟨i,ht.2,hd.trans (s.lt (show Mid F (π i) a z from hi) he)⟩
  exact (s.split h w).elim (aux x hx) (aux y hy)

lemma System.nearest (s : System F) (h : ∃ x, Deep F π x) (w : X) :
    ∃ x, Deep F π x ∧ ∀ y, Deep F π y → x ≠ y → gap F w x < gap F w y := by
  classical
  have hex : ∃ n, ∃ x, Deep F π x ∧ gap F w x = n := by
    obtain ⟨x,hx⟩ := h
    exact ⟨_,x,hx,rfl⟩
  obtain ⟨x,hx,hg⟩ := Nat.find_spec hex
  refine ⟨x,hx,fun y hy hn => ?_⟩
  obtain ⟨z,hz,h₁,h₂⟩ := s.med x y w
  have hle : gap F w x ≤ gap F w z := hg.trans_le
    (Nat.find_min' hex ⟨z,s.convex hz hx hy,rfl⟩)
  have he : z = x := Classical.byContradiction fun h => (s.lt h₁.symm h).not_ge hle
  subst z
  exact s.lt h₂.symm hn

def deepLabel (F : X → Set I) (π : E → X) (a : {x // Deep F π x}) := F a.val

theorem System.deep (s : System F) : System (deepLabel F π) where
  inj := fun _ _ h => Subtype.ext (s.inj h)
  fin a b := s.fin a.val b.val
  nest := by
    rintro i j ⟨_,⟨a,rfl⟩,ha⟩ ⟨_,⟨b,rfl⟩,hb⟩ ⟨_,⟨c,rfl⟩,hc⟩ ⟨_,⟨d,rfl⟩,hd⟩
    exact s.nest i j ⟨_,⟨a.val,rfl⟩,ha⟩ ⟨_,⟨b.val,rfl⟩,hb⟩
      ⟨_,⟨c.val,rfl⟩,hc⟩ ⟨_,⟨d.val,rfl⟩,hd⟩
  med a b c := by
    obtain ⟨z,h,k,l⟩ := s.med a.val b.val c.val
    exact ⟨⟨z,s.convex h a.property b.property⟩,h,k,l⟩

variable [Group H] [MulAction H X] [MulAction H I] [MulAction H E]
    (he : ∀ (g : H) x, F (g • x) = g • F x)
    (hp : ∀ (g : H) i, π (g • i) = g • π i)

include he in
lemma gap_move (g : H) (x y : X) : gap F (g • x) (g • y) = gap F x y := by
  unfold gap
  rw [he,he]
  change (symmDiff (⇑(MulAction.toPerm g) '' F x) (⇑(MulAction.toPerm g) '' F y)).ncard = _
  rw [← Set.image_symmDiff (MulAction.toPerm g).injective,
    Set.ncard_image_of_injective _ (MulAction.toPerm g).injective]

include he in
lemma mid_move (g : H) (h : Mid F x z y) : Mid F (g • x) (g • z) (g • y) := by
  intro i
  obtain ⟨i,rfl⟩ := MulAction.surjective g i
  rw [he,he,he,Set.smul_mem_smul_set_iff,Set.smul_mem_smul_set_iff,Set.smul_mem_smul_set_iff]
  exact h i

include he hp in
lemma deep_move (g : H) (h : Deep F π x) : Deep F π (g • x) := by
  intro y n
  obtain ⟨z,rfl⟩ := MulAction.surjective g y
  obtain ⟨i,hi,hd⟩ := h z n
  exact ⟨g • i,by rw [hp]; exact mid_move he g hi,by rw [hp,gap_move he]; exact hd⟩

abbrev deepAction (he : ∀ (g : H) x, F (g • x) = g • F x)
    (hp : ∀ (g : H) i, π (g • i) = g • π i) : MulAction H {x // Deep F π x} where
  smul g x := ⟨g • x.val,deep_move he hp g x.property⟩
  one_smul x := Subtype.ext (one_smul H x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

include he hp in
lemma System.deep_fixed (s : System F) (h : ∃ x, Deep F π x) (w : X) :
    letI := deepAction he hp
    ∃ x : {x // Deep F π x}, ∀ g : H, g • w = w → g • x = x := by
  let := deepAction he hp
  obtain ⟨x,hx,hm⟩ := s.nearest h w
  refine ⟨⟨x,hx⟩,fun g hg => Subtype.ext ?_⟩
  change g • x = x
  by_contra hn
  have hh := hm _ (deep_move he hp g hx) (Ne.symm hn)
  exact hh.ne (by simpa only [hg] using (gap_move he g w x).symm)

end Stability.Cuts

namespace Stability.Cuts

def Sparse (D : Set ℕ) := ∀ a ∈ D, ∀ b ∈ D, a < b → 2*a < b

lemma Sparse.add {D : Set ℕ} (h : Sparse D) {b : ℕ} (hb : ∀ a ∈ D, 2*a < b) :
    Sparse (insert b D) := by
  rintro x (rfl | hx) y (rfl | hy) hl
  · exact (lt_irrefl _ hl).elim
  · have := hb _ hy
    omega
  · exact hb _ hx
  · exact h _ hx _ hy hl

lemma Sparse.unique {D : Set ℕ} (h : Sparse D) {a b d : ℕ} (_ha : a ∈ D) (hb : b ∈ D)
    (had : a + d ∈ D) (hbd : b + d ∈ D) (hd : 0 < d) (hlt : a < b) : False := by
  have := h _ hb _ hbd (by omega)
  have := h _ had _ hbd (by omega)
  omega

variable {I X E : Type*} {F : X → Set I} {π : E → X}

def PairMarks (F : X → Set I) (π : E → X) (x : X) (P : Set (X × E)) :=
  ∀ y : X, ∃ i j, (x,i) ∈ P ∧ (x,j) ∈ P ∧ Mid F (π i) x y ∧
    Mid F (π j) x y ∧ gap F (π i) x < gap F (π j) x

lemma Sparse.extend {D : Set ℕ} (h : Sparse D) (hf : D.Finite)
    {x : X} (hx : Deep F π x) (y : X) (R : ℕ) :
    ∃ i, Mid F (π i) x y ∧ R < gap F (π i) x ∧
      (∀ a ∈ D, a < gap F (π i) x) ∧ Sparse (insert (gap F (π i) x) D) := by
  obtain ⟨n,hn⟩ := hf.bddAbove
  obtain ⟨i,hi,hd⟩ := hx y (R + 2*n)
  have ht (a : ℕ) (ha : a ∈ D) : 2*a < gap F (π i) x := by
    have : a ≤ n := hn ha
    omega
  exact ⟨i,hi,by omega,fun a ha => by have := ht a ha; omega,h.add ht⟩

lemma System.pattern (s : System F) {D : Set ℕ} (h : Sparse D) (hf : D.Finite)
    {x : X} (hx : Deep F π x) (R : ℕ) :
    ∃ (L : Set ℕ) (P : Set (X × E)), D ⊆ L ∧ Sparse L ∧ L.Finite ∧ P.Finite ∧
      (∀ p ∈ P, p.1 = x ∧ R < gap F (π p.2) p.1 ∧ gap F (π p.2) p.1 ∈ L) ∧
      PairMarks F π x P := by
  obtain ⟨a,_,ha,_,sa⟩ := h.extend hf hx x R
  obtain ⟨b,hb,hb',_,sb⟩ := sa.extend (hf.insert _) hx (π a) R
  obtain ⟨c,_,hc,hc',sc⟩ := sb.extend ((hf.insert _).insert _) hx x R
  obtain ⟨d,hd,hd',hd'',sd⟩ := sc.extend (((hf.insert _).insert _).insert _) hx (π c) R
  refine ⟨_,{(x,a),(x,b),(x,c),(x,d)},fun _ hu => .inr (.inr (.inr (.inr hu))),
    sd,((((hf.insert _).insert _).insert _).insert _),by simp,?_,?_⟩
  · intro p hp
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [ha,hb',hc,hd']
  intro y
  have hab : ∃ i, (i = a ∨ i = b) ∧ Mid F (π i) x y := by
    rcases s.split hb y with m | m
    · exact ⟨b,.inr rfl,m.symm⟩
    · exact ⟨a,.inl rfl,m.symm⟩
  have hcd : ∃ j, (j = c ∨ j = d) ∧ Mid F (π j) x y := by
    rcases s.split hd y with m | m
    · exact ⟨d,.inr rfl,m.symm⟩
    · exact ⟨c,.inl rfl,m.symm⟩
  obtain ⟨i,hi,mi⟩ := hab
  obtain ⟨j,hj,mj⟩ := hcd
  refine ⟨i,j,?_,?_,mi,mj,?_⟩
  · rcases hi with rfl | rfl <;> simp
  · rcases hj with rfl | rfl <;> simp
  · rcases hj with rfl | rfl
    · apply hc'; rcases hi with rfl | rfl <;> simp
    · apply hd''; rcases hi with rfl | rfl <;> simp

theorem System.patterns (s : System F) (R : ℕ) {B : Set X} (hb : B.Finite)
    (hv : ∀ x ∈ B, Deep F π x) :
    ∃ (L : Set ℕ) (P : Set (X × E)), Sparse L ∧ L.Finite ∧ P.Finite ∧
      (∀ p ∈ P, p.1 ∈ B ∧ R < gap F (π p.2) p.1 ∧ gap F (π p.2) p.1 ∈ L) ∧
      ∀ x ∈ B, PairMarks F π x P := by
  induction B, hb using Set.Finite.induction_on with
  | empty => exact ⟨∅,∅,by simp [Sparse],by simp,by simp,by simp,by simp⟩
  | @insert a B _ _ ih =>
    obtain ⟨D,Q,hD,hf,hq,h₁,h₂⟩ := ih (fun x hx => hv x (.inr hx))
    obtain ⟨L,P,hs,hl,ht,hp,h₃,h₄⟩ := s.pattern hD hf (hv a (.inl rfl)) R
    refine ⟨L,P ∪ Q,hl,ht,hp.union hq,?_,?_⟩
    · rintro p (h | h)
      · exact ⟨.inl (h₃ p h).1,(h₃ p h).2⟩
      · exact ⟨.inr (h₁ p h).1,(h₁ p h).2.1,hs (h₁ p h).2.2⟩
    · rintro x (rfl | hx) y
      · obtain ⟨i,j,hi,hj,hm⟩ := h₄ y
        exact ⟨i,j,.inl hi,.inl hj,hm⟩
      · obtain ⟨i,j,hi,hj,hm⟩ := h₂ x hx y
        exact ⟨i,j,.inr hi,.inr hj,hm⟩

end Stability.Cuts

namespace Stability.Cuts
open scoped Pointwise
variable {H X E I : Type*} [Group H] [MulAction H X] [MulAction H E] [MulAction H I]
  {π : E → X} {F : X → Set I}

def saturate (H : Type*) [Group H] [MulAction H X] [MulAction H E]
    (P : Set (X × E)) (x : X) :=
  {i | ∃ p ∈ P, ∃ g : H, g • p.1 = x ∧ g • p.2 = i}

lemma saturate_move (P : Set (X × E)) (g : H) (x : X) :
    saturate H P (g • x) = g • saturate H P x := by
  ext i
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  constructor
  · rintro ⟨p,hp,k,hk,rfl⟩
    exact ⟨p,hp,g⁻¹*k,by rw [mul_smul,hk,inv_smul_smul],mul_smul _ _ _⟩
  · rintro ⟨p,hp,k,hk,h⟩
    exact ⟨p,hp,g*k,by rw [mul_smul,hk],by rw [mul_smul,h,smul_inv_smul]⟩

lemma PairMarks.move {P : Set (X × E)} {x : X}
    (h : PairMarks F π x P) (he : ∀ (g : H) x, F (g • x) = g • F x)
    (hp : ∀ (g : H) i, π (g • i) = g • π i) (g : H) (y : X) :
    ∃ i j, i ∈ saturate H P (g • x) ∧ j ∈ saturate H P (g • x) ∧
      Mid F (π i) (g • x) y ∧ Mid F (π j) (g • x) y ∧
      gap F (π i) (g • x) < gap F (π j) (g • x) := by
  obtain ⟨z,rfl⟩ := MulAction.surjective g y
  obtain ⟨i,j,hi,hj,h₁,h₂,h₃⟩ := h z
  refine ⟨g • i,g • j,⟨_,hi,g,rfl,rfl⟩,⟨_,hj,g,rfl,rfl⟩,?_⟩
  rw [hp,hp,gap_move he,gap_move he]
  exact ⟨mid_move he g h₁,mid_move he g h₂,h₃⟩

end Stability.Cuts

namespace Stability.Cuts
open scoped Pointwise
open OMA.S_mo_231710

variable {I X E H : Type*} {F : X → Set I} {π : E → X}

lemma System.step (s : System F) {x y : X} (hne : x ≠ y) :
    ∃ z, (graph F).Adj x z ∧ Mid F x z y := by
  by_cases h : (graph F).Adj x y
  · exact ⟨_,h,fun _ hi => hi⟩
  have hb : ¬ ∀ z, Mid F x z y → z = x ∨ z = y := fun k => h ⟨hne,k⟩
  push Not at hb
  obtain ⟨z,hz,hx,hy⟩ := hb
  obtain ⟨u,hu,hm⟩ := s.step (Ne.symm hx)
  exact ⟨u,hu,hz.inner hm⟩
termination_by gap F x y
decreasing_by exact s.lt hz hy

lemma System.cross (s : System F) {x y : X} {n B : ℕ}
    (hb : ∀ x y, (graph F).Adj x y → gap F x y ≤ B) (h : n < gap F x y) :
    ∃ z, Mid F x z y ∧ n < gap F x z ∧ gap F x z ≤ n + B := by
  have hn : x ≠ y := by rintro rfl; simp [gap] at h
  obtain ⟨u,hu,hm⟩ := s.step hn
  by_cases hk : n < gap F x u
  · exact ⟨u,hm,hk,(hb _ _ hu).trans (Nat.le_add_left _ _)⟩
  have hs := s.add hm
  obtain ⟨z,hz,hl,hr⟩ := s.cross (x := u) (y := y) (n := n - gap F x u) hb (by omega)
  have ht := hm.symm.inner hz.symm
  have he : Mid F x u z := by
    intro i hi
    specialize hm i
    specialize hz i
    clear * - hm hz hi
    tauto
  have := s.add he
  exact ⟨z,ht.symm,by omega,by omega⟩
termination_by gap F x y
decreasing_by
  rw [gap_comm F u,gap_comm F x]
  exact s.lt hm.symm hu.ne.symm

variable [Group H] [MulAction H X] [MulAction H I] [MulAction H E]
  (he : ∀ (g : H) x, F (g • x) = g • F x)
  (hp : ∀ (g : H) i, π (g • i) = g • π i)

include he hp in
theorem System.deep_exists (s : System F) (i : E)
    (hc : Covered H {p : X × X | (graph F).Adj p.1 p.2})
    (hu : ∀ n, ∃ g : H, n < gap F (g • π i) (π i)) :
    ∃ x, Deep F π x := by
  by_contra! hn
  let P (x : X) (n : ℕ) := ∃ y, ∀ j, Mid F (π j) x y → gap F (π j) x ≤ n
  have hP (x : X) : ∃ n, P x n := by
    have h := hn x
    unfold Deep at h
    push Not at h
    obtain ⟨y,n,h⟩ := h
    exact ⟨n,y,h⟩
  have hm (x : X) (n m : ℕ) (hl : n ≤ m) (h : P x n) : P x m := by
    obtain ⟨y,hy⟩ := h
    exact ⟨y,fun j hj => (hy j hj).trans hl⟩
  have ht (g : H) (x : X) (n : ℕ) (h : P x n) : P (g • x) n := by
    obtain ⟨y,hy⟩ := h
    refine ⟨g • y,fun j hj => ?_⟩
    obtain ⟨j,rfl⟩ := MulAction.surjective g j
    rw [hp,gap_move he]
    apply hy
    rw [hp] at hj
    simpa using mid_move he g⁻¹ hj
  obtain ⟨n,hn'⟩ := (s.vertices (π i) hc).uniform P hP hm ht
  obtain ⟨B,hB⟩ := hc.bound (fun p => gap F p.1 p.2) (fun g p => gap_move he g p.1 p.2)
  obtain ⟨g,hg⟩ := hu (n + B + n)
  rw [← hp] at hg
  obtain ⟨z,hz,h₁,h₂⟩ := s.cross (x := π (g • i)) (y := π i) (n := n) (B := B)
    (fun x y h => hB (x,y) h) (by omega)
  obtain ⟨y,hy⟩ := hn' z trivial
  rcases s.split hz y with h | h
  · exact h₁.not_ge (hy _ h.symm)
  · have := hy _ h.symm
    rw [s.add hz,gap_comm F z] at hg
    omega

include he hp in
lemma change_bound {A : Set E} (b : X → AlmostEq A)
    (hb : ∀ (g : H) x, (b (g • x)).val = g • (b x).val)
    (hc : Covered H {p : X × X | (graph F).Adj p.1 p.2}) :
    ∃ R, ∀ x y, (graph F).Adj x y → ∀ i ∈ symmDiff (b x).val (b y).val, gap F (π i) x ≤ R := by
  let P (p : X × X) (n : ℕ) := ∀ i ∈ symmDiff (b p.1).val (b p.2).val, gap F (π i) p.1 ≤ n
  have hf (p : X × X) : ∃ n, P p n := by
    obtain ⟨n,hn⟩ := ((diff_finite (b p.1) (b p.2)).image (fun i => gap F (π i) p.1)).bddAbove
    exact ⟨n,fun _ hi => hn (Set.mem_image_of_mem _ hi)⟩
  have ht (g : H) (p : X × X) (n : ℕ) (h : P p n) : P (g • p) n := by
    intro i hi
    obtain ⟨i,rfl⟩ := MulAction.surjective g i
    change gap F (π (g • i)) (g • p.1) ≤ n
    rw [hp,gap_move he]
    apply h
    change g • i ∈ symmDiff (b (g • p.1)).val (b (g • p.2)).val at hi
    simpa only [hb,Set.mem_symmDiff,Set.smul_mem_smul_set_iff] using hi
  obtain ⟨R,hr⟩ := hc.uniform P hf (fun _ _ _ h k i hi => (k i hi).trans h) ht
  exact ⟨R,fun x y h => hr (x,y) h⟩

omit [MulAction H X] [MulAction H I] [MulAction H E] [Group H] in
lemma System.away (s : System F) {x y : X} {A : Set E} {b : X → AlmostEq A} {R : ℕ}
    (hr : ∀ u v, (graph F).Adj u v → ∀ i ∈ symmDiff (b u).val (b v).val, gap F (π i) u ≤ R)
    {i : E} (hm : Mid F (π i) x y) (hd : R < gap F (π i) x) :
    i ∈ (b x).val ↔ i ∈ (b y).val := by
  by_cases h : x = y
  · rw [h]
  obtain ⟨u,hu,hz⟩ := s.step h
  have he : i ∉ symmDiff (b x).val (b u).val := fun hi => hd.not_ge (hr _ _ hu _ hi)
  have hk : Mid F (π i) u y := (hm.symm.inner hz.symm).symm
  have hl : Mid F (π i) x u := by
    intro j hj
    specialize hm j
    specialize hz j
    clear * - hm hz hj
    tauto
  refine Iff.trans ?_ (s.away hr hk (hd.trans (s.lt hl hu.ne)))
  rw [Set.mem_symmDiff] at he
  tauto
termination_by gap F x y
decreasing_by
  rw [gap_comm F u,gap_comm F x]
  exact s.lt hz.symm hu.ne.symm

end Stability.Cuts

/-!
The marker radii form a single sparse set across the finitely many vertex orbits.
Each representative with finite stabilizer orbits on the coordinates contributes
two pairs of marks. The representative lies between the endpoints of each pair.

For any other vertex, one mark from each pair points away from it. If the
modified labels agreed, both marks would occur there with their radii increased
by the same positive distance. Sparsity excludes this. Thus the construction
requires no bound on indices of inclusions between conjugate stabilizers.
-/

namespace Stability.Cuts
open scoped Pointwise
open OMA.S_mo_231710

variable {I X E : Type*} {F : X → Set I} {π : E → X} {A : Set E}
  {G : Subgroup (Equiv.Perm E)} [MulAction G X] [MulAction G I]
  (he : ∀ (g : G) x, F (g • x) = g • F x)
  (hp : ∀ (g : G) i, π (g • i) = g • π i)

include he hp in
theorem System.marks (s : System F) (hc : Covered G (Set.univ : Set X)) (R : ℕ) :
    ∃ (L : Set ℕ) (M : X → Set E), Sparse L ∧
      (∀ x, (M x).Finite) ∧ (∀ (g : G) x, M (g • x) = g • M x) ∧
      (∀ x, ∀ i ∈ M x, R < gap F (π i) x ∧ gap F (π i) x ∈ L) ∧
      (∀ x, Deep F π x → Light G E x → ∀ y, ∃ i j, i ∈ M x ∧ j ∈ M x ∧
        Mid F (π i) x y ∧ Mid F (π j) x y ∧ gap F (π i) x < gap F (π j) x) ∧
      ∀ x, ¬ Light G E x → M x = ∅ := by
  obtain ⟨D,hD,hd⟩ := hc
  let B := {x ∈ D | Deep F π x ∧ Light G E x}
  obtain ⟨L,P,hl,_,hf,hp',hm⟩ :=
    s.patterns (π := π) R (show B.Finite from hD.sep _) (fun _ h => h.2.1)
  refine ⟨L,saturate G P,hl,?_,saturate_move P,?_,?_,?_⟩
  · intro x
    apply (hf.biUnion fun p h => (hp' p h).1.2.2.fiber x p.2).subset
    rintro i ⟨p,h,q⟩
    exact Set.mem_iUnion₂.mpr ⟨p,h,q⟩
  · rintro _ _ ⟨p,h,g,rfl,rfl⟩
    rw [hp,gap_move he]
    exact (hp' p h).2
  · intro x hx ht
    obtain ⟨y,hy,g,rfl⟩ := hd x trivial
    have h₁ : Deep F π y := by simpa using deep_move he hp g⁻¹ hx
    have h₂ : Light G E y := by simpa using ht.move g⁻¹
    exact (hm y ⟨hy,h₁,h₂⟩).move he hp g
  · intro x hx
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨p,h,g,rfl,rfl⟩
    exact hx ((hp' p h).1.2.2.move g)

include he hp in
theorem System.embed (s : System F)
    (hc : Covered G {p : X × X | (graph F).Adj p.1 p.2}) (w : X)
    (b : X → AlmostEq A) (hb : ∀ (g : G) x, (b (g • x)).val = g • (b x).val)
    (hu : ∀ x y, ¬ Light G E x → ¬ Light G E y → b x = b y → x = y) :
    ∃ i : X → AlmostEq A, (∀ (g : G) x, (i (g • x)).val = g • (i x).val) ∧
      ∀ x y, Deep F π x → Deep F π y → i x = i y → x = y := by
  obtain ⟨R,hr⟩ := change_bound he hp b hb hc
  obtain ⟨L,M,hl,hf,hm,h₁,h₂,h₃⟩ := s.marks he hp (s.vertices w hc) R
  have hfin (x : X) : (symmDiff (symmDiff (M x) (b x).val) A).Finite := by
    apply diff_trans _ (b x).2
    rw [symmDiff_symmDiff_cancel_right]
    exact hf x
  let i (x : X) : AlmostEq A := ⟨_,hfin x⟩
  refine ⟨i,?_,?_⟩
  · intro g x
    change symmDiff (M (g • x)) (b (g • x)).val = ⇑g.val '' symmDiff (M x) (b x).val
    rw [hm,hb,Set.image_symmDiff g.val.injective]
    rfl
  have aux (x y : X) (hx : Deep F π x) (hn : x ≠ y) (hi : i x = i y) :
      ¬ Light G E x := by
    intro ht
    have copy (j : E) (hj : j ∈ M x) (hj' : Mid F (π j) x y) :
        gap F (π j) x + gap F x y ∈ L := by
      rw [← s.add hj']
      apply (h₁ y j _).2
      have hag := s.away hr hj' (h₁ x j hj).1
      have hh : symmDiff (M x) (b x).val = symmDiff (M y) (b y).val := congrArg Subtype.val hi
      have hk := Set.ext_iff.mp hh j
      simp only [Set.mem_symmDiff,hag] at hk
      clear * - hk hj
      tauto
    obtain ⟨j,k,hj,hk,mj,mk,hd⟩ := h₂ x hx ht y
    have hpos : 0 < gap F x y := by
      have h := s.lt (x := x) (y := y) (z := x) (fun _ _ => Iff.rfl) hn
      exact Nat.zero_le _ |>.trans_lt h
    exact hl.unique (h₁ x j hj).2 (h₁ x k hk).2 (copy j hj mj) (copy k hk mk) hpos hd
  intro x y hx hy hi
  by_contra hn
  have h := aux x y hx hn hi
  have k := aux y x hy (Ne.symm hn) hi.symm
  apply hn
  apply hu x y h k
  have hh : symmDiff (M x) (b x).val = symmDiff (M y) (b y).val := congrArg Subtype.val hi
  rw [h₃ x h,h₃ y k] at hh
  exact Subtype.ext (symmDiff_right_injective ∅ hh)

include he hp in
theorem System.marked (s : System F)
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (hc : Covered G {p : X × X | (graph F).Adj p.1 p.2})
    (b : X → AlmostEq A) (hb : ∀ (g : G) x, (b (g • x)).val = g • (b x).val)
    (hu : ∀ x y, ¬ Light G E x → ¬ Light G E y → b x = b y → x = y)
    (hd : ∃ x, Deep F π x)
    (hfix : ∀ u : AlmostEq A, ∃ y : X, ∀ g : G, g • u.val = u.val → g • y = y) :
    HasTree G A := by
  let := deepAction he hp
  obtain ⟨i,hi,hj⟩ := s.embed he hp hc hd.choose b hb hu
  let : Nonempty {x // Deep F π x} := ⟨⟨_,hd.choose_spec⟩⟩
  apply transfer ha (s.deep (π := π)).tree _ (fun x => i x.val)
    (fun x y h => Subtype.ext (hj _ _ x.property y.property h)) (fun g x => hi g x.val)
  · intro u
    obtain ⟨y,hy⟩ := hfix u
    obtain ⟨x,hx⟩ := s.deep_fixed he hp hd y
    exact ⟨x,fun g h => hx g (hy g h)⟩
  · exact fun g _ _ => graph_smul (MulAction.toPerm g) g (fun x => he g x.val)

end Stability.Cuts

namespace Stability.Cuts
open scoped Pointwise
open OMA.S_mo_231710

variable {E X I : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E}
    [MulAction G X] [MulAction G I] {F : X → Set I}

omit [MulAction G I] in
lemma fixed_projection (hm : ∀ i, (changes (pointGroup G i) A).Finite)
    (hf : ∀ u : AlmostEq A, ∃ y : X, ∀ g : G, g • u.val = u.val → g • y = y) :
    ∃ π : E → X, ∀ (g : G) i, π (g • i) = g • π i := by
  apply choose_equivariant
  intro i
  obtain ⟨u,hu⟩ := fixed_of_finite_changes (hm i)
  obtain ⟨x,hx⟩ := hf u
  exact ⟨x,fun g hg => hx g (hu g.val ⟨g.property,hg⟩)⟩

omit [MulAction G I] in
lemma heavy_unique
    (hs : ∀ x y : X, x ≠ y → ∀ t : E,
      {z | ∃ g : G, g • x = x ∧ g • y = y ∧ g • t = z}.Finite)
    (hf : ∀ u : AlmostEq A, ∃ y : X, ∀ g : G, g • u.val = u.val → g • y = y)
    (b : X → AlmostEq A) (hb : ∀ (g : G) x, (b (g • x)).val = g • (b x).val) :
    ∀ x y, ¬ Light G E x → ¬ Light G E y → b x = b y → x = y := by
  intro x y hx hy he
  obtain ⟨z,hz⟩ := hf (b x)
  have aux (w : X) (hw : ¬ Light G E w) (h : b x = b w) : w = z := by
    by_contra hn
    apply hw
    intro t
    apply (hs w z hn t).subset
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨g,hg,hz g (by rw [h,← hb,hg]),rfl⟩
  exact (aux x hx rfl).trans (aux y hy he).symm

theorem System.to_tree (s : System F) (i : E)
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (hm : ∀ j, (changes (pointGroup G j) A).Finite)
    (he : ∀ (g : G) x, F (g • x) = g • F x)
    (ho : Covered G (Set.univ : Set I))
    (hcomp : ∀ x y, (graph F).Adj x y → F x ⊆ F y ∨ F y ⊆ F x)
    (hs : ∀ x y : X, x ≠ y → ∀ t : E,
      {z | ∃ g : G, g • x = x ∧ g • y = y ∧ g • t = z}.Finite)
    (hf : ∀ u : AlmostEq A, ∃ y : X, ∀ g : G, g • u.val = u.val → g • y = y)
    (b : X → AlmostEq A) (hb : ∀ (g : G) x, (b (g • x)).val = g • (b x).val) :
    HasTree G A := by
  obtain ⟨π,hp⟩ := fixed_projection hm hf
  have hc := s.cover he ho
  by_cases h : ∃ n, ∀ g : G, gap F (g • π i) (π i) ≤ n
  · have sub (g : G) (x y : X) (hxy : F x ⊆ F y) : F (g • x) ⊆ F (g • y) := by
      rw [he,he]
      exact Set.image_mono hxy
    obtain ⟨x,hx⟩ := s.fixed hcomp (gap_move he) sub (π i) h
    apply star_of_fixed (b x)
    intro g hg
    exact (hb ⟨g,hg⟩ x).symm.trans (congrArg (fun y => (b y).val) (hx ⟨g,hg⟩))
  push Not at h
  exact s.marked he hp ha hc b hb (heavy_unique hs hf b hb)
    (s.deep_exists he hp i hc h) hf

variable [TopologicalSpace E] [DiscreteTopology E]
    (hc : ∀ i : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p i = i})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)

include hc ha in
theorem generated_tree (e : E) {S : Set G} (hs : S.Finite)
    (hg : Subgroup.closure ({g : G | g • e = e} ∪ S) = ⊤) :
    HasTree G A := by
  obtain ⟨N,c,act,_,_,he,_,hf⟩ := generated_core hc ha e hs hg
  let := c.action
  obtain ⟨hsub,hm⟩ := point_conditions hc ha
  have small : Small G E := by
    intro i j t
    apply (finite_transporter_eval hsub i j t).subset
    rintro _ ⟨g,h,rfl⟩
    exact ⟨g.val,g.property,h,rfl⟩
  obtain ⟨D,hD,hcov⟩ := generated_seen hc ha e hs hg
  have hd (x y : Space G A e) := diff_finite (A := A) ⟨_,row_finite ha x⟩ ⟨_,row_finite ha y⟩
  let v := origin G A e
  obtain ⟨b,hb⟩ := c.reverse_map col_move small hd hD hcov v
  have s := hull_system (profiles N v) c.nest
  apply s.to_tree e ha hm he c.cover (comparable (c.real v hd)) _ hf b
    (fun g x => hb g x _ (he g x))
  intro x y h t
  apply (c.pair_small col_move small hd he x y h t).subset
  rintro _ ⟨g,hx,hy,rfl⟩
  exact ⟨g,.inl ⟨hx,hy⟩,rfl⟩

include hc ha in
theorem generated_stability (e : E) {S : Set G} (hs : S.Finite)
    (hg : Subgroup.closure ({g : G | g • e = e} ∪ S) = ⊤) :
    ∃ T : SimpleGraph (AlmostEq A), T.IsTree ∧ Invariant G T ∧
      ∀ u v : AlmostEq A, T.Adj u v → IsCompactPerm (edgeStab G u v) :=
  finish hc (generated_tree hc ha e hs hg)

end Stability.Cuts

namespace Stability
open OMA.S_mo_231710
universe u

def Ungenerated : Prop :=
  ∀ (E : Type u) [TopologicalSpace E] [DiscreteTopology E] (G : Subgroup (Equiv.Perm E)),
    IsClosedPerm G → ∀ A : Set E,
    (∀ e : E, IsCompactPerm {g : Equiv.Perm E | g ∈ G ∧ g e = e}) →
    (∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite) →
    Nonempty E → (∀ e, ¬ LocalFixed G A e) →
    (∀ w : AlmostEq A, ¬ Cuts.Nested (Cuts.orbit G w.val)) →
    (∀ e : E, ∀ S : Set G, S.Finite →
      Subgroup.closure ({g : G | g • e = e} ∪ S) ≠ ⊤) → HasTree G A

theorem ungenerated_iff : CrossingRemaining.{u} ↔ Ungenerated.{u} := by
  constructor
  · exact fun h E _ _ G hG A hc ha he hl hn _ => h E G hG A hc ha he hl hn
  intro h E _ _ G hG A hc ha he hl hn
  by_cases hg : ∃ e : E, ∃ S : Set G, S.Finite ∧
      Subgroup.closure ({g : G | g • e = e} ∪ S) = ⊤
  · obtain ⟨e,S,hs,hg⟩ := hg
    exact Cuts.generated_tree hc ha e hs hg
  exact h E G hG A hc ha he hl hn (fun e S hs h => hg ⟨e,S,hs,h⟩)

end Stability

namespace Stability.Cuts

variable {G E : Type*} [Group G] [MulAction G E]

def slots (r : E → E) (H : Subgroup G) (D : Set E) : Set (G ⧸ H) :=
  {z | ∃ x ∈ D, ∃ g : G, g • x = r x ∧ (g : G ⧸ H) = z}

lemma finite_cosets (hs : Small G E) {H : Subgroup G} {e : E}
    (hh : ∀ g : G, g • e = e → g ∈ H) (i j : E) :
    {z : G ⧸ H | ∃ g : G, g • i = j ∧ (g : G ⧸ H) = z}.Finite := by
  let T := {g : G | g • i = j}
  let f (g : G) := g • e
  have hf : (f '' T).Finite := by
    apply (hs i j e).subset
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨g,hg,rfl⟩
  obtain ⟨D,_,hd,he⟩ := hf.exists_subset_finite_image_eq (s := T) (f := f) (Set.Subset.refl _)
  apply (hd.image (fun g : G => (g : G ⧸ H))).subset
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨k,hk,h⟩ := (show f g ∈ f '' D by rw [he]; exact ⟨g,hg,rfl⟩)
  refine ⟨k,hk,QuotientGroup.eq.mpr (hh _ ?_)⟩
  change k • e = g • e at h
  rw [mul_smul,← h,inv_smul_smul]

lemma finite_slots (hs : Small G E) {H : Subgroup G} {e : E}
    (hh : ∀ g : G, g • e = e → g ∈ H) {D : Set E}
    (hc : ∃ B : Set E, B.Finite ∧ ∀ x ∈ D, ∃ i ∈ B, ∃ g ∈ H, g • i = x)
    {r : E → E} (hr : ∀ (g : G) x, r (g • x) = r x) : (slots r H D).Finite := by
  obtain ⟨B,hB,hb⟩ := hc
  apply (hB.biUnion fun i _ => finite_cosets hs hh i (r i)).subset
  rintro _ ⟨x,hx,g,hg,rfl⟩
  obtain ⟨i,hi,k,hk,rfl⟩ := hb x hx
  exact Set.mem_iUnion₂.mpr ⟨i,hi,g*k,by rw [mul_smul,hg,hr],
    (QuotientGroup.eq.mpr (show g⁻¹ * (g*k) ∈ H by simpa using hk)).symm⟩

lemma slots_subset {H K : Subgroup G} (h : H ≤ K) {D B : Set E}
    (hd : ∀ x ∈ B, ∃ i ∈ D, ∃ g ∈ K, g • i = x)
    {r : E → E} (hr : ∀ (g : G) x, r (g • x) = r x) :
    slots r K B ⊆ Subgroup.quotientMapOfLE h '' slots r H D := by
  rintro _ ⟨x,hx,g,hg,rfl⟩
  obtain ⟨i,hi,k,hk,rfl⟩ := hd x hx
  refine ⟨((g*k : G) : G ⧸ H),⟨i,hi,g*k,by rw [mul_smul,hg,hr],rfl⟩,?_⟩
  exact (QuotientGroup.eq.mpr (show g⁻¹ * (g*k) ∈ K by simpa using hk)).symm

theorem slot_separation {H K : Subgroup G} (h : H ≤ K) {D B : Set E}
    (hd : ∀ x ∈ B, ∃ i ∈ D, ∃ g ∈ K, g • i = x)
    {r : E → E} (hr : ∀ (g : G) x, r (g • x) = r x)
    (ht : ∀ x, ∃ g : G, g • x = r x)
    (hf : (slots r H D).Finite) (hm : (slots r H D).ncard ≤ (slots r K B).ncard) :
    ∀ k ∈ K, ∀ i ∈ D, k • i ∈ D → k ∈ H := by
  have hs := slots_subset h hd hr
  have eq := (Set.ncard_image_le (f := Subgroup.quotientMapOfLE h) (s := slots r H D)
    hf).antisymm (hm.trans (Set.ncard_le_ncard hs (hf.image _)))
  have hi := Set.injOn_of_ncard_image_eq eq hf
  intro k hk i hi' hki
  obtain ⟨g,hg⟩ := ht (k • i)
  have h₁ : (g : G ⧸ H) ∈ slots r H D := ⟨_,hki,g,hg,rfl⟩
  have h₂ : ((g*k : G) : G ⧸ H) ∈ slots r H D :=
    ⟨i,hi',g*k,by rw [mul_smul,hg,hr],rfl⟩
  have h₃ : (g : G ⧸ K) = ((g*k : G) : G ⧸ K) :=
    QuotientGroup.eq.mpr (by simpa using hk)
  simpa using (QuotientGroup.eq.mp (hi h₁ h₂ h₃))

theorem minimal_cover (hs : Small G E) (e : E) (C : Set (Subgroup G)) (hc : C.Nonempty)
    (hh : ∀ H ∈ C, ∀ g : G, g • e = e → g ∈ H)
    (D : Subgroup G → Set E)
    (hd : ∀ H ∈ C, ∃ B : Set E, B.Finite ∧ ∀ x ∈ D H, ∃ i ∈ B, ∃ g ∈ H, g • i = x) :
    ∃ H ∈ C, ∀ K ∈ C, H ≤ K →
      (∀ x ∈ D K, ∃ i ∈ D H, ∃ g ∈ K, g • i = x) →
      ∀ k ∈ K, ∀ i ∈ D H, k • i ∈ D H → k ∈ H := by
  classical
  let s := MulAction.orbitRel G E
  let r (x : E) := (Quotient.mk s x).out
  have hr (g : G) (x : E) : r (g • x) = r x :=
    congrArg Quotient.out (show Quotient.mk s (g • x) = Quotient.mk s x from
      Quotient.sound ⟨g,rfl⟩)
  have ht (x : E) : ∃ g : G, g • x = r x :=
    Quotient.exact (Quotient.out_eq (Quotient.mk s x))
  let cost (H : Subgroup G) := (slots r H (D H)).ncard
  have hex : ∃ n, ∃ H ∈ C, cost H = n := ⟨_,_,hc.choose_spec,rfl⟩
  obtain ⟨H,hH,h⟩ := Nat.find_spec hex
  exact ⟨H,hH,fun K hK hle hcov => slot_separation hle hcov hr ht
    (finite_slots hs (hh H hH) (hd H hH) hr)
    (h.trans_le (Nat.find_min' hex ⟨K,hK,rfl⟩))⟩

end Stability.Cuts

namespace Stability.Cuts
open scoped Pointwise
variable {G E : Type*} [Group G] [MulAction G E]

def active (H : Subgroup G) (A : Set E) :=
  {i | ∃ g ∈ H, ¬ (i ∈ A ↔ g • i ∈ A)}

lemma active_span (A : Set E) (B : Subgroup G) {S : Set G}
    {H : Subgroup G} (hh : H = Subgroup.closure ((B : Set G) ∪ S)) :
    ∀ x ∈ active H A, ∃ i ∈ active B A ∪ ⋃ g ∈ S, symmDiff (g • A) A, ∃ g ∈ H, g • i = x := by
  let D := active B A ∪ ⋃ g ∈ S, symmDiff (g • A) A
  intro x hx
  by_contra hn
  have avoid (g : H) : g.val • x ∉ D := fun h =>
    hn ⟨_,h,g.val⁻¹,H.inv_mem g.property,inv_smul_smul _ _⟩
  have step (p : G) (hp : p ∈ H) : ∀ g : H, g.val • x ∈ A ↔ p • g.val • x ∈ A := by
    rw [hh] at hp
    induction hp using Subgroup.closure_induction with
    | mem p hp =>
      intro g
      by_contra h
      have hp' : p ∈ H := hh.symm.le (Subgroup.subset_closure hp)
      rcases hp with hpe | hps
      · exact avoid g (.inl ⟨p,hpe,h⟩)
      · apply avoid (⟨p,hp'⟩ * g)
        right
        refine Set.mem_iUnion₂.mpr ⟨p,hps,?_⟩
        change (p * g.val) • x ∈ symmDiff (p • A) A
        rw [mul_smul,Set.mem_symmDiff,Set.smul_mem_smul_set_iff]
        clear * - h
        tauto
    | one => intro g; rw [one_smul]
    | mul p q _ hq ip iq =>
      have hq' : q ∈ H := hh.symm.le hq
      intro g
      rw [mul_smul]
      exact (iq g).trans (by simpa only [Subgroup.coe_mul,mul_smul] using ip (⟨q,hq'⟩ * g))
    | inv p hp ip =>
      have hp' : p ∈ H := hh.symm.le hp
      intro g
      simpa only [Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,smul_inv_smul] using
        (ip ((⟨p,hp'⟩ : H)⁻¹ * g)).symm
  obtain ⟨p,hp,hn'⟩ := hx
  exact hn' (by simpa using step p hp 1)

lemma active_covered (A : Set E) (e : E)
    (hm : (active (MulAction.stabilizer G e) A).Finite)
    (ha : ∀ g : G, (symmDiff (g • A) A).Finite)
    {S : Set G} (hs : S.Finite)
    {H : Subgroup G} (hh : H = Subgroup.closure ({g : G | g • e = e} ∪ S)) :
    ∃ B : Set E, B.Finite ∧ ∀ x ∈ active H A, ∃ i ∈ B, ∃ g ∈ H, g • i = x := by
  let D := active (MulAction.stabilizer G e) A ∪ ⋃ g ∈ S, symmDiff (g • A) A
  have hD : D.Finite := hm.union (hs.biUnion fun g _ => ha g)
  exact ⟨D,hD,active_span A (MulAction.stabilizer G e) hh⟩

end Stability.Cuts

namespace Stability.Cuts
open scoped Pointwise
variable {G E : Type*} [Group G] [MulAction G E]

def stage (e : E) (S : Set G) := Subgroup.closure ({g : G | g • e = e} ∪ S)

theorem cofinal_separation (A : Set E) (e : E) (hs : Small G E)
    (hm : (active (MulAction.stabilizer G e) A).Finite)
    (ha : ∀ g : G, (symmDiff (g • A) A).Finite)
    {T : Set G} (ht : T.Finite) :
    ∃ S : Set G, S.Finite ∧ T ⊆ S ∧
      ∀ U : Set G, U.Finite → stage e S ≤ stage e U →
      (∀ x ∈ active (stage e U) A, ∃ i ∈ active (stage e S) A,
        ∃ g ∈ stage e U, g • i = x) →
      ∀ k ∈ stage e U, ∀ i ∈ active (stage e S) A, k • i ∈ active (stage e S) A →
        k ∈ stage e S := by
  let C := {H : Subgroup G | ∃ S : Set G, S.Finite ∧ stage e T ≤ H ∧ H = stage e S}
  have hc : C.Nonempty := ⟨_,T,ht,le_rfl,rfl⟩
  have hH : ∀ H ∈ C, ∀ g : G, g • e = e → g ∈ H := by
    rintro _ ⟨S,_,_,rfl⟩ g hg
    exact Subgroup.subset_closure (.inl hg)
  obtain ⟨H,⟨S,hS,hT,he⟩,h⟩ := minimal_cover hs e C hc hH (fun H => active H A)
    (by rintro _ ⟨S,hS,_,rfl⟩; exact active_covered A e hm ha hS rfl)
  have hEq : H = stage e (T ∪ S) := by
    apply le_antisymm
    · rw [he]
      exact Subgroup.closure_mono (Set.union_subset_union_right _ Set.subset_union_right)
    apply (Subgroup.closure_le H).mpr
    rintro g (hg | hg | hg)
    · exact hH H ⟨S,hS,hT,he⟩ g hg
    · exact hT (Subgroup.subset_closure (.inr hg))
    · rw [he]; exact Subgroup.subset_closure (.inr hg)
  refine ⟨T ∪ S,ht.union hS,Set.subset_union_left,?_⟩
  rw [← hEq]
  exact fun U hU hle => h _ ⟨U,hU,hT.trans hle,rfl⟩ hle

end Stability.Cuts

namespace Stability.Cuts
open scoped Pointwise
open SimpleGraph OMA.S_mo_231710

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E}

def supported (A : Set E) (H : Subgroup G) : Set (AlmostEq A) :=
  {x | symmDiff x.val A ⊆ active H A}

structure Segment (A : Set E) (H : Subgroup G) (T : SimpleGraph (AlmostEq A)) : Prop where
  forest : T.IsAcyclic
  ends : ∀ x y, T.Adj x y → x ∈ supported A H
  paths : ∀ x y, x ∈ supported A H → y ∈ supported A H → T.Reachable x y
  move : ∀ g ∈ H, ∀ x y u v : AlmostEq A, u.val = g • x.val → v.val = g • y.val →
    T.Adj x y → T.Adj u v

lemma supported_mono {H K : Subgroup G} (h : H ≤ K) :
    supported A H ⊆ supported A K := by
  rintro _ hx i hi
  obtain ⟨g,hg,hm⟩ := hx hi
  exact ⟨g,h hg,hm⟩

theorem Segment.limit {H : ℕ → Subgroup G} (hm : Monotone H)
    {K : Subgroup G} (hs : ∀ n, H n ≤ K) (hu : ∀ g ∈ K, ∃ n, g ∈ H n)
    {T : ℕ → SimpleGraph (AlmostEq A)} (ht : Monotone T)
    (h : ∀ n, Segment A (H n) (T n)) : Segment A K (⨆ n, T n) := by
  have hw (x : AlmostEq A) (hx : x ∈ supported A K) : ∃ n, x ∈ supported A (H n) := by
    apply stage_bound x.property (P := fun n i => i ∈ active (H n) A)
    · rintro m n hmn i ⟨g,hg,hg'⟩
      exact ⟨g,hm hmn hg,hg'⟩
    · intro i hi
      obtain ⟨g,hg,hg'⟩ := hx hi
      obtain ⟨n,hn⟩ := hu g hg
      exact ⟨n,g,hn,hg'⟩
  constructor
  · apply isAcyclic_sSup_of_isAcyclic_directedOn (Set.range T)
    · rintro _ ⟨n,rfl⟩
      exact (h n).forest
    · rintro _ ⟨m,rfl⟩ _ ⟨n,rfl⟩
      exact ⟨_,⟨max m n,rfl⟩,ht (le_max_left _ _),ht (le_max_right _ _)⟩
  · intro x y hxy
    obtain ⟨n,hn⟩ := iSup_adj.mp hxy
    exact supported_mono (hs n) ((h n).ends x y hn)
  · intro x y hx hy
    obtain ⟨m,hm'⟩ := hw x hx
    obtain ⟨n,hn⟩ := hw y hy
    exact ((h (max m n)).paths x y (supported_mono (hm (le_max_left _ _)) hm')
      (supported_mono (hm (le_max_right _ _)) hn)).mono (le_iSup T _)
  · intro g hg x y u v hx hy hxy
    obtain ⟨m,hm'⟩ := hu g hg
    obtain ⟨n,hn⟩ := iSup_adj.mp hxy
    exact iSup_adj.mpr ⟨max m n,(h _).move g (hm (le_max_left _ _) hm') x y u v hx hy
      (ht (le_max_right _ _) hn)⟩

def restrictTo (A : Set E) (D B : Set E) := (D ∩ B) ∪ (A \ D)

lemma restrict_sub (A D B : Set E) :
    symmDiff (restrictTo A D B) A ⊆ symmDiff B A ∩ D := by
  intro i
  simp only [restrictTo,Set.mem_symmDiff,Set.mem_union,Set.mem_inter_iff,Set.mem_sdiff]
  tauto

lemma restrict_eq {D B : Set E} (h : symmDiff B A ⊆ D) : restrictTo A D B = B := by
  ext i
  specialize h (a := i)
  simp only [restrictTo,Set.mem_symmDiff,Set.mem_union,Set.mem_inter_iff,Set.mem_sdiff] at *
  tauto

lemma restrict_move (A B : Set E) (g : G) :
    let D := active (⊤ : Subgroup G) A
    restrictTo A D (g • B) = g • restrictTo A D B := by
  intro D
  ext i
  obtain ⟨i,rfl⟩ := MulAction.surjective g i
  have hin (p : G) (j : E) (h : j ∉ D) : j ∈ A ↔ p • j ∈ A :=
    Classical.byContradiction fun hh => h ⟨p,trivial,hh⟩
  have step (p : G) (j : E) (h : j ∉ D) : p • j ∉ D := by
    rintro ⟨q,_,hq⟩
    exact hq ((hin p j h).symm.trans (by rw [← mul_smul]; exact hin _ _ h))
  have hd : g • i ∉ D ↔ i ∉ D :=
    ⟨fun h => by simpa using step g⁻¹ _ h,step g i⟩
  rw [Set.smul_mem_smul_set_iff]
  simp only [restrictTo,Set.mem_union,Set.mem_inter_iff,Set.mem_sdiff,Set.smul_mem_smul_set_iff]
  specialize hin g i
  clear * - hd hin
  tauto

theorem Segment.finish (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    {T : SimpleGraph (AlmostEq A)} (h : Segment A (⊤ : Subgroup G) T) : HasTree G A := by
  let D := active (⊤ : Subgroup G) A
  let W := supported A (⊤ : Subgroup G)
  let := vertexAction ha
  let p (x : AlmostEq A) : W :=
    ⟨⟨_,x.property.subset ((restrict_sub A D x.val).trans Set.inter_subset_left)⟩,
      (restrict_sub A D x.val).trans Set.inter_subset_right⟩
  have hid (x : W) : p x.val = x := Subtype.ext (Subtype.ext (restrict_eq x.property))
  have he (g : G) (x : AlmostEq A) : (p (g • x)).val = g • (p x).val :=
    Subtype.ext (restrict_move A x.val g)
  let act : MulAction G W := {
    smul := fun g x => p (g • x.val)
    one_smul := fun x => by
      change p ((1 : G) • x.val) = x
      rw [one_smul,hid]
    mul_smul := fun g k x => by
      change p ((g * k) • x.val) = p (g • (p (k • x.val)).val)
      rw [he,hid,mul_smul]
  }
  have hm (g : G) (x : W) : (g • x).val = g • x.val := by
    change (p (g • x.val)).val = _
    rw [he,hid]
  have ht : (T.induce W).IsTree := by
    have : Nonempty W := ⟨p ⟨A,by simp⟩⟩
    refine ⟨⟨fun x y => ?_⟩,h.forest.induce W⟩
    let f : T →g T.induce W := {
      toFun := p
      map_rel' := by
        intro x y hxy
        have hx := congrArg Subtype.val (hid ⟨x,h.ends _ _ hxy⟩)
        have hy := congrArg Subtype.val (hid ⟨y,h.ends _ _ hxy.symm⟩)
        change T.Adj (p x).val (p y).val
        exact hx.symm ▸ hy.symm ▸ hxy
    }
    have hh : (T.induce W).Reachable (p x.val) (p y.val) :=
      (h.paths _ _ x.property y.property).map f
    rwa [hid,hid] at hh
  apply transfer ha ht _ Subtype.val Subtype.val_injective (fun g x => congrArg Subtype.val (hm g x))
  · intro x
    refine ⟨p x,fun g hg => ?_⟩
    apply Subtype.ext
    rw [hm,← he,show g • x = x from Subtype.ext hg]
  · intro g x y hxy
    exact h.move g trivial _ _ _ _ (congrArg Subtype.val (hm g x))
      (congrArg Subtype.val (hm g y)) hxy

end Stability.Cuts

namespace Stability.Cuts
open scoped Pointwise
open SimpleGraph OMA.S_mo_231710

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E} {e : E}

def Separated (A : Set E) (e : E) (S : Set G) :=
  ∀ U : Set G, U.Finite → stage e S ≤ stage e U →
    (∀ x ∈ active (stage e U) A, ∃ i ∈ active (stage e S) A,
      ∃ g ∈ stage e U, g • i = x) →
    ∀ k ∈ stage e U, ∀ i ∈ active (stage e S) A, k • i ∈ active (stage e S) A →
      k ∈ stage e S

def Extends (G : Subgroup (Equiv.Perm E)) (A : Set E) (e : E) :=
  ∀ S U : Set G, S.Finite → U.Finite → S ⊆ U → Separated A e S → Separated A e U →
    ∀ T, Segment A (stage e S) T → ∃ T', T ≤ T' ∧ Segment A (stage e U) T'

lemma initial (hm : active (MulAction.stabilizer G e) A = ∅) :
    Separated A e (∅ : Set G) ∧ Segment A (stage e (∅ : Set G)) ⊥ := by
  have hs : stage e (∅ : Set G) ≤ MulAction.stabilizer G e := by
    apply (Subgroup.closure_le _).mpr
    rintro _ (h | h)
    · exact h
    · exact h.elim
  have he : active (stage e (∅ : Set G)) A = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro i ⟨g,hg,hi⟩
    exact Set.notMem_empty i (hm.subset ⟨g,hs hg,hi⟩)
  have hu (x : AlmostEq A) (hx : x ∈ supported A (stage e (∅ : Set G))) : x.val = A := by
    by_contra hn
    obtain ⟨i,hi⟩ := Set.symmDiff_nonempty.mpr hn
    exact Set.notMem_empty i (he.subset (hx hi))
  refine ⟨fun _ _ _ _ _ _ i hi => (Set.notMem_empty i (he.subset hi)).elim,
    isAcyclic_bot,fun _ _ h => h.elim,?_,fun _ _ _ _ _ _ _ _ h => h.elim⟩
  intro x y hx hy
  rw [show x = y from Subtype.ext ((hu x hx).trans (hu y hy).symm)]

theorem gluing (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (hs : Small G E) (hm : active (MulAction.stabilizer G e) A = ∅)
    (ho : (Set.range fun g : G => g • e).Countable)
    (he : Extends G A e) : HasTree G A := by
  obtain ⟨f,hf⟩ := ho.exists_eq_range (Set.range_nonempty _)
  have hex (n : ℕ) : ∃ g : G, g • e = f n := by
    change f n ∈ Set.range (fun g : G => g • e)
    rw [hf]
    exact ⟨n,rfl⟩
  choose p hp using hex
  let C := {z : Set G × SimpleGraph (AlmostEq A) //
    z.1.Finite ∧ Separated A e z.1 ∧ Segment A (stage e z.1) z.2}
  have step (n : ℕ) (c : C) :
      ∃ d : C, c.val.1 ⊆ d.val.1 ∧ c.val.2 ≤ d.val.2 ∧ p n ∈ d.val.1 := by
    obtain ⟨S,hS,hsub,hsep⟩ := cofinal_separation A e hs (by rw [hm]; exact Set.finite_empty)
      (fun g => ha g.val g.property) (c.property.1.insert (p n))
    have h : c.val.1 ⊆ S := Set.Subset.trans (Set.subset_insert _ _) hsub
    obtain ⟨T,ht,hT⟩ := he _ _ c.property.1 hS h c.property.2.1 hsep _ c.property.2.2
    exact ⟨⟨(S,T),hS,hsep,hT⟩,h,ht,hsub (.inl rfl)⟩
  choose a ha' using step
  let d : ℕ → C := Nat.rec ⟨(∅,⊥),Set.finite_empty,initial hm⟩ a
  let H (n : ℕ) := stage e (d n).val.1
  let T (n : ℕ) := (d n).val.2
  have hH : Monotone H := monotone_nat_of_le_succ fun n =>
    Subgroup.closure_mono (Set.union_subset_union_right _ (ha' n (d n)).1)
  have hT : Monotone T := monotone_nat_of_le_succ fun n => (ha' n (d n)).2.1
  have hcov (g : G) (_ : g ∈ (⊤ : Subgroup G)) : ∃ n, g ∈ H n := by
    obtain ⟨n,hn⟩ := Set.mem_range.mp (hf.subset (Set.mem_range_self g))
    have h₁ : p n ∈ H (n+1) := Subgroup.subset_closure (.inr (ha' n (d n)).2.2)
    have h₂ : (p n)⁻¹ * g ∈ H (n+1) := by
      apply Subgroup.subset_closure
      left
      change ((p n)⁻¹ * g) • e = e
      rw [mul_smul,← hn,← hp,inv_smul_smul]
    exact ⟨n+1,by simpa using (H (n+1)).mul_mem h₁ h₂⟩
  exact Segment.finish ha (Segment.limit hH (fun _ => le_top) hcov hT
    (fun n => (d n).property.2.2))

lemma rebase (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite) (w : AlmostEq A)
    (ht : HasTree G w.val) : HasTree G A := by
  have hw (g : Equiv.Perm E) (hg : g ∈ G) :=
    diff_finite (A := A) ⟨_,image_finite ha g hg w⟩ w
  let := vertexAction hw
  obtain ⟨T,hT,hi⟩ := ht
  apply transfer ha hT (fun g x y => hi _ g.property x y _ _ rfl rfl)
    (fun u => ⟨u.val,diff_trans u.property w.property⟩)
    (fun _ _ h => Subtype.ext (congrArg (fun z : AlmostEq A => z.val) h)) (fun _ _ => rfl)
  exact fun x => ⟨⟨_,diff_finite x w⟩,fun _ h => Subtype.ext h⟩

theorem countable_reduction [TopologicalSpace E] [DiscreteTopology E]
    (hc : ∀ i : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p i = i})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (ho : (Set.range fun g : G => g • e).Countable)
    (he : ∀ w : AlmostEq A, active (MulAction.stabilizer G e) w.val = ∅ →
      Extends G w.val e) : HasTree G A := by
  obtain ⟨hf,hm⟩ := point_conditions hc ha
  obtain ⟨w,hw⟩ := fixed_of_finite_changes (hm e)
  have hs : Small G E := by
    intro i j t
    apply (finite_transporter_eval hf i j t).subset
    rintro _ ⟨g,h,rfl⟩
    exact ⟨g.val,g.property,h,rfl⟩
  have h : active (MulAction.stabilizer G e) w.val = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro i ⟨g,hg,hn⟩
    exact hn ((mem_carries _ _ _).mpr (hw _ ⟨g.property,hg⟩) i)
  exact rebase ha w (gluing (fun g hg => diff_finite (A := A)
    ⟨_,image_finite ha g hg w⟩ w) hs h ho (he w h))

theorem incompatible_stages [TopologicalSpace E] [DiscreteTopology E]
    (hc : ∀ i : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p i = i})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (ho : (Set.range fun g : G => g • e).Countable) (hn : ¬ HasTree G A) :
    ∃ w : AlmostEq A, active (MulAction.stabilizer G e) w.val = ∅ ∧
      ∃ S U : Set G, S.Finite ∧ U.Finite ∧ S ⊆ U ∧ Separated w.val e S ∧
        Separated w.val e U ∧ ∃ T, Segment w.val (stage e S) T ∧
          ∀ T', T ≤ T' → ¬ Segment w.val (stage e U) T' := by
  have h := mt (countable_reduction hc ha ho) hn
  unfold Extends at h
  push Not at h
  exact h

end Stability.Cuts

/-!
For a subgroup B with isolated active set, choose one representative per orbit
in the ambient group, inside the old active set whenever possible.
For H generated by B and finitely many more elements, transporters from old
coordinates to their representatives contribute at most one coset of H.
The remaining coordinates add only finitely many cosets by finite suborbits.
Enlarging H to contain representatives of all those cosets absorbs every
transporter between two active coordinates of H.
-/

namespace Stability.Cuts
open scoped Pointwise

variable {G E : Type*} [Group G] [MulAction G E] {B H K : Subgroup G} {A : Set E}

def Isolated (A : Set E) (H : Subgroup G) :=
  ∀ g : G, ∀ i ∈ active H A, g • i ∈ active H A → g ∈ H

def Over (B H : Subgroup G) :=
  ∃ S : Set G, S.Finite ∧ H = Subgroup.closure ((B : Set G) ∪ S)

lemma Over.le (h : Over B H) : B ≤ H := by
  obtain ⟨_,_,rfl⟩ := h
  exact fun _ hg => Subgroup.subset_closure (.inl hg)

lemma Over.self (B : Subgroup G) : Over B B :=
  ⟨∅,Set.finite_empty,by simp⟩

def GoodOver (A : Set E) (B H : Subgroup G) :=
  Over B H ∧ ∀ K : Subgroup G, Over B K → H ≤ K →
    (∀ x ∈ active K A, ∃ i ∈ active H A, ∃ g ∈ K, g • i = x) →
    ∀ k ∈ K, ∀ i ∈ active H A, k • i ∈ active H A → k ∈ H

lemma Isolated.good (h : Isolated A B) : GoodOver A B B :=
  ⟨Over.self _,fun _ _ _ _ k _ => h k⟩

structure Selector (G : Type*) [Group G] [MulAction G E] (D : Set E) (r : E → E) : Prop where
  constant : ∀ (g : G) x, r (g • x) = r x
  reaches : ∀ x, ∃ g : G, g • x = r x
  old : ∀ x ∈ D, r x ∈ D

lemma selector_exists (G : Type*) [Group G] [MulAction G E] (D : Set E) :
    ∃ r, Selector G D r := by
  classical
  let s := MulAction.orbitRel G E
  have ex (z : Quotient s) :
      ∃ y, Quotient.mk s y = z ∧ ((∃ x ∈ D, Quotient.mk s x = z) → y ∈ D) := by
    by_cases h : ∃ x ∈ D, Quotient.mk s x = z
    · obtain ⟨x,hx,he⟩ := h
      exact ⟨x,he,fun _ => hx⟩
    exact ⟨z.out,z.out_eq,fun hh => (h hh).elim⟩
  choose f hf using ex
  exact ⟨fun x => f (Quotient.mk s x),fun g x =>
    congrArg f (Quotient.sound ⟨g,rfl⟩),fun x => Quotient.exact (hf (Quotient.mk s x)).1,
    fun x hx => (hf _).2 ⟨x,hx,rfl⟩⟩

variable {r : E → E} {e : E}

lemma relative_slots (hs : Small G E) (he : MulAction.stabilizer G e ≤ B)
    (ha : ∀ g : G, (symmDiff (g • A) A).Finite)
    (hb : Isolated A B) (hr : Selector G (active B A) r) (hh : Over B H) :
    (slots r H (active H A)).Finite := by
  have ht := he.trans hh.le
  obtain ⟨S,hS,h⟩ := hh
  let D := ⋃ g ∈ S, symmDiff (g • A) A
  have hd : D.Finite := hS.biUnion fun g _ => ha g
  have hf := finite_slots (H := H) (e := e) (D := D) hs (fun _ h => ht h)
    ⟨D,hd,fun x hx => ⟨x,hx,1,H.one_mem,one_smul G x⟩⟩ hr.constant
  apply (hf.insert ((1 : G) : G ⧸ H)).subset
  rintro _ ⟨x,hx,g,hg,rfl⟩
  obtain ⟨i,hi,k,hk,rfl⟩ := active_span A B h x hx
  have heq : (g*k) • i = r i := by rw [mul_smul,hg,hr.constant]
  have hc : ((g*k : G) : G ⧸ H) = (g : G ⧸ H) :=
    (QuotientGroup.eq.mpr (show g⁻¹ * (g*k) ∈ H by simpa using hk)).symm
  rw [← hc]
  rcases hi with hi | hi
  · have hm := hb (g*k) i hi (by rw [heq]; exact hr.old i hi)
    have ht' := (show Over B H from ⟨S,hS,h⟩).le hm
    exact .inl (QuotientGroup.eq.mpr (by simpa using H.inv_mem ht'))
  · exact .inr ⟨i,hi,g*k,heq,rfl⟩

lemma larger_good (hs : Small G E) (he : MulAction.stabilizer G e ≤ B)
    (ha : ∀ g : G, (symmDiff (g • A) A).Finite)
    (hb : Isolated A B) {S : Set G} (hS : S.Finite) :
    ∃ H : Subgroup G, S ⊆ H ∧ GoodOver A B H := by
  classical
  obtain ⟨r,hr⟩ := selector_exists G (active B A)
  let cost (H : Subgroup G) := (slots r H (active H A)).ncard
  have hex : ∃ n, ∃ H : Subgroup G, Over B H ∧ S ⊆ H ∧ cost H = n :=
    ⟨_,_,⟨S,hS,rfl⟩,fun _ h => Subgroup.subset_closure (.inr h),rfl⟩
  obtain ⟨H,hH,hsub,hn⟩ := Nat.find_spec hex
  refine ⟨H,hsub,hH,fun K hK hle hcov => ?_⟩
  exact slot_separation hle hcov hr.constant hr.reaches (relative_slots hs he ha hb hr hH)
    (hn.trans_le (Nat.find_min' hex ⟨K,hK,fun _ h => hle (hsub h),rfl⟩))

lemma absorb (hs : Small G E) (he : MulAction.stabilizer G e ≤ B)
    (ha : ∀ g : G, (symmDiff (g • A) A).Finite)
    (hb : Isolated A B) (hh : Over B H) (p : G) :
    ∃ K : Subgroup G, GoodOver A B K ∧ H ≤ K ∧ p ∈ K ∧
      ∀ g : G, ∀ i ∈ active H A, g • i ∈ active H A → g ∈ K := by
  obtain ⟨r,hr⟩ := selector_exists G (active B A)
  have hf := relative_slots hs he ha hb hr hh
  let D := slots r H (active H A)
  obtain ⟨S,hS,h⟩ := hh
  let f : G ⧸ H → G := Quotient.out
  obtain ⟨K,hsub,hK⟩ := larger_good hs he ha hb ((hS.union (hf.image f)).insert p)
  have hl : H ≤ K := by
    rw [h]
    exact (Subgroup.closure_le K).mpr (Set.union_subset (fun _ h => hK.1.le h)
      (fun _ h => hsub (.inr (.inl h))))
  have get (g : G) (hg : (g : G ⧸ H) ∈ D) : g ∈ K := by
    have hu : f (g : G ⧸ H) ∈ K := hsub (.inr (.inr ⟨_,hg,rfl⟩))
    have ht : (f (g : G ⧸ H))⁻¹ * g ∈ H := QuotientGroup.eq.mp (Quotient.out_eq' _)
    simpa using K.mul_mem hu (hl ht)
  refine ⟨K,hK,hl,hsub (.inl rfl),fun g i hi hgi => ?_⟩
  obtain ⟨k,hk⟩ := hr.reaches (g • i)
  have h₁ := get k ⟨_,hgi,k,hk,rfl⟩
  have h₂ := get (k*g) ⟨i,hi,k*g,by rw [mul_smul,hk,hr.constant],rfl⟩
  simpa using K.mul_mem (K.inv_mem h₁) h₂

end Stability.Cuts

/-!
A segment uses the full ambient vertex type. Vertices outside its support are
isolated. This makes inclusion of segments ordinary inclusion of graphs.

In a directed family, each edge, group element and finite label difference
already occurs at one stage. Consequently the union has the required paths
and action. A cycle would already occur in a member of the family.
The same argument for two active coordinates preserves isolation.
-/

namespace Stability.Cuts
open SimpleGraph OMA.S_mo_231710

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E}
  {J : Type*} [Nonempty J] {H : J → Subgroup G}

omit [Nonempty J] in
lemma active_mono {B K : Subgroup G} (h : B ≤ K) : active B A ⊆ active K A := by
  rintro _ ⟨g,hg,he⟩
  exact ⟨g,h hg,he⟩

lemma active_sup (hd : Directed (· ≤ ·) H) {x : E} (hx : x ∈ active (⨆ j, H j) A) :
    ∃ j, x ∈ active (H j) A := by
  obtain ⟨g,hg,hg'⟩ := hx
  obtain ⟨i,hi⟩ := (Subgroup.mem_iSup_of_directed hd).mp hg
  exact ⟨i,g,hi,hg'⟩

lemma supported_sup (hd : Directed (· ≤ ·) H) {x : AlmostEq A}
    (hx : x ∈ supported A (⨆ j, H j)) : ∃ j, x ∈ supported A (H j) := by
  have aux (D : Set E) (hf : D.Finite) (hs : D ⊆ active (⨆ j, H j) A) :
      ∃ j, D ⊆ active (H j) A := by
    induction D, hf using Set.Finite.induction_on with
    | empty => exact ⟨Classical.arbitrary J,Set.empty_subset _⟩
    | @insert a D _ _ ih =>
      obtain ⟨i,hi⟩ := active_sup hd (hs (Set.mem_insert _ _))
      obtain ⟨j,hj⟩ := ih (fun _ h => hs (.inr h))
      obtain ⟨k,h₁,h₂⟩ := hd i j
      exact ⟨k,Set.insert_subset (active_mono h₁ hi) (hj.trans (active_mono h₂))⟩
  exact aux _ x.property hx

lemma Isolated.sup (hd : Directed (· ≤ ·) H)
    (h : ∀ j, Isolated A (H j)) : Isolated A (⨆ j, H j) := by
  intro g x hx hg
  obtain ⟨i,hi⟩ := active_sup hd hx
  obtain ⟨j,hj⟩ := active_sup hd hg
  obtain ⟨k,h₁,h₂⟩ := hd i j
  exact le_iSup H k (h k g x (active_mono h₁ hi) (active_mono h₂ hj))

lemma Segment.sup {T : J → SimpleGraph (AlmostEq A)} (hd : Directed (· ≤ ·) H)
    (ht : Directed (· ≤ ·) T)
    (both : ∀ i j, ∃ k, H i ≤ H k ∧ T j ≤ T k)
    (h : ∀ j, Segment A (H j) (T j)) : Segment A (⨆ j, H j) (⨆ j, T j) := by
  constructor
  · apply isAcyclic_sSup_of_isAcyclic_directedOn (Set.range T)
    · rintro _ ⟨i,rfl⟩
      exact (h i).forest
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      obtain ⟨k,hi,hj⟩ := ht i j
      exact ⟨_,⟨k,rfl⟩,hi,hj⟩
  · intro x y hxy
    obtain ⟨i,hi⟩ := iSup_adj.mp hxy
    exact supported_mono (le_iSup H i) ((h i).ends x y hi)
  · intro x y hx hy
    obtain ⟨i,hi⟩ := supported_sup hd hx
    obtain ⟨j,hj⟩ := supported_sup hd hy
    obtain ⟨k,h₁,h₂⟩ := hd i j
    exact ((h k).paths x y (supported_mono h₁ hi) (supported_mono h₂ hj)).mono (le_iSup T k)
  · intro g hg x y u v hx hy hxy
    obtain ⟨i,hi⟩ := (Subgroup.mem_iSup_of_directed hd).mp hg
    obtain ⟨j,hj⟩ := iSup_adj.mp hxy
    obtain ⟨k,h₁,h₂⟩ := both i j
    exact iSup_adj.mpr ⟨k,(h k).move g (h₁ hi) x y u v hx hy (h₂ hj)⟩

omit [Nonempty J] in
theorem maximal_segment {e : E} (hm : active (MulAction.stabilizer G e) A = ∅) :
    ∃ (B : Subgroup G) (T : SimpleGraph (AlmostEq A)),
      MulAction.stabilizer G e ≤ B ∧ Isolated A B ∧ Segment A B T ∧
        ∀ (K : Subgroup G) (U : SimpleGraph (AlmostEq A)),
        B ≤ K → Isolated A K → Segment A K U → T ≤ U → K ≤ B := by
  let S : Set (Subgroup G × SimpleGraph (AlmostEq A)) :=
    {z | Isolated A z.1 ∧ Segment A z.1 z.2}
  have he : stage e (∅ : Set G) = MulAction.stabilizer G e := by
    unfold stage
    rw [Set.union_empty]
    exact Subgroup.closure_eq_of_le _ (fun _ h => h) (fun _ h => Subgroup.subset_closure h)
  have h0 : (MulAction.stabilizer G e,⊥) ∈ S := by
    refine ⟨fun _ i hi => ?_,by rw [← he]; exact (initial hm).2⟩
    exact (Set.notMem_empty i (hm.subset hi)).elim
  have hup (c : Set (Subgroup G × SimpleGraph (AlmostEq A))) (hs : c ⊆ S)
      (hc : IsChain (· ≤ ·) c) (z : Subgroup G × SimpleGraph (AlmostEq A)) (hz : z ∈ c) :
      ∃ w ∈ S, ∀ y ∈ c, y ≤ w := by
    let L (i : c) := i.val.1
    let R (i : c) := i.val.2
    have : Nonempty c := ⟨⟨z,hz⟩⟩
    have hd (i j : c) : ∃ k : c, i.val ≤ k.val ∧ j.val ≤ k.val := by
      obtain ⟨k,hk,hi,hj⟩ := hc.directedOn i.val i.property j.val j.property
      exact ⟨⟨k,hk⟩,hi,hj⟩
    have hl : Directed (· ≤ ·) L := by
      intro i j
      obtain ⟨k,hi,hj⟩ := hd i j
      exact ⟨k,hi.1,hj.1⟩
    have hr : Directed (· ≤ ·) R := by
      intro i j
      obtain ⟨k,hi,hj⟩ := hd i j
      exact ⟨k,hi.2,hj.2⟩
    have both (i j : c) : ∃ k, L i ≤ L k ∧ R j ≤ R k := by
      obtain ⟨k,hi,hj⟩ := hd i j
      exact ⟨k,hi.1,hj.2⟩
    exact ⟨(iSup L,iSup R),⟨Isolated.sup hl (fun i => (hs i.property).1),
      Segment.sup hl hr both (fun i => (hs i.property).2)⟩,
      fun y hy => ⟨le_iSup L ⟨y,hy⟩,le_iSup R ⟨y,hy⟩⟩⟩
  obtain ⟨⟨B,T⟩,hl,hs,hmax⟩ := zorn_le_nonempty₀ S hup _ h0
  exact ⟨B,T,hl.1,hs.1,hs.2,fun K U hk hi hu ht =>
    (@hmax (K,U) ⟨hi,hu⟩ ⟨hk,ht⟩).1⟩

end Stability.Cuts

namespace Stability.Cuts
open SimpleGraph OMA.S_mo_231710
open scoped Pointwise

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E} {e : E}
  {B : Subgroup G}

def Expand (A : Set E) (B : Subgroup G) :=
  ∀ H K, GoodOver A B H → GoodOver A B K → H ≤ K →
    ∀ T, Segment A H T → ∃ U, T ≤ U ∧ Segment A K U

theorem expand_isolated (hs : Small G E) (he : MulAction.stabilizer G e ≤ B)
    (ha : ∀ g : G, (symmDiff (g • A) A).Finite)
    (hb : Isolated A B) (hex : Expand A B) {T : SimpleGraph (AlmostEq A)}
    (ht : Segment A B T) (p : G) :
    ∃ (K : Subgroup G) (U : SimpleGraph (AlmostEq A)),
      B ≤ K ∧ p ∈ K ∧ Isolated A K ∧ Segment A K U ∧ T ≤ U := by
  let C := {z : Subgroup G × SimpleGraph (AlmostEq A) // GoodOver A B z.1 ∧ Segment A z.1 z.2}
  have step (x : C) : ∃ y : C, x.val ≤ y.val ∧ p ∈ y.val.1 ∧
      ∀ g : G, ∀ i ∈ active x.val.1 A, g • i ∈ active x.val.1 A → g ∈ y.val.1 := by
    obtain ⟨K,hK,hle,hp,hg⟩ := absorb hs he ha hb x.property.1.1 p
    obtain ⟨U,hU,hu⟩ := hex _ _ x.property.1 hK hle _ x.property.2
    exact ⟨⟨(K,U),hK,hu⟩,⟨hle,hU⟩,hp,hg⟩
  choose f hf using step
  let d : ℕ → C := Nat.rec ⟨(B,T),hb.good,ht⟩ (fun _ => f)
  let H (n : ℕ) := (d n).val.1
  let R (n : ℕ) := (d n).val.2
  have hm : Monotone H := monotone_nat_of_le_succ fun n => (hf (d n)).1.1
  have hr : Monotone R := monotone_nat_of_le_succ fun n => (hf (d n)).1.2
  have hd : Directed (· ≤ ·) H := fun i j =>
    ⟨max i j,hm (le_max_left _ _),hm (le_max_right _ _)⟩
  have hu (g : G) (_ : g ∈ iSup H) : ∃ n, g ∈ H n :=
    (Subgroup.mem_iSup_of_directed hd).mp (by assumption)
  refine ⟨iSup H,iSup R,le_iSup H 0,?_,?_,Segment.limit hm (le_iSup H) hu hr
    (fun n => (d n).property.2),le_iSup R 0⟩
  · exact (show H 1 ≤ iSup H from le_iSup H 1) (hf (d 0)).2.1
  intro g i hi hgi
  obtain ⟨m,h₁⟩ := active_sup hd hi
  obtain ⟨n,h₂⟩ := active_sup hd hgi
  let k := max m n
  have ht' : g ∈ H (k+1) := (hf (d k)).2.2 g i (active_mono (hm (le_max_left _ _)) h₁)
    (active_mono (hm (le_max_right _ _)) h₂)
  exact (show H (k+1) ≤ iSup H from le_iSup H (k+1)) ht'

theorem isolated_reduction (hs : Small G E)
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (hm : active (MulAction.stabilizer G e) A = ∅)
    (hex : ∀ B : Subgroup G, MulAction.stabilizer G e ≤ B → B ≠ ⊤ →
      Isolated A B → Expand A B) : HasTree G A := by
  obtain ⟨B,T,he,hb,ht,hmax⟩ := maximal_segment hm
  by_cases h : B = ⊤
  · subst B
    exact ht.finish ha
  apply False.elim
  apply h
  apply top_unique
  intro p _
  obtain ⟨K,U,hk,hp,hi,hu,hl⟩ := expand_isolated hs he (fun g => ha g.val g.property)
    hb (hex B he h hb) ht p
  exact hmax K U hk hi hu hl hp

theorem relative_reduction [TopologicalSpace E] [DiscreteTopology E]
    (hc : ∀ i : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p i = i})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (e : E)
    (hex : ∀ w : AlmostEq A, active (MulAction.stabilizer G e) w.val = ∅ →
      ∀ B : Subgroup G, MulAction.stabilizer G e ≤ B → B ≠ ⊤ →
      Isolated w.val B → Expand w.val B) : HasTree G A := by
  obtain ⟨hf,hm⟩ := point_conditions hc ha
  obtain ⟨w,hw⟩ := fixed_of_finite_changes (hm e)
  have hs : Small G E := by
    intro i j t
    apply (finite_transporter_eval hf i j t).subset
    rintro _ ⟨g,h,rfl⟩
    exact ⟨g.val,g.property,h,rfl⟩
  have h : active (MulAction.stabilizer G e) w.val = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro i ⟨g,hg,hn⟩
    exact hn ((mem_carries _ _ _).mpr (hw _ ⟨g.property,hg⟩) i)
  exact rebase ha w (isolated_reduction hs (fun g hg => diff_finite (A := A)
    ⟨_,image_finite ha g hg w⟩ w) h (hex w h))

theorem finite_obstruction [TopologicalSpace E] [DiscreteTopology E]
    (hc : ∀ i : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p i = i})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (e : E) (hn : ¬ HasTree G A) :
    ∃ w : AlmostEq A, active (MulAction.stabilizer G e) w.val = ∅ ∧
      ∃ B : Subgroup G, MulAction.stabilizer G e ≤ B ∧ B ≠ ⊤ ∧ Isolated w.val B ∧
      ∃ H K, GoodOver w.val B H ∧ GoodOver w.val B K ∧ H ≤ K ∧
      ∃ T, Segment w.val H T ∧ ∀ U, T ≤ U → ¬ Segment w.val K U := by
  have h := mt (relative_reduction hc ha e) hn
  unfold Expand at h
  push Not at h
  exact h

end Stability.Cuts

namespace Stability
open OMA.S_mo_231710 Cuts
universe u

def ExtensionRemaining : Prop :=
  ∀ (E : Type u) [TopologicalSpace E] [DiscreteTopology E] (G : Subgroup (Equiv.Perm E)),
    IsClosedPerm G → ∀ A : Set E,
    (∀ e : E, IsCompactPerm {g : Equiv.Perm E | g ∈ G ∧ g e = e}) →
    (∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite) →
    Nonempty E → (∀ e, ¬ LocalFixed G A e) →
    (∀ w : AlmostEq A, ¬ Nested (Cuts.orbit G w.val)) →
    (∀ e : E, ∀ S : Set G, S.Finite →
      Subgroup.closure ({g : G | g • e = e} ∪ S) ≠ ⊤) →
    (∀ e : E, ∃ w : AlmostEq A, active (MulAction.stabilizer G e) w.val = ∅ ∧
      ∃ B : Subgroup G, MulAction.stabilizer G e ≤ B ∧ B ≠ ⊤ ∧ Isolated w.val B ∧
        ¬ Expand w.val B) → HasTree G A

theorem extension_iff : Ungenerated.{u} ↔ ExtensionRemaining.{u} := by
  constructor
  · exact fun h E _ _ G hG A hc ha he hl hn hu _ => h E G hG A hc ha he hl hn hu
  intro h E _ _ G hG A hc ha he hl hn hu
  by_contra ht
  apply ht
  apply h E G hG A hc ha he hl hn hu
  intro e
  have hbad := mt (relative_reduction hc ha e) ht
  push Not at hbad
  exact hbad

end Stability

/-!
The separation assumption for H only applies to extensions whose active
coordinates are covered by translates of those of H.

Along a path of translated edges, enlarge the current subgroup by the
translator of each new edge. Its starting vertex already has support in the
previous active set. This bounds the support added by the translator and
ensures that the enlarged subgroup still satisfies the covering condition.

A translator outside H therefore moves the active set of H off itself.
The projection of the corresponding edge to the old support is constant.
-/

namespace Stability.Cuts
open scoped Pointwise
open SimpleGraph OMA.S_mo_231710

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E} {H B L : Subgroup G}

lemma Over.adjoin (h : Over B L) (g : G) :
    Over B (Subgroup.closure ((L : Set G) ∪ {g})) := by
  obtain ⟨S,hS,h⟩ := h
  refine ⟨insert g S,hS.insert _,?_⟩
  let K := Subgroup.closure ((B : Set G) ∪ insert g S)
  let M := Subgroup.closure ((L : Set G) ∪ {g})
  have hl : L ≤ K := by
    rw [h]
    exact Subgroup.closure_mono (Set.union_subset_union_right _ (Set.subset_insert _ _))
  have hm : L ≤ M := fun _ hx => Subgroup.subset_closure (.inl hx)
  apply le_antisymm
  · apply (Subgroup.closure_le K).mpr
    rintro _ (hx | rfl)
    · exact hl hx
    · exact Subgroup.subset_closure (.inr (.inl rfl))
  · apply (Subgroup.closure_le M).mpr
    rintro _ (hx | rfl | hx)
    · exact hm (h.symm.le (Subgroup.subset_closure (.inl hx)))
    · exact Subgroup.subset_closure (.inr rfl)
    · exact hm (h.symm.le (Subgroup.subset_closure (.inr hx)))

lemma active_move {g : G} (hg : g ∈ L) {i : E} (hi : i ∈ active L A) :
    g • i ∈ active L A := by
  by_contra hn
  have aux (p : G) (hp : p ∈ L) : g • i ∈ A ↔ p • g • i ∈ A :=
    Classical.byContradiction fun h => hn ⟨p,hp,h⟩
  obtain ⟨p,hp,h⟩ := hi
  exact h (by simpa only [mul_smul,inv_smul_smul] using
    (aux g⁻¹ (L.inv_mem hg)).symm.trans (aux (p*g⁻¹) (L.mul_mem hp (L.inv_mem hg))))

lemma supported_move {g : G} (hg : g ∈ L) {x y : AlmostEq A}
    (hx : x ∈ supported A L) (hy : y.val = g • x.val) : y ∈ supported A L := by
  intro j hj
  obtain ⟨i,rfl⟩ := MulAction.surjective g j
  apply active_move hg
  by_contra hn
  have h : i ∈ A ↔ g • i ∈ A := Classical.byContradiction fun h => hn ⟨g,hg,h⟩
  apply hn
  apply hx
  rw [hy,Set.mem_symmDiff,Set.smul_mem_smul_set_iff] at hj
  rw [Set.mem_symmDiff]
  clear * - h hj
  tauto

def Fits (A : Set E) (B H L : Subgroup G) :=
  Over B L ∧ H ≤ L ∧ ∀ x ∈ active L A, ∃ i ∈ active H A, ∃ g ∈ L, g • i = x

lemma Fits.enlarge (hl : Fits A B H L) {x u : AlmostEq A}
    (hx : x ∈ supported A L) (hu : u ∈ supported A H) {g : G}
    (he : x.val = g • u.val) :
    ∃ K, Fits A B H K ∧ g ∈ K := by
  let K := Subgroup.closure ((L : Set G) ∪ {g})
  have hL : L ≤ K := fun _ h => Subgroup.subset_closure (.inl h)
  have hg : g ∈ K := Subgroup.subset_closure (.inr rfl)
  refine ⟨K,⟨hl.1.adjoin g,hl.2.1.trans hL,?_⟩,hg⟩
  intro j hj
  obtain ⟨i,hi,k,hk,rfl⟩ := active_span A L (S := {g}) (H := K) rfl j hj
  have aux (a : E) (ha : a ∈ active L A) (p : G) (hp : p ∈ K) :
      ∃ t ∈ active H A, ∃ q ∈ K, q • t = p • a := by
    obtain ⟨t,ht,q,hq,rfl⟩ := hl.2.2 a ha
    exact ⟨t,ht,p*q,K.mul_mem hp (hL hq),mul_smul _ _ _⟩
  rcases hi with hi | hi
  · exact aux i hi k hk
  obtain ⟨p,hp,hi⟩ := Set.mem_iUnion₂.mp hi
  rw [Set.mem_singleton_iff] at hp
  subst p
  by_cases ha : i ∈ symmDiff x.val A
  · exact aux i (hx ha) k hk
  obtain ⟨t,rfl⟩ := MulAction.surjective g i
  refine ⟨t,hu ?_,k*g,K.mul_mem hk hg,mul_smul _ _ _⟩
  rw [he,Set.mem_symmDiff,Set.smul_mem_smul_set_iff] at ha
  rw [Set.mem_symmDiff,Set.smul_mem_smul_set_iff] at hi
  rw [Set.mem_symmDiff]
  clear * - ha hi
  tauto

def projectLabel (H : Subgroup G) (x : AlmostEq A) : AlmostEq A :=
  ⟨_,x.property.subset ((restrict_sub A (active H A) x.val).trans Set.inter_subset_left)⟩

lemma project_id {x : AlmostEq A} (hx : x ∈ supported A H) : projectLabel H x = x :=
  Subtype.ext (restrict_eq hx)

theorem Fits.projects (h : GoodOver A B H) (hl : Fits A B H L)
    {x y u v : AlmostEq A} (hu : u ∈ supported A H) (hv : v ∈ supported A H)
    {g : G} (hg : g ∈ L) (hn : g ∉ H)
    (he : x.val = g • u.val) (hf : y.val = g • v.val) :
    projectLabel H x = projectLabel H y := by
  apply Subtype.ext
  change restrictTo A (active H A) x.val = restrictTo A (active H A) y.val
  ext i
  by_cases hi : i ∈ active H A
  · obtain ⟨j,rfl⟩ := MulAction.surjective g i
    have hn' : j ∉ active H A := fun hj => hn (h.2 _ hl.1 hl.2.1 hl.2.2 g hg j hj hi)
    have hx : j ∉ symmDiff u.val A := fun hu' => hn' (hu hu')
    have hy : j ∉ symmDiff v.val A := fun hv' => hn' (hv hv')
    simp only [restrictTo,Set.mem_inter_iff,Set.mem_union,Set.mem_sdiff,he,hf,
      Set.smul_mem_smul_set_iff,Set.mem_symmDiff] at hx hy ⊢
    clear * - hx hy
    tauto
  simp [restrictTo,hi]

end Stability.Cuts

/-!
The graph of all translates of a segment is a forest.

First check that each old edge is a bridge in the enlarged graph.
Any path avoiding that edge would project to a path in the original segment
avoiding the same edge. The support argument only has to work along this
one finite path, so no assumption about separation in the full group is needed.

The graph is invariant. Translating the bridge statement back to each
of its edges gives acyclicity. Its edges can therefore be retained when
looking for a tree on the larger support.
-/

namespace Stability.Cuts
open SimpleGraph OMA.S_mo_231710
open scoped Pointwise

section
variable {P V : Type*} [Group P] [MulAction P V]

def copies (K : Subgroup P) (T : SimpleGraph V) : SimpleGraph V where
  Adj x y := ∃ g ∈ K, ∃ u v, T.Adj u v ∧ g • u = x ∧ g • v = y
  symm := ⟨by rintro _ _ ⟨g,hg,u,v,h,hu,hv⟩; exact ⟨g,hg,v,u,h.symm,hv,hu⟩⟩
  loopless := ⟨by rintro _ ⟨g,_,u,v,h,rfl,hv⟩; exact h.ne ((MulAction.injective g) hv.symm)⟩

lemma copies_move {K : Subgroup P} {T : SimpleGraph V} {g : P} (hg : g ∈ K) {x y : V}
    (h : (copies K T).Adj x y) : (copies K T).Adj (g • x) (g • y) := by
  obtain ⟨p,hp,u,v,h,rfl,rfl⟩ := h
  exact ⟨g*p,K.mul_mem hg hp,u,v,h,mul_smul _ _ _,mul_smul _ _ _⟩

lemma le_copies (K : Subgroup P) (T : SimpleGraph V) : T ≤ copies K T :=
  fun x y h => ⟨1,K.one_mem,x,y,h,one_smul P x,one_smul P y⟩

lemma copies_acyclic {K : Subgroup P} {T : SimpleGraph V}
    (hb : ∀ u v, T.Adj u v → (copies K T).IsBridge s(u,v)) : (copies K T).IsAcyclic := by
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  rintro _ _ ⟨g,hg,u,v,h,rfl,rfl⟩
  have hn := hb u v h
  rw [isBridge_iff] at hn ⊢
  intro hr
  apply hn
  have aux (x y : V) (ha : ((copies K T).deleteEdges {s(g • u,g • v)}).Adj x y) :
      ((copies K T).deleteEdges {s(u,v)}).Reachable (g⁻¹ • x) (g⁻¹ • y) := by
    obtain ⟨ha,hne⟩ := deleteEdges_adj.mp ha
    apply Adj.reachable
    refine deleteEdges_adj.mpr ⟨copies_move (K.inv_mem hg) ha,fun he => hne ?_⟩
    rw [Set.mem_singleton_iff] at he ⊢
    simpa only [Sym2.map_mk,smul_inv_smul] using congrArg (Sym2.map (g • ·)) he
  simpa only [inv_smul_smul] using project_reachable (g⁻¹ • ·) aux hr

end

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E} {B H : Subgroup G}
  {T : SimpleGraph (AlmostEq A)} (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)

include ha in
theorem Segment.copies_forest (h : Segment A H T) (hh : GoodOver A B H) (K : Subgroup G) :
    letI := vertexAction ha
    (copies K T).IsAcyclic := by
  let := vertexAction ha
  apply copies_acyclic
  intro u v huv
  have hb := isAcyclic_iff_forall_adj_isBridge.mp h.forest huv
  rw [isBridge_iff] at hb ⊢
  intro hr
  let R := (copies K T).deleteEdges {s(u,v)}
  let D := T.deleteEdges {s(u,v)}
  have aux (w : AlmostEq A) (hw : Relation.ReflTransGen R.Adj u w) :
      (∃ L, Fits A B H L ∧ w ∈ supported A L) ∧ D.Reachable u (projectLabel H w) := by
    induction hw with
    | refl =>
      have hu := h.ends u v huv
      refine ⟨⟨H,⟨hh.1,le_rfl,fun i hi => ⟨i,hi,1,H.one_mem,one_smul G i⟩⟩,hu⟩,?_⟩
      rw [project_id hu]
    | @tail x y _ hxy ih =>
      obtain ⟨⟨L,hl,hx⟩,hp⟩ := ih
      obtain ⟨hc,hn⟩ := deleteEdges_adj.mp hxy
      obtain ⟨g,_,a,b,hab,rfl,rfl⟩ := hc
      have h₁ := h.ends a b hab
      have h₂ := h.ends b a hab.symm
      obtain ⟨M,hm,hg⟩ := hl.enlarge hx h₁ (g := g) rfl
      refine ⟨⟨M,hm,supported_move hg (supported_mono hm.2.1 h₂) rfl⟩,?_⟩
      by_cases ht : g ∈ H
      · have hxa : g • a ∈ supported A H := supported_move ht h₁ rfl
        have hyb : g • b ∈ supported A H := supported_move ht h₂ rfl
        rw [project_id hxa] at hp
        rw [project_id hyb]
        exact hp.trans (Adj.reachable (deleteEdges_adj.mpr ⟨h.move _ ht a b _ _ rfl rfl hab,hn⟩))
      · have he : projectLabel H (g • a) = projectLabel H (g • b) :=
          hm.projects hh h₁ h₂ hg ht rfl rfl
        rwa [← he]
  have ht := (aux v ((reachable_iff_reflTransGen _ _).mp hr)).2
  rw [project_id (h.ends v u huv.symm)] at ht
  exact hb ht

include ha in
theorem Segment.copies_segment (h : Segment A H T) (hh : GoodOver A B H)
    {K : Subgroup G} (hk : H ≤ K) :
    letI := vertexAction ha
    let Y := copies K T
    T ≤ Y ∧ Y.IsAcyclic ∧ (∀ x y, Y.Adj x y → x ∈ supported A K) ∧
      (∀ g ∈ K, ∀ x y, Y.Adj x y → Y.Adj (g • x) (g • y)) ∧
      ((∀ x y, x ∈ supported A K → y ∈ supported A K → Y.Reachable x y) →
        Segment A K Y) := by
  let := vertexAction ha
  let Y := copies K T
  have he (x y : AlmostEq A) (hxy : Y.Adj x y) : x ∈ supported A K := by
    obtain ⟨g,hg,a,b,hab,rfl,rfl⟩ := hxy
    exact supported_move hg (supported_mono hk (h.ends a b hab)) rfl
  have hf := h.copies_forest ha hh K
  refine ⟨le_copies K T,hf,he,fun _ hg _ _ hxy => copies_move hg hxy,fun hc =>
    ⟨hf,he,hc,?_⟩⟩
  intro g hg x y u v hu hv hxy
  rw [show u = g • x from Subtype.ext hu,show v = g • y from Subtype.ext hv]
  exact copies_move hg hxy

end Stability.Cuts

namespace Stability.Cuts
open SimpleGraph OMA.S_mo_231710

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E} {K : Subgroup G}
  {T U : SimpleGraph (AlmostEq A)}

lemma Segment.copies_le (hu : Segment A K U) (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite) :
    letI := vertexAction ha
    copies K T ≤ U ↔ T ≤ U := by
  let := vertexAction ha
  refine ⟨fun h => (le_copies K T).trans h,?_⟩
  rintro h _ _ ⟨g,hg,x,y,hxy,rfl,rfl⟩
  exact hu.move _ hg x y _ _ rfl rfl (h hxy)

end Stability.Cuts

namespace Stability.Cuts
open SimpleGraph OMA.S_mo_231710
open scoped Pointwise

section
variable {P V : Type*} [Group P] [MulAction P V] {K : Subgroup P} {T : SimpleGraph V}

lemma copies_reach {x y : V} {g : P} (hg : g ∈ K) (h : (copies K T).Reachable x y) :
    (copies K T).Reachable (g • x) (g • y) :=
  project_reachable (g • ·) (fun _ _ ha => (copies_move hg ha).reachable) h

def componentGroup (K : Subgroup P) (T : SimpleGraph V) (a : V) : Subgroup P where
  carrier := {g | g ∈ K ∧ (copies K T).Reachable a (g • a)}
  one_mem' := ⟨K.one_mem,by rw [one_smul]⟩
  mul_mem' := by
    rintro g p ⟨hg,hr⟩ ⟨hp,hs⟩
    exact ⟨K.mul_mem hg hp,by rw [mul_smul]; exact hr.trans (copies_reach hg hs)⟩
  inv_mem' := by
    rintro g ⟨hg,hr⟩
    exact ⟨K.inv_mem hg,by simpa using copies_reach (K.inv_mem hg) hr.symm⟩

end

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E} {B H K : Subgroup G}
  {T : SimpleGraph (AlmostEq A)} (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)

def baseLabel (A : Set E) : AlmostEq A := ⟨A,by simp⟩

lemma base_mem (A : Set E) (H : Subgroup G) : baseLabel A ∈ supported A H := by
  change symmDiff A A ⊆ _
  simp

include ha in
lemma Segment.component_separated (h : Segment A H T) (hh : GoodOver A B H) (K : Subgroup G) :
    letI := vertexAction ha
    ∀ g ∈ componentGroup K T (baseLabel A), ∀ i ∈ active H A, g • i ∈ active H A → g ∈ H := by
  let := vertexAction ha
  let a := baseLabel A
  have aux (w : AlmostEq A) (hw : (copies K T).Reachable a w) :
      ∃ L, Fits A B H L ∧ w ∈ supported A L := by
    rw [reachable_iff_reflTransGen] at hw
    induction hw with
    | refl =>
      exact ⟨H,⟨hh.1,le_rfl,fun i hi => ⟨i,hi,1,H.one_mem,one_smul G i⟩⟩,base_mem A H⟩
    | tail _ hxy ih =>
      obtain ⟨L,hl,hx⟩ := ih
      obtain ⟨g,_,u,v,hu,rfl,rfl⟩ := hxy
      obtain ⟨M,hm,hg⟩ := hl.enlarge hx (h.ends _ _ hu) (g := g) rfl
      exact ⟨M,hm,supported_move hg (supported_mono hm.2.1 (h.ends _ _ hu.symm)) rfl⟩
  intro g hg
  obtain ⟨L,hl,hx⟩ := aux (g • a) hg.2
  obtain ⟨M,hm,hg'⟩ := hl.enlarge hx (base_mem A H) (g := g) rfl
  exact hh.2 M hm.1 hm.2.1 hm.2.2 g hg'

include ha in
lemma Segment.component_description (h : Segment A H T) (K : Subgroup G) :
    letI := vertexAction ha
    let a := baseLabel A
    let L := componentGroup K T a
    ∀ w, (copies K T).Reachable a w ↔ ∃ g ∈ L, ∃ u ∈ supported A H, g • u = w := by
  let := vertexAction ha
  let a := baseLabel A
  have reach (u : AlmostEq A) (hu : u ∈ supported A H) : (copies K T).Reachable a u :=
    (h.paths _ _ (base_mem A H) hu).mono (le_copies K T)
  intro _ _ w
  constructor
  · intro hw
    rw [reachable_iff_reflTransGen] at hw
    rcases hw.cases_tail with rfl | ⟨x,hx,hy⟩
    · exact ⟨1,(componentGroup K T a).one_mem,a,base_mem A H,one_smul G a⟩
    obtain ⟨g,hg,u,v,hu,rfl,rfl⟩ := hy
    have ht := copies_reach hg (reach u (h.ends _ _ hu)).symm
    exact ⟨g,⟨hg,((reachable_iff_reflTransGen _ _).mpr hx).trans ht⟩,
      v,h.ends _ _ hu.symm,rfl⟩
  · rintro ⟨g,hg,u,hu,rfl⟩
    exact hg.2.trans (copies_reach hg.1 (reach u hu))

include ha in
lemma Segment.component_support (h : Segment A H T) (K : Subgroup G) :
    letI := vertexAction ha
    let L := componentGroup K T (baseLabel A)
    ∀ i ∈ active L A, ∃ j ∈ active H A, ∃ g ∈ L, g • j = i := by
  let := vertexAction ha
  let a := baseLabel A
  let L := componentGroup K T a
  intro _ i hi
  by_contra hn
  have aux (w : AlmostEq A) (hw : (copies K T).Reachable a w) : i ∈ A ↔ i ∈ w.val := by
    rw [reachable_iff_reflTransGen] at hw
    induction hw with
    | refl => exact Iff.rfl
    | @tail x y hx hxy ih =>
      obtain ⟨g,hg,u,v,hu,rfl,rfl⟩ := hxy
      have hr := (h.paths _ _ (h.ends _ _ hu) (base_mem A H)).mono (le_copies K T)
      have hl : g ∈ L := ⟨hg,((reachable_iff_reflTransGen _ _).mpr hx).trans
        (copies_reach hg hr)⟩
      refine ih.trans ?_
      change i ∈ g • u.val ↔ i ∈ g • v.val
      rw [Set.mem_smul_set_iff_inv_smul_mem,Set.mem_smul_set_iff_inv_smul_mem]
      have hm : g⁻¹ • i ∉ active H A := fun hj => hn ⟨_,hj,g,hl,smul_inv_smul _ _⟩
      have h₁ : g⁻¹ • i ∉ symmDiff u.val A := fun h' => hm (h.ends _ _ hu h')
      have h₂ : g⁻¹ • i ∉ symmDiff v.val A := fun h' => hm (h.ends _ _ hu.symm h')
      rw [Set.mem_symmDiff] at h₁ h₂
      clear * - h₁ h₂
      tauto
  obtain ⟨g,hg,hg'⟩ := hi
  have ht := aux (g⁻¹ • a) (L.inv_mem hg).2
  change i ∈ A ↔ i ∈ g⁻¹ • A at ht
  rw [Set.mem_smul_set_iff_inv_smul_mem,inv_inv] at ht
  exact hg' ht

end Stability.Cuts

namespace Stability.Cuts
open SimpleGraph OMA.S_mo_231710

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E} {H K : Subgroup G}
  {T : SimpleGraph (AlmostEq A)}

lemma Segment.component_bounds (h : Segment A H T)
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite) (hk : H ≤ K) :
    letI := vertexAction ha
    H ≤ componentGroup K T (baseLabel A) ∧ componentGroup K T (baseLabel A) ≤ K := by
  let := vertexAction ha
  refine ⟨fun g hg => ⟨hk hg,?_⟩,fun _ h => h.1⟩
  exact (h.paths _ _ (base_mem A H) (supported_move hg (base_mem A H) rfl)).mono (le_copies K T)

end Stability.Cuts

namespace Stability.Cuts
open OMA.S_mo_231710
open scoped Pointwise

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E} {H L : Subgroup G}
    {x y z : AlmostEq A}

lemma agree_off (h : x ∈ supported A H) {i : E} (hi : i ∉ active H A) :
    i ∈ x.val ↔ i ∈ A := by
  have hn : i ∉ symmDiff x.val A := fun h' => hi (h h')
  rw [Set.mem_symmDiff] at hn
  tauto

lemma project_on (x : AlmostEq A) {i : E} (hi : i ∈ active H A) :
    i ∈ (projectLabel H x).val ↔ i ∈ x.val := by
  change i ∈ restrictTo A (active H A) x.val ↔ _
  simp [restrictTo,hi]

lemma project_mem (H : Subgroup G) (x : AlmostEq A) : projectLabel H x ∈ supported A H :=
  (restrict_sub A _ _).trans Set.inter_subset_right

lemma project_agree : projectLabel H x = projectLabel H y ↔
    ∀ i ∈ active H A, i ∈ x.val ↔ i ∈ y.val := by
  constructor
  · intro h i hi
    rw [← project_on x hi,h,project_on y hi]
  intro h
  apply Subtype.ext
  ext i
  by_cases hi : i ∈ active H A
  · rw [project_on x hi,project_on y hi,h i hi]
  exact (agree_off (project_mem _ _) hi).trans (agree_off (project_mem _ _) hi).symm

variable [MulAction G (AlmostEq A)] {C : Set (AlmostEq A)}

def inFibre (H : Subgroup G) (g : G) (x : AlmostEq A) := g⁻¹ • x ∈ supported A H

structure Cluster (H L : Subgroup G) (C : Set (AlmostEq A)) : Prop where
  move : ∀ (g : G) (x : AlmostEq A), (g • x).val = g • x.val
  iso : ∀ g ∈ L, ∀ i ∈ active H A, g • i ∈ active H A → g ∈ H
  old : supported A H ⊆ C
  stable : ∀ g ∈ L, ∀ x ∈ C, g • x ∈ C
  chain : ∀ x ∈ C, Relation.ReflTransGen
    (fun u v => ∃ g ∈ L, inFibre H g u ∧ inFibre H g v) (baseLabel A) x

variable (c : Cluster H L C)
include c

lemma Cluster.fibre_off {g : G} (hx : inFibre H g x) {i : E}
    (hi : g⁻¹ • i ∉ active H A) : i ∈ x.val ↔ g⁻¹ • i ∈ A := by
  have h := agree_off hx hi
  rw [c.move,Set.mem_smul_set_iff_inv_smul_mem,inv_inv,smul_inv_smul] at h
  exact h

lemma Cluster.outside {g : G} (hg : g ∈ L) (hn : g ∉ H)
    (hx : inFibre H g x) (hy : inFibre H g y) :
    projectLabel H x = projectLabel H y := by
  apply project_agree.mpr
  intro i hi
  have ht : g⁻¹ • i ∉ active H A :=
    fun h => hn (c.iso g hg _ h (by simpa using hi))
  exact (c.fibre_off hx ht).trans (c.fibre_off hy ht).symm

lemma Cluster.same {g k : G} (hg : g ∈ L) (hk : k ∈ L) {i : E}
    (hi : g⁻¹ • i ∈ active H A) (hj : k⁻¹ • i ∈ active H A) (hx : inFibre H g x) :
    inFibre H k x := by
  have hm := c.iso _ (L.mul_mem (L.inv_mem hk) hg) _ hi
    (by rw [mul_smul,smul_inv_smul]; exact hj)
  exact supported_move hm hx (by rw [← c.move,mul_smul,smul_inv_smul])

lemma Cluster.last (hx : x ∈ C) {i : E} (hi : i ∈ symmDiff x.val A) :
    ∃ g ∈ L, g⁻¹ • i ∈ active H A ∧ ∃ u, inFibre H g u ∧
      projectLabel H u = projectLabel H x := by
  have hp := c.chain x hx
  clear hx
  induction hp with
  | refl => simp [baseLabel] at hi
  | @tail a b _ h ih =>
    obtain ⟨g,hg,ha,hb⟩ := h
    by_cases ht : g⁻¹ • i ∈ active H A
    · exact ⟨g,hg,ht,b,hb,rfl⟩
    have eq := (c.fibre_off ha ht).trans (c.fibre_off hb ht).symm
    have hn : g ∉ H := by
      intro hk
      have h : b ∈ supported A H := supported_move hk hb (by rw [← c.move,smul_inv_smul])
      exact ht (active_move (H.inv_mem hk) (h hi))
    have hi' : i ∈ symmDiff a.val A := by
      rw [Set.mem_symmDiff,eq]
      exact hi
    obtain ⟨k,hk,hj,u,hu,he⟩ := ih hi'
    exact ⟨k,hk,hj,u,hu,he.trans (c.outside hg hn ha hb)⟩

lemma Cluster.gate (hx : x ∈ C) (hy : y ∈ C) (hne : projectLabel H x ≠ projectLabel H y)
    {i : E} (hi : i ∉ active H A) (hi' : i ∈ symmDiff x.val A) :
    i ∈ y.val ↔ i ∈ A := by
  by_contra hn
  have hj : i ∈ symmDiff y.val A := by
    rw [Set.mem_symmDiff]
    clear * - hn
    tauto
  obtain ⟨g,hg,h₁,u,hu,he⟩ := c.last hx hi'
  obtain ⟨k,hk,h₂,v,hv,hf⟩ := c.last hy hj
  have hng : g ∉ H := fun h => hi (by simpa using active_move h h₁)
  exact hne (he.symm.trans ((c.outside hg hng hu (c.same hk hg h₂ h₁ hv)).trans hf))

lemma Cluster.split (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hne : projectLabel H x ≠ projectLabel H y) :
    Mid Subtype.val z (projectLabel H x) x ∨ Mid Subtype.val z (projectLabel H x) y := by
  by_cases he : projectLabel H z = projectLabel H x
  · right
    intro i hi
    by_cases h : i ∈ active H A
    · rw [← he,project_on z h]
    rw [agree_off (project_mem H x) h]
    by_contra hn
    have h' : i ∈ symmDiff z.val A := by rw [Set.mem_symmDiff]; clear * - hn; tauto
    exact hn (hi.trans (c.gate hz hy (by rw [he]; exact hne) h h'))
  · left
    intro i hi
    by_cases h : i ∈ active H A
    · rw [project_on x h]; exact hi
    rw [agree_off (project_mem H x) h]
    by_contra hn
    have h' : i ∈ symmDiff z.val A := by rw [Set.mem_symmDiff]; clear * - hn; tauto
    exact hn (hi.trans (c.gate hz hx he h h'))

end Stability.Cuts

namespace Stability.Cuts
open OMA.S_mo_231710
open scoped Pointwise

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E} {H L P : Subgroup G}
    {x y z : AlmostEq A}

lemma label_lt (h : Mid Subtype.val x z y) (hn : z ≠ y) :
    gap Subtype.val x z < gap Subtype.val x y := by
  apply Set.ncard_lt_ncard _ (diff_finite x y)
  constructor
  · intro i hi
    specialize h i
    simp only [Set.mem_symmDiff] at hi ⊢
    tauto
  · intro hsub
    apply hn
    apply Subtype.ext
    ext i
    specialize h i
    specialize hsub (a := i)
    simp only [Set.mem_symmDiff] at hsub
    tauto

variable [MulAction G (AlmostEq A)] {C : Set (AlmostEq A)} (c : Cluster H L C)
include c

lemma Cluster.separate (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) :
    ∃ g ∈ L, projectLabel H (g • x) ≠ projectLabel H (g • y) := by
  obtain ⟨i,hi⟩ := Set.symmDiff_nonempty.mpr (Subtype.val_injective.ne hne)
  have h : ∃ k ∈ L, k⁻¹ • i ∈ active H A := by
    by_cases ht : i ∈ symmDiff x.val A
    · obtain ⟨k,hk,hk',_⟩ := c.last hx ht
      exact ⟨k,hk,hk'⟩
    have ht' : i ∈ symmDiff y.val A := by
      simp only [Set.mem_symmDiff] at ht hi ⊢
      clear * - ht hi
      tauto
    obtain ⟨k,hk,hk',_⟩ := c.last hy ht'
    exact ⟨k,hk,hk'⟩
  obtain ⟨k,hk,hk'⟩ := h
  refine ⟨k⁻¹,L.inv_mem hk,fun he => ?_⟩
  have ht := project_agree.mp he _ hk'
  rw [c.move,c.move,Set.smul_mem_smul_set_iff,Set.smul_mem_smul_set_iff] at ht
  rw [Set.mem_symmDiff] at hi
  clear * - ht hi
  tauto

lemma Cluster.center (hp : P ≤ L) (u : AlmostEq A) (hu : ∀ p ∈ P, p • u = u) :
    ∃ Z : Set (AlmostEq A), Z.Nonempty ∧ Z ⊆ C ∧
      (∀ p ∈ P, ∀ x ∈ Z, p • x ∈ Z) ∧
      ∀ g ∈ L, ∀ x ∈ Z, ∀ y ∈ Z, projectLabel H (g • x) ≠ projectLabel H (g • y) →
        g • x ∈ supported A H := by
  classical
  let a := baseLabel A
  let d : AlmostEq A → AlmostEq A → ℕ := gap Subtype.val
  let F (n : ℕ) (x : AlmostEq A) := x ∈ C ∧ ∀ p ∈ P, d (p • a) x ≤ n
  have ht (p : G) (x y : AlmostEq A) : d (p • x) (p • y) = d x y := gap_move c.move p x y
  have hex : ∃ n, ∃ x, F n x := by
    refine ⟨d a u + d u a,a,c.old (base_mem _ _),fun p h => ?_⟩
    have he : d (p • a) u = d a u := by simpa only [hu p h] using ht p a u
    rw [← he]
    exact (Set.ncard_le_ncard (symmDiff_triangle _ _ _)
      ((diff_finite (p • a) u).union (diff_finite u a))).trans (Set.ncard_union_le _ _)
  let n := Nat.find hex
  let Z := {x | F n x}
  refine ⟨Z,Nat.find_spec hex,fun _ h => h.1,?_,?_⟩
  · intro g hg x hx
    refine ⟨c.stable g (hp hg) x hx.1,fun p h => ?_⟩
    simpa only [mul_smul,smul_inv_smul] using
      (ht g ((g⁻¹*p) • a) x).trans_le (hx.2 _ (P.mul_mem (P.inv_mem hg) h))
  intro g hg x hx y hy hne
  let b := projectLabel H (g • x)
  have hb : b ∈ supported A H := project_mem _ _
  by_contra hn
  have hb' : b ≠ g • x := fun h => hn (h ▸ hb)
  have hb'' : b ≠ g • y := by
    intro h
    apply hne
    exact h.trans (project_id (h ▸ hb)).symm
  have hlt (p : G) (h : p ∈ P) : d (p • a) (g⁻¹ • b) < n := by
    rw [← ht g,smul_inv_smul]
    have hc := c.stable g hg _ (c.stable p (hp h) a (c.old (base_mem A H)))
    rcases c.split (c.stable _ hg _ hx.1) (c.stable _ hg _ hy.1) hc hne with h₁ | h₂
    · exact (label_lt h₁ hb').trans_le ((ht g _ _).trans_le (hx.2 p h))
    · exact (label_lt h₂ hb'').trans_le ((ht g _ _).trans_le (hy.2 p h))
  have hpos := hlt 1 P.one_mem
  have hl : n ≤ n-1 := Nat.find_min' hex ⟨_,c.stable _ (L.inv_mem hg) _ (c.old hb),
    fun p h => by have := hlt p h; omega⟩
  omega

lemma Cluster.project_fixed {p : G} (hp : p ∈ H) (hx : p • x = x) :
    p • projectLabel H x = projectLabel H x := by
  have ht : p • projectLabel H x ∈ supported A H :=
    supported_move hp (project_mem H x) (c.move _ _)
  conv_lhs => rw [← project_id ht]
  apply project_agree.mpr
  intro i hi
  have he := congrArg Subtype.val hx
  rw [c.move] at he
  rw [c.move,Set.mem_smul_set_iff_inv_smul_mem,project_on x (active_move (H.inv_mem hp) hi)]
  rw [← Set.mem_smul_set_iff_inv_smul_mem,he]

end Stability.Cuts

namespace Stability.Cuts
open OMA.S_mo_231710
open scoped Pointwise

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E} {H L P : Subgroup G}
    [MulAction G (AlmostEq A)] {C : Set (AlmostEq A)}

theorem Cluster.fixed (c : Cluster H L C) (hp : P ≤ L)
    (u : AlmostEq A) (hu : ∀ p ∈ P, p • u = u) :
    ∃ w ∈ C, ∀ p ∈ P, p • w = w := by
  obtain ⟨Z,⟨x,hx⟩,hZ,hinv,h⟩ := c.center hp u hu
  by_cases he : ∀ y ∈ Z, x = y
  · exact ⟨x,hZ hx,fun p h => (he _ (hinv p h x hx)).symm⟩
  push Not at he
  obtain ⟨y,hy,hne⟩ := he
  obtain ⟨g,hg,hd⟩ := c.separate (hZ hx) (hZ hy) hne
  have hall (z : AlmostEq A) (hz : z ∈ Z) : g • z ∈ supported A H := by
    by_cases he : projectLabel H (g • z) = projectLabel H (g • y)
    · exact h g hg z hz x hx (by rw [he]; exact hd.symm)
    exact h g hg z hz y hy he
  have hxy : g • x ≠ g • y := (MulAction.injective g).ne hne
  obtain ⟨i,hi⟩ := Set.symmDiff_nonempty.mpr (Subtype.val_injective.ne hxy)
  have aux (a b : AlmostEq A) (ha : a ∈ Z) (hb : b ∈ Z) (j : E)
      (hj : j ∈ symmDiff (g • a).val (g • b).val) : j ∈ active H A := by
    by_contra hn
    have ha' := agree_off (hall a ha) hn
    have hb' := agree_off (hall b hb) hn
    rw [Set.mem_symmDiff] at hj
    clear * - ha' hb' hj
    tauto
  refine ⟨g⁻¹ • projectLabel H (g • u),c.stable _ (L.inv_mem hg) _ (c.old (project_mem _ _)),?_⟩
  intro p hP
  let k := g*p*g⁻¹
  have hk : k ∈ H := by
    apply c.iso k (L.mul_mem (L.mul_mem hg (hp hP)) (L.inv_mem hg)) i (aux x y hx hy i hi)
    apply aux _ _ (hinv p hP x hx) (hinv p hP y hy)
    have he (w : AlmostEq A) : g • p • w = k • g • w := by
      simp only [k,mul_smul,inv_smul_smul]
    rw [he x,he y,c.move k,c.move k,Set.mem_symmDiff,Set.smul_mem_smul_set_iff,
      Set.smul_mem_smul_set_iff]
    exact hi
  have hu' : k • g • u = g • u := by simp only [k,mul_smul,inv_smul_smul,hu p hP]
  apply MulAction.injective g
  change g • p • g⁻¹ • projectLabel H (g • u) = g • g⁻¹ • projectLabel H (g • u)
  rw [smul_inv_smul,← mul_smul,← mul_smul]
  exact c.project_fixed hk hu'

end Stability.Cuts

namespace Stability.Cuts
open OMA.S_mo_231710 SimpleGraph
open scoped Pointwise

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E} {H L B K : Subgroup G}
    {T : SimpleGraph (AlmostEq A)}

lemma Cluster.retract [MulAction G (AlmostEq A)] {C : Set (AlmostEq A)} (c : Cluster H L C) :
    ∃ q : AlmostEq A → C, (∀ x ∈ C, (q x).val = x) ∧
      ∀ g ∈ L, ∀ x, (q (g • x)).val = g • (q x).val := by
  classical
  let act : MulAction L C := {
    smul := fun g x => ⟨g.val • x.val,c.stable _ g.property _ x.property⟩
    one_smul := fun x => Subtype.ext (one_smul G x.val)
    mul_smul := fun g k x => Subtype.ext (mul_smul g.val k.val x.val)
  }
  have hf (x : AlmostEq A) : ∃ y : C, ∀ g : L, g • x = x → g • y = y := by
    let P := L ⊓ MulAction.stabilizer G x
    obtain ⟨y,hy,h⟩ := c.fixed (show P ≤ L from inf_le_left) x (fun _ hp => hp.2)
    exact ⟨⟨y,hy⟩,fun g hg => Subtype.ext (h g.val ⟨g.property,hg⟩)⟩
  obtain ⟨p,hp⟩ := choose_equivariant hf
  let q (x : AlmostEq A) : C := if h : x ∈ C then ⟨x,h⟩ else p x
  have hid (x : AlmostEq A) (h : x ∈ C) : (q x).val = x := by simp [q,h]
  refine ⟨q,hid,fun g hg x => ?_⟩
  by_cases h : x ∈ C
  · rw [hid _ (c.stable _ hg _ h),hid _ h]
  have hn : g • x ∉ C := fun hh => h (by simpa using c.stable _ (L.inv_mem hg) _ hh)
  simp only [q,dif_neg h,dif_neg hn]
  exact congrArg Subtype.val (hp ⟨g,hg⟩ x)

variable (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
include ha

lemma Segment.cluster (h : Segment A H T) (hh : GoodOver A B H) (K : Subgroup G) :
    letI := vertexAction ha
    Cluster H (componentGroup K T (baseLabel A)) {x | (copies K T).Reachable (baseLabel A) x} := by
  let := vertexAction ha
  have old (x : AlmostEq A) (hx : x ∈ supported A H) :
      (copies K T).Reachable (baseLabel A) x :=
    (h.paths _ _ (base_mem A H) hx).mono (le_copies K T)
  refine ⟨fun _ _ => rfl,h.component_separated ha hh K,fun _ => old _,
    fun _ hg _ hx => hg.2.trans (copies_reach hg.1 hx),?_⟩
  intro x hx
  change (copies K T).Reachable _ _ at hx
  rw [reachable_iff_reflTransGen] at hx
  induction hx with
  | refl => exact .refl
  | tail hx he ih =>
    obtain ⟨g,hg,u,v,hu,rfl,rfl⟩ := he
    refine ih.tail ⟨g,⟨hg,((reachable_iff_reflTransGen _ _).mpr hx).trans
      (copies_reach hg (old u (h.ends _ _ hu)).symm)⟩,?_,?_⟩
    · unfold inFibre
      rw [inv_smul_smul]; exact h.ends _ _ hu
    · unfold inFibre
      rw [inv_smul_smul]; exact h.ends _ _ hu.symm

theorem Segment.component_extension (h : Segment A H T) (hh : GoodOver A B H)
    (hk : H ≤ K) :
    letI := vertexAction ha
    let L := componentGroup K T (baseLabel A)
    ∃ U, T ≤ U ∧ Segment A L U := by
  let := vertexAction ha
  let a := baseLabel A
  let L := componentGroup K T a
  let Y := copies K T
  let C := {x | Y.Reachable a x}
  have c : Cluster H L C := h.cluster ha hh K
  have hl : H ≤ L := (h.component_bounds ha hk).1
  have hc (x : AlmostEq A) (hx : x ∈ C) : x ∈ supported A L := by
    obtain ⟨g,hg,u,hu,rfl⟩ := (h.component_description ha K _).mp hx
    exact supported_move hg (supported_mono hl hu) rfl
  obtain ⟨q,hq,he⟩ := c.retract
  have hi : Function.LeftInverse q Subtype.val := fun x => Subtype.ext (hq _ x.property)
  have hY : (Y.induce C).IsTree := by
    let b : C := ⟨a,Reachable.rfl⟩
    have hr (x : AlmostEq A) (hx : Y.Reachable a x) : (Y.induce C).Reachable b (q x) := by
      rw [reachable_iff_reflTransGen] at hx
      induction hx with
      | refl => rw [show q a = b from hi b]
      | @tail u v hu hv ih =>
        apply ih.trans
        apply Adj.reachable
        change Y.Adj (q u).val (q v).val
        have hs : Y.Reachable a u := (reachable_iff_reflTransGen _ _).mpr hu
        rw [hq u hs,hq v (hs.trans hv.reachable)]
        exact hv
    have reach (x : C) : (Y.induce C).Reachable b x := by
      simpa only [hi x] using hr x.val x.property
    have : Nonempty C := ⟨b⟩
    exact ⟨⟨fun x y => (reach x).symm.trans (reach y)⟩,(h.copies_forest ha hh K).induce C⟩
  let R := attach (Y.induce C) Subtype.val q
  let W := supported A L
  let U : SimpleGraph (AlmostEq A) := {
    Adj x y := x ∈ W ∧ y ∈ W ∧ R.Adj x y
    symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
    loopless := ⟨fun _ h => h.2.2.ne rfl⟩
  }
  have lift (x y : AlmostEq A) (hx : x ∈ C) (hy : y ∈ C) (hxy : Y.Adj x y) :
      U.Adj x y := by
    refine ⟨hc _ hx,hc _ hy,hxy.ne,.inr (.inr ⟨(hq _ hx).symm,(hq _ hy).symm,?_⟩)⟩
    change Y.Adj (q x).val (q y).val
    rwa [hq x hx,hq y hy]
  have path (x : AlmostEq A) (hx : x ∈ W) : U.Reachable x a := by
    have h₁ : U.Reachable x (q x).val := by
      by_cases e : x = (q x).val
      · exact e ▸ (Reachable.rfl : U.Reachable x x)
      exact Adj.reachable ⟨hx,hc _ (q x).property,e,.inl rfl⟩
    have h₂ : U.Reachable a (q x).val := by
      have hr : Y.Reachable a (q x).val := (q x).property
      rw [reachable_iff_reflTransGen] at hr
      generalize (q x).val = y at hr ⊢
      induction hr with
      | refl => exact .rfl
      | tail hr hxy ih =>
        have hs : Y.Reachable a _ := (reachable_iff_reflTransGen _ _).mpr hr
        exact ih.trans (lift _ _ hs (hs.trans hxy.reachable) hxy).reachable
    exact h₁.trans h₂.symm
  refine ⟨U,fun x y hxy => lift x y (c.old (h.ends _ _ hxy)) (c.old (h.ends _ _ hxy.symm))
    (le_copies K T hxy),⟨IsAcyclic.anti (G' := R) (fun _ _ h => h.2.2)
      (attach_tree hY hi).isAcyclic,fun _ _ h => h.1,
      fun x y hx hy => (path x hx).trans (path y hy).symm,?_⟩⟩
  intro g hg x y u v hu hv hxy
  rw [show u = g • x from Subtype.ext hu,show v = g • y from Subtype.ext hv]
  refine ⟨supported_move hg hxy.1 rfl,supported_move hg hxy.2.1 rfl,
    (MulAction.injective g).ne hxy.2.2.ne,?_⟩
  rcases hxy.2.2.2 with h' | h' | ⟨h₁,h₂,h₃⟩
  · left; rw [he _ hg,← h']
  · right; left; rw [he _ hg,← h']
  · refine .inr (.inr ⟨by rw [he _ hg,← h₁],by rw [he _ hg,← h₂],?_⟩)
    change Y.Adj (q (g • x)).val (q (g • y)).val
    rw [he _ hg,he _ hg]
    exact copies_move hg.1 h₃

end Stability.Cuts

namespace Stability.Cuts
open scoped Pointwise

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E} {B H L M N K : Subgroup G}

def Spans (A : Set E) (H L : Subgroup G) :=
  ∀ x ∈ active L A, ∃ i ∈ active H A, ∃ g ∈ L, g • i = x

lemma Spans.trans (h : Spans A H L) (k : Spans A L M) (hl : L ≤ M) : Spans A H M := by
  intro x hx
  obtain ⟨i,hi,g,hg,rfl⟩ := k x hx
  obtain ⟨j,hj,p,hp,rfl⟩ := h i hi
  exact ⟨j,hj,g*p,M.mul_mem hg (hl hp),mul_smul _ _ _⟩

lemma Spans.adjoin (h : Spans A H L) {S : Set G}
    (hm : M = Subgroup.closure ((L : Set G) ∪ S))
    (hf : ∀ x ∈ ⋃ g ∈ S, symmDiff (g • A) A, ∃ i ∈ active H A, ∃ g ∈ M, g • i = x) :
    Spans A H M := by
  have hl : L ≤ M := fun _ hx => hm.symm.le (Subgroup.subset_closure (.inl hx))
  intro x hx
  obtain ⟨i,hi,g,hg,rfl⟩ := active_span A L hm x hx
  have ht : ∃ j ∈ active H A, ∃ p ∈ M, p • j = i := by
    rcases hi with hi | hi
    · obtain ⟨j,hj,p,hp,rfl⟩ := h i hi
      exact ⟨j,hj,p,hl hp,rfl⟩
    · exact hf i hi
  obtain ⟨j,hj,p,hp,rfl⟩ := ht
  exact ⟨j,hj,g*p,M.mul_mem hg hp,mul_smul _ _ _⟩

lemma Over.join (h : Over B L) (k : Over B M) : Over B (L ⊔ M) := by
  obtain ⟨S,hS,rfl⟩ := h
  obtain ⟨U,hU,rfl⟩ := k
  exact ⟨S ∪ U,hS.union hU,by rw [← Subgroup.closure_union]; congr 1; ext; simp; tauto⟩

lemma Fits.join (h : Fits A B H L) (k : Fits A B H M) : Fits A B H (L ⊔ M) := by
  refine ⟨h.1.join k.1,h.2.1.trans le_sup_left,?_⟩
  apply Spans.adjoin (M := L ⊔ M) (L := L) (S := (M : Set G)) h.2.2
    (by rw [Subgroup.closure_union,Subgroup.closure_eq,Subgroup.closure_eq])
  intro x hx
  obtain ⟨g,hg,hx⟩ := Set.mem_iUnion₂.mp hx
  have hi : x ∈ active M A := by
    refine ⟨g⁻¹,M.inv_mem hg,?_⟩
    rw [Set.mem_symmDiff,Set.mem_smul_set_iff_inv_smul_mem] at hx
    clear * - hx
    tauto
  obtain ⟨i,h₁,p,hp,rfl⟩ := k.2.2 x hi
  exact ⟨i,h₁,p,(show M ≤ L ⊔ M from le_sup_right) hp,rfl⟩

abbrev Stages (A : Set E) (B H : Subgroup G) := {L : Subgroup G // Fits A B H L}

def envelope (A : Set E) (B H : Subgroup G) := ⨆ i : Stages A B H, i.val

lemma fit_self (hh : GoodOver A B H) : Fits A B H H :=
  ⟨hh.1,le_rfl,fun i hi => ⟨i,hi,1,H.one_mem,one_smul G i⟩⟩

lemma Fits.inside (h : Fits A B H L) : L ≤ envelope A B H :=
  le_iSup (fun i : Stages A B H => i.val) ⟨L,h⟩

lemma envelope_iso (hh : GoodOver A B H) :
    ∀ g ∈ envelope A B H, ∀ i ∈ active H A, g • i ∈ active H A → g ∈ H := by
  have : Nonempty (Stages A B H) := ⟨⟨_,fit_self hh⟩⟩
  have hd : Directed (· ≤ ·) (fun i : Stages A B H => i.val) :=
    fun i j => ⟨⟨_,i.property.join j.property⟩,le_sup_left,le_sup_right⟩
  intro g hg
  obtain ⟨i,hi⟩ := (Subgroup.mem_iSup_of_directed hd).mp hg
  exact hh.2 _ i.property.1 i.property.2.1 i.property.2.2 g hi

lemma inside_envelope (ha : ∀ g : G, (symmDiff (g • A) A).Finite)
    (hh : GoodOver A B H) (hl : L ≤ envelope A B H) (ho : Over L N)
    (hc : Spans A H N) : N ≤ envelope A B H := by
  let I := Stages A B H
  have : Nonempty I := ⟨⟨_,fit_self hh⟩⟩
  obtain ⟨S,hS,hn⟩ := ho
  let F (i : I) := Subgroup.closure ((i.val : Set G) ∪ S)
  have hm (i j : I) (h : i.val ≤ j.val) : F i ≤ F j :=
    Subgroup.closure_mono (Set.union_subset_union_left _ (fun _ hx => h hx))
  have hd : Directed (· ≤ ·) F := fun i j =>
    ⟨⟨_,i.property.join j.property⟩,hm _ _ le_sup_left,hm _ _ le_sup_right⟩
  have hle : N ≤ iSup F := by
    rw [hn]
    apply (Subgroup.closure_le _).mpr
    have ht : envelope A B H ≤ iSup F := by
      apply iSup_le
      intro i
      exact le_trans (show i.val ≤ F i from fun _ h => Subgroup.subset_closure (.inl h))
        (le_iSup F i)
    rintro g (h | h)
    · exact ht (hl h)
    exact (Subgroup.mem_iSup_of_directed hd).mpr
      ⟨⟨_,fit_self hh⟩,Subgroup.subset_closure (.inr h)⟩
  let D := ⋃ g ∈ S, symmDiff (g • A) A
  have aux (d : Set E) (hf : d.Finite) (hs : d ⊆ D) :
      ∃ i : I, ∀ x ∈ d, ∃ j ∈ active H A, ∃ g ∈ F i, g • j = x := by
    induction d, hf using Set.Finite.induction_on with
    | empty => exact ⟨⟨_,fit_self hh⟩,by simp⟩
    | @insert x d _ _ ih =>
      obtain ⟨i,hi⟩ := ih (fun _ h => hs (.inr h))
      obtain ⟨g,hg,hx⟩ := Set.mem_iUnion₂.mp (hs (.inl rfl))
      have hg' : g ∈ N := hn.symm.le (Subgroup.subset_closure (.inr hg))
      have hx' : x ∈ active N A := by
        refine ⟨g⁻¹,N.inv_mem hg',?_⟩
        rw [Set.mem_symmDiff,Set.mem_smul_set_iff_inv_smul_mem] at hx
        clear * - hx
        tauto
      obtain ⟨j,hj,p,hp,he⟩ := hc x hx'
      obtain ⟨k,hk⟩ := (Subgroup.mem_iSup_of_directed hd).mp (hle hp)
      obtain ⟨l,hil,hkl⟩ := hd i k
      refine ⟨l,?_⟩
      rintro y (rfl | hy)
      · exact ⟨j,hj,p,hkl hk,he⟩
      obtain ⟨a,ha,b,hb,hc⟩ := hi y hy
      exact ⟨a,ha,b,hil hb,hc⟩
  obtain ⟨i,hi⟩ := aux D (hS.biUnion fun g _ => ha g) (Set.Subset.refl _)
  have hfit : Fits A B H (F i) := by
    have h₁ : i.val ≤ F i := fun _ h => Subgroup.subset_closure (.inl h)
    refine ⟨?_,i.property.2.1.trans h₁,Spans.adjoin i.property.2.2 rfl hi⟩
    obtain ⟨U,hU,hu⟩ := i.property.1
    refine ⟨U ∪ S,hU.union hS,?_⟩
    unfold F
    rw [Subgroup.closure_union,Subgroup.closure_eq,hu,← Subgroup.closure_union,Set.union_assoc]
  rw [hn]
  apply (Subgroup.closure_le _).mpr
  exact Set.union_subset (fun _ h => hl h)
    (fun _ h => hfit.inside (Subgroup.subset_closure (.inr h)))

end Stability.Cuts

namespace Stability.Cuts
open scoped Pointwise
open SimpleGraph OMA.S_mo_231710

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E} {B H K L M : Subgroup G}
    {T : SimpleGraph (AlmostEq A)}

lemma Spans.separated (h : Spans A H L) (hl : L ≤ M)
    (hi : ∀ g ∈ M, ∀ i ∈ active H A, g • i ∈ active H A → g ∈ H) (hh : H ≤ L) :
    ∀ g ∈ M, ∀ i ∈ active L A, g • i ∈ active L A → g ∈ L := by
  intro g hg i hx hy
  obtain ⟨j,hj,p,hp,rfl⟩ := h i hx
  obtain ⟨k,hk,q,hq,he⟩ := h _ hy
  have h₀ : q⁻¹ * (g*p) ∈ H :=
    hi _ (M.mul_mem (M.inv_mem (hl hq)) (M.mul_mem hg (hl hp))) _ hj
      (by rw [mul_smul,mul_smul,← he,inv_smul_smul]; exact hk)
  have h₁ : g*p ∈ L := by simpa using L.mul_mem hq (hh h₀)
  simpa using L.mul_mem h₁ (L.inv_mem hp)

lemma maximal_span (hh : H ≤ M) (ht : Segment A H T) :
    ∃ (L : Subgroup G) (U : SimpleGraph (AlmostEq A)),
      H ≤ L ∧ T ≤ U ∧ L ≤ M ∧ Spans A H L ∧ Segment A L U ∧
      ∀ (N : Subgroup G) (V : SimpleGraph (AlmostEq A)),
        L ≤ N → N ≤ M → Spans A H N → Segment A N V → U ≤ V → N ≤ L := by
  let S : Set (Subgroup G × SimpleGraph (AlmostEq A)) :=
    {z | z.1 ≤ M ∧ Spans A H z.1 ∧ Segment A z.1 z.2}
  have h0 : (H,T) ∈ S := ⟨hh,fun i hi => ⟨i,hi,1,H.one_mem,one_smul G i⟩,ht⟩
  have hup (c : Set (Subgroup G × SimpleGraph (AlmostEq A))) (hs : c ⊆ S)
      (hc : IsChain (· ≤ ·) c) (z : Subgroup G × SimpleGraph (AlmostEq A)) (hz : z ∈ c) :
      ∃ w ∈ S, ∀ y ∈ c, y ≤ w := by
    let L (i : c) := i.val.1
    let R (i : c) := i.val.2
    have : Nonempty c := ⟨⟨z,hz⟩⟩
    have hd (i j : c) : ∃ k : c, i.val ≤ k.val ∧ j.val ≤ k.val := by
      obtain ⟨k,hk,hi,hj⟩ := hc.directedOn i.val i.property j.val j.property
      exact ⟨⟨k,hk⟩,hi,hj⟩
    have hl : Directed (· ≤ ·) L := by
      intro i j
      obtain ⟨k,hi,hj⟩ := hd i j
      exact ⟨k,hi.1,hj.1⟩
    have hr : Directed (· ≤ ·) R := by
      intro i j
      obtain ⟨k,hi,hj⟩ := hd i j
      exact ⟨k,hi.2,hj.2⟩
    have both (i j : c) : ∃ k, L i ≤ L k ∧ R j ≤ R k := by
      obtain ⟨k,hi,hj⟩ := hd i j
      exact ⟨k,hi.1,hj.2⟩
    have hspan : Spans A H (iSup L) := by
      intro x hx
      obtain ⟨j,hj⟩ := active_sup hl hx
      obtain ⟨i,hi,g,hg,he⟩ := (hs j.property).2.1 x hj
      exact ⟨i,hi,g,(show L j ≤ iSup L from le_iSup L j) hg,he⟩
    exact ⟨(iSup L,iSup R),⟨iSup_le (fun i => (hs i.property).1),hspan,
      Segment.sup hl hr both (fun i => (hs i.property).2.2)⟩,
      fun y hy => ⟨le_iSup L ⟨y,hy⟩,le_iSup R ⟨y,hy⟩⟩⟩
  obtain ⟨⟨L,U⟩,h,hs,hmax⟩ := zorn_le_nonempty₀ S hup _ h0
  exact ⟨L,U,h.1,h.2,hs.1,hs.2.1,hs.2.2,fun N V hl hm hc hv hu =>
    (@hmax (N,V) ⟨hm,hc,hv⟩ ⟨hl,hu⟩).1⟩

def Apart (A : Set E) (L K : Subgroup G) :=
  ∀ g ∈ K, ∀ x ∈ supported A L, ∀ y ∈ supported A L, y.val = g • x.val → g ∈ L

theorem Segment.apart (ht : Segment A H T) (hh : GoodOver A B H) (hk : H ≤ K)
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite) :
    ∃ (L : Subgroup G) (U : SimpleGraph (AlmostEq A)),
      H ≤ L ∧ L ≤ K ∧ Spans A H L ∧ GoodOver A L L ∧
      T ≤ U ∧ Segment A L U ∧ Apart A L K := by
  let := vertexAction ha
  let M := envelope A B H ⊓ K
  have hm : H ≤ M := le_inf (fit_self hh).inside hk
  obtain ⟨L,U,hl,htu,hs,hspan,hu,hmax⟩ := maximal_span hm ht
  have hin (N : Subgroup G) (ho : Over L N) (hc : Spans A L N) :
      N ≤ envelope A B H :=
    inside_envelope (fun g => ha g.val g.property) hh (hs.trans inf_le_left) ho
      (hspan.trans hc ho.le)
  have hgood : GoodOver A L L := by
    refine ⟨Over.self _,fun N ho _ hc g hg => ?_⟩
    exact hspan.separated (hs.trans inf_le_left) (envelope_iso hh) hl g (hin N ho hc hg)
  refine ⟨L,U,hl,hs.trans inf_le_right,hspan,hgood,htu,hu,?_⟩
  let a := baseLabel A
  let N := componentGroup M U a
  obtain ⟨hn,hn'⟩ := hu.component_bounds ha hs
  obtain ⟨V,hv,hV⟩ := hu.component_extension ha hgood hs
  have hcover : Spans A H N := hspan.trans (hu.component_support ha M) hn
  have hnL : N ≤ L := hmax N V hn hn' hcover hV hv
  intro g hg x hx y hy he
  obtain ⟨P,hp,hgp⟩ := (fit_self hgood).enlarge hy hx he
  have hgm : g ∈ M := ⟨hin P hp.1 hp.2.2 hgp,hg⟩
  have h₁ := (hu.paths a y (base_mem _ _) hy).mono (le_copies M U)
  have h₂ := (hu.paths x a hx (base_mem _ _)).mono (le_copies M U)
  rw [show y = g • x from Subtype.ext he] at h₁
  exact hnL ⟨hgm,h₁.trans (copies_reach hgm h₂)⟩

theorem apart_suffices (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (he : ∀ H K, GoodOver A B H → GoodOver A B K → ∀ L, H ≤ L → L < K →
      Spans A H L → GoodOver A L L → Apart A L K →
      ∀ U, Segment A L U → ∃ V, U ≤ V ∧ Segment A K V) : Expand A B := by
  intro H K hh hk hle T ht
  obtain ⟨L,U,hl,hs,hc,hg,hu,ht',hap⟩ := ht.apart hh hle ha
  rcases hs.eq_or_lt with rfl | hlt
  · exact ⟨U,hu,ht'⟩
  obtain ⟨V,hv,hV⟩ := he H K hh hk L hl hlt hc hg hap U ht'
  exact ⟨V,hu.trans hv,hV⟩

end Stability.Cuts

namespace Stability.Cuts
open OMA.S_mo_231710

theorem apart_reduction {E : Type*} [TopologicalSpace E] [DiscreteTopology E]
    {G : Subgroup (Equiv.Perm E)} {A : Set E}
    (hc : ∀ i : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p i = i})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (e : E)
    (he : ∀ w : AlmostEq A, active (MulAction.stabilizer G e) w.val = ∅ →
      ∀ B : Subgroup G, MulAction.stabilizer G e ≤ B → B ≠ ⊤ → Isolated w.val B →
      ∀ H K, GoodOver w.val B H → GoodOver w.val B K → ∀ L, H ≤ L → L < K →
        Spans w.val H L → GoodOver w.val L L → Apart w.val L K →
        ∀ U, Segment w.val L U → ∃ V, U ≤ V ∧ Segment w.val K V) : HasTree G A := by
  apply relative_reduction hc ha e
  intro w hw B hb hn hi
  exact apart_suffices (fun g hg => diff_finite (A := A) ⟨_,image_finite ha g hg w⟩ w)
    (he w hw B hb hn hi)

end Stability.Cuts

namespace Stability.Cuts
open SimpleGraph
open scoped Pointwise

variable {V : Type*} {Y : SimpleGraph V} {R : SimpleGraph (Set V)}
    {p : Set V → Set V → V}

def piece (Y : SimpleGraph V) (x : V) := {y | Y.Reachable x y}

lemma piece_self (Y : SimpleGraph V) (x : V) : x ∈ piece Y x := Reachable.rfl

lemma piece_eq {x y : V} : piece Y x = piece Y y ↔ Y.Reachable x y := by
  constructor
  · intro h
    exact show y ∈ piece Y x from h.symm ▸ piece_self Y y
  intro h
  exact Set.ext fun _ => ⟨h.symm.trans, h.trans⟩

def expandForest (Y : SimpleGraph V) (R : SimpleGraph (Set V))
    (p : Set V → Set V → V) : SimpleGraph V where
  Adj x y := Y.Adj x y ∨ (R.Adj (piece Y x) (piece Y y) ∧
    x = p (piece Y x) (piece Y y) ∧ y = p (piece Y y) (piece Y x))
  symm := ⟨by
    rintro x y (h | ⟨h,hx,hy⟩)
    · exact .inl h.symm
    exact .inr ⟨h.symm,hy,hx⟩⟩
  loopless := ⟨by
    rintro x (h | h)
    · exact h.ne rfl
    exact h.1.ne rfl⟩

lemma expand_le (Y : SimpleGraph V) (R : SimpleGraph (Set V)) (p : Set V → Set V → V) :
    Y ≤ expandForest Y R p := fun _ _ h => .inl h

lemma expand_bridge (hr : R.IsAcyclic) {x y : V}
    (h : R.Adj (piece Y x) (piece Y y))
    (hx : x = p (piece Y x) (piece Y y)) (hy : y = p (piece Y y) (piece Y x)) :
    (expandForest Y R p).IsBridge s(x,y) := by
  have hb := isAcyclic_iff_forall_adj_isBridge.mp hr h
  rw [isBridge_iff] at hb ⊢
  intro he
  apply hb
  refine project_reachable (piece Y) ?_ he
  intro a b hab
  obtain ⟨had,hne⟩ := deleteEdges_adj.mp hab
  rcases had with h' | ⟨h',ha,hb'⟩
  · rw [piece_eq.mpr h'.reachable]
  apply Adj.reachable
  refine deleteEdges_adj.mpr ⟨h',fun hh => hne ?_⟩
  rw [Set.mem_singleton_iff,Sym2.eq_iff] at hh ⊢
  rcases hh with ⟨he,hf⟩ | ⟨he,hf⟩ <;> rw [he,hf] at ha hb'
  · exact .inl ⟨ha.trans hx.symm,hb'.trans hy.symm⟩
  exact .inr ⟨ha.trans hy.symm,hb'.trans hx.symm⟩

theorem expand_acyclic (hy : Y.IsAcyclic) (hr : R.IsAcyclic) (p : Set V → Set V → V) :
    (expandForest Y R p).IsAcyclic := by
  intro x w hw
  have he : ∀ e ∈ w.edges, e ∈ Y.edgeSet := by
    rintro ⟨a,b⟩ h
    have ha : (expandForest Y R p).Adj a b := w.edges_subset_edgeSet h
    rcases ha with ha | ⟨ha,h₁,h₂⟩
    · exact ha
    exact ((expand_bridge hr ha h₁ h₂).notMem_edges_of_isCycle hw h).elim
  exact hy (w.transfer Y he) (hw.transfer he)

lemma expand_paths (hp : ∀ a b, R.Adj a b → piece Y (p a b) = a)
    {x y : V} (h : R.Reachable (piece Y x) (piece Y y)) :
    (expandForest Y R p).Reachable x y := by
  let T := expandForest Y R p
  have within (a b : V) (he : piece Y a = piece Y b) : T.Reachable a b :=
    (piece_eq.mp he).mono (expand_le _ _ _)
  rw [reachable_iff_reflTransGen] at h
  generalize hu : piece Y y = u at h
  induction h generalizing y with
  | refl => exact within x y hu.symm
  | @tail a b _ hab ih =>
    have ha := hp a b hab
    have hb := hp b a hab.symm
    have he : T.Adj (p a b) (p b a) := by
      right
      rw [ha,hb]
      exact ⟨hab,rfl,rfl⟩
    exact (ih ha).trans (he.reachable.trans (within _ _ (hb.trans hu.symm)))

variable {P : Type*} [Group P] [MulAction P V] {K : Subgroup P} {W : Set V}

structure Skeleton (K : Subgroup P) (W : Set V) (Y : SimpleGraph V)
    (R : SimpleGraph (Set V)) : Prop where
  forest : R.IsAcyclic
  ends : ∀ a b, R.Adj a b → ∃ x ∈ W, piece Y x = a
  paths : ∀ x y, x ∈ W → y ∈ W → R.Reachable (piece Y x) (piece Y y)
  move : ∀ g ∈ K, ∀ a b, R.Adj a b → R.Adj (g • a) (g • b)

lemma piece_move (hi : ∀ g ∈ K, ∀ x y, Y.Adj x y → Y.Adj (g • x) (g • y))
    (g : P) (hg : g ∈ K) (x : V) : piece Y (g • x) = g • piece Y x := by
  ext y
  obtain ⟨z,rfl⟩ := MulAction.surjective g y
  rw [Set.smul_mem_smul_set_iff]
  change Y.Reachable _ _ ↔ Y.Reachable _ _
  constructor
  · intro h
    simpa using project_reachable (g⁻¹ • ·) (T := Y)
      (fun a b ha => (hi _ (K.inv_mem hg) a b ha).reachable) h
  exact project_reachable (g • ·) (fun a b ha => (hi g hg a b ha).reachable)

lemma piece_supported (he : ∀ x y, Y.Adj x y → x ∈ W)
    {x y : V} (hx : x ∈ W) (hy : y ∈ piece Y x) : y ∈ W := by
  change Y.Reachable x y at hy
  rw [reachable_iff_reflTransGen] at hy
  rcases hy.cases_tail with rfl | ⟨_,_,h⟩
  · exact hx
  exact he _ _ h.symm

theorem Skeleton.expand (s : Skeleton K W Y R) (hy : Y.IsAcyclic)
    (he : ∀ x y, Y.Adj x y → x ∈ W)
    (hi : ∀ g ∈ K, ∀ x y, Y.Adj x y → Y.Adj (g • x) (g • y))
    (hp : ∀ a b, R.Adj a b → p a b ∈ a)
    (hm : ∀ g ∈ K, ∀ a b, R.Adj a b → p (g • a) (g • b) = g • p a b) :
    ∃ T : SimpleGraph V, Y ≤ T ∧ T.IsAcyclic ∧ (∀ x y, T.Adj x y → x ∈ W) ∧
      (∀ x y, x ∈ W → y ∈ W → T.Reachable x y) ∧
      ∀ g ∈ K, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y) := by
  have hq (a b : Set V) (h : R.Adj a b) : piece Y (p a b) = a := by
    obtain ⟨x,_,rfl⟩ := s.ends _ _ h
    exact (piece_eq.mpr (hp _ _ h)).symm
  refine ⟨expandForest Y R p,expand_le _ _ _,expand_acyclic hy s.forest p,?_,
    fun x y hx hy => expand_paths hq (s.paths x y hx hy),?_⟩
  · rintro x y (h | ⟨h,_,_⟩)
    · exact he _ _ h
    obtain ⟨a,ha,hx⟩ := s.ends _ _ h
    exact piece_supported he ha (piece_eq.mp hx)
  rintro g hg x y (h | ⟨h,hx,hy⟩)
  · exact .inl (hi g hg x y h)
  right
  rw [piece_move hi g hg,piece_move hi g hg,hm g hg _ _ h,hm g hg _ _ h.symm]
  exact ⟨s.move g hg _ _ h,congrArg (g • ·) hx,congrArg (g • ·) hy⟩

end Stability.Cuts

namespace Stability.Cuts
open OMA.S_mo_231710
open scoped Pointwise

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E}
    {C D : Set (AlmostEq A)}

def LabelBox (C : Set (AlmostEq A)) :=
  ∃ (x : AlmostEq A) (S : Set E), ∀ y : AlmostEq A,
    y ∈ C ↔ symmDiff y.val x.val ⊆ S

lemma LabelBox.single (x : AlmostEq A) : LabelBox {x} := by
  refine ⟨x,∅,fun y => ?_⟩
  simp
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

lemma LabelBox.support (L : Subgroup G) : LabelBox (supported A L) :=
  ⟨baseLabel A,active L A,fun _ => Iff.rfl⟩

lemma LabelBox.move [MulAction G (AlmostEq A)]
    (hm : ∀ (g : G) (x : AlmostEq A), (g • x).val = g • x.val)
    (h : LabelBox C) (g : G) : LabelBox (g • C) := by
  obtain ⟨x,S,hx⟩ := h
  refine ⟨g • x,g • S,fun y => ?_⟩
  obtain ⟨z,rfl⟩ := MulAction.surjective g y
  rw [Set.smul_mem_smul_set_iff,hx,hm,hm]
  change _ ↔ symmDiff (⇑g.val '' z.val) (⇑g.val '' x.val) ⊆ _
  rw [← Set.image_symmDiff g.val.injective]
  exact (Set.image_subset_image_iff g.val.injective).symm

def conflicts (C D : Set (AlmostEq A)) :=
  {i | ∀ x ∈ C, ∀ y ∈ D, i ∈ symmDiff x.val y.val}

lemma LabelBox.sep (hc : LabelBox C) (hd : LabelBox D) (hne : Disjoint C D) :
    (conflicts C D).Nonempty ∧ (conflicts C D).Finite := by
  obtain ⟨x,S,hx⟩ := hc
  obtain ⟨y,T,hy⟩ := hd
  have h₁ : x ∈ C := (hx x).mpr (by simp)
  have h₂ : y ∈ D := (hy y).mpr (by simp)
  refine ⟨?_,(diff_finite x y).subset fun _ h => h x h₁ y h₂⟩
  let z : AlmostEq A := ⟨restrictTo x.val S y.val,diff_trans
    ((diff_finite y x).subset ((restrict_sub _ _ _).trans Set.inter_subset_left)) x.property⟩
  have hz : z ∈ C := (hx z).mpr ((restrict_sub _ _ _).trans Set.inter_subset_right)
  have hn : ¬ symmDiff z.val y.val ⊆ T :=
    fun h => Set.disjoint_left.mp hne hz ((hy z).mpr h)
  obtain ⟨i,hi,ht⟩ := Set.not_subset.mp hn
  change i ∈ symmDiff (restrictTo x.val S y.val) y.val at hi
  simp only [restrictTo,Set.mem_symmDiff,Set.mem_union,Set.mem_inter_iff,Set.mem_sdiff] at hi
  have hs : i ∉ S := by tauto
  refine ⟨i,fun u hu v hv => ?_⟩
  have hu' : i ∉ symmDiff u.val x.val := fun h => hs ((hx u).mp hu h)
  have hv' : i ∉ symmDiff v.val y.val := fun h => ht ((hy v).mp hv h)
  rw [Set.mem_symmDiff] at hu' hv' ⊢
  clear * - hi hu' hv'
  tauto

lemma conflict_move [MulAction G (AlmostEq A)]
    (hm : ∀ (g : G) (x : AlmostEq A), (g • x).val = g • x.val)
    {g : G} (hc : g • C = C) (hd : g • D = D)
    {i : E} (hi : i ∈ conflicts C D) : g • i ∈ conflicts C D := by
  intro x hx y hy
  obtain ⟨x,rfl⟩ := MulAction.surjective g x
  obtain ⟨y,rfl⟩ := MulAction.surjective g y
  rw [← hc,Set.smul_mem_smul_set_iff] at hx
  rw [← hd,Set.smul_mem_smul_set_iff] at hy
  rw [hm,hm,Set.mem_symmDiff,Set.smul_mem_smul_set_iff,Set.smul_mem_smul_set_iff]
  exact hi x hx y hy

lemma LabelBox.fixed_union [MulAction G (AlmostEq A)]
    (hm : ∀ (g : G) (x : AlmostEq A), (g • x).val = g • x.val)
    (hc : LabelBox C) (P : Subgroup G) (hp : ∀ g ∈ P, g • C = C)
    (hf : ∀ x : AlmostEq A, {v | ∃ g ∈ P, g • x.val = v}.Finite) :
    ∃ u ∈ C, ∀ g ∈ P, g • u = u := by
  obtain ⟨x,S,hx⟩ := hc
  have h₀ : x ∈ C := (hx x).mpr (by simp)
  let O := {v | ∃ g ∈ P, g • x.val = v}
  let B := ⋃ v ∈ O, v
  have h₁ : x.val ⊆ B := fun _ h => Set.mem_iUnion₂.mpr
    ⟨x.val,⟨1,P.one_mem,one_smul G _⟩,h⟩
  have h₂ : symmDiff B x.val ⊆ ⋃ v ∈ O, symmDiff v x.val := by
    rintro i (⟨hi,hn⟩ | ⟨hi,hn⟩)
    · obtain ⟨v,hv,h⟩ := Set.mem_iUnion₂.mp hi
      exact Set.mem_iUnion₂.mpr ⟨v,hv,.inl ⟨h,hn⟩⟩
    exact (hn (h₁ hi)).elim
  have hb : (symmDiff B x.val).Finite := by
    apply Set.Finite.subset _ h₂
    apply (hf x).biUnion
    rintro _ ⟨g,_,rfl⟩
    rw [← hm]
    exact diff_finite _ _
  have hs : symmDiff B x.val ⊆ S := by
    apply h₂.trans
    apply Set.iUnion₂_subset
    rintro _ ⟨g,hg,rfl⟩
    rw [← hm]
    exact (hx _).mp (by rw [← hp g hg]; exact Set.smul_mem_smul_set h₀)
  have step (g : G) (hg : g ∈ P) (i : E) (hi : i ∈ B) : g • i ∈ B := by
    obtain ⟨_,⟨k,hk,rfl⟩,h⟩ := Set.mem_iUnion₂.mp hi
    exact Set.mem_iUnion₂.mpr ⟨_,⟨g*k,P.mul_mem hg hk,mul_smul _ _ _⟩,Set.smul_mem_smul_set h⟩
  refine ⟨⟨B,diff_trans hb x.property⟩,(hx _).mpr hs,fun g hg => ?_⟩
  apply Subtype.ext
  refine (hm g ⟨B,diff_trans hb x.property⟩).trans ?_
  change g • B = B
  ext i
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  exact ⟨fun h => by simpa using step g hg _ h,step _ (P.inv_mem hg) _⟩

theorem LabelBox.attachment [TopologicalSpace E] [DiscreteTopology E]
    (hc : ∀ i : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p i = i})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (hC : LabelBox C) (hD : LabelBox D) (h : Disjoint C D) :
    letI := vertexAction ha
    ∃ u ∈ C, ∀ g : G, g • C = C → g • D = D → g • u = u := by
  let := vertexAction ha
  let P := MulAction.stabilizer G C ⊓ MulAction.stabilizer G D
  obtain ⟨⟨i,hi⟩,hf⟩ := hC.sep hD h
  have finite (x : AlmostEq A) : {v | ∃ g ∈ P, g • x.val = v}.Finite := by
    apply (hf.biUnion (fun j _ => finite_fiber_images hc ha x i j)).subset
    rintro _ ⟨g,hg,rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨g • i,conflict_move (G := G) (g := g)
      (fun _ _ => rfl) hg.1 hg.2 hi,g,rfl,rfl⟩
  obtain ⟨u,hu,hf'⟩ := hC.fixed_union (fun _ _ => rfl) P (fun _ hg => hg.1) finite
  exact ⟨u,hu,fun g hg hk => hf' g ⟨hg,hk⟩⟩

end Stability.Cuts

namespace Stability.Cuts
open SimpleGraph OMA.S_mo_231710
open scoped Pointwise

section
variable {V P : Type*} [Group P] [MulAction P V] {K : Subgroup P}
    {R : SimpleGraph (Set V)}

lemma choose_attachments (v : V)
    (hi : ∀ g ∈ K, ∀ a b, R.Adj a b → R.Adj (g • a) (g • b))
    (hf : ∀ a b, R.Adj a b → ∃ u ∈ a, ∀ g : P, g • a = a → g • b = b → g • u = u) :
    ∃ p : Set V → Set V → V, (∀ a b, R.Adj a b → p a b ∈ a) ∧
      ∀ g ∈ K, ∀ a b, R.Adj a b → p (g • a) (g • b) = g • p a b := by
  let Z := Set V × Set V
  let s := MulAction.orbitRel K (Set V × Set V)
  let r (x : Z) := (Quotient.mk s x).out
  have hr (g : K) (x : Z) : r (g • x) = r x :=
    congrArg Quotient.out (show Quotient.mk s (g • x) = Quotient.mk s x from
      Quotient.sound ⟨g,rfl⟩)
  have ht (x : Z) : ∃ g : K, g • r x = x :=
    Quotient.exact (Quotient.out_eq (Quotient.mk s x)).symm
  choose t ht using ht
  have hw (x : Z) : ∃ u : V, R.Adj x.1 x.2 →
      u ∈ x.1 ∧ ∀ g : K, g • x = x → g.val • u = u := by
    by_cases h : R.Adj x.1 x.2
    · obtain ⟨u,hu,he⟩ := hf _ _ h
      exact ⟨u,fun _ => ⟨hu,fun g hg => he g.val (congrArg Prod.fst hg)
        (congrArg Prod.snd hg)⟩⟩
    exact ⟨v,fun h' => (h h').elim⟩
  choose w hw using hw
  have adj (x : Z) (hx : R.Adj x.1 x.2) : R.Adj (r x).1 (r x).2 := by
    have he : (t x)⁻¹ • x = r x := inv_smul_eq_iff.mpr (ht x).symm
    rw [← he]
    exact hi _ (K.inv_mem (t x).property) _ _ hx
  let f (x : Z) := (t x).val • w (r x)
  have move (g : K) (x : Z) (hx : R.Adj x.1 x.2) : f (g • x) = g.val • f x := by
    unfold f
    rw [hr,← mul_smul,eq_comm,← inv_smul_eq_iff,← mul_smul]
    apply (hw _ (adj x hx)).2 ((t (g • x))⁻¹ * (g * t x))
    rw [mul_smul,inv_smul_eq_iff,mul_smul,ht,← hr g x,ht]
  refine ⟨fun a b => f (a,b),fun a b h => ?_,fun g hg a b h => move ⟨g,hg⟩ (a,b) h⟩
  have he : (t (a,b)).val • (r (a,b)).1 = a := congrArg Prod.fst (ht (a,b))
  have hmem := Set.smul_mem_smul_set (a := (t (a,b)).val) (hw _ (adj (a,b) h)).1
  rw [he] at hmem
  exact hmem

lemma pieces_disjoint {Y : SimpleGraph V} {x y : V} (h : piece Y x ≠ piece Y y) :
    Disjoint (piece Y x) (piece Y y) :=
  Set.disjoint_left.mpr fun z hx hy => h (piece_eq.mpr
    ((show Y.Reachable x z from hx).trans (show Y.Reachable y z from hy).symm))

end

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E}
    {L K : Subgroup G} {T : SimpleGraph (AlmostEq A)}
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)

include ha

lemma Segment.base_piece (ht : Segment A L T) (hap : Apart A L K) :
    letI := vertexAction ha
    piece (copies K T) (baseLabel A) = supported A L := by
  let := vertexAction ha
  let a := baseLabel A
  ext x
  constructor
  · intro hx
    change (copies K T).Reachable a x at hx
    rw [reachable_iff_reflTransGen] at hx
    induction hx with
    | refl => exact base_mem _ _
    | tail _ he ih =>
      obtain ⟨g,hg,u,v,h,rfl,rfl⟩ := he
      exact supported_move (hap g hg u (ht.ends _ _ h) _ ih rfl) (ht.ends _ _ h.symm) rfl
  exact fun h => (ht.paths _ _ (base_mem _ _) h).mono (le_copies _ _)

lemma Segment.boxes (ht : Segment A L T) (hap : Apart A L K) :
    letI := vertexAction ha
    ∀ x, LabelBox (piece (copies K T) x) := by
  let := vertexAction ha
  let Y := copies K T
  intro x
  by_cases h : ∃ y, Y.Adj x y
  · obtain ⟨_,g,hg,u,v,hu,rfl,rfl⟩ := h
    have h₁ : piece Y u = supported A L :=
      (piece_eq.mpr ((ht.paths _ _ (ht.ends _ _ hu) (base_mem _ _)).mono
        (le_copies _ _))).trans (ht.base_piece ha hap)
    have h₂ : piece Y (g • u) = g • piece Y u :=
      piece_move (K := K) (fun _ hk _ _ he => copies_move hk he) _ hg u
    rw [h₂,h₁]
    exact (LabelBox.support L).move (fun (_ : G) _ => rfl) g
  have he : piece Y x = {x} := by
    ext y
    constructor
    · intro hy
      by_contra hn
      obtain ⟨z,hz⟩ := (show Y.Reachable x y from hy).nonempty_neighborSet_left
        (Ne.symm (show y ≠ x from hn))
      exact h ⟨z,hz⟩
    rintro rfl
    exact piece_self _ _
  rw [he]
  exact LabelBox.single _

theorem Segment.expand_skeleton [TopologicalSpace E] [DiscreteTopology E]
    (hc : ∀ i : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p i = i})
    (ht : Segment A L T) (hl : L ≤ K) (hh : GoodOver A L L) (hap : Apart A L K)
    (hs : letI := vertexAction ha
          ∃ R, Skeleton K (supported A K) (copies K T) R) :
    ∃ U, T ≤ U ∧ Segment A K U := by
  let := vertexAction ha
  obtain ⟨R,hR⟩ := hs
  have hf (a b) (h : R.Adj a b) :
      ∃ u ∈ a, ∀ g : G, g • a = a → g • b = b → g • u = u := by
    obtain ⟨x,_,rfl⟩ := hR.ends _ _ h
    obtain ⟨y,_,rfl⟩ := hR.ends _ _ h.symm
    exact LabelBox.attachment hc ha (ht.boxes ha hap x) (ht.boxes ha hap y)
      (pieces_disjoint h.ne)
  obtain ⟨p,hp,hm⟩ := choose_attachments (baseLabel A) hR.move hf
  obtain ⟨hle,hy,he,hi,_⟩ := ht.copies_segment ha hh hl
  obtain ⟨U,hu,hf',he',hr',hm'⟩ := hR.expand hy he hi hp hm
  refine ⟨U,hle.trans hu,hf',he',hr',?_⟩
  intro g hg x y u v hx hy hxy
  rw [show u = g • x from Subtype.ext hx,show v = g • y from Subtype.ext hy]
  exact hm' g hg _ _ hxy

end Stability.Cuts

namespace Stability.Cuts
open scoped Pointwise

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E}
    {L N P J : Subgroup G} {i j : E} {g p : G}

def hole (A : Set E) (L : Subgroup G) (i : E) (g : G) :=
  g⁻¹ • i ∈ active L A

def coveredBy (A : Set E) (L J : Subgroup G) (i : E) :=
  ∃ g ∈ J, hole A L i g

def captures (A : Set E) (L J N : Subgroup G) :=
  ∀ g ∈ J, ∀ i ∈ active L A, g • i ∈ active L A → g ∈ N

def uniformAt (A : Set E) (L J : Subgroup G) (i j : E) (p : G) :=
  ∀ g ∈ J, hole A L i g → ¬ hole A L j g ∧ (j ∈ g • A ↔ j ∈ p • A)

structure Locked (A : Set E) (L J : Subgroup G) : Prop where
  cover : ∀ i ∈ active J A, coveredBy A L J i
  corner : ∀ i j p q, i ∈ active J A → uniformAt A L J i j p → uniformAt A L J j i q →
    ∀ x ∈ J, ¬ (i ∈ x • A ↔ i ∈ q • A) → (j ∈ x • A ↔ j ∈ p • A)

lemma captures.same (h : captures A L J N) (hp : p ∈ J) (hg : g ∈ J)
    (hi : hole A L i p) (hj : hole A L i g) : p⁻¹ * g ∈ N := by
  exact h _ (J.mul_mem (J.inv_mem hp) hg) _ hj (by rw [mul_smul,smul_inv_smul]; exact hi)

lemma covers_move (h : coveredBy A L N i) (hg : g ∈ N) : coveredBy A L N (g • i) := by
  obtain ⟨k,hk,h⟩ := h
  exact ⟨g*k,N.mul_mem hg hk,by unfold hole; rw [mul_inv_rev,mul_smul,inv_smul_smul]; exact h⟩

lemma uniform_of_capture (hc : captures A L J N) (hl : L ≤ N)
    (hp : p ∈ J) (hi : hole A L i p) (hj : p⁻¹ • j ∉ active N A) :
    uniformAt A L J i j p := by
  intro g hg h
  have hk := hc.same hp hg hi h
  constructor
  · intro he
    have hn := active_move hk (active_mono hl (show g⁻¹ • j ∈ active L A from he))
    rw [mul_smul,smul_inv_smul] at hn
    exact hj hn
  rw [Set.mem_smul_set_iff_inv_smul_mem,Set.mem_smul_set_iff_inv_smul_mem]
  apply Iff.symm
  by_contra hn
  exact hj ⟨_,N.inv_mem hk,by rw [mul_inv_rev,inv_inv,mul_smul,smul_inv_smul]; exact hn⟩

lemma active_disagrees (hi : i ∈ active N A) (r : Prop) :
    ∃ x ∈ N, ¬ (i ∈ x • A ↔ r) := by
  obtain ⟨g,hg,h⟩ := hi
  by_contra! hn
  have h₁ := hn 1 N.one_mem
  have h₂ := hn _ (N.inv_mem hg)
  rw [one_smul] at h₁
  rw [Set.mem_smul_set_iff_inv_smul_mem,inv_inv] at h₂
  exact h (h₁.trans h₂.symm)

lemma Locked.control (h : Locked A L J) (hc : captures A L J N)
    (hl : L ≤ N) (hn : N ≤ P) (hp : P ≤ J)
    (hd : ∀ i ∈ active N A, coveredBy A L P i)
    (hi : i ∈ active N A) (hg : g ∈ P) (hh : hole A L i g)
    (hj : j ∈ symmDiff (g • A) A) : coveredBy A L P j := by
  by_contra hbad
  have outside (k : G) (hk : k ∈ P) : k⁻¹ • j ∉ active N A := by
    intro he
    apply hbad
    simpa only [smul_inv_smul] using covers_move (hd _ he) hk
  have hu := uniform_of_capture hc hl (hp hg) hh (outside _ hg)
  have hj' : j ∈ active J A := by
    refine ⟨g⁻¹,J.inv_mem (hp hg),?_⟩
    rw [Set.mem_symmDiff,Set.mem_smul_set_iff_inv_smul_mem] at hj
    clear * - hj
    tauto
  obtain ⟨q,hq,hqj⟩ := h.cover j hj'
  have hout : q⁻¹ • i ∉ active N A := by
    intro he
    obtain ⟨k,hk,hki⟩ := hd _ he
    have hf : hole A L i (q*k) := by
      unfold hole
      rw [mul_inv_rev,mul_smul]
      exact hki
    have hmem := hn (hc.same (hp hg) (J.mul_mem hq (hp hk)) hh hf)
    have hqk : q*k ∈ P := by simpa using P.mul_mem hg hmem
    exact hbad ⟨q,by simpa using P.mul_mem hqk (P.inv_mem hk),hqj⟩
  have hv := uniform_of_capture hc hl hq hqj hout
  obtain ⟨x,hx,he⟩ := active_disagrees hi (i ∈ q • A)
  have he' := h.corner i j g q (active_mono (hn.trans hp) hi) hu hv x (hp (hn hx)) he
  have hn' : j ∉ active N A := fun hj => hbad (hd _ hj)
  have eq : j ∈ A ↔ j ∈ x • A := by
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    exact Classical.byContradiction fun ne => hn' ⟨_,N.inv_mem hx,ne⟩
  rw [Set.mem_symmDiff] at hj
  clear * - eq he' hj
  tauto

lemma Locked.capture_over (h : Locked A L J) (hc : captures A L J N)
    (hh : GoodOver A L L) (ho : Over L N) (hj : N ≤ J)
    (ha : ∀ g : G, (symmDiff (g • A) A).Finite) :
    ∀ g ∈ J, ∀ i ∈ active L A, g • i ∈ active L A → g ∈ L := by
  classical
  obtain ⟨S,hS,he⟩ := ho
  have hl := (show Over L N from ⟨S,hS,he⟩).le
  let D := (⋃ g ∈ S, symmDiff (g • A) A) ∩ active N A
  have hf : D.Finite := (hS.biUnion fun g _ => ha g).inter_of_left _
  choose! f hfj hf' using fun i (hi : i ∈ D) => h.cover i (active_mono hj hi.2)
  let P := Subgroup.closure ((N : Set G) ∪ f '' D)
  have hn : N ≤ P := fun _ h => Subgroup.subset_closure (.inl h)
  have hfp (i) (hi : i ∈ D) : f i ∈ P :=
    Subgroup.subset_closure (.inr ⟨i,hi,rfl⟩)
  have hp : P ≤ J := (Subgroup.closure_le _).mpr (Set.union_subset hj
    (Set.image_subset_iff.mpr fun i hi => hfj i hi))
  have hd (i) (hi : i ∈ active N A) : coveredBy A L P i := by
    obtain ⟨j,hj,k,hk,rfl⟩ := active_span A L he i hi
    apply covers_move _ (hn hk)
    rcases hj with hj | hj
    · exact ⟨1,P.one_mem,by simpa [hole] using hj⟩
    have hdj : j ∈ D := ⟨hj,by simpa using active_move (N.inv_mem hk) hi⟩
    exact ⟨_,hfp j hdj,hf' j hdj⟩
  have ho' : Over L P := by
    refine ⟨S ∪ f '' D,hS.union (hf.image _),?_⟩
    unfold P
    rw [Subgroup.closure_union,Subgroup.closure_eq,he,← Subgroup.closure_union,Set.union_assoc]
  have hc' : Spans A L P := by
    intro x hx
    obtain ⟨j,hj,k,hk,rfl⟩ := active_span A N (H := P) (S := f '' D) rfl x hx
    have hcj : coveredBy A L P j := by
      rcases hj with hj | hj
      · exact hd j hj
      obtain ⟨_,⟨i,hi,rfl⟩,hdiff⟩ := Set.mem_iUnion₂.mp hj
      exact h.control hc hl hn hp hd hi.2 (hfp i hi) (hf' i hi) hdiff
    obtain ⟨q,hq,hm⟩ := covers_move hcj hk
    exact ⟨_,hm,q,hq,smul_inv_smul _ _⟩
  intro g hg i hi hgi
  exact hh.2 _ ho' ho'.le hc' g (hn (hc g hg i hi hgi)) i hi hgi

end Stability.Cuts

namespace Stability.Cuts
open scoped Pointwise
open OMA.S_mo_231710

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E}
    {L J K : Subgroup G} {r : E → E} {i : E} {g : G}

lemma finite_capture (hl : L ≤ J) (hf : (slots r L (active L A)).Finite)
    (hr : ∀ (g : G) x, r (g • x) = r x) (ht : ∀ x, ∃ g : G, g • x = r x) :
    ∃ N, Over L N ∧ N ≤ J ∧ captures A L J N := by
  let S := slots r L (active L A)
  let D := ((fun z : (G ⧸ L) × (G ⧸ L) => z.1.out⁻¹ * z.2.out) '' (S ×ˢ S)) ∩ J
  let N := Subgroup.closure ((L : Set G) ∪ D)
  have h : Over L N := ⟨D,((hf.prod hf).image _).inter_of_left _,rfl⟩
  refine ⟨N,h,(Subgroup.closure_le _).mpr (Set.union_subset hl Set.inter_subset_right),?_⟩
  intro g hg i hi hgi
  obtain ⟨k,hk⟩ := ht (g • i)
  let a := (k : G ⧸ L)
  let b := ((k*g : G) : G ⧸ L)
  have ha : a ∈ S := ⟨_,hgi,k,hk,rfl⟩
  have hb : b ∈ S := ⟨i,hi,k*g,by rw [mul_smul,hk,hr],rfl⟩
  have h₁ : a.out⁻¹ * k ∈ L := QuotientGroup.eq.mp (Quotient.out_eq' a)
  have h₂ : b.out⁻¹ * (k*g) ∈ L := QuotientGroup.eq.mp (Quotient.out_eq' b)
  have he : a.out⁻¹ * b.out = a.out⁻¹ * k * g * (b.out⁻¹ * (k*g))⁻¹ := by group
  have hm : a.out⁻¹ * b.out ∈ J := he.symm ▸ J.mul_mem
    (J.mul_mem (hl h₁) hg) (J.inv_mem (hl h₂))
  have hu : a.out⁻¹ * b.out ∈ N := Subgroup.subset_closure
    (.inr ⟨⟨(a,b),⟨ha,hb⟩,rfl⟩,hm⟩)
  rw [he] at hu
  have hu' := N.mul_mem hu (h.le h₂)
  rw [mul_assoc (a.out⁻¹ * k * g) _ _,inv_mul_cancel,mul_one] at hu'
  simpa only [inv_mul_cancel_left] using N.mul_mem (N.inv_mem (h.le h₁)) hu'

/-!
A coordinate in the rift witnesses a discrepancy between two fibres
that cannot be changed at either endpoint. Under block separation any
third fibre varying on this coordinate gives a strictly smaller rift
unless a corner cut distinguishes fibres.
-/

def rift (A : Set E) (L : Subgroup G) (g : G) :=
  {i | i ∉ active L A ∧ ¬ hole A L i g ∧ ¬ (i ∈ A ↔ i ∈ g • A)}

lemma Apart.rift_ne (hap : Apart A L K) (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (hg : g ∈ K) (hn : g ∉ L) : (rift A L g).Nonempty := by
  let := vertexAction ha
  let v := g • baseLabel A
  let y := projectLabel L v
  let x := g⁻¹ • y
  by_contra he
  apply hn
  refine hap g hg x ?_ y (project_mem _ _) (congrArg Subtype.val (smul_inv_smul g y).symm)
  intro i hi
  by_contra h
  have heq : g • i ∈ y.val ↔ g • i ∈ g • A := by
    by_cases hm : g • i ∈ active L A
    · exact project_on v hm
    have hh : ¬ hole A L (g • i) g := by simpa [hole] using h
    exact (agree_off (project_mem L v) hm).trans
      (Classical.byContradiction fun hn => he ⟨g • i,hm,hh,hn⟩)
  change i ∈ symmDiff (g⁻¹ • y.val) A at hi
  rw [Set.mem_symmDiff,Set.mem_smul_set_iff_inv_smul_mem,inv_inv,heq,
    Set.smul_mem_smul_set_iff] at hi
  tauto

lemma rift_active (hg : g ∈ J) (hi : i ∈ rift A L g) : i ∈ active J A := by
  refine ⟨g⁻¹,J.inv_mem hg,?_⟩
  rw [← Set.mem_smul_set_iff_inv_smul_mem]
  exact hi.2.2

lemma Locked.reduce (h : Locked A L J) (hc : captures A L J L) (hg : g ∈ J)
    (hi : i ∈ rift A L g) :
    ∃ p ∈ J, p ∉ L ∧ rift A L p ⊂ rift A L g := by
  obtain ⟨p,hp,hpi⟩ := h.cover i (rift_active hg hi)
  have hn : p ∉ L := by
    intro hmem
    apply hi.1
    simpa only [smul_inv_smul] using active_move hmem (show p⁻¹ • i ∈ active L A from hpi)
  refine ⟨p,hp,hn,?_,fun he => (he hi).2.1 hpi⟩
  intro j hj
  obtain ⟨q,hq,hqj⟩ := h.cover j (rift_active hp hj)
  have hqi : ¬ hole A L i q := by
    intro hqi
    have hm := hc.same hp hq hpi hqi
    apply hj.2.1
    simpa only [hole,mul_smul,smul_inv_smul] using active_move hm
      (show q⁻¹ • j ∈ active L A from hqj)
  have hu := uniform_of_capture hc le_rfl hp hpi (j := j) hj.2.1
  have hv := uniform_of_capture hc le_rfl hq hqj (j := i) hqi
  have eq : i ∈ A ↔ i ∈ q • A := by
    by_contra h'
    have h₀ := h.corner i j p q (rift_active hg hi) hu hv 1 J.one_mem (by rwa [one_smul])
    rw [one_smul] at h₀
    exact hj.2.2 h₀
  have ne : ¬ (i ∈ g • A ↔ i ∈ q • A) := fun he => hi.2.2 (eq.trans he.symm)
  exact ⟨hj.1,fun h' => ne (hv _ hg h').2,fun he => hj.2.2
    (he.trans (h.corner i j p q (rift_active hg hi) hu hv g hg ne))⟩

theorem Locked.le (h : Locked A L J) (hl : L ≤ J) (hk : J ≤ K)
    (hh : GoodOver A L L) (hap : Apart A L K)
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (hf : (slots r L (active L A)).Finite)
    (hr : ∀ (g : G) x, r (g • x) = r x) (ht : ∀ x, ∃ g : G, g • x = r x) : J ≤ L := by
  classical
  obtain ⟨N,ho,hn,hc⟩ := finite_capture hl hf hr ht
  have hc' : captures A L J L := h.capture_over hc hh ho hn (fun g => ha _ g.property)
  intro g hg
  by_contra hbad
  have hex : ∃ n, ∃ p ∈ J, p ∉ L ∧ (rift A L p).ncard = n := ⟨_,g,hg,hbad,rfl⟩
  obtain ⟨b,hb,hb',he⟩ := Nat.find_spec hex
  obtain ⟨i,hi⟩ := hap.rift_ne ha (hk hb) hb'
  obtain ⟨p,hp,hp',hs⟩ := h.reduce hc' hb hi
  have hfin : (rift A L b).Finite := by
    apply (ha b.val b.property).subset
    intro j hj
    have hj' := hj.2.2
    change j ∈ symmDiff (b • A) A
    rw [Set.mem_symmDiff]
    clear * - hj'
    tauto
  exact (Set.ncard_lt_ncard hs hfin).not_ge (he.le.trans (Nat.find_min' hex ⟨p,hp,hp',rfl⟩))

end Stability.Cuts

namespace Stability.Cuts
open scoped Pointwise
open OMA.S_mo_231710

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E}
    {L K : Subgroup G} {r : E → E} {c d : Set (Set E)}

def bit (i : E) : Set (Set E) := {x | i ∈ x}

def Respects (A : Set E) (L K : Subgroup G) (c : Set (Set E)) :=
  ∀ g ∈ K, ∀ u ∈ supported A L, g • u.val ∈ c ↔ g • A ∈ c

def TestCut (A : Set E) (L K : Subgroup G) (c : Set (Set E)) :=
  Local bit c ∧ Respects A L K c

lemma TestCut.meet (h : TestCut A L K c) (h' : TestCut A L K d) :
    TestCut A L K (c ∩ d) :=
  ⟨(local_algebra bit).meet _ h.1 _ h'.1,fun g hg u hu =>
    and_congr (h.2 g hg u hu) (h'.2 g hg u hu)⟩

lemma TestCut.flip (h : TestCut A L K c) : TestCut A L K cᶜ :=
  ⟨local_flip _ _ h.1,fun g hg u hu => not_congr (h.2 g hg u hu)⟩

lemma TestCut.shift (h : TestCut A L K c) (p : G) (hp : p ∈ K) :
    TestCut A L K (p • c) := by
  have hb : Covariant G (bit (E := E)) := by
    intro g i
    ext x
    obtain ⟨x,rfl⟩ := MulAction.surjective g x
    rw [Set.smul_mem_smul_set_iff]
    exact Set.smul_mem_smul_set_iff
  refine ⟨(local_translate hb p _).mp h.1,fun g hg u hu => ?_⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem,Set.mem_smul_set_iff_inv_smul_mem,
    ← mul_smul,← mul_smul]
  exact h.2 _ (K.mul_mem (K.inv_mem hp) hg) _ hu

def blind (A : Set E) (L K : Subgroup G) : Subgroup G where
  carrier := {g | g ∈ K ∧ ∀ c, TestCut A L K c → (g • A ∈ c ↔ A ∈ c)}
  one_mem' := ⟨K.one_mem,by simp⟩
  mul_mem' := by
    rintro g p ⟨hg,h⟩ ⟨hp,h'⟩
    refine ⟨K.mul_mem hg hp,fun c hc => ?_⟩
    have he := h' _ (hc.shift _ (K.inv_mem hg))
    rw [Set.mem_smul_set_iff_inv_smul_mem,Set.mem_smul_set_iff_inv_smul_mem,inv_inv] at he
    rw [mul_smul,he,h _ hc]
  inv_mem' := by
    rintro g ⟨hg,h⟩
    refine ⟨K.inv_mem hg,fun c hc => ?_⟩
    have he := h _ (hc.shift _ hg)
    rw [Set.mem_smul_set_iff_inv_smul_mem,Set.mem_smul_set_iff_inv_smul_mem,
      inv_smul_smul] at he
    exact he.symm

lemma TestCut.coset (h : TestCut A L K c) (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    {g p : G} (hg : g ∈ K) (he : (g : G ⧸ L) = (p : G ⧸ L)) :
    p • A ∈ c ↔ g • A ∈ c := by
  let := vertexAction ha
  have hm := supported_move (QuotientGroup.eq.mp he) (base_mem A L)
    (y := (g⁻¹*p) • baseLabel A) rfl
  have hs := h.2 g hg _ hm
  change g • (g⁻¹*p) • A ∈ c ↔ _ at hs
  rwa [← mul_smul,mul_inv_cancel_left] at hs

lemma le_blind (A : Set E) (hl : L ≤ K) (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite) :
    L ≤ blind A L K := by
  intro g hg
  refine ⟨hl hg,fun c hc => ?_⟩
  simpa using hc.coset ha K.one_mem (p := g) (QuotientGroup.eq.mpr (by simpa using hg))

lemma screen (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (S : Set (G ⧸ L)) (hs : S.Finite) :
    ∃ d, TestCut A L K d ∧ A ∈ d ∧
      ∀ g ∈ K, (g : G ⧸ L) ∈ S → g • A ∈ d → g ∈ blind A L K := by
  induction S, hs using Set.Finite.induction_on with
  | empty =>
    exact ⟨Set.univ,⟨⟨∅,Set.finite_empty,fun _ _ _ => Iff.rfl⟩,
      fun _ _ _ _ => Iff.rfl⟩,trivial,by simp⟩
  | @insert a S _ _ ih =>
    obtain ⟨d,hd,had,hs⟩ := ih
    by_cases h : ∃ g ∈ K, (g : G ⧸ L) = a ∧ g ∉ blind A L K
    · obtain ⟨g,hg,rfl,hg'⟩ := h
      have ex : ∃ c, TestCut A L K c ∧ ¬ (g • A ∈ c ↔ A ∈ c) := by
        by_contra! hn
        exact hg' ⟨hg,hn⟩
      obtain ⟨c,hc,hne⟩ := ex
      have ex' : ∃ t, TestCut A L K t ∧ A ∈ t ∧ g • A ∉ t := by
        by_cases hx : A ∈ c
        · exact ⟨_,hc,hx,fun hy => hne (iff_of_true hy hx)⟩
        exact ⟨_,hc.flip,hx,fun hy => hne (iff_of_false hy hx)⟩
      obtain ⟨t,ht,hat,hgt⟩ := ex'
      refine ⟨_,hd.meet ht,⟨had,hat⟩,?_⟩
      rintro p hp (he | he) hm
      · exact (hgt ((ht.coset ha hg (Eq.symm he)).mp hm.2)).elim
      exact hs p hp he hm.1
    refine ⟨_,hd,had,?_⟩
    rintro g hg (he | he) hm
    · exact Classical.byContradiction fun hn => h ⟨g,hg,he,hn⟩
    exact hs g hg he hm

lemma holes_finite (hf : (slots r L (active L A)).Finite)
    (hr : ∀ (g : G) x, r (g • x) = r x) (ht : ∀ x, ∃ g : G, g • x = r x) (i : E) :
    {z : G ⧸ L | ∃ g : G, hole A L i g ∧ (g : G ⧸ L) = z}.Finite := by
  obtain ⟨p,hp⟩ := ht i
  apply (hf.image (p⁻¹ • ·)).subset
  rintro _ ⟨g,hg,rfl⟩
  refine ⟨((p*g : G) : G ⧸ L),⟨_,hg,p*g,?_,rfl⟩,?_⟩
  · rw [mul_smul,smul_inv_smul,hp,hr]
  change ((p⁻¹*(p*g) : G) : G ⧸ L) = _
  rw [inv_mul_cancel_left]

lemma off_hole {g : G} {i : E} (hi : ¬ hole A L i g)
    {u : AlmostEq A} (hu : u ∈ supported A L) : i ∈ g • u.val ↔ i ∈ g • A := by
  rw [Set.mem_smul_set_iff_inv_smul_mem,Set.mem_smul_set_iff_inv_smul_mem]
  exact agree_off hu hi

lemma screened (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (hf : (slots r L (active L A)).Finite) (hr : ∀ (g : G) x, r (g • x) = r x)
    (ht : ∀ x, ∃ g : G, g • x = r x) (hc : Local bit c)
    (h : Respects A L (blind A L K) c) :
    ∀ g ∈ blind A L K, g • A ∈ c ↔ A ∈ c := by
  obtain ⟨S,hs,hread⟩ := hc
  obtain ⟨d,hd,had,hs'⟩ := screen (K := K) ha _ (hs.biUnion fun i _ => holes_finite hf hr ht i)
  have hc' : TestCut A L K (c ∩ d) := by
    refine ⟨(local_algebra bit).meet _ ⟨S,hs,hread⟩ _ hd.1,fun g hg u hu => ?_⟩
    rw [Set.mem_inter_iff,Set.mem_inter_iff,hd.2 g hg u hu]
    by_cases hm : g • A ∈ d
    · refine and_congr ?_ Iff.rfl
      by_cases hj : g ∈ blind A L K
      · exact h g hj _ hu
      apply hread
      exact fun i hi => off_hole (g := g) (i := i)
        (fun hh => hj (hs' g hg (Set.mem_iUnion₂.mpr ⟨i,hi,g,hh,rfl⟩) hm)) hu
    simp [hm]
  intro g hg
  simpa only [Set.mem_inter_iff,hg.2 d hd,had,and_true] using hg.2 _ hc'

end Stability.Cuts

namespace Stability.Cuts
open scoped Pointwise
open OMA.S_mo_231710

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E}
    {B H L J K : Subgroup G} {r : E → E}

def outsideCorner (i j : E) (p q : Set E) : Set (Set E) :=
  {x | ¬ (i ∈ x ↔ i ∈ q) ∧ ¬ (j ∈ x ↔ j ∈ p)}

lemma corner_local (i j : E) (p q : Set E) : Local bit (outsideCorner i j p q) := by
  refine ⟨{i,j},(Set.finite_singleton _).insert _,fun x y h => ?_⟩
  have hi : i ∈ x ↔ i ∈ y := h _ (.inl rfl)
  have hj : j ∈ x ↔ j ∈ y := h _ (.inr rfl)
  simp only [outsideCorner,Set.mem_ofPred_eq,hi,hj]

lemma corner_respects {i j : E} {p q : G} (hi : uniformAt A L J i j p)
    (hj : uniformAt A L J j i q) :
    Respects A L J (outsideCorner i j (p • A) (q • A)) := by
  intro g hg u hu
  simp only [outsideCorner,Set.mem_ofPred_eq]
  by_cases h : hole A L i g
  · obtain ⟨hne,he⟩ := hi g hg h
    rw [off_hole hne hu]
    clear * - he
    tauto
  rw [off_hole h hu]
  by_cases h' : hole A L j g
  · have he := (hj g hg h').2
    clear * - he
    tauto
  rw [off_hole h' hu]

theorem blind_locked (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (hf : (slots r L (active L A)).Finite) (hr : ∀ (g : G) x, r (g • x) = r x)
    (ht : ∀ x, ∃ g : G, g • x = r x) (K : Subgroup G) : Locked A L (blind A L K) := by
  let J := blind A L K
  have hs (c : Set (Set E)) (hc : Local bit c) (h : Respects A L J c) :
      ∀ g ∈ J, g • A ∈ c ↔ A ∈ c := screened ha hf hr ht hc h
  have cover (i : E) (hi : i ∈ active J A) : coveredBy A L J i := by
    by_contra hn
    have he : Respects A L J (bit i) :=
      fun g hg _ hu => off_hole (g := g) (i := i) (fun h => hn ⟨g,hg,h⟩) hu
    obtain ⟨g,hg,h⟩ := active_disagrees hi (i ∈ A)
    exact h (hs _ (local_one bit i) he g hg)
  refine ⟨cover,?_⟩
  intro i j p q hactive hi hj x hx hn
  by_contra he
  let c := outsideCorner i j (p • A) (q • A)
  have fixed := hs c (corner_local _ _ _ _) (corner_respects hi hj)
  have hx' : x • A ∈ c := ⟨hn,he⟩
  obtain ⟨g,hg,hh⟩ := cover _ hactive
  exact ((fixed g hg).mpr ((fixed x hx).mp hx')).2 (hi g hg hh).2

theorem blind_eq (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (hf : (slots r L (active L A)).Finite) (hr : ∀ (g : G) x, r (g • x) = r x)
    (ht : ∀ x, ∃ g : G, g • x = r x) (hl : L ≤ K) (hh : GoodOver A L L)
    (hap : Apart A L K) : blind A L K = L :=
  le_antisymm ((blind_locked ha hf hr ht K).le (le_blind A hl ha)
    (fun _ h => h.1) hh hap ha hf hr ht) (le_blind A hl ha)

theorem fibre_separation (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (hf : (slots r L (active L A)).Finite) (hr : ∀ (g : G) x, r (g • x) = r x)
    (ht : ∀ x, ∃ g : G, g • x = r x) (hl : L ≤ K) (hh : GoodOver A L L)
    (hap : Apart A L K) {g p : G} (hg : g ∈ K) (hp : p ∈ K)
    (hne : g⁻¹ * p ∉ L) : ∃ c, TestCut A L K c ∧ g • A ∈ c ∧ p • A ∉ c := by
  rw [← blind_eq ha hf hr ht hl hh hap] at hne
  have ex : ∃ c, TestCut A L K c ∧ ¬ ((g⁻¹*p) • A ∈ c ↔ A ∈ c) := by
    by_contra! h
    exact hne ⟨K.mul_mem (K.inv_mem hg) hp,h⟩
  obtain ⟨c,hc,h⟩ := ex
  have hx : ¬ (p • A ∈ g • c ↔ g • A ∈ g • c) := by
    rwa [Set.smul_mem_smul_set_iff,Set.mem_smul_set_iff_inv_smul_mem,← mul_smul]
  by_cases hu : g • A ∈ g • c
  · exact ⟨_,hc.shift g hg,hu,fun hv => hx (iff_of_true hv hu)⟩
  exact ⟨_,(hc.shift g hg).flip,hu,fun hv => hx (iff_of_false hv hu)⟩

structure Detects (A : Set E) (L K : Subgroup G) : Prop where
  sparse : ∀ i, {z : G ⧸ L | ∃ g : G, hole A L i g ∧ (g : G ⧸ L) = z}.Finite
  exact_group : blind A L K = L

theorem relative_detects {e : E} (hs : Small G E)
    (he : MulAction.stabilizer G e ≤ B)
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (hb : Isolated A B) (ho : Over B H) (hl : H ≤ L) (hk : L ≤ K)
    (hspan : Spans A H L) (hh : GoodOver A L L) (hap : Apart A L K) :
    Detects A L K := by
  obtain ⟨r,hr⟩ := selector_exists G (active B A)
  have hf := relative_slots hs he (A := A) (fun g => ha g.val g.property) hb hr ho
  have hf' : (slots r L (active L A)).Finite :=
    (hf.image _).subset (slots_subset hl hspan hr.constant)
  exact ⟨holes_finite hf' hr.constant hr.reaches,
    blind_eq ha hf' hr.constant hr.reaches hk hh hap⟩

def testAgree (A : Set E) (L K : Subgroup G) (x y : Set E) :=
  ∀ c, TestCut A L K c → (x ∈ c ↔ y ∈ c)

lemma testAgree.move {x y : Set E} (h : testAgree A L K x y) {g : G} (hg : g ∈ K) :
    testAgree A L K (g • x) (g • y) := by
  intro c hc
  have he := h _ (hc.shift _ (K.inv_mem hg))
  rwa [Set.mem_smul_set_iff_inv_smul_mem,Set.mem_smul_set_iff_inv_smul_mem,inv_inv] at he

lemma Detects.equivalent (h : Detects A L K) {g p : G} (hg : g ∈ K) (hp : p ∈ K) :
    testAgree A L K (g • A) (p • A) ↔ (g : G ⧸ L) = (p : G ⧸ L) := by
  rw [QuotientGroup.eq]
  conv_rhs => rw [← h.exact_group]
  constructor
  · intro hm
    have he := hm.move (K.inv_mem hg)
    rw [inv_smul_smul,← mul_smul] at he
    exact ⟨K.mul_mem (K.inv_mem hg) hp,fun c hc => (he c hc).symm⟩
  intro hm
  have he : testAgree A L K ((g⁻¹*p) • A) A := hm.2
  have hf := he.move hg
  rw [← mul_smul,mul_inv_cancel_left] at hf
  exact fun c hc => (hf c hc).symm

end Stability.Cuts

namespace Stability.Cuts
open scoped Pointwise
open OMA.S_mo_231710 SimpleGraph

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E} {L K : Subgroup G}
    {x y : Set E} {i : E}

lemma testAgree.symm (h : testAgree A L K x y) : testAgree A L K y x :=
  fun _ hc => (h _ hc).symm

lemma testAgree.trans {z : Set E} (h : testAgree A L K x y) (h' : testAgree A L K y z) :
    testAgree A L K x z := fun _ hc => (h _ hc).trans (h' _ hc)

variable (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
include ha

lemma avoid_fibres (S : Set (G ⧸ L)) (hs : S.Finite)
    (h : ∀ g ∈ K, (g : G ⧸ L) ∈ S → ¬ testAgree A L K x (g • A)) :
    ∃ c, TestCut A L K c ∧ x ∈ c ∧ ∀ g ∈ K, (g : G ⧸ L) ∈ S → g • A ∉ c := by
  induction S, hs using Set.Finite.induction_on with
  | empty =>
    exact ⟨Set.univ,⟨⟨∅,Set.finite_empty,fun _ _ _ => Iff.rfl⟩,
      fun _ _ _ _ => Iff.rfl⟩,trivial,by simp⟩
  | @insert a S _ _ ih =>
    obtain ⟨d,hd,hdx,hn⟩ := ih (fun g hg he => h g hg (.inr he))
    by_cases he : ∃ g ∈ K, (g : G ⧸ L) = a
    · obtain ⟨g,hg,rfl⟩ := he
      have h' := h g hg (.inl rfl)
      unfold testAgree at h'
      push Not at h'
      obtain ⟨c,hc,hne⟩ := h'
      have ex : ∃ t, TestCut A L K t ∧ x ∈ t ∧ g • A ∉ t := by
        rcases hne with ⟨hx,hy⟩ | ⟨hx,hy⟩
        · exact ⟨_,hc,hx,hy⟩
        exact ⟨_,hc.flip,hx,fun hn' => hn' hy⟩
      obtain ⟨t,ht,htx,hgt⟩ := ex
      refine ⟨_,hd.meet ht,⟨hdx,htx⟩,?_⟩
      rintro p hp (he | he) hm
      · exact hgt ((ht.coset ha hg (Eq.symm he)).mp hm.2)
      exact hn p hp he hm.1
    refine ⟨_,hd,hdx,?_⟩
    rintro g hg (he' | he')
    · exact (he ⟨g,hg,he'⟩).elim
    exact hn g hg he'

lemma Detects.witness (h : Detects A L K) (he : testAgree A L K x y)
    (hi : ¬ (i ∈ x ↔ i ∈ y)) :
    ∃ g ∈ K, hole A L i g ∧ testAgree A L K x (g • A) := by
  by_contra! hn
  obtain ⟨d,hd,hx,hg⟩ := avoid_fibres (K := K) (A := A) (x := x) ha _ (h.sparse i) (by
    rintro g hg ⟨p,hp,he'⟩
    have hpg := QuotientGroup.eq.mp he'
    have hgi : hole A L i g := by
      have h' := active_move (L.inv_mem hpg) (show p⁻¹ • i ∈ active L A from hp)
      simpa only [hole,mul_inv_rev,inv_inv,mul_smul,smul_inv_smul] using h'
    exact hn g hg hgi)
  have hc : TestCut A L K (bit i ∩ d) := by
    refine ⟨(local_algebra bit).meet _ (local_one bit i) _ hd.1,fun g hk u hu => ?_⟩
    rw [Set.mem_inter_iff,Set.mem_inter_iff,hd.2 g hk u hu]
    by_cases hm : g • A ∈ d
    · exact and_congr (off_hole (i := i) (g := g)
        (fun hh => hg g hk ⟨g,hh,rfl⟩ hm) hu) Iff.rfl
    simp [hm]
  apply hi
  have hy := (he _ hd).mp hx
  simpa only [Set.mem_inter_iff,bit,Set.mem_ofPred_eq,hx,hy,and_true] using he _ hc

lemma Detects.agree_base (h : Detects A L K) {u : AlmostEq A}
    (he : testAgree A L K u.val A) : u ∈ supported A L := by
  intro i hi
  have hne : ¬ (i ∈ u.val ↔ i ∈ A) := by
    rw [Set.mem_symmDiff] at hi
    tauto
  obtain ⟨g,hg,hgi,hg'⟩ := h.witness ha he hne
  have hmem : g ∈ blind A L K := ⟨hg,(hg'.symm.trans he)⟩
  rw [h.exact_group] at hmem
  simpa only [smul_inv_smul] using active_move hmem (show g⁻¹ • i ∈ active L A from hgi)

def testClass (A : Set E) (L K : Subgroup G) (x : AlmostEq A) : Set (AlmostEq A) :=
  {y | testAgree A L K x.val y.val}

theorem Detects.components (h : Detects A L K)
    {T : SimpleGraph (AlmostEq A)} (ht : Segment A L T) :
    letI := vertexAction ha
    piece (copies K T) = testClass A L K := by
  let := vertexAction ha
  let Y := copies K T
  funext x
  ext y
  change Y.Reachable x y ↔ testAgree A L K x.val y.val
  constructor
  · intro hr
    rw [reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact fun _ _ => Iff.rfl
    | tail _ he ih =>
      obtain ⟨g,hg,u,v,h,rfl,rfl⟩ := he
      exact ih.trans fun c hc => (hc.2 g hg u (ht.ends _ _ h)).trans
        (hc.2 g hg v (ht.ends _ _ h.symm)).symm
  intro he
  by_cases heq : x = y
  · rw [heq]
  have hne : ∃ i, ¬ (i ∈ x.val ↔ i ∈ y.val) := by
    by_contra! hn
    exact heq (Subtype.ext (Set.ext hn))
  obtain ⟨i,hi⟩ := hne
  obtain ⟨g,hg,_,hx⟩ := h.witness ha he hi
  have get (u : AlmostEq A) (hu : testAgree A L K u.val (g • A)) :
      g⁻¹ • u ∈ supported A L := by
    have he' := hu.move (K.inv_mem hg)
    rw [inv_smul_smul] at he'
    exact h.agree_base ha he'
  have hr := (ht.paths _ _ (get x hx) (get y (he.symm.trans hx))).mono (le_copies K T)
  simpa only [smul_inv_smul] using copies_reach hg hr

end Stability.Cuts

namespace Stability.Cuts
open OMA.S_mo_231710 SimpleGraph
open scoped Pointwise

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E} {L K : Subgroup G}

def QuotientTree (A : Set E) (L K : Subgroup G)
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite) :=
  letI := vertexAction ha
  ∃ R : SimpleGraph (Set (AlmostEq A)), R.IsAcyclic ∧
    (∀ a b, R.Adj a b → ∃ x ∈ supported A K, testClass A L K x = a) ∧
    (∀ x y, x ∈ supported A K → y ∈ supported A K →
      R.Reachable (testClass A L K x) (testClass A L K y)) ∧
    ∀ g ∈ K, ∀ a b, R.Adj a b → R.Adj (g • a) (g • b)

theorem quotient_reduction [TopologicalSpace E] [DiscreteTopology E]
    (hc : ∀ i : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p i = i})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (e : E)
    (hq : ∀ w : AlmostEq A, active (MulAction.stabilizer G e) w.val = ∅ →
      ∀ L K : Subgroup G, MulAction.stabilizer G e ≤ L → L < K → Over L K →
        GoodOver w.val L L → Apart w.val L K → Detects w.val L K →
        ∀ hw : ∀ g ∈ G, (symmDiff (⇑g '' w.val) w.val).Finite,
          QuotientTree w.val L K hw) : HasTree G A := by
  have small : Small G E := by
    intro i j t
    apply (finite_transporter_eval (point_conditions hc ha).1 i j t).subset
    rintro _ ⟨g,h,rfl⟩
    exact ⟨g.val,g.property,h,rfl⟩
  apply apart_reduction hc ha e
  intro w hw B hb _ hi H K hh hk L hl hlt hspan hg hap U hu
  have hw' : ∀ g ∈ G, (symmDiff (⇑g '' w.val) w.val).Finite :=
    fun g h => diff_finite (A := A) ⟨_,image_finite ha g h w⟩ w
  have hd := relative_detects small hb hw' hi hh.1 hl hlt.le hspan hg hap
  have hbl := hh.1.le.trans hl
  have ho : Over L K := by
    obtain ⟨S,hS,he⟩ := hk.1
    refine ⟨S,hS,le_antisymm (he.le.trans (Subgroup.closure_mono
      (Set.union_subset_union_left _ hbl))) ?_⟩
    exact (Subgroup.closure_le _).mpr (Set.union_subset hlt.le
      (fun _ hs => he.symm.le (Subgroup.subset_closure (.inr hs))))
  let := vertexAction hw'
  obtain ⟨R,hr,he,hp,hm⟩ := hq w hw L K (hb.trans hbl) hlt ho hg hap hd hw'
  apply hu.expand_skeleton hw' hc hlt.le hg hap
  refine ⟨R,hr,?_,?_,hm⟩
  · rw [hd.components hw' hu]
    exact he
  rw [hd.components hw' hu]
  exact hp

end Stability.Cuts

namespace Stability.Cuts
open scoped Pointwise
open OMA.S_mo_231710

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E}
    {B H L K : Subgroup G} {r : E → E}

def collisionPairs (A : Set E) (L K : Subgroup G) : Set ((G ⧸ L) × (G ⧸ L)) :=
  {z | ∃ g ∈ K, ∃ p ∈ K, ∃ i, hole A L i g ∧ hole A L i p ∧
    (g : G ⧸ L) ≠ (p : G ⧸ L) ∧ ((g : G ⧸ L),(p : G ⧸ L)) = z}

lemma collision_cover (hf : (slots r L (active L A)).Finite)
    (hr : ∀ (g : G) x, r (g • x) = r x) (ht : ∀ x, ∃ g : G, g • x = r x)
    (hkl : L ≤ K) : Covered K (collisionPairs A L K) := by
  classical
  let D := collisionPairs A L K
  let S := slots r L (active L A)
  let U := {z ∈ S ×ˢ S | ∃ x ∈ D, ∃ g : G, g • x = z}
  have hu : U.Finite := (hf.prod hf).subset (fun _ h => h.1)
  have h (u : U) : ∃ x ∈ D, ∃ g : G, g • x = u.val := u.property.2
  choose f hD ht' using h
  choose t he using ht'
  let : Finite U := hu.to_subtype
  refine ⟨Set.range f,Set.finite_range f,?_⟩
  rintro _ (hx : _ ∈ D)
  obtain ⟨g,hg,p,hp,i,hi,hj,hn,rfl⟩ := hx
  obtain ⟨q,hq⟩ := ht i
  let x := ((g : G ⧸ L),(p : G ⧸ L))
  have atSlot (a : G) (ha : hole A L i a) : q • (a : G ⧸ L) ∈ S :=
    ⟨_,ha,q*a,by rw [mul_smul,smul_inv_smul,hq,hr],rfl⟩
  let u : U := ⟨q • x,⟨atSlot g hi,atSlot p hj⟩,
    x,⟨g,hg,p,hp,i,hi,hj,hn,rfl⟩,q,rfl⟩
  let k := q⁻¹ * t u
  have hk : k • f u = x := by
    rw [show k = q⁻¹ * t u from rfl,mul_smul,he]
    exact inv_smul_smul _ _
  obtain ⟨a,ha,b,_,_,_,_,_,hab⟩ := hD u
  have eq : ((k*a : G) : G ⧸ L) = (g : G ⧸ L) :=
    congrArg Prod.fst ((congrArg (k • ·) hab).trans hk)
  have hm : g⁻¹ * (k*a) ∈ L := QuotientGroup.eq.mp eq.symm
  refine ⟨_,⟨u,rfl⟩,⟨k,?_⟩,hk⟩
  have hka : k*a ∈ K := by simpa using K.mul_mem hg (hkl hm)
  simpa using K.mul_mem hka (K.inv_mem ha)

def Splits (A : Set E) (L K : Subgroup G) (T : Set (Set (Set E))) :=
  ∀ g ∈ K, ∀ p ∈ K, ∀ i, hole A L i g → hole A L i p →
    (g : G ⧸ L) ≠ (p : G ⧸ L) → ∃ c ∈ T, g • A ∈ c ∧ p • A ∉ c

theorem collision_tests (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (hd : Detects A L K) (hcov : Covered K (collisionPairs A L K)) :
    ∃ T : Set (Set (Set E)), T.Finite ∧ (∀ c ∈ T, TestCut A L K c) ∧
      Splits A L K (spread K T) := by
  classical
  obtain ⟨D,hD,h⟩ := hcov
  let U := D ∩ collisionPairs A L K
  have hf : U.Finite := hD.inter_of_left _
  let : Finite U := hf.to_subtype
  have ex (u : U) : ∃ c, TestCut A L K c ∧
      ∀ g ∈ K, ∀ p ∈ K, ((g : G ⧸ L),(p : G ⧸ L)) = u.val → g • A ∈ c ∧ p • A ∉ c := by
    obtain ⟨a,ha',b,hb,_,_,_,hne,he⟩ := u.property.2
    have hn := mt (hd.equivalent ha' hb).mp hne
    unfold testAgree at hn
    push Not at hn
    obtain ⟨c,hc,hn⟩ := hn
    have hsep : ∃ t, TestCut A L K t ∧ a • A ∈ t ∧ b • A ∉ t := by
      rcases hn with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · exact ⟨_,hc,hx,hy⟩
      exact ⟨_,hc.flip,hx,fun hn' => hn' hy⟩
    obtain ⟨t,ht,ht₁,ht₂⟩ := hsep
    refine ⟨t,ht,fun g _ p _ he' => ?_⟩
    have eq := he.trans he'.symm
    exact ⟨(ht.coset ha ha' (congrArg Prod.fst eq)).mpr ht₁,
      fun hh => ht₂ ((ht.coset ha hb (congrArg Prod.snd eq)).mp hh)⟩
  choose f ht he using ex
  refine ⟨Set.range f,Set.finite_range f,?_,?_⟩
  · rintro _ ⟨u,rfl⟩
    exact ht u
  intro g hg p hp i hi hj hn
  obtain ⟨z,hz,k,hk⟩ := h _ ⟨g,hg,p,hp,i,hi,hj,hn,rfl⟩
  let a := k.val⁻¹ * g
  let b := k.val⁻¹ * p
  have ha' : a ∈ K := K.mul_mem (K.inv_mem k.property) hg
  have hb : b ∈ K := K.mul_mem (K.inv_mem k.property) hp
  have hab : ((a : G ⧸ L),(b : G ⧸ L)) = z := by
    change k.val⁻¹ • ((g : G ⧸ L),(p : G ⧸ L)) = z
    exact inv_smul_eq_iff.mpr hk.symm
  have hne : (a : G ⧸ L) ≠ (b : G ⧸ L) := by
    intro h'
    have h'' : ((k.val * a : G) : G ⧸ L) = ((k.val * b : G) : G ⧸ L) :=
      congrArg (k.val • ·) h'
    exact hn (by simpa [a,b] using h'')
  have hmem : z ∈ collisionPairs A L K := by
    refine ⟨a,ha',b,hb,k.val⁻¹ • i,?_,?_,hne,hab⟩
    · simpa only [a,hole,mul_inv_rev,inv_inv,mul_smul,smul_inv_smul] using hi
    simpa only [b,hole,mul_inv_rev,inv_inv,mul_smul,smul_inv_smul] using hj
  let u : U := ⟨z,hz,hmem⟩
  refine ⟨k.val • f u,⟨_,⟨u,rfl⟩,k,rfl⟩,?_⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem,Set.mem_smul_set_iff_inv_smul_mem,
    ← mul_smul,← mul_smul]
  exact he u _ ha' _ hb hab

theorem collision_profile {e : E} (hs : Small G E)
    (he : MulAction.stabilizer G e ≤ B)
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (hb : Isolated A B) (ho : Over B H) (hl : H ≤ L) (hk : L ≤ K)
    (hspan : Spans A H L) (hh : GoodOver A L L) (hap : Apart A L K) :
    ∃ T : Set (Set (Set E)), T.Finite ∧ (∀ c ∈ spread K T, TestCut A L K c) ∧
      Splits A L K (spread K T) ∧
      ∀ u v : AlmostEq A,
        (symmDiff (profiles (spread K T) u.val) (profiles (spread K T) v.val)).Finite := by
  obtain ⟨r,hr⟩ := selector_exists G (active B A)
  have hf := relative_slots hs he (A := A) (fun g => ha g.val g.property) hb hr ho
  have hf' : (slots r L (active L A)).Finite :=
    (hf.image _).subset (slots_subset hl hspan hr.constant)
  have hd := relative_detects hs he ha hb ho hl hk hspan hh hap
  obtain ⟨T,ht,ht',h⟩ := collision_tests ha hd (collision_cover hf' hr.constant hr.reaches hk)
  refine ⟨T,ht,?_,h,?_⟩
  · rintro _ ⟨c,hc,g,rfl⟩
    exact (ht' c hc).shift g.val g.property
  have hs' : Small K E := by
    intro i j t
    apply (hs i j t).subset
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨g.val,hg,rfl⟩
  have hbit : Covariant K (bit (E := E)) := by
    intro g i
    ext x
    obtain ⟨x,rfl⟩ := MulAction.surjective g x
    rw [Set.smul_mem_smul_set_iff]
    exact Set.smul_mem_smul_set_iff
  obtain ⟨_,hr',_,hh'⟩ := finite_response hbit hs' ht (fun c hc => (ht' c hc).1)
  exact fun u v => finite_profiles hr' hh' (x := u.val) (y := v.val) (diff_finite u v)

end Stability.Cuts

/-!
The index for the finite neighborhoods may be any well-ordered type.
For stationarity we look at the least coordinate of decrease anywhere
in a tail. All preceding coordinates then agree throughout that tail.
-/

namespace Stability.Cuts
open Filter

variable {I V J : Type*}

structure Wide (J V : Type*) where
  ball : J → V → Set V
  finite : ∀ k x, (ball k x).Finite
  reverse : ∀ k x, {y | x ∈ ball k y}.Finite

namespace Wide

variable (B : Wide J V)

noncomputable def volume (x : I → V) : Lex (J → ℕ) :=
  toLex fun k => (⋃ i, B.ball k (x i)).ncard

def Preserves (p : Equiv.Perm V) :=
  ∀ k x y, p y ∈ B.ball k (p x) ↔ y ∈ B.ball k x

lemma compare_volumes [Finite I] (x y : I → V) (p : I → Equiv.Perm V)
    (hp : ∀ i, B.Preserves (p i)) (hy : ∀ i, p i (x i) = y i) (k : J)
    (hc : ∀ i j z, z ∈ B.ball k (x i) → p i z ∈ B.ball k (y j) → z ∈ B.ball k (x j)) :
    B.volume x k ≤ B.volume y k := by
  let := Fintype.ofFinite I
  have h := cover_count (fun i => B.ball k (x i)) (fun i => B.ball k (y i))
    (fun _ => B.finite _ _) (fun _ => B.finite _ _) (fun i => ⇑(p i))
    (fun i => (p i).injective) (fun i z hz => by rw [← hy i]; exact (hp i _ _ _).mpr hz)
    hc Finset.univ
  simpa [volume] using h

lemma stabilize [Finite I] (U : Ultrafilter ℕ) (x : ℕ → I → V)
    (p : ℕ → I → Equiv.Perm V) (hp : ∀ n i, B.Preserves (p n i))
    (ht : ∀ᶠ n in U, ∀ i, p n i (x 0 i) = x n i) :
    ∀ᶠ n in U, ∀ k, ∀ᶠ m in U, B.volume (x n) k ≤ B.volume (x m) k := by
  let r (i j : I) (m : ℕ) := (p m i).symm (x m j)
  have h : ∀ᶠ n in U, ∀ i j : I, ∀ v, (∀ᶠ m in U, r i j m = v) → r i j n = v :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => lock_value U (r i j)
  filter_upwards [h,ht] with n hn hn' k
  have hs : ∀ᶠ m in U, ∀ i j : I, ∀ z ∈ B.ball k (x n i),
      (p n i).symm z ∈ B.ball k (r i j m) → (p n i).symm z ∈ B.ball k (r i j n) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (eventually_all_finite (B.finite _ _)).mpr fun z _ => ?_
    by_cases hz : (p n i).symm z ∈ B.ball k (r i j n)
    · exact Eventually.of_forall fun _ _ => hz
    apply Eventually.mono (p := fun m => (p n i).symm z ∉ B.ball k (r i j m))
    · apply Ultrafilter.eventually_not.mpr
      intro he
      have he' : ∀ᶠ m in U, ∃ v ∈ {y | (p n i).symm z ∈ B.ball k y}, r i j m = v :=
        he.mono fun _ hm => ⟨_,hm,rfl⟩
      obtain ⟨v,hv,hv'⟩ := (Ultrafilter.eventually_exists_mem_iff (B.reverse _ _)).mp he'
      exact hz (by rw [hn i j v hv']; exact hv)
    exact fun _ hm hh => (hm hh).elim
  filter_upwards [ht,hs] with m hm hm'
  apply B.compare_volumes _ _ (fun i => (p n i).symm.trans (p m i)) _ _ k
  · intro i j z hz hz'
    have eq (l : ℕ) : (p l i) (r i j l) = x l j := Equiv.apply_symm_apply _ _
    have aux := hm' i j z hz ((hp m i k _ _).mp (by rw [eq]; exact hz'))
    simpa only [eq,Equiv.apply_symm_apply] using (hp n i k _ _).mpr aux
  · intro i l a b
    change p m i _ ∈ B.ball l (p m i _) ↔ _
    rw [hp m i]
    simpa only [Equiv.apply_symm_apply] using
      (hp n i l ((p n i).symm a) ((p n i).symm b)).symm
  · intro i
    simp only [Equiv.trans_apply, ← hn' i, Equiv.symm_apply_apply, hm]

end Wide
end Stability.Cuts

namespace Stability.Cuts.Wide
open Filter

variable {I V J : Type*} [Finite I] (B : Wide J V)

def Homogeneous := ∀ a b : V, ∃ p : Equiv.Perm V, B.Preserves p ∧ p a = b

def Overlap := ∀ a b : V, ∃ k z, z ∈ B.ball k a ∧ z ∈ B.ball k b

lemma lower (ht : B.Homogeneous) (U : Ultrafilter ℕ) (x : ℕ → I → V) :
    ∀ᶠ n in U, ∀ k, ∀ᶠ m in U, B.volume (x n) k ≤ B.volume (x m) k := by
  choose p hp he using fun n i => ht (x 0 i) (x n i)
  exact B.stabilize U x p hp (Eventually.of_forall he)

lemma stationary [LinearOrder J] [WellFoundedLT J] (ht : B.Homogeneous) (x : ℕ → I → V)
    (hx : Antitone (fun n => B.volume (x n))) :
    ∃ n, ∀ m ≥ n, B.volume (x m) = B.volume (x n) := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨n,hn⟩ := (B.lower ht U x).exists
  refine ⟨n,fun m h => (hx h).eq_or_lt.resolve_right ?_⟩
  intro hh
  change B.volume (x m) < B.volume (x n) at hh
  let S := {k : J | ∃ t ≥ n, B.volume (x t) k ≠ B.volume (x n) k}
  have hs : S.Nonempty := by
    obtain ⟨k,_,hl⟩ := hh
    exact ⟨k,m,h,hl.ne⟩
  let k := wellFounded_lt.min S hs
  obtain ⟨t,ht',hne⟩ := (show k ∈ S from wellFounded_lt.min_mem S hs)
  have same (r : ℕ) (hr : n ≤ r) (j : J) (hj : j < k) :
      B.volume (x r) j = B.volume (x n) j := by
    by_contra he
    exact wellFounded_lt.not_lt_min S (show j ∈ S from ⟨r,hr,he⟩) hj
  obtain ⟨r,hr,hr'⟩ := ((hn k).and ((eventually_ge_atTop t).filter_mono
    (Ultrafilter.of_le (atTop : Filter ℕ)))).exists
  have aux (a b : ℕ) (ha : n ≤ a) (hab : a ≤ b) :
      B.volume (x b) k ≤ B.volume (x a) k := by
    by_contra! hlt
    exact (hx hab).not_gt ⟨k,fun j hj => (same a ha j hj).trans
      (same b (ha.trans hab) j hj).symm,hlt⟩
  exact hne (le_antisymm (aux n t le_rfl ht') (hr.trans (aux t r ht' hr')))

def area (x : I → V) (S : Set I) (k : J) := ⋃ i : S, B.ball k (x i)

lemma finite_area (x : I → V) (S : Set I) (k : J) : (B.area x S k).Finite :=
  Set.finite_iUnion fun i => B.finite k (x i)

omit [Finite I] in
lemma divide (x : I → V) (S : Set I) (k : J) :
    B.volume x k = (B.area x S k ∪ B.area x Sᶜ k).ncard := by
  unfold volume area
  simp only [Pi.toLex_apply]
  congr 1
  ext z
  simp only [Set.mem_iUnion,Set.mem_union]
  constructor
  · rintro ⟨i,hi⟩
    by_cases h : i ∈ S
    · exact .inl ⟨⟨i,h⟩,hi⟩
    · exact .inr ⟨⟨i,h⟩,hi⟩
  · rintro (⟨i,hi⟩ | ⟨i,hi⟩) <;> exact ⟨_,hi⟩

lemma rigid (ht : B.Homogeneous) (ho : B.Overlap) (U : Ultrafilter ℕ)
    (x : ℕ → I → V) (hx : ∀ m n, B.volume (x m) = B.volume (x n))
    (i : I) (hi : ∀ m, x m i = x 0 i) :
    ∃ a, ∀ᶠ m in U, x m = a := by
  let S := {j : I | ∃ v, ∀ᶠ m in U, x m j = v}
  have his : i ∈ S := ⟨_,Eventually.of_forall hi⟩
  have hs : ∀ᶠ n in U, ∀ᶠ m in U, ∀ j ∈ S, x m j = x n j := by
    have aux : ∀ᶠ n in U, ∀ j ∈ S, ∀ᶠ m in U, x m j = x n j := by
      refine (eventually_all_finite S.toFinite).mpr fun j hj => ?_
      obtain ⟨v,hv⟩ := hj
      exact hv.mono fun n hn => hn.symm ▸ hv
    exact aux.mono fun _ hn => (eventually_all_finite S.toFinite).mpr hn
  have hv (T : Set I) : ∀ᶠ n in U, ∀ k, ∀ᶠ m in U,
      (B.area (x n) T k).ncard ≤ (B.area (x m) T k).ncard :=
    B.lower ht U (fun m (j : T) => x m j)
  obtain ⟨n,hn,hn₁,hn₂⟩ := (hs.and ((hv S).and (hv Sᶜ))).exists
  refine ⟨x n,?_⟩
  suffices hall : ∀ j, j ∈ S from hn.mono fun _ h => funext fun j => h j (hall j)
  intro j
  by_contra hj
  obtain ⟨k,z,hzi,hzj⟩ := ho (x n i) (x n j)
  have he : ∀ᶠ m in U, Disjoint (B.area (x m) S k) (B.area (x m) Sᶜ k) := by
    have avoid : ∀ᶠ m in U, ∀ t ∈ B.area (x n) S k, ∀ l ∈ Sᶜ, t ∉ B.ball k (x m l) := by
      refine (eventually_all_finite (B.finite_area _ _ _)).mpr fun t _ =>
        (eventually_all_finite (Set.toFinite _)).mpr fun l hl => Ultrafilter.eventually_not.mpr ?_
      intro hm
      have hu : ∀ᶠ m in U, ∃ v ∈ {v | t ∈ B.ball k v}, x m l = v :=
        hm.mono fun _ h => ⟨_,h,rfl⟩
      obtain ⟨v,_,hv'⟩ := (Ultrafilter.eventually_exists_mem_iff (B.reverse _ _)).mp hu
      exact hl ⟨v,hv'⟩
    filter_upwards [hn,avoid] with m hm hav
    apply Set.disjoint_left.mpr
    intro t ht ht'
    obtain ⟨l,hl⟩ := Set.mem_iUnion.mp ht
    obtain ⟨r,hr⟩ := Set.mem_iUnion.mp ht'
    rw [hm l l.property] at hl
    exact hav t (Set.mem_iUnion.mpr ⟨l,hl⟩) r r.property hr
  obtain ⟨m,hm,hm₁,hm₂⟩ := (he.and ((hn₁ k).and (hn₂ k))).exists
  have hne : ¬ Disjoint (B.area (x n) S k) (B.area (x n) Sᶜ k) :=
    fun h => Set.disjoint_left.mp h (Set.mem_iUnion.mpr ⟨⟨i,his⟩,hzi⟩)
      (Set.mem_iUnion.mpr ⟨⟨j,hj⟩,hzj⟩)
  have hlt : B.volume (x n) k < B.volume (x m) k := by
    rw [B.divide _ S,B.divide (x m) S,Set.ncard_union_eq hm
      (B.finite_area _ _ _) (B.finite_area _ _ _)]
    exact (Set.ncard_union_lt (B.finite_area _ _ _) (B.finite_area _ _ _) hne).trans_le
      (Nat.add_le_add hm₁ hm₂)
  rw [hx n m] at hlt
  exact lt_irrefl _ hlt

end Stability.Cuts.Wide

namespace Stability.Cuts.Wide
open Filter

variable {I V C W J : Type*} (B : Wide J V)

noncomputable def shadow (s : Set V) : Lex (J → ℕ) :=
  toLex fun k => (⋃ v ∈ s, B.ball k v).ncard

lemma shadow_range (x : I → V) : B.shadow (Set.range x) = B.volume x := by
  simp [shadow,volume]

lemma volume_move (x : I → V) {p : Equiv.Perm V} (hp : B.Preserves p) :
    B.volume (p ∘ x) = B.volume x := by
  unfold volume
  apply toLex.injective
  funext k
  have h : (⋃ i, B.ball k ((p ∘ x) i)) = ⇑p '' (⋃ i, B.ball k (x i)) := by
    ext z
    obtain ⟨a,rfl⟩ := p.surjective z
    rw [show p a ∈ ⇑p '' (⋃ i, B.ball k (x i)) ↔ a ∈ (⋃ i, B.ball k (x i)) from
      ((mem_carries p _ _).mpr rfl a).symm]
    simp only [Function.comp_apply,Set.mem_iUnion]
    exact exists_congr fun i => hp k (x i) a
  exact (congrArg Set.ncard h).trans (Set.ncard_image_of_injective _ p.injective)

variable {M : Equiv.Perm V → Prop}

def Rich (M : Equiv.Perm V → Prop) :=
  M 1 ∧ ∀ x y : V, ∃ p : Equiv.Perm V, B.Preserves p ∧ M p ∧ p x = y

lemma homogeneous (hm : B.Rich M) : B.Homogeneous := by
  intro x y
  obtain ⟨p,hp,_,he⟩ := hm.2 x y
  exact ⟨p,hp,he⟩

lemma normalize [Finite I] (hm : B.Rich M) (ho : B.Overlap)
    (x : ℕ → I → V) (hx : ∀ m n, B.volume (x m) = B.volume (x n)) :
    ∃ a : I → V, ∀ᶠ m in Ultrafilter.of (atTop : Filter ℕ),
      ∃ p : Equiv.Perm V, M p ∧ p ∘ x m = a := by
  cases isEmpty_or_nonempty I with
  | inl _ =>
    exact ⟨x 0,Eventually.of_forall fun _ => ⟨1,hm.1,funext fun i => isEmptyElim i⟩⟩
  | inr h =>
    obtain ⟨i⟩ := h
    choose p hp hg he using fun n => hm.2 (x n i) (x 0 i)
    let y (n : ℕ) := p n ∘ x n
    have hy (m n : ℕ) : B.volume (y m) = B.volume (y n) := by
      exact (B.volume_move _ (hp m)).trans ((hx m n).trans (B.volume_move _ (hp n)).symm)
    obtain ⟨a,ha⟩ := B.rigid (B.homogeneous hm) ho (Ultrafilter.of (atTop : Filter ℕ)) y hy i
      (fun n => (he n).trans (he 0).symm)
    exact ⟨a,ha.mono fun m hm => ⟨_,hg m,hm⟩⟩

variable [LinearOrder W] [LinearOrder J] [WellFoundedLT J]

theorem measure_wf (hm : B.Rich M) (ho : B.Overlap)
    (d : C → Set V) (hd : ∀ a, (d a).Finite) (w : C → W)
    (hsize : ∀ a b, w a < w b → (d a).ncard ≤ (d b).ncard)
    (hvol : ∀ a b, w a < w b → (d a).ncard = (d b).ncard →
      B.shadow (d a) ≤ B.shadow (d b))
    (hf : ∀ s : Set V, s.Finite → {t | ∃ a, w a = t ∧
      ∃ p : Equiv.Perm V, M p ∧ ⇑p '' d a = s}.Finite) :
    WellFounded (fun a b => w a < w b) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨c,hc⟩
  have hw : StrictAnti (fun n => w (c n)) := strictAnti_nat_of_succ_lt hc
  classical
  have hex : ∃ k, ∃ n, (d (c n)).ncard = k := ⟨_,0,rfl⟩
  obtain ⟨N,hN⟩ := Nat.find_spec hex
  let a (n : ℕ) := c (N + n)
  have hk (n : ℕ) : (d (a n)).ncard = (d (c N)).ncard := by
    refine le_antisymm ?_ (hN.trans_le (Nat.find_min' hex ⟨N+n,rfl⟩))
    cases n with
    | zero => exact le_rfl
    | succ n => exact hsize _ _ (hw (show N < N + (n+1) by omega))
  have hv : Antitone (fun n => B.shadow (d (a n))) := by
    intro m n h
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    exact hvol _ _ (hw (show N + m < N + n by omega)) ((hk n).trans (hk m).symm)
  choose x hx using fun n => Neighborhoods.enumerate_support _ (hd (a n)) (hk n)
  simp_rw [← hx,B.shadow_range] at hv
  obtain ⟨L,hL⟩ := B.stationary (B.homogeneous hm) x hv
  obtain ⟨b,hb⟩ := B.normalize hm ho (fun n => x (L+n)) (fun m n =>
    (hL _ (Nat.le_add_right L m)).trans (hL _ (Nat.le_add_right L n)).symm)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let T := {t | ∃ z, w z = t ∧ ∃ p : Equiv.Perm V,
    M p ∧ ⇑p '' d z = Set.range b}
  have hm : ∀ᶠ n in U, ∃ t ∈ T, w (a (L+n)) = t := by
    filter_upwards [hb] with n hn
    obtain ⟨p,hp,he⟩ := hn
    refine ⟨_,⟨a (L+n),rfl,p,hp,?_⟩,rfl⟩
    rw [← hx,← Set.range_comp,he]
  obtain ⟨t,_,h⟩ := (Ultrafilter.eventually_exists_mem_iff
    (hf _ (Set.finite_range b))).mp hm
  obtain ⟨n,hn⟩ := h.exists
  obtain ⟨m,hm,hgt⟩ := (h.and ((eventually_gt_atTop n).filter_mono
    (Ultrafilter.of_le (atTop : Filter ℕ)))).exists
  exact (hw (show N + (L+n) < N + (L+m) by omega)).ne (hm.trans hn.symm)


abbrev Score (J : Type*) := Lex (J → ℕ)

def pairs (k : J) (p : V × V) : Set V :=
  {z | p.2 ∈ B.ball k p.1 ∧ (z = p.1 ∨ z = p.2)}

noncomputable def primary (a : Set V) : Score J :=
  toLex fun k => (broken (B.ball k) a).ncard

noncomputable def secondary (a : Set V) : Score J :=
  toLex fun k => (broken (B.pairs k) a).ncard

noncomputable def weight (a : Set V) := toLex (B.primary a,B.secondary a)

omit [LinearOrder J] [WellFoundedLT J] in
lemma weight_flip (a : Set V) : B.weight aᶜ = B.weight a := by
  simp only [weight,primary,secondary,broken_flip]

lemma series_le {a b : Score J} (h : ∀ k, a k ≤ b k) : a ≤ b := by
  apply le_of_not_gt
  rintro ⟨k,_,hk⟩
  exact hk.not_ge (h k)

omit [WellFoundedLT J] in
lemma strict_pair {a b c d u v x y : Score J}
    (h : c + d ≤ a + b) (h' : x + y < u + v)
    (ha : toLex (a,u) ≤ toLex (c,x)) (hb : toLex (b,v) ≤ toLex (d,y)) : False := by
  have h₁ : a < c ∨ a = c ∧ u ≤ x := Prod.Lex.toLex_le_toLex.mp ha
  have h₂ : b < d ∨ b = d ∧ v ≤ y := Prod.Lex.toLex_le_toLex.mp hb
  have hl : b ≤ d := h₂.elim LT.lt.le fun e => e.1.le
  rcases h₁ with hh | ⟨rfl,hux⟩
  · exact (add_lt_add_of_lt_of_le hh hl).not_ge h
  rcases h₂ with hh | ⟨_,hvy⟩
  · exact (add_lt_add_right hh _).not_ge h
  exact h'.not_ge (add_le_add hux hvy)

theorem strict_weight {C : Set (Set V)}
    (hb : ∀ a ∈ C, ∀ k, (broken (B.ball k) a).Finite)
    (hp : ∀ a ∈ C, ∀ k, (broken (B.pairs k) a).Finite)
    (hall : ∀ x y, ∃ k, y ∈ B.ball k x) : StrictCuts C B.weight := by
  rintro a ha b hh ⟨x,hx,hx'⟩ ⟨y,hy,hy'⟩
  apply strict_pair
  · exact series_le fun k => (broken_ineq _ _ _ (hb a ha k) (hb b hh k)).1
  · obtain ⟨k,hk⟩ := hall x y
    have h₁ : x ∈ B.pairs k (x,y) := ⟨hk,.inl rfl⟩
    have h₂ : y ∈ B.pairs k (x,y) := ⟨hk,.inr rfl⟩
    have h₃ : (x,y) ∉ broken (B.pairs k) (a ∩ bᶜ) := by
      rintro ⟨⟨z,⟨_,hxz | hyz⟩,hza,hzb⟩,_⟩
      · exact hzb (hxz.symm ▸ hx' : z ∈ b)
      · exact hy ((show z = y from hyz) ▸ hza : y ∈ a)
    have hlt := (broken_ineq _ _ _ (hp a ha k) (hp b hh k)).2 (x,y)
      ⟨⟨⟨x,h₁,hx⟩,y,h₂,hy⟩,⟨x,h₁,hx'⟩,y,h₂,hy'⟩ h₃
    apply lt_of_le_of_ne (series_le fun m =>
      (broken_ineq _ _ _ (hp a ha m) (hp b hh m)).1)
    intro he
    exact hlt.ne (congrArg (fun t : Score J => t k) he)

end Stability.Cuts.Wide

/-!
The primary cost records volumes. The secondary cost counts pairs.
An equivariant family of finite neighborhoods preserves both costs.
The resulting well-founded order feeds the thin generator argument.
-/

namespace Stability.Cuts.Wide
variable {J V : Type*} {B D : Wide J V} {p : Equiv.Perm V} {C : Set (Set V)}

lemma Preserves.pair (hp : B.Preserves p) (k : J) (i : V × V) (z : V) :
    p z ∈ B.pairs k ((Equiv.prodCongr p p) i) ↔ z ∈ B.pairs k i := by
  change p i.2 ∈ B.ball k (p i.1) ∧ (p z = p i.1 ∨ p z = p i.2) ↔ _
  rw [hp k _ _,p.injective.eq_iff,p.injective.eq_iff]
  rfl

lemma Preserves.cost (hp : B.Preserves p) (a : Set V) :
    B.weight (⇑p '' a) = B.weight a := by
  have hf (k : J) := transport_broken (B.ball k) p p (hp k) a
  let q : Equiv.Perm (V × V) := Equiv.prodCongr p p
  have hg (k : J) := transport_broken (B.pairs k) p q (hp.pair k) a
  simp only [weight,primary,secondary,hf,hg,Set.ncard_image_of_injective _ p.injective,
    Set.ncard_image_of_injective _ q.injective]



section
variable [LinearOrder J] [WellFoundedLT J]
lemma Preserves.thin (hp : B.Preserves p)
    (hc : ∀ a, a ∈ C ↔ ⇑p '' a ∈ C) (a : Set V) (ha : a ∈ Thin C B.weight) :
    ⇑p '' a ∈ Thin C B.weight := by
  have aux (b : Set V) (hb : Solid C B.weight b) : Solid C B.weight (⇑p '' b) := by
    intro u hu v hv he h₁ h₂
    have surj (s : Set V) : ∃ t, ⇑p '' t = s :=
      ⟨p ⁻¹' s,Set.image_preimage_eq s p.surjective⟩
    obtain ⟨u,rfl⟩ := surj u
    obtain ⟨v,rfl⟩ := surj v
    rw [← Set.image_union] at he
    rw [hp.cost,hp.cost] at h₁ h₂
    exact hb u ((hc u).mpr hu) v ((hc v).mpr hv) (Set.image_injective.mpr p.injective he) h₁ h₂
  refine ⟨(hc a).mp ha.1,aux a ha.2.1,?_⟩
  have he : (⇑p '' a)ᶜ = ⇑p '' aᶜ := by
    ext y
    obtain ⟨x,rfl⟩ := p.surjective y
    simp only [Set.mem_compl_iff,image_at]
  rw [he]
  exact aux _ ha.2.2

end

lemma pairs_finite (hs : ∀ k x, x ∈ B.ball k x)
    {a : Set V} (k : J) (ha : (broken (B.ball k) a).Finite) :
    (broken (B.pairs k) a).Finite := by
  let S := broken (B.ball k) a
  apply (ha.prod (ha.biUnion fun x _ => B.finite k x)).subset
  rintro ⟨x,y⟩ ⟨⟨z,⟨hy,hz⟩,hza⟩,w,⟨_,hw⟩,hwa⟩
  have aux (v : V) (hv : v = x ∨ v = y) : v ∈ B.ball k x := by
    rcases hv with rfl | rfl
    · exact hs _ _
    · exact hy
  have hx : x ∈ S := ⟨⟨z,aux _ hz,hza⟩,w,aux _ hw,hwa⟩
  exact ⟨hx,Set.mem_iUnion₂.mpr ⟨x,hx,hy⟩⟩

variable [LinearOrder J] [WellFoundedLT J] [OrderBot J]

omit [WellFoundedLT J] in
lemma first_le {a b : Score J} (h : a ≤ b) : a ⊥ ≤ b ⊥ := by
  rcases h.eq_or_lt with rfl | ⟨k,hk,hl⟩
  · exact le_rfl
  rcases (show ⊥ ≤ k from bot_le).eq_or_lt with he | he
  · rw [he]
    exact hl.le
  exact (hk _ he).le

structure Scheme (D B : Wide J V) (C : Set (Set V)) (M : Equiv.Perm V → Prop) : Prop where
  rich : D.Rich M
  overlap : D.Overlap
  preserves : ∀ p, M p → B.Preserves p
  closed : ∀ p, M p → ∀ a, a ∈ C ↔ ⇑p '' a ∈ C
  stay : ∀ k x, x ∈ B.ball k x
  reach : ∀ x y, ∃ k, y ∈ B.ball k x
  bounds : ∀ a ∈ C, (broken (B.ball ⊥) a).Finite
  expand : ∀ a ∈ C, ∀ k, broken (B.ball k) a = ⋃ v ∈ broken (B.ball ⊥) a, D.ball k v
  fibers : ∀ s : Set V, s.Finite → {a ∈ C | broken (B.ball ⊥) a = s}.Finite

variable {M : Equiv.Perm V → Prop} (h : Scheme D B C M)
include h

theorem Scheme.ordered :
    WellFounded (fun a b : C => B.weight a.val < B.weight b.val) := by
  let d (a : C) := broken (B.ball ⊥) a.val
  have hv (a b : C) (hab : B.weight a.val < B.weight b.val) :
      B.primary a.val ≤ B.primary b.val :=
    (Prod.Lex.toLex_lt_toLex.mp hab).elim LT.lt.le fun h => h.1.le
  apply D.measure_wf h.rich h.overlap d (fun a => h.bounds _ a.property)
    (fun a => B.weight a.val)
  · exact fun a b hab => first_le (hv a b hab)
  · intro a b hab _
    have hid (x : C) : B.primary x.val = D.shadow (d x) :=
      congrArg toLex (funext fun k => congrArg Set.ncard (h.expand _ x.property k))
    rw [← hid,← hid]
    exact hv a b hab
  · intro s hs
    apply ((h.fibers _ hs).image B.weight).subset
    rintro _ ⟨a,rfl,q,hq,he⟩
    have hp := h.preserves q hq
    refine ⟨_,⟨(h.closed q hq _).mp a.property,?_⟩,hp.cost a.val⟩
    rw [transport_broken _ q q (hp ⊥)]
    exact he

theorem Scheme.nested_generators (hc : Algebra C) :
    ∃ N : Set (Set V), N ⊆ C ∧ (∀ a ∈ N, aᶜ ∈ N) ∧ Nested (Set.range (profiles N)) ∧
      (∀ p : Equiv.Perm V, M p → ∀ a ∈ N, ⇑p '' a ∈ N) ∧
      ∀ P : Set V → Prop, (∀ x ∈ N, P x) → (∀ x y, P x → P y → P (x ∪ y)) →
        (∀ x, P x → P xᶜ) → ∀ a ∈ C, P a := by
  have hb (a : Set V) (ha : a ∈ C) (k : J) : (broken (B.ball k) a).Finite := by
    rw [h.expand a ha]
    exact (h.bounds a ha).biUnion (fun _ _ => D.finite _ _)
  have hw := B.strict_weight hb (fun a ha k => pairs_finite h.stay k (hb a ha k)) h.reach
  exact ⟨Thin C B.weight,fun _ ha => ha.1,fun _ ha => flip_thin hc ha,thin_profiles hc hw,
    fun p hp => (h.preserves p hp).thin (h.closed p hp),fun P ht hu hp a ha =>
      thin_generate C h.ordered P ht hu hp a ha B.weight_flip⟩

end Stability.Cuts.Wide

namespace Stability.Cuts
open scoped Pointwise

variable {H V : Type*} [Group H] [MulAction H V] {C : Set (Set V)} {R : V → V → Prop}

def constantPair (C : Set (Set V)) (x y : V) := ∀ a ∈ C, x ∈ a ↔ y ∈ a

structure Window (H : Type*) [Group H] [MulAction H V] (C : Set (Set V)) (R : V → V → Prop) where
  rel : V → V → Prop
  n : ℕ
  finite : ∀ x, {y | rel x y}.Finite
  move : ∀ g : H, ∀ x y, rel x y → rel (g • x) (g • y)
  rev : ∀ x y, rel x y → rel y x
  stay : ∀ x, rel x x
  base : ∀ x y, R x y → rel x y
  extra : ∀ x y, rel x y → R x y ∨ constantPair C x y

structure RelativeGraph (H : Type*) [Group H] [MulAction H V] (C : Set (Set V))
    (R : V → V → Prop) : Prop where
  trans : ∀ x y : V, ∃ g : H, g • x = y
  small : Small H V
  closed : ∀ (g : H) a, a ∈ C ↔ g • a ∈ C
  finite : ∀ x, {y | R x y}.Finite
  move : ∀ g : H, ∀ x y, R x y → R (g • x) (g • y)
  rev : ∀ x y, R x y → R y x
  stay : ∀ x, R x x
  connect : ∀ x y, Relation.ReflTransGen (fun u v => R u v ∨ constantPair C u v) x y
  boundary : ∀ a ∈ C, (broken (fun x => {y | R x y}) a).Finite

namespace Window

variable (w : Window H C R)

def join (u : Window H C R) : Window H C R where
  rel x y := w.rel x y ∨ u.rel x y
  n := w.n + 1
  finite x := (w.finite x).union (u.finite x)
  move g x y h := h.imp (w.move g x y) (u.move g x y)
  rev x y h := h.imp (w.rev x y) (u.rev x y)
  stay x := .inl (w.stay x)
  base x y h := .inl (w.base x y h)
  extra x y h := h.elim (w.extra x y) (u.extra x y)

lemma join_step (u : Window H C R) {x y z : V} (h : y ∈ layer w.rel w.n x)
    (hz : u.rel y z) : z ∈ layer (w.join u).rel (w.join u).n x := by
  have mono (k : ℕ) (b : V) (hb : b ∈ layer w.rel k x) :
      b ∈ layer (w.join u).rel k x := by
    induction k generalizing b with
    | zero => exact hb
    | succ k ih =>
      obtain ⟨a,ha,hab⟩ := hb
      exact ⟨a,ih a ha,.inl hab⟩
  exact ⟨y,mono _ _ h,.inr hz⟩

lemma self (k : ℕ) (x : V) : x ∈ layer w.rel k x := by
  induction k with
  | zero => exact rfl
  | succ k ih => exact ⟨x,ih,w.stay x⟩

lemma step (k : ℕ) (x y : V) (hy : y ∈ layer w.rel k x) : y ∈ layer w.rel (k+1) x :=
  ⟨y,hy,w.stay y⟩

lemma same (a : Set V) (ha : a ∈ C) {x y : V} (h : w.rel x y)
    (hx : x ∉ broken (fun z => {v | R z v}) a) (hs : ∀ v, R v v) : x ∈ a ↔ y ∈ a := by
  rcases w.extra x y h with he | he
  · exact ⟨fun h' => Classical.byContradiction fun hn => hx ⟨⟨x,hs x,h'⟩,y,he,hn⟩,
      fun h' => Classical.byContradiction fun hn => hx ⟨⟨y,he,h'⟩,x,hs x,hn⟩⟩
  exact he a ha

lemma expand (a : Set V) (ha : a ∈ C) (hs : ∀ v, R v v) :
    broken (layer w.rel (w.n+1)) a =
      ⋃ v ∈ broken (fun z => {u | R z u}) a, layer w.rel w.n v := by
  ext x
  constructor
  · rintro ⟨⟨y,hy,hay⟩,z,hz,haz⟩
    by_contra hn
    have aux (k : ℕ) (hk : k ≤ w.n + 1) (t : V) (ht : t ∈ layer w.rel k x) :
        x ∈ a ↔ t ∈ a := by
      induction k generalizing t with
      | zero => rw [show t = x from ht]
      | succ k ih =>
        obtain ⟨u,hu,hut⟩ := ht
        have hwide (l : ℕ) (hl : k ≤ l) : u ∈ layer w.rel l x := by
          induction hl with
          | refl => exact hu
          | step _ ih' => exact w.step _ _ _ ih'
        exact (ih (by omega) _ hu).trans (w.same a ha hut
          (fun hh => hn (Set.mem_iUnion₂.mpr
            ⟨u,hh,layer_rev w.rev _ _ _ (hwide w.n (by omega))⟩)) hs)
    exact haz ((aux _ le_rfl _ hz).mp ((aux _ le_rfl _ hy).mpr hay))
  · intro hx
    obtain ⟨u,⟨⟨y,hy,ha'⟩,z,hz,hb⟩,hu⟩ := Set.mem_iUnion₂.mp hx
    have hv := layer_rev w.rev _ _ _ hu
    exact ⟨⟨y,⟨u,hv,w.base _ _ hy⟩,ha'⟩,z,⟨u,hv,w.base _ _ hz⟩,hb⟩

end Window

namespace RelativeGraph
variable (h : RelativeGraph H C R)

def start : Window H C R :=
  ⟨R,0,h.finite,h.move,h.rev,h.stay,fun _ _ h => h,fun _ _ h => .inl h⟩

include h

lemma link (x y : V) (hxy : R x y ∨ constantPair C x y) :
    ∃ w : Window H C R, w.rel x y := by
  rcases hxy with hr | hc
  · exact ⟨h.start,hr⟩
  let P (a b u v : V) := ∃ g : H, g • a = u ∧ g • b = v
  have mv (g : H) (a b u v : V) (hp : P a b u v) : P a b (g • u) (g • v) := by
    obtain ⟨k,rfl,rfl⟩ := hp
    exact ⟨g*k,mul_smul _ _ _,mul_smul _ _ _⟩
  have rev (a b u v : V) (hp : P a b u v) : P b a v u := by
    obtain ⟨k,hk,hk'⟩ := hp
    exact ⟨k,hk',hk⟩
  have eq (a b : V) (hp : P x y a b) : constantPair C a b := by
    obtain ⟨g,rfl,rfl⟩ := hp
    intro c hc'
    have he := hc _ ((h.closed g⁻¹ _).mp hc')
    rwa [Set.mem_smul_set_iff_inv_smul_mem,Set.mem_smul_set_iff_inv_smul_mem,inv_inv] at he
  refine ⟨⟨fun u v => R u v ∨ P x y u v ∨ P y x u v,0,
    fun u => (h.finite u).union ((h.small x u y).union (h.small y u x)),
    fun g u v e => e.imp (h.move g u v) (Or.imp (mv g x y u v) (mv g y x u v)),?_,
    fun u => .inl (h.stay u),fun _ _ e => .inl e,?_⟩,
    .inr (.inl ⟨1,one_smul _ _,one_smul _ _⟩)⟩
  · rintro a b (he | he | he)
    · exact .inl (h.rev _ _ he)
    · exact .inr (.inr (rev _ _ _ _ he))
    exact .inr (.inl (rev _ _ _ _ he))
  rintro a b (he | he | he)
  · exact .inl he
  · exact .inr (eq _ _ he)
  exact .inr (fun c hc => (eq _ _ (rev _ _ _ _ he) c hc).symm)

lemma reach (x y : V) : ∃ w : Window H C R, y ∈ layer w.rel w.n x := by
  induction h.connect x y with
  | refl => exact ⟨h.start,rfl⟩
  | tail _ he ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨u,hu⟩ := h.link _ _ he
    exact ⟨_,w.join_step u hw hu⟩

end RelativeGraph
end Stability.Cuts

/-!
The graph of the finite generating steps may be disconnected.
For a cut in the algebra, its values propagate along every pair
on which all cuts agree. These pairs supply the missing steps.

Each window adds a locally finite selection of such steps. Any two
vertices can be joined in some window. We order the windows with
the unaugmented relation first, so that the initial cost still
bounds the size of the original boundary.
-/

namespace Stability.Cuts
open scoped Pointwise

variable {H V : Type*} [Group H] [MulAction H V] {C : Set (Set V)} {R : V → V → Prop}

def Window.family {I : Type*} (f : I → Window H C R) (r : I → ℕ) : Wide I V where
  ball i := layer (f i).rel (r i)
  finite i := layer_finite (f i).finite _
  reverse i x := (layer_finite (f i).finite _ x).subset fun y hy =>
    layer_rev (f i).rev _ y x hy

lemma Window.preserves {I : Type*} (f : I → Window H C R) (r : I → ℕ) (g : H) :
    (Window.family f r).Preserves (MulAction.toPerm g) := by
  intro i x y
  refine ⟨fun h => ?_,layer_move (f i).move g _ x y⟩
  change g • y ∈ layer (f i).rel (r i) (g • x) at h
  change y ∈ layer (f i).rel (r i) x
  simpa only [inv_smul_smul] using layer_move (f i).move g⁻¹ _ _ _ h

namespace RelativeGraph

variable (h : RelativeGraph H C R)
include h

lemma fibers [Nonempty V] (s : Set V) (hs : s.Finite) :
    {a ∈ C | broken (fun x => {y | R x y}) a = s}.Finite := by
  obtain ⟨v⟩ := ‹Nonempty V›
  apply Set.Finite.of_finite_image (f := fun a => a ∩ insert v s)
  · apply (hs.insert v).powerset.subset
    rintro _ ⟨a,_,rfl⟩
    exact Set.inter_subset_right
  intro a ha b hb he
  have agree (z : V) (hz : z ∈ insert v s) : z ∈ a ↔ z ∈ b := by
    simpa only [Set.mem_inter_iff,hz,and_true] using Set.ext_iff.mp he z
  have aux {x y : V} (hxy : R x y) (hx : x ∉ s) :
      (x ∈ a ↔ y ∈ a) ∧ (x ∈ b ↔ y ∈ b) :=
    ⟨h.start.same a ha.1 hxy (by rwa [ha.2]) h.stay,
     h.start.same b hb.1 hxy (by rwa [hb.2]) h.stay⟩
  ext y
  induction h.connect v y with
  | refl => exact agree v (.inl rfl)
  | @tail x y _ hxy ih =>
    rcases hxy with hxy | hxy
    · by_cases hx : x ∈ s
      · by_cases hy : y ∈ s
        · exact agree y (.inr hy)
        obtain ⟨h₁,h₂⟩ := aux (h.rev _ _ hxy) hy
        exact h₁.trans (ih.trans h₂.symm)
      obtain ⟨h₁,h₂⟩ := aux hxy hx
      exact h₁.symm.trans (ih.trans h₂)
    exact (hxy _ ha.1).symm.trans (ih.trans (hxy _ hb.1))

lemma scheme [Nonempty V] {I : Type*} [LinearOrder I] [WellFoundedLT I] [OrderBot I]
    (f : I ≃ Window H C R) (hf : f ⊥ = h.start) :
    let D := Window.family f (fun i => (f i).n)
    let B := Window.family f (fun i => (f i).n + 1)
    Wide.Scheme D B C (fun p => ∃ g : H, MulAction.toPerm g = p) := by
  intro D B
  have hd (x y : V) : ∃ i, y ∈ D.ball i x := by
    obtain ⟨w,hw⟩ := h.reach x y
    obtain ⟨i,rfl⟩ := f.surjective w
    exact ⟨i,hw⟩
  have he : B.ball ⊥ = fun x => {y | R x y} := by
    change layer (f ⊥).rel ((f ⊥).n+1) = _
    rw [hf]
    funext x
    ext y
    exact layer_one _ _
  constructor
  · refine ⟨⟨1,?_⟩,fun x y => ?_⟩
    · exact Equiv.ext fun x => one_smul H x
    obtain ⟨g,hg⟩ := h.trans x y
    exact ⟨_,Window.preserves f _ g,⟨g,rfl⟩,hg⟩
  · intro a b
    obtain ⟨i,hi⟩ := hd a b
    exact ⟨i,b,hi,(f i).self _ b⟩
  · rintro _ ⟨g,rfl⟩
    exact Window.preserves f _ g
  · rintro _ ⟨g,rfl⟩
    exact h.closed g
  · exact fun i x => (f i).self _ x
  · intro x y
    obtain ⟨i,hi⟩ := hd x y
    exact ⟨i,(f i).step _ _ _ hi⟩
  · rw [he]
    exact h.boundary
  · rw [he]
    exact fun a ha i => (f i).expand a ha h.stay
  · rw [he]
    exact h.fibers

theorem nested [Nonempty V] (hc : Algebra C) :
    ∃ N : Set (Set V), N ⊆ C ∧ (∀ a ∈ N, aᶜ ∈ N) ∧ Nested (Set.range (profiles N)) ∧
      (∀ g : H, ∀ a ∈ N, g • a ∈ N) ∧
      ∀ P : Set V → Prop, (∀ x ∈ N, P x) → (∀ x y, P x → P y → P (x ∪ y)) →
        (∀ x, P x → P xᶜ) → ∀ a ∈ C, P a := by
  classical
  let I := Window H C R
  let : Nonempty I := ⟨h.start⟩
  obtain ⟨lo,wf⟩ := exists_wellFoundedLT I
  let : OrderBot I := WellFoundedLT.toOrderBot I
  let f : I ≃ Window H C R := Equiv.swap (⊥ : I) h.start
  have hf : f ⊥ = h.start := Equiv.swap_apply_left _ _
  obtain ⟨N,hn,hf',hN,hm,hg⟩ := (h.scheme f hf).nested_generators hc
  exact ⟨N,hn,hf',hN,fun g => hm _ ⟨g,rfl⟩,hg⟩

end RelativeGraph
end Stability.Cuts

/-!
Use a transitive action with finite suborbits. A finite set of group
elements produces a locally finite relation by taking their steps
from the base vertex and translating them equivariantly.

A local cut has finite boundary in this relation. Indeed a step of
the original finite set changes only finitely many bits. For each
bit read by the cut, only finitely many starting vertices can move
one of those changes to that bit. The relative space keeps the point
coordinate to ensure this finiteness even for large label stabilizers.
-/

namespace Stability.Cuts
open scoped Pointwise
open OMA.S_mo_231710 Relation

section
variable {H V E : Type*} [Group H] [MulAction H V] [MulAction H E]
    {v : V} {C : Set (Set V)} {f : E → Set V}

theorem relative_orbit (sv : Small H V) (hf : Covariant H f)
    (ht : ∀ x, ∃ g : H, g • v = x)
    (hj : ∀ i j : E, {x | ∃ g : H, g • i = j ∧ g • v = x}.Finite)
    (ha : ∀ x, (symmDiff (row f v) (row f x)).Finite)
    (hc : ∀ (g : H) a, a ∈ C ↔ g • a ∈ C)
    (hr : ∀ a ∈ C, Local f a)
    {S : Set H} (hs : S.Finite)
    (hg : Subgroup.closure ({g : H | constantPair C v (g • v)} ∪ S) = ⊤) :
    ∃ R, RelativeGraph H C R := by
  let D := insert (1 : H) (S ∪ (fun g : H => g⁻¹) '' S)
  let Z := {g : H | constantPair C v (g • v)}
  let B := (fun g : H => g • v) '' D
  let R := moveRel H v B
  have hD : B.Finite := ((hs.union (hs.image _)).insert _).image _
  have invD : ∀ p ∈ D, p⁻¹ ∈ D := by
    rintro p (rfl | h | ⟨q,hq,rfl⟩)
    · exact .inl inv_one
    · exact .inr (.inr ⟨p,h,rfl⟩)
    exact .inr (.inl (by simpa using hq))
  have invZ (p : H) (hp : p ∈ Z) : p⁻¹ ∈ Z := by
    intro c h
    have h' := hp _ ((hc p c).mp h)
    rw [Set.smul_mem_smul_set_iff,Set.mem_smul_set_iff_inv_smul_mem] at h'
    exact h'.symm
  have inv : ∀ p ∈ Z ∪ D, p⁻¹ ∈ Z ∪ D := fun p h => h.imp (invZ p) (invD p)
  have gen : Subgroup.closure (Z ∪ D) = ⊤ := by
    apply top_unique
    rw [← hg]
    exact Subgroup.closure_mono (Set.union_subset_union_right _ (fun _ h => .inr (.inl h)))
  have tr (x y : V) : ∃ g : H, g • x = y := by
    obtain ⟨g,rfl⟩ := ht x
    obtain ⟨p,rfl⟩ := ht y
    exact ⟨p*g⁻¹,by rw [mul_smul,inv_smul_smul]⟩
  have fin : ∀ x, {y | R x y}.Finite := move_finite (fun x y => sv v x y) hD
  have rev : ∀ x y, R x y → R y x := move_reverse invD rfl
  refine ⟨R,tr,sv,hc,fin,move_invariant,rev,?_,?_,?_⟩
  · intro x
    obtain ⟨g,rfl⟩ := ht x
    exact ⟨g,v,⟨1,.inl rfl,one_smul H v⟩,rfl,rfl⟩
  · intro x y
    let T := (fun g : H => g • v) '' (Z ∪ D)
    have hrev : ∀ x y, moveRel H v T x y → moveRel H v T y x := move_reverse inv rfl
    have hw := move_connected ht hrev gen (fun g h => ⟨g,h,rfl⟩) x y
    induction hw with
    | refl => exact .refl
    | tail _ he ih =>
      obtain ⟨g,_,⟨p,hp,rfl⟩,rfl,rfl⟩ := he
      apply ih.tail
      rcases hp with hp | hp
      · right
        intro c h
        have h' := hp _ ((hc g⁻¹ _).mp h)
        rwa [Set.mem_smul_set_iff_inv_smul_mem,Set.mem_smul_set_iff_inv_smul_mem,inv_inv] at h'
      exact .inl ⟨g,_,⟨p,hp,rfl⟩,rfl,rfl⟩
  intro a h
  let N : Neighborhoods V := ⟨fun _ x => {y | R x y},fun _ => fin,
    fun _ x => (fin x).subset fun y hy => rev y x hy⟩
  exact broken_local (N.ball 1) (moved_boundary hf hj hD ha N (fun _ _ => Iff.rfl)) (hr a h)

end

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E} {e : E} {K : Subgroup G}

abbrev RelativeSpace (K : Subgroup G) (A : Set E) (e : E) :=
  MulAction.orbit K (e,A)

def rootPoint (K : Subgroup G) (A : Set E) (e : E) : RelativeSpace K A e :=
  ⟨(e,A),MulAction.mem_orbit_self _⟩

def bits (K : Subgroup G) (A : Set E) (e : E) (i : E) : Set (RelativeSpace K A e) :=
  {x | i ∈ x.val.2}

lemma bits_move : Covariant K (bits K A e) := by
  intro g i
  ext x
  obtain ⟨y,rfl⟩ := MulAction.surjective g x
  rw [Set.smul_mem_smul_set_iff]
  change g.val • i ∈ g.val • y.val.2 ↔ i ∈ y.val.2
  exact Set.smul_mem_smul_set_iff

lemma trans_relative (x : RelativeSpace K A e) : ∃ p : K, p • rootPoint K A e = x := by
  obtain ⟨p,hp⟩ := x.property
  exact ⟨p,Subtype.ext hp⟩

lemma relative_fiber [TopologicalSpace E] [DiscreteTopology E]
    (hc : ∀ i : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p i = i})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (i j : E) (v : RelativeSpace K A e) :
    {z | ∃ g : K, g • i = j ∧ g • v = z}.Finite := by
  have hp := finite_transporter_eval (point_conditions hc ha).1 i j v.val.1
  have hv : (symmDiff v.val.2 A).Finite := by
    obtain ⟨g,rfl⟩ := trans_relative v
    exact ha _ g.val.property
  have hq := finite_fiber_images hc ha ⟨_,hv⟩ i j
  apply Set.Finite.of_finite_image (f := fun x : RelativeSpace K A e => x.val)
    _ Subtype.val_injective.injOn
  apply (hp.prod hq).subset
  rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
  exact ⟨⟨g.val.val,g.val.property,hg,rfl⟩,g.val,hg,rfl⟩

end Stability.Cuts

/-!
Pull the tests on labels back to the orbit of the pair consisting of
the point and the base label. Each test is constant on the steps from
the base point supplied by the subgroup L. Only the finitely many
extra generators require the finite boundary calculation.

The resulting nested cuts need only decode a test using finitely many
members at a time. No finite generation of the full algebra is assumed.
-/

namespace Stability.Cuts
open scoped Pointwise
open OMA.S_mo_231710

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E} {e : E} {L K : Subgroup G}

def traceCut (K : Subgroup G) (A : Set E) (e : E) (c : Set (Set E)) :
    Set (RelativeSpace K A e) := {x | x.val.2 ∈ c}

def traces (A : Set E) (L K : Subgroup G) (e : E) :=
  {a | ∃ c, TestCut A L K c ∧ traceCut K A e c = a}

lemma trace_algebra : Algebra (traces A L K e) := by
  constructor
  · rintro _ ⟨c,hc,rfl⟩
    exact ⟨_,hc.flip,rfl⟩
  rintro _ ⟨c,hc,rfl⟩ _ ⟨d,hd,rfl⟩
  exact ⟨_,hc.meet hd,rfl⟩

lemma trace_move (g : K) (c : Set (Set E)) :
    traceCut K A e (g.val • c) = g • traceCut K A e c := by
  ext x
  obtain ⟨y,rfl⟩ := MulAction.surjective g x
  rw [Set.smul_mem_smul_set_iff]
  change g.val • y.val.2 ∈ g.val • c ↔ y.val.2 ∈ c
  exact Set.smul_mem_smul_set_iff

lemma traces_stable (g : K) (a : Set (RelativeSpace K A e)) :
    a ∈ traces A L K e ↔ g • a ∈ traces A L K e := by
  have aux (p : K) (b) (h : b ∈ traces A L K e) : p • b ∈ traces A L K e := by
    obtain ⟨c,hc,rfl⟩ := h
    exact ⟨_,hc.shift p.val p.property,trace_move p _⟩
  refine ⟨aux g _,fun h => ?_⟩
  have hh := aux g⁻¹ _ h
  exact (inv_smul_smul g a) ▸ hh

lemma traces_local (a : Set (RelativeSpace K A e)) (h : a ∈ traces A L K e) :
    Local (bits K A e) a := by
  obtain ⟨c,⟨⟨S,hs,hr⟩,_⟩,rfl⟩ := h
  exact ⟨S,hs,fun x y h => hr x.val.2 y.val.2 h⟩

lemma Over.generate (ho : Over L K) (Z : Set K) (hz : ∀ g : K, g.val ∈ L → g ∈ Z) :
    ∃ S : Set K, S.Finite ∧ Subgroup.closure (Z ∪ S) = ⊤ := by
  have hl := ho.le
  obtain ⟨T,hT,h⟩ := ho
  let S := (Subtype.val : K → G) ⁻¹' T
  let P := Subgroup.closure (Z ∪ S)
  have hp : K ≤ P.map K.subtype := by
    refine h.le.trans ((Subgroup.closure_le _).mpr ?_)
    rintro g (hg | hg)
    · exact ⟨⟨g,hl hg⟩,Subgroup.subset_closure (.inl (hz _ hg)),rfl⟩
    have hk : g ∈ K := h.symm.le (Subgroup.subset_closure (.inr hg))
    exact ⟨⟨g,hk⟩,Subgroup.subset_closure (.inr hg),rfl⟩
  refine ⟨S,hT.preimage Subtype.val_injective.injOn,top_unique ?_⟩
  intro g _
  obtain ⟨p,hp',he⟩ := hp g.property
  exact (show p = g from Subtype.ext he) ▸ hp'

variable [TopologicalSpace E] [DiscreteTopology E]

theorem trace_graph (hc : ∀ i : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p i = i})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (ho : Over L K) (e : E) : ∃ R, RelativeGraph K (traces A L K e) R := by
  let v := rootPoint K A e
  let Z := {g : K | constantPair (traces A L K e) v (g • v)}
  have hz (g : K) (hg : g.val ∈ L) : g ∈ Z := by
    rintro _ ⟨c,h,rfl⟩
    change A ∈ c ↔ g.val • A ∈ c
    have he : ((1 : G) : G ⧸ L) = (g.val : G ⧸ L) := QuotientGroup.eq.mpr (by simpa using hg)
    simpa using (h.coset ha K.one_mem he).symm
  obtain ⟨S,hs,hg⟩ := ho.generate Z hz
  have hv : Small K (RelativeSpace K A e) := by
    intro x y z
    apply (relative_fiber hc ha x.val.1 y.val.1 z).subset
    rintro _ ⟨g,h,rfl⟩
    exact ⟨g,congrArg (fun t : RelativeSpace K A e => t.val.1) h,rfl⟩
  apply relative_orbit (v := v) hv bits_move trans_relative
    (fun i j => relative_fiber hc ha i j v) _ traces_stable traces_local hs hg
  intro x
  obtain ⟨g,rfl⟩ := trans_relative x
  rw [symmDiff_comm]
  exact ha _ g.val.property

theorem trace_generators
    (hc : ∀ i : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p i = i})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (ho : Over L K) (e : E) :
    ∃ N : Set (Set (RelativeSpace K A e)), N ⊆ traces A L K e ∧
      Nested (Set.range (profiles N)) ∧ (∀ g : K, ∀ a ∈ N, g • a ∈ N) ∧
      (∀ a ∈ traces A L K e, Decodes N a) ∧
      ∀ g p : K, (g.val : G ⧸ L) = (p.val : G ⧸ L) →
        profiles N (g • rootPoint K A e) = profiles N (p • rootPoint K A e) := by
  have : Nonempty (RelativeSpace K A e) := ⟨rootPoint _ _ _⟩
  obtain ⟨R,hR⟩ := trace_graph hc ha ho e
  obtain ⟨N,hn,_,hN,hm,hg⟩ := hR.nested trace_algebra
  refine ⟨N,hn,hN,hm,?_,?_⟩
  · intro a he
    apply decode_local
    exact hg _ (fun x hx => local_one (fun i : N => i.val) ⟨x,hx⟩)
      (local_union _) (local_flip _) _ he
  intro g p he
  ext a
  change g • rootPoint K A e ∈ a.val ↔ p • rootPoint K A e ∈ a.val
  obtain ⟨c,hc,he'⟩ := hn a.property
  rw [← he']
  exact (hc.coset ha g.property he).symm

end Stability.Cuts

/-!
A finite selection from nested generators may decode only part of the
original data. The construction of the core and its fixed points needs
the finite response property but does not use a decoder.
-/

namespace Stability.Cuts
open OMA.S_mo_231710
open scoped Pointwise

variable {E V H : Type*} [Group H] [MulAction H V] [MulAction H E] {f : E → Set V}

structure PartialCoding (H : Type*) [Group H] [MulAction H E] [MulAction H V]
    (f : E → Set V) (N : Set (Set V)) : Prop where
  stable : ∀ (g : H) a, a ∈ N → g • a ∈ N
  nest : Nested (Set.range (profiles N))
  respond : ∃ R : E → Set (Set V), (∀ i, (R i).Finite) ∧ Covariant H R ∧ Responds f R N
  finite_orbits : ∃ T : Set (Set V), T.Finite ∧ N = spread H T
  local_read : ∀ a ∈ N, Local f a

variable {N : Set (Set V)}

abbrev PartialCoding.action (c : PartialCoding H f N) : MulAction H N where
  smul g a := ⟨g • a.val,c.stable _ _ a.property⟩
  one_smul a := Subtype.ext (one_smul H a.val)
  mul_smul g h a := Subtype.ext (mul_smul g h a.val)

lemma PartialCoding.map (c : PartialCoding H f N) (g : H) (x : V) :
    letI := c.action
    profiles N (g • x) = g • profiles N x := by
  let := c.action
  ext a
  obtain ⟨b,rfl⟩ := MulAction.surjective g a
  rw [Set.smul_mem_smul_set_iff]
  exact Set.smul_mem_smul_set_iff

lemma PartialCoding.finite (c : PartialCoding H f N) {x y : V}
    (hd : (symmDiff (row f x) (row f y)).Finite) :
    (symmDiff (profiles N x) (profiles N y)).Finite := by
  obtain ⟨_,hr,_,hh⟩ := c.respond
  exact finite_profiles hr hh hd

variable (c : PartialCoding H f N) (v : V) (hf : Covariant H f)
    (hd : ∀ x y, (symmDiff (row f x) (row f y)).Finite)

include c in
lemma PartialCoding.affected_map {R : E → Set (Set V)} (hc : Covariant H R)
    (g : H) (D : Set E) :
    letI := c.action
    affected R N (g • D) = g • affected R N D := by
  let := c.action
  ext b
  obtain ⟨b,rfl⟩ := MulAction.surjective g b
  rw [Set.smul_mem_smul_set_iff]
  change g • b.val ∈ ⋃ i ∈ g • D, R i ↔ b.val ∈ ⋃ i ∈ D, R i
  constructor
  · intro h
    obtain ⟨_,⟨j,hj,rfl⟩,h'⟩ := Set.mem_iUnion₂.mp h
    rw [hc,Set.smul_mem_smul_set_iff] at h'
    exact Set.mem_iUnion₂.mpr ⟨j,hj,h'⟩
  · intro h
    obtain ⟨j,hj,h'⟩ := Set.mem_iUnion₂.mp h
    exact Set.mem_iUnion₂.mpr ⟨_,Set.smul_mem_smul_set hj,by rw [hc]; exact Set.smul_mem_smul_set h'⟩

include hf c in
lemma PartialCoding.bounded (u : Set E) (hu : (symmDiff (row f v) u).Finite) :
    ∃ n, ∀ g : H, g • u = u →
      (symmDiff (profiles N (g • v)) (profiles N v)).ncard ≤ n := by
  let := c.action
  obtain ⟨R,hr,hc,hresp⟩ := c.respond
  let D := symmDiff (row f v) u
  have ha := affected_finite hr hu N
  refine ⟨(affected R N D).ncard + (affected R N D).ncard,fun g hg => ?_⟩
  have hsub : symmDiff (row f (g • v)) (row f v) ⊆ (g • D) ∪ D := by
    have he : g • D = symmDiff (row f (g • v)) u := by
      change ⇑(MulAction.toPerm g) '' symmDiff (row f v) u = _
      rw [Set.image_symmDiff (MulAction.toPerm g).injective,hf.row_map]
      exact congrArg (symmDiff (g • row f v)) hg
    rw [he]
    have htri := symmDiff_triangle (row f (g • v)) u (row f v)
    rw [symmDiff_comm u (row f v)] at htri
    exact htri
  have hbound := response_bound hresp hsub
  rw [c.affected_map hc] at hbound
  have hfin : (g • affected R N D).Finite := ha.image (g • ·)
  exact (Set.ncard_le_ncard hbound (hfin.union ha)).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add
      (Set.ncard_image_of_injective _ (MulAction.injective g)).le le_rfl))

include c hd in
lemma PartialCoding.real : ∀ a ∈ Set.range (profiles N), (symmDiff a (profiles N v)).Finite := by
  rintro _ ⟨x,rfl⟩
  exact c.finite (hd x v)

include c hd in
lemma PartialCoding.action_exists :
    letI := c.action
    ∃ _act : MulAction H (Core N v), ∀ (g : H) (x : Core N v),
      label (g • x) = g • label x := by
  let := c.action
  let ρ := MulAction.toPermHom H N
  have hs : Stable ρ.range (Set.range (profiles N)) := by
    rintro _ ⟨g,rfl⟩ _ ⟨y,rfl⟩
    exact ⟨g • y,c.map g y⟩
  have ha : ∀ p ∈ ρ.range, (symmDiff (⇑p '' profiles N v) (profiles N v)).Finite := by
    intro p hp
    exact c.real v hd _ (hs _ hp _ ⟨v,rfl⟩)
  let := hullAction ha hs
  exact ⟨MulAction.compHom _ ρ.rangeRestrict,fun _ _ => rfl⟩

include c hd hf in
theorem PartialCoding.core_tree :
    letI := c.action
    ∃ (_act : MulAction H (Core N v)) (T : SimpleGraph (Core N v)), T.IsTree ∧
      (∀ g : H, ∀ x : Core N v, label (g • x) = g • label x) ∧
      (∀ g : H, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y)) ∧
      ∀ u : Set E, (symmDiff (row f v) u).Finite →
        ∃ y : Core N v, ∀ g : H, g • u = u → g • y = y := by
  let := c.action
  obtain ⟨act,he⟩ := c.action_exists v hd
  let w : Core N v := ⟨⟨_,c.finite (hd v v)⟩,allowed_of_mem ⟨v,rfl⟩⟩
  let : Nonempty (Core N v) := ⟨w⟩
  have s := hull_system (profiles N v) c.nest
  refine ⟨act,graph label,s.tree,he,fun g _ _ => graph_smul (MulAction.toPerm g) g (he g),?_⟩
  intro u hu
  obtain ⟨n,hn⟩ := c.bounded v hf u hu
  let K := MulAction.stabilizer H u
  have hg (g : K) (x : Core N v) :
      label (g • x) = ⇑(MulAction.toPerm g.val) '' label x := he _ _
  have hgap (g : K) (x y : Core N v) : gap label (g • x) (g • y) = gap label x y := by
    unfold gap
    rw [hg,hg,← Set.image_symmDiff (MulAction.toPerm g.val).injective,
      Set.ncard_image_of_injective _ (MulAction.toPerm g.val).injective]
  have hle (g : K) (x y : Core N v) (h : label x ⊆ label y) :
      label (g • x) ⊆ label (g • y) := by
    rw [hg,hg]
    exact Set.image_mono h
  have hb : ∀ g : K, gap label (g • w) w ≤ n := by
    intro g
    have ht := hn g.val g.property
    rw [c.map] at ht
    unfold gap
    rw [hg]
    exact ht
  obtain ⟨y,hy⟩ := s.fixed (comparable (c.real v hd)) hgap hle w ⟨n,hb⟩
  exact ⟨y,fun g h => hy ⟨g,h⟩⟩

lemma PartialCoding.cover (c : PartialCoding H f N) :
    letI := c.action
    Covered H (Set.univ : Set N) := by
  let := c.action
  obtain ⟨D,hD,hd⟩ := c.finite_orbits
  refine ⟨Subtype.val ⁻¹' D,hD.preimage Subtype.val_injective.injOn,fun i _ => ?_⟩
  have hi : i.val ∈ spread H D := hd.subset i.property
  obtain ⟨b,hb,g,hg⟩ := hi
  have hb' : b ∈ N := by rw [hd]; exact ⟨_,hb,1,one_smul _ _⟩
  exact ⟨⟨b,hb'⟩,hb,g,Subtype.ext hg⟩

theorem PartialCoding.pair_small (c : PartialCoding H f N) (hf : Covariant H f) (hs : Small H E)
    (hd : ∀ x y, (symmDiff (row f x) (row f y)).Finite)
    {v : V} [MulAction H (Core N v)]
    (he : letI := c.action
          ∀ (g : H) (x : Core N v), label (g • x) = g • label x)
    (x y : Core N v) (hne : x ≠ y) (t : E) :
    {z | ∃ g : H, (g • x = x ∧ g • y = y ∨ g • x = y ∧ g • y = x) ∧ g • t = z}.Finite := by
  let := c.action
  let D := symmDiff (label x) (label y)
  have hD : D.Finite := diff_finite x.val y.val
  obtain ⟨i,hi⟩ := Set.symmDiff_nonempty.mpr (label_inj.ne hne)
  have hv : Varies i.val := by
    rcases hi with ⟨hx,hy⟩ | ⟨hy,hx⟩
    · exact core_varies hx hy
    · exact core_varies hy hx
  apply (hD.biUnion fun j _ => output_fiber hf hs hd hv (c.local_read _ j.property) t).subset
  rintro _ ⟨g,hg,rfl⟩
  have hm : g • D = D := by
    change ⇑(MulAction.toPerm g) '' symmDiff (label x) (label y) = D
    rw [Set.image_symmDiff (MulAction.toPerm g).injective]
    change symmDiff (g • label x) (g • label y) = D
    rw [← he,← he]
    rcases hg with ⟨h,k⟩ | ⟨h,k⟩
    · rw [h,k]
    · rw [h,k,symmDiff_comm]
  exact Set.mem_iUnion₂.mpr ⟨g • i,hm ▸ (show g • i ∈ g • D from Set.smul_mem_smul_set hi),g,rfl,rfl⟩

end Stability.Cuts

namespace Stability.Cuts
open scoped Pointwise
open OMA.S_mo_231710 SimpleGraph

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E} {e : E}
    {B H L K : Subgroup G} {T : Set (Set (Set E))}

lemma trace_prune (hs : Small K E)
    {N : Set (Set (RelativeSpace K A e))} (hn : N ⊆ traces A L K e)
    (hN : Nested (Set.range (profiles N))) (hm : ∀ g : K, ∀ a ∈ N, g • a ∈ N)
    (hd : ∀ a ∈ traces A L K e, Decodes N a)
    (ht : T.Finite) (ht' : ∀ c ∈ spread K T, TestCut A L K c) :
    ∃ M, PartialCoding K (bits K A e) M ∧ M ⊆ traces A L K e ∧
      ∀ c ∈ spread K T, Decodes M (traceCut K A e c) := by
  classical
  have get (c : Set (Set E)) (hc : c ∈ T) : Decodes N (traceCut K A e c) :=
    hd _ ⟨c,ht' c ⟨c,hc,1,one_smul _ _⟩,rfl⟩
  unfold Decodes at get
  choose! S hS hsub hr using get
  let D := ⋃ c ∈ T, S c
  let M := spread K D
  have hf : D.Finite := ht.biUnion hS
  have hle : D ⊆ N := Set.iUnion₂_subset hsub
  have hmn : M ⊆ N := by
    rintro _ ⟨a,ha,g,rfl⟩
    exact hm g _ (hle ha)
  refine ⟨M,⟨spread_closed D,?_,finite_response bits_move hs hf
    (fun a ha => traces_local a (hn (hle ha))),⟨D,hf,rfl⟩,
    fun a ha => traces_local a (hn (hmn ha))⟩,hmn.trans hn,?_⟩
  · rintro a b ⟨_,⟨x,rfl⟩,hx,hx'⟩ ⟨_,⟨y,rfl⟩,hy,hy'⟩
      ⟨_,⟨z,rfl⟩,hz,hz'⟩ ⟨_,⟨t,rfl⟩,ht,ht'⟩
    exact hN ⟨a.val,hmn a.property⟩ ⟨b.val,hmn b.property⟩ ⟨_,⟨x,rfl⟩,hx,hx'⟩
      ⟨_,⟨y,rfl⟩,hy,hy'⟩ ⟨_,⟨z,rfl⟩,hz,hz'⟩ ⟨_,⟨t,rfl⟩,ht,ht'⟩
  rintro _ ⟨c,hc,g,rfl⟩
  change Decodes M (traceCut K A e (g.val • c))
  rw [trace_move]
  refine ⟨_,(hS c hc).image (g • ·),?_,translate_read (hr c hc)
    (fun (_ : K) _ => rfl) g⟩
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨a,Set.mem_iUnion₂.mpr ⟨c,hc,ha⟩,g,rfl⟩

lemma Decodes.agree {V : Type*} {N : Set (Set V)} {a : Set V}
    (h : Decodes N a) {x y : V} (he : profiles N x = profiles N y) :
    x ∈ a ↔ y ∈ a := by
  obtain ⟨_,_,hs,hr⟩ := h
  exact hr x y fun b hb => Set.ext_iff.mp he ⟨b,hs hb⟩

structure Model (A : Set E) (L K : Subgroup G) (T : Set (Set (Set E)))
    {X : Type*} [MulAction K X] (Y : SimpleGraph X) (x : X) : Prop where
  tree : Y.IsTree
  move : ∀ (g : K) u v, Y.Adj u v → Y.Adj (g • u) (g • v)
  finite : Covered K {p : X × X | Y.Adj p.1 p.2}
  small : ∀ u v : X, u ≠ v → ∀ t : E,
    {z | ∃ g : K, (g • u = u ∧ g • v = v ∨ g • u = v ∧ g • v = u) ∧ g • t = z}.Finite
  fixed : ∀ u : AlmostEq A, ∃ v : X, ∀ g : K, g.val • u.val = u.val → g • v = v
  base : ∀ g : K, g.val ∈ L → g • x = x
  detects : ∀ g : K, g • x = x → ∀ c ∈ spread K T, g.val • A ∈ c ↔ A ∈ c

variable [TopologicalSpace E] [DiscreteTopology E]

theorem relative_model (hc : ∀ i : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p i = i})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (ho : Over L K) (e : E) (ht : T.Finite)
    (ht' : ∀ c ∈ spread K T, TestCut A L K c) :
    ∃ (M : Set (Set (RelativeSpace K A e)))
      (_act : MulAction K (Core M (rootPoint K A e))) (x : Core M (rootPoint K A e)),
      Model A L K T (graph label) x := by
  have hs : Small K E := by
    intro i j t
    apply (finite_transporter_eval (point_conditions hc ha).1 i j t).subset
    rintro _ ⟨g,h,rfl⟩
    exact ⟨g.val.val,g.val.property,h,rfl⟩
  obtain ⟨N,hn,hN,hm,hd,_⟩ := trace_generators hc ha ho e
  obtain ⟨M,c,hm',hd'⟩ := trace_prune hs hn hN hm hd ht ht'
  let v := rootPoint K A e
  have fin (x : RelativeSpace K A e) : (symmDiff (row (bits K A e) x) A).Finite := by
    obtain ⟨g,rfl⟩ := trans_relative x
    exact ha _ g.val.property
  have hdiff (x y : RelativeSpace K A e) :=
    diff_finite (A := A) ⟨_,fin x⟩ ⟨_,fin y⟩
  let := c.action
  obtain ⟨act,he⟩ := c.action_exists v hdiff
  let w : Core M v := ⟨⟨_,c.finite (hdiff v v)⟩,allowed_of_mem ⟨v,rfl⟩⟩
  have : Nonempty (Core M v) := ⟨w⟩
  have s := hull_system (profiles M v) c.nest
  have eq (g : K) : label (g • w) = profiles M (g • v) := (he g w).trans (c.map g v).symm
  refine ⟨M,act,w,s.tree,fun g _ _ => graph_smul (MulAction.toPerm g) g (he g),
    s.cover he c.cover,c.pair_small bits_move hs hdiff he,?_,?_,?_⟩
  · intro u
    have hu : (symmDiff (row (bits K A e) v) u.val).Finite := by
      rw [symmDiff_comm]; exact u.property
    obtain ⟨n,hn⟩ := c.bounded v bits_move u.val hu
    let P := MulAction.stabilizer K u.val
    have sub (g : P) (a b : Core M v) (h : label a ⊆ label b) :
        label (g • a) ⊆ label (g • b) := by
      change label (g.val • a) ⊆ label (g.val • b)
      rw [he,he]
      exact Set.image_mono h
    have he' (g : P) (a : Core M v) : label (g • a) = g • label a := he g.val a
    have hb (g : P) : gap label (g • w) w ≤ n := by
      change (symmDiff (label (g.val • w)) (label w)).ncard ≤ n
      rw [eq]
      exact hn g.val g.property
    obtain ⟨y,hy⟩ := s.fixed (comparable (c.real v hdiff)) (gap_move he') sub w ⟨n,hb⟩
    exact ⟨y,fun g h => hy ⟨g,h⟩⟩
  · intro g hg
    apply label_inj
    rw [eq]
    ext a
    change g • v ∈ a.val ↔ v ∈ a.val
    obtain ⟨d,hh,h⟩ := hm' a.property
    rw [← h]
    have hcos : ((1 : G) : G ⧸ L) = (g.val : G ⧸ L) :=
      QuotientGroup.eq.mpr (by simpa using hg)
    change g.val • A ∈ d ↔ A ∈ d
    simpa using hh.coset ha K.one_mem hcos
  intro g hg a ha'
  have hp : profiles M (g • v) = profiles M v := by rw [← eq,hg]; rfl
  exact (hd' _ ha').agree hp

end Stability.Cuts

/-!
Choose a test separating the base fibre from one other fibre.
Together with the collision tests this forces a proper stabilizer
in which the translated active blocks are pairwise disjoint.
-/

namespace Stability.Cuts
open scoped Pointwise
open OMA.S_mo_231710 SimpleGraph

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E} {e : E}
    {B H L K : Subgroup G} {T : Set (Set (Set E))}

def IsolatedIn (A : Set E) (L J : Subgroup G) :=
  ∀ g ∈ J, ∀ i ∈ active L A, g • i ∈ active L A → g ∈ L

def anchor (K : Subgroup G) {X : Type*} [MulAction K X] (x : X) :=
  (MulAction.stabilizer K x).map K.subtype

section
variable {X : Type*} [MulAction K X] {Y : SimpleGraph X} {x : X}

lemma anchor_mem {g : K} : g.val ∈ anchor K x ↔ g • x = x := by
  constructor
  · rintro ⟨p,hp,h⟩
    have hpg : p = g := Subtype.ext h
    subst p
    exact hp
  intro h
  exact ⟨g,h,rfl⟩

lemma anchor_le : anchor K x ≤ K := by
  rintro _ ⟨g,_,rfl⟩
  exact g.property

lemma Model.isolates (h : Model A L K T Y x) (hT : Splits A L K (spread K T)) :
    IsolatedIn A L (anchor K x) := by
  rintro _ ⟨g,hg,rfl⟩ i hi hj
  change g.val • i ∈ active L A at hj
  change g.val ∈ L
  by_contra hn
  have hne : ((1 : G) : G ⧸ L) ≠ (g.val : G ⧸ L) := by
    intro he
    exact hn (by simpa using QuotientGroup.eq.mp he)
  obtain ⟨c,hc,h₁,h₂⟩ := hT 1 K.one_mem g.val g.property (g.val • i)
    (by simpa [hole] using hj) (by simpa [hole] using hi) hne
  rw [one_smul] at h₁
  exact h₂ ((h.detects g hg c hc).mpr h₁)

lemma Model.bounds (h : Model A L K T Y x) (hl : L ≤ K)
    {p : G} (hp : p ∈ K) {c : Set (Set E)} (hc : c ∈ T)
    (hd : ¬ (p • A ∈ c ↔ A ∈ c)) : L ≤ anchor K x ∧ anchor K x < K := by
  refine ⟨fun g hg => (anchor_mem (g := ⟨g,hl hg⟩)).mpr (h.base _ hg),
    anchor_le,fun hk => ?_⟩
  exact hd (h.detects ⟨p,hp⟩ (anchor_mem.mp (hk hp)) c ⟨c,hc,1,one_smul _ _⟩)

end

variable [TopologicalSpace E] [DiscreteTopology E]

theorem isolation_tree (hc : ∀ i : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p i = i})
    (he : MulAction.stabilizer G e ≤ B)
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (hb : Isolated A B) (ho : Over B H) (hl : H ≤ L) (hk : L < K) (hok : Over L K)
    (hspan : Spans A H L) (hh : GoodOver A L L) (hap : Apart A L K) :
    ∃ (T : Set (Set (Set E))) (M : Set (Set (RelativeSpace K A e)))
      (_act : MulAction K (Core M (rootPoint K A e))) (x : Core M (rootPoint K A e)),
      Model A L K T (graph label) x ∧ L ≤ anchor K x ∧ anchor K x < K ∧
        IsolatedIn A L (anchor K x) := by
  have small : Small G E := by
    intro i j t
    apply (finite_transporter_eval (point_conditions hc ha).1 i j t).subset
    rintro _ ⟨g,h,rfl⟩
    exact ⟨g.val,g.property,h,rfl⟩
  obtain ⟨T,ht,ht',hsp,_⟩ := collision_profile small he ha hb ho hl hk.le hspan hh hap
  have hd := relative_detects small he ha hb ho hl hk.le hspan hh hap
  obtain ⟨p,hp,hn⟩ : ∃ p ∈ K, p ∉ L := by
    by_contra! h
    exact hk.not_ge (fun _ h' => h _ h')
  rw [← hd.exact_group] at hn
  obtain ⟨c,hc',hd'⟩ : ∃ c, TestCut A L K c ∧ ¬ (p • A ∈ c ↔ A ∈ c) := by
    by_contra! h
    exact hn ⟨hp,h⟩
  have ht'' : ∀ d ∈ spread K (insert c T), TestCut A L K d := by
    rintro _ ⟨d,hd,g,rfl⟩
    rcases Set.mem_insert_iff.mp hd with rfl | hd
    · exact hc'.shift g.val g.property
    exact ht' _ ⟨d,hd,g,rfl⟩
  obtain ⟨M,act,x,hm⟩ := relative_model hc ha hok e (ht.insert c) ht''
  obtain ⟨h₁,h₂⟩ := hm.bounds hk.le hp (Set.mem_insert _ _) hd'
  refine ⟨_,M,act,x,hm,h₁,h₂,hm.isolates ?_⟩
  intro g hg y hy i hi hj hn
  obtain ⟨d,⟨b,hb',k,rfl⟩,hu,hv⟩ := hsp g hg y hy i hi hj hn
  exact ⟨_,⟨b,Set.mem_insert_of_mem _ hb',k,rfl⟩,hu,hv⟩

theorem isolation_reduction
    (hc : ∀ i : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p i = i})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite) (e : E)
    (step : ∀ w : AlmostEq A, active (MulAction.stabilizer G e) w.val = ∅ →
      ∀ L K : Subgroup G, MulAction.stabilizer G e ≤ L → Over L K →
        GoodOver w.val L L → Apart w.val L K →
        ∀ T (M : Set (Set (RelativeSpace K w.val e)))
          [_act : MulAction K (Core M (rootPoint K w.val e))] (x : Core M (rootPoint K w.val e)),
          Model w.val L K T (graph label) x → L ≤ anchor K x → anchor K x < K →
          IsolatedIn w.val L (anchor K x) →
          ∀ U, Segment w.val L U → ∃ V, U ≤ V ∧ Segment w.val K V) : HasTree G A := by
  apply apart_reduction hc ha e
  intro w hw B hb _ hi H K hh hk L hl hlt hspan hg hap U hu
  have hw' : ∀ g ∈ G, (symmDiff (⇑g '' w.val) w.val).Finite :=
    fun g h => diff_finite (A := A) ⟨_,image_finite ha g h w⟩ w
  have hbl := hh.1.le.trans hl
  have ho : Over L K := by
    obtain ⟨S,hS,he⟩ := hk.1
    refine ⟨S,hS,le_antisymm (he.le.trans (Subgroup.closure_mono
      (Set.union_subset_union_left _ hbl))) ?_⟩
    exact (Subgroup.closure_le _).mpr (Set.union_subset hlt.le
      (fun _ hs => he.symm.le (Subgroup.subset_closure (.inr hs))))
  obtain ⟨T,M,act,x,hm,h₁,h₂,his⟩ := isolation_tree hc hb hw' hi hh.1 hl hlt ho hspan hg hap
  exact step w hw L K (hb.trans hbl) ho hg hap T M x hm h₁ h₂ his U hu

end Stability.Cuts

/-!
A subgroup P of the stabilizer of x colors the branches at x.
We distinguish every branch represented in P F, for a finite set F.
On each translated path the color extends across x if P contains
the transporters between the chosen representatives.
-/
namespace Stability.Cuts

open SimpleGraph Relation

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {K P : Subgroup G}
    {X : Type*} [MulAction K X] {Y : SimpleGraph X} {x u v : X} {F : Set X}

/-!
Delete one incident edge at a time. The vertices disconnected from x
by that deletion form the corresponding branch. This description
also works when a point of F is not adjacent to x, since deleting
a nonexistent edge disconnects no vertices.
-/
def branchColor (Y : SimpleGraph X) (x : X) (F : Set X) (K P : Subgroup G) [MulAction K X]
    (z : X) :=
  ∃ y ∈ F, ∃ p : K, p.val ∈ P ∧ ¬ (Y.deleteEdges {s(x,p • y)}).Reachable x z

lemma branchColor.step (hu : u ≠ x) (hv : v ≠ x) (h : Y.Adj u v)
    (hc : branchColor Y x F K P u) : branchColor Y x F K P v := by
  obtain ⟨y,hy,p,hp,hn⟩ := hc
  refine ⟨y,hy,p,hp,fun hr => hn (hr.trans (Adj.reachable (deleteEdges_adj.mpr ⟨h.symm,?_⟩)))⟩
  rw [Set.mem_singleton_iff,Sym2.eq_iff]
  exact fun he => he.elim (fun e => hv e.1) (fun e => hu e.2)

/-!
Only transporters of points different from x are required.
This exception permits a large stabilizer at the base vertex.
-/
def capturesAt (K P : Subgroup G) [MulAction K X] (x : X) (F : Set X) :=
  ∀ g : K, g • x = x → ∀ u ∈ F, u ≠ x → g • u ∈ F → g.val ∈ P

lemma branchColor.at_neighbor (ht : Y.IsTree) (hp : P ≤ anchor K x)
    (hc : capturesAt K P x F) (ha : Y.Adj x v) (g : K) (hg : g • x = x)
    (hf : g⁻¹ • v ∈ F) : branchColor Y x F K P v ↔ g.val ∈ P := by
  constructor
  · rintro ⟨y,hy,p,hm,hn⟩
    have he : s(x,v) = s(x,p • y) := by
      by_contra hne
      exact hn (Adj.reachable (deleteEdges_adj.mpr ⟨ha,hne⟩))
    have hv : v = p • y := by simpa [ha.ne.symm] using he
    have hpx := anchor_mem.mp (hp hm)
    have hy' : y ≠ x := fun h => ha.ne (hv.trans (by rw [h,hpx])).symm
    have hgp : (g⁻¹ * p : K).val ∈ P := hc _ (by rw [mul_smul,hpx,inv_smul_eq_iff.mpr hg.symm])
      y hy hy' (by rwa [mul_smul,← hv])
    have h := P.mul_mem hm (P.inv_mem hgp)
    change p.val * (g.val⁻¹ * p.val)⁻¹ ∈ P at h
    simpa using h
  intro h
  refine ⟨_,hf,g,h,?_⟩
  rw [smul_inv_smul]
  exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht.2 ha)

variable {r : X → K}

/-!
For every z that can be moved to x choose r z moving it there.
When g takes z to x, the element g times the inverse of r z fixes x.
Membership of this element in P supplies the missing color at x.
At all remaining vertices the color depends only on the branch.
-/
open scoped Classical in
def pathColor (Y : SimpleGraph X) (x : X) (F : Set X) (P : Subgroup G) (r : X → K)
    (g : K) (z : X) :=
  if _ : g • z = x then (g * (r z)⁻¹).val ∈ P else branchColor Y x F K P (g • z)

lemma pathColor.left (ht : Y.IsTree) (hm : ∀ (g : K) a b, Y.Adj a b → Y.Adj (g • a) (g • b))
    (hr : ∀ z, ∀ g : K, g • z = x → r z • z = x)
    (hp : P ≤ anchor K x) (hc : capturesAt K P x F)
    (ha : Y.Adj u v) (hf : r u • v ∈ F) (g : K) (hu : g • u = x) :
    pathColor Y x F P r g u ↔ pathColor Y x F P r g v := by
  have h := hm g _ _ ha
  rw [hu] at h
  have he := hr u g hu
  have hg : (g * (r u)⁻¹) • x = x := by rw [mul_smul,inv_smul_eq_iff.mpr he.symm,hu]
  have hf' : (g * (r u)⁻¹)⁻¹ • g • v ∈ F := by
    rwa [mul_inv_rev,inv_inv,mul_smul,inv_smul_smul]
  simpa only [pathColor,dif_pos hu,dif_neg h.ne.symm] using
    (branchColor.at_neighbor ht hp hc h _ hg hf').symm

lemma pathColor.edge (ht : Y.IsTree) (hm : ∀ (g : K) a b, Y.Adj a b → Y.Adj (g • a) (g • b))
    (hr : ∀ z, ∀ g : K, g • z = x → r z • z = x)
    (hp : P ≤ anchor K x) (hc : capturesAt K P x F)
    (ha : Y.Adj u v) (hf : r u • v ∈ F) (hf' : r v • u ∈ F) (g : K) :
    pathColor Y x F P r g u ↔ pathColor Y x F P r g v := by
  by_cases hu : g • u = x
  · exact pathColor.left ht hm hr hp hc ha hf g hu
  by_cases hv : g • v = x
  · exact (pathColor.left ht hm hr hp hc ha.symm hf' g hv).symm
  simp only [pathColor,dif_neg hu,dif_neg hv]
  exact ⟨branchColor.step hu hv (hm g _ _ ha),branchColor.step hv hu (hm g _ _ ha).symm⟩

/-!
Taking both orientations of every edge along one finite path gives
a finite list of representatives that works for all its translates.
Enlarging the list is allowed, provided P captures the additional
transporters. This permits taking a union over the generators.
-/
theorem color_path (ht : Y.IsTree) (hm : ∀ (g : K) a b, Y.Adj a b → Y.Adj (g • a) (g • b))
    (hr : ∀ z, ∀ g : K, g • z = x → r z • z = x) (v : X) :
    ∃ D : Set X, D.Finite ∧ ∀ F, D ⊆ F → ∀ P ≤ anchor K x, capturesAt K P x F →
      ∀ g : K, pathColor Y x F P r g x ↔ pathColor Y x F P r g v := by
  have hw := ht.1.preconnected x v
  rw [reachable_iff_reflTransGen] at hw
  induction hw with
  | refl => exact ⟨∅,Set.finite_empty,fun _ _ _ _ _ _ => Iff.rfl⟩
  | @tail u v _ ha ih =>
    obtain ⟨D,hD,h⟩ := ih
    refine ⟨insert (r u • v) (insert (r v • u) D),(hD.insert _).insert _,?_⟩
    intro F hf P hp hc g
    have hsub : D ⊆ F := fun _ hy => hf (.inr (.inr hy))
    exact (h F hsub P hp hc g).trans (pathColor.edge ht hm hr hp hc ha
      (hf (.inl rfl)) (hf (.inr (.inl rfl))) g)

end Stability.Cuts

namespace Stability.Cuts
open SimpleGraph

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {K L P : Subgroup G}
    {X : Type*} [MulAction K X] {Y : SimpleGraph X} {x : X} {A : Set E}
    {T : Set (Set (Set E))} {e : E}

lemma Model.transport (h : Model A L K T Y x) (e : E) (u v : X) :
    {i | ∃ g : K, g • x = x ∧ u ≠ x ∧ g • u = v ∧ g • e = i}.Finite := by
  by_cases hex : ∃ g : K, g • x = x ∧ u ≠ x ∧ g • u = v
  · obtain ⟨p,hp,hn,hv⟩ := hex
    apply ((h.small x u hn.symm e).image (p • ·)).subset
    rintro _ ⟨g,hg,_,he,rfl⟩
    refine ⟨(p⁻¹*g) • e,⟨p⁻¹*g,.inl ⟨?_,?_⟩,rfl⟩,?_⟩
    · rw [mul_smul,hg,inv_smul_eq_iff.mpr hp.symm]
    · rw [mul_smul,he,inv_smul_eq_iff.mpr hv.symm]
    simp only [mul_smul,smul_inv_smul]
  apply Set.finite_empty.subset
  rintro _ ⟨g,hg,hn,he,_⟩
  exact (hex ⟨g,hg,hn,he⟩).elim

lemma Model.capture (h : Model A L K T Y x) (hl : L ≤ anchor K x)
    (he : MulAction.stabilizer G e ≤ L) {F : Set X} (hf : F.Finite)
    {W : Set G} (hw : W.Finite) (hw' : W ⊆ anchor K x) :
    ∃ P, Over L P ∧ P ≤ anchor K x ∧ W ⊆ P ∧ capturesAt K P x F := by
  classical
  let S := {i | ∃ g : K, g • x = x ∧ (∃ u ∈ F, u ≠ x ∧ g • u ∈ F) ∧ g • e = i}
  have hs : S.Finite := by
    apply (hf.biUnion fun u _ => hf.biUnion fun v _ => h.transport e u v).subset
    rintro _ ⟨g,hg,⟨u,hu,hn,hgu⟩,rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨u,hu,Set.mem_iUnion₂.mpr ⟨_,hgu,g,hg,hn,rfl,rfl⟩⟩
  have get : ∀ i ∈ S, ∃ p : K, p • x = x ∧ p • e = i := by
    rintro _ ⟨g,hg,_,rfl⟩
    exact ⟨g,hg,rfl⟩
  choose! p hp ht using get
  let D := W ∪ (fun i => (p i).val) '' S
  let P := Subgroup.closure ((L : Set G) ∪ D)
  have ho : Over L P := ⟨D,hw.union (hs.image _),rfl⟩
  have hd : D ⊆ P := fun _ hd => Subgroup.subset_closure (.inr hd)
  refine ⟨P,ho,(Subgroup.closure_le _).mpr (Set.union_subset hl
    (Set.union_subset hw' (Set.image_subset_iff.mpr ?_))),fun _ h' => hd (.inl h'),?_⟩
  · exact fun i hi => anchor_mem.mpr (hp i hi)
  intro g hg u hu hn hv
  have hi : g • e ∈ S := ⟨g,hg,⟨u,hu,hn,hv⟩,rfl⟩
  have hm : (p (g • e)).val ∈ P := hd (.inr ⟨_,hi,rfl⟩)
  have hm' : (p (g • e)).val⁻¹ * g.val ∈ P := by
    apply ho.le
    apply he
    change ((p (g • e))⁻¹ * g) • e = e
    rw [mul_smul,inv_smul_eq_iff.mpr (ht _ hi).symm]
  simpa using P.mul_mem hm hm'

theorem Model.anchor_over (h : Model A L K T Y x) (he : MulAction.stabilizer G e ≤ L)
    (ho : Over L K) : Over L (anchor K x) := by
  classical
  let Z := {g : K | g.val ∈ L}
  obtain ⟨S,hs,hgen⟩ := ho.generate Z (fun _ h => h)
  have hl : L ≤ anchor K x :=
    fun g hg => (anchor_mem (g := ⟨g,ho.le hg⟩)).mpr (h.base _ hg)
  have lift (z : X) : ∃ p : K, ∀ g : K, g • z = x → p • z = x := by
    by_cases hex : ∃ p : K, p • z = x
    · obtain ⟨p,hp⟩ := hex
      exact ⟨p,fun _ _ => hp⟩
    exact ⟨1,fun g hg => (hex ⟨g,hg⟩).elim⟩
  choose r hr using lift
  choose D hD hc using color_path h.tree h.move hr
  let F := ⋃ s ∈ S, D (s • x)
  have hf : F.Finite := hs.biUnion (fun _ _ => hD _)
  let a (s : K) := (r (s • x) * s).val
  have ha (s : K) : a s ∈ anchor K x := by
    apply anchor_mem.mpr
    rw [mul_smul]
    exact hr _ s⁻¹ (inv_smul_smul s x)
  let W := a '' insert 1 S
  have hw : W.Finite := (hs.insert _).image _
  have hw' : W ⊆ anchor K x := Set.image_subset_iff.mpr fun s _ => ha s
  obtain ⟨P,hp,hpx,hwP,hcap⟩ := h.capture hl he hf hw hw'
  have hpa (s : K) (hs' : s ∈ Z ∪ S) : a s ∈ P := by
    rcases hs' with hz | hs'
    · have hrx : (r x).val ∈ P := by
        have := hwP (show a 1 ∈ W from ⟨_,.inl rfl,rfl⟩)
        simpa [a] using this
      unfold a
      rw [h.base s hz]
      exact P.mul_mem hrx (hp.le hz)
    exact hwP ⟨_,.inr hs',rfl⟩
  let C (g : K) := pathColor Y x F P r g x
  have step (s : K) (hs' : s ∈ Z ∪ S) (g : K) : C g ↔ C (g*s) := by
    have hp' : C g ↔ pathColor Y x F P r g (s • x) := by
      rcases hs' with hz | hs'
      · rw [h.base _ hz]
      exact hc _ F (fun _ h' => Set.mem_iUnion₂.mpr ⟨s,hs',h'⟩) P hpx hcap g
    rw [hp']
    simp only [C,pathColor,mul_smul]
    by_cases he' : g • s • x = x
    · simp only [dif_pos he']
      have hx : (r x).val ∈ P := by
        have := hwP (show a 1 ∈ W from ⟨_,.inl rfl,rfl⟩)
        simpa [a] using this
      have hh := P.mul_mem (hpa s hs') (P.inv_mem hx)
      have eq : (g * (r (s • x))⁻¹).val * (a s * (r x).val⁻¹) =
          (g * s * (r x)⁻¹).val := by simp [a,mul_assoc]
      rw [← eq]
      exact ⟨fun h' => P.mul_mem h' hh,fun h' => by simpa only [mul_inv_cancel_right] using P.mul_mem h' (P.inv_mem hh)⟩
    simp [he']
  have all (s : K) (g : K) : C g ↔ C (g*s) := by
    have hm : s ∈ Subgroup.closure (Z ∪ S) := by rw [hgen]; trivial
    induction hm using Subgroup.closure_induction generalizing g with
    | mem s hs' => exact step s hs' g
    | one => rw [mul_one]
    | mul s t _ _ hs' ht => rw [← mul_assoc]; exact (hs' g).trans (ht _)
    | inv s _ hs' => simpa only [inv_mul_cancel_right] using (hs' (g*s⁻¹)).symm
  have hx : (r x).val ∈ P := by
    have := hwP (show a 1 ∈ W from ⟨_,.inl rfl,rfl⟩)
    simpa [a] using this
  have h₁ : C 1 := by simpa [C,pathColor] using P.inv_mem hx
  have hle : anchor K x ≤ P := by
    rintro _ ⟨g,hg,rfl⟩
    have hh : (g * (r x)⁻¹).val ∈ P := by
      simpa only [C,pathColor,one_mul,dif_pos (show g • x = x from hg)] using (all g 1).mp h₁
    change g.val ∈ P
    simpa using P.mul_mem hh hx
  rwa [le_antisymm hle hpx]

end Stability.Cuts

/-!
Suppose the base stabilizer N of the first tree agrees on all the corners.
Within N it suffices to read the individual coordinates outside the union
of the N-translates of the active block. A shrinking rift argument uses
holes in the ambient group even when their fibres lie outside N.
-/
namespace Stability.Cuts
open scoped Pointwise
open OMA.S_mo_231710

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E}
    {L N K : Subgroup G} {g : G}

structure CornerAgreement (A : Set E) (L N K : Subgroup G) : Prop where
  cover : ∀ i ∈ active N A, coveredBy A L K i
  same : ∀ i j p q, p ∈ K → q ∈ K → hole A L i p → hole A L j q →
    uniformAt A L K i j p → uniformAt A L K j i q →
    ∀ g ∈ N, g • A ∈ outsideCorner i j (p • A) (q • A) ↔
      A ∈ outsideCorner i j (p • A) (q • A)

lemma CornerAgreement.reduce (h : CornerAgreement A L N K) (hn : N ≤ K)
    (hc : IsolatedIn A L K) (hg : g ∈ N)
    {i : E} (hi : i ∈ rift A L g) (hu : coveredBy A L N i) :
    ∃ p ∈ N, p ∉ L ∧ rift A L p ⊂ rift A L g := by
  obtain ⟨p,hp,hpi⟩ := hu
  have hpl : p ∉ L := by
    intro hm
    apply hi.1
    simpa only [smul_inv_smul] using active_move hm (show p⁻¹ • i ∈ active L A from hpi)
  refine ⟨p,hp,hpl,?_,fun he => (he hi).2.1 hpi⟩
  intro j hj
  obtain ⟨q,hq,hqj⟩ := h.cover j (rift_active hp hj)
  have hc' : captures A L K L := hc
  have hqi : ¬ hole A L i q := by
    intro he
    have hm := hc'.same (hn hp) hq hpi he
    apply hj.2.1
    simpa only [hole,mul_smul,smul_inv_smul] using active_move hm
      (show q⁻¹ • j ∈ active L A from hqj)
  have hu := uniform_of_capture hc' le_rfl (hn hp) hpi (j := j) hj.2.1
  have hv := uniform_of_capture hc' le_rfl hq hqj (j := i) hqi
  have fixed := h.same i j p q (hn hp) hq hpi hqj hu hv
  have ha : A ∉ outsideCorner i j (p • A) (q • A) := by
    intro he
    exact ((fixed p hp).mpr he).2 Iff.rfl
  have eq : i ∈ A ↔ i ∈ q • A := by
    by_contra h'
    exact ha ⟨h',hj.2.2⟩
  have ne : ¬ (i ∈ g • A ↔ i ∈ q • A) := fun he => hi.2.2 (eq.trans he.symm)
  refine ⟨hj.1,fun h' => ne (hv _ (hn hg) h').2,fun he => ha ((fixed g hg).mp ⟨ne,?_⟩)⟩
  exact fun hf => hj.2.2 (he.trans hf)

theorem CornerAgreement.separates (h : CornerAgreement A L N K)
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (hn : N ≤ K) (hc : IsolatedIn A L K) (hap : Apart A L K)
    (hg : g ∈ N) (hs : ∀ i ∈ rift A L g, coveredBy A L N i) : g ∈ L := by
  classical
  by_contra hbad
  let P (m : ℕ) := ∃ p ∈ N, p ∉ L ∧ (∀ i ∈ rift A L p, coveredBy A L N i) ∧
    (rift A L p).ncard = m
  have hex : ∃ m, P m := ⟨_,g,hg,hbad,hs,rfl⟩
  obtain ⟨b,hb,hb',hu,he⟩ := Nat.find_spec hex
  obtain ⟨i,hi⟩ := hap.rift_ne ha (hn hb) hb'
  obtain ⟨p,hp,hp',ht⟩ := h.reduce hn hc hb hi (hu i hi)
  have hfin : (rift A L b).Finite := by
    apply (ha b.val b.property).subset
    intro j hj
    have hj' := hj.2.2
    change j ∈ symmDiff (b • A) A
    rw [Set.mem_symmDiff]
    clear * - hj'
    tauto
  exact (Set.ncard_lt_ncard ht hfin).not_ge (he.le.trans
    (Nat.find_min' hex ⟨p,hp,hp',fun j hj => hu j (ht.1 hj),rfl⟩))

theorem free_tests (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite) (ho : Over L N) :
    ∃ T : Set (Set (Set E)), T.Finite ∧ (∀ c ∈ spread N T, TestCut A L N c) ∧
      ∀ i ∈ active N A, ¬ coveredBy A L N i → bit i ∈ spread N T := by
  obtain ⟨S,hS,h⟩ := ho
  let D := {i ∈ ⋃ g ∈ S, symmDiff (g • A) A | ¬ coveredBy A L N i}
  have hf : D.Finite := (hS.biUnion (fun g _ => ha _ g.property)).sep _
  refine ⟨bit '' D,hf.image _,?_,?_⟩
  · rintro _ ⟨_,⟨i,hi,rfl⟩,g,rfl⟩
    have ht : TestCut A L N (bit i) :=
      ⟨local_one bit i,fun p hp _ hu => off_hole (g := p) (i := i)
        (fun hh => hi.2 ⟨p,hp,hh⟩) hu⟩
    exact ht.shift g.val g.property
  intro i hi hn
  obtain ⟨j,hj,p,hp,rfl⟩ := active_span A L h i hi
  have hnj : ¬ coveredBy A L N j := fun hc => hn (covers_move hc hp)
  have hd : j ∈ D := by
    refine ⟨hj.resolve_left ?_,hnj⟩
    exact fun h' => hnj ⟨1,N.one_mem,by simpa [hole] using h'⟩
  refine ⟨_,⟨j,hd,rfl⟩,⟨p,hp⟩,?_⟩
  change p • bit j = bit (p • j)
  ext x
  obtain ⟨y,rfl⟩ := MulAction.surjective p x
  rw [Set.smul_mem_smul_set_iff]
  exact Iff.symm Set.smul_mem_smul_set_iff

theorem CornerAgreement.exact_tree [TopologicalSpace E] [DiscreteTopology E]
    (h : CornerAgreement A L N K)
    (ht : ∀ i : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p i = i})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite) (e : E)
    (hn : N ≤ K) (ho : Over L N) (hc : IsolatedIn A L K) (hap : Apart A L K) :
    ∃ (T : Set (Set (Set E))) (M : Set (Set (RelativeSpace N A e)))
      (_act : MulAction N (Core M (rootPoint N A e))) (x : Core M (rootPoint N A e)),
      Model A L N T (graph label) x ∧ anchor N x = L := by
  obtain ⟨T,hT,ht',hf⟩ := free_tests ha ho
  obtain ⟨M,act,x,hm⟩ := relative_model ht ha ho e hT ht'
  refine ⟨T,M,act,x,hm,le_antisymm ?_ (fun g hg =>
    (anchor_mem (g := ⟨g,ho.le hg⟩)).mpr (hm.base _ hg))⟩
  rintro _ ⟨g,hg,rfl⟩
  apply h.separates ha hn hc hap g.property
  intro i hi
  by_contra h'
  exact hi.2.2 (hm.detects g hg _ (hf _ (rift_active g.property hi) h')).symm

end Stability.Cuts

namespace Stability.Cuts
open scoped Pointwise
open OMA.S_mo_231710

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E} {e : E}
    {L N K : Subgroup G}

/-!
Only corners attained on the orbit of the base label are required.
For a corner with empty trace, all translates of the base label
give the same answer. The two uniformity conditions ensure that
the opposite corner contains neither of the defining fibres.
-/
def corners (A : Set E) (L K : Subgroup G) : Set (Set (Set E)) :=
  {c | (∃ i j p q, p ∈ K ∧ q ∈ K ∧ hole A L i p ∧ hole A L j q ∧
      uniformAt A L K i j p ∧ uniformAt A L K j i q ∧
      c = outsideCorner i j (p • A) (q • A)) ∧ ∃ g ∈ K, g • A ∈ c}

lemma corners_test {c : Set (Set E)} (h : c ∈ corners A L K) : TestCut A L K c := by
  obtain ⟨⟨i,j,p,q,_,_,_,_,hu,hv,rfl⟩,_⟩ := h
  exact ⟨corner_local _ _ _ _,corner_respects hu hv⟩

/-!
The nested cuts are retained through the type of the vertices.
The fixed point and finiteness properties are bundled in Model.
-/
def HasModel (A : Set E) (L K : Subgroup G) (e : E) (J : Subgroup G) :=
  ∃ (T : Set (Set (Set E))) (M : Set (Set (RelativeSpace K A e)))
    (_act : MulAction K (Core M (rootPoint K A e))) (x : Core M (rootPoint K A e)),
    Model A L K T (graph label) x ∧ anchor K x = J

variable [TopologicalSpace E] [DiscreteTopology E]

theorem corner_model (ht : ∀ i : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p i = i})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite) (e : E)
    (ho : Over L K) (hf : Covered K (corners A L K)) :
    ∃ N, HasModel A L K e N ∧ CornerAgreement A L N K := by
  obtain ⟨D,hD,hcov⟩ := hf
  let U := {c ∈ D | TestCut A L K c}
  obtain ⟨T,hT,ht',hb⟩ := free_tests ha ho
  have hu : U.Finite := hD.sep _
  have tests : ∀ c ∈ spread K (T ∪ U), TestCut A L K c := by
    rintro _ ⟨c,hc,g,rfl⟩
    rcases hc with h | h
    · exact ht' _ ⟨c,h,g,rfl⟩
    exact h.2.shift g.val g.property
  obtain ⟨M,act,x,hm⟩ := relative_model ht ha ho e (hT.union hu) tests
  let N := anchor K x
  have det (c : Set (Set E)) (hc : c ∈ spread K (T ∪ U)) :
      ∀ g ∈ N, g • A ∈ c ↔ A ∈ c := by
    rintro _ ⟨g,hg,rfl⟩
    exact hm.detects g hg _ hc
  refine ⟨N,⟨_,M,act,x,hm,rfl⟩,?_,?_⟩
  · intro i hi
    by_contra hn
    obtain ⟨b,hd,g,he⟩ := hb i (active_mono (show N ≤ K from anchor_le) hi) hn
    obtain ⟨p,hp,hne⟩ := active_disagrees hi (i ∈ A)
    exact hne (det (bit i) ⟨b,.inl hd,g,he⟩ p hp)
  intro i j p q hp hq hi hj hu hv g hg
  let c := outsideCorner i j (p • A) (q • A)
  by_cases hex : ∃ b ∈ K, b • A ∈ c
  · have hc : c ∈ corners A L K := ⟨⟨i,j,p,q,hp,hq,hi,hj,hu,hv,rfl⟩,hex⟩
    obtain ⟨d,hd,k,hk⟩ := hcov c hc
    have htd : TestCut A L K d := by
      have hh := (corners_test hc).shift k.val⁻¹ (K.inv_mem k.property)
      rw [← hk] at hh
      change TestCut A L K (k.val⁻¹ • k.val • d) at hh
      rwa [inv_smul_smul] at hh
    exact det c ⟨d,.inr ⟨hd,htd⟩,k,hk⟩ g hg
  exact iff_of_false (fun h => hex ⟨g,anchor_le hg,h⟩)
    (fun h => hex ⟨1,K.one_mem,by rwa [one_smul]⟩)

theorem corner_tower (ht : ∀ i : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p i = i})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite) (he : MulAction.stabilizer G e ≤ L)
    (ho : Over L K) (hc : IsolatedIn A L K) (hap : Apart A L K)
    (hf : Covered K (corners A L K)) :
    ∃ N, L ≤ N ∧ N ≤ K ∧ Over L N ∧ HasModel A L K e N ∧ HasModel A L N e L := by
  obtain ⟨N,hm,h⟩ := corner_model ht ha e ho hf
  obtain ⟨T,M,act,x,hx,rfl⟩ := hm
  have hn := hx.anchor_over he ho
  exact ⟨_,hn.le,anchor_le,hn,⟨T,M,act,x,hx,rfl⟩,
    h.exact_tree ht ha e anchor_le hn hc hap⟩

/-!
Each step of the tower supplies an auxiliary tree with a prescribed base
stabilizer. Combining the trees before assigning labels keeps the
separation hypothesis on the original L-fibres. The intermediate
subgroups need not have disjoint supported fibres.

In the first tree the stabilizer P separates the overlapping blocks.
In the second tree the stabilizer N agrees on all the corners. In
the last tree the stabilizer is L itself. Equalities between adjacent
subgroups in the last two steps are allowed.
-/
theorem tower_reduction
    (ht : ∀ i : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p i = i})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite) (e : E)
    (finite : ∀ w : AlmostEq A, ∀ L K : Subgroup G, MulAction.stabilizer G e ≤ L →
      Over L K → IsolatedIn w.val L K → Apart w.val L K → Covered K (corners w.val L K))
    (lift : ∀ w : AlmostEq A, active (MulAction.stabilizer G e) w.val = ∅ →
      ∀ L N P K : Subgroup G, MulAction.stabilizer G e ≤ L →
      L ≤ N → N ≤ P → P < K → Over L N → Over L P → Over L K →
      GoodOver w.val L L → Apart w.val L K → IsolatedIn w.val L P →
      HasModel w.val L K e P → HasModel w.val L P e N → HasModel w.val L N e L →
      ∀ U, Segment w.val L U → ∃ V, U ≤ V ∧ Segment w.val K V) : HasTree G A := by
  apply isolation_reduction ht ha e
  intro w hw₀ L K he ho hg hap T M act x hm hl hk hc U hu
  let P := anchor K x
  have hw : ∀ g ∈ G, (symmDiff (⇑g '' w.val) w.val).Finite :=
    fun g h => diff_finite (A := A) ⟨_,image_finite ha g h w⟩ w
  have hp : Over L P := hm.anchor_over he ho
  have hap' : Apart w.val L P := fun g hg => hap g (hk.le hg)
  obtain ⟨N,hn,hnp,hn',hm₁,hm₂⟩ := corner_tower ht hw he hp hc hap'
    (finite w L P he hp hc hap')
  exact lift w hw₀ L N P K he hn hnp hk hn' hp ho hg hap hc
    ⟨T,M,act,x,hm,rfl⟩ hm₁ hm₂ U hu

end Stability.Cuts

namespace Stability.Cuts
open scoped Pointwise
open OMA.S_mo_231710

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E}
    {L K : Subgroup G} {c : Set (Set E)}

/- A nonconstant test on the orbit changes on a translated generator step. -/
lemma TestCut.crossing (h : TestCut A L K c)
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    {S : Set G} (hs : Subgroup.closure ((L : Set G) ∪ S) = K)
    {p q : G} (hp : p ∈ K) (hq : q ∈ K) (hn : p • A ∉ c) (hy : q • A ∈ c) :
    ∃ s ∈ S, ∃ g ∈ K, ¬ (g • A ∈ c ↔ g • (s • A) ∈ c) := by
  by_contra! he
  have step (s : G) (hm : s ∈ Subgroup.closure ((L : Set G) ∪ S)) (g : G) (hg : g ∈ K) :
      g • A ∈ c ↔ (g*s) • A ∈ c := by
    induction hm using Subgroup.closure_induction generalizing g with
    | mem s h' =>
      rcases h' with hl | hl
      · exact (h.coset ha hg (QuotientGroup.eq.mpr (by simpa using hl))).symm
      rw [mul_smul]
      exact he s hl g hg
    | one => rw [mul_one]
    | mul s t h' _ ih jh =>
      rw [← mul_assoc,ih g hg]
      exact jh _ (K.mul_mem hg (hs ▸ h'))
    | inv s h' ih =>
      simpa only [inv_mul_cancel_right] using
        (ih (g*s⁻¹) (K.mul_mem hg (K.inv_mem (hs ▸ h')))).symm
  apply hn
  apply (step (p⁻¹*q) (by rw [hs]; exact K.mul_mem (K.inv_mem hp) hq) p hp).mpr
  simpa using hy

def matchBits (a : Set E) (i j : E) : Set (Set E) :=
  {x | (i ∈ x ↔ i ∈ a) ∧ (j ∈ x ↔ j ∈ a)}

/- Normalize the two endpoints. A changed bit has a hole. The other
bit must differ between the inside endpoint and any such hole. -/
lemma corner_step (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite) (L K : Subgroup G) {a b : AlmostEq A} :
    ∃ D : Set (Set (Set E)), D.Finite ∧
    ∀ i j (p q g : G), g ∈ K → p ∈ K → hole A L i p → uniformAt A L K i j p →
      g • a.val ∈ outsideCorner i j (p • A) (q • A) →
      ¬ (i ∈ g • a.val ↔ i ∈ g • b.val) →
      ∃ d ∈ D, g • d = outsideCorner i j (p • A) (q • A) := by
  classical
  have pick (i : E) : ∃ p : G, coveredBy A L K i → p ∈ K ∧ hole A L i p := by
    by_cases h : coveredBy A L K i
    · obtain ⟨p,hp,hh⟩ := h
      exact ⟨p,fun _ => ⟨hp,hh⟩⟩
    exact ⟨1,fun hh => (h hh).elim⟩
  choose r hr using pick
  let D i := symmDiff a.val (r i • A)
  have hf (i : E) : (D i).Finite :=
    diff_finite (A := A) a ⟨_,ha _ (r i).property⟩
  refine ⟨_,(diff_finite a b).biUnion fun i _ => (hf i).image (matchBits a.val i),?_⟩
  intro i j p q g hg hp hi hu hgood hbad
  obtain ⟨hia,hja⟩ := hgood
  let k := g⁻¹ • i
  let t := g⁻¹ • j
  have hk : k ∈ symmDiff a.val b.val := by
    rw [Set.mem_smul_set_iff_inv_smul_mem,Set.mem_smul_set_iff_inv_smul_mem] at hbad
    simp only [k,Set.mem_symmDiff]
    clear * - hbad
    tauto
  have hcov : coveredBy A L K k :=
    ⟨_,K.mul_mem (K.inv_mem hg) hp,by
      unfold hole k
      rw [mul_inv_rev,inv_inv,mul_smul,smul_inv_smul]
      exact hi⟩
  obtain ⟨hm,hh⟩ := hr k hcov
  have he := (hu _ (K.mul_mem hg hm) (by unfold hole; rw [mul_inv_rev,mul_smul]; exact hh)).2
  rw [mul_smul,Set.mem_smul_set_iff_inv_smul_mem] at he
  have ht : t ∈ D k := by
    rw [Set.mem_smul_set_iff_inv_smul_mem] at hja
    simp only [D,t,Set.mem_symmDiff]
    clear * - he hja
    tauto
  refine ⟨_,Set.mem_iUnion₂.mpr ⟨k,hk,_,ht,rfl⟩,?_⟩
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  simp only [matchBits,k,t,outsideCorner,Set.mem_ofPred_eq,Set.smul_mem_smul_set_iff]
  rw [Set.mem_smul_set_iff_inv_smul_mem] at hia hja
  clear * - hia hja
  tauto

lemma corner_flip (i j : E) (p q : Set E) :
    outsideCorner i j p q = outsideCorner j i q p := by
  ext x
  exact and_comm

theorem corner_finite (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (ho : Over L K) : Covered K (corners A L K) := by
  obtain ⟨S,hS,hs⟩ := ho
  let f (s : G) : AlmostEq A := ⟨_,ha _ s.property⟩
  choose D hD hd using fun s => corner_step ha L K (a := baseLabel A) (b := f s)
  choose U hU hu using fun s => corner_step ha L K (a := f s) (b := baseLabel A)
  refine ⟨_,hS.biUnion fun s _ => (hD s).union (hU s),?_⟩
  intro c hc
  have h := corners_test hc
  obtain ⟨⟨i,j,p,q,hp,hq,hi,hj,hi',hj',rfl⟩,x,hx,hy⟩ := hc
  obtain ⟨s,hs',g,hg,hn⟩ := h.crossing ha hs.symm hp hx (fun he => he.2 Iff.rfl) hy
  suffices ∃ d ∈ D s ∪ U s, g • d = outsideCorner i j (p • A) (q • A) by
    obtain ⟨d,hm,he⟩ := this
    exact ⟨d,Set.mem_iUnion₂.mpr ⟨s,hs',hm⟩,⟨g,hg⟩,he⟩
  have aux (a b : Set E) (hy : a ∈ outsideCorner i j (p • A) (q • A))
      (hn : b ∉ outsideCorner i j (p • A) (q • A)) :
      ¬ (i ∈ a ↔ i ∈ b) ∨ ¬ (j ∈ a ↔ j ∈ b) := by
    by_contra! he
    exact hn ⟨fun h => hy.1 (he.1.trans h),fun h => hy.2 (he.2.trans h)⟩
  push Not at hn
  rcases hn with ⟨h₁,h₂⟩ | ⟨h₂,h₁⟩
  · rcases aux _ _ h₁ h₂ with he | he
    · obtain ⟨d,hm,he'⟩ := hd s i j p q g hg hp hi hi' h₁ he
      exact ⟨d,.inl hm,he'⟩
    obtain ⟨d,hm,he'⟩ := hd s j i q p g hg hq hj hj' ⟨h₁.2,h₁.1⟩ he
    exact ⟨d,.inl hm,he'.trans (corner_flip ..)⟩
  rcases aux _ _ h₁ h₂ with he | he
  · obtain ⟨d,hm,he'⟩ := hu s i j p q g hg hp hi hi' h₁ he
    exact ⟨d,.inr hm,he'⟩
  obtain ⟨d,hm,he'⟩ := hu s j i q p g hg hq hj hj' ⟨h₁.2,h₁.1⟩ he
  exact ⟨d,.inr hm,he'.trans (corner_flip ..)⟩

end Stability.Cuts

open scoped Pointwise
open OMA.S_mo_231710

namespace Stability.Cuts
open SimpleGraph

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {K L P : Subgroup G}
    {X : Type*} [MulAction K X] {Y : SimpleGraph X} {x : X} {A : Set E}
    {T : Set (Set (Set E))} {e : E}


structure Frame (A : Set E) (K : Subgroup G) {X : Type*} [MulAction K X]
    (Y : SimpleGraph X) : Prop where
  tree : Y.IsTree
  move : ∀ (g : K) u v, Y.Adj u v → Y.Adj (g • u) (g • v)
  finite : Covered K {p : X × X | Y.Adj p.1 p.2}
  small : ∀ u v : X, u ≠ v → ∀ t : E,
    {z | ∃ g : K, (g • u = u ∧ g • v = v ∨ g • u = v ∧ g • v = u) ∧ g • t = z}.Finite
  fixed : ∀ u : AlmostEq A, ∃ v : X, ∀ g : K, g.val • u.val = u.val → g • v = v

lemma Model.frame (h : Model A L K T Y x) : Frame A K Y :=
  ⟨h.tree,h.move,h.finite,h.small,h.fixed⟩

lemma Frame.model (h : Frame A K Y) (y : X) : Model A ⊥ K ∅ Y y := by
  refine ⟨h.tree,h.move,h.finite,h.small,h.fixed,?_,?_⟩
  · intro g hg
    have : g = 1 := Subtype.ext (show g.val = 1 from hg)
    rw [this,one_smul]
  rintro g _ _ ⟨_,h',_⟩
  exact h'.elim

lemma Model.vertex_capture (h : Model A ⊥ K T Y x) (hl : L ≤ anchor K x)
    (he : anchor K x ⊓ MulAction.stabilizer G e ≤ L) {F : Set X} (hf : F.Finite)
    {W : Set G} (hw : W.Finite) (hw' : W ⊆ anchor K x) :
    ∃ P, Over L P ∧ P ≤ anchor K x ∧ W ⊆ P ∧ capturesAt K P x F := by
  classical
  let S := {i | ∃ g : K, g • x = x ∧ (∃ u ∈ F, u ≠ x ∧ g • u ∈ F) ∧ g • e = i}
  have hs : S.Finite := by
    apply (hf.biUnion fun u _ => hf.biUnion fun v _ => h.transport e u v).subset
    rintro _ ⟨g,hg,⟨u,hu,hn,hgu⟩,rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨u,hu,Set.mem_iUnion₂.mpr ⟨_,hgu,g,hg,hn,rfl,rfl⟩⟩
  have get : ∀ i ∈ S, ∃ p : K, p • x = x ∧ p • e = i := by
    rintro _ ⟨g,hg,_,rfl⟩
    exact ⟨g,hg,rfl⟩
  choose! p hp ht using get
  let D := W ∪ (fun i => (p i).val) '' S
  let P := Subgroup.closure ((L : Set G) ∪ D)
  have ho : Over L P := ⟨D,hw.union (hs.image _),rfl⟩
  have hd : D ⊆ P := fun _ hd => Subgroup.subset_closure (.inr hd)
  refine ⟨P,ho,(Subgroup.closure_le _).mpr (Set.union_subset hl
    (Set.union_subset hw' (Set.image_subset_iff.mpr ?_))),fun _ h' => hd (.inl h'),?_⟩
  · exact fun i hi => anchor_mem.mpr (hp i hi)
  intro g hg u hu hn hv
  have hi : g • e ∈ S := ⟨g,hg,⟨u,hu,hn,hv⟩,rfl⟩
  have hm : (p (g • e)).val ∈ P := hd (.inr ⟨_,hi,rfl⟩)
  have hm' : (p (g • e)).val⁻¹ * g.val ∈ P := by
    apply ho.le
    apply he
    refine ⟨(anchor K x).mul_mem ((anchor K x).inv_mem (anchor_mem.mpr (hp _ hi))) (anchor_mem.mpr hg),?_⟩
    change ((p (g • e))⁻¹ * g) • e = e
    rw [mul_smul,inv_smul_eq_iff.mpr (ht _ hi).symm]
  simpa using P.mul_mem hm hm'

/- Compare the two paths from y to the endpoints of each generator step.
Both colors are computed at y by the same transporter. -/
theorem Frame.vertex_over (h : Frame A K Y) (e : E) (ho : Over L K)
    (hl : anchor K x = L) (y : X) (hy : ∀ g : K, g • x ≠ y) :
    Over (anchor K y ⊓ MulAction.stabilizer G e) (anchor K y) := by
  classical
  let Z := {g : K | g.val ∈ L}
  obtain ⟨S,hs,hgen⟩ := ho.generate Z (fun _ h => h)
  have lift (z : X) : ∃ p : K, ∀ g : K, g • z = y → p • z = y := by
    by_cases hex : ∃ p : K, p • z = y
    · obtain ⟨p,hp⟩ := hex
      exact ⟨p,fun _ _ => hp⟩
    exact ⟨1,fun g hg => (hex ⟨g,hg⟩).elim⟩
  choose r hr using lift
  choose D hD hc using color_path h.tree h.move hr
  let F := D x ∪ ⋃ s ∈ S, D (s • x)
  have hf : F.Finite := (hD x).union (hs.biUnion fun _ _ => hD _)
  have hry : (r y).val ∈ anchor K y := anchor_mem.mpr (hr _ 1 (one_smul K y))
  obtain ⟨P,hp,hpx,hw,hcap⟩ := (h.model y).vertex_capture inf_le_left
    (le_refl (anchor K y ⊓ MulAction.stabilizer G e)) hf (Set.finite_singleton _)
    (Set.singleton_subset_iff.mpr hry)
  have hrP : (r y).val ∈ P := hw rfl
  let C (g : K) := pathColor Y y F P r g x
  have base (g : K) : pathColor Y y F P r g y ↔ C g :=
    hc _ F Set.subset_union_left P hpx hcap g
  have step (s : K) (hs' : s ∈ Z ∪ S) (g : K) : C g ↔ C (g*s) := by
    have hp' : C g ↔ pathColor Y y F P r g (s • x) := by
      rcases hs' with hz | hs'
      · rw [anchor_mem.mp (show s.val ∈ anchor K x by rw [hl]; exact hz)]
      exact (base g).symm.trans (hc _ F
        (fun _ h' => .inr (Set.mem_iUnion₂.mpr ⟨s,hs',h'⟩)) P hpx hcap g)
    rw [hp']
    have hn := hy (g*s)
    rw [mul_smul] at hn
    simp only [C,pathColor,mul_smul,dif_neg hn]
  have all (s : K) (g : K) : C g ↔ C (g*s) := by
    have hm : s ∈ Subgroup.closure (Z ∪ S) := by rw [hgen]; trivial
    induction hm using Subgroup.closure_induction generalizing g with
    | mem s hs' => exact step s hs' g
    | one => rw [mul_one]
    | mul s t _ _ hs' ht => rw [← mul_assoc]; exact (hs' g).trans (ht _)
    | inv s _ hs' => simpa only [inv_mul_cancel_right] using (hs' (g*s⁻¹)).symm
  have h₁ : C 1 := (base 1).mp (by simpa [pathColor] using P.inv_mem hrP)
  have hle : anchor K y ≤ P := by
    rintro _ ⟨g,hg,rfl⟩
    have hh : (g * (r y)⁻¹).val ∈ P := by
      simpa only [pathColor,dif_pos (show g • y = y from hg)] using
        (base g).mpr (by simpa using (all g 1).mp h₁)
    change g.val ∈ P
    simpa using P.mul_mem hh hrP
  rw [le_antisymm hpx hle] at hp; exact hp

end Stability.Cuts

namespace Stability.Cuts
open scoped Pointwise
open OMA.S_mo_231710 SimpleGraph

universe u
variable {E : Type u} {G : Subgroup (Equiv.Perm E)} {A : Set E}
    {J K : Subgroup G} {e : E} [TopologicalSpace E] [DiscreteTopology E]
    (hc : ∀ i : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p i = i})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)

include hc ha
theorem local_coding (e : E) {S : Set J} (hs : S.Finite)
    (hg : Subgroup.closure ({g : J | g • e = e} ∪ S) = ⊤) :
    ∃ N, Coding J (bits J A e) N := by
  let v := rootPoint J A e
  let K := {g : J | g • e = e}
  let T := K ∪ (S ∪ (fun g : J => g⁻¹) '' S)
  have ht : Subgroup.closure T = ⊤ := by
    apply top_unique
    rw [← hg]
    exact Subgroup.closure_mono (Set.union_subset_union_right K Set.subset_union_left)
  have hi : ∀ g ∈ T, g⁻¹ ∈ T := by
    rintro g (h | h | ⟨p,hp,rfl⟩)
    · left
      exact inv_smul_eq_iff.mpr (show g • e = e from h).symm
    · exact .inr (.inr ⟨g,h,rfl⟩)
    · exact .inr (.inl (by simpa using hp))
  have hd : ((fun g : J => g • v) '' T).Finite := by
    unfold T
    rw [Set.image_union]
    exact (relative_fiber hc ha e e v).union ((hs.union (hs.image _)).image _)
  have small : Small J E := by
    intro i j t
    apply (finite_transporter_eval (point_conditions hc ha).1 i j t).subset
    rintro _ ⟨g,h,rfl⟩
    exact ⟨g.val.val,g.val.property,h,rfl⟩
  apply orbit_recode (v := v) small bits_move trans_relative _ (fun i j => relative_fiber hc ha i j v)
    _ ht (.inl (one_smul J e)) hi hd
  · intro x y
    apply (relative_fiber hc ha e x.val.1 y).subset
    rintro _ ⟨g,h,rfl⟩
    exact ⟨g,congrArg (fun z : RelativeSpace J A e => z.val.1) h,rfl⟩
  · intro x
    rw [symmDiff_comm]
    obtain ⟨g,rfl⟩ := trans_relative x
    exact ha _ g.val.property

theorem local_frame (hw : active (MulAction.stabilizer G e) A = ∅)
    (ho : Over (J ⊓ MulAction.stabilizer G e) J) :
    ∃ (X : Type u) (_act : MulAction J X) (Y : SimpleGraph X), Frame A J Y ∧
      ∀ x : X, ∃ b : AlmostEq A, ∀ g : J, g • x = x → g.val • b.val = b.val := by
  obtain ⟨S,hs,hg⟩ := ho.generate {g : J | g • e = e} (fun _ h => h.2)
  obtain ⟨N,c⟩ := local_coding hc ha e hs hg
  let := c.action
  have small : Small J E := by
    intro i j t
    apply (finite_transporter_eval (point_conditions hc ha).1 i j t).subset
    rintro _ ⟨g,h,rfl⟩
    exact ⟨g.val.val,g.val.property,h,rfl⟩
  let v := rootPoint J A e
  have fin (x : RelativeSpace J A e) : (symmDiff (row (bits J A e) x) A).Finite := by
    obtain ⟨g,rfl⟩ := trans_relative x
    exact ha _ g.val.property
  have hd (x y : RelativeSpace J A e) :=
    diff_finite (A := A) ⟨_,fin x⟩ ⟨_,fin y⟩
  obtain ⟨act,T,ht,he,_,hf⟩ := c.core_tree v bits_move hd
  have : Nonempty (Core N v) := ht.1.nonempty
  have s := hull_system (profiles N v) c.nest
  refine ⟨Core N v,act,graph label,⟨s.tree,fun g _ _ => graph_smul (MulAction.toPerm g) g (he g),
    s.cover he c.cover,c.pair_small bits_move small hd he,?_⟩,?_⟩
  · intro b
    exact hf b.val (by rw [symmDiff_comm]; exact b.property)
  obtain ⟨D,hD,h⟩ := ho
  let B := J ⊓ MulAction.stabilizer G e
  let U := active B A ∪ ⋃ g ∈ D, symmDiff (g • A) A
  have hu : U.Finite :=
    (Set.finite_empty.subset ((active_mono (A := A) (show B ≤ MulAction.stabilizer G e
      from inf_le_right)).trans hw.le)).union (hD.biUnion fun g _ => ha _ g.property)
  have seen : Seen J (bits J A e) U := by
    rintro i ⟨x,y,hx,hy⟩
    have hi : i ∈ active J A := by
      by_contra hn
      have eq (z : RelativeSpace J A e) : z ∈ bits J A e i ↔ i ∈ A := by
        obtain ⟨p,rfl⟩ := trans_relative z
        change i ∈ p.val • A ↔ i ∈ A
        rw [Set.mem_smul_set_iff_inv_smul_mem]
        exact Iff.symm (Classical.byContradiction fun h' => hn ⟨_,J.inv_mem p.property,h'⟩)
      exact hy ((eq y).mpr ((eq x).mp hx))
    obtain ⟨j,hj,g,hg',he'⟩ := active_span A B h i hi
    exact ⟨j,hj,⟨g,hg'⟩,he'⟩
  obtain ⟨b,hb⟩ := c.reverse_map bits_move small hd hu seen v
  exact fun x => ⟨b x,fun g hg => (hb g x x (by rw [← he,hg])).symm⟩

/- A finite orbit of one coordinate gives a fixed label. -/
lemma small_label (J : Subgroup G) (e : E)
    (hf : {i | ∃ g ∈ J, g • e = i}.Finite) :
    ∃ b : AlmostEq A, ∀ g ∈ J, g • b.val = b.val := by
  let := vertexAction ha
  have he (g : G) (hg : g ∈ J) : g • supported A J = supported A J := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    exact ⟨fun h => supported_move hg h (by change x.val = g • g⁻¹ • x.val; rw [smul_inv_smul]),
      fun h => supported_move (J.inv_mem hg) h rfl⟩
  have fin (x : AlmostEq A) : {v | ∃ g ∈ J, g • x.val = v}.Finite := by
    apply (hf.biUnion (fun j _ => finite_fiber_images hc ha x e j)).subset
    rintro _ ⟨g,hg,rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨g • e,⟨g,hg,rfl⟩,g,rfl,rfl⟩
  obtain ⟨b,_,hb⟩ := (LabelBox.support J).fixed_union (fun (_ : G) _ => rfl) J he fin
  exact ⟨b,fun g hg => congrArg Subtype.val (hb g hg)⟩

end Stability.Cuts

namespace Stability.Cuts

universe u
variable {E X V : Type u} {G : Subgroup (Equiv.Perm E)} {K : Subgroup G}
    [MulAction K X] [MulAction K V] {Z : X → Type u}
    [∀ x, MulAction (anchor K x) (Z x)]

def upAnchor (x : X) : anchor K x →* K := Subgroup.inclusion anchor_le

lemma up_fix (x : X) (h : anchor K x) : upAnchor x h • x = x :=
  anchor_mem.mp h.property

structure Charts (K : Subgroup G) [MulAction K X] [MulAction K V]
    (Z : X → Type u) [∀ x, MulAction (anchor K x) (Z x)]
    (D : Set X) (p : V → X) (i : ∀ x, x ∈ D → Z x → V) : Prop where
  move : ∀ (g : K) v, p (g • v) = g • p v
  cover : ∀ x, ∃ y ∈ D, ∃ g : K, g • y = x
  unique : ∀ x ∈ D, ∀ y ∈ D, ∀ g : K, g • x = y → x = y
  inj : ∀ x hx, Function.Injective (i x hx)
  proj : ∀ x hx z, p (i x hx z) = x
  full : ∀ x hx v, p v = x → ∃ z, i x hx z = v
  act : ∀ x hx (g : anchor K x) z, i x hx (g • z) = upAnchor x g • i x hx z

theorem charts_exist (a : X) (hc : Covered K (Set.univ : Set X))
    (Z : X → Type u) [∀ x, MulAction (anchor K x) (Z x)] :
    ∃ (V : Type u) (_act : MulAction K V) (D : Set X) (p : V → X)
      (i : ∀ x, x ∈ D → Z x → V), a ∈ D ∧ D.Finite ∧ Charts K Z D p i := by
  classical
  let s := MulAction.orbitRel K X
  let q := Quotient.mk s
  let r (x : X) := if q x = q a then a else (q x).out
  have he (x : X) : q (r x) = q x := by
    unfold r
    split
    · exact Eq.symm (by assumption)
    exact Quotient.out_eq _
  have hr (g : K) (x : X) : r (g • x) = r x := by
    have hq : q (g • x) = q x := Quotient.sound ⟨g,rfl⟩
    simp only [r,hq]
  let D := {x | r x = x}
  have ht (x : X) : ∃ g : K, g • r x = x ∧ (x ∈ D → g = 1) := by
    by_cases h : x ∈ D
    · exact ⟨1,by rw [one_smul]; exact h,fun _ => rfl⟩
    obtain ⟨g,hg⟩ := (show ∃ g : K, g • r x = x from Quotient.exact (he x).symm)
    exact ⟨g,hg,fun h' => (h h').elim⟩
  choose t ht ht' using ht
  have hd (x : X) : r x ∈ D := by
    change r (r x) = r x
    simpa only [ht] using (hr (t x) (r x)).symm
  let B (y : X) := {x : X // r x = y}
  let shift (y : X) (g : K) (x : B y) : B y :=
    ⟨g • x.val,(hr g x.val).trans x.property⟩
  let c (y : X) (g : K) (x : B y) : anchor K y :=
    ⟨((t (g • x.val))⁻¹ * g * t x.val).val,anchor_mem.mpr (by
      have ht₁ : t x.val • y = x.val :=
        (congrArg (t x.val • ·) x.property.symm).trans (ht _)
      have ht₂ : t (g • x.val) • y = g • x.val :=
        (congrArg (t (g • x.val) • ·) ((hr g x.val).trans x.property).symm).trans (ht _)
      rw [mul_smul,ht₁,mul_smul,inv_smul_eq_iff,ht₂])⟩
  have c1 (y : X) (x : B y) : c y 1 x = 1 := by
    apply Subtype.ext
    simp [c]
  have cm (y : X) (g h : K) (x : B y) :
      c y (g*h) x = c y g (shift y h x) * c y h x := by
    apply Subtype.ext
    simp [c,shift,mul_smul,mul_assoc]
  let V := Σ y, B y × Z y
  let act : MulAction K V := {
    smul := fun g v => ⟨v.1,shift _ g v.2.1,c _ g v.2.1 • v.2.2⟩
    one_smul := by
      rintro ⟨y,x,z⟩
      change (Sigma.mk y (shift y 1 x,c y 1 x • z) : V) = _
      rw [c1,one_smul,show shift y 1 x = x from Subtype.ext (one_smul K _)]
    mul_smul := by
      rintro g h ⟨y,x,z⟩
      change (Sigma.mk y (shift y (g*h) x,c y (g*h) x • z) : V) =
        Sigma.mk y (shift y g (shift y h x),c y g (shift y h x) • c y h x • z)
      rw [cm,mul_smul,show shift y (g*h) x = shift y g (shift y h x) from
        Subtype.ext (mul_smul g h x.val)] }
  let p (v : V) := v.2.1.val
  let i (y : X) (hy : y ∈ D) (z : Z y) : V := ⟨y,⟨y,hy⟩,z⟩
  refine ⟨V,act,D,p,i,show r a = a by simp [r],?_,fun _ _ => rfl,
    fun x => ⟨_,hd x,t x,ht x⟩,?_,?_,fun _ _ _ => rfl,?_,?_⟩
  · obtain ⟨U,hU,h⟩ := hc
    apply (hU.image r).subset
    intro x hx
    obtain ⟨y,hy,g,rfl⟩ := h x trivial
    exact ⟨y,hy,(hr g y).symm.trans hx⟩
  · rintro x hx y hy g rfl
    exact (Eq.symm (show r x = x from hx)).trans ((hr g x).symm.trans hy)
  · intro x hx z w h
    exact congrArg Prod.snd (Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq)
  · rintro x hx ⟨y,⟨b,hb⟩,z⟩ (h : b = x)
    subst b
    have : y = x := hb.symm.trans hx
    cases this
    exact ⟨z,rfl⟩
  intro y hy g z
  let b : B y := ⟨y,hy⟩
  have hs : shift y (upAnchor y g) b = b := Subtype.ext (up_fix y g)
  have hcg : c y (upAnchor y g) b = g := by
    apply Subtype.ext
    change ((t (upAnchor y g • y))⁻¹ * upAnchor y g * t y).val = g.val
    rw [up_fix,ht' y hy,inv_one,one_mul,mul_one]
    rfl
  change (Sigma.mk y (b,g • z) : V) = Sigma.mk y (shift _ _ b,c _ (upAnchor y g) b • z)
  rw [hs,hcg]

end Stability.Cuts

namespace Stability.Cuts
open SimpleGraph
variable {V X : Type*} {Y : SimpleGraph V} {R : SimpleGraph X}
    {π : V → X} {p : X → X → V}

def treeJoin (π : V → X) (Y : SimpleGraph V) (R : SimpleGraph (X))
    (p : X → X → V) : SimpleGraph V where
  Adj x y := Y.Adj x y ∨ (R.Adj (π x) (π y) ∧
    x = p (π x) (π y) ∧ y = p (π y) (π x))
  symm := ⟨by
    rintro x y (h | ⟨h,hx,hy⟩)
    · exact .inl h.symm
    exact .inr ⟨h.symm,hy,hx⟩⟩
  loopless := ⟨by
    rintro x (h | h)
    · exact h.ne rfl
    exact h.1.ne rfl⟩

lemma joinTree_le (π : V → X) (Y : SimpleGraph V) (R : SimpleGraph (X)) (p : X → X → V) :
    Y ≤ treeJoin π Y R p := fun _ _ h => .inl h

variable (he : ∀ {x y}, Y.Adj x y → π x = π y)
include he in
lemma joinTree_bridge (hr : R.IsAcyclic) {x y : V}
    (h : R.Adj (π x) (π y))
    (hx : x = p (π x) (π y)) (hy : y = p (π y) (π x)) :
    (treeJoin π Y R p).IsBridge s(x,y) := by
  have hb := isAcyclic_iff_forall_adj_isBridge.mp hr h
  rw [isBridge_iff] at hb ⊢
  intro hrp
  apply hb
  refine project_reachable (π) ?_ hrp
  intro a b hab
  obtain ⟨had,hne⟩ := deleteEdges_adj.mp hab
  rcases had with h' | ⟨h',ha,hb'⟩
  · rw [he h']
  apply Adj.reachable
  refine deleteEdges_adj.mpr ⟨h',fun hh => hne ?_⟩
  rw [Set.mem_singleton_iff,Sym2.eq_iff] at hh ⊢
  rcases hh with ⟨he,hf⟩ | ⟨he,hf⟩ <;> rw [he,hf] at ha hb'
  · exact .inl ⟨ha.trans hx.symm,hb'.trans hy.symm⟩
  exact .inr ⟨ha.trans hy.symm,hb'.trans hx.symm⟩

include he in
theorem joinTree_acyclic (hy : Y.IsAcyclic) (hr : R.IsAcyclic) (p : X → X → V) :
    (treeJoin π Y R p).IsAcyclic := by
  intro x w hw
  have he : ∀ e ∈ w.edges, e ∈ Y.edgeSet := by
    rintro ⟨a,b⟩ h
    have ha : (treeJoin π Y R p).Adj a b := w.edges_subset_edgeSet h
    rcases ha with ha | ⟨ha,h₁,h₂⟩
    · exact ha
    exact ((joinTree_bridge he hr ha h₁ h₂).notMem_edges_of_isCycle hw h).elim
  exact hy (w.transfer Y he) (hw.transfer he)

lemma joinTree_paths (hw : ∀ {x y}, π x = π y → Y.Reachable x y) (hp : ∀ a b, R.Adj a b → π (p a b) = a)
    {x y : V} (h : R.Reachable (π x) (π y)) :
    (treeJoin π Y R p).Reachable x y := by
  let T := treeJoin π Y R p
  have within (a b : V) (he : π a = π b) : T.Reachable a b :=
    (hw he).mono (joinTree_le _ _ _ _)
  rw [reachable_iff_reflTransGen] at h
  generalize hu : π y = u at h
  induction h generalizing y with
  | refl => exact within x y hu.symm
  | @tail a b _ hab ih =>
    have ha := hp a b hab
    have hb := hp b a hab.symm
    have he : T.Adj (p a b) (p b a) := by
      right
      rw [ha,hb]
      exact ⟨hab,rfl,rfl⟩
    exact (ih ha).trans (he.reachable.trans (within _ _ (hb.trans hu.symm)))

lemma chart_bridge {Z : Type*} {T : SimpleGraph Z} (ht : T.IsAcyclic)
    (f : Z → V) (hf : Function.Injective f)
    (hs : ∀ z v, Y.Adj (f z) v → ∃ w, T.Adj z w ∧ f w = v)
    {a b} (hab : T.Adj a b) : Y.IsBridge s(f a,f b) := by
  have hb := isAcyclic_iff_forall_adj_isBridge.mp ht hab
  rw [isBridge_iff] at hb ⊢
  intro hr
  apply hb
  rw [reachable_iff_reflTransGen] at hr
  have lift (v : V) (hw : Relation.ReflTransGen (Y.deleteEdges {s(f a,f b)}).Adj (f a) v) :
      ∃ z, f z = v ∧ (T.deleteEdges {s(a,b)}).Reachable a z := by
    induction hw with
    | refl => exact ⟨_,rfl,.rfl⟩
    | tail _ he ih =>
      obtain ⟨z,rfl,hz⟩ := ih
      obtain ⟨ha,hn⟩ := deleteEdges_adj.mp he
      obtain ⟨w,hw,rfl⟩ := hs _ _ ha
      refine ⟨w,rfl,hz.trans (Adj.reachable (deleteEdges_adj.mpr ⟨hw,fun h' => hn ?_⟩))⟩
      exact congrArg (Sym2.map f) (show s(z,w) = s(a,b) from h')
  obtain ⟨z,hz,hz'⟩ := lift _ hr
  obtain rfl := hf hz; exact hz'

end Stability.Cuts

namespace Stability.Cuts
open SimpleGraph OMA.S_mo_231710
open scoped Pointwise

universe u
variable {E X V : Type u} {G : Subgroup (Equiv.Perm E)} {K : Subgroup G}
    [MulAction K X] [MulAction K V] {Z : X → Type u}
    [∀ x, MulAction (anchor K x) (Z x)] {A : Set E}
    {D : Set X} {p : V → X} {i : ∀ x, x ∈ D → Z x → V}
    {T : ∀ x, SimpleGraph (Z x)} {Y : SimpleGraph X}
    (c : Charts K Z D p i) (h : ∀ x, Frame A (anchor K x) (T x))


include c in
lemma Charts.all (g : K) (x : X) (hx : x ∈ D) (v : V) (hv : p v = g • x) :
    ∃ z, g • i x hx z = v := by
  obtain ⟨z,hz⟩ := c.full x hx (g⁻¹ • v) (by rw [c.move,hv,inv_smul_smul])
  exact ⟨z,by rw [hz,smul_inv_smul]⟩

def Charts.forest (c : Charts K Z D p i) (T : ∀ x, SimpleGraph (Z x)) : SimpleGraph V where
  Adj a b := ∃ x, ∃ hx : x ∈ D, ∃ (g : K) (z w : Z x),
    (T x).Adj z w ∧ g • i x hx z = a ∧ g • i x hx w = b
  symm := ⟨by
    rintro _ _ ⟨x,hx,g,z,w,ha,rfl,rfl⟩
    exact ⟨x,hx,g,w,z,ha.symm,rfl,rfl⟩⟩
  loopless := ⟨by
    rintro _ ⟨x,hx,g,z,w,ha,rfl,he⟩
    exact ha.ne ((c.inj _ hx) ((MulAction.injective g) he.symm))⟩

lemma Charts.inside {a b : V} (ha : (c.forest T).Adj a b) : p a = p b := by
  obtain ⟨x,hx,g,z,w,_,rfl,rfl⟩ := ha
  rw [c.move,c.move,c.proj,c.proj]

lemma Charts.shift (g : K) {a b : V} (ha : (c.forest T).Adj a b) :
    (c.forest T).Adj (g • a) (g • b) := by
  obtain ⟨x,hx,k,z,w,he,rfl,rfl⟩ := ha
  exact ⟨x,hx,g*k,z,w,he,mul_smul _ _ _,mul_smul _ _ _⟩

include h

lemma Charts.within {a b : V} (he : p a = p b) : (c.forest T).Reachable a b := by
  obtain ⟨x,hx,g,hg⟩ := c.cover (p a)
  obtain ⟨z,rfl⟩ := c.all g x hx a hg.symm
  obtain ⟨w,rfl⟩ := c.all g x hx b (hg.trans he).symm
  exact project_reachable (T := c.forest T) (fun t => g • i x hx t)
    (fun u v ha => Adj.reachable ⟨x,hx,g,u,v,ha,rfl,rfl⟩) ((h x).tree.1.preconnected z w)

lemma Charts.acyclic : (c.forest T).IsAcyclic := by
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  rintro _ _ ⟨x,hx,g,z,w,ha,rfl,rfl⟩
  refine chart_bridge (h x).tree.2 (fun t => g • i x hx t)
    ((MulAction.injective g).comp (c.inj x hx)) ?_ ha
  rintro a _ ⟨y,hy,k,u,v,hu,he,rfl⟩
  have eq := congrArg p he
  rw [c.move,c.move,c.proj,c.proj] at eq
  have he' : (g⁻¹*k) • y = x := by rw [mul_smul,eq,inv_smul_smul]
  obtain rfl := c.unique _ hy _ hx _ he'
  let b : anchor K y := ⟨(g⁻¹*k).val,anchor_mem.mpr he'⟩
  have move (t : Z y) : g • i y hy (b • t) = k • i y hy t := by
    rw [c.act]
    change g • (g⁻¹*k) • i y hy t = _
    rw [mul_smul,smul_inv_smul]
  have ea : b • u = a := c.inj y hy (MulAction.injective g ((move u).trans he))
  exact ⟨_,ea ▸ (h y).move b u v hu,move v⟩

lemma Charts.finite (hf : D.Finite) :
    Covered K {q : V × V | (c.forest T).Adj q.1 q.2} := by
  choose U hu hm using fun x => (h x).finite
  let B (x : D) := Prod.map (i x.val x.property) (i x.val x.property) '' U x.val
  let : Finite D := hf.to_subtype
  refine ⟨⋃ x, B x,Set.finite_iUnion fun x => (hu x.val).image _,?_⟩
  rintro ⟨a,b⟩ (ha : (c.forest T).Adj a b)
  obtain ⟨x,hx,g,z,w,he,rfl,rfl⟩ := ha
  obtain ⟨⟨s,t⟩,hs,k,hk⟩ := hm x (z,w) he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hk
  refine ⟨_,Set.mem_iUnion.mpr ⟨⟨x,hx⟩,_,hs,rfl⟩,g * upAnchor x k,?_⟩
  exact Prod.ext (by change (g * upAnchor x k) • i x hx s = g • i x hx (k • s); rw [mul_smul,c.act])
    (by change (g * upAnchor x k) • i x hx t = g • i x hx (k • t); rw [mul_smul,c.act])

end Stability.Cuts

namespace Stability.Cuts
open SimpleGraph OMA.S_mo_231710
open scoped Pointwise

universe u
variable {E X V : Type u} {G : Subgroup (Equiv.Perm E)} {K : Subgroup G}
    [MulAction K X] [MulAction K V] {Z : X → Type u}
    [∀ x, MulAction (anchor K x) (Z x)] {A : Set E}
    {D : Set X} {p : V → X} {i : ∀ x, x ∈ D → Z x → V}
    {T : ∀ x, SimpleGraph (Z x)} {Y : SimpleGraph X}
    (c : Charts K Z D p i) (h : ∀ x, Frame A (anchor K x) (T x))

include h c

lemma Charts.lift_fixed (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (x : X) (b : AlmostEq A) :
    ∃ v, p v = x ∧ ∀ g : K, g • x = x → g.val • b.val = b.val → g • v = v := by
  obtain ⟨y,hy,k,rfl⟩ := c.cover x
  let := vertexAction ha
  obtain ⟨z,hz⟩ := (h y).fixed (k.val⁻¹ • b)
  refine ⟨k • i y hy z,by rw [c.move,c.proj],?_⟩
  intro g hg hb
  let l := k⁻¹ * (g*k)
  have hl : l • y = y := by unfold l; rw [mul_smul,mul_smul,hg,inv_smul_smul]
  let t : anchor K y := ⟨l.val,anchor_mem.mpr hl⟩
  have he : t • z = z := by
    apply hz
    change (k.val⁻¹ * (g.val*k.val)) • k.val⁻¹ • b.val = k.val⁻¹ • b.val
    rw [mul_smul,mul_smul,smul_inv_smul,hb]
  have hm := c.act y hy t z
  rw [he] at hm
  rw [← mul_smul,← inv_smul_eq_iff,← mul_smul]
  exact hm.symm

lemma Charts.small (hy : Frame A K Y) (a b : V) (hn : a ≠ b) (t : E) :
    {z | ∃ g : K, (g • a = a ∧ g • b = b ∨ g • a = b ∧ g • b = a) ∧ g • t = z}.Finite := by
  by_cases he : p a = p b
  · obtain ⟨x,hx,k,hk⟩ := c.cover (p a)
    obtain ⟨z,rfl⟩ := c.all k x hx a hk.symm
    obtain ⟨w,rfl⟩ := c.all k x hx b (hk.trans he).symm
    have hz : z ≠ w := fun h => hn (by rw [h])
    apply (((h x).small z w hz (k⁻¹ • t)).image (k • ·)).subset
    rintro _ ⟨g,hg,rfl⟩
    have aux (u v : Z x) (hu : g • k • i x hx u = k • i x hx v) : g • k • x = k • x := by
      simpa only [c.move,c.proj] using congrArg p hu
    have hg' := hg.elim (fun h => aux _ _ h.1) (fun h => aux _ _ h.1)
    let l := k⁻¹ * (g*k)
    have hl : l • x = x := by unfold l; rw [mul_smul,mul_smul,hg',inv_smul_smul]
    let s : anchor K x := ⟨l.val,anchor_mem.mpr hl⟩
    have move (u v : Z x) (hu : g • k • i x hx u = k • i x hx v) : s • u = v := by
      apply c.inj x hx
      rw [c.act]
      change (k⁻¹ * (g*k)) • i x hx u = _
      rw [mul_smul,mul_smul,hu,inv_smul_smul]
    refine ⟨_,⟨s,hg.imp (fun h => ⟨move _ _ h.1,move _ _ h.2⟩)
      (fun h => ⟨move _ _ h.1,move _ _ h.2⟩),rfl⟩,?_⟩
    change k • (k⁻¹ * (g*k)) • k⁻¹ • t = _
    rw [mul_smul,smul_inv_smul,mul_smul,smul_inv_smul]
  apply (hy.small _ _ he t).subset
  rintro _ ⟨g,hg,rfl⟩
  refine ⟨g,?_,rfl⟩
  simp only [← c.move]
  exact hg.imp (fun h => ⟨congrArg p h.1,congrArg p h.2⟩)
    (fun h => ⟨congrArg p h.1,congrArg p h.2⟩)

variable [TopologicalSpace E] [DiscreteTopology E]
    (hc : ∀ i : E, IsCompactPerm {q : Equiv.Perm E | q ∈ G ∧ q i = i})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
include hc ha

lemma Charts.edge_point (hy : Frame A K Y) (e : E) (a b : X) (hab : Y.Adj a b) :
    ∃ u, p u = a ∧ ∀ g : K, g • a = a → g • b = b → g • u = u := by
  let J := anchor K a ⊓ anchor K b
  have hf : {j | ∃ g ∈ J, g • e = j}.Finite := by
    apply (hy.small _ _ hab.ne e).subset
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨⟨g,anchor_le hg.1⟩,.inl ⟨anchor_mem.mp hg.1,anchor_mem.mp hg.2⟩,rfl⟩
  obtain ⟨d,hd⟩ := small_label hc ha J e hf
  obtain ⟨v,hv,hv'⟩ := c.lift_fixed h ha a d
  exact ⟨v,hv,fun g h₁ h₂ => hv' g h₁ (hd _ ⟨anchor_mem.mpr h₁,anchor_mem.mpr h₂⟩)⟩

end Stability.Cuts

namespace Stability.Cuts

lemma select_with {H X V : Type*} [Group H] [MulAction H X] [MulAction H V]
    (P : X → V → Prop)
    (hm : ∀ (g : H) x v, P x v → P (g • x) (g • v))
    (hf : ∀ x, ∃ v, P x v ∧ ∀ g : H, g • x = x → g • v = v) :
    ∃ f : X → V, (∀ x, P x (f x)) ∧ ∀ (g : H) x, f (g • x) = g • f x := by
  let s := MulAction.orbitRel H X
  let r (x : X) := (Quotient.mk s x).out
  have hr (g : H) (x : X) : r (g • x) = r x :=
    congrArg Quotient.out (show Quotient.mk s (g • x) = Quotient.mk s x from
      Quotient.sound ⟨g,rfl⟩)
  have ht (x : X) : ∃ g : H, g • r x = x :=
    Quotient.exact (Quotient.out_eq (Quotient.mk s x)).symm
  choose t ht using ht
  choose w hw hw' using hf
  refine ⟨fun x => t x • w (r x),fun x => ?_,fun g x => ?_⟩
  · simpa only [ht] using hm (t x) _ _ (hw (r x))
  change t (g • x) • w (r (g • x)) = g • t x • w (r x)
  rw [hr,← mul_smul,eq_comm,← inv_smul_eq_iff,← mul_smul]
  apply hw'
  rw [mul_smul,inv_smul_eq_iff,mul_smul,ht,← hr g x,ht]

end Stability.Cuts
namespace Stability.Cuts
open SimpleGraph OMA.S_mo_231710
open scoped Pointwise

universe u
variable {E X V : Type u} {G : Subgroup (Equiv.Perm E)} {K : Subgroup G}
    [MulAction K X] [MulAction K V] {Z : X → Type u}
    [∀ x, MulAction (anchor K x) (Z x)] {A : Set E}
    {D : Set X} {p : V → X} {i : ∀ x, x ∈ D → Z x → V}
    {T : ∀ x, SimpleGraph (Z x)} {Y : SimpleGraph X}
    (c : Charts K Z D p i) (h : ∀ x, Frame A (anchor K x) (T x))

include c h

theorem Charts.expand [TopologicalSpace E] [DiscreteTopology E]
    (hc : ∀ i : E, IsCompactPerm {q : Equiv.Perm E | q ∈ G ∧ q i = i})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (e : E) (hy : Frame A K Y) (hd : D.Finite) :
    ∃ R : SimpleGraph V, Frame A K R := by
  classical
  obtain ⟨x⟩ := hy.tree.1.nonempty
  obtain ⟨v,_,_⟩ := c.lift_fixed h ha x (baseLabel A)
  let : Nonempty V := ⟨v⟩
  let W := {q : X × X // Y.Adj q.1 q.2}
  let act : MulAction K W := {
    smul := fun g q => ⟨g • q.val,hy.move g _ _ q.property⟩
    one_smul := fun q => Subtype.ext (one_smul K q.val)
    mul_smul := fun g k q => Subtype.ext (mul_smul g k q.val) }
  have mov (g : K) (q : W) (u : V) (hu : p u = q.val.1) : p (g • u) = g • q.val.1 := by
    rw [c.move,hu]
  obtain ⟨f,hf,hm⟩ := select_with (H := K) (fun (q : W) u => p u = q.val.1) mov
    (fun q => by
      obtain ⟨u,hu,hg⟩ := c.edge_point h hc ha hy e _ _ q.property
      exact ⟨u,hu,fun g he => hg g (congrArg (fun w : W => w.val.1) he)
        (congrArg (fun w : W => w.val.2) he)⟩)
  let q (a b : X) := if h : Y.Adj a b then f ⟨(a,b),h⟩ else v
  have hq (a b : X) (h : Y.Adj a b) : p (q a b) = a := by
    rw [show q a b = f ⟨(a,b),h⟩ from dif_pos h]
    exact hf _
  have hqm (g : K) (a b : X) (h : Y.Adj a b) :
      q (g • a) (g • b) = g • q a b := by
    simp only [q,dif_pos h,dif_pos (hy.move g a b h)]
    exact hm g ⟨(a,b),h⟩
  refine ⟨treeJoin p (c.forest T) Y q,⟨⟨fun u w => joinTree_paths (c.within h) hq
    (hy.tree.1.preconnected _ _)⟩,joinTree_acyclic c.inside (c.acyclic h) hy.tree.2 q⟩,
    ?_,?_,c.small h hy,?_⟩
  · rintro g u w (he | ⟨he,h₁,h₂⟩)
    · exact .inl (c.shift g he)
    right
    rw [c.move,c.move,hqm _ _ _ he,hqm _ _ _ he.symm]
    exact ⟨hy.move g _ _ he,congrArg (g • ·) h₁,congrArg (g • ·) h₂⟩
  · obtain ⟨B,hB,hb⟩ := c.finite h hd
    obtain ⟨C,hC,hc'⟩ := hy.finite
    let d (a : X × X) := (q a.1 a.2,q a.2 a.1)
    refine ⟨_,hB.union (hC.image d),?_⟩
    rintro ⟨u,w⟩ (he : (treeJoin p (c.forest T) Y q).Adj u w)
    rcases he with he | ⟨he,h₁,h₂⟩
    · obtain ⟨a,ha,g,hg⟩ := hb (u,w) he
      exact ⟨a,.inl ha,g,hg⟩
    obtain ⟨a,ha,g,hg⟩ := hc' (p u,p w) he
    have eq : g⁻¹ • (p u,p w) = a := inv_smul_eq_iff.mpr hg.symm
    refine ⟨_,.inr ⟨_,ha,rfl⟩,g,?_⟩
    rw [← eq]
    change (g • q (g⁻¹ • p u) (g⁻¹ • p w),g • q (g⁻¹ • p w) (g⁻¹ • p u)) = (u,w)
    rw [hqm _ _ _ he,hqm _ _ _ he.symm,smul_inv_smul,smul_inv_smul]
    exact Prod.ext h₁.symm h₂.symm
  intro b
  obtain ⟨y,hy'⟩ := hy.fixed b
  obtain ⟨z,_,hz⟩ := c.lift_fixed h ha y b
  exact ⟨z,fun g hg => hz g (hy' g hg) hg⟩

end Stability.Cuts

namespace Stability.Cuts
open SimpleGraph OMA.S_mo_231710
open scoped Pointwise

universe u
variable {E X : Type u} {G : Subgroup (Equiv.Perm E)} {K L J P N : Subgroup G}
    [MulAction K X] {A : Set E} {Y : SimpleGraph X} {a : X} {e : E}

def Rooted (A : Set E) (K J : Subgroup G) :=
  ∃ (V : Type u) (_act : MulAction K V) (T : SimpleGraph V) (x : V),
    Frame A K T ∧ anchor K x = J

lemma HasModel.rooted (h : HasModel A L K e J) : Rooted A K J := by
  obtain ⟨_,_,_,x,hm,hx⟩ := h
  exact ⟨_,_,_,x,hm.frame,hx⟩

lemma trivial_frame (A : Set E) (K : Subgroup G) :
    ∃ (V : Type u) (_act : MulAction K V) (T : SimpleGraph V), Frame A K T ∧ Subsingleton V := by
  let act : MulAction K PUnit.{u+1} := {
    smul := fun _ x => x
    one_smul := fun _ => rfl
    mul_smul := fun _ _ _ => rfl }
  refine ⟨_,act,⊥,⟨⟨⟨fun x y => by rw [Subsingleton.elim x y]⟩,?_⟩,fun _ _ _ h => h,
    ⟨∅,Set.finite_empty,fun _ h => False.elim h⟩,
    fun x y hn => (hn (Subsingleton.elim x y)).elim,fun _ => ⟨PUnit.unit,fun _ _ => rfl⟩⟩,
    inferInstance⟩
  exact isAcyclic_iff_forall_adj_isBridge.mpr (fun _ _ h => False.elim h)

lemma Frame.vertices (h : Frame A K Y) (w : X) : Covered K (Set.univ : Set X) := by
  obtain ⟨D,hD,hd⟩ := h.finite
  refine ⟨insert w (Prod.fst '' D),(hD.image _).insert _,fun x _ => ?_⟩
  by_cases he : x = w
  · exact ⟨w,.inl rfl,1,(one_smul K w).trans he.symm⟩
  obtain ⟨y,hy⟩ := (h.tree.1.preconnected x w).nonempty_neighborSet_left he
  obtain ⟨z,hz,g,hg⟩ := hd (x,y) hy
  exact ⟨z.1,.inr ⟨_,hz,rfl⟩,g,congrArg Prod.fst hg⟩

lemma Charts.anchor_eq {V : Type u} [MulAction K V] {Z : X → Type u}
    [∀ x, MulAction (anchor K x) (Z x)]
    {D : Set X} {p : V → X} {i : ∀ x, x ∈ D → Z x → V}
    (c : Charts K Z D p i) (x : X) (hx : x ∈ D) (z : Z x) :
    anchor K (i x hx z) = anchor (anchor K x) z := by
  apply le_antisymm
  · rintro _ ⟨g,hg,rfl⟩
    have he : g • i x hx z = i x hx z := hg
    have hg' : g • x = x := by simpa only [c.move,c.proj] using congrArg p he
    let t : anchor K x := ⟨g.val,anchor_mem.mpr hg'⟩
    exact (anchor_mem (g := t)).mpr (c.inj x hx ((c.act x hx t z).trans he))
  rintro _ ⟨g,hg,rfl⟩
  exact (anchor_mem (g := upAnchor x g)).mpr
    ((c.act x hx g z).symm.trans (congrArg (i x hx) hg))

variable [TopologicalSpace E] [DiscreteTopology E]
    (hc : ∀ i : E, IsCompactPerm {q : Equiv.Perm E | q ∈ G ∧ q i = i})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
include hc ha

lemma Rooted.compose (e : E) (h : Rooted A K P) (h' : Rooted A P J) :
    Rooted A K J := by
  obtain ⟨X,act,Y,a,hy,rfl⟩ := h
  have ex (x : X) : ∃ (V : Type u) (_act : MulAction (anchor K x) V) (T : SimpleGraph V),
      Frame A (anchor K x) T ∧ (x = a → ∃ z : V, anchor (anchor K x) z = J) := by
    by_cases hx : x = a
    · subst x
      obtain ⟨V,ac,T,z,ht,hz⟩ := h'
      exact ⟨V,ac,T,ht,fun _ => ⟨z,hz⟩⟩
    obtain ⟨V,ac,T,ht,_⟩ := trivial_frame A (anchor K x)
    exact ⟨V,ac,T,ht,fun h => (hx h).elim⟩
  choose Z ac T ht hz using ex
  obtain ⟨V,_,D,p,i,ha',hd,c⟩ := charts_exist a (hy.vertices a) Z
  obtain ⟨R,hr⟩ := c.expand ht hc ha e hy hd
  obtain ⟨z,he⟩ := hz a rfl
  exact ⟨_,_,_,i a ha' z,hr,(c.anchor_eq a ha' z).trans he⟩

theorem Rooted.decorate (hw : active (MulAction.stabilizer G e) A = ∅)
    (ho : Over L K) (h : Rooted A K L) :
    ∃ (V : Type u) (_act : MulAction K V) (R : SimpleGraph V) (b : V),
      Frame A K R ∧ anchor K b = L ∧ ∀ v, (∀ g : K, g • b ≠ v) →
        ∃ d : AlmostEq A, ∀ g : K, g • v = v → g.val • d.val = d.val := by
  obtain ⟨X,act,Y,a,hy,he⟩ := h
  have ex (x : X) : ∃ (V : Type u) (_act : MulAction (anchor K x) V) (T : SimpleGraph V),
      Frame A (anchor K x) T ∧ ((∃ g : K, g • a = x) → Subsingleton V) ∧
      ((∀ g : K, g • a ≠ x) → ∀ z : V, ∃ d : AlmostEq A,
        ∀ g : anchor K x, g • z = z → g.val • d.val = d.val) := by
    by_cases hx : ∃ g : K, g • a = x
    · obtain ⟨V,ac,T,ht,hs⟩ := trivial_frame A (anchor K x)
      obtain ⟨g,hg⟩ := hx
      exact ⟨V,ac,T,ht,fun _ => hs,fun hn => (hn g hg).elim⟩
    push Not at hx
    obtain ⟨V,ac,T,ht,hs⟩ := local_frame hc ha hw (hy.vertex_over e ho he x hx)
    exact ⟨V,ac,T,ht,by rintro ⟨g,hg⟩; exact (hx g hg).elim,fun _ => hs⟩
  choose Z ac T ht hs hb using ex
  obtain ⟨V,_,D,p,i,ha',hd,c⟩ := charts_exist a (hy.vertices a) Z
  obtain ⟨R,hr⟩ := c.expand ht hc ha e hy hd
  obtain ⟨z⟩ := (ht a).tree.1.nonempty
  have : Subsingleton (Z a) := hs a ⟨1,one_smul _ _⟩
  refine ⟨_,_,_,i a ha' z,hr,?_,?_⟩
  · rw [c.anchor_eq,← he]
    exact le_antisymm anchor_le (fun g hg =>
      (anchor_mem (g := ⟨g,hg⟩)).mpr (Subsingleton.elim _ _))
  intro v hv
  obtain ⟨x,hx,k,hk⟩ := c.cover (p v)
  obtain ⟨w,rfl⟩ := c.all k x hx v hk.symm
  have hn (g : K) : g • a ≠ x := by
    intro hg
    obtain rfl := c.unique _ ha' _ hx _ hg
    exact hv k (by rw [Subsingleton.elim w z])
  obtain ⟨d,hd'⟩ := hb x hn w
  let := vertexAction ha
  refine ⟨k.val • d,fun g hg => ?_⟩
  let l := k⁻¹ * (g*k)
  have hl : l • i x hx w = i x hx w := by unfold l; rw [mul_smul,mul_smul,hg,inv_smul_smul]
  have hl' : l.val ∈ anchor (anchor K x) w := by rw [← c.anchor_eq x hx]; exact anchor_mem.mpr hl
  have hm : l.val • d.val = d.val :=
    hd' ⟨l.val,anchor_le hl'⟩ (anchor_mem.mp hl')
  change g.val • k.val • d.val = k.val • d.val
  rw [← mul_smul,← inv_smul_eq_iff,← mul_smul]
  exact hm

end Stability.Cuts

namespace Stability.Cuts
open SimpleGraph
open scoped Pointwise
variable {X : Type*} {Y : SimpleGraph X} {x y a b : X}

def sides (Y : SimpleGraph X) (x : X) : Set (X × X) :=
  {p | (Y.deleteEdges {s(p.1,p.2)}).Reachable p.1 x}

lemma side_step (h : Y.Adj x y) {p : X × X}
    (hn : s(x,y) ≠ s(p.1,p.2)) : p ∈ sides Y x ↔ p ∈ sides Y y := by
  have hr : (Y.deleteEdges {s(p.1,p.2)}).Reachable x y := Adj.reachable (deleteEdges_adj.mpr ⟨h,hn⟩)
  exact ⟨fun h => Reachable.trans h hr,fun h => Reachable.trans h hr.symm⟩

lemma side_split (ht : Y.IsTree) (a b x : X) :
    (Y.deleteEdges {s(a,b)}).Reachable a x ∨ (Y.deleteEdges {s(a,b)}).Reachable b x := by
  have h := ht.1.preconnected a x
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact .inl .rfl
  | @tail u v _ ha ih =>
    by_cases he : s(u,v) = s(a,b)
    · rcases Sym2.eq_iff.mp he with ⟨_,rfl⟩ | ⟨_,rfl⟩
      · exact .inr .rfl
      exact .inl .rfl
    have hr : (Y.deleteEdges {s(a,b)}).Reachable u v :=
      Adj.reachable (deleteEdges_adj.mpr ⟨ha,he⟩)
    exact ih.imp (fun h => h.trans hr) (fun h => h.trans hr)

lemma side_paths (ht : Y.IsTree) {p : X × X} (h : p ∈ sides Y x ↔ p ∈ sides Y y) :
    (Y.deleteEdges {s(p.1,p.2)}).Reachable x y := by
  by_cases hx : p ∈ sides Y x
  · exact (Reachable.symm hx).trans (h.mp hx)
  exact ((side_split ht _ _ x).resolve_left hx).symm.trans
    ((side_split ht _ _ y).resolve_left (mt h.mpr hx))

lemma sides_nest (ht : Y.IsTree) : Nested (Set.range (sides Y)) := by
  have cross (p q : X × X) (x y : X) (hp : p ∈ sides Y x)
      (hn : p ∉ sides Y y) (hq : q ∈ sides Y x ↔ q ∈ sides Y y) :
      q ∈ sides Y p.1 ↔ q ∈ sides Y x := by
    have hr := side_paths ht hq
    rw [reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact (hn hp).elim
    | @tail u v _ ha ih =>
      obtain ⟨h,he⟩ := deleteEdges_adj.mp ha
      have hu := (side_step h (p := q) he).trans hq.symm
      by_cases h' : s(u,v) = s(p.1,p.2)
      · rcases Sym2.eq_iff.mp h' with ⟨h₁,_⟩ | ⟨_,h₁⟩
        · exact h₁ ▸ hu
        exact h₁ ▸ hq.symm
      exact ih (mt (side_step h h').mp hn) hu.symm
  rintro p q ⟨_,⟨u,rfl⟩,hu,hu'⟩ ⟨_,⟨v,rfl⟩,hv,hv'⟩
    ⟨_,⟨w,rfl⟩,hw,hw'⟩ ⟨_,⟨t,rfl⟩,ht',ht''⟩
  exact hv' ((cross _ _ _ _ hv ht' (iff_of_false hv' ht'')).mp
    ((cross _ _ _ _ hu hw (iff_of_true hu' hw')).mpr hu'))

lemma first_side (ht : Y.IsTree) (hn : x ≠ y) :
    ∃ z, Y.Adj x z ∧ (x,z) ∉ sides Y y := by
  have h := ht.1.preconnected x y
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact (hn rfl).elim
  | @tail u v _ ha ih =>
    by_cases he : x = u
    · subst u
      exact ⟨v,ha,isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht.2 ha)⟩
    obtain ⟨z,hz,hz'⟩ := ih he
    have hh : s(u,v) ≠ s(x,z) := by
      rw [Ne,Sym2.eq_iff]
      exact fun h => h.elim (fun h => he h.1.symm) (fun h => hn h.2.symm)
    exact ⟨z,hz,mt (side_step ha hh).mpr hz'⟩

lemma sides_inj (ht : Y.IsTree) : Function.Injective (sides Y) := by
  intro x y he
  by_contra hn
  obtain ⟨z,_,hz⟩ := first_side ht hn
  rw [← he] at hz
  exact hz Reachable.rfl

lemma side_fin (ht : Y.IsTree) (x y : X) : (symmDiff (sides Y x) (sides Y y)).Finite := by
  have h := ht.1.preconnected x y
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => simp
  | @tail u v _ ha ih =>
    apply diff_trans ih
    apply ((Set.finite_singleton (u,v)).insert (v,u)).subset
    rintro ⟨a,b⟩ h
    by_contra hn
    have he : s(u,v) ≠ s(a,b) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp at hn
    have hh := side_step ha (p := (a,b)) he
    rw [Set.mem_symmDiff] at h
    clear * - h hh
    tauto

end Stability.Cuts

namespace Stability.Cuts
open SimpleGraph
variable {X : Type*} {Y : SimpleGraph X} {x y u v : X}

lemma side_mid (ht : Y.IsTree) (h : Y.Adj u v) {p : X × X}
    (he : ¬ (p ∈ sides Y u ↔ p ∈ sides Y v))
    (hne : ¬ (p ∈ sides Y x ↔ p ∈ sides Y y)) : Mid (sides Y) x v y := by
  have eq : s(u,v) = s(p.1,p.2) := Classical.byContradiction fun hn => he (side_step h hn)
  intro q hq
  have hr := side_paths ht hq
  rw [reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact (hne Iff.rfl).elim
  | @tail a b _ ha ih =>
    obtain ⟨hh,hn⟩ := deleteEdges_adj.mp ha
    have hm := side_step hh (p := q) hn
    by_cases hb : s(a,b) = s(u,v)
    · rcases Sym2.eq_iff.mp hb with ⟨_,rfl⟩ | ⟨rfl,_⟩
      · exact hq
      exact hq.trans hm.symm
    exact ih (fun h' => hne (h'.trans (side_step hh (fun hh' => hb (hh'.trans eq.symm)))))
      (hq.trans hm.symm)

end Stability.Cuts

namespace Stability.Cuts
open SimpleGraph
open scoped Pointwise

variable {X H : Type*} {Y : SimpleGraph X}

theorem sides_system (ht : Y.IsTree) : System (sides Y) where
  inj := sides_inj ht
  nest := sides_nest ht
  fin := side_fin ht
  med x y z := by
    have hr := ht.1.preconnected x z
    rw [reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact ⟨x,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ h => h⟩
    | @tail u v _ huv ih =>
      obtain ⟨w,hxy,hx,hy⟩ := ih
      have aux (a b : X) (h : Mid (sides Y) a w b) (ha : Mid (sides Y) a w u)
          (hn : ¬ Mid (sides Y) a w v) : Mid (sides Y) a v b := by
        unfold Mid at hn
        push Not at hn
        obtain ⟨p,hp,hn⟩ := hn
        have hn : ¬ (p ∈ sides Y a ↔ p ∈ sides Y w) := by clear * - hn; tauto
        exact side_mid ht huv (p := p) (fun hh => hn (ha p (hp.trans hh.symm)))
          (fun hh => hn (h p hh))
      by_cases h₁ : Mid (sides Y) x w v
      · by_cases h₂ : Mid (sides Y) y w v
        · exact ⟨w,hxy,h₁,h₂⟩
        exact ⟨v,(aux y x hxy.symm hy h₂).symm,fun _ h => h,fun _ h => h⟩
      exact ⟨v,aux x y hxy hx h₁,fun _ h => h,fun _ h => h⟩

lemma sides_le (ht : Y.IsTree) : graph (sides Y) ≤ Y := by
  intro x y h
  obtain ⟨z,hz,hn⟩ := first_side ht h.ne
  have hm := side_mid ht hz (x := x) (y := y) (p := (x,z))
    (fun he => isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht.2 hz)
      (he.mp Reachable.rfl)) (fun he => hn (he.mp Reachable.rfl))
  exact (h.2 z hm).elim (fun h' => (hz.ne h'.symm).elim) (fun h' => h' ▸ hz)

variable [Group H] [MulAction H X]

lemma sides_move (hm : ∀ (g : H) x y, Y.Adj x y → Y.Adj (g • x) (g • y))
    (g : H) (x : X) : sides Y (g • x) = g • sides Y x := by
  have aux (g : H) (x : X) (p : X × X) (h : p ∈ sides Y x) :
      g • p ∈ sides Y (g • x) := by
    refine project_reachable (g • ·) ?_ (show (Y.deleteEdges {s(p.1,p.2)}).Reachable p.1 x from h)
    intro a b ha
    obtain ⟨had,hne⟩ := deleteEdges_adj.mp ha
    refine Adj.reachable (deleteEdges_adj.mpr ⟨hm g _ _ had,fun he => hne ?_⟩)
    change s(g • a,g • b) = s(g • p.1,g • p.2) at he
    simpa only [Set.mem_singleton_iff,Sym2.map_mk,inv_smul_smul] using congrArg (Sym2.map (g⁻¹ • ·)) he
  ext p
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  exact ⟨fun h => by simpa using aux g⁻¹ _ _ h,fun h => by simpa using aux g _ _ h⟩

theorem System.center {I : Type*} {f : X → Set I} (s : System f)
    (he : ∀ g : H, ∀ a b, gap f (g • a) (g • b) = gap f a b)
    (w : X) (hb : ∃ n, ∀ g : H, gap f (g • w) w ≤ n) :
    (∃ a : X, ∀ g : H, g • a = a) ∨
      ∃ a b : X, a ≠ b ∧ ∀ g : H, (g • a = a ∧ g • b = b ∨ g • a = b ∧ g • b = a) := by
  classical
  let B (n : ℕ) (a : X) := ∀ g : H, gap f (g • w) a ≤ n
  have hex : ∃ n, ∃ a, B n a := by
    obtain ⟨n,hn⟩ := hb
    exact ⟨n,w,hn⟩
  let n := Nat.find hex
  obtain ⟨a,ha⟩ := Nat.find_spec hex
  have hadj (u v : X) (hu : B n u) (hv : B n v) (hne : u ≠ v) : (graph f).Adj u v := by
    refine ⟨hne,fun z hz => ?_⟩
    by_contra! hn
    have hlt (g : H) : gap f (g • w) z < n := by
      rcases s.split hz (g • w) with h | h
      · exact (s.lt h hn.1).trans_le (hu g)
      · exact (s.lt h hn.2).trans_le (hv g)
    have hp := hlt 1
    have hl : n ≤ n - 1 := Nat.find_min' hex ⟨z,fun g => by have := hlt g; omega⟩
    omega
  have moved (x : X) (hx : B n x) (g : H) : B n (g • x) := by
    intro k
    simpa only [mul_smul,smul_inv_smul] using
      (he g ((g⁻¹ * k) • w) x).trans_le (hx (g⁻¹ * k))
  by_cases h : ∀ g : H, g • a = a
  · exact .inl ⟨a,h⟩
  push Not at h
  obtain ⟨k,hk⟩ := h
  let b := k • a
  have hb : B n b := moved a ha k
  have hab := hadj a b ha hb (Ne.symm hk)
  have only (x : X) (hx : B n x) : x = a ∨ x = b := by
    by_contra! hn
    obtain ⟨z,hz,hm,ht⟩ := s.med a b x
    rcases hab.2 z hz with rfl | rfl
    · exact ((hadj b _ hb hx hn.2.symm).2 _ ht).elim hab.ne (Ne.symm hn.1)
    exact ((hadj a _ ha hx hn.1.symm).2 _ hm).elim hab.ne.symm (Ne.symm hn.2)
  refine .inr ⟨a,b,hab.ne,fun g => ?_⟩
  have hn := (MulAction.injective g).ne hab.ne
  rcases only _ (moved a ha g) with h | h <;>
    rcases only _ (moved b hb g) with h' | h'
  · exact (hn (h.trans h'.symm)).elim
  · exact .inl ⟨h,h'⟩
  · exact .inr ⟨h,h'⟩
  exact (hn (h.trans h'.symm)).elim

end Stability.Cuts

namespace Stability.Cuts
open SimpleGraph OMA.S_mo_231710
open scoped Pointwise

universe u
variable {E X : Type u} {G : Subgroup (Equiv.Perm E)} {K L J P N : Subgroup G}
    [MulAction K X] {A : Set E} {Y : SimpleGraph X} {a : X} {e : E}

def Special (K : Subgroup G) [MulAction K X] (a x : X) := ∃ g : K, g • a = x

lemma special_move (g : K) (x : X) : Special K a (g • x) ↔ Special K a x := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨g⁻¹*k,by rw [mul_smul,h,inv_smul_smul]⟩
  rintro ⟨k,rfl⟩
  exact ⟨g*k,mul_smul _ _ _⟩

lemma projection_fixed {b : AlmostEq A} {g : G} (hg : g ∈ K)
    (hb : g • b.val = b.val) : g • (projectLabel K b).val = (projectLabel K b).val := by
  ext i
  by_cases hi : i ∈ active K A
  · rw [Set.mem_smul_set_iff_inv_smul_mem,project_on b (active_move (K.inv_mem hg) hi),
      ← Set.mem_smul_set_iff_inv_smul_mem,hb,project_on b hi]
  have hn : g⁻¹ • i ∉ active K A := fun h => hi (by simpa using active_move hg h)
  rw [Set.mem_smul_set_iff_inv_smul_mem,agree_off (project_mem _ _) hn,
    agree_off (project_mem _ _) hi]
  exact Iff.symm (Classical.byContradiction fun h => hi ⟨_,K.inv_mem hg,h⟩)

variable [MulAction G (AlmostEq A)] {B : X → Set (AlmostEq A)}
    (hm : ∀ (g : G) (b : AlmostEq A), (g • b).val = g • b.val)

structure Family (A : Set E) (L K : Subgroup G) [MulAction K X] [MulAction G (AlmostEq A)]
    (a : X) (B : X → Set (AlmostEq A)) : Prop where
  move : ∀ (g : K) x, B (g • x) = g.val • B x
  base : B a = supported A L
  single : ∀ x, ¬ Special K a x → ∃ b, B x = {b}
  mem : ∀ x, (B x).Nonempty
  support : ∀ x, B x ⊆ supported A K

include hm in
lemma make_family (hl : anchor K a = L) (hle : L ≤ K)
    (hf : ∀ v, (∀ g : K, g • a ≠ v) →
        ∃ d : AlmostEq A, ∀ g : K, g • v = v → g.val • d.val = d.val) :
    ∃ B, Family A L K a B := by
  classical
  have stay (g : K) (hg : g • a = a) : g.val • supported A L = supported A L := by
    have hg' : g.val ∈ L := hl ▸ anchor_mem.mpr hg
    ext b
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    constructor
    · intro h
      simpa using supported_move hg' h (hm _ _)
    exact fun h => supported_move (L.inv_mem hg') h (hm _ _)
  let P (x : X) (C : Set (AlmostEq A)) :=
    (∀ g : K, g • a = x → C = g.val • supported A L) ∧
    (¬ Special K a x → ∃ b ∈ supported A K, C = {b})
  have move (g : K) (x : X) (C : Set (AlmostEq A)) (h : P x C) : P (g • x) (g • C) := by
    constructor
    · intro k hk
      change g.val • C = _
      rw [h.1 (g⁻¹*k) (by rw [mul_smul,hk,inv_smul_smul])]
      change g.val • (g.val⁻¹*k.val) • supported A L = _
      rw [mul_smul,smul_inv_smul]
    intro hn
    obtain ⟨b,hb,rfl⟩ := h.2 (mt (special_move g x).mpr hn)
    exact ⟨_,supported_move g.property hb (hm _ _),Set.smul_set_singleton⟩
  have fixed (x : X) : ∃ C, P x C ∧ ∀ g : K, g • x = x → g • C = C := by
    by_cases h : Special K a x
    · obtain ⟨k,rfl⟩ := h
      have hp : P a (supported A L) :=
        ⟨fun g hg => (stay g hg).symm,fun hn => (hn ⟨1,one_smul _ _⟩).elim⟩
      refine ⟨_,move k a _ hp,fun g hg => ?_⟩
      exact ((move g _ _ (move k _ _ hp)).1 k hg.symm)
    obtain ⟨b,hb⟩ := hf x (fun g hg => h ⟨g,hg⟩)
    refine ⟨{projectLabel K b},⟨fun k hk => (h ⟨k,hk⟩).elim,
      fun _ => ⟨_,project_mem _ _,rfl⟩⟩,fun g hg => ?_⟩
    change g.val • ({projectLabel K b} : Set (AlmostEq A)) = _
    rw [Set.smul_set_singleton,show g.val • projectLabel K b = projectLabel K b from
      Subtype.ext ((hm _ _).trans (projection_fixed g.property (hb g hg)))]
  obtain ⟨B,hB,hB'⟩ := select_with P move fixed
  have base : B a = supported A L := by simpa using (hB a).1 1 (one_smul _ _)
  refine ⟨B,hB',base,fun x hn => ?_,?_,?_⟩
  · obtain ⟨b,_,hb⟩ := (hB x).2 hn
    exact ⟨b,hb⟩
  · intro x
    by_cases h : Special K a x
    · obtain ⟨g,rfl⟩ := h
      rw [hB',base]
      exact ⟨_,Set.smul_mem_smul_set (base_mem A L)⟩
    obtain ⟨b,_,hb⟩ := (hB x).2 h
    exact ⟨b,by rw [hb]; rfl⟩
  intro x
  by_cases h : Special K a x
  · obtain ⟨g,rfl⟩ := h
    rw [hB',base]
    rintro _ ⟨b,hb,rfl⟩
    exact supported_move g.property (supported_mono hle hb) (hm _ _)
  obtain ⟨b,hb,he⟩ := (hB x).2 h
  rw [he]
  exact Set.singleton_subset_iff.mpr hb

end Stability.Cuts

namespace Stability.Cuts
open SimpleGraph OMA.S_mo_231710
open scoped Pointwise

universe u
variable {E X : Type u} {G : Subgroup (Equiv.Perm E)} {K L J P N : Subgroup G}
    [MulAction K X] {A : Set E} {Y : SimpleGraph X} {a : X} {e : E}

variable [MulAction G (AlmostEq A)] {B : X → Set (AlmostEq A)}
    (hm : ∀ (g : G) (b : AlmostEq A), (g • b).val = g • b.val)
    (h : Family A L K a B)

def ambiguous (B : X → Set (AlmostEq A)) (i : E) :=
  {x | ∃ u ∈ B x, ∃ v ∈ B x, ¬ (i ∈ u.val ↔ i ∈ v.val)}

include hm h

lemma Family.rare (hd : Detects A L K) (hl : anchor K a = L) (i : E) :
    (ambiguous B i).Finite := by
  classical
  let S := {z : G ⧸ L | ∃ g : G, hole A L i g ∧ (g : G ⧸ L) = z}
  let F (z : G ⧸ L) := {x | ∃ g : K, (g.val : G ⧸ L) = z ∧ g • a = x}
  have hf (z) : (F z).Finite := by
    apply Set.Subsingleton.finite
    rintro _ ⟨g,hg,rfl⟩ _ ⟨k,hk,rfl⟩
    have he : (g⁻¹*k).val ∈ anchor K a := by
      rw [hl]
      exact QuotientGroup.eq.mp (hg.trans hk.symm)
    have hh := anchor_mem.mp he
    rwa [mul_smul,inv_smul_eq_iff,eq_comm] at hh
  apply ((hd.sparse i).biUnion fun z _ => hf z).subset
  rintro x ⟨u,hu,v,hv,hn⟩
  by_cases hs : Special K a x
  · obtain ⟨g,rfl⟩ := hs
    rw [h.move,h.base] at hu hv
    obtain ⟨u,hu,rfl⟩ := hu
    obtain ⟨v,hv,rfl⟩ := hv
    have hh : hole A L i g.val := by
      by_contra he
      rw [hm,hm] at hn
      exact hn ((off_hole he hu).trans (off_hole he hv).symm)
    exact Set.mem_iUnion₂.mpr ⟨_,⟨_,hh,rfl⟩,g,rfl,rfl⟩
  obtain ⟨b,hb⟩ := h.single x hs
  rw [hb,Set.mem_singleton_iff] at hu hv
  exact (hn (by rw [hu,hv])).elim

variable {I : Type u} [MulAction K I] {F : X → Set I}
    {π : MulAction.orbit K e → X}
    (he : ∀ (g : K) x, F (g • x) = g • F x)
    (hp : ∀ (g : K) i, π (g • i) = g • π i)
include he hp

lemma Family.slot_bound (hd : Detects A L K) (hl : anchor K a = L) :
    ∃ R, ∀ i : MulAction.orbit K e, ∀ x ∈ ambiguous B i.val, gap F (π i) x ≤ R := by
  let j : MulAction.orbit K e := ⟨e,MulAction.mem_orbit_self _⟩
  obtain ⟨R,hr⟩ := ((h.rare hm hd hl e).image (gap F (π j))).bddAbove
  refine ⟨R,fun i x hx => ?_⟩
  obtain ⟨g,hg⟩ := i.property
  have eq : i = g • j := Subtype.ext hg.symm
  subst i
  obtain ⟨y,rfl⟩ := MulAction.surjective g x
  rw [hp,gap_move he]
  apply hr
  refine ⟨y,?_,rfl⟩
  obtain ⟨u,hu,v,hv,hn⟩ := hx
  rw [h.move] at hu hv
  obtain ⟨u,hu,rfl⟩ := hu
  obtain ⟨v,hv,rfl⟩ := hv
  refine ⟨u,hu,v,hv,?_⟩
  change ¬ (g.val • e ∈ (g.val • u).val ↔ g.val • e ∈ (g.val • v).val) at hn
  rwa [hm,hm,Set.smul_mem_smul_set_iff,Set.smul_mem_smul_set_iff] at hn

lemma Family.edge_bound (hd : Detects A L K) (hl : anchor K a = L)
    (hc : Covered K {p : X × X | (graph F).Adj p.1 p.2}) :
    ∃ R, ∀ x y, (graph F).Adj x y → ∀ i, R < gap F (π i) x → R < gap F (π i) y →
      ∀ u ∈ B x, ∀ v ∈ B y, i.val ∈ u.val ↔ i.val ∈ v.val := by
  obtain ⟨r,hr⟩ := h.slot_bound hm he hp hd hl
  let P (q : X × X) (n : ℕ) :=
    ∀ i, n < gap F (π i) q.1 → n < gap F (π i) q.2 →
      ∀ u ∈ B q.1, ∀ v ∈ B q.2, i.val ∈ u.val ↔ i.val ∈ v.val
  have hf (q : X × X) : ∃ n, P q n := by
    obtain ⟨b,hb⟩ := h.mem q.1
    obtain ⟨d,hd'⟩ := h.mem q.2
    have ht := (diff_finite b d).preimage
      (Subtype.val_injective (p := fun x => x ∈ MulAction.orbit K e)).injOn
    obtain ⟨n,hn⟩ := (ht.image (fun j => gap F (π j) q.1)).bddAbove
    refine ⟨max r n,fun i hi hj u hu v hv => ?_⟩
    have ha : i.val ∈ u.val ↔ i.val ∈ b.val := Classical.byContradiction fun hh =>
      (lt_of_le_of_lt (le_max_left _ _) hi).not_ge (hr i _ ⟨u,hu,b,hb,hh⟩)
    have hv' : i.val ∈ d.val ↔ i.val ∈ v.val := Classical.byContradiction fun hh =>
      (lt_of_le_of_lt (le_max_left _ _) hj).not_ge (hr i _ ⟨d,hd',v,hv,hh⟩)
    rw [ha,← hv']
    by_contra hn'
    have hh : i.val ∈ symmDiff b.val d.val := by
      rw [Set.mem_symmDiff]
      clear * - hn'
      tauto
    exact (lt_of_le_of_lt (le_max_right _ _) hi).not_ge (hn ⟨i,hh,rfl⟩)
  have move (g : K) (q : X × X) (n : ℕ) (hh : P q n) : P (g • q) n := by
    intro i
    obtain ⟨j,rfl⟩ := MulAction.surjective g i
    change n < gap F (π (g • j)) (g • q.1) → n < gap F (π (g • j)) (g • q.2) →
      ∀ u ∈ B (g • q.1), ∀ v ∈ B (g • q.2), g.val • j.val ∈ u.val ↔ g.val • j.val ∈ v.val
    rw [hp,gap_move he,gap_move he,h.move,h.move]
    rintro h₁ h₂ _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    rw [hm,hm,Set.smul_mem_smul_set_iff,Set.smul_mem_smul_set_iff]
    exact hh j h₁ h₂ _ hu _ hv
  obtain ⟨R,hR⟩ := hc.uniform P hf (fun _ _ _ h k i hi hj => k i (h.trans_lt hi)
    (h.trans_lt hj)) move
  exact ⟨R,fun x y h => hR (x,y) h⟩

omit hm he hp [MulAction K I] in
lemma Family.away (s : System F) {R : ℕ}
    (hr : ∀ x y, (graph F).Adj x y → ∀ i, R < gap F (π i) x → R < gap F (π i) y →
      ∀ u ∈ B x, ∀ v ∈ B y, i.val ∈ u.val ↔ i.val ∈ v.val)
    {x y : X} {i : MulAction.orbit K e}
    (hm : Mid F (π i) x y) (hd : R < gap F (π i) x) (hne : x ≠ y)
    {u v} (hu : u ∈ B x) (hv : v ∈ B y) : i.val ∈ u.val ↔ i.val ∈ v.val := by
  obtain ⟨z,hz,hz'⟩ := s.step hne
  have hk : Mid F (π i) z y := (hm.symm.inner hz'.symm).symm
  have hl : Mid F (π i) x z := by
    intro j hj
    specialize hm j
    specialize hz' j
    clear * - hm hz' hj
    tauto
  have hd' := hd.trans (s.lt hl hz.ne)
  by_cases he : z = y
  · subst z
    exact hr _ _ hz i hd hd' u hu v hv
  obtain ⟨w,hw⟩ := h.mem z
  exact (hr _ _ hz i hd hd' u hu w hw).trans (Family.away s hr hk hd' he hw hv)
termination_by gap F x y
decreasing_by
  rw [gap_comm F z,gap_comm F x]
  exact s.lt hz'.symm hz.ne.symm

end Stability.Cuts

namespace Stability.Cuts
open scoped Pointwise
open OMA.S_mo_231710

variable {I X E : Type*} {F : X → Set I} {π : E → X} 
  {G : Type*} [Group G] [MulAction G E] [MulAction G X] [MulAction G I]
  (he : ∀ (g : G) x, F (g • x) = g • F x)
  (hp : ∀ (g : G) i, π (g • i) = g • π i)

include he hp in
theorem System.orbit_marks (s : System F) (hc : Covered G (Set.univ : Set X)) (R : ℕ) :
    ∃ (L : Set ℕ) (M : X → Set E), Sparse L ∧
      (∀ x, (M x).Finite) ∧ (∀ (g : G) x, M (g • x) = g • M x) ∧
      (∀ x, ∀ i ∈ M x, R < gap F (π i) x ∧ gap F (π i) x ∈ L) ∧
      (∀ x, Deep F π x → Light G E x → ∀ y, ∃ i j, i ∈ M x ∧ j ∈ M x ∧
        Mid F (π i) x y ∧ Mid F (π j) x y ∧ gap F (π i) x < gap F (π j) x) ∧
      ∀ x, ¬ Light G E x → M x = ∅ := by
  obtain ⟨D,hD,hd⟩ := hc
  let B := {x ∈ D | Deep F π x ∧ Light G E x}
  obtain ⟨L,P,hl,_,hf,hp',hm⟩ :=
    s.patterns (π := π) R (show B.Finite from hD.sep _) (fun _ h => h.2.1)
  refine ⟨L,saturate G P,hl,?_,saturate_move P,?_,?_,?_⟩
  · intro x
    apply (hf.biUnion fun p h => (hp' p h).1.2.2.fiber x p.2).subset
    rintro i ⟨p,h,q⟩
    exact Set.mem_iUnion₂.mpr ⟨p,h,q⟩
  · rintro _ _ ⟨p,h,g,rfl,rfl⟩
    rw [hp,gap_move he]
    exact (hp' p h).2
  · intro x hx ht
    obtain ⟨y,hy,g,rfl⟩ := hd x trivial
    have h₁ : Deep F π y := by simpa using deep_move he hp g⁻¹ hx
    have h₂ : Light G E y := by simpa using ht.move g⁻¹
    exact (hm y ⟨hy,h₁,h₂⟩).move he hp g
  · intro x hx
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨p,h,g,rfl,rfl⟩
    exact hx ((hp' p h).1.2.2.move g)

end Stability.Cuts
namespace Stability.Cuts
open SimpleGraph OMA.S_mo_231710
open scoped Pointwise

universe u
variable {E X : Type u} {G : Subgroup (Equiv.Perm E)} {K L J P N : Subgroup G}
    [MulAction K X] {A : Set E} {Y : SimpleGraph X} {a : X} {e : E}

variable [MulAction G (AlmostEq A)] {B : X → Set (AlmostEq A)}
    (hm : ∀ (g : G) (b : AlmostEq A), (g • b).val = g • b.val)
    (h : Family A L K a B)

variable {I : Type u} [MulAction K I] {F : X → Set I}
    {π : MulAction.orbit K e → X}
    (he : ∀ (g : K) x, F (g • x) = g • F x)
    (hp : ∀ (g : K) i, π (g • i) = g • π i)

lemma light_orbit {x : X} (ht : Light K E x) : Light K (MulAction.orbit K e) x := by
  intro t
  apply ((ht t.val).preimage Subtype.val_injective.injOn).subset
  rintro _ ⟨g,hg,rfl⟩
  exact ⟨g,hg,rfl⟩

include hm h he hp

theorem Family.tag (s : System F) (hd : Detects A L K) (hl : anchor K a = L)
    (hc : Covered K {p : X × X | (graph F).Adj p.1 p.2}) (hi : e ∈ active K A) :
    ∃ f : X → AlmostEq A, (∀ x, f x ∈ supported A K) ∧
      (∀ x, Special K a x → f x ∈ B x) ∧
      (∀ (g : K) x, ¬ Special K a x → f (g • x) = g.val • f x) ∧
      (∀ x y, Deep F π x → ¬ Special K a x → x ≠ y → Light K E x →
        f x ≠ f y ∧ f x ∉ B y) := by
  classical
  obtain ⟨R,hr⟩ := h.edge_bound hm he hp hd hl hc
  obtain ⟨D,M,hs,hf,hM,h₁,h₂,_⟩ := s.orbit_marks he hp (s.vertices a hc) R
  choose b hb using h.mem
  let O := MulAction.orbit K e
  let U (x : X) := if Special K a x then (∅ : Set E) else Subtype.val '' M x
  have fin (x) : (U x).Finite := by
    unfold U
    split
    · exact Set.finite_empty
    exact (hf x).image _
  have mem (x : X) (hx : ¬ Special K a x) (i : O) : i.val ∈ U x ↔ i ∈ M x := by
    simp only [U,if_neg hx,Set.mem_image]
    exact ⟨by rintro ⟨j,hj,he'⟩; exact (Subtype.ext he' : j = i) ▸ hj,
      fun h => ⟨i,h,rfl⟩⟩
  have ff (x : X) : (symmDiff (symmDiff (U x) (b x).val) A).Finite := by
    apply diff_trans _ (b x).property
    rw [symmDiff_symmDiff_cancel_right]
    exact fin x
  let f (x : X) : AlmostEq A := ⟨_,ff x⟩
  refine ⟨f,?_,?_,?_,?_⟩
  · intro x i hh
    change i ∈ symmDiff (symmDiff (U x) (b x).val) A at hh
    by_cases hu : i ∈ U x
    · unfold U at hu
      split at hu
      · exact hu.elim
      obtain ⟨j,_,rfl⟩ := hu
      obtain ⟨g,hg⟩ := j.property
      rw [← hg]
      exact active_move g.property hi
    apply h.support _ (hb x)
    simp only [Set.mem_symmDiff] at hh ⊢
    clear * - hh hu
    tauto
  · intro x hx
    have eq : f x = b x := Subtype.ext (by
      change symmDiff (U x) _ = _
      simp [U,hx])
    rw [eq]
    exact hb x
  · intro g x hx
    obtain ⟨d,hd'⟩ := h.single x hx
    have eq : b (g • x) = g.val • b x := by
      have hu := hb (g • x)
      have hv := hb x
      rw [h.move,hd',Set.smul_set_singleton,Set.mem_singleton_iff] at hu
      rw [hd',Set.mem_singleton_iff] at hv
      rw [hu,hv]
    have hu : U (g • x) = g.val • U x := by
      simp only [U,special_move,if_neg hx,hM]
      change Subtype.val '' ((g • ·) '' M x) = (g.val • ·) '' (Subtype.val '' M x)
      rw [Set.image_image,Set.image_image]
      rfl
    apply Subtype.ext
    rw [hm]
    change symmDiff (U (g • x)) (b (g • x)).val =
      ⇑g.val.val '' symmDiff (U x) (b x).val
    rw [hu,eq,hm,Set.image_symmDiff g.val.val.injective]
    rfl
  intro x y hx hx' hn ht
  have different (i : O) (hi : i ∈ M x) (hj : Mid F (π i) x y) (v : AlmostEq A)
      (hv : v ∈ B y) : ¬ (i.val ∈ (f x).val ↔ i.val ∈ v.val) := by
    have hag := h.away s hr hj (h₁ x i hi).1 hn (hb x) hv
    have hu := (mem x hx' i).mpr hi
    change ¬ (i.val ∈ symmDiff (U x) (b x).val ↔ i.val ∈ v.val)
    rw [Set.mem_symmDiff,hag]
    clear * - hu
    tauto
  obtain ⟨j,k,hj,hk,mj,mk,lt⟩ := h₂ x hx (light_orbit ht) y
  refine ⟨fun heq => ?_,fun hv => different j hj mj _ hv Iff.rfl⟩
  have copy (i : O) (hi : i ∈ M x) (mi : Mid F (π i) x y) :
      gap F (π i) x + gap F x y ∈ D := by
    rw [← s.add mi]
    apply (h₁ y i _).2
    have hu : i.val ∈ U y := by
      by_contra hu
      apply different i hi mi _ (hb y)
      rw [heq]
      change i.val ∈ symmDiff (U y) (b y).val ↔ _
      simp [Set.mem_symmDiff,hu]
    by_cases hy : Special K a y
    · simp [U,hy] at hu
    exact (mem _ hy i).mp hu
  have hpos : 0 < gap F x y :=
    (Nat.zero_le _).trans_lt (s.lt (x := x) (y := y) (z := x) (fun _ _ => Iff.rfl) hn)
  exact hs.unique (h₁ x j hj).2 (h₁ x k hk).2 (copy j hj mj) (copy k hk mk) hpos lt

end Stability.Cuts

namespace Stability.Cuts
open SimpleGraph OMA.S_mo_231710
open scoped Pointwise

universe u
variable {E X : Type u} {G : Subgroup (Equiv.Perm E)} {K L J P N : Subgroup G}
    [MulAction K X] {A : Set E} {Y : SimpleGraph X} {a : X} {e : E}

variable [MulAction G (AlmostEq A)] {B : X → Set (AlmostEq A)}
    (hm : ∀ (g : G) (b : AlmostEq A), (g • b).val = g • b.val)
    (h : Family A L K a B)

variable {U W : SimpleGraph (AlmostEq A)}

structure Pieces (A : Set E) (L K : Subgroup G) [MulAction G (AlmostEq A)]
    (W : SimpleGraph (AlmostEq A)) : Prop where
  move : ∀ (g : K) u, piece W (g.val • u) = g.val • piece W u
  base : piece W (baseLabel A) = supported A L
  stab : ∀ g : K, g.val • supported A L = supported A L → g.val ∈ L
  cases : ∀ u, piece W u = {u} ∨ ∃ g : K, piece W u = g.val • supported A L

omit [MulAction G (AlmostEq A)] in
lemma Segment.pieces (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
    (hu : Segment A L U) (hap : Apart A L K) :
    letI := vertexAction ha
    Pieces A L K (copies K U) := by
  let := vertexAction ha
  let W := copies K U
  have hmove (g : K) (u : AlmostEq A) : piece W (g.val • u) = g.val • piece W u :=
    piece_move (K := K) (fun _ hg _ _ h => copies_move hg h) _ g.property _
  refine ⟨hmove,hu.base_piece ha hap,?_,?_⟩
  · intro g hg
    have h := Set.smul_mem_smul_set (a := g.val) (base_mem A L)
    rw [hg] at h
    exact hap _ g.property _ (base_mem A L) _ h rfl
  intro u
  by_cases h : ∃ v, W.Adj u v
  · obtain ⟨_,g,hg,x,y,he,rfl,rfl⟩ := h
    have hx : piece W x = supported A L :=
      (piece_eq.mpr ((hu.paths _ _ (hu.ends _ _ he) (base_mem _ _)).mono
        (le_copies _ _))).trans (hu.base_piece ha hap)
    exact .inr ⟨⟨g,hg⟩,(hmove ⟨g,hg⟩ x).trans (by rw [hx])⟩
  left
  ext y
  constructor
  · intro hy
    by_contra hn
    obtain ⟨z,hz⟩ := (show W.Reachable u y from hy).nonempty_neighborSet_left
      (Ne.symm (show y ≠ u from hn))
    exact h ⟨z,hz⟩
  rintro rfl
  exact piece_self _ _

variable (r : Pieces A L K W) (hl : anchor K a = L)

include r hl in
lemma Pieces.special_fixed (k g : K)
    (hg : g.val • k.val • supported A L = k.val • supported A L) :
    g • k • a = k • a := by
  have he : (k⁻¹ * (g*k)).val ∈ L := by
    apply r.stab
    change (k.val⁻¹ * (g.val*k.val)) • supported A L = _
    rw [mul_smul,mul_smul,hg,inv_smul_smul]
  rw [← hl] at he
  simpa only [mul_smul,inv_smul_eq_iff] using anchor_mem.mp he

include r hl hm in
lemma Pieces.fixed (hy : Frame A K Y) (u : AlmostEq A) :
    ∃ y : X, ∀ g : K, g.val • piece W u = piece W u → g • y = y := by
  rcases r.cases u with he | ⟨k,he⟩
  · obtain ⟨y,hy'⟩ := hy.fixed u
    refine ⟨y,fun g hg => hy' g ?_⟩
    rw [he,Set.smul_set_singleton,Set.singleton_eq_singleton_iff] at hg
    rw [← hm,hg]
  exact ⟨k • a,fun g hg => r.special_fixed hl k g (by rwa [he] at hg)⟩

include h r in
lemma Family.piece_at {x : X} (hx : Special K a x) {u : AlmostEq A} (hu : u ∈ B x) :
    piece W u = B x := by
  obtain ⟨g,rfl⟩ := hx
  have he : B (g • a) = piece W (g.val • baseLabel A) := by rw [h.move,h.base,r.move,r.base]
  rw [he] at hu ⊢
  exact (piece_eq.mpr hu).symm

include h r hl in
lemma Family.special_inj {x y : X} (hx : Special K a x) (hy : Special K a y)
    (he : B x = B y) : x = y := by
  obtain ⟨g,rfl⟩ := hx
  obtain ⟨k,rfl⟩ := hy
  rw [h.move,h.move,h.base] at he
  have hh : (k⁻¹*g).val ∈ L := by
    apply r.stab
    change (k.val⁻¹ * g.val) • supported A L = _
    rw [mul_smul,he,inv_smul_smul]
  rw [← hl] at hh
  simpa only [mul_smul,inv_smul_eq_iff] using anchor_mem.mp hh

end Stability.Cuts

namespace Stability.Cuts
open SimpleGraph OMA.S_mo_231710
open scoped Pointwise

universe u
variable {E X : Type u} {G : Subgroup (Equiv.Perm E)} {K L J P N : Subgroup G}
    [MulAction K X] {A : Set E} {Y : SimpleGraph X} {a : X} {e : E}

variable [MulAction G (AlmostEq A)] {B : X → Set (AlmostEq A)}
    (hm : ∀ (g : G) (b : AlmostEq A), (g • b).val = g • b.val)
    (h : Family A L K a B)

variable {W : SimpleGraph (AlmostEq A)}
    (r : Pieces A L K W)

lemma map_forest {V D : Type*} (f : V ↪ D) {T : SimpleGraph V} (ht : T.IsAcyclic) :
    (T.map f).IsAcyclic := by
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  intro u v h
  obtain ⟨x,y,ha,rfl,rfl⟩ := (map_adj f _ _ _).mp h
  refine chart_bridge ht f f.injective ?_ ha
  intro z b hz
  obtain ⟨s,t,hst,he,rfl⟩ := (map_adj f _ _ _).mp hz
  obtain rfl := f.injective he
  exact ⟨_,hst,rfl⟩

include r hm

lemma Pieces.transfer (ht : Y.IsTree)
    (hi : ∀ (g : K) x y, Y.Adj x y → Y.Adj (g • x) (g • y))
    (f : X → AlmostEq A) (hf : ∀ x, f x ∈ supported A K)
    (hinj : Function.Injective (fun x => piece W (f x)))
    (he : ∀ (g : K) x, piece W (f (g • x)) = g.val • piece W (f x))
    (hfix : ∀ u, ∃ y : X, ∀ g : K, g.val • piece W u = piece W u → g • y = y) :
    ∃ R, Skeleton K (supported A K) W R := by
  let C := {b : Set (AlmostEq A) // ∃ u ∈ supported A K, piece W u = b}
  have move (g : K) (b : C) : ∃ u ∈ supported A K, piece W u = g.val • b.val := by
    obtain ⟨u,hu,he⟩ := b.property
    exact ⟨_,supported_move g.property hu (hm _ _),by rw [r.move,he]⟩
  let act : MulAction K C := {
    smul := fun g b => ⟨_,move g b⟩
    one_smul := fun b => Subtype.ext (one_smul G b.val)
    mul_smul := fun g h b => Subtype.ext (mul_smul g.val h.val b.val) }
  let j (x : X) : C := ⟨_,f x,hf x,rfl⟩
  have fixed (b : C) : ∃ y : X, ∀ g : K, g • b = b → g • y = y := by
    obtain ⟨u,_,hu⟩ := b.property
    obtain ⟨y,hy⟩ := hfix u
    exact ⟨y,fun g hg => hy g (by rw [hu]; exact congrArg Subtype.val hg)⟩
  obtain ⟨R,hr,hr'⟩ := tree_extension ht hi j (fun _ _ h => hinj (congrArg Subtype.val h))
    (fun g x => Subtype.ext (he g x)) fixed
  let m : C ↪ Set (AlmostEq A) := ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨R.map m,map_forest m hr.2,?_,?_,?_⟩
  · intro a b hab
    obtain ⟨x,y,_,rfl,rfl⟩ := (map_adj m _ _ _).mp hab
    exact x.property
  · intro u v hu hv
    let x : C := ⟨_,u,hu,rfl⟩
    let y : C := ⟨_,v,hv,rfl⟩
    exact project_reachable m (T := R.map m)
      (fun a b h => Adj.reachable ((map_adj m _ _ _).mpr ⟨a,b,h,rfl,rfl⟩))
      (hr.1.preconnected x y)
  intro g hg a b hab
  obtain ⟨x,y,hxy,rfl,rfl⟩ := (map_adj m _ _ _).mp hab
  exact (map_adj m _ _ _).mpr ⟨_,_,hr' ⟨g,hg⟩ _ _ hxy,rfl,rfl⟩

lemma Pieces.star (d : AlmostEq A) (hd : ∀ g : K, g.val • d.val = d.val) :
    ∃ R, Skeleton K (supported A K) W R := by
  obtain ⟨V,act,T,ht,hs⟩ := trivial_frame A K
  obtain ⟨x⟩ := ht.tree.1.nonempty
  apply r.transfer hm ht.tree ht.move (fun _ => projectLabel K d) (fun _ => project_mem _ _)
  · exact fun _ _ _ => Subsingleton.elim _ _
  · intro g _
    rw [← r.move,show g.val • projectLabel K d = projectLabel K d from
      Subtype.ext ((hm _ _).trans (projection_fixed g.property (hd g)))]
  exact fun _ => ⟨x,fun _ _ => Subsingleton.elim _ _⟩

end Stability.Cuts

namespace Stability.Cuts
open SimpleGraph OMA.S_mo_231710
open scoped Pointwise

universe u
variable {E X : Type u} {G : Subgroup (Equiv.Perm E)} {K L J P N : Subgroup G}
    [MulAction K X] {A : Set E} {Y : SimpleGraph X} {a : X} {e : E}

variable [MulAction G (AlmostEq A)] {B : X → Set (AlmostEq A)}
    (hm : ∀ (g : G) (b : AlmostEq A), (g • b).val = g • b.val)
    (h : Family A L K a B)

variable {W : SimpleGraph (AlmostEq A)} (r : Pieces A L K W)
    (hl : anchor K a = L) (hy : Frame A K Y)

include h r hl hy hm

theorem Family.embed_pieces {I : Type u} [MulAction K I] {F : X → Set I}
    {π : MulAction.orbit K e → X} (s : System F)
    (he : ∀ (g : K) x, F (g • x) = g • F x)
    (hp : ∀ (g : K) i, π (g • i) = g • π i)
    (hd : Detects A L K) (hc : Covered K {p : X × X | (graph F).Adj p.1 p.2})
    (hi : e ∈ active K A) (hex : ∃ x, Deep F π x) :
    ∃ R, Skeleton K (supported A K) W R := by
  obtain ⟨f,hf,hb,hg,ht⟩ := h.tag hm he hp s hd hl hc hi
  let C (x : X) := piece W (f x)
  have base (x) (hx : Special K a x) : C x = B x := h.piece_at r hx (hb x hx)
  have move (g : K) (x) : C (g • x) = g.val • C x := by
    by_cases hx : Special K a x
    · rw [base _ ((special_move g x).mpr hx),h.move,base _ hx]
    unfold C
    rw [hg _ x hx,r.move]
  have single (x : X) (hx : Deep F π x) (hn : ¬ Special K a x) (hl' : Light K E x) :
      C x = {f x} := by
    rcases r.cases (f x) with he' | ⟨g,he'⟩
    · exact he'
    have hh : f x ∈ B (g • a) := by
      rw [h.move,h.base,← he']
      exact piece_self _ _
    exact ((ht x _ hx hn (fun e' => hn ⟨g,e'.symm⟩) hl').2 hh).elim
  have heavy (x : X) (hx : Deep F π x) (y : X) (hn : x ≠ y) (hc' : C x = C y)
      (hx' : ¬ Special K a x) : ¬ Light K E x := by
    intro hlight
    have hh := single _ hx hx' hlight
    have hy' : f y ∈ C x := by rw [hc']; exact piece_self _ _
    rw [hh,Set.mem_singleton_iff] at hy'
    exact (ht _ _ hx hx' hn hlight).1 hy'.symm
  have uniq (x z : X) (hn : ¬ Light K E x) (hz : ∀ g : K, g.val • C x = C x → g • z = z) :
      x = z := by
    by_contra hne
    apply hn
    intro t
    apply (hy.small x z hne t).subset
    rintro _ ⟨g,hg',rfl⟩
    exact ⟨g,.inl ⟨hg',hz g (by rw [← move,hg'])⟩,rfl⟩
  have stab (x : X) (hx : Special K a x) (g : K) (hg' : g.val • C x = C x) :
      g • x = x := by
    have hgx := (special_move g x).mpr hx
    exact h.special_inj r hl hgx hx (by rw [← base _ hgx,← base _ hx,move,hg'])
  have inj (x y : X) (hx : Deep F π x) (hy' : Deep F π y) (hxy : C x = C y) : x = y := by
    by_contra hn
    by_cases hs : Special K a x
    · by_cases hs' : Special K a y
      · exact hn (h.special_inj r hl hs hs' (by rw [← base _ hs,← base _ hs',hxy]))
      exact hn (uniq y x (heavy y hy' x (Ne.symm hn) hxy.symm hs')
        (fun g hh => stab _ hs g (by rwa [hxy]))).symm
    have nh := heavy x hx y hn hxy hs
    by_cases hs' : Special K a y
    · exact hn (uniq _ y nh (fun g hh => stab _ hs' g (by rwa [← hxy])))
    obtain ⟨z,hz⟩ := r.fixed hm hl hy (f x)
    change ∀ g : K, g.val • C x = C x → g • z = z at hz
    have hxz := uniq _ _ nh hz
    rw [hxy] at hz
    exact hn (hxz.trans (uniq y z (heavy y hy' x (Ne.symm hn) hxy.symm hs') hz).symm)
  let := deepAction he hp
  let : Nonempty {x // Deep F π x} := ⟨⟨_,hex.choose_spec⟩⟩
  apply r.transfer hm (s.deep (π := π)).tree _ (fun x => f x.val) (fun x => hf x.val)
    (fun x y hh => Subtype.ext (inj _ _ x.property y.property hh)) (fun g x => move g x.val)
  · intro u
    obtain ⟨z,hz⟩ := r.fixed hm hl hy u
    obtain ⟨x,hx⟩ := s.deep_fixed he hp hex z
    exact ⟨x,fun g hh => hx g (hz g hh)⟩
  exact fun g _ _ => graph_smul (MulAction.toPerm g) g (fun x => he g x.val)

end Stability.Cuts

namespace Stability.Cuts
open SimpleGraph OMA.S_mo_231710
open scoped Pointwise

universe u
variable {E X : Type u} {G : Subgroup (Equiv.Perm E)} {K L J P N : Subgroup G}
    [MulAction K X] {A : Set E} {Y : SimpleGraph X} {a : X} {e : E}

variable [MulAction G (AlmostEq A)] {B : X → Set (AlmostEq A)}
    (hm : ∀ (g : G) (b : AlmostEq A), (g • b).val = g • b.val)
    (h : Family A L K a B)

variable {W : SimpleGraph (AlmostEq A)} (r : Pieces A L K W)
    (hl : anchor K a = L) (hy : Frame A K Y)
variable [TopologicalSpace E] [DiscreteTopology E]
    (hc : ∀ i : E, IsCompactPerm {q : Equiv.Perm E | q ∈ G ∧ q i = i})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
include hc ha

include r hl hy hm h

theorem Family.skeleton (hd : Detects A L K) (hlt : L < K) (hi : e ∈ active K A) :
    ∃ R, Skeleton K (supported A K) W R := by
  have hp' (i : MulAction.orbit K e) : ∃ x : X, ∀ g : K, g • i = i → g • x = x := by
    obtain ⟨u,hu⟩ := fixed_of_finite_changes ((point_conditions hc ha).2 i.val)
    obtain ⟨x,hx⟩ := hy.fixed u
    exact ⟨x,fun g hg => hx g (hu _ ⟨g.val.property,congrArg Subtype.val hg⟩)⟩
  obtain ⟨π,hp⟩ := choose_equivariant hp'
  let F := sides Y
  have s : System F := sides_system hy.tree
  have he : ∀ (g : K) x, F (g • x) = g • F x := sides_move hy.move
  have hf : Covered K {p : X × X | (graph F).Adj p.1 p.2} := by
    obtain ⟨D,hD,hd⟩ := hy.finite
    exact ⟨D,hD,fun x hx => hd x (sides_le hy.tree hx)⟩
  let j : MulAction.orbit K e := ⟨e,MulAction.mem_orbit_self _⟩
  by_cases hb : ∃ n, ∀ g : K, gap F (g • π j) (π j) ≤ n
  · rcases s.center (gap_move he) _ hb with ⟨x,hx⟩ | ⟨x,y,hn,hxy⟩
    · have hn : ¬ Special K a x := by
        rintro ⟨k,hk⟩
        have he' : a = x := by simpa only [← hk,inv_smul_smul] using hx k⁻¹
        apply hlt.not_ge
        intro g hg
        rw [← hl]
        exact (anchor_mem (g := ⟨g,hg⟩)).mpr (by rw [he']; exact hx _)
      obtain ⟨u,hu⟩ := h.single x hn
      apply r.star hm u
      intro g
      have eq := h.move g x
      rw [hx,hu,Set.smul_set_singleton,Set.singleton_eq_singleton_iff] at eq
      rw [← hm,← eq]
    have fin : {z | ∃ g ∈ K, g • e = z}.Finite := by
      apply (hy.small x y hn e).subset
      rintro _ ⟨g,hg,rfl⟩
      exact ⟨⟨g,hg⟩,hxy _,rfl⟩
    obtain ⟨d,hd'⟩ := small_label hc ha K e fin
    exact r.star hm d (fun g => hd' _ g.property)
  push Not at hb
  exact h.embed_pieces hm r hl hy s he hp hd hf hi (s.deep_exists he hp j hf hb)

omit r hl hy hm h [MulAction G (AlmostEq A)] in
theorem rooted_lift (hw : active (MulAction.stabilizer G e) A = ∅)
    (hlt : L < K) (ho : Over L K) (hg : GoodOver A L L)
    (hap : Apart A L K) (hd : Detects A L K) (hr : Rooted A K L)
    {U} (hu : Segment A L U) : ∃ V, U ≤ V ∧ Segment A K V := by
  obtain ⟨g,hg',hn⟩ : ∃ g ∈ K, g ∉ L := by
    by_contra! h
    exact hlt.not_ge (fun _ h' => h _ h')
  obtain ⟨i,hi⟩ := hap.rift_ne ha hg' hn
  have hi' := rift_active hg' hi
  obtain ⟨X,act,Y,a,hy,hl,hf⟩ := hr.decorate hc ha hw ho
  let := vertexAction ha
  have hm (g : G) (b : AlmostEq A) : (g • b).val = g • b.val := rfl
  obtain ⟨B,hB⟩ := make_family hm hl hlt.le hf
  apply hu.expand_skeleton ha hc hlt.le hg hap
  exact hB.skeleton hm (hu.pieces ha hap) hl hy hc ha hd hlt hi'

end Stability.Cuts

namespace Stability.Cuts
open scoped Pointwise
open OMA.S_mo_231710

variable {E : Type*} {G : Subgroup (Equiv.Perm E)} {A : Set E} {e : E}
    {B H L K : Subgroup G} [TopologicalSpace E] [DiscreteTopology E]
    (hc : ∀ i : E, IsCompactPerm {p : Equiv.Perm E | p ∈ G ∧ p i = i})
    (ha : ∀ g ∈ G, (symmDiff (⇑g '' A) A).Finite)
include hc ha

/- Keep the finite hole sets from the separation argument for the
eventual embedding. Each expansion preserves all label fixed points. -/
theorem build_rooted (he : MulAction.stabilizer G e ≤ B)
    (hb : Isolated A B) (ho : Over B H) (hl : H ≤ L) (hk : L < K) (hok : Over L K)
    (hspan : Spans A H L) (hh : GoodOver A L L) (hap : Apart A L K) :
    Rooted A K L := by
  obtain ⟨T,M,act,x,hm,h₁,h₂,his⟩ := isolation_tree hc he ha hb ho hl hk hok hspan hh hap
  let P := anchor K x
  have hel := he.trans (ho.le.trans hl)
  have hp : Over L P := hm.anchor_over hel hok
  have hap' : Apart A L P := fun g hg => hap g (h₂.le hg)
  obtain ⟨N,_,_,_,hm₁,hm₂⟩ := corner_tower hc ha hel hp his hap' (corner_finite ha hp)
  have root : Rooted A K P := ⟨_,act,_,x,hm.frame,rfl⟩
  exact (root.compose hc ha e hm₁.rooted).compose hc ha e hm₂.rooted

theorem stability_tree (e : E) : HasTree G A := by
  have small : Small G E := by
    intro i j t
    apply (finite_transporter_eval (point_conditions hc ha).1 i j t).subset
    rintro _ ⟨g,h,rfl⟩
    exact ⟨g.val,g.property,h,rfl⟩
  apply apart_reduction hc ha e
  intro w hw B hb _ hi H K hh hk L hl hlt hspan hg hap U hu
  have hw' : ∀ g ∈ G, (symmDiff (⇑g '' w.val) w.val).Finite :=
    fun g h => diff_finite (A := A) ⟨_,image_finite ha g h w⟩ w
  have hd := relative_detects small hb hw' hi hh.1 hl hlt.le hspan hg hap
  have hbl := hh.1.le.trans hl
  have ho : Over L K := by
    obtain ⟨S,hS,he⟩ := hk.1
    refine ⟨S,hS,le_antisymm (he.le.trans (Subgroup.closure_mono
      (Set.union_subset_union_left _ hbl))) ?_⟩
    exact (Subgroup.closure_le _).mpr (Set.union_subset hlt.le
      (fun _ hs => he.symm.le (Subgroup.subset_closure (.inr hs))))
  exact rooted_lift hc hw' hw hlt ho hg hap hd
    (build_rooted hc hw' hb hi hh.1 hl hlt ho hspan hg hap) hu

end Stability.Cuts

theorem OMA.solution : type_of% @OMA.S_mo_231710.main := by
  apply Stability.remaining_iff.mpr
  intro E _ _ G _ A hc ha he _
  exact Stability.Cuts.stability_tree hc ha he.some
