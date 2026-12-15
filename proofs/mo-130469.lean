import OMAStatements.S_mo_130469

namespace Rainbow
open OMA.S_mo_130469

variable {α : Type} (xs : List α) (s : α → Bool) (r : α → α → Bool)

def flood : ℕ → List α
  | 0 => []
  | k+1 =>
    let prev := flood k
    xs.filter fun z => s z || prev.any fun p => r p z

theorem flood_mem {k : ℕ} {z : α} :
    z ∈ flood xs s r (k+1) ↔ z ∈ xs ∧ (s z ∨ ∃ p ∈ flood xs s r k, r p z) := by
  simp [flood]

theorem flood_sub (k : ℕ) : flood xs s r k ⊆ xs := by
  cases k with
  | zero => simp [flood]
  | succ k => exact fun _ h => ((flood_mem xs s r).mp h).1

theorem flood_inc (k : ℕ) : flood xs s r k ⊆ flood xs s r (k+1) := by
  induction k with
  | zero => simp [flood]
  | succ k ih =>
    intro z hz
    obtain ⟨hx,h | ⟨p,hp,h⟩⟩ := (flood_mem xs s r).mp hz
    · exact (flood_mem xs s r).mpr ⟨hx,.inl h⟩
    · exact (flood_mem xs s r).mpr ⟨hx,.inr ⟨p,ih hp,h⟩⟩

theorem toSub [DecidableEq α] {a b : List α} : a.toFinset ⊆ b.toFinset ↔ a ⊆ b := by
  simp [Finset.subset_iff, List.subset_def]

theorem flood_closed [DecidableEq α] :
    flood xs s r (xs.length+1) ⊆ flood xs s r xs.length := by
  suffices h : ∀ k, ¬ flood xs s r (k+1) ⊆ flood xs s r k →
      k < (flood xs s r (k+1)).toFinset.card by
    by_contra H
    have hs : (flood xs s r (xs.length+1)).toFinset ⊆ xs.toFinset :=
      toSub.mpr (flood_sub xs s r _)
    exact (h _ H).not_ge ((Finset.card_le_card hs).trans (List.toFinset_card_le _))
  intro k
  induction k with
  | zero =>
    intro H
    by_contra! h
    have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    simp at he
    exact H (by rw [he]; simp)
  | succ k ih =>
    intro H
    have hn : ¬ flood xs s r (k+1) ⊆ flood xs s r k := by
      intro hh
      apply H
      intro z hz
      obtain ⟨hx,h | ⟨p,hp,h⟩⟩ := (flood_mem xs s r).mp hz
      · exact (flood_mem xs s r).mpr ⟨hx,.inl h⟩
      · exact (flood_mem xs s r).mpr ⟨hx,.inr ⟨p,hh hp,h⟩⟩
    exact lt_of_le_of_lt (ih hn) (Finset.card_lt_card
      ⟨toSub.mpr (flood_inc xs s r _),
        fun hh => H (toSub.mp hh)⟩)

abbrev E := ColoredEdge
abbrev Edges := List E
def col (e : E) := e.2.2
def Flat (I : Edges) (b : ℕ → Bool) := ∀ e ∈ I, b e.1 = b e.2.1
def Cross (I : Edges) (z : E) := ∃ b, Flat I b ∧ b z.1 ≠ b z.2.1

def reaches (I : Edges) (u : ℕ) : List ℕ :=
  let vs := u :: I.flatMap fun e => [e.1,e.2.1]
  flood vs (fun x => x == u) (fun x y => I.any fun e =>
    (e.1 == x && e.2.1 == y) || (e.1 == y && e.2.1 == x)) vs.length

def cross (I : Edges) (z : E) : Bool := !(reaches I z.1).contains z.2.1

theorem cross_spec (I : Edges) (z : E) : cross I z ↔ Cross I z := by
  let vs := z.1 :: I.flatMap fun e => [e.1,e.2.1]
  let s := fun x => x == z.1
  let r := fun x y => I.any fun e =>
    (e.1 == x && e.2.1 == y) || (e.1 == y && e.2.1 == x)
  let R := flood vs s r vs.length
  have hu : z.1 ∈ R := flood_closed vs s r ((flood_mem vs s r).mpr
    ⟨by simp [vs], .inl (by simp [s])⟩)
  have step (x y) (hy : y ∈ vs) (hr : r x y) (hx : x ∈ R) : y ∈ R :=
    flood_closed vs s r ((flood_mem vs s r).mpr ⟨hy,.inr ⟨x,hx,hr⟩⟩)
  change (!R.contains z.2.1) = true ↔ _
  simp
  constructor
  · intro hn
    refine ⟨fun x => decide (x ∈ R), ?_, by simp [hu,hn]⟩
    intro e he
    have h₁ : e.1 ∈ vs := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e,he,by simp⟩)
    have h₂ : e.2.1 ∈ vs := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e,he,by simp⟩)
    have h : e.1 ∈ R ↔ e.2.1 ∈ R :=
      ⟨step _ _ h₂ (List.any_eq_true.mpr ⟨e,he,by simp⟩),
       step _ _ h₁ (List.any_eq_true.mpr ⟨e,he,by simp⟩)⟩
    simp [h]
  · rintro ⟨b,hb,hn⟩ hv
    apply hn
    suffices ∀ k, ∀ v ∈ flood vs s r k, b z.1 = b v from this _ _ hv
    intro k
    induction k with
    | zero => simp [flood]
    | succ k ih =>
      intro v h
      obtain ⟨_,h | ⟨p,hp,h⟩⟩ := (flood_mem vs s r).mp h
      · simp [s] at h
        rw [h]
      · obtain ⟨e,he,hr⟩ := List.any_eq_true.mp h
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hr
        apply (ih p hp).trans
        rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact hb e he
        · exact (hb e he).symm

end Rainbow

namespace Rainbow

def delta (b : ℕ → Bool) (e : E) := b e.1 ^^ b e.2.1

theorem dx (b c : ℕ → Bool) (e : E) :
    delta (fun v => b v ^^ c v) e = (delta b e ^^ delta c e) := by
  unfold delta
  exact xor_swap _ _ _ _
where
  xor_swap (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem dz (b : ℕ → Bool) (e : E) : delta b e = false ↔ b e.1 = b e.2.1 := by
  simp [delta]

def Free (I : Edges) := ∀ f : E → Bool, ∃ b, ∀ e ∈ I, delta b e = f e

structure Good (A I : Edges) : Prop where
  sub : I ⊆ A
  nodup : (I.map col).Nodup
  free : Free I

variable {A I J : Edges} {z : E}

theorem Good.add (h : Good A I) (hz : z ∈ A) (hc : col z ∉ I.map col)
    (hx : Cross I z) : Good A (z :: I) := by
  refine ⟨List.cons_subset.mpr ⟨hz,h.sub⟩, List.nodup_cons.mpr ⟨hc,h.nodup⟩, ?_⟩
  intro f
  obtain ⟨b,hb⟩ := h.free f
  by_cases h₀ : delta b z = f z
  · exact ⟨b, List.forall_mem_cons.mpr ⟨h₀,hb⟩⟩
  obtain ⟨c,hc,hn⟩ := hx
  refine ⟨fun v => b v ^^ c v, List.forall_mem_cons.mpr ⟨?_,?_⟩⟩
  · have ht : delta c z ≠ false := mt (dz c z).mp hn
    rw [dx, Bool.eq_true_of_not_eq_false ht]
    revert h₀
    cases delta b z <;> cases f z <;> decide
  · intro e he
    rw [dx, hb e he, (dz c e).mpr (hc e he), Bool.xor_false]

def dropCol (I : Edges) (a : ℕ) := I.filter fun e => col e != a

theorem mem_drop {e : E} {a : ℕ} : e ∈ dropCol I a ↔ e ∈ I ∧ col e ≠ a := by
  simp [dropCol]

theorem absent (I : Edges) (a : ℕ) : a ∉ (dropCol I a).map col := by
  intro h
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
  exact (mem_drop.mp he).2 rfl

theorem Good.drop (h : Good A I) (a : ℕ) : Good A (dropCol I a) := by
  refine ⟨fun _ he => h.sub (mem_drop.mp he).1,
    h.nodup.sublist (List.filter_sublist.map col), ?_⟩
  intro f
  obtain ⟨b,hb⟩ := h.free f
  exact ⟨b, fun e he => hb e (mem_drop.mp he).1⟩

theorem drop_len (h : Good A I) (a : ℕ) : I.length ≤ (dropCol I a).length + 1 := by
  have hs : I.map col ⊆ a :: (dropCol I a).map col := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    by_cases ha : col e = a
    · exact List.mem_cons.mpr (.inl ha)
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨e,mem_drop.mpr ⟨he,ha⟩,rfl⟩))
  simpa using h.nodup.length_le_of_subset hs

def arc (I : Edges) (p z : E) := cross (dropCol I (col p)) z
def layer (A I : Edges) := flood A (cross I) (arc I)

theorem layer_mem {k : ℕ} : z ∈ layer A I (k+1) ↔
    z ∈ A ∧ (Cross I z ∨ ∃ p ∈ layer A I k, Cross (dropCol I (col p)) z) := by
  unfold layer arc
  simp only [flood_mem, cross_spec]

def back (A I : Edges) : ℕ → E → Edges → Edges
  | 0, z, J => z :: J
  | k+1, z, J =>
    match (layer A I (k+1)).find? (fun p => arc I p z) with
    | none => J
    | some p => back A I k p (z :: dropCol J (col p))

theorem back_spec (k : ℕ) (hz : z ∈ layer A I (k+1))
    (early : col z ∉ (layer A I k).map col)
    (hj : Good A J) (fresh : col z ∉ J.map col)
    (base : ∀ b, Flat I b → Flat J b)
    (cuts : ∀ p ∈ layer A I k, ∀ b, Flat (dropCol I (col p)) b → Flat (dropCol J (col p)) b) :
    Good A (back A I k z J) ∧ J.length < (back A I k z J).length := by
  induction k generalizing z J with
  | zero =>
    obtain ⟨ha,h | ⟨p,hp,_⟩⟩ := layer_mem.mp hz
    · obtain ⟨b,hb,hn⟩ := h
      exact ⟨hj.add ha fresh ⟨b,base b hb,hn⟩,by simp [back]⟩
    · simp [layer,flood] at hp
  | succ k ih =>
    have hn : z ∉ layer A I (k+1) := fun h => early (List.mem_map_of_mem h)
    obtain ⟨ha,hz'⟩ := layer_mem.mp hz
    have noSeed : ¬ Cross I z := fun h => hn (layer_mem.mpr ⟨ha,.inl h⟩)
    have noArc (q) (hq : q ∈ layer A I k) : ¬ Cross (dropCol I (col q)) z :=
      fun h => hn (layer_mem.mpr ⟨ha,.inr ⟨q,hq,h⟩⟩)
    rw [back]
    cases hp : (layer A I (k+1)).find? (fun p => arc I p z) with
    | none =>
      obtain ⟨q,hq,hx⟩ := hz'.resolve_left noSeed
      exact False.elim (List.find?_eq_none.mp hp q hq ((cross_spec _ _).mpr hx))
    | some p =>
      have hpm := List.mem_of_find?_eq_some hp
      have htest := List.find?_some hp
      have hx : Cross (dropCol I (col p)) z := (cross_spec _ _).mp htest
      have hne : col z ≠ col p := fun h => early (List.mem_map.mpr ⟨p,hpm,h.symm⟩)
      have hprev : col p ∉ (layer A I k).map col := by
        intro hh
        obtain ⟨q,hq,he⟩ := List.mem_map.mp hh
        exact noArc q hq (he.symm ▸ hx)
      have hf : col z ∉ (dropCol J (col p)).map col :=
        fun h => fresh ((List.filter_sublist.map col).subset h)
      obtain ⟨b,hb,hsep⟩ := hx
      have hg := (hj.drop (col p)).add ha hf ⟨b,cuts p hpm b hb,hsep⟩
      have hf' : col p ∉ (z :: dropCol J (col p)).map col := by
        rw [List.map_cons,List.mem_cons]
        exact not_or.mpr ⟨Ne.symm hne,absent _ _⟩
      have hb' : ∀ c, Flat I c → Flat (z :: dropCol J (col p)) c := by
        intro c hc
        exact List.forall_mem_cons.mpr ⟨by_contra fun h => noSeed ⟨c,hc,h⟩,
          fun e he => base c hc e (mem_drop.mp he).1⟩
      have hc' : ∀ q ∈ layer A I k, ∀ c, Flat (dropCol I (col q)) c →
          Flat (dropCol (z :: dropCol J (col p)) (col q)) c := by
        intro q hq c hc e he
        obtain ⟨hm,heq⟩ := mem_drop.mp he
        rcases List.mem_cons.mp hm with rfl | hm
        · exact by_contra fun h => noArc q hq ⟨c,hc,h⟩
        exact cuts q (flood_inc _ _ _ k hq) c hc e
          (mem_drop.mpr ⟨(mem_drop.mp hm).1,heq⟩)
      obtain ⟨h₁,h₂⟩ := ih hpm hprev hg hf' hb' hc'
      exact ⟨h₁,lt_of_le_of_lt (drop_len hj (col p)) h₂⟩

end Rainbow

namespace Rainbow

variable {A I : Edges}

def search (A I : Edges) : ℕ → Option Edges
  | 0 => none
  | k+1 =>
    match search A I k with
    | some J => some J
    | none =>
      ((layer A I (k+1)).find? fun z => !(I.map col).contains (col z)).map
        fun z => back A I k z I

def Covered (I R : Edges) := R.map col ⊆ I.map col

theorem search_spec (h : Good A I) (k : ℕ) :
    match search A I k with
    | none => Covered I (layer A I k)
    | some J => Good A J ∧ I.length < J.length := by
  induction k with
  | zero => simp [search,Covered,layer,flood]
  | succ k ih =>
    rw [search]
    cases hs : search A I k with
    | some J => rw [hs] at ih; exact ih
    | none =>
      rw [hs] at ih
      change Covered I (layer A I k) at ih
      cases hf : (layer A I (k+1)).find? (fun z => !(I.map col).contains (col z)) with
      | none =>
        change Covered I (layer A I (k+1))
        intro x hx
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
        simpa using List.find?_eq_none.mp hf z hz
      | some z =>
        have hn : col z ∉ I.map col := by simpa using List.find?_some hf
        exact back_spec k (List.mem_of_find?_eq_some hf) (fun hm => hn (ih hm)) h hn
          (fun _ hb => hb) (fun _ _ _ hb => hb)

theorem eliminate (h : Free I) (z : E) (hs : ¬ Cross I z) (cs : List ℕ)
    (ha : ∀ a ∈ cs, ¬ Cross (dropCol I a) z)
    (b : ℕ → Bool) (hb : ∀ e ∈ I, col e ∉ cs → b e.1 = b e.2.1) :
    b z.1 = b z.2.1 := by
  induction cs generalizing b with
  | nil => exact by_contra fun hn => hs ⟨b,fun e he => hb e he (by simp),hn⟩
  | cons a cs ih =>
    obtain ⟨c,hc⟩ := h fun e => if col e = a then delta b e else false
    have hf : Flat (dropCol I a) c := by
      intro e he
      obtain ⟨hm,hn⟩ := mem_drop.mp he
      exact (dz _ _).mp ((hc e hm).trans (if_neg hn))
    have hz : c z.1 = c z.2.1 := by_contra fun hn => ha a (by simp) ⟨c,hf,hn⟩
    have hf' : ∀ e ∈ I, col e ∉ cs → (b e.1 ^^ c e.1) = (b e.2.1 ^^ c e.2.1) := by
      intro e he hn
      apply (dz (fun v => b v ^^ c v) e).mp
      rw [dx, hc e he]
      split
      · simp
      · rename_i hne
        simpa using (dz b e).mpr (hb e he (by simp [hne,hn]))
    have ht := ih (fun x hx => ha x (List.mem_cons_of_mem _ hx)) (fun v => b v ^^ c v) hf'
    simpa [hz] using ht

def Spans (n : ℕ) (I : Edges) :=
  ∀ b, Flat I b → ∀ x y, x < n → y < n → b x = b y

def Bounded (n : ℕ) (I : Edges) := ∀ e ∈ I, e.1 < n ∧ e.2.1 < n

theorem partition_length (L : Edges) (cs : List ℕ) :
    (L.filter fun e => decide (col e ∉ cs)).length +
    (L.filter fun e => decide (col e ∈ cs)).length = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [decide_not] at ih
    by_cases hx : col x ∈ cs <;> simp [hx] <;> omega

theorem certificate (h : Good A I) (hc : Covered I (layer A I A.length))
    {n : ℕ} {T : Edges} (hs : T ⊆ A) (hd : (T.map col).Nodup) (ht : Spans n T) :
    ∃ L : Edges, L ⊆ A ∧ Spans n L ∧ L.length ≤ I.length := by
  let R := layer A I A.length
  let cs := R.map col
  let U := I.filter fun e => decide (col e ∉ cs)
  let V := T.filter fun e => decide (col e ∈ cs)
  let W := I.filter fun e => decide (col e ∈ cs)
  have hsub : V.map col ⊆ W.map col := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    have hm : col e ∈ cs := of_decide_eq_true (List.mem_filter.mp he).2
    obtain ⟨w,hw,heq⟩ := List.mem_map.mp (hc hm)
    exact List.mem_map.mpr ⟨w,List.mem_filter.mpr
      ⟨hw,decide_eq_true (heq.symm ▸ hm)⟩,heq⟩
  have hlen : V.length ≤ W.length := by
    simpa using (hd.sublist (List.filter_sublist.map col)).length_le_of_subset hsub
  refine ⟨U ++ V,List.append_subset.mpr ⟨List.Subset.trans List.filter_sublist.subset h.sub,
    List.Subset.trans List.filter_sublist.subset hs⟩,?_,?_⟩
  · intro b hb
    apply ht b
    intro z hz
    by_cases hr : z ∈ R
    · exact hb z (List.mem_append_right _ (List.mem_filter.mpr
        ⟨hz,decide_eq_true (List.mem_map_of_mem hr)⟩))
    have hn : z ∉ layer A I (A.length+1) := fun hm => hr (flood_closed _ _ _ hm)
    apply eliminate h.free z (fun hx => hn (layer_mem.mpr ⟨hs hz,.inl hx⟩)) cs
    · intro a ha hx
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
      exact hn (layer_mem.mpr ⟨hs hz,.inr ⟨q,hq,hx⟩⟩)
    · intro e he hm
      exact hb e (List.mem_append_left _ (List.mem_filter.mpr ⟨he,decide_eq_true hm⟩))
  · rw [List.length_append]
    exact (Nat.add_le_add_left hlen U.length).trans_eq (partition_length I cs)

end Rainbow

namespace Rainbow
open OMA.S_mo_130469 SimpleGraph

variable {n : ℕ} {I A : Edges}

theorem connected_spans (hc : (edgeGraph n I).Connected) : Spans n I := by
  intro b hb x y hx hy
  have H : ∀ u v : Fin n, (edgeGraph n I).Reachable u v → b u.val = b v.val := by
    intro u v hv
    rw [reachable_iff_reflTransGen] at hv
    induction hv with
    | refl => rfl
    | @tail v w _ h ih =>
      apply ih.trans
      rcases (fromRel_adj _ _ _ |>.mp h).2 with ⟨c,he⟩ | ⟨c,he⟩
      · exact hb (v.val,w.val,c) he
      · exact (hb (w.val,v.val,c) he).symm
  exact H ⟨x,hx⟩ ⟨y,hy⟩ (hc _ _)

theorem edge_bound (hc : (edgeGraph n I).Connected) : Nat.card (edgeGraph n I).edgeSet ≤ I.length := by
  obtain ⟨u⟩ := hc.nonempty
  have : NeZero n := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) u.isLt)⟩
  let f : E → Sym2 (Fin n) := fun e => s(Fin.ofNat n e.1, Fin.ofNat n e.2.1)
  have hs : (edgeGraph n I).edgeSet ⊆ f '' (↑I.toFinset : Set E) := by
    intro e
    induction e using Sym2.inductionOn with
    | _ v w =>
      intro he
      rcases (fromRel_adj _ _ _ |>.mp ((mem_edgeSet _).mp he)).2 with ⟨c,h⟩ | ⟨c,h⟩
      · exact ⟨(v.val,w.val,c),List.mem_toFinset.mpr h,by simp [f]⟩
      · exact ⟨(w.val,v.val,c),List.mem_toFinset.mpr h,by simp [f,Sym2.eq_swap]⟩
  have he : Nat.card (edgeGraph n I).edgeSet ≤ I.length := by
    rw [Nat.card_coe_set_eq]
    refine (Set.ncard_le_ncard hs).trans ((Set.ncard_image_le (Finset.finite_toSet _)).trans ?_)
    rw [Set.ncard_coe_finset]
    exact List.toFinset_card_le I
  exact he

theorem connected_bound (hc : (edgeGraph n I).Connected) : n ≤ I.length + 1 := by
  have he := edge_bound hc
  exact le_trans (by simpa using hc.card_vert_le_card_edgeSet_add_one :
    n ≤ Nat.card (edgeGraph n I).edgeSet + 1) (Nat.add_le_add_right he 1)

variable [NeZero n]

theorem spans_connected (hb : Bounded n I) (hs : Spans n I) : (edgeGraph n I).Connected := by
  classical
  refine ⟨?_⟩
  intro u v
  let G := edgeGraph n I
  let b := fun x => decide (G.Reachable u (Fin.ofNat n x))
  have hf : Flat I b := by
    intro e he
    obtain ⟨hx,hy⟩ := hb e he
    have hr : G.Reachable (Fin.ofNat n e.1) (Fin.ofNat n e.2.1) := by
      by_cases h : Fin.ofNat n e.1 = Fin.ofNat n e.2.1
      · rw [h]
      apply Adj.reachable
      refine (fromRel_adj _ _ _).mpr ⟨h,.inl ⟨col e,?_⟩⟩
      simpa [Fin.ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, col] using he
    have heq := propext (Iff.intro (fun h => Reachable.trans h hr)
      (fun h => Reachable.trans h hr.symm) :
      G.Reachable u (Fin.ofNat n e.1) ↔ G.Reachable u (Fin.ofNat n e.2.1))
    simp only [b,heq]
  have he := hs b hf u.val v.val u.isLt v.isLt
  simpa [b, Reachable.rfl,G] using he

def sample (n : ℕ) [NeZero n] (I : Edges) (b : Fin n → Bool) :
    (↥I.toFinset → Bool) × Bool :=
  (fun e => delta (fun x => b (Fin.ofNat n x)) e.val, b 0)

theorem sample_surj (hb : Bounded n I) (hf : Free I) : Function.Surjective (sample n I) := by
  rintro ⟨f,t⟩
  obtain ⟨b,hb'⟩ := hf fun e => if he : e ∈ I.toFinset then f ⟨e,he⟩ else false
  let k := b 0 ^^ t
  refine ⟨fun v => b v.val ^^ k, Prod.ext ?_ ?_⟩
  · funext e
    have hm := List.mem_toFinset.mp e.property
    obtain ⟨hx,hy⟩ := hb _ hm
    have h := hb' _ hm
    rw [dif_pos e.property] at h
    change ((b (Fin.ofNat n e.val.1).val ^^ k) ^^ (b (Fin.ofNat n e.val.2.1).val ^^ k)) = f e
    rw [← h]
    simp only [Fin.ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy,delta]
    generalize b e.val.1 = a
    generalize b e.val.2.1 = d
    cases a <;> cases d <;> cases k <;> rfl
  · change (b 0 ^^ (b 0 ^^ t)) = t
    simp

theorem good_tree (hb : Bounded n I) (h : Good A I) (hl : n ≤ I.length + 1) :
    (edgeGraph n I).IsTree := by
  have sur := sample_surj hb h.free
  have card : Fintype.card (Fin n → Bool) =
      Fintype.card ((↥I.toFinset → Bool) × Bool) := by
    apply le_antisymm _ (Fintype.card_le_of_surjective _ sur)
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_coe,
      List.toFinset_card_of_nodup (h.nodup.of_map col), Fintype.card_fin, Fintype.card_bool,
      ← pow_succ]
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr hl
  have hinj := ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨sur,card⟩).1
  have hs : Spans n I := by
    intro b hf x y hx hy
    have he : (fun v : Fin n => b v.val) = fun _ => b 0 := by
      apply hinj
      refine Prod.ext ?_ rfl
      funext e
      have hm := List.mem_toFinset.mp e.property
      obtain ⟨h₁,h₂⟩ := hb _ hm
      simp [sample,delta,Fin.ofNat,Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂,hf _ hm]
    exact (congrFun he ⟨x,hx⟩).trans (congrFun he ⟨y,hy⟩).symm
  have hc := spans_connected hb hs
  apply isTree_iff_connected_and_card.mpr
  refine ⟨hc,le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  have hle : I.length + 1 ≤ n := by
    have h' := Fintype.card_le_of_surjective _ sur
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_coe,
      List.toFinset_card_of_nodup (h.nodup.of_map col), Fintype.card_fin, Fintype.card_bool,
      ← pow_succ] at h'
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h'
  have he := edge_bound hc
  simpa using (Nat.add_le_add_right he 1).trans hle

end Rainbow

namespace Rainbow
open OMA.S_mo_130469

def grow (A : Edges) : ℕ → Edges
  | 0 => []
  | k+1 =>
    let I := grow A k
    (search A I A.length).getD I

theorem grow_spec (A : Edges) (k : ℕ) :
    Good A (grow A k) ∧
      (k ≤ (grow A k).length ∨ search A (grow A k) A.length = none) := by
  induction k with
  | zero =>
    refine ⟨⟨by simp [grow],by simp [grow],?_⟩, .inl (Nat.zero_le _)⟩
    exact fun _ => ⟨fun _ => false,by simp [grow]⟩
  | succ k ih =>
    obtain ⟨hg,hi⟩ := ih
    have h := search_spec hg A.length
    rw [grow]
    cases hs : search A (grow A k) A.length with
    | none =>
      rw [hs] at h
      exact ⟨hg,.inr hs⟩
    | some J =>
      rw [hs] at h
      have h' : Good A J ∧ (grow A k).length < J.length := h
      refine ⟨h'.1, .inl ?_⟩
      rcases hi with hi | hi
      · exact lt_of_le_of_lt hi h'.2
      · rw [hi] at hs
        contradiction

theorem good_length {A I : Edges} (h : Good A I) : I.length ≤ A.length :=
  (h.nodup.of_map col).length_le_of_subset h.sub

theorem max_spec (A : Edges) :
    Good A (grow A A.length) ∧ Covered (grow A A.length) (layer A (grow A A.length) A.length) := by
  obtain ⟨hg,h⟩ := grow_spec A A.length
  refine ⟨hg,?_⟩
  have ht := search_spec hg A.length
  cases hs : search A (grow A A.length) A.length with
  | none => rw [hs] at ht; exact ht
  | some J =>
    rw [hs] at ht
    have ht' : Good A J ∧ (grow A A.length).length < J.length := ht
    have hle := h.resolve_right (by rw [hs]; simp)
    exact False.elim ((lt_of_le_of_lt hle ht'.2).not_ge (good_length ht'.1))

theorem free_length {n : ℕ} [NeZero n] {A I : Edges} (hb : Bounded n I)
    (h : Good A I) : I.length + 1 ≤ n := by
  have hs := Fintype.card_le_of_surjective _ (sample_surj hb h.free)
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_coe,
    List.toFinset_card_of_nodup (h.nodup.of_map col), Fintype.card_fin, Fintype.card_bool,
    ← pow_succ] at hs
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hs

def solve (g : GraphInput) : Option Edges :=
  let I := grow g.2 g.2.length
  if I.length + 1 = g.1 then some I else none

theorem bounded_sub {g : GraphInput} (hv : ValidInput g) {I : Edges} (hs : I ⊆ g.2) :
    Bounded g.1 I := by
  intro e he
  obtain ⟨h₁,h₂⟩ := hv.1 e (hs he)
  exact ⟨h₁.trans h₂,h₂⟩

theorem solve_correct (g : GraphInput) (hv : ValidInput g) :
    (∀ es, solve g = some es → RainbowSpanningTree g es) ∧
      (solve g = none ↔ ¬ ∃ es, RainbowSpanningTree g es) := by
  let I := grow g.2 g.2.length
  obtain ⟨hg,hc⟩ := max_spec g.2
  have hb : Bounded g.1 I := bounded_sub hv hg.sub
  change (∀ es, (if I.length + 1 = g.1 then some I else none) = some es →
    RainbowSpanningTree g es) ∧ ((if I.length + 1 = g.1 then some I else none) = none ↔ _)
  split
  · rename_i h
    have : NeZero g.1 := ⟨by omega⟩
    have ht : RainbowSpanningTree g I := ⟨hg.sub,hg.nodup,good_tree hb hg h.ge⟩
    constructor
    · intro es he
      exact Option.some.inj he ▸ ht
    · exact iff_of_false (by simp) (fun hn => hn ⟨I,ht⟩)
  · rename_i h
    refine ⟨by simp,iff_of_true rfl ?_⟩
    rintro ⟨T,hs,hd,ht⟩
    obtain ⟨u⟩ := ht.connected.nonempty
    have : NeZero g.1 := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) u.isLt)⟩
    obtain ⟨L,hl,hsp,hli⟩ := certificate hg hc hs hd (connected_spans ht.connected)
    have hn := connected_bound (spans_connected (bounded_sub hv hl) hsp)
    exact h (le_antisymm (free_length hb hg) (hn.trans (Nat.add_le_add_right hli 1)))

theorem reduce_to_machine
    (machine : Nonempty (Turing.TM2ComputableInPolyTime encodeInput encodeOutput solve)) :
    type_of% @OMA.S_mo_130469.main := ⟨solve,machine,solve_correct⟩

end Rainbow

namespace Rainbow.Machine
open Turing StateTransition

abbrev Sym := Option Bool
abbrev Word := List Sym
abbrev Store (K : Type) := K → Word
abbrev Test := Option Sym → Bool

inductive Cmd (K : Type) where
  | push (i : K) (a : Sym)
  | pop (i : K)
  | seq (c d : Cmd K)
  | cond (i : K) (p : Test) (c d : Cmd K)
  | loop (i : K) (p : Test) (c : Cmd K)

variable {K : Type} [DecidableEq K]
open Cmd

inductive Runs : Cmd K → Store K → Store K → ℕ → Prop where
  | push (i : K) (a : Sym) (x : Store K) :
      Runs (.push i a) x (Function.update x i (a :: x i)) 1
  | pop (i : K) (x : Store K) : Runs (.pop i) x (Function.update x i (x i).tail) 1
  | seq {c d x y z m n} : Runs c x y m → Runs d y z n → Runs (.seq c d) x z (m+n+1)
  | yes {i p c d x y m} : p (x i).head? = true → Runs c x y m → Runs (.cond i p c d) x y (m+1)
  | no {i p c d x y m} : p (x i).head? = false → Runs d x y m → Runs (.cond i p c d) x y (m+1)
  | stop {i p c x} : p (x i).head? = false → Runs (.loop i p c) x x 1
  | more {i p c x y z m n} : p (x i).head? = true → Runs c x y m →
      Runs (.loop i p c) y z n → Runs (.loop i p c) x z (m+n+1)
  | weaken {c x y m n} : Runs c x y m → m ≤ n → Runs c x y n

abbrev PC (K : Type) := List (Cmd K)

def labels : Cmd K → PC K → List (PC K)
  | .seq c d, t => (.seq c d :: t) :: (labels c (d :: t) ++ labels d t)
  | .cond i p c d, t => (.cond i p c d :: t) :: (labels c t ++ labels d t)
  | .loop i p c, t => (.loop i p c :: t) :: labels c (.loop i p c :: t)
  | c, t => [c :: t]

omit [DecidableEq K] in
theorem start_mem (c : Cmd K) (t : PC K) : c :: t ∈ labels c t := by
  cases c <;> simp [labels]

abbrev Addr (L : List (PC K)) := {t : PC K // t ∈ L}
abbrev Instr (L : List (PC K)) := TM2.Stmt (fun _ : K => Sym) (Addr L) Bool
abbrev Config (L : List (PC K)) := TM2.Cfg (fun _ : K => Sym) (Addr L) Bool

open scoped Classical in
noncomputable def addr (L : List (PC K)) (t : PC K) : Option (Addr L) :=
  if h : t ∈ L then some ⟨t,h⟩ else none

noncomputable def jump (L : List (PC K)) (t : PC K) : Instr L :=
  match addr L t with
  | none => .halt
  | some a => .goto fun _ => a

noncomputable def test (L : List (PC K)) (i : K) (p : Test) (a b : PC K) : Instr L :=
  .peek i (fun _ s => p s) (.branch id
    (.load (fun _ => false) (jump L a)) (.load (fun _ => false) (jump L b)))

noncomputable def program (L : List (PC K)) (a : Addr L) : Instr L :=
  match a.val with
  | [] => .halt
  | .push i s :: t => .push i (fun _ => s) (jump L t)
  | .pop i :: t => .pop i (fun _ _ => false) (jump L t)
  | .seq c d :: t => jump L (c :: d :: t)
  | .cond i p c d :: t => test L i p (c :: t) (d :: t)
  | .loop i p c :: t => test L i p (c :: .loop i p c :: t) t

noncomputable def cfg (L : List (PC K)) (t : PC K) (x : Store K) : Config L :=
  ⟨addr L t,false,x⟩

theorem jump_step (L : List (PC K)) (t : PC K) (x : Store K) :
    TM2.stepAux (jump L t) false x = cfg L t x := by
  unfold jump cfg
  cases addr L t <;> rfl

theorem tick {L : List (PC K)} {t : PC K} (h : t ∈ L) (x : Store K) :
    TM2.step (program L) (cfg L t x) = some (TM2.stepAux (program L ⟨t,h⟩) false x) := by
  simp [cfg,addr,h]

def Goes (L : List (PC K)) (t : PC K) (x : Store K) (u : PC K) (y : Store K) (m : ℕ) :=
  Nonempty (EvalsToInTime (TM2.step (program L)) (cfg L t x) (some (cfg L u y)) m)

variable {L : List (PC K)} {t u v : PC K} {x y z : Store K} {m n : ℕ}

theorem one (h : TM2.step (program L) (cfg L t x) = some (cfg L u y)) : Goes L t x u y 1 :=
  ⟨⟨⟨1,h⟩,le_rfl⟩⟩

theorem Goes.trans (h : Goes L t x u y m) (g : Goes L u y v z n) : Goes L t x v z (n+m) :=
  h.elim fun a => g.elim fun b => ⟨EvalsToInTime.trans _ _ _ _ _ _ a b⟩

theorem Goes.weaken (h : Goes L t x u y m) (hle : m ≤ n) : Goes L t x u y n :=
  h.elim fun a => ⟨⟨a.toEvalsTo,a.steps_le_m.trans hle⟩⟩

theorem simulate {c : Cmd K} (h : Runs c x y m) (hs : labels c t ⊆ L) :
    Goes L (c :: t) x t y m := by
  induction h generalizing t with
  | push i a x =>
    apply one
    rw [tick (hs (start_mem _ _))]
    simp [program,jump_step]
  | pop i x =>
    apply one
    rw [tick (hs (start_mem _ _))]
    simp [program,jump_step]
  | @seq c d x y z m n _ _ hc hd =>
    have h0 : Goes L (.seq c d :: t) x (c :: d :: t) x 1 := by
      apply one
      rw [tick (hs (start_mem _ _))]
      simp [program,jump_step]
    rw [labels,List.cons_subset,List.append_subset] at hs
    rw [Nat.add_comm m n]
    exact h0.trans ((hc hs.2.1).trans (hd hs.2.2))
  | @yes i p c d x y m hp _ ih =>
    have h0 : Goes L (.cond i p c d :: t) x (c :: t) x 1 := by
      apply one
      rw [tick (hs (start_mem _ _))]
      simp [program,test,hp,jump_step]
    rw [labels,List.cons_subset,List.append_subset] at hs
    exact h0.trans (ih hs.2.1)
  | @no i p c d x y m hp _ ih =>
    have h0 : Goes L (.cond i p c d :: t) x (d :: t) x 1 := by
      apply one
      rw [tick (hs (start_mem _ _))]
      simp [program,test,hp,jump_step]
    rw [labels,List.cons_subset,List.append_subset] at hs
    exact h0.trans (ih hs.2.2)
  | stop hp =>
    apply one
    rw [tick (hs (start_mem _ _))]
    simp [program,test,hp,jump_step]
  | @more i p c x y z m n hp _ _ hc hd =>
    have h0 : Goes L (.loop i p c :: t) x (c :: .loop i p c :: t) x 1 := by
      apply one
      rw [tick (hs (start_mem _ _))]
      simp [program,test,hp,jump_step]
    have hb := hd hs
    rw [labels,List.cons_subset] at hs
    rw [Nat.add_comm m n]
    exact h0.trans ((hc hs.2).trans hb)
  | weaken _ hle ih => exact (ih hs).weaken hle

end Rainbow.Machine

namespace Rainbow.Machine
open Turing OMA.S_mo_130469

variable {K : Type}

theorem labels_nonempty (c : Cmd K) (t : PC K) : [] ∉ labels c t := by
  induction c generalizing t <;> simp_all [labels]

variable [DecidableEq K] [Fintype K]

noncomputable def compile (i o : K) (c : Cmd K) : FinTM2 where
  K := K
  k₀ := i
  k₁ := o
  Γ _ := Sym
  Λ := Addr (labels c [])
  main := ⟨[c],start_mem c []⟩
  ΛFin := by classical exact Fintype.ofFinite _
  σ := Bool
  initialState := false
  m := program (labels c [])

omit [Fintype K] in
def single (i : K) (w : Word) : Store K := fun k => if k = i then w else []

theorem initial (i o : K) (c : Cmd K) (w : Word) :
    initList (compile i o c) w = cfg (labels c []) [c] (single i w) := by
  unfold cfg
  rw [addr, dif_pos (start_mem c [])]
  congr 1

theorem finalCfg (i o : K) (c : Cmd K) (w : Word) :
    haltList (compile i o c) w = cfg (labels c []) [] (single o w) := by
  unfold cfg
  rw [addr,dif_neg (labels_nonempty c [])]
  congr 1

theorem polytime {α β : Type} {ea : α → Word} {eb : β → Word} {f : α → β}
    (i o : K) (c : Cmd K) (p : Polynomial ℕ)
    (h : ∀ a, Runs c (single i (ea a)) (single o (eb (f a))) (p.eval (ea a).length)) :
    Nonempty (TM2ComputableInPolyTime ea eb f) := by
  classical
  refine ⟨⟨⟨compile i o c,Equiv.refl Sym,Equiv.refl Sym⟩,p,fun a => ?_⟩⟩
  have ht := simulate (h a) (t := []) (List.Subset.refl _)
  unfold TM2OutputsInTime
  change StateTransition.EvalsToInTime _ (initList (compile i o c) ((ea a).map id))
    (some (haltList (compile i o c) ((eb (f a)).map id))) _
  erw [List.map_id,List.map_id,initial,finalCfg]
  exact Classical.choice ht

theorem of_program (i o : K) (c : Cmd K) (p : Polynomial ℕ)
    (h : ∀ g, Runs c (single i (encodeInput g)) (single o (encodeOutput (solve g)))
      (p.eval (encodeInput g).length)) : type_of% @OMA.S_mo_130469.main :=
  reduce_to_machine (polytime i o c p h)

end Rainbow.Machine

namespace Rainbow.Machine
open Cmd

variable {K : Type} [DecidableEq K]

def dispatch (i : K) (f : Sym → Cmd K) : Cmd K :=
  .cond i (fun s => s == some none) (f none)
    (.cond i (fun s => s == some (some true)) (f (some true)) (f (some false)))

theorem run_dispatch {i : K} {x y : Store K} {f : Sym → Cmd K} {a : Sym} {m : ℕ}
    (hx : (x i).head? = some a) (h : Runs (f a) x y m) :
    Runs (dispatch i f) x y (m+2) := by
  unfold dispatch
  cases a with
  | none =>
    exact (Runs.yes (by simp [hx]) h).weaken (Nat.le_succ _)
  | some b =>
    apply Runs.no (by simp [hx])
    cases b
    · exact Runs.no (by simp [hx]) h
    · exact Runs.yes (by simp [hx]) h

def clear (i : K) := loop i Option.isSome (.pop i)

theorem run_clear (x : Store K) (i : K) :
    Runs (clear i) x (Function.update x i []) (2 * (x i).length + 1) := by
  generalize he : x i = w
  induction w generalizing x with
  | nil =>
    have hh : Function.update x i [] = x := he ▸ Function.update_eq_self i x
    rw [hh]
    exact Runs.stop (by simp [he])
  | cons a w ih =>
    have h := ih (Function.update x i (x i).tail) (by simp [he])
    rw [Function.update_idem] at h
    apply (Runs.more (by simp [he]) (Runs.pop i x) h : Runs (clear i) _ _ _).weaken
    simp
    omega

def transfer (i j : K) :=
  loop i Option.isSome (dispatch i fun a => .seq (.pop i) (.push j a))

theorem run_transfer (x : Store K) {i j : K} (hij : i ≠ j) :
    Runs (transfer i j) x (Function.update (Function.update x i []) j ((x i).reverse ++ x j))
      (6 * (x i).length + 1) := by
  generalize he : x i = w
  induction w generalizing x with
  | nil =>
    have hh : Function.update x i [] = x := he ▸ Function.update_eq_self i x
    simp only [hh,List.reverse_nil,List.nil_append,Function.update_eq_self]
    exact Runs.stop (by simp [he])
  | cons a w ih =>
    let y := Function.update (Function.update x i (x i).tail) j (a :: x j)
    have hy : y i = w := by simp [y,hij,he]
    have hj : y j = a :: x j := by simp [y]
    have hstep : Runs (dispatch i fun b => .seq (.pop i) (.push j b)) x y 5 := by
      apply run_dispatch (a := a) (by simp [he])
      have h := Runs.seq (Runs.pop i x) (Runs.push j a _)
      rw [Function.update_of_ne hij.symm] at h
      exact h
    have h := ih y hy
    rw [hj,show Function.update (Function.update y i []) j (w.reverse ++ a :: x j) =
        Function.update (Function.update x i []) j ((a :: w).reverse ++ x j) from by
      funext k
      by_cases hj' : k = j
      · simp [hj']
      by_cases hi' : k = i
      · simp [hi',hij]
      simp [y,hj',hi']] at h
    apply (Runs.more (by simp [he]) hstep h : Runs (transfer i j) _ _ _).weaken
    simp
    omega

def relocate (i j tmp : K) := seq (transfer i tmp) (transfer tmp j)

theorem run_relocate (x : Store K) {i j t : K} (hi : i ≠ t) (hj : j ≠ t)
    (he : x t = []) :
    Runs (relocate i j t) x
      (Function.update (Function.update x i []) j (x i ++ Function.update x i [] j))
      (12 * (x i).length + 3) := by
  have h := Runs.seq (run_transfer x hi) (run_transfer _ hj.symm)
  rw [he,List.append_nil,Function.update_self,List.reverse_reverse,
      Function.update_of_ne hj,Function.update_idem] at h
  have hu : Function.update (Function.update x i []) t [] = Function.update x i [] := by
    conv_lhs => arg 3; rw [← he]
    have hself := Function.update_eq_self t (Function.update x i [])
    rw [Function.update_of_ne hi.symm] at hself
    exact hself
  rw [hu,List.length_reverse] at h
  exact h.weaken (by omega)

def duplicateRev (i j t : K) :=
  loop i Option.isSome (dispatch i fun a => .seq (.pop i) (.seq (.push j a) (.push t a)))

theorem run_duplicateRev (x : Store K) {i j t : K} (hi : i ≠ t) (hj : j ≠ t) (hij : i ≠ j) :
    Runs (duplicateRev i j t) x
      (Function.update (Function.update (Function.update x i []) j ((x i).reverse ++ x j))
        t ((x i).reverse ++ x t)) (8 * (x i).length + 1) := by
  generalize he : x i = w
  induction w generalizing x with
  | nil =>
    have hh : Function.update x i [] = x := he ▸ Function.update_eq_self i x
    simp only [hh,List.reverse_nil,List.nil_append,Function.update_eq_self]
    exact Runs.stop (by simp [he])
  | cons a w ih =>
    let y := Function.update (Function.update (Function.update x i (x i).tail)
      j (a :: x j)) t (a :: x t)
    have hy : y i = w := by simp [y,hij,hi,he]
    have hyj : y j = a :: x j := by simp [y,hj]
    have hyt : y t = a :: x t := by simp [y]
    have hstep : Runs (dispatch i fun b => .seq (.pop i) (.seq (.push j b) (.push t b))) x y 7 := by
      apply run_dispatch (a := a) (by simp [he])
      have h := Runs.seq (Runs.pop i x) (Runs.seq (Runs.push j a _) (Runs.push t a _))
      simp only [Function.update_of_ne hij.symm, Function.update_of_ne hj.symm,
        Function.update_of_ne hi.symm] at h
      exact h
    have h := ih y hy
    rw [hyj,hyt,show Function.update (Function.update (Function.update y i []) j
        (w.reverse ++ a :: x j)) t (w.reverse ++ a :: x t) =
        Function.update (Function.update (Function.update x i []) j
          ((a :: w).reverse ++ x j)) t ((a :: w).reverse ++ x t) from by
      funext k
      by_cases ht' : k = t
      · simp [ht']
      by_cases hj' : k = j
      · simp [hj',hj]
      by_cases hi' : k = i
      · simp [hi',hij,hi]
      simp [y,hj',hi',ht']] at h
    apply (Runs.more (by simp [he]) hstep h : Runs (duplicateRev i j t) _ _ _).weaken
    simp
    omega

end Rainbow.Machine

namespace Rainbow.Machine
open OMA.S_mo_130469 Computability

def field (n : ℕ) : Word := (encodeNat n).map some ++ [none]
def record (e : E) : Word := field e.1 ++ field e.2.1 ++ field (col e)
def records (A : Edges) := A.flatMap record

theorem fields (A : Edges) :
    encodeNaturals (A.flatMap fun e => [e.1,e.2.1,e.2.2]) = records A := by
  induction A with
  | nil => rfl
  | cons e A ih =>
    change encodeNaturals (e.1 :: e.2.1 :: e.2.2 :: _) = _
    change field e.1 ++ (field e.2.1 ++ (field e.2.2 ++
      encodeNaturals (A.flatMap fun w => [w.1,w.2.1,w.2.2]))) = _
    rw [ih]
    simp [records,record,col]

theorem in_eq (g : GraphInput) : encodeInput g = field g.1 ++ records g.2 :=
  congrArg (field g.1 ++ ·) (fields g.2)

theorem success_eq (A : Edges) : encodeOutput (some A) = some true :: records A :=
  congrArg (some true :: ·) (fields A)

theorem min_length (A : Edges) : 3 * A.length ≤ (records A).length := by
  induction A with
  | nil => simp
  | cons e A ih =>
    change 3 * (e :: A).length ≤ (record e ++ records A).length
    simp only [record,field,List.length_append,List.length_cons,List.length_nil]
    omega

theorem input_bound (g : GraphInput) : 3 * g.2.length + 1 ≤ (encodeInput g).length := by
  rw [in_eq,List.length_append]
  have h := min_length g.2
  simp only [field,List.length_append,List.length_cons,List.length_nil]
  omega

theorem records_length (A : Edges) :
    (records A).length = (A.map fun e => (record e).length).sum := by
  induction A with
  | nil => rfl
  | cons e A ih =>
    change (record e ++ records A).length = _
    rw [List.length_append,ih,List.map_cons,List.sum_cons]

theorem selection_length {A I : Edges} (h : Good A I) :
    (records I).length ≤ (records A).length := by
  obtain ⟨L,hp,hs⟩ := (h.nodup.of_map col).subperm h.sub
  rw [records_length,records_length,← (hp.map (fun e => (record e).length)).sum_eq]
  exact (hs.map _).sum_le_sum (fun _ _ => Nat.zero_le _)

theorem output_bound (g : GraphInput) :
    (encodeOutput (solve g)).length ≤ (encodeInput g).length := by
  have h := selection_length (max_spec g.2).1
  rw [in_eq,List.length_append]
  unfold solve
  dsimp only
  split
  · rw [success_eq,List.length_cons]
    simp only [field,List.length_append,List.length_cons,List.length_nil]
    omega
  · change 1 ≤ _
    simp only [field,List.length_append,List.length_cons,List.length_nil]
    omega

def scan : Word → List Bool × Word
  | [] => ([],[])
  | none :: w => ([],w)
  | some b :: w =>
    let p := scan w
    (b :: p.1,p.2)

theorem scan_field (n : ℕ) (w : Word) : scan (field n ++ w) = (encodeNat n,w) := by
  unfold field
  generalize encodeNat n = bs
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (b :: (scan (bs.map some ++ [none] ++ w)).1, (scan (bs.map some ++ [none] ++ w)).2) = _
    rw [ih]

def readField (w : Word) : ℕ × Word :=
  let p := scan w
  (decodeNat p.1,p.2)

theorem read_field (n : ℕ) (w : Word) : readField (field n ++ w) = (n,w) := by
  simp [readField,scan_field]

def readEdges : ℕ → Word → Edges
  | 0, _ => []
  | _+1, [] => []
  | k+1, w =>
    let u := readField w
    let v := readField u.2
    let c := readField v.2
    (u.1,v.1,c.1) :: readEdges k c.2

theorem read_edges (A : Edges) (k : ℕ) (h : A.length ≤ k) : readEdges k (records A) = A := by
  induction A generalizing k with
  | nil => cases k <;> rfl
  | cons e A ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      have hn : record e ++ records A ≠ [] := by simp [record,field]
      have hr : ∀ w : Word, w ≠ [] → readEdges (k+1) w =
          let u := readField w
          let v := readField u.2
          let c := readField v.2
          (u.1,v.1,c.1) :: readEdges k c.2 := by
        intro w hw
        cases w with
        | nil => contradiction
        | cons => rfl
      change readEdges (k+1) (record e ++ records A) = _
      rw [hr _ hn]
      simp only [record,List.append_assoc,read_field,ih k (Nat.le_of_succ_le_succ h)]
      rfl

def parse (w : Word) : GraphInput := ((readField w).1,readEdges w.length (readField w).2)

theorem parse_input (g : GraphInput) : parse (encodeInput g) = g := by
  have h := input_bound g
  have hh : g.2.length ≤ (encodeInput g).length := by omega
  rw [in_eq] at hh ⊢
  simp only [parse,read_field,read_edges _ _ hh]

end Rainbow.Machine

namespace Rainbow.Machine
open Polynomial Function

abbrev Mem := Store ℕ
abbrev Code := Cmd ℕ
abbrev put (s : Mem) (i : ℕ) (w : Word) := update s i w

def Fresh (s : Mem) (d : ℕ) := ∀ i, d ≤ i → s i = []

structure Ctx (X : Type) where
  size : X → ℕ
  depth : ℕ
  ok : X → Mem → Prop
  live : ∀ x, ∃ s, ok x s ∧ Fresh s depth
  stable : ∀ {x s i}, ok x s → depth ≤ i → ∀ w, ok x (put s i w)

variable {X Y : Type} {G : Ctx X} {H : Ctx Y}

def Small (G : Ctx X) (f : X → ℕ) :=
  ∃ p : Polynomial ℕ, ∀ x, f x ≤ p.eval (G.size x)

def P (G : Ctx X) (f : X → Word) :=
  ∀ d, G.depth ≤ d → ∃ (p : Polynomial ℕ) (c : Code),
    ∀ x s, G.ok x s → Fresh s d → Runs c s (put s d (f x)) (p.eval (G.size x))

structure Ext (G : Ctx X) (H : Ctx Y) (π : Y → X) : Prop where
  size : ∀ y, H.size y = G.size (π y)
  depth : G.depth ≤ H.depth
  ok : ∀ y s, H.ok y s → G.ok (π y) s

variable {π : Y → X} {a b : X → ℕ} {f g : X → Word}

theorem Small.lift (h : Small G a) (e : Ext G H π) : Small H (fun y => a (π y)) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun y => by rw [e.size]; exact hp _⟩

theorem Small.mono (h : Small G a) (l : ∀ x, b x ≤ a x) : Small G b := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun x => (l x).trans (hp x)⟩

theorem Small.add (h : Small G a) (i : Small G b) : Small G (fun x => a x + b x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := i
  exact ⟨p+q,fun x => by rw [eval_add]; exact Nat.add_le_add (hp x) (hq x)⟩

theorem Small.mul (h : Small G a) (i : Small G b) : Small G (fun x => a x * b x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := i
  exact ⟨p*q,fun x => by rw [eval_mul]; exact Nat.mul_le_mul (hp x) (hq x)⟩

theorem small_const (n : ℕ) : Small G (fun _ => n) :=
  ⟨Polynomial.C n, fun _ => by simp⟩

theorem P.lift (h : P G f) (e : Ext G H π) : P H (fun y => f (π y)) := by
  intro d hd
  obtain ⟨p,c,hc⟩ := h d (e.depth.trans hd)
  exact ⟨p,c,fun y s hy hf => by rw [e.size]; exact hc _ _ (e.ok _ _ hy) hf⟩

theorem P.eq (h : P G f) (he : ∀ x, f x = g x) : P G g := (funext he) ▸ h

theorem Fresh.next {s : Mem} {d : ℕ} (h : Fresh s d) (w : Word) :
    Fresh (put s d w) (d+1) := by
  intro i hi
  rw [put,update_of_ne (by omega : i ≠ d)]
  exact h _ (by omega)

theorem Fresh.reset {s : Mem} {d : ℕ} (h : Fresh s d) {i : ℕ} (hi : d ≤ i) :
    put s i [] = s := by
  rw [← h i hi]
  exact update_eq_self _ _

theorem Runs.length {c : Code} {s t : Mem} {m : ℕ} (h : Runs c s t m) (i : ℕ) :
    (t i).length ≤ (s i).length + m := by
  induction h with
  | push j a s =>
    by_cases hi : i = j <;> simp [hi]
  | pop j s =>
    by_cases hi : i = j <;> simp [hi]
    omega
  | stop => omega
  | _ => omega

theorem P.small (h : P G f) : Small G (fun x => (f x).length) := by
  obtain ⟨p,c,hc⟩ := h _ le_rfl
  refine ⟨p,fun x => ?_⟩
  obtain ⟨s,hs,ht⟩ := G.live x
  simpa [put,ht _ le_rfl] using (hc x s hs ht).length G.depth

theorem emptyP : P G (fun _ => []) := by
  intro d _
  refine ⟨1,.pop d,fun x s _ hf => ?_⟩
  simpa [hf _ le_rfl,put] using Runs.pop d s

theorem P.push (h : P G f) (a : Sym) : P G (fun x => a :: f x) := by
  intro d hd
  obtain ⟨p,c,hc⟩ := h d hd
  refine ⟨p+1+1,.seq c (.push d a),fun x s hs hf => ?_⟩
  simpa [put] using Runs.seq (hc x s hs hf) (Runs.push d a _)

theorem P.tail (h : P G f) : P G (fun x => (f x).tail) := by
  intro d hd
  obtain ⟨p,c,hc⟩ := h d hd
  refine ⟨p+1+1,.seq c (.pop d),fun x s hs hf => ?_⟩
  simpa [put] using Runs.seq (hc x s hs hf) (Runs.pop d _)

end Rainbow.Machine

namespace Rainbow.Machine
open Polynomial Function
variable {X Y : Type} {G : Ctx X} {H : Ctx Y} {π : Y → X} {f g : X → Word}

theorem loadP (i : ℕ) (hi : i < G.depth) (hs : ∀ x s, G.ok x s → s i = f x)
    (hb : Small G (fun x => (f x).length)) : P G f := by
  obtain ⟨p,hp⟩ := hb
  intro d hd
  refine ⟨14*p+3,.seq (transfer i (d+1)) (duplicateRev (d+1) i d),fun x s h hf => ?_⟩
  have a : i ≠ d + 1 := by omega
  have b : i ≠ d := by omega
  have e : d ≠ d+1 := by omega
  have r := Runs.seq (run_transfer s a) (run_duplicateRev _ e.symm b a.symm)
  simp only [update_self,update_of_ne a,update_of_ne e,update_of_ne b.symm,
    hf _ le_rfl,hf (d+1) (by omega),List.append_nil,List.reverse_reverse,List.length_reverse,
    update_idem] at r
  rw [update_comm a,show update s (d+1) [] = s from hf.reset (by omega),
    update_idem,update_eq_self,hs x s h] at r
  apply r.weaken
  simp only [eval_add,eval_ofNat,eval_mul]
  have hh : (f x).length ≤ p.eval (G.size x) := hp x
  omega

theorem P.rev (h : P G f) : P G (fun x => (f x).reverse) := by
  intro d hd
  obtain ⟨p,c,hc⟩ := h (d+1) (by omega)
  refine ⟨p+6*p+2,.seq c (transfer (d+1) d),fun x s hs hf => ?_⟩
  have r := hc x s hs (fun i hi => hf i (by omega))
  have l := r.length (d+1)
  have t := Runs.seq r (run_transfer _ (by omega : d+1 ≠ d))
  simp only [put,update_self,update_idem,update_of_ne (by omega : d ≠ d+1),
    hf _ le_rfl,hf (d+1) (by omega),List.append_nil,List.length_nil] at l t
  rw [show update s (d+1) [] = s from hf.reset (by omega)] at t
  apply t.weaken
  simp only [eval_add,eval_mul,eval_ofNat]
  omega

theorem P.app (h : P G f) (k : P G g) : P G (fun x => f x ++ g x) := by
  intro d hd
  obtain ⟨p,c,hc⟩ := k d hd
  obtain ⟨q,b,hb⟩ := h.rev (d+1) (by omega)
  refine ⟨p+q+6*q+3,.seq (.seq c b) (transfer (d+1) d),fun x s hs hf => ?_⟩
  have r := hb x _ (G.stable hs hd (g x)) (hf.next _)
  have l := r.length (d+1)
  have t := Runs.seq (Runs.seq (hc x s hs hf) r) (run_transfer _ (by omega : d+1 ≠ d))
  simp only [put,update_self,update_idem,update_of_ne (by omega : d ≠ d+1),
    update_of_ne (by omega : d+1 ≠ d),hf (d+1) (by omega),List.length_nil,
    List.reverse_reverse,List.length_reverse] at l t
  rw [update_comm (by omega : d ≠ d+1),show update s (d+1) [] = s from hf.reset (by omega),
    update_idem] at t
  apply t.weaken
  simp only [eval_add,eval_mul,eval_ofNat]
  omega

def restrict (G : Ctx X) (a : X → Prop) : Ctx {x // a x} where
  size x := G.size x
  depth := G.depth
  ok x := G.ok x
  stable h := G.stable h
  live x := G.live x

theorem restricted (G : Ctx X) (a : X → Prop) :
    Ext G (restrict G a) Subtype.val := ⟨fun _ => rfl,le_rfl,fun _ _ h => h⟩

theorem P.branch (h : P G f) (t : Test)
    (a : P (restrict G (fun x => t (f x).head? = true)) (fun x => g x.val))
    (b : P (restrict G (fun x => t (f x).head? = false)) (fun x => g x.val)) : P G g := by
  intro d hd
  obtain ⟨p,c,hc⟩ := h d hd
  obtain ⟨q,u,hu⟩ := a d hd
  obtain ⟨r,v,hv⟩ := b d hd
  refine ⟨p+2*p+q+r+4,.seq c (.cond d t (.seq (clear d) u) (.seq (clear d) v)),
    fun x s hs hf => ?_⟩
  have w := hc x s hs hf
  have l := w.length d
  simp only [put,update_self,hf d le_rfl,List.length_nil] at l
  have z := run_clear (put s d (f x)) d
  rw [put,update_idem,update_self,show update s d [] = s from hf.reset le_rfl] at z
  simp only [eval_add,eval_mul,eval_ofNat]
  cases ht : t (f x).head? with
  | true =>
    have y : Runs u s (put s d (g x)) (q.eval (G.size x)) := hu ⟨x,ht⟩ s hs hf
    refine Runs.weaken (Runs.seq w (Runs.yes ?_ (Runs.seq z y))) (by omega)
    simpa [put] using ht
  | false =>
    have y : Runs v s (put s d (g x)) (r.eval (G.size x)) := hv ⟨x,ht⟩ s hs hf
    refine Runs.weaken (Runs.seq w (Runs.no ?_ (Runs.seq z y))) (by omega)
    simpa [put] using ht

theorem P.ite {u : X → Word} (h : P G f) (t : Test) (a : P G g) (b : P G u) :
    P G (fun x => if t (f x).head? then g x else u x) := by
  apply h.branch t
  · exact (a.lift (restricted G _)).eq fun x => (if_pos x.property).symm
  · exact (b.lift (restricted G _)).eq fun x => (if_neg (by simp [x.property])).symm

end Rainbow.Machine

namespace Rainbow.Machine
open Polynomial Function
variable {X Y : Type} {G : Ctx X} {H : Ctx Y} {π : Y → X} {f g : X → Word}

def commit (i d : ℕ) : Code := .seq (clear i) (relocate d i (d+1))

theorem run_commit {s : Mem} {d i : ℕ} (h : Fresh s d) (hi : i < d) (w : Word) :
    Runs (commit i d) (put s d w) (put s i w) (2*(s i).length + 12*w.length + 5) := by
  have r := Runs.seq (run_clear (put s d w) i)
    (run_relocate _ (by omega : d ≠ d+1) (by omega : i ≠ d+1)
      (by simp [put,show d+1 ≠ i by omega,h (d+1) (by omega)]))
  simp only [put,update_of_ne hi.ne,update_of_ne hi.ne',update_comm hi.ne',
    update_idem,update_self,List.append_nil] at r
  rw [update_comm hi.ne, show update s d [] = s from h.reset le_rfl] at r
  exact r.weaken (by omega)

def pair (s : Mem) (d : ℕ) (a b : Word) := put (put s d a) (d+1) b

theorem Fresh.pairNext {s : Mem} {d : ℕ} (h : Fresh s d) (a b : Word) :
    Fresh (pair s d a b) (d+2) := (h.next a).next b

def install (d : ℕ) : Code := .seq (commit (d+1) (d+3)) (commit d (d+2))

theorem run_install {s : Mem} {d : ℕ} (hf : Fresh s d) (a b u v : Word) :
    Runs (install d) (pair (pair s d a b) (d+2) u v) (pair s d u v)
      (2*a.length + 2*b.length + 12*u.length + 12*v.length + 11) := by
  have r := run_commit ((hf.pairNext a b).next u) (by omega : d+1 < d+3) v
  have t := run_commit (hf.pairNext a v) (by omega : d < d+2) u
  simp only [pair,put,update_of_ne (by omega : d+1 ≠ d+2), update_self,
    update_comm (by omega : d+2 ≠ d+1), update_idem] at r
  simp only [pair,put,update_of_ne (by omega : d ≠ d+1),update_self,
    update_comm (by omega : d+1 ≠ d),update_idem] at t
  exact (Runs.seq r t).weaken (by omega)

def bindPair (G : Ctx X) (π : Y → X) (a b : Y → Word) (d : ℕ) (hd : G.depth ≤ d) :
    Ctx Y where
  depth := d+2
  size y := G.size (π y)
  ok y t := G.ok (π y) t ∧ t d = a y ∧ t (d+1) = b y
  stable := by
    rintro y s i ⟨h,ha,hb⟩ hi w
    exact ⟨G.stable h (by omega) w,by simp [put,show d ≠ i by omega,ha],
      by simp [put,show d+1 ≠ i by omega,hb]⟩
  live := by
    intro y
    obtain ⟨s,hs,ht⟩ := G.live (π y)
    have hf : Fresh s d := fun i hi => ht _ (hd.trans hi)
    exact ⟨pair s d (a y) (b y),⟨G.stable (G.stable hs hd _) (by omega) _,
      by simp [pair,put],by simp [pair,put]⟩,hf.pairNext _ _⟩

variable {a b u v : Y → Word}

def Step (G : Ctx X) (π : Y → X) (a b u v : Y → Word) :=
  ∀ H : Ctx Y, Ext G H π → P H a → P H b → P H u ∧ P H v

theorem run_step {fLen gLen : X → ℕ} (h : Step G π a b u v)
    (ha : Small G fLen) (hb : Small G gLen)
    (la : ∀ y, (a y).length ≤ fLen (π y)) (lb : ∀ y, (b y).length ≤ gLen (π y))
    (d : ℕ) (hd : G.depth ≤ d) :
    ∃ (p : Polynomial ℕ) (c : Code), ∀ y s, G.ok (π y) s → Fresh s d →
      Runs c (pair s d (a y) (b y)) (pair s d (u y) (v y)) (p.eval (G.size (π y))) := by
  let H := bindPair G π a b d hd
  have e : Ext G H π := ⟨fun _ => rfl,by change G.depth ≤ d+2; omega,fun _ _ t => t.1⟩
  obtain ⟨hu,hv⟩ := h H e
    (loadP d (show d < d+2 by omega) (fun _ _ t => t.2.1) ((ha.lift e).mono la))
    (loadP (d+1) (show d+1 < d+2 by omega) (fun _ _ t => t.2.2) ((hb.lift e).mono lb))
  obtain ⟨p,c,hc⟩ := hu (d+2) le_rfl
  obtain ⟨q,r,hr⟩ := hv (d+3) (Nat.le_succ _)
  obtain ⟨m,hm⟩ := ha
  obtain ⟨n,hn⟩ := hb
  refine ⟨13*p+13*q+2*m+2*n+13,.seq (.seq c r) (install d),fun y s hs hf => ?_⟩
  have hy : H.ok y (pair s d (a y) (b y)) :=
    ⟨G.stable (G.stable hs hd _) (by omega) _,by simp [pair,put],by simp [pair,put]⟩
  have ht := hf.pairNext (a y) (b y)
  have t := hc y _ hy ht
  have z := hr y _ (H.stable hy (le_refl (d+2)) (u y)) (ht.next _)
  have l := t.length (d+2)
  have j := z.length (d+3)
  simp only [put,update_self,update_of_ne (by omega : d+3 ≠ d+2),ht _ le_rfl,
    ht (d+3) (by omega),List.length_nil] at l j
  apply (Runs.seq (Runs.seq t z) (run_install hf _ _ _ _)).weaken
  rw [e.size] at l j ⊢
  simp only [eval_add,eval_mul,eval_ofNat]
  have := (la y).trans (hm _)
  have := (lb y).trans (hn _)
  omega

end Rainbow.Machine

namespace Rainbow.Machine
open Polynomial Function
variable {X Y : Type} {G : Ctx X} {H : Ctx Y} {π : Y → X} {f g : X → Word}

inductive Trail (π : Y → X) (a b u v : Y → Word) (x : X) (z : Word) :
    Word → Word → ℕ → Prop where
  | done : Trail π a b u v x z z [] 0
  | step (y : Y) {k : ℕ} : π y = x → b y ≠ [] → Trail π a b u v x z (u y) (v y) k →
      Trail π a b u v x z (a y) (b y) (k+1)

variable {a b u v : Y → Word}

theorem run_trail {x : X} {s : Mem} {d : ℕ} {z w t : Word} {k : ℕ}
    {p : Polynomial ℕ} {c : Code}
    (hc : ∀ y s, G.ok (π y) s → Fresh s d →
      Runs c (pair s d (a y) (b y)) (pair s d (u y) (v y)) (p.eval (G.size (π y))))
    (hs : G.ok x s) (hf : Fresh s d) (tr : Trail π a b u v x z w t k) :
    Runs (.loop (d+1) Option.isSome c) (pair s d w t) (put s d z)
      (k*(p.eval (G.size x)+1)+1) := by
  induction tr with
  | done =>
    rw [pair,(hf.next z).reset le_rfl,zero_mul,zero_add]
    exact Runs.stop (by simp [put,hf (d+1) (by omega)])
  | step y he hne _ ih =>
    have r := hc y s (he.symm ▸ hs) hf
    rw [he] at r
    apply (Runs.more _ r ih).weaken
    · rw [Nat.succ_mul]
      omega
    · simp [pair,put,hne]

theorem loopP {z : X → Word} {k m n : X → ℕ}
    (ha : P G f) (hb : P G g) (hk : Small G k)
    (hm : Small G m) (hn : Small G n)
    (la : ∀ y, (a y).length ≤ m (π y)) (lb : ∀ y, (b y).length ≤ n (π y))
    (st : Step G π a b u v)
    (tr : ∀ x, Trail π a b u v x (z x) (f x) (g x) (k x)) : P G z := by
  intro d hd
  obtain ⟨p,c,hc⟩ := ha d hd
  obtain ⟨q,r,hr⟩ := hb (d+1) (by omega)
  obtain ⟨l,j,hj⟩ := run_step st hm hn la lb d hd
  obtain ⟨i,hi⟩ := hk
  refine ⟨p+q+1+(i*(l+1)+1)+1,.seq (.seq c r) (.loop (d+1) Option.isSome j),
    fun x s hs hf => ?_⟩
  have h := hr x _ (G.stable hs hd (f x)) (hf.next _)
  apply (Runs.seq (Runs.seq (hc x s hs hf) h) (run_trail hj hs hf (tr x))).weaken
  simp only [eval_add,eval_mul,eval_one]
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hi x)) _) _) _

def tag (b : Bool) : Word := if b then [none] else []
def B (G : Ctx X) (p : X → Bool) := P G (fun x => tag (p x))

theorem P.test (h : P G f) (t : Test) : B G (fun x => t (f x).head?) :=
  h.ite t (emptyP.push none) emptyP

variable {p q : X → Bool}

theorem B.choose (h : B G p) (a : P G f) (b : P G g) :
    P G (fun x => if p x then f x else g x) := by
  exact (P.ite h Option.isSome a b).eq (fun x => by cases p x <;> rfl)

theorem B.neg (h : B G p) : B G (fun x => !(p x)) :=
  (h.choose emptyP (emptyP.push none)).eq (fun x => by dsimp only; cases p x <;> rfl)

theorem B.or (h : B G p) (i : B G q) : B G (fun x => p x || q x) :=
  (h.choose (emptyP.push none) i).eq (fun x => by dsimp only; cases p x <;> rfl)

theorem B.and (h : B G p) (i : B G q) : B G (fun x => p x && q x) :=
  (h.choose i emptyP).eq (fun x => by dsimp only; cases p x <;> rfl)

theorem B.eq (h : B G p) (i : ∀ x, p x = q x) : B G q := (funext i) ▸ h

theorem P.first (h : P G f) : P G (fun x => (f x).take 1) := by
  have r := h.ite Option.isSome (h.ite (· == some none) (emptyP.push none)
    (h.ite (· == some (some true)) (emptyP.push (some true)) (emptyP.push (some false)))) emptyP
  apply r.eq
  intro x
  cases f x with
  | nil => rfl
  | cons a l =>
    cases a with
    | none => rfl
    | some b => cases b <;> rfl

end Rainbow.Machine

namespace Rainbow.Machine
open Polynomial Function
variable {X Y : Type} {G : Ctx X} {H : Ctx Y} {π : Y → X} {f g : X → Word}

open List
variable {α : Type} {L : X → List α} {enc : α → Word} {acc : X → List α → Word}

structure Cursor (L : X → List α) where
  x : X
  l : List α
  e : α
  r : List α
  split : l ++ e :: r = L x

theorem flatBound {l r : List α} (h : l <+ r) (enc : α → Word) :
    (l.flatMap enc).length ≤ (r.flatMap enc).length :=
  (h.flatMap enc).length_le

theorem foldP {m : X → ℕ}
    (src : P G (fun x => (L x).flatMap enc)) (ne : ∀ e, enc e ≠ [])
    (init : P G (fun x => acc x []))
    (sm : Small G m) (bd : ∀ x l, l <+: L x → (acc x l).length ≤ m x)
    (body : ∀ H : Ctx (Cursor L), Ext G H Cursor.x →
      P H (fun y => acc y.x y.l) → P H (fun y => enc y.e ++ y.r.flatMap enc) →
      P H (fun y => acc y.x (y.l ++ [y.e])) ∧ P H (fun y => y.r.flatMap enc)) :
    P G (fun x => acc x (L x)) := by
  have sk : Small G (fun x => (L x).length) := by
    apply src.small.mono
    intro x
    induction L x with
    | nil => simp
    | cons e r ih =>
      have h := List.length_pos_iff.mpr (ne e)
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  refine loopP (π := Cursor.x (L := L))
    (a := fun y => acc y.x y.l) (b := fun y => enc y.e ++ y.r.flatMap enc)
    (u := fun y => acc y.x (y.l ++ [y.e])) (v := fun y => y.r.flatMap enc)
    init src sk sm src.small (fun y => bd _ _ ⟨_,y.split⟩) ?_ body ?_
  · intro y
    rw [← y.split,List.flatMap_append,List.flatMap_cons]
    simp only [List.length_append]; omega
  intro x
  suffices ∀ r l, l ++ r = L x →
      Trail (Cursor.x (L := L)) (fun y => acc y.x y.l)
        (fun y => enc y.e ++ y.r.flatMap enc)
        (fun y => acc y.x (y.l ++ [y.e])) (fun y => y.r.flatMap enc)
        x (acc x (L x)) (acc x l) (r.flatMap enc) r.length from this _ [] rfl
  intro r
  induction r with
  | nil =>
    intro l hl
    rw [List.append_nil] at hl
    rw [hl]
    exact .done
  | cons e r ih =>
    intro l hl
    rw [List.flatMap_cons]
    refine Trail.step (π := Cursor.x (L := L)) (a := fun y => acc y.x y.l)
      (b := fun y => enc y.e ++ y.r.flatMap enc)
      (u := fun y => acc y.x (y.l ++ [y.e])) (v := fun y => y.r.flatMap enc)
      ⟨x,l,e,r,hl⟩ rfl ?_ (ih (l ++ [e]) (by simpa using hl))
    simp [ne]

def Split (enc : α → Word) :=
  (∀ e, enc e ≠ []) ∧ ∀ {Y : Type} {H : Ctx Y} {e : Y → α} {r : Y → Word},
    P H (fun y => enc (e y) ++ r y) → P H (fun y => enc (e y)) ∧ P H r

theorem splitFold {m : X → ℕ} (sp : Split enc)
    (src : P G (fun x => (L x).flatMap enc)) (init : P G (fun x => acc x []))
    (sm : Small G m) (bd : ∀ x l, l <+: L x → (acc x l).length ≤ m x)
    (body : ∀ H : Ctx (Cursor L), Ext G H Cursor.x →
      P H (fun y => acc y.x y.l) → P H (fun y => enc y.e) →
      P H (fun y => y.r.flatMap enc) → P H (fun y => acc y.x (y.l ++ [y.e]))) :
    P G (fun x => acc x (L x)) := by
  apply foldP src sp.1 init sm bd
  intro H h a b
  obtain ⟨u,v⟩ := sp.2 b
  exact ⟨body H h a u v,v⟩

def ticks (n : ℕ) : Word := List.replicate n none

theorem ticks_len (n : ℕ) : (ticks n).length = n := List.length_replicate

theorem tick_flat (l : List Unit) :
    l.flatMap (fun _ => [none] : Unit → Word) = ticks l.length := by
  induction l with
  | nil => rfl
  | cons e l ih => rw [List.flatMap_cons,ih,List.length_cons]; rfl

theorem splitUnit : Split (fun _ : Unit => ([none] : Word)) :=
  ⟨fun _ => by simp,fun h => ⟨emptyP.push _,h.tail⟩⟩

theorem countP (sp : Split enc) (src : P G (fun x => (L x).flatMap enc)) :
    P G (fun x => ticks (L x).length) := by
  refine splitFold (acc := fun _ l => ticks l.length) sp src emptyP src.small ?_ ?_
  · intro x l hl
    rw [ticks_len]
    have hh := flatBound hl.sublist enc
    apply le_trans _ hh
    clear hh hl
    induction l with
    | nil => simp
    | cons e r ih =>
      have h := List.length_pos_iff.mpr (sp.1 e)
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  · intro H _ a _ _
    exact (a.push none).eq fun y => by rw [List.length_append]; rfl

end Rainbow.Machine

namespace Rainbow.Machine
open Polynomial Function
variable {X Y : Type} {G : Ctx X} {H : Ctx Y} {π : Y → X} {f g : X → Word}

open List
def unitWord (a : Sym) : Word := [a]

theorem flat_unit (w : Word) : w.flatMap unitWord = w := by
  induction w <;> simp_all [unitWord]

theorem wordFold {acc : X → Word → Word} {m : X → ℕ} (src : P G f)
    (init : P G (fun x => acc x [])) (sm : Small G m)
    (bd : ∀ x l, l <+: f x → (acc x l).length ≤ m x)
    (body : ∀ H : Ctx (Cursor f), Ext G H Cursor.x →
      P H (fun y => acc y.x y.l) → P H (fun y => [y.e]) →
      P H (fun y => acc y.x (y.l ++ [y.e]))) : P G (fun x => acc x (f x)) := by
  refine foldP (enc := unitWord) (acc := acc) (L := f) (src.eq fun x => (flat_unit _).symm)
    (by simp [unitWord]) init sm bd ?_
  intro H h a b
  exact ⟨body H h a (b.first.eq fun _ => rfl),b.tail⟩

theorem P.takeBits (h : P G f) (t : Sym → Bool) :
    P G (fun x => (f x).takeWhile t) := by
  suffices P G (fun x => (f x).reverse.reverse.takeWhile t) by simpa
  refine wordFold (acc := fun _ l => l.reverse.takeWhile t) h.rev emptyP h.rev.small ?_ ?_
  · intro x l hl
    exact (takeWhile_prefix (l := l.reverse) t).length_le.trans (by rw [length_reverse]; exact hl.length_le)
  · intro H _ a b
    refine (b.ite (fun s => s.any t) (b.app a) emptyP).eq ?_
    intro y
    simp only [reverse_append,reverse_singleton,singleton_append]
    cases ht : t y.e <;> simp [ht]

theorem drop_step (l : Word) (e : Sym) (t : Sym → Bool) :
    (l ++ [e]).dropWhile t =
    if (l.dropWhile t).head?.isSome then l.dropWhile t ++ [e]
    else if t e then [] else [e] := by
  induction l with
  | nil => cases h : t e <;> simp [h]
  | cons b l ih => cases h : t b <;> simp [h,ih]

theorem P.dropBits (h : P G f) (t : Sym → Bool) :
    P G (fun x => (f x).dropWhile t) := by
  refine wordFold (acc := fun _ l => l.dropWhile t) h emptyP h.small ?_ ?_
  · intro x l hl
    exact (dropWhile_suffix (l := l) t).length_le.trans hl.length_le
  · intro H _ a b
    refine (a.ite Option.isSome (a.app b) (b.ite (fun s => s.any t) emptyP b)).eq ?_
    intro y
    rw [drop_step]
    rfl

theorem field_parts (n : ℕ) (r : Word) :
    ((field n ++ r).takeWhile Option.isSome ++ [none] = field n) ∧
    ((field n ++ r).dropWhile Option.isSome).tail = r := by
  unfold field
  induction Computability.encodeNat n with
  | nil => simp
  | cons b l ih => simp_all

theorem splitField : Split field := by
  refine ⟨by simp [field],?_⟩
  intro Y H e r h
  exact ⟨((h.takeBits Option.isSome).app (emptyP.push none)).eq
    (fun y => (field_parts _ _).1), (h.dropBits Option.isSome).tail.eq
    (fun y => (field_parts _ _).2)⟩

theorem parts {e : X → E} (h : P G (fun x => record (e x))) :
    P G (fun x => field (e x).1) ∧ P G (fun x => field (e x).2.1) ∧
    P G (fun x => field (col (e x))) := by
  simp only [record,append_assoc] at h
  obtain ⟨a,b⟩ := splitField.2 h
  exact ⟨a,splitField.2 b⟩

theorem splitRecord : Split record := by
  refine ⟨by simp [record,field],?_⟩
  intro Y H e r h
  simp only [record,append_assoc] at h
  obtain ⟨a,h⟩ := splitField.2 h
  obtain ⟨b,h⟩ := splitField.2 h
  obtain ⟨c,h⟩ := splitField.2 h
  exact ⟨(a.app b).app c,h⟩

end Rainbow.Machine

namespace Rainbow.Machine
open Polynomial Function
variable {X Y : Type} {G : Ctx X} {H : Ctx Y} {π : Y → X} {f g : X → Word}

open List

def cancelBits : Word → Word → Word
  | [], w => none :: w
  | _ :: _, [] => []
  | a :: l, b :: r => if a = b then cancelBits l r else []

theorem cancel_len (l r : Word) : (cancelBits l r).length ≤ r.length + 1 := by
  induction l generalizing r with
  | nil => simp [cancelBits]
  | cons a l ih =>
    cases r with
    | nil => simp [cancelBits]
    | cons b r =>
      by_cases h : a = b
      · simpa [cancelBits,h] using (ih r).trans (Nat.le_succ _)
      · simp [cancelBits,h]

theorem cancel_ok (l r : Word) :
    ((cancelBits l r).head?.isSome && (cancelBits l r).tail.head?.isNone) = (l == r) := by
  induction l generalizing r with
  | nil => cases r <;> rfl
  | cons a l ih =>
    cases r with
    | nil => rfl
    | cons b r =>
      by_cases h : a = b
      · simpa [cancelBits,h] using ih r
      · simp [cancelBits,h,beq_iff_eq]

def popIf (w : Word) (e : Sym) : Word :=
  if w.tail.head? == some e then none :: w.tail.tail else []

theorem cancel_step (l r : Word) (e : Sym) :
    cancelBits (l ++ [e]) r = popIf (cancelBits l r) e := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons b r =>
      by_cases h : b = e
      · simp [cancelBits,popIf,h]
      · simp [cancelBits,popIf,h,Ne.symm h]
  | cons a l ih =>
    cases r with
    | nil => rfl
    | cons b r =>
      by_cases h : a = b
      · simpa [cancelBits,h] using ih r
      · simp [cancelBits,h,popIf]

theorem popIfP {e : X → Sym} (a : P G f) (b : P G (fun x => [e x])) :
    P G (fun x => popIf (f x) (e x)) := by
  have h (s : Sym) : P G (fun x => popIf (f x) s) :=
    a.tail.ite (· == some s) (a.tail.tail.push none) emptyP
  refine (b.ite (· == some none) (h none)
    (b.ite (· == some (some true)) (h (some true)) (h (some false)))).eq ?_
  intro x
  cases e x with
  | none => rfl
  | some b => cases b <;> rfl

theorem sameP (a : P G f) (b : P G g) : B G (fun x => f x == g x) := by
  have h : P G (fun x => cancelBits (f x) (g x)) := by
    refine wordFold (acc := fun x l => cancelBits l (g x)) a (b.push none)
      (b.small.add (small_const 1)) (fun _ _ _ => cancel_len _ _) ?_
    intro H _ u v
    exact (popIfP u v).eq fun _ => (cancel_step _ _ _).symm
  exact ((h.test Option.isSome).and (h.tail.test Option.isNone)).eq fun _ => cancel_ok _ _

theorem field_inj : Injective field := by
  intro x y h
  have e := read_field x []
  rw [h,read_field] at e
  exact (Prod.mk.inj e).1.symm

theorem equalP {m n : X → ℕ} (a : P G (fun x => field (m x)))
    (b : P G (fun x => field (n x))) : B G (fun x => m x == n x) :=
  (sameP a b).eq fun x => by apply Bool.eq_iff_iff.mpr; simp [field_inj.eq_iff]

end Rainbow.Machine

namespace Rainbow.Machine
open Polynomial Function
variable {X Y : Type} {G : Ctx X} {H : Ctx Y} {π : Y → X} {f g : X → Word}

open List
variable {α : Type} {enc : α → Word} {L : X → List α} {pred : X → α → Bool}

def Check (G : Ctx X) (enc : α → Word) (pred : X → α → Bool) :=
  ∀ {Y : Type} {H : Ctx Y} {π : Y → X} (e : Y → α), Ext G H π →
    P H (fun y => enc (e y)) → B H (fun y => pred (π y) (e y))

theorem filterP (sp : Split enc) (src : P G (fun x => (L x).flatMap enc))
    (test : Check G enc pred) :
    P G (fun x => ((L x).filter (pred x)).flatMap enc) := by
  refine splitFold (acc := fun x l => (l.filter (pred x)).flatMap enc) sp src
    emptyP src.small (fun _ _ hl => flatBound (filter_sublist.trans hl.sublist) _) ?_
  intro H h a b _
  refine ((test Cursor.e h b).choose (a.app b) a).eq ?_
  intro y
  cases ht : pred y.x y.e <;> simp [ht]

theorem anyP (sp : Split enc) (src : P G (fun x => (L x).flatMap enc))
    (test : Check G enc pred) : B G (fun x => (L x).any (pred x)) := by
  refine splitFold (acc := fun x l => tag (l.any (pred x))) sp src emptyP
    (small_const 1) ?_ ?_
  · intro x l _
    cases l.any (pred x) <;> simp [tag]
  · intro H h a b _
    have ha : B H (fun y => y.l.any (pred y.x)) := a
    exact (ha.or (test Cursor.e h b)).eq fun y => by simp

theorem branchP {p : X → Bool} (h : B G p)
    (yes : ∀ {Y : Type} {H : Ctx Y} {π : Y → X}, Ext G H π →
      (∀ y, p (π y) = true) → P H (fun y => f (π y)))
    (no : ∀ {Y : Type} {H : Ctx Y} {π : Y → X}, Ext G H π →
      (∀ y, p (π y) = false) → P H (fun y => f (π y))) : P G f := by
  apply P.branch h Option.isSome
  · exact yes (restricted G _) fun y => by
      have hy := y.property
      cases he : p y.val <;> simp_all [tag]
  · exact no (restricted G _) fun y => by
      have hy := y.property
      cases he : p y.val <;> simp_all [tag]

theorem flat_nonempty (sp : Split enc) (l : List α) :
    (l.flatMap enc).head?.isSome = l.head?.isSome := by
  cases l with
  | nil => rfl
  | cons e l => simp [sp.1]

theorem optionP {o : X → Option α} (sp : Split enc)
    (h : P G (fun x => ((o x).toList).flatMap enc))
    (yes : ∀ {Y : Type} {H : Ctx Y} {π : Y → X} (e : Y → α), Ext G H π →
      (∀ y, o (π y) = some (e y)) → P H (fun y => enc (e y)) → P H (fun y => f (π y)))
    (no : ∀ {Y : Type} {H : Ctx Y} {π : Y → X}, Ext G H π →
      (∀ y, o (π y) = none) → P H (fun y => f (π y))) : P G f := by
  have t : B G (fun x => (o x).isSome) :=
    (h.test Option.isSome).eq fun x => by rw [flat_nonempty sp]; cases o x <;> rfl
  apply branchP t
  · intro Y H π ext ht
    let e (y : Y) := (o (π y)).get (ht y)
    have he (y) : o (π y) = some (e y) := (Option.some_get _).symm
    exact yes e ext he ((h.lift ext).eq fun y => by rw [he]; simp)
  · intro Y H π ext ht
    exact no ext fun y => Option.not_isSome_iff_eq_none.mp (by simp [ht])

theorem findP (sp : Split enc) (src : P G (fun x => (L x).flatMap enc))
    (test : Check G enc pred) :
    P G (fun x => ((L x).find? (pred x)).toList.flatMap enc) := by
  refine splitFold (acc := fun x l => (l.find? (pred x)).toList.flatMap enc) sp src
    emptyP src.small ?_ ?_
  · intro x l hl
    apply flatBound _ enc
    apply List.Sublist.trans _ hl.sublist
    cases he : l.find? (pred x) with
    | none => exact nil_sublist _
    | some e => exact singleton_sublist.mpr (mem_of_find?_eq_some he)
  · intro H h a b _
    refine (a.ite Option.isSome a ((test Cursor.e h b).choose b emptyP)).eq ?_
    intro y
    rw [flat_nonempty sp,List.find?_append]
    cases he : y.l.find? (pred y.x) <;> cases ht : pred y.x y.e <;> simp [ht]

end Rainbow.Machine

namespace Rainbow.Machine
open Polynomial Function
variable {X Y : Type} {G : Ctx X} {H : Ctx Y} {π : Y → X} {f g : X → Word}

open List

theorem Ext.trans {Z : Type} {I : Ctx Z} {ρ : Z → Y} (e : Ext G H π) (d : Ext H I ρ) :
    Ext G I (fun z => π (ρ z)) :=
  ⟨fun z => (d.size z).trans (e.size _),e.depth.trans d.depth,
    fun z s h => e.ok _ _ (d.ok z s h)⟩

theorem cancel_ticks (m n : ℕ) :
    cancelBits (ticks m) (ticks (m+n)) = none :: ticks n := by
  induction m with
  | zero => simp [ticks,cancelBits]
  | succ m ih =>
    rw [Nat.succ_add]
    change cancelBits (none :: ticks m) (none :: ticks (m+n)) = _
    simp [cancelBits,ih]

theorem cancelP (a : P G f) (b : P G g) : P G (fun x => cancelBits (f x) (g x)) := by
  refine wordFold (acc := fun x l => cancelBits l (g x)) a (b.push none)
    (b.small.add (small_const 1)) (fun _ _ _ => cancel_len _ _) ?_
  intro H _ u v
  exact (popIfP u v).eq fun _ => (cancel_step _ _ _).symm

theorem iterP {k m : X → ℕ} {F : X → ℕ → Word}
    (src : P G (fun x => ticks (k x))) (init : P G (fun x => F x 0))
    (sm : Small G m) (bd : ∀ x i, i ≤ k x → (F x i).length ≤ m x)
    (body : ∀ {Y : Type} {H : Ctx Y} {π : Y → X} (i r : Y → ℕ), Ext G H π →
      (∀ y, i y + 1 + r y = k (π y)) → P H (fun y => ticks (i y)) →
      P H (fun y => ticks (r y)) → P H (fun y => F (π y) (i y)) →
      P H (fun y => F (π y) (i y+1))) :
    P G (fun x => F x (k x)) := by
  let L (x : X) := replicate (k x) ()
  have h (x) : (L x).length = k x := length_replicate
  suffices P G (fun x => F x (L x).length) from this.eq fun x => by rw [h]
  refine splitFold (L := L) (acc := fun x l => F x l.length) splitUnit
    (src.eq fun x => by rw [tick_flat,h]) init sm
    (fun x l hl => bd _ _ (hl.length_le.trans_eq (h x))) ?_
  intro H e a _ b
  have hs (y : Cursor L) : y.l.length + 1 + y.r.length = k y.x := by
    have hh := congrArg List.length y.split
    rw [length_append,length_cons,h] at hh
    omega
  have r : P H (fun y => ticks y.r.length) := b.eq fun _ => tick_flat _
  have i : P H (fun y => ticks y.l.length) := by
    refine (cancelP (r.push none) (src.lift e)).tail.eq ?_
    intro y
    have he : k y.x = y.r.length + 1 + y.l.length := by have := hs y; omega
    change (cancelBits (ticks (y.r.length+1)) (ticks (k y.x))).tail = _
    rw [he,cancel_ticks]
    rfl
  exact (body _ _ e hs i r a).eq fun y => by rw [length_append]; rfl

variable {α : Type} {enc : α → Word} {L : X → List α} {k : X → ℕ}
    {seed : X → α → Bool} {rel : X → α → α → Bool}

theorem floodP (sp : Split enc) (src : P G (fun x => (L x).flatMap enc))
    (depth : P G (fun x => ticks (k x))) (s : Check G enc seed)
    (r : ∀ {Y : Type} {H : Ctx Y} {π : Y → X} (p z : Y → α), Ext G H π →
      P H (fun y => enc (p y)) → P H (fun y => enc (z y)) →
      B H (fun y => rel (π y) (p y) (z y))) :
    P G (fun x => (flood (L x) (seed x) (rel x) (k x)).flatMap enc) := by
  refine iterP (F := fun x i => (flood (L x) (seed x) (rel x) i).flatMap enc)
    depth emptyP src.small ?_ ?_
  · intro x i _
    cases i with
    | zero => exact Nat.zero_le _
    | succ i => exact flatBound filter_sublist _
  · intro Y H π i _ e _ _ _ a
    simp only [flood]
    refine filterP sp (src.lift e) ?_
    intro Z I ρ z d hz
    refine (s z (e.trans d) hz).or (anyP sp (a.lift d) ?_)
    intro W J τ p c hp
    exact r p _ ((e.trans d).trans c) hp (hz.lift c)

end Rainbow.Machine

namespace Rainbow.Machine
open Polynomial Function
variable {X Y : Type} {G : Ctx X} {H : Ctx Y} {π : Y → X} {f g : X → Word}

open List

variable {I A : X → Edges} {z p : X → E} {k : X → ℕ}

def ends (l : Edges) := l.flatMap fun e => [e.1,e.2.1]

theorem ends_len (l : Edges) : ((ends l).flatMap field).length ≤ (records l).length := by
  induction l with
  | nil => simp [ends,records]
  | cons e l ih =>
    change (field e.1 ++ (field e.2.1 ++ (ends l).flatMap field)).length ≤
      (record e ++ records l).length
    simp only [record,length_append]
    omega

theorem endsP (a : P G (fun x => records (I x))) :
    P G (fun x => (ends (I x)).flatMap field) := by
  refine splitFold (L := I) (acc := fun _ l => (ends l).flatMap field)
    splitRecord a emptyP a.small
    (fun _ l hl => (ends_len l).trans (flatBound hl.sublist _)) ?_
  intro H _ h b _
  obtain ⟨hu,hv,_⟩ := parts b
  exact (h.app (hu.app hv)).eq fun _ => by simp [ends]

theorem crossP (a : P G (fun x => records (I x))) (b : P G (fun x => record (z x))) :
    B G (fun x => cross (I x) (z x)) := by
  obtain ⟨hu,hv,_⟩ := parts b
  let V (x : X) := (z x).1 :: ends (I x)
  have src : P G (fun x => (V x).flatMap field) := hu.app (endsP a)
  have hr : P G (fun x => (reaches (I x) (z x).1).flatMap field) := by
    unfold reaches
    refine floodP splitField src (countP splitField src) ?_ ?_
    · intro Y H π _ e h
      exact equalP h (hu.lift e)
    · intro Y H π _ _ e hx hy
      refine anyP splitRecord (a.lift e) ?_
      intro Z J ρ _ d h
      obtain ⟨hs,ht,_⟩ := parts h
      exact ((equalP hs (hx.lift d)).and (equalP ht (hy.lift d))).or
        ((equalP hs (hy.lift d)).and (equalP ht (hx.lift d)))
  have h := anyP (pred := fun x v => v == (z x).2.1) splitField hr
    (fun _ e t => equalP t (hv.lift e))
  exact h.neg.eq fun x => by apply Bool.eq_iff_iff.mpr; simp [cross]; grind

theorem dropP (a : P G (fun x => records (I x))) (b : P G (fun x => record (p x))) :
    P G (fun x => records (dropCol (I x) (col (p x)))) := by
  refine filterP (L := I) (pred := fun x e => col e != col (p x)) splitRecord a ?_
  intro Y H π _ d h
  exact (equalP (parts h).2.2 ((parts b).2.2.lift d)).neg

theorem arcP (a : P G (fun x => records (I x))) (b : P G (fun x => record (p x)))
    (c : P G (fun x => record (z x))) : B G (fun x => arc (I x) (p x) (z x)) :=
  crossP (dropP a b) c

theorem layerP (a : P G (fun x => records (A x))) (b : P G (fun x => records (I x)))
    (c : P G (fun x => ticks (k x))) :
    P G (fun x => records (layer (A x) (I x) (k x))) :=
  floodP (L := A) (seed := fun x => cross (I x)) (rel := fun x => arc (I x))
    splitRecord a c (fun _ e h => crossP (b.lift e) h)
      (fun _ _ e u v => arcP (b.lift e) u v)

theorem freshP (a : P G (fun x => records (I x))) (b : P G (fun x => record (z x))) :
    B G (fun x => !((I x).map col).contains (col (z x))) := by
  have h := anyP (L := I) (pred := fun x w => col w == col (z x)) splitRecord a
    (fun _ e u => equalP (parts u).2.2 ((parts b).2.2.lift e))
  exact h.neg.eq fun x => by apply Bool.eq_iff_iff.mpr; simp

end Rainbow.Machine

namespace Rainbow.Machine
open Polynomial Function
variable {X Y : Type} {G : Ctx X} {H : Ctx Y} {π : Y → X} {f g : X → Word}

open List
inductive PathState where
  | done (J : Edges)
  | live (z : E) (J : Edges)

namespace PathState

def payload : PathState → Edges
  | done J => J
  | live z J => z :: J

def active : PathState → Bool
  | done _ => false
  | live _ _ => true

def pack (s : PathState) : Word := some s.active :: records s.payload

def advance (A I : Edges) (d : ℕ) : PathState → PathState
  | done J => done J
  | live z J =>
    match (layer A I (d+1)).find? (fun p => arc I p z) with
    | none => done J
    | some p => live p (z :: dropCol J (col p))

def finish (A I : Edges) (d : ℕ) : PathState → Edges
  | done J => J
  | live z J => back A I d z J

theorem finish_step (A I : Edges) (d : ℕ) (s : PathState) :
    finish A I d (advance A I d s) = finish A I (d+1) s := by
  cases s with
  | done => rfl
  | live z J =>
    rw [advance,finish,back]
    cases (layer A I (d+1)).find? (fun p => arc I p z) <;> rfl

theorem record_bound {A : Edges} {p : E} (h : p ∈ A) :
    (record p).length ≤ (records A).length := by
  have hh := flatBound (singleton_sublist.mpr h) record
  simpa [records] using hh

theorem advance_len (A I : Edges) (d : ℕ) (s : PathState) :
    (advance A I d s).pack.length ≤ s.pack.length + (records A).length := by
  cases s with
  | done => exact Nat.le_add_right _ _
  | live z J =>
    rw [advance]
    split
    · simp [pack,payload,records]
      omega
    · rename_i p hp
      have hm : p ∈ A := (layer_mem.mp (mem_of_find?_eq_some hp)).1
      have hl := record_bound hm
      have hd : (records (dropCol J (col p))).length ≤ (records J).length :=
        flatBound filter_sublist record
      change (some true :: (record p ++ (record z ++ records (dropCol J (col p))))).length ≤
        (some true :: (record z ++ records J)).length + _
      simp only [length_cons,length_append]
      omega

def walk (A I : Edges) (k : ℕ) (z : E) : ℕ → PathState
  | 0 => live z I
  | i+1 => advance A I (k-(i+1)) (walk A I k z i)

theorem walk_len (A I : Edges) (k : ℕ) (z : E) (i : ℕ) :
    (walk A I k z i).pack.length ≤
      (record z).length + (records I).length + 1 + i * (records A).length := by
  induction i with
  | zero => simp [walk,pack,payload,records]
  | succ i ih =>
    rw [walk,Nat.succ_mul,← Nat.add_assoc]
    exact (advance_len _ _ _ _).trans (Nat.add_le_add_right ih _)

theorem walk_correct (A I : Edges) (k : ℕ) (z : E) :
    (walk A I k z k).payload = back A I k z I := by
  have aux (i : ℕ) (hi : i ≤ k) :
      finish A I (k-i) (walk A I k z i) = back A I k z I := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [walk,finish_step,show k-(i+1)+1 = k-i by omega]
      exact ih (by omega)
  have h := aux k le_rfl
  rw [Nat.sub_self] at h
  generalize walk A I k z k = w at h ⊢
  cases w <;> exact h

variable {A I J : X → Edges} {d : X → ℕ} {z : X → E} {s : X → PathState}

theorem liveP (a : P G (fun x => records (A x))) (b : P G (fun x => records (I x)))
    (t : P G (fun x => ticks (d x))) (c : P G (fun x => record (z x)))
    (j : P G (fun x => records (J x))) :
    P G (fun x => (advance (A x) (I x) (d x) (live (z x) (J x))).pack) := by
  have h := layerP (k := fun x => d x + 1) a b (t.push none)
  have w := findP (L := fun x => layer (A x) (I x) (d x+1))
    (pred := fun x p => arc (I x) p (z x)) splitRecord h
    (fun _ e v => arcP (b.lift e) v (c.lift e))
  apply optionP splitRecord w
  · intro Y H π p e hp u
    refine ((u.app ((c.lift e).app (dropP (j.lift e) u))).push (some true)).eq ?_
    intro y
    rw [advance,hp]
    rfl
  · intro Y H π e hp
    refine ((j.lift e).push (some false)).eq ?_
    intro y
    rw [advance,hp]
    rfl

theorem advanceP (a : P G (fun x => records (A x))) (b : P G (fun x => records (I x)))
    (t : P G (fun x => ticks (d x))) (c : P G (fun x => (s x).pack)) :
    P G (fun x => (advance (A x) (I x) (d x) (s x)).pack) := by
  have test : B G (fun x => (s x).active) :=
    (c.test (· == some (some true))).eq fun x => by cases s x <;> rfl
  apply branchP test
  · intro Y H π e he
    have h (y) : ∃ z J, s (π y) = live z J := by
      have hy := he y
      cases hs : s (π y) with
      | done => simp [hs,active] at hy
      | live z J => exact ⟨z,J,rfl⟩
    choose z J hz using h
    have src : P H (fun y => record (z y) ++ records (J y)) :=
      (c.lift e).tail.eq fun y => by rw [hz]; rfl
    obtain ⟨u,v⟩ := splitRecord.2 src
    exact (liveP (a.lift e) (b.lift e) (t.lift e) u v).eq fun y => by rw [hz]
  · intro Y H π e he
    apply (c.lift e).eq
    intro y
    have hy := he y
    cases hs : s (π y) with
    | done => rfl
    | live => simp [hs,active] at hy

theorem backP (a : P G (fun x => records (A x))) (b : P G (fun x => records (I x)))
    (t : P G (fun x => ticks (d x))) (c : P G (fun x => record (z x))) :
    P G (fun x => records (back (A x) (I x) (d x) (z x) (I x))) := by
  have sd : Small G d := t.small.mono fun x => (ticks_len _).ge
  have h : P G (fun x => (walk (A x) (I x) (d x) (z x) (d x)).pack) := by
    refine iterP (F := fun x i => (walk (A x) (I x) (d x) (z x) i).pack)
      t ((c.app b).push (some true))
      (((c.small.add b.small).add (small_const 1)).add (sd.mul a.small)) ?_ ?_
    · intro x i hi
      exact (walk_len _ _ _ _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)
    · intro Y H π i r e he _ hr u
      refine (advanceP (a.lift e) (b.lift e) hr u).eq ?_
      intro y
      rw [walk,show d (π y) - (i y + 1) = r y by have := he y; omega]
  exact h.tail.eq fun x => congrArg records (walk_correct _ _ _ _)

end PathState

end Rainbow.Machine

namespace Rainbow.Machine
open Polynomial Function
variable {X Y : Type} {G : Ctx X} {H : Ctx Y} {π : Y → X} {f g : X → Word}

open List PathState

def packResult : Option Edges → Word
  | none => []
  | some l => none :: records l

variable {A I : X → Edges} {k : X → ℕ}

def attempt (A I : Edges) (d : ℕ) :=
  ((layer A I (d+1)).find? fun z => !(I.map col).contains (col z)).map
    fun z => back A I d z I

theorem attemptP (a : P G (fun x => records (A x))) (b : P G (fun x => records (I x)))
    (t : P G (fun x => ticks (k x))) :
    P G (fun x => packResult (attempt (A x) (I x) (k x))) := by
  have h := layerP (k := fun x => k x + 1) a b (t.push none)
  have w := findP (L := fun x => layer (A x) (I x) (k x+1))
    (pred := fun x z => !((I x).map col).contains (col z)) splitRecord h
      (fun _ e v => freshP (b.lift e) v)
  apply optionP splitRecord w
  · intro Y H π p e hp u
    refine ((backP (a.lift e) (b.lift e) (t.lift e) u).push none).eq ?_
    intro y
    rw [attempt,hp]
    rfl
  · intro Y H π e hp
    refine emptyP.eq ?_
    intro y
    rw [attempt,hp]
    rfl

theorem search_len {A I : Edges} (h : Good A I) (k : ℕ) :
    (packResult (search A I k)).length ≤ (records A).length + 1 := by
  have ht := search_spec h k
  cases hs : search A I k with
  | none => exact Nat.zero_le _
  | some J =>
    rw [hs] at ht
    have hg : Good A J ∧ I.length < J.length := ht
    exact Nat.add_le_add_right (selection_length hg.1) _

theorem search_step (A I : Edges) (k : ℕ) :
    (if (packResult (search A I k)).head?.isSome then packResult (search A I k)
    else packResult (attempt A I k)) = packResult (search A I (k+1)) := by
  rw [search]
  cases search A I k <;> rfl

theorem searchP (a : P G (fun x => records (A x))) (b : P G (fun x => records (I x)))
    (hg : ∀ x, Good (A x) (I x)) (t : P G (fun x => ticks (k x))) :
    P G (fun x => packResult (search (A x) (I x) (k x))) := by
  refine iterP (F := fun x i => packResult (search (A x) (I x) i)) t emptyP
    (a.small.add (small_const 1)) (fun x i _ => search_len (hg x) i) ?_
  intro Y H π i r e _ u _ v
  exact (v.ite Option.isSome v (attemptP (a.lift e) (b.lift e) u)).eq
    fun _ => search_step _ _ _

theorem grow_step (A : Edges) (k : ℕ) :
    (if (packResult (search A (grow A k) A.length)).head?.isSome then
      (packResult (search A (grow A k) A.length)).tail else records (grow A k)) =
      records (grow A (k+1)) := by
  rw [grow]
  cases search A (grow A k) A.length <;> rfl

theorem growP (a : P G (fun x => records (A x))) :
    P G (fun x => records (grow (A x) (A x).length)) := by
  have t := countP (L := A) splitRecord a
  refine iterP (F := fun x i => records (grow (A x) i)) t emptyP
    a.small (fun x i _ => selection_length (grow_spec _ _).1) ?_
  intro Y H π i r e _ _ _ v
  have q := searchP (a.lift e) v (fun y => (grow_spec _ _).1) (t.lift e)
  exact (q.ite Option.isSome q.tail v).eq fun _ => grow_step _ _

end Rainbow.Machine

namespace Rainbow.Machine
open Polynomial Function
variable {X Y : Type} {G : Ctx X} {H : Ctx Y} {π : Y → X} {f g : X → Word}

open Computability List

def carryBit (s : Sym) := s == some true

def increment (w : Word) : Word :=
  replicate (w.takeWhile carryBit).length (some false) ++
    some true :: (w.dropWhile carryBit).tail

theorem inc_one (w : Word) :
    increment (some true :: w) = some false :: increment w := by
  simp [increment,carryBit,replicate_succ]

theorem inc_zero (w : Word) :
    increment (some false :: w) = some true :: w := by
  simp [increment,carryBit]

theorem inc_pos (p : PosNum) :
    increment ((encodePosNum p).map some) = (encodePosNum p.succ).map some := by
  induction p with
  | one => rfl
  | bit0 p => exact inc_zero _
  | bit1 p ih =>
    change increment (some true :: (encodePosNum p).map some) =
      some false :: (encodePosNum p.succ).map some
    rw [inc_one,ih]

theorem inc_nat (n : ℕ) :
    increment ((encodeNat n).map some) = (encodeNat (n+1)).map some := by
  unfold encodeNat
  rw [Nat.cast_succ,Num.add_one]
  cases (n : Num) with
  | zero => rfl
  | pos p => exact inc_pos p

theorem inc_len (w : Word) : (increment w).length ≤ w.length + 1 := by
  have h := congrArg List.length (show w.takeWhile carryBit ++ w.dropWhile carryBit = w from takeWhile_append_dropWhile)
  rw [length_append] at h
  simp only [increment,length_append,length_replicate,length_cons,length_tail]
  omega

theorem bits_len (n : ℕ) : ((encodeNat n).map some).length ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [← inc_nat]
    exact (inc_len _).trans (Nat.succ_le_succ ih)

theorem padP (h : P G f) :
    P G (fun x => replicate (f x).length (some false)) := by
  refine wordFold (acc := fun _ w => replicate w.length (some false)) h emptyP
    h.small ?_ ?_
  · intro x l hl
    rw [length_replicate]
    exact hl.length_le
  · intro H _ a _
    exact (a.push (some false)).eq fun y => by rw [length_append]; rfl

theorem incP (h : P G f) : P G (fun x => increment (f x)) :=
  (padP (h.takeBits carryBit)).app ((h.dropBits carryBit).tail.push (some true))

theorem binaryP {k : X → ℕ} (h : P G (fun x => ticks (k x))) :
    P G (fun x => (encodeNat (k x)).map some) := by
  refine iterP (F := fun _ i => (encodeNat i).map some) h emptyP h.small ?_ ?_
  · intro x i hi
    rw [ticks_len]
    exact (bits_len i).trans hi
  · intro Y H π i r e _ _ _ a
    exact (incP a).eq fun _ => inc_nat _

theorem sizeP {I : X → Edges} (a : P G (fun x => records (I x))) :
    P G (fun x => field ((I x).length + 1)) :=
  (binaryP (k := fun x => (I x).length + 1)
    ((countP (L := I) splitRecord a).push none)).app (emptyP.push none)

end Rainbow.Machine

namespace Rainbow.Machine
open Polynomial Function
variable {X Y : Type} {G : Ctx X} {H : Ctx Y} {π : Y → X} {f g : X → Word}

def width : Code → ℕ
  | .push i _ => i
  | .pop i => i
  | .seq c r => max (width c) (width r)
  | .cond i _ c r => max i (max (width c) (width r))
  | .loop i _ c => max i (width c)

def clip (n i : ℕ) : Fin (n+1) := ⟨min i n,Nat.lt_succ_of_le (min_le_right _ _)⟩

def limit (n : ℕ) : Code → Cmd (Fin (n+1))
  | .push i a => .push (clip n i) a
  | .pop i => .pop (clip n i)
  | .seq c r => .seq (limit n c) (limit n r)
  | .cond i p c r => .cond (clip n i) p (limit n c) (limit n r)
  | .loop i p c => .loop (clip n i) p (limit n c)

def cut (n : ℕ) (s : Mem) : Store (Fin (n+1)) := fun j => s j.val

variable {i n : ℕ}

theorem cut_get (hi : i ≤ n) (s : Mem) : cut n s (clip n i) = s i := by
  simp [cut,clip,min_eq_left hi]

theorem clip_iff (hi : i ≤ n) (j : Fin (n+1)) : j = clip n i ↔ j.val = i := by
  rw [Fin.ext_iff]
  simp [clip,min_eq_left hi]

theorem cut_put (hi : i ≤ n) (s : Mem) (w : Word) :
    cut n (update s i w) = update (cut n s) (clip n i) w := by
  funext j
  by_cases he : j.val = i
  · rw [(clip_iff hi j).mpr he,update_self,cut_get hi,update_self]
  · rw [update_of_ne (mt (clip_iff hi j).mp he)]
    exact update_of_ne he _ _

theorem cut_single (hi : i ≤ n) (w : Word) :
    cut n (single i w) = single (clip n i) w := by
  funext j
  simp [cut,single,clip_iff hi]

theorem run_limit {c : Code} {s t : Mem} {m : ℕ} (h : Runs c s t m) (hn : width c ≤ n) :
    Runs (limit n c) (cut n s) (cut n t) m := by
  induction h with
  | push i a s =>
    change i ≤ n at hn
    rw [limit,cut_put hn,← cut_get hn s]
    exact Runs.push _ _ _
  | pop i s =>
    change i ≤ n at hn
    rw [limit,cut_put hn,← cut_get hn s]
    exact Runs.pop _ _
  | seq _ _ hc hr =>
    rw [width,max_le_iff] at hn
    rw [limit]
    exact Runs.seq (hc hn.1) (hr hn.2)
  | yes hp _ hc =>
    rw [width,max_le_iff,max_le_iff] at hn
    rw [limit]
    exact Runs.yes (by rw [cut_get hn.1]; exact hp) (hc hn.2.1)
  | no hp _ hr =>
    rw [width,max_le_iff,max_le_iff] at hn
    rw [limit]
    exact Runs.no (by rw [cut_get hn.1]; exact hp) (hr hn.2.2)
  | stop hp =>
    rw [width,max_le_iff] at hn
    rw [limit]
    exact Runs.stop (by rw [cut_get hn.1]; exact hp)
  | more hp _ _ hc hr =>
    have h := hr hn
    rw [width,max_le_iff] at hn
    rw [limit] at h ⊢
    exact Runs.more (by rw [cut_get hn.1]; exact hp) (hc hn.2) h
  | weaken _ hl hc => exact (hc hn).weaken hl

end Rainbow.Machine

namespace Rainbow.Machine
open Polynomial Function
variable {X Y : Type} {G : Ctx X} {H : Ctx Y} {π : Y → X} {f g : X → Word}

open OMA.S_mo_130469

def inputCtx : Ctx GraphInput where
  size g := (encodeInput g).length
  depth := 1
  ok g s := s 0 = encodeInput g
  stable := by
    intro x s i h hi w
    rw [put,update_of_ne (show 0 ≠ i by omega)]
    exact h
  live := by
    intro x
    refine ⟨single 0 (encodeInput x),by simp [single],?_⟩
    intro i hi
    simp [single,show i ≠ 0 by omega]

theorem inputP : P inputCtx encodeInput :=
  loadP 0 (show 0 < 1 by decide) (fun _ _ h => h)
    ⟨Polynomial.X, fun g => by rw [eval_X]; exact le_rfl⟩

theorem solveP : P inputCtx (fun g => encodeOutput (solve g)) := by
  have h := inputP.eq (g := fun g => field g.1 ++ records g.2) in_eq
  obtain ⟨n,a⟩ := splitField.2 h
  have b := growP a
  have test := equalP (sizeP b) n
  refine (test.choose (b.push (some true)) (emptyP.push (some false))).eq ?_
  intro g
  unfold solve
  simp only [beq_iff_eq]
  split
  · exact (success_eq _).symm
  · rfl

theorem clean (w v : Word) :
    update (put (single 0 w) 1 v) 0 [] = (single 1 v : Mem) := by
  funext i
  by_cases h : i = 0
  · simp [h,single]
  by_cases k : i = 1
  · simp [k,put,single]
  simp [h,k,put,single]

theorem main_runs :
    ∃ (c : Code) (p : Polynomial ℕ), ∀ g,
      Runs c (single 0 (encodeInput g)) (single 1 (encodeOutput (solve g)))
        (p.eval (encodeInput g).length) := by
  obtain ⟨p,c,hc⟩ := solveP 1 le_rfl
  refine ⟨.seq c (clear 0),p+(2*Polynomial.X+1)+1,fun g => ?_⟩
  have hf : Fresh (single 0 (encodeInput g)) 1 := by
    intro i hi
    simp [single,show i ≠ 0 by omega]
  have t := Runs.seq (hc g _ (by change single (0 : ℕ) _ 0 = _; simp [single]) hf)
    (run_clear _ 0)
  rw [clean,show put (single 0 (encodeInput g)) 1 (encodeOutput (solve g)) 0 =
      encodeInput g by simp [put,single]] at t
  simp only [eval_add,eval_mul,eval_X,eval_one,eval_ofNat]
  exact t

end Rainbow.Machine

open Rainbow.Machine OMA.S_mo_130469 in
theorem OMA.solution : type_of% @OMA.S_mo_130469.main := by
  obtain ⟨c,p,hc⟩ := main_runs
  let n := width c + 1
  apply of_program (clip n 0) (clip n 1) (limit n c) p
  intro g
  have h := run_limit (hc g) (show width c ≤ n from Nat.le_succ _)
  rw [cut_single (Nat.zero_le n),cut_single (show 1 ≤ n by unfold n; omega)] at h
  exact h
