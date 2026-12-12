import OMAReductions.R_arxiv_1911_02672_R2

-- Credit: @mrcoven94
-- Greedy list coloring for non-isolated graphs on at most three vertices.

open OMA.S_arxiv_1911_02672

theorem OMA.solution : OMA.R_arxiv_1911_02672_R2.H1 := by
  classical
  intro V _ G _ L hV hpos hL
  have room (v : V) : G.degree v + 1 ≤ (L v).card := by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset v).card from hpos v)
    have hvw := (G.mem_neighborFinset v w).mp hw
    have hω : 2 ≤ localOmega G v := by
      unfold localOmega
      refine le_csSup ?_ ⟨{v, w}, by simp, ?_, by simp [hvw.ne]⟩
      · refine ⟨Fintype.card V, ?_⟩
        rintro n ⟨s, _, _, rfl⟩
        exact Finset.card_le_univ s
      · simp [hvw]
    have hd := (G.degree_lt_card_verts v).trans_le hV
    have h : G.degree v * 2 < G.degree v + 1 + localOmega G v := by omega
    apply le_trans _ (hL v)
    apply Nat.lt_ceil.mpr
    apply (lt_div_iff₀ (by norm_num : (0 : ℚ) < 2)).mpr
    exact_mod_cast h
  have color (S : Finset V) : ∃ c : V → ℕ, (∀ v ∈ S, c v ∈ L v) ∧
      ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨c, hc, proper⟩ := ih
      let forbidden := (G.neighborFinset a ∩ s).image c
      have hlt : forbidden.card < (L a).card := by
        refine lt_of_le_of_lt Finset.card_image_le ?_
        exact lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_left) (room a)
      obtain ⟨k, hk⟩ := Finset.sdiff_nonempty_of_card_lt_card hlt
      obtain ⟨hkL, hkf⟩ := Finset.mem_sdiff.mp hk
      have fresh (v) (hv : v ∈ s) (hadj : G.Adj a v) : k ≠ c v := fun he =>
        hkf (Finset.mem_image.mpr ⟨v, Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset a v).mpr hadj, hv⟩, he.symm⟩)
      have keep (v) (hv : v ∈ s) : Function.update c a k v = c v :=
        Function.update_of_ne (by rintro rfl; exact ha hv) _ _
      refine ⟨Function.update c a k, ?_, ?_⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · simpa using hkL
        · rw [keep v hv]
          exact hc v hv
      · intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with rfl | hus <;>
          rcases Finset.mem_insert.mp hv with rfl | hvs
        · exact (huv.ne rfl).elim
        · simpa [keep _ hvs] using fresh _ hvs huv
        · simpa [keep _ hus] using (fresh _ hus huv.symm).symm
        · simpa [keep _ hus, keep _ hvs] using proper _ hus _ hvs huv
  simpa using color Finset.univ
