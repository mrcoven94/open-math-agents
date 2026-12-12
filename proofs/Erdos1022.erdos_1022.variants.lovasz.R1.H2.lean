import OMAReductions.R_Erdos1022_erdos_1022_variants_lovasz_R1

-- Credit: @mrcoven94
/-! The triangle witnesses sharpness of the Lovász bound. -/

theorem OMA.solution : OMA.R_Erdos1022_erdos_1022_variants_lovasz_R1.H2 := by
  intro c hc
  change Erdos1022.SparseImpliesPropertyB 2 c at hc
  by_contra! h1
  let K3 : Finset (Finset ℕ) := {{0, 1}, {1, 2}, {0, 2}}
  let V : Finset ℕ := {0, 1, 2}
  have hsize : ∀ A ∈ K3, 2 ≤ A.card := by decide
  have hsub : ∀ A ∈ K3, A ⊆ V := by decide
  have hbound : ∀ S ∈ V.powerset, (K3.hypergraphInduce S).card ≤ S.card := by decide
  have hsparse : ∀ X : Finset ℕ, X.Nonempty →
      ((K3.hypergraphInduce X).card : ℝ) < c * X.card := by
    intro X hX
    have hind : K3.hypergraphInduce X = K3.hypergraphInduce (X ∩ V) := by
      apply Finset.filter_congr
      intro A hA
      simp [Finset.subset_inter_iff, hsub A hA]
    have hcard : (K3.hypergraphInduce X).card ≤ X.card := by
      rw [hind]
      exact (hbound _ (Finset.mem_powerset.mpr Finset.inter_subset_right)).trans
        (Finset.card_le_card Finset.inter_subset_left)
    have hpos : (0 : ℝ) < X.card := by exact_mod_cast Finset.card_pos.mpr hX
    exact lt_of_le_of_lt (Nat.cast_le.mpr hcard) (lt_mul_of_one_lt_left hpos h1)
  obtain ⟨f, hf⟩ := hc K3 hsize hsparse
  have diff (i j : ℕ) (h : {i, j} ∈ K3) : f i ≠ f j := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hf _ h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    grind
  have h01 := diff 0 1 (by decide)
  have h12 := diff 1 2 (by decide)
  have h02 := diff 0 2 (by decide)
  omega
