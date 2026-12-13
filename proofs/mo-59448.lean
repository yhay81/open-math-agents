import OMAStatements.S_mo_59448

theorem OMA.solution : type_of% @OMA.S_mo_59448.main := by
  have hinv : ∀ (H ι : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (D : Submodule ℝ H) (A : D →ₗ[ℝ] H) (T : H →ₗ[ℝ] H)
      (hTD : ∀ x : H, T x ∈ D),
      Function.Injective T →
      (∀ x : H, A ⟨T x, hTD x⟩ = x) →
      ∀ (e : ι → H) (μ : ι → ℝ),
        Orthonormal ℝ e →
        (∀ i : ι, T (e i) = μ i • e i) →
        ∀ i : ι, μ i ≠ 0 ∧ ∃ (hi : e i ∈ D), A ⟨e i, hi⟩ = (μ i)⁻¹ • e i := by
    intro H ι _ _ D A T hTD hTinj hAT e μ horth heig i
    have hei_ne : e i ≠ 0 := horth.ne_zero i
    have hμ_ne : μ i ≠ 0 := by
      intro h0
      have hT0 : T (e i) = T 0 := by
        rw [heig i, h0, zero_smul, map_zero]
      exact hei_ne (hTinj hT0)
    have hmem : e i ∈ D := by
      have heq : e i = (μ i)⁻¹ • T (e i) := by
        rw [heig i, inv_smul_smul₀ hμ_ne]
      rw [heq]
      exact D.smul_mem (μ i)⁻¹ (hTD (e i))
    refine ⟨hμ_ne, hmem, ?_⟩
    have hsub : (⟨e i, hmem⟩ : D) = (μ i)⁻¹ • ⟨T (e i), hTD (e i)⟩ := by
      apply Subtype.ext
      change e i = (μ i)⁻¹ • T (e i)
      rw [heig i, inv_smul_smul₀ hμ_ne]
    rw [hsub, map_smul, hAT (e i)]
  refine ⟨hinv, ?_⟩
  intro E _ _ _ n D A T hTD hn hTsymm hTinj hAT
  let b := hTsymm.eigenvectorBasis hn
  let μ := hTsymm.eigenvalues hn
  refine ⟨b, fun i => (μ i)⁻¹, ?_⟩
  intro i
  have heig : ∀ j : Fin n, T (b j) = μ j • b j := fun j =>
    hTsymm.apply_eigenvectorBasis hn j
  exact (hinv E (Fin n) D A T hTD hTinj hAT b μ b.orthonormal heig i).2
