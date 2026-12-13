import OMAStatements.S_mo_283383

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_283383.main := by
  intro H _ _ _ R M hR hM
  have hM' : 0 < 1 / M := by positivity
  refine ⟨fun μ hμ => ?_, ?_⟩
  · have h0 : μ ≠ 0 := by
      intro h
      rw [h, norm_zero] at hμ
      linarith
    exact R.finite_dimensional_eigenspace hR μ h0
  · intro ι e μ he hRe hμ
    classical
    by_contra hfin
    rw [not_finite_iff_infinite] at hfin
    let f : ℕ ↪ ι := Infinite.natEmbedding ι
    have hK : IsCompact (closure (R '' Metric.closedBall 0 1)) :=
      hR.isCompact_closure_image_closedBall 1
    have hmem : ∀ n, R (e (f n)) ∈ closure (R '' Metric.closedBall 0 1) := fun n =>
      subset_closure ⟨e (f n), by simp [he.1 (f n)], rfl⟩
    obtain ⟨a, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
    have hc := hlim.cauchySeq
    rw [Metric.cauchySeq_iff] at hc
    obtain ⟨N, hN⟩ := hc (1 / M) hM'
    have hlt := hN N le_rfl (N + 1) (Nat.le_succ N)
    have hne : f (φ N) ≠ f (φ (N + 1)) := by
      intro h
      have := hφ.injective (f.injective h)
      omega
    have hij := orthonormal_iff_ite.mp he
    have hinner : inner ℂ (e (f (φ N))) (R (e (f (φ N))) - R (e (f (φ (N + 1))))) =
        μ (f (φ N)) := by
      rw [hRe, hRe, inner_sub_right, inner_smul_right, inner_smul_right, hij, hij,
        if_pos rfl, if_neg hne]
      simp
    have hle : ‖μ (f (φ N))‖ ≤ dist (R (e (f (φ N)))) (R (e (f (φ (N + 1))))) := by
      rw [dist_eq_norm, ← hinner]
      calc ‖inner ℂ (e (f (φ N))) (R (e (f (φ N))) - R (e (f (φ (N + 1)))))‖
          ≤ ‖e (f (φ N))‖ * ‖R (e (f (φ N))) - R (e (f (φ (N + 1))))‖ :=
            norm_inner_le_norm _ _
        _ = ‖R (e (f (φ N))) - R (e (f (φ (N + 1))))‖ := by rw [he.1, one_mul]
    have := hμ (f (φ N))
    simp only [Function.comp] at hlt
    linarith
