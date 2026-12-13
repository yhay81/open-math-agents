import OMAStatements.S_mo_373119

private lemma frame_parseval (n : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] E) (α : E →L[ℝ] ℝ) :
    ∑ i : Fin n, (α (U (EuclideanSpace.single i (1 : ℝ)))) ^ 2 = ‖α‖ ^ 2 := by
  set v : E := (InnerProductSpace.toDual ℝ E).symm α with hv_def
  have hv_norm : ‖v‖ = ‖α‖ := by
    rw [hv_def, LinearIsometryEquiv.norm_map]
  have hv_apply : ∀ w : E, α w = @inner ℝ E _ v w := by
    intro w
    have h1 := LinearIsometryEquiv.apply_symm_apply (InnerProductSpace.toDual ℝ E) α
    have h2 : α w = (InnerProductSpace.toDual ℝ E v) w := by rw [hv_def, h1]
    exact h2
  set u : EuclideanSpace ℝ (Fin n) := U.symm v with hu_def
  have hu_norm : ‖u‖ = ‖α‖ := by
    rw [hu_def, LinearIsometryEquiv.norm_map, hv_norm]
  have hcomp : ∀ i : Fin n, α (U (EuclideanSpace.single i (1 : ℝ))) = u.ofLp i := by
    intro i
    rw [hv_apply, ← U.apply_symm_apply v, U.inner_map_map, ← hu_def]
    rw [EuclideanSpace.inner_single_right]
    simp
  simp_rw [hcomp]
  rw [← hu_norm, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  simp [Real.norm_eq_abs, sq_abs]

theorem OMA.solution : type_of% @OMA.S_mo_373119.main := by
  refine ⟨frame_parseval, ?_⟩
  intro n Ω E _ μ _ _ _ U α
  simp_rw [frame_parseval]
