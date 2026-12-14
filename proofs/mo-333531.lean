import OMAStatements.S_mo_333531

theorem OMA.solution : type_of% @OMA.S_mo_333531.main := by
  refine ⟨?_, ?_⟩
  · intro E _ _ x
    have hderiv : HasFDerivAt (fun y : E => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
      have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
      rwa [show ((2 : ℕ) • innerSL ℝ x) = ((2 : ℝ) • innerSL ℝ x) by
        rw [two_smul, two_smul]] at h
    refine ⟨hderiv, ?_⟩
    constructor
    · intro h
      have hx : ((2 : ℝ) • innerSL ℝ x) x = 0 := by rw [h]; rfl
      simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
        real_inner_self_eq_norm_sq] at hx
      have hnorm : ‖x‖ = 0 := by nlinarith
      exact norm_eq_zero.mp hnorm
    · intro hx
      subst hx
      simp
  · intro M E _ _ _ _ μ μ' p hμ
    have hderiv : HasFDerivAt (fun y : E => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ (μ p)) (μ p) := by
      have h := (hasStrictFDerivAt_norm_sq (μ p)).hasFDerivAt
      rwa [show ((2 : ℕ) • innerSL ℝ (μ p)) = ((2 : ℝ) • innerSL ℝ (μ p)) by
        rw [two_smul, two_smul]] at h
    have hcomp : HasFDerivAt (fun q => ‖μ q‖ ^ 2)
        (((2 : ℝ) • innerSL ℝ (μ p)).comp μ') p :=
      hderiv.comp p hμ
    rw [ContinuousLinearMap.smul_comp] at hcomp
    refine ⟨hcomp, fun h0 => ?_⟩
    rw [hcomp.fderiv, h0]
    simp
