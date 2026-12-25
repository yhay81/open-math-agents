import OMAStatements.S_mo_323692

theorem OMA.solution : type_of% @OMA.S_mo_323692.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro V _ _ ω α J hω hα t ht v hv
    refine ⟨J v, ?_⟩
    have h1 := hω v hv
    have h2 := hα v hv
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    have hpos : 0 < (1 - t) * ω v (J v) + t * α v (J v) := by
      rcases eq_or_lt_of_le ht.1 with rfl | htp
      · linarith
      · have : 0 ≤ (1 - t) * ω v (J v) := mul_nonneg (by linarith [ht.2]) h1.le
        have : 0 < t * α v (J v) := mul_pos htp h2
        linarith
    exact hpos.ne'
  · decide
  · intro f g h1 h2
    ext ⟨a, b⟩
    have hde : (a, b) = a • (1, 0) + b • (0, 1) := by ext <;> simp
    rw [hde, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul, h1, h2]
  · intro f lam hlam h1 h2
    have hsub : f (1, -1) = f (1, 0) - f (0, 1) := by
      have : ((1 : ℤ), (-1 : ℤ)) = (1, 0) - (0, 1) := by decide
      rw [this, map_sub]
    rw [hsub, h1, h2]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hfac : Real.pi - Real.pi * lam ^ 2 = Real.pi * (1 - lam ^ 2) := by ring
    rw [hfac, mul_pos_iff_of_pos_left hpi]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  · let a : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v =>
          { toFun := fun w => v 0 * w 1 - v 1 * w 0 + v 2 * w 3 - v 3 * w 2
            map_add' := fun w₁ w₂ => by simp; ring
            map_smul' := fun c w => by simp; ring }
        map_add' := fun v₁ v₂ => by ext w; simp; ring
        map_smul' := fun c v => by ext w; simp; ring }
    refine ⟨a, -a, ?_, ?_, ?_, ?_⟩
    · intro v; change v 0 * v 1 - v 1 * v 0 + v 2 * v 3 - v 3 * v 2 = 0; ring
    · intro v hv
      by_cases h0 : v 0 ≠ 0
      · exact ⟨![0, 1, 0, 0], by change v 0 * 1 - v 1 * 0 + v 2 * 0 - v 3 * 0 ≠ 0; simpa using h0⟩
      by_cases h1 : v 1 ≠ 0
      · exact ⟨![1, 0, 0, 0], by change v 0 * 0 - v 1 * 1 + v 2 * 0 - v 3 * 0 ≠ 0; simpa using h1⟩
      by_cases h2 : v 2 ≠ 0
      · exact ⟨![0, 0, 0, 1], by change v 0 * 0 - v 1 * 0 + v 2 * 1 - v 3 * 0 ≠ 0; simpa using h2⟩
      by_cases h3 : v 3 ≠ 0
      · exact ⟨![0, 0, 1, 0], by change v 0 * 0 - v 1 * 0 + v 2 * 0 - v 3 * 1 ≠ 0; simpa using h3⟩
      exfalso; apply hv; ext i; fin_cases i <;> simp_all
    · intro v hv
      by_cases h0 : v 0 ≠ 0
      · exact ⟨![0, 1, 0, 0], by change -(v 0 * 1 - v 1 * 0 + v 2 * 0 - v 3 * 0) ≠ 0; simpa using h0⟩
      by_cases h1 : v 1 ≠ 0
      · exact ⟨![1, 0, 0, 0], by change -(v 0 * 0 - v 1 * 1 + v 2 * 0 - v 3 * 0) ≠ 0; simpa using h1⟩
      by_cases h2 : v 2 ≠ 0
      · exact ⟨![0, 0, 0, 1], by change -(v 0 * 0 - v 1 * 0 + v 2 * 1 - v 3 * 0) ≠ 0; simpa using h2⟩
      by_cases h3 : v 3 ≠ 0
      · exact ⟨![0, 0, 1, 0], by change -(v 0 * 0 - v 1 * 0 + v 2 * 0 - v 3 * 1) ≠ 0; simpa using h3⟩
      exfalso; apply hv; ext i; fin_cases i <;> simp_all
    · ext v w; simp
