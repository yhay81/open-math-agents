import OMAStatements.S_mo_324403

/-!
Proof for MathOverflow 324403: in any nontrivial real normed space, the distance from `x`
with `‖x‖ < 1` to the unit sphere is `1 - ‖x‖`.
Credit: @yhay81
-/

theorem OMA.solution : type_of% @OMA.S_mo_324403.main := by
  intro E _ _ _ x hx
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have hne : (Metric.sphere (0 : E) 1).Nonempty := by
    refine ⟨‖e‖⁻¹ • e, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)
  apply le_antisymm
  · by_cases hx0 : x = 0
    · subst hx0
      obtain ⟨y, hy⟩ := hne
      calc Metric.infDist (0 : E) (Metric.sphere (0 : E) 1)
          ≤ dist (0 : E) y := Metric.infDist_le_dist_of_mem hy
        _ = 1 - ‖(0 : E)‖ := by
            rw [Metric.mem_sphere, dist_zero_right] at hy
            rw [dist_zero_left, hy, norm_zero, sub_zero]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let y : E := ‖x‖⁻¹ • x
      have hy : y ∈ Metric.sphere (0 : E) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ hnx.ne'
      calc Metric.infDist x (Metric.sphere (0 : E) 1)
          ≤ dist x y := Metric.infDist_le_dist_of_mem hy
        _ = 1 - ‖x‖ := by
            rw [dist_eq_norm]
            have hsub : x - y = (1 - ‖x‖⁻¹) • x := by
              rw [sub_smul, one_smul]
            rw [hsub, norm_smul, Real.norm_eq_abs]
            have h1 : 1 ≤ ‖x‖⁻¹ := (one_le_inv₀ hnx).mpr hx.le
            rw [abs_of_nonpos (by linarith)]
            field_simp [hnx.ne']
            ring
  · rw [Metric.le_infDist hne]
    intro y hy
    rw [Metric.mem_sphere, dist_zero_right] at hy
    have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
      simpa using norm_add_le (y - x) x
    rw [hy, ← dist_eq_norm, dist_comm] at htri
    linarith
