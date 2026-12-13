import OMAStatements.S_mo_312910

open OMA.S_mo_312910

theorem OMA.solution : type_of% @OMA.S_mo_312910.main := by
  intro n
  let normalize : {v : EuclideanSpace ℝ (Fin (n + 1)) // v ≠ 0} →
      {v : EuclideanSpace ℝ (Fin (n + 1)) // ‖v‖ = 1} :=
    fun v => ⟨‖v.1‖⁻¹ • v.1, by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr v.2)]⟩
  have hnorm_wd : ∀ u v : {v : EuclideanSpace ℝ (Fin (n + 1)) // v ≠ 0},
      (posRaySetoid n).r u v → normalize u = normalize v := by
    rintro u v ⟨r, hr, huv⟩
    apply Subtype.ext
    change ‖u.1‖⁻¹ • u.1 = ‖v.1‖⁻¹ • v.1
    rw [huv, norm_smul, Real.norm_of_nonneg hr.le, mul_inv, smul_smul]
    have hmul : (r⁻¹ * ‖v.1‖⁻¹) * r = ‖v.1‖⁻¹ := by
      rw [mul_comm r⁻¹, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
    rw [hmul]
  have hcont_norm : Continuous normalize := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun v : {v : EuclideanSpace ℝ (Fin (n + 1)) // v ≠ 0} => ‖v.1‖⁻¹) :=
      (continuous_norm.comp continuous_subtype_val).inv₀ fun v => norm_ne_zero_iff.mpr v.2
    exact h1.smul continuous_subtype_val
  let toFun : Quotient (posRaySetoid n) → {v : EuclideanSpace ℝ (Fin (n + 1)) // ‖v‖ = 1} :=
    Quotient.lift normalize hnorm_wd
  let invFun : {v : EuclideanSpace ℝ (Fin (n + 1)) // ‖v‖ = 1} → Quotient (posRaySetoid n) :=
    fun u => Quotient.mk (posRaySetoid n) ⟨u.1, by
      intro h0
      have h1 := u.2
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1⟩
  refine ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := by
      intro q
      refine Quotient.inductionOn q fun v => ?_
      apply Quotient.sound
      exact ⟨‖v.1‖⁻¹, inv_pos.mpr (norm_pos_iff.mpr v.2), rfl⟩
    right_inv := by
      intro u
      apply Subtype.ext
      change ‖u.1‖⁻¹ • u.1 = u.1
      rw [u.2, inv_one, one_smul]
    continuous_toFun := continuous_quot_lift _ hcont_norm
    continuous_invFun :=
      continuous_quotient_mk'.comp (continuous_subtype_val.subtype_mk _)
  }⟩
