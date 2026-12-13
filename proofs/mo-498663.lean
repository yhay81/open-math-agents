import OMAStatements.S_mo_498663

theorem OMA.solution : type_of% @OMA.S_mo_498663.main := by
  intro E _
  have hcomm : ∀ (z₁ z₂ : E), z₁ ∈ Subgroup.center E → z₂ ∈ Subgroup.center E →
      ∀ (e₁ e₂ : E),
        (z₁ * e₁) * (z₂ * e₂) * (z₁ * e₁)⁻¹ * (z₂ * e₂)⁻¹ =
          e₁ * e₂ * e₁⁻¹ * e₂⁻¹ := by
    intro z₁ z₂ hz₁ hz₂ e₁ e₂
    have c₁ : ∀ x : E, x * z₁ = z₁ * x := (Subgroup.mem_center_iff.mp hz₁)
    have c₂ : ∀ x : E, x * z₂ = z₂ * x := (Subgroup.mem_center_iff.mp hz₂)
    have c₁' : ∀ x : E, x * z₁⁻¹ = z₁⁻¹ * x :=
      (Subgroup.mem_center_iff.mp ((Subgroup.center E).inv_mem hz₁))
    have c₂' : ∀ x : E, x * z₂⁻¹ = z₂⁻¹ * x :=
      (Subgroup.mem_center_iff.mp ((Subgroup.center E).inv_mem hz₂))
    rw [mul_inv_rev, mul_inv_rev]
    calc (z₁ * e₁) * (z₂ * e₂) * (e₁⁻¹ * z₁⁻¹) * (e₂⁻¹ * z₂⁻¹)
        = z₁ * (e₁ * z₂) * e₂ * e₁⁻¹ * z₁⁻¹ * e₂⁻¹ * z₂⁻¹ := by simp only [mul_assoc]
      _ = z₁ * (z₂ * e₁) * e₂ * e₁⁻¹ * z₁⁻¹ * e₂⁻¹ * z₂⁻¹ := by rw [c₂ e₁]
      _ = z₁ * z₂ * (e₁ * e₂ * e₁⁻¹) * z₁⁻¹ * e₂⁻¹ * z₂⁻¹ := by simp only [mul_assoc]
      _ = z₁ * z₂ * (z₁⁻¹ * (e₁ * e₂ * e₁⁻¹)) * e₂⁻¹ * z₂⁻¹ := by
            rw [mul_assoc (z₁ * z₂), c₁' (e₁ * e₂ * e₁⁻¹)]
      _ = (z₁ * (z₂ * z₁⁻¹)) * (e₁ * e₂ * e₁⁻¹ * e₂⁻¹) * z₂⁻¹ := by simp only [mul_assoc]
      _ = (z₁ * (z₁⁻¹ * z₂)) * (e₁ * e₂ * e₁⁻¹ * e₂⁻¹) * z₂⁻¹ := by rw [c₁' z₂]
      _ = z₂ * ((e₁ * e₂ * e₁⁻¹ * e₂⁻¹) * z₂⁻¹) := by
            rw [← mul_assoc z₁, mul_inv_cancel, one_mul, mul_assoc]
      _ = z₂ * (z₂⁻¹ * (e₁ * e₂ * e₁⁻¹ * e₂⁻¹)) := by rw [c₂']
      _ = e₁ * e₂ * e₁⁻¹ * e₂⁻¹ := by rw [← mul_assoc, mul_inv_cancel, one_mul]
  refine ⟨hcomm, ?_⟩
  refine ⟨Quotient.lift₂ (fun e₁ e₂ : E => e₁ * e₂ * e₁⁻¹ * e₂⁻¹) ?_, fun _ _ => rfl⟩
  intro a₁ a₂ b₁ b₂ h₁ h₂
  have hz₁ : a₁⁻¹ * b₁ ∈ Subgroup.center E := (QuotientGroup.leftRel_apply).mp h₁
  have hz₂ : a₂⁻¹ * b₂ ∈ Subgroup.center E := (QuotientGroup.leftRel_apply).mp h₂
  have hb₁ : b₁ = (a₁⁻¹ * b₁) * a₁ := by
    rw [← (Subgroup.mem_center_iff.mp hz₁) a₁, ← mul_assoc, mul_inv_cancel, one_mul]
  have hb₂ : b₂ = (a₂⁻¹ * b₂) * a₂ := by
    rw [← (Subgroup.mem_center_iff.mp hz₂) a₂, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [hb₁, hb₂]
  exact (hcomm _ _ hz₁ hz₂ a₁ a₂).symm
