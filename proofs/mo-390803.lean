import OMAStatements.S_mo_390803
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_390803.main := by
  intro G _ ori E α β φ H₁ φ₁ φ₂ e
  have hconj : β * H₁ * (β⁻¹ * φ⁻¹ * α) * α⁻¹ = β * H₁ * β⁻¹ * φ⁻¹ := by
    group
  have hz_inv : ∀ u : ℤˣ, u⁻¹ = u := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl <;> rfl
  have hori : ori (β * H₁ * (β⁻¹ * φ⁻¹ * α) * α⁻¹) = ori H₁ * ori φ := by
    rw [hconj, map_mul, map_mul, map_mul, map_inv, map_inv, hz_inv (ori φ)]
    calc ori β * ori H₁ * (ori β)⁻¹ * ori φ
        = ori β * (ori β)⁻¹ * ori H₁ * ori φ := by
            rw [mul_comm (ori β * ori H₁) (ori β)⁻¹, ← mul_assoc,
              mul_comm (ori β)⁻¹ (ori β)]
      _ = ori H₁ * ori φ := by rw [mul_inv_cancel, one_mul]
  refine ⟨hconj, hori, ?_, ?_, ?_, ?_⟩
  · intro hφ
    rw [hori, hφ, mul_one]
  · intro hH hφ
    rw [MonoidHom.mem_ker, hori, hH, hφ, mul_one]
  · rw [QuotientGroup.eq]
  · intro he
    rw [QuotientGroup.eq]
    simpa [mul_assoc] using he
