import OMAStatements.S_mo_476688
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_476688.main := by
  intro K V G _ _ _ _ ρ z a hcent hz ha c hc
  refine ⟨(a - 1)⁻¹ • c z, fun g => ?_⟩
  have h1 : c (z * g) = c z + a • c g := by
    rw [hc z g, hz]
  have h2 : c (g * z) = c g + ρ g (c z) := hc g z
  have h3 : (a - 1) • c g = ρ g (c z) - c z := by
    rw [hcent g] at h1
    rw [sub_smul, one_smul]
    have heq : c z + a • c g = c g + ρ g (c z) := h1.symm.trans h2
    calc a • c g - c g = (c z + a • c g) - (c z + c g) := by abel
      _ = (c g + ρ g (c z)) - (c z + c g) := by rw [heq]
      _ = ρ g (c z) - c z := by abel
  have hne : a - 1 ≠ 0 := sub_ne_zero.mpr ha
  calc c g = (a - 1)⁻¹ • ((a - 1) • c g) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    _ = (a - 1)⁻¹ • (ρ g (c z) - c z) := by rw [h3]
    _ = ρ g ((a - 1)⁻¹ • c z) - (a - 1)⁻¹ • c z := by rw [smul_sub, map_smul]
