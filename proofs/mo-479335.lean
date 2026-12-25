import OMAStatements.S_mo_479335
import Mathlib

open OMA.S_mo_479335

theorem OMA.solution : type_of% @OMA.S_mo_479335.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G k V _ _ _ _ α ρ ⟨h1l, h1r, hcoc⟩ hρ1 hρm g
    have hαeq : α g g⁻¹ = α g⁻¹ g := by
      have h := hcoc g g⁻¹ g
      simp only [mul_inv_cancel, inv_mul_cancel, h1l, h1r, mul_one] at h
      exact h
    refine ⟨hαeq, ?_, ?_⟩
    · apply LinearMap.ext; intro v
      change (ρ g) (((α g g⁻¹)⁻¹ : kˣ) • ρ g⁻¹ v) = v
      rw [Units.smul_def, map_smul]
      have hcomp := congrArg (fun f : V →ₗ[k] V => f v) (hρm g g⁻¹)
      simp only [LinearMap.comp_apply, mul_inv_cancel, hρ1, LinearMap.id_apply,
        LinearMap.smul_apply] at hcomp
      rw [hcomp, ← mul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    · apply LinearMap.ext; intro v
      change ((α g g⁻¹)⁻¹ : kˣ) • (ρ g⁻¹ (ρ g v)) = v
      have hcomp := congrArg (fun f : V →ₗ[k] V => f v) (hρm g⁻¹ g)
      simp only [LinearMap.comp_apply, inv_mul_cancel, hρ1, LinearMap.id_apply,
        LinearMap.smul_apply] at hcomp
      rw [hcomp, hαeq, Units.smul_def, ← mul_smul, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, one_smul]
  · intro G k V _ _ _ _ α c ρ ⟨h1l, h1r, hcoc⟩ hc1 hρ1 hρm
    dsimp only
    refine ⟨⟨fun g => by simp [hc1, h1l], fun g => by simp [hc1, h1r], fun g h l => ?_⟩, ?_, ?_⟩
    · apply Units.ext
      have hc := congrArg Units.val (hcoc g h l)
      have h1 : (((c (g * h))⁻¹ : kˣ) : k) * (c (g * h) : k) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have h2 : (((c (h * l))⁻¹ : kˣ) : k) * (c (h * l) : k) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      simp only [Units.val_mul, mul_assoc] at hc ⊢
      calc (c g : k) * (c h * (((c (g * h))⁻¹ : kˣ) * (α g h *
              (c (g * h) * (c l * (((c (g * (h * l)))⁻¹ : kˣ) * α (g * h) l))))))
          = (c g : k) * c h * c l * ((c (g * (h * l)))⁻¹ : kˣ) *
              ((((c (g * h))⁻¹ : kˣ) : k) * c (g * h)) * ((α g h : k) * α (g * h) l) := by ring
        _ = (c g : k) * c h * c l * ((c (g * (h * l)))⁻¹ : kˣ) * ((α h l : k) * α g (h * l)) := by
            rw [h1, hc]; ring
        _ = (c g : k) * c h * c l * ((c (g * (h * l)))⁻¹ : kˣ) *
              ((((c (h * l))⁻¹ : kˣ) : k) * c (h * l)) * ((α h l : k) * α g (h * l)) := by
            rw [h2]; ring
        _ = _ := by ring
    · simp [hc1, hρ1]
    · intro g h
      apply LinearMap.ext; intro v
      change (c g : k) • ρ g ((c h : k) • ρ h v) =
        (((c g * c h * (c (g * h))⁻¹ * α g h : kˣ) : k)) • (((c (g * h) : kˣ) : k) • ρ (g * h) v)
      have hcomp := congrArg (fun f : V →ₗ[k] V => f v) (hρm g h)
      simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcomp
      rw [map_smul, hcomp, ← mul_smul, ← mul_smul, ← mul_smul]
      congr 1
      have hval : ((c g * c h * (c (g * h))⁻¹ * α g h : kˣ) : k) * (c (g * h) : k) =
          (c g : k) * (c h : k) * (α g h : k) := by
        rw [← Units.val_mul]
        have heq : c g * c h * (c (g * h))⁻¹ * α g h * c (g * h) = c g * c h * α g h := by
          calc c g * c h * (c (g * h))⁻¹ * α g h * c (g * h)
              = c g * c h * α g h * ((c (g * h))⁻¹ * c (g * h)) := by
                simp only [mul_assoc, mul_comm (α g h)]
            _ = c g * c h * α g h := by rw [inv_mul_cancel, mul_one]
        rw [heq]; simp [Units.val_mul]
      rw [hval]
  · intro G k V W _ _ _ _ _ _ _ _ _ _ f hfeq v hv g
    rw [← hfeq g v, hv g]
