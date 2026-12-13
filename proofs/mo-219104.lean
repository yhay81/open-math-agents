import OMAStatements.S_mo_219104

open scoped TensorProduct
open OMA.S_mo_219104

theorem OMA.solution : type_of% @OMA.S_mo_219104.main := by
  intro G k V W _ _ _ _ _ _ _ _ ρ σ
  refine ⟨?_, ?_, ?_⟩
  · intro g h
    unfold repChar
    have hcomp :
        (ρ (h * g * h⁻¹) : V →ₗ[k] V) =
          (ρ h).conj (ρ g : V →ₗ[k] V) := by
      ext v
      simp [LinearEquiv.conj_apply]
    rw [hcomp, LinearMap.trace_conj']
  · intro g
    exact LinearMap.trace_prodMap' (ρ g : V →ₗ[k] V) (σ g : W →ₗ[k] W)
  · intro g
    exact LinearMap.trace_tensorProduct' (ρ g : V →ₗ[k] V) (σ g : W →ₗ[k] W)
