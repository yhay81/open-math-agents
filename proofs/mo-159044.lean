import OMAStatements.S_mo_159044
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_159044.main := by
  intro R T H _ _ _ F _ _ ρ
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro z ξ₁ ξ₂ h1 h2
    rw [Submodule.mem_iInf]
    intro t
    rw [LinearMap.mem_ker, map_sub, h1 t, h2 t, sub_self]
  · intro z ξ k hξ hk t
    have hkt : ρ t k = 0 := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hk t)
    rw [map_add, hξ t, hkt, add_zero]
  · intro t₀ hle
    exact le_antisymm (iInf_le _ t₀) (le_iInf hle)
