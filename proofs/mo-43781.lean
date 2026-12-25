import OMAStatements.S_mo_43781
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_43781.main := by
  intro G H _ _ _ _ _ Γ K hK hfund f h hf hh hagree hescape
  let d : G → H := fun g => f g * (h g)⁻¹
  have hd_cont : Continuous d := hf.mul hh.inv
  have hd_mem : ∀ g : G, d g ∈ d '' K := by
    intro g
    obtain ⟨k, hk, γ, hγ, rfl⟩ := hfund g
    refine ⟨k, hk, ?_⟩
    change f k * (h k)⁻¹ = f (k * γ) * (h (k * γ))⁻¹
    rw [map_mul, map_mul, mul_inv_rev, hagree γ hγ]
    group
  ext g
  have h1 : d g = 1 := by
    by_contra hne
    obtain ⟨γ, hγ, hnot⟩ := hescape (d g) hne (d '' K) (hK.image hd_cont)
    apply hnot
    have heq : f γ * d g * (f γ)⁻¹ = d (γ * g) := by
      change f γ * (f g * (h g)⁻¹) * (f γ)⁻¹ = f (γ * g) * (h (γ * g))⁻¹
      rw [map_mul, map_mul, mul_inv_rev, hagree γ hγ]
      group
    rw [heq]
    exact hd_mem (γ * g)
  exact mul_inv_eq_one.mp h1
