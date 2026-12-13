import OMAStatements.S_mo_229645
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_229645.main := by
  intro S _ _ B H E hHE hsa
  have hEH : ∀ ψ, E (H ψ) = -H (E ψ) := fun ψ => by
    have := LinearMap.congr_fun hHE ψ
    simp only [LinearMap.comp_apply, LinearMap.neg_apply] at this
    rw [this, neg_neg]
  have skew : ∀ φ ψ, B (H (E φ)) ψ + B φ (H (E ψ)) = 0 := by
    intro φ ψ
    rcases hsa with ⟨hH, hE⟩ | ⟨hH, hE⟩
    · rw [hH, hE, hEH, map_neg, neg_add_cancel]
    · rw [hH, hE, hEH, map_neg, neg_neg, neg_add_cancel]
  refine ⟨skew, fun D Dbar d hD hd φ ψ => ?_⟩
  rw [hd, hD, hD]
  have h2 : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
  simp only [map_sub, LinearMap.sub_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, h2,
    smul_eq_mul, RingHom.id_apply]
  linear_combination (-(1 / 2 : ℂ)) * skew φ ψ
