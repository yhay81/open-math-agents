import OMAStatements.S_mo_497826
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

open OMA.S_mo_497826
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_497826.main := by
  intro G V _ _ _ _ _ _ ρ
  let L : V → (G →ₗ[ℝ] V) := fun Φ =>
    { toFun := fun ξ => ρ ξ Φ
      map_add' := fun ξ₁ ξ₂ => by simp
      map_smul' := fun r ξ => by simp }
  let μ : V → (V →ₗ[ℝ] G) := fun Φ => LinearMap.adjoint (L Φ)
  have h_adj : ∀ Φ : V, ∀ ξ : G, ∀ w : V, ⟪ξ, μ Φ w⟫ = ⟪ρ ξ Φ, w⟫ := by
    intro Φ ξ w
    exact LinearMap.adjoint_inner_right (L Φ) ξ w
  refine ⟨μ, h_adj, ?_, ?_, ?_, ?_⟩
  · intro Φ μ' hμ'
    ext w
    apply ext_inner_left ℝ
    intro ξ
    rw [hμ' ξ w, h_adj Φ ξ w]
  · intro Φ w α
    have hexpand : (fun t : ℝ => (1 / 2 : ℝ) * ‖w + t • ρ α Φ‖ ^ 2) =
        fun t : ℝ => (1 / 2 : ℝ) * ‖w‖ ^ 2 + t * ⟪ρ α Φ, w⟫ +
          (1 / 2 : ℝ) * ‖ρ α Φ‖ ^ 2 * t ^ 2 := by
      ext t
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_smul_right, real_inner_comm w (ρ α Φ)]
      ring
    rw [hexpand, h_adj Φ α w]
    have h1 : HasDerivAt (fun _ : ℝ => (1 / 2 : ℝ) * ‖w‖ ^ 2) 0 0 := hasDerivAt_const 0 _
    have h2 : HasDerivAt (fun t : ℝ => t * ⟪ρ α Φ, w⟫) (1 * ⟪ρ α Φ, w⟫) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul_const _
    have h3 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * ‖ρ α Φ‖ ^ 2 * t ^ 2)
        ((1 / 2 : ℝ) * ‖ρ α Φ‖ ^ 2 * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1))) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).const_mul _
    have hsum : HasDerivAt
        (fun t : ℝ => (1 / 2 : ℝ) * ‖w‖ ^ 2 + t * ⟪ρ α Φ, w⟫ + (1 / 2 : ℝ) * ‖ρ α Φ‖ ^ 2 * t ^ 2)
        (0 + 1 * ⟪ρ α Φ, w⟫ + (1 / 2 : ℝ) * ‖ρ α Φ‖ ^ 2 * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1))) 0 :=
      (HasDerivAt.fun_add h1 h2).fun_add h3
    have hval : 0 + 1 * ⟪ρ α Φ, w⟫ + (1 / 2 : ℝ) * ‖ρ α Φ‖ ^ 2 * (((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1)) =
        ⟪ρ α Φ, w⟫ := by
      norm_num
    rw [hval] at hsum
    exact hsum
  · intro U_G U_V hinter Φ w
    apply ext_inner_left ℝ
    intro ξ
    rw [h_adj (U_V Φ) ξ (U_V w)]
    have hξ : ξ = U_G (U_G.symm ξ) := (U_G.apply_symm_apply ξ).symm
    conv_lhs => rw [hξ]
    rw [hinter (U_G.symm ξ) Φ, U_V.inner_map_map, ← h_adj Φ (U_G.symm ξ) w]
    conv_rhs => rw [hξ]
    rw [U_G.inner_map_map]
  · intro hskew Φ
    apply ext_inner_left ℝ
    intro ξ
    rw [inner_zero_right, h_adj Φ ξ Φ]
    have h1 := hskew ξ Φ Φ
    have h2 : ⟪Φ, ρ ξ Φ⟫ = ⟪ρ ξ Φ, Φ⟫ := real_inner_comm _ _
    linarith
