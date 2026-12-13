import OMAStatements.S_mo_263082
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open OMA.S_mo_263082

theorem OMA.solution : type_of% @OMA.S_mo_263082.main := by
  constructor
  · intro M E supp A Ω Ω' c hΩ hc hne hlb
    let S₁ : Set ℝ := {e : ℝ | ∃ μ₁ μ₂ : M, supp μ₁ ⊆ A ∧ supp μ₂ ⊆ Ωᶜ ∧ e = E μ₁ μ₂}
    let S₂ : Set ℝ := {e : ℝ | ∃ μ₁ μ₂ : M, supp μ₁ ⊆ A ∧ supp μ₂ ⊆ Ω'ᶜ ∧ e = E μ₁ μ₂}
    have hsub : S₂ ⊆ S₁ := by
      rintro e ⟨μ₁, μ₂, h1, h2, rfl⟩
      exact ⟨μ₁, μ₂, h1, h2.trans (Set.compl_subset_compl.mpr hΩ), rfl⟩
    have hS₂_ne : S₂.Nonempty := by
      rcases hne with ⟨μ₁, μ₂, h1, h2⟩
      exact ⟨E μ₁ μ₂, μ₁, μ₂, h1, h2, rfl⟩
    have hS₁_bdd : BddBelow S₁ := by
      refine ⟨c, ?_⟩
      rintro e ⟨μ₁, μ₂, h1, h2, rfl⟩
      exact hlb μ₁ μ₂ h1 h2
    have hE_le : condenserEnergy E supp A Ωᶜ ≤ condenserEnergy E supp A Ω'ᶜ :=
      csInf_le_csInf hS₁_bdd hS₂_ne hsub
    have hE₁_ge : c ≤ condenserEnergy E supp A Ωᶜ := by
      refine le_csInf (hS₂_ne.mono hsub) ?_
      rintro e ⟨μ₁, μ₂, h1, h2, rfl⟩
      exact hlb μ₁ μ₂ h1 h2
    have hE₁_pos : 0 < condenserEnergy E supp A Ωᶜ := lt_of_lt_of_le hc hE₁_ge
    have hcap_le : condenserCap E supp A Ω'ᶜ ≤ condenserCap E supp A Ωᶜ := by
      unfold condenserCap
      exact inv_anti₀ hE₁_pos hE_le
    refine ⟨hE_le, hcap_le, ?_⟩
    apply Real.exp_le_exp.mpr
    unfold condenserCap
    simp only [neg_div, one_div, inv_inv]
    linarith
  · intro n a b f z w M_A m_Ω M_f δ hMA hm_pos hm_le hMf hδ_pos hδ_le
    rw [norm_mul, norm_div, norm_div]
    have h1 : ‖nodalRat a b z‖ / ‖nodalRat a b w‖ ≤ M_A / m_Ω := by
      have hdiv1 : ‖nodalRat a b z‖ / ‖nodalRat a b w‖ ≤ M_A / ‖nodalRat a b w‖ :=
        div_le_div_of_nonneg_right hMA (norm_nonneg _)
      have hMA_nn : 0 ≤ M_A := le_trans (norm_nonneg _) hMA
      have hdiv2 : M_A / ‖nodalRat a b w‖ ≤ M_A / m_Ω :=
        div_le_div_of_nonneg_left hMA_nn hm_pos hm_le
      exact le_trans hdiv1 hdiv2
    have h2 : ‖f w‖ / ‖w - z‖ ≤ M_f / δ := by
      have hdiv1 : ‖f w‖ / ‖w - z‖ ≤ M_f / ‖w - z‖ :=
        div_le_div_of_nonneg_right hMf (norm_nonneg _)
      have hMf_nn : 0 ≤ M_f := le_trans (norm_nonneg _) hMf
      have hdiv2 : M_f / ‖w - z‖ ≤ M_f / δ :=
        div_le_div_of_nonneg_left hMf_nn hδ_pos hδ_le
      exact le_trans hdiv1 hdiv2
    have hmul : (‖nodalRat a b z‖ / ‖nodalRat a b w‖) * (‖f w‖ / ‖w - z‖) ≤
        (M_A / m_Ω) * (M_f / δ) :=
      mul_le_mul h1 h2 (by positivity) (div_nonneg (le_trans (norm_nonneg _) hMA) hm_pos.le)
    linarith
