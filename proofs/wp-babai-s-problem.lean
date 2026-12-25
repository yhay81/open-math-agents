import OMAStatements.S_wp_babai_s_problem
import Mathlib

private lemma fin5_sym_card_eq :
    ∀ (S T : Finset (Fin 5)), 0 ∉ S → 0 ∉ T →
      OMA.S_wp_babai_s_problem.symmetric S →
      OMA.S_wp_babai_s_problem.symmetric T →
      S.card = T.card →
      ∃ u : Fin 5, u ≠ 0 ∧ ∀ x : Fin 5, x ∈ S ↔ u * x ∈ T := by
  decide

theorem OMA.solution : type_of% @OMA.S_wp_babai_s_problem.main := by
  intro S T hS hT sS sT f hf
  have hcard : S.card = T.card := by
    refine Finset.card_bij (fun y _ => f y - f 0) ?_ ?_ ?_
    · intro y hy
      exact (hf 0 y).mp (by simpa using hy)
    · intro y₁ _ y₂ _ heq
      have hfeq : f y₁ = f y₂ := by simpa using congrArg (· + f 0) heq
      exact f.injective hfeq
    · intro z hz
      refine ⟨f.symm (z + f 0), ?_, by simp⟩
      simpa using (hf 0 (f.symm (z + f 0))).mpr (by simpa using hz)
  exact fin5_sym_card_eq S T hS hT sS sT hcard
