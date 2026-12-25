import OMAStatements.S_mo_320639
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_320639.main := by
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ x₃ y h1 h2 h3
    have h12 : x₁ = x₂ ∨ x₁ = -x₂ := sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
    have h13 : x₁ = x₃ ∨ x₁ = -x₃ := sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
    rcases h12 with h12 | h12 <;> rcases h13 with h13 | h13
    · exact Or.inl h12
    · exact Or.inl h12
    · exact Or.inr (Or.inl h13)
    · exact Or.inr (Or.inr (by linarith))
  · intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
