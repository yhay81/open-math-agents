import OMAStatements.S_mo_58182
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_58182.main := by
  intro c N M hne
  have heq : ∀ k : ℕ, Complex.exp ((k : ℂ) * c) = (Complex.exp c) ^ k := fun k => by
    rw [← Complex.exp_nat_mul]
  simp_rw [heq]
  exact geom_sum_Ico hne (by omega)
