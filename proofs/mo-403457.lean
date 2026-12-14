import OMAStatements.S_mo_403457
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

theorem OMA.solution : type_of% @OMA.S_mo_403457.main := by
  constructor
  · intro A B
    obtain ⟨hA0, hA1, _⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp A.2
    obtain ⟨hB0, hB1, _⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp B.2
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hA0, hA1, hB0, hB1] <;> ring
  · let M₁ : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, -1; 0, 1, 0]
    let M₂ : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]
    have hM₁ : M₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
      refine ⟨?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [M₁, Matrix.mul_apply, Fin.sum_univ_three]
      · simp [M₁, Matrix.det_fin_three]
    have hM₂ : M₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
      refine ⟨?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [M₂, Matrix.mul_apply, Fin.sum_univ_three]
      · simp [M₂, Matrix.det_fin_three]
    refine ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩, ?_⟩
    intro h
    have hval := congrArg (fun X : Matrix.specialOrthogonalGroup (Fin 3) ℝ => X.1 0 1) h
    simp [M₁, M₂, Matrix.mul_apply, Fin.sum_univ_three] at hval
