import OMAStatements.S_mo_353730
import Mathlib

open OMA.S_mo_353730 MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_353730.main := by
  dsimp only
  have hprob1 : IsProbabilityMeasure (gaussianReal 0 1) := inferInstance
  have hprob2 : IsProbabilityMeasure (gaussianReal 0 4) := inferInstance
  have hprob : IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 4)) := inferInstance
  refine ⟨hprob, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using (Measure.map_fst_prod (μ := gaussianReal 0 1) (ν := gaussianReal 0 4))
  · simpa using (Measure.map_snd_prod (μ := gaussianReal 0 1) (ν := gaussianReal 0 4))
  · intro ω
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Eigenvalues, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply, sq]
  · simp
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Swap, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  · have h1 : {ω : ℝ × ℝ | (1 : Mat) = 1} = Set.univ := by ext ω; simp
    have h0 : {ω : ℝ × ℝ | Swap * (1 : Mat) = 1} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Matrix.mul_one, Set.mem_empty_iff_false, iff_false]
      intro h
      have := congr_fun (congr_fun h 0) 0
      simp [Swap] at this
    rw [h1, h0, measure_univ, measure_empty]
    exact one_ne_zero
