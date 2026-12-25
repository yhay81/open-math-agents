import OMAStatements.S_mo_280912
import Mathlib

open OMA.S_mo_280912 in
theorem OMA.solution : type_of% @OMA.S_mo_280912.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    fin_cases x <;> fin_cases y <;> norm_num [p, q]
  · simp [Fin.sum_univ_two, p]; norm_num
  · simp [Fin.sum_univ_two, q]; norm_num
  · simp [Fin.sum_univ_two, p, q, pm, qm]; norm_num
  · simp [Fin.sum_univ_two, p, q]; norm_num
