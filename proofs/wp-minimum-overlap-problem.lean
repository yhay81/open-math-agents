import OMAStatements.S_wp_minimum_overlap_problem
import Mathlib

theorem OMA.solution : type_of% @OMA.S_wp_minimum_overlap_problem.main := by
  constructor
  · refine ⟨({0, 1, 6, 7} : Finset (Fin 8)), by decide, ?_⟩
    decide
  · decide +kernel
