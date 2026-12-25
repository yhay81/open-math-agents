import OMAStatements.S_mo_449289
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_449289.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n h1 h7; interval_cases n <;> decide
  · intro n h1 h8; interval_cases n <;> decide
  · intro n h1 hle
    have hlt : n ≤ 3 := by
      by_contra h
      push_neg at h
      have : 12 ≤ OMA.S_mo_449289.f n := by
        simp only [OMA.S_mo_449289.f]
        have : 20 ≤ n ^ 2 + n := by nlinarith
        omega
      omega
    interval_cases n <;> decide
