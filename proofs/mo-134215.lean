import OMAStatements.S_mo_134215
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_134215.main := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · intro h11 h21
    unfold OMA.S_mo_134215.cy3Euler
    refine ⟨⟨h11 - h21, by omega⟩, ?_, ?_, by omega, ?_⟩
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
      omega
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
      omega
    · rw [show h21 - h11 = -(h11 - h21) by omega, mul_neg, abs_neg]
  · unfold OMA.S_mo_134215.cy3Euler
    norm_num
  · intro k
    push_cast
    ring
