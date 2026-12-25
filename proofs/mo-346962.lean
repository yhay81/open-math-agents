import OMAStatements.S_mo_346962
import Mathlib

open OMA.S_mo_346962 in
theorem OMA.solution : type_of% @OMA.S_mo_346962.main := by
  intro P Q S hPQ hQP hS heq
  have ht0 : T.trace = 0 := by
    rw [Matrix.trace, Fin.sum_univ_two]
    simp [T]
  have hd1 : T.det = 1 := by
    rw [Matrix.det_fin_two]
    simp [T]
  have hStr : S.trace = 0 := by
    rw [heq, Matrix.trace_mul_comm (Q * T) P, ← Matrix.mul_assoc, hPQ, Matrix.one_mul, ht0]
  have hSdet : S.det = 1 := by
    rw [heq, Matrix.det_mul, Matrix.det_mul, hd1, mul_one, mul_comm Q.det P.det,
      ← Matrix.det_mul, hPQ, Matrix.det_one]
  have hsym : S 1 0 = S 0 1 := by
    have := congr_fun (congr_fun hS 0) 1
    simpa [Matrix.transpose_apply] using this
  rw [Matrix.trace, Fin.sum_univ_two] at hStr
  simp only [Matrix.diag_apply] at hStr
  rw [Matrix.det_fin_two, hsym] at hSdet
  have h11 : S 1 1 = -S 0 0 := by linarith
  rw [h11] at hSdet
  nlinarith [sq_nonneg (S 0 0), sq_nonneg (S 0 1)]
