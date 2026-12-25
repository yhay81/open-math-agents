import OMAStatements.S_mo_515582
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_515582.main := by
  intro m A B P n hA hB hP
  refine ⟨?_, ?_, ?_⟩
  · have hd := congrArg Matrix.det hP
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hB, Matrix.det_smul, hA,
      Fintype.card_fin] at hd
    linarith [hd]
  · refine ⟨A.adjugate * P.transpose * B, ?_⟩
    calc
      (A.adjugate * P.transpose * B) * P
          = A.adjugate * (P.transpose * B * P) := by simp [Matrix.mul_assoc]
      _ = A.adjugate * (n • A) := by rw [hP]
      _ = n • (A.adjugate * A) := by rw [Matrix.mul_smul]
      _ = n • (A.det • (1 : Matrix (Fin m) (Fin m) ℤ)) := by rw [Matrix.adjugate_mul]
      _ = n • (1 : Matrix (Fin m) (Fin m) ℤ) := by rw [hA, one_smul]
  · intro hn
    subst hn
    let Q := A.adjugate * P.transpose * B
    have hQP : Q * P = 1 := by
      calc
        Q * P = A.adjugate * (P.transpose * B * P) := by simp [Q, Matrix.mul_assoc]
        _ = A.adjugate * A := by rw [hP, one_smul]
        _ = 1 := by rw [Matrix.adjugate_mul, hA, one_smul]
    have hdetQP : Q.det * P.det = 1 := by
      simpa [Matrix.det_mul] using congrArg Matrix.det hQP
    let R : Matrix (Fin m) (Fin m) ℤ := Q.det • P.adjugate
    have hPR : P * R = 1 := by
      rw [show R = Q.det • P.adjugate from rfl, Matrix.mul_smul, Matrix.mul_adjugate,
        smul_smul, hdetQP, one_smul]
    have hQR : Q = R := by
      calc Q = Q * 1 := (Matrix.mul_one Q).symm
        _ = Q * (P * R) := by rw [hPR]
        _ = (Q * P) * R := (Matrix.mul_assoc Q P R).symm
        _ = R := by rw [hQP, Matrix.one_mul]
    have hPQ : P * Q = 1 := hQR ▸ hPR
    refine ⟨Q, hQP, hPQ, ?_⟩
    have hP1 : P.transpose * B * P = A := by simpa using hP
    calc
      Q.transpose * A * Q = Q.transpose * (P.transpose * B * P) * Q := by rw [hP1]
      _ = (P * Q).transpose * B * (P * Q) := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = B := by simp [hPQ]
