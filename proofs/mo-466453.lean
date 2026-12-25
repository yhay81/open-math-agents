import OMAStatements.S_mo_466453
import Mathlib

open OMA.S_mo_466453

private lemma cayley_hamilton_sl2 {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (hdet : M.det = 1) :
    M * M = M.trace • M - 1 := by
  rw [Matrix.det_fin_two] at hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  · linear_combination -hdet
  · ring
  · ring
  · linear_combination -hdet

private lemma sl2Inv_eq {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    sl2Inv M = M.trace • (1 : Matrix (Fin 2) (Fin 2) R) - M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Inv, Matrix.trace, Matrix.diag, Fin.sum_univ_two] <;> ring

private lemma fricke_id {R : Type*} [CommRing R] (X Y : Matrix (Fin 2) (Fin 2) R)
    (hX : X.det = 1) (hY : Y.det = 1) :
    (sl2Comm X Y).trace =
      X.trace ^ 2 + Y.trace ^ 2 + (X * Y).trace ^ 2 -
        X.trace * Y.trace * (X * Y).trace - 2 := by
  have hXY : (X * Y).det = 1 := by rw [Matrix.det_mul, hX, hY, mul_one]
  have hchX := cayley_hamilton_sl2 X hX
  have hchY := cayley_hamilton_sl2 Y hY
  have hchXY := cayley_hamilton_sl2 (X * Y) hXY
  have htrace1 : (1 : Matrix (Fin 2) (Fin 2) R).trace = 2 := by
    simp [Matrix.trace, Matrix.diag]
  have hX2Y : (X * (X * Y)).trace = X.trace * (X * Y).trace - Y.trace := by
    rw [← mul_assoc, hchX, sub_mul, Matrix.smul_mul, one_mul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul]
  have hXYX : (X * (Y * X)).trace = (X * (X * Y)).trace := by
    rw [← mul_assoc, ← mul_assoc, Matrix.trace_mul_cycle]
  have hXY2 : (X * (Y * Y)).trace = Y.trace * (X * Y).trace - X.trace := by
    rw [hchY, mul_sub, Matrix.mul_smul, mul_one, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  have hXYXY : (X * (Y * (X * Y))).trace = (X * Y).trace ^ 2 - 2 := by
    rw [← mul_assoc X Y (X * Y), hchXY, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htrace1,
      sq]
  calc
    (sl2Comm X Y).trace
        = (X * Y * (X.trace • 1 - X) * (Y.trace • 1 - Y)).trace := by
          simp only [sl2Comm, sl2Inv_eq]
    _ = (X.trace * Y.trace) * (X * Y).trace - X.trace * (X * (Y * Y)).trace -
          Y.trace * (X * (Y * X)).trace + (X * (Y * (X * Y))).trace := by
          simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, smul_smul,
            mul_assoc, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
          ring
    _ = X.trace ^ 2 + Y.trace ^ 2 + (X * Y).trace ^ 2 -
          X.trace * Y.trace * (X * Y).trace - 2 := by
          rw [hXYX, hXY2, hX2Y, hXYXY]; ring

theorem OMA.solution : type_of% @OMA.S_mo_466453.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ M hdet
    rw [Matrix.det_fin_two] at hdet
    have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := hdet
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sl2Inv, Matrix.mul_apply, Fin.sum_univ_two]
      · rw [← hdet']; ring
      · ring
      · ring
      · rw [← hdet']; ring
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sl2Inv, Matrix.mul_apply, Fin.sum_univ_two]
      · rw [← hdet']; ring
      · ring
      · ring
      · rw [← hdet']; ring
  · intro R _ X Y hX hY
    exact fricke_id X Y hX hY
  · intro R _ X Y hX hY
    rw [fricke_id X Y hX hY, IsMarkoff]
    constructor <;> intro h <;> linear_combination h
  · intro R _ a b c h
    unfold IsMarkoff at *
    linear_combination h
  · intro R _ a b c h
    unfold IsMarkoff at *
    linear_combination h
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [squareX, Matrix.det_fin_two]; norm_num
    · simp [squareY, Matrix.det_fin_two]; norm_num
    · simp [squareX, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num
    · simp [squareY, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num
    · simp [squareX, squareY, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply]; norm_num
    · simp [squareX, squareY, sl2Comm, sl2Inv, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply]; norm_num
