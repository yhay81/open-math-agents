import OMAStatements.S_mo_100844
import Mathlib

open OMA.S_mo_100844 in
theorem OMA.solution : type_of% @OMA.S_mo_100844.main := by
  intro a b c d e f t
  constructor
  · exact Matrix.det_transvection_of_ne 0 1 (by decide) t
  · let B : Matrix (Fin 4) (Fin 4) ℤ := Matrix.transvection 0 1 t
    let M : Matrix (Fin 4) (Fin 4) ℤ := skew a b c d e f
    have hB0 : ∀ j : Fin 4, B 0 j = if j = 0 then 1 else if j = 1 then t else 0 := by
      intro j; fin_cases j <;> simp [B, Matrix.transvection, Matrix.single_apply, Matrix.one_apply]
    have hB1 : ∀ j : Fin 4, B 1 j = if j = 1 then 1 else 0 := by
      intro j; fin_cases j <;> simp [B, Matrix.transvection, Matrix.single_apply, Matrix.one_apply]
    have hB2 : ∀ j : Fin 4, B 2 j = if j = 2 then 1 else 0 := by
      intro j; fin_cases j <;> simp [B, Matrix.transvection, Matrix.single_apply, Matrix.one_apply]
    have hB3 : ∀ j : Fin 4, B 3 j = if j = 3 then 1 else 0 := by
      intro j; fin_cases j <;> simp [B, Matrix.transvection, Matrix.single_apply, Matrix.one_apply]
    have hM : ∀ i j : Fin 4, (B * M) i j =
        if i = 0 then M 0 j + t * M 1 j else M i j := by
      intro i j
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      fin_cases i <;> simp [hB0, hB1, hB2, hB3]
    have hres : ∀ i j : Fin 4, (B * M * B.transpose) i j =
        (B * M) i j + (if j = 0 then t * (B * M) i 1 else 0) := by
      intro i j
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      simp only [Matrix.transpose_apply]
      fin_cases j <;> simp [hB0, hB1, hB2, hB3] <;> ring
    have hs01 : M 0 1 = a := rfl
    have hs02 : M 0 2 = b := rfl
    have hs03 : M 0 3 = c := rfl
    have hs10 : M 1 0 = -a := rfl
    have hs11 : M 1 1 = 0 := rfl
    have hs12 : M 1 2 = d := rfl
    have hs13 : M 1 3 = e := rfl
    have hs23 : M 2 3 = f := rfl
    change pf (B * M * B.transpose) = pf M
    simp only [pf, hres, hM, Fin.isValue, Fin.reduceEq, ↓reduceIte, hs01, hs02, hs03, hs11, hs12, hs13, hs23]
    ring
