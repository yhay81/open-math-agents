import OMAStatements.S_mo_286455
import Mathlib.LinearAlgebra.Matrix.SchurComplement

theorem OMA.solution : type_of% @OMA.S_mo_286455.main := by
  constructor
  · intro R _ m n _ _ _ _ A B C D _
    exact Matrix.det_fromBlocks₁₁ A B C D
  · intro R _ m n _ _ _ _ A A' B C D S' hAA' hA'A hSS' hS'S
    refine ⟨Matrix.fromBlocks (A' + A' * B * S' * C * A') (-(A' * B * S')) (-(S' * C * A')) S',
      ?_, ?_, ?_⟩
    · rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
      congr 1
      · calc
          A * (A' + A' * B * S' * C * A') + B * -(S' * C * A')
              = A * A' + (A * A') * B * S' * C * A' - B * S' * C * A' := by
                simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]
          _ = 1 := by rw [hAA', Matrix.one_mul]; simp [Matrix.mul_assoc]
      · calc
          A * -(A' * B * S') + B * S'
              = -((A * A') * B * S') + B * S' := by
                simp only [Matrix.mul_neg, Matrix.mul_assoc]
          _ = 0 := by rw [hAA', Matrix.one_mul]; simp
      · calc
          C * (A' + A' * B * S' * C * A') + D * -(S' * C * A')
              = C * A' - ((D - C * A' * B) * S') * C * A' := by
                simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc]
                abel
          _ = 0 := by rw [hSS', Matrix.one_mul]; simp
      · calc
          C * -(A' * B * S') + D * S'
              = (D - C * A' * B) * S' := by
                simp only [Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_assoc]
                abel
          _ = 1 := hSS'
    · rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
      congr 1
      · calc
          (A' + A' * B * S' * C * A') * A + -(A' * B * S') * C
              = A' * A + A' * B * S' * C * (A' * A) - A' * B * S' * C := by
                simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg]
          _ = 1 := by rw [hA'A, Matrix.mul_one]; simp [Matrix.mul_assoc]
      · calc
          (A' + A' * B * S' * C * A') * B + -(A' * B * S') * D
              = A' * B - A' * B * (S' * (D - C * A' * B)) := by
                simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc]
                abel
          _ = 0 := by rw [hS'S, Matrix.mul_one]; simp
      · calc
          -(S' * C * A') * A + S' * C
              = -(S' * C * (A' * A)) + S' * C := by
                simp only [Matrix.neg_mul, Matrix.mul_assoc]
          _ = 0 := by rw [hA'A, Matrix.mul_one]; simp
      · calc
          -(S' * C * A') * B + S' * D
              = S' * (D - C * A' * B) := by
                simp only [Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_assoc]
                abel
          _ = 1 := hS'S
    · simp
