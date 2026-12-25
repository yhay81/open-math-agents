import OMAStatements.S_mo_219488
import Mathlib

open OMA.S_mo_219488

theorem OMA.solution : type_of% @OMA.S_mo_219488.main := by
  intro a b d
  have hS00 : symmetricMatrix a b d 0 0 = a := rfl
  have hS01 : symmetricMatrix a b d 0 1 = b := rfl
  have hS10 : symmetricMatrix a b d 1 0 = b := rfl
  have hS11 : symmetricMatrix a b d 1 1 = d := rfl
  have hJ : ∀ i j : Fin 2, ones i j = 1 := fun i j => by fin_cases i <;> fin_cases j <;> rfl
  simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.mul_apply,
    hS00, hS01, hS10, hS11, hJ]
  ring
