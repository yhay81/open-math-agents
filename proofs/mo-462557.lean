import OMAStatements.S_mo_462557
import Mathlib

private def cubeVerts : Fin 7 → OMA.S_mo_462557.Point
  | 0 => (0, 3, 3)
  | 1 => (0, -1, -1)
  | 2 => (3 / 2, 1 / 2, 1 / 2)
  | 3 => (0, -1, 2)
  | 4 => (0, 3, -2)
  | 5 => (5 / 4, 1 / 2, 1 / 2)
  | 6 => (0, 3, 3)

theorem OMA.solution : type_of% @OMA.S_mo_462557.main := by
  refine ⟨cubeVerts, rfl, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide +kernel
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide +kernel
  · intro x y z
    fin_cases x <;> fin_cases y <;> fin_cases z
    · exact ⟨0, 3 / 4, by norm_num, by norm_num, by decide +kernel⟩
    · exact ⟨3, 1 / 4, by norm_num, by norm_num, by decide +kernel⟩
    · exact ⟨3, 1 / 2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ⟨0, 1 / 2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ⟨1, 2 / 3, by norm_num, by norm_num, by decide +kernel⟩
    · exact ⟨2, 1 / 3, by norm_num, by norm_num, by decide +kernel⟩
    · exact ⟨4, 4 / 5, by norm_num, by norm_num, by decide +kernel⟩
    · exact ⟨5, 1 / 5, by norm_num, by norm_num, by decide +kernel⟩
