import OMAStatements.S_mo_49878
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_49878.main := by
  have hZ : (![(1 : ℚ), 1, 2, 8, 56, 608, 9440] : Fin 7 → ℚ) =
      fun k : Fin 7 => match k.val with
        | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 8 | 4 => 56 | 5 => 608 | _ => 9440 := by
    funext k; fin_cases k <;> rfl
  have hQ : (![(1 : ℚ), 1 / 2, 1 / 3, 1 / 3, 8 / 15, 4 / 3, 512 / 105, 368 / 15] : Fin 8 → ℚ) =
      fun k : Fin 8 => match k.val with
        | 0 => 1 | 1 => 1 / 2 | 2 => 1 / 3 | 3 => 1 / 3
        | 4 => 8 / 15 | 5 => 4 / 3 | 6 => 512 / 105 | _ => 368 / 15 := by
    funext k; fin_cases k <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;>
      (simp only [OMA.S_mo_49878.Am, Matrix.mulVec, dotProduct, Fin.sum_univ_seven,
        Matrix.of_apply, Pi.single_apply, hZ]
       norm_num [Nat.choose])
  · ext i; fin_cases i <;>
      (simp only [OMA.S_mo_49878.Bm, Matrix.mulVec, dotProduct, Fin.sum_univ_eight,
        Matrix.of_apply, Pi.single_apply, hQ]
       norm_num [Nat.choose])
  · intro i; fin_cases i <;> norm_num [Nat.factorial]
