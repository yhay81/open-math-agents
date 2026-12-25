import OMAStatements.S_mse_2076778
import Mathlib

open OMA.S_mse_2076778

theorem OMA.solution : type_of% @OMA.S_mse_2076778.main := by
  intro x y
  let m : ℤ := (2 * x + y) % 5
  have hm : 0 ≤ m ∧ m < 5 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  let r : Fin 5 :=
    if m = 0 then 0 else if m = 1 then 3 else if m = 2 then 1 else if m = 3 then 4 else 2
  have hdvd : 5 ∣ (2 * (x - (cell r).1) + (y - (cell r).2)) := by
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases this with h | h | h | h | h <;> simp [r, h, cell] <;> omega
  let i : ℤ := (2 * (x - (cell r).1) + (y - (cell r).2)) / 5
  let j : ℤ := (-(x - (cell r).1) + 2 * (y - (cell r).2)) / 5
  have h5i : 5 * i = 2 * (x - (cell r).1) + (y - (cell r).2) := by
    dsimp only [i]; omega
  have h5j : 5 * j = -(x - (cell r).1) + 2 * (y - (cell r).2) := by
    dsimp only [j]; omega
  refine ⟨(r, i, j), ?_, ?_⟩
  · simp only [place, Prod.mk.injEq]
    constructor <;> omega
  · rintro ⟨r', i', j'⟩ hp
    simp only [place, Prod.mk.injEq] at hp
    rcases hp with ⟨hpx, hpy⟩
    have hmod : (2 * (cell r').1 + (cell r').2) % 5 = m := by
      dsimp only [m]; omega
    have hrr : r' = r := by
      have hmcases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      fin_cases r' <;> simp [cell] at hmod <;>
        rcases hmcases with h | h | h | h | h <;> simp [r, h] <;>
        try omega
      all_goals decide
    subst hrr
    simp only [Prod.mk.injEq, true_and]
    exact ⟨by omega, by omega⟩
