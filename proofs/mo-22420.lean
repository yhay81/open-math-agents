import OMAStatements.S_mo_22420
import Mathlib

open OMA.S_mo_22420

private def det4 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : R :=
  M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
           M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
           M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
  M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
           M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
           M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
  M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
           M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
           M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
  M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
           M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
           M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0))

private lemma det_fin_four {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det = det4 M := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, det4,
    show Fin.succ (0 : Fin 3) = (1 : Fin 4) from rfl,
    show Fin.succ (1 : Fin 3) = (2 : Fin 4) from rfl,
    show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl,
    show Fin.succAbove (0 : Fin 4) 0 = 1 from rfl,
    show Fin.succAbove (0 : Fin 4) 1 = 2 from rfl,
    show Fin.succAbove (0 : Fin 4) 2 = 3 from rfl,
    show Fin.succAbove (1 : Fin 4) 0 = 0 from rfl,
    show Fin.succAbove (1 : Fin 4) 1 = 2 from rfl,
    show Fin.succAbove (1 : Fin 4) 2 = 3 from rfl,
    show Fin.succAbove (2 : Fin 4) 0 = 0 from rfl,
    show Fin.succAbove (2 : Fin 4) 1 = 1 from rfl,
    show Fin.succAbove (2 : Fin 4) 2 = 3 from rfl,
    show Fin.succAbove (3 : Fin 4) 0 = 0 from rfl,
    show Fin.succAbove (3 : Fin 4) 1 = 1 from rfl,
    show Fin.succAbove (3 : Fin 4) 2 = 2 from rfl]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl]
  ring

private def aFast (m : ℕ) : ℤ :=
  match m with
  | 0 => 1 | 2 => 1 | 4 => 2 | 6 => 5 | 8 => 14 | _ => 0

private lemma a_eq_aFast (m : ℕ) (hm : m ≤ 9) : a m = aFast m := by
  have hc0 : catalan 0 = 1 := catalan_zero
  have hc1 : catalan 1 = 1 := catalan_one
  have hc2 : catalan 2 = 2 := by
    rw [show 2 = 1 + 1 by rfl, catalan_succ, Fin.sum_univ_two]; simp [hc0, hc1]
  have hc3 : catalan 3 = 5 := by
    rw [show 3 = 2 + 1 by rfl, catalan_succ, Fin.sum_univ_three]; simp [hc0, hc1, hc2]
  have hc4 : catalan 4 = 14 := by
    rw [show 4 = 3 + 1 by rfl, catalan_succ, Fin.sum_univ_four]; simp [hc0, hc1, hc2, hc3]
  interval_cases m <;> simp [a, aFast, hc0, hc1, hc2, hc3, hc4]

theorem OMA.solution : type_of% @OMA.S_mo_22420.main := by
  intro n hn p hp
  have hn' : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by rw [Finset.mem_Icc] at hn; omega
  have hp' : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by rw [Finset.mem_range] at hp; omega
  have hmat : (Matrix.of fun (i j : Fin n) => a ((i : ℕ) + j + p)) =
      (Matrix.of fun (i j : Fin n) => aFast ((i : ℕ) + j + p)) := by
    ext i j
    have hi := i.isLt; have hj := j.isLt
    exact a_eq_aFast _ (by omega)
  rw [hmat]
  rcases hn' with rfl | rfl | rfl | rfl <;> rcases hp' with rfl | rfl | rfl | rfl <;>
    simp only [Matrix.det_fin_one, Matrix.det_fin_two, Matrix.det_fin_three, det_fin_four, det4] <;>
    decide
