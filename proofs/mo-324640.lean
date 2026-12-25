import OMAStatements.S_mo_324640
import Mathlib

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_324640.main := by
  intro K _ _ a b c d e x y
  constructor
  · unfold OMA.S_mo_324640.explicitH OMA.S_mo_324640.gM OMA.S_mo_324640.minorMatrix
      OMA.S_mo_324640.cat
    simp [Fin.sum_univ_three, Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.of_apply,
      Fin.succAbove]
    ring
  · have h4 : ∀ i : Fin 2, pderiv i (4 : MvPolynomial (Fin 2) K) = 0 := by
      intro i; rw [← map_ofNat C 4, pderiv_C]
    have h3 : ∀ i : Fin 2, pderiv i (3 : MvPolynomial (Fin 2) K) = 0 := by
      intro i; rw [← map_ofNat C 3, pderiv_C]
    have h2 : ∀ i : Fin 2, pderiv i (2 : MvPolynomial (Fin 2) K) = 0 := by
      intro i; rw [← map_ofNat C 2, pderiv_C]
    unfold OMA.S_mo_324640.gM OMA.S_mo_324640.minorMatrix OMA.S_mo_324640.cat
      OMA.S_mo_324640.hessDet OMA.S_mo_324640.quartic
    simp [Fin.sum_univ_three, Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.of_apply,
      Fin.succAbove, h4, h3, h2, map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X, eval_C]
    ring
