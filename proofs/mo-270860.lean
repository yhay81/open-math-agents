import OMAStatements.S_mo_270860
import Mathlib

open OMA.S_mo_270860

theorem OMA.solution : type_of% @OMA.S_mo_270860.main := by
  intro a b ha lam hlam
  constructor
  · intro h
    have h0 := congrFun h 0
    simp [Complex.I_ne_zero, ha] at h0
  · ext i
    fin_cases i
    · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      calc
        Complex.I * (b : ℂ) * (Complex.I * (a : ℂ))
            = (Complex.I * Complex.I) * (a : ℂ) * (b : ℂ) := by ring
        _ = -(a : ℂ) * (b : ℂ) := by rw [Complex.I_mul_I]; ring
        _ = lam ^ 2 := hlam.symm
        _ = lam * lam := sq lam
