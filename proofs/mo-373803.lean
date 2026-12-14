import OMAStatements.S_mo_373803
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

theorem OMA.solution : type_of% @OMA.S_mo_373803.main := by
  constructor
  · intro V _ _ _ _ T
    exact T.exists_eigenvalue
  · refine ⟨Matrix.mulVecLin !![(0 : ℝ), -1; 1, 0], ?_⟩
    intro μ hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hTv : Matrix.mulVecLin !![(0 : ℝ), -1; 1, 0] v = μ • v := hv.apply_eq_smul
    have h0 := congrFun hTv 0
    have h1 := congrFun hTv 1
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul, zero_mul, zero_add, neg_mul, one_mul, add_zero] at h0 h1
    have hprod : (1 + μ ^ 2) * v 1 = 0 := by
      have : -v 1 = μ * (μ * v 1) := by rw [← h1]; exact h0
      linarith [this]
    have hv1 : v 1 = 0 := (mul_eq_zero.mp hprod).resolve_left (by positivity)
    have hv0 : v 0 = 0 := by rw [h1, hv1, mul_zero]
    apply hv.2
    ext i
    match i with
    | 0 => exact hv0
    | 1 => exact hv1
