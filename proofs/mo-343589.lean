import OMAStatements.S_mo_343589
import Mathlib

open OMA.S_mo_343589 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_343589.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ tdTX tdTY tdN h
    exact ⟨by rw [h, mul_inv_cancel_right], h.symm⟩
  · intro c hc
    subst hc
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_mul,
        Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow,
        Finset.Nat.sum_antidiagonal_succ] <;>
      norm_num
  · intro A B _ _ iStar iPull hproj b
    simpa [one_mul] using hproj 1 b
  · intro g hg
    omega
