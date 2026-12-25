import OMAStatements.S_mo_460399
import Mathlib

open OMA.S_mo_460399 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_460399.main := by
  have hpow : ∀ (E : Type _) [NormedAddCommGroup E] [NormedSpace ℂ E]
      (T : E →L[ℂ] E), ‖T‖ ≤ 1 → ∀ n : ℕ, ‖T ^ n‖ ≤ 1 := by
    intro E _ _ T hT n
    induction n with
    | zero =>
      rw [pow_zero]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)
    | succ n ih =>
      rw [pow_succ]
      exact le_trans (norm_mul_le _ _) (by nlinarith [norm_nonneg (T ^ n), norm_nonneg T])
  refine ⟨?_, hpow, ?_⟩
  · intro z hz
    have hnn : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hsq : (((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ)) ^ 2 = 1 - ((‖z‖ : ℝ) : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hnn, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_pow]
    have hzz : starRingEnd ℂ z * z = ((‖z‖ : ℝ) : ℂ) ^ 2 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hzz' : z * starRingEnd ℂ z = ((‖z‖ : ℝ) : ℂ) ^ 2 := by rw [mul_comm, hzz]
    have hst : star (((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ)) =
        ((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hL : (halmos z)ᴴ * halmos z = 1 := by
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [halmos, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          Complex.star_def]
      · linear_combination hzz + hsq
      · ring
      · ring
      · linear_combination hzz' + hsq
    have hR : halmos z * (halmos z)ᴴ = 1 := by
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [halmos, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          Complex.star_def]
      · linear_combination hzz' + hsq
      · ring
      · ring
      · linear_combination hzz + hsq
    have hdet : (halmos z).det = -1 := by
      simp only [halmos, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def]
      linear_combination -hzz' - hsq
    exact ⟨hL, hR, by rw [hdet, norm_neg, norm_one], by simp [halmos]⟩
  · intro E _ _ T hT p
    have heval : Polynomial.aeval T p = ∑ k ∈ p.support, p.coeff k • T ^ k := by
      rw [Polynomial.aeval_eq_sum_range]
      symm
      refine Finset.sum_subset (fun k hk => ?_) (fun k _ hnk => ?_)
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp k hk))
      · rw [Polynomial.notMem_support_iff.mp hnk, zero_smul]
    rw [heval]
    calc ‖∑ k ∈ p.support, p.coeff k • T ^ k‖
        ≤ ∑ k ∈ p.support, ‖p.coeff k • T ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ p.support, ‖p.coeff k‖ := by
          apply Finset.sum_le_sum; intro k _
          rw [norm_smul]
          calc ‖p.coeff k‖ * ‖T ^ k‖ ≤ ‖p.coeff k‖ * 1 :=
                mul_le_mul_of_nonneg_left (hpow E T hT k) (norm_nonneg _)
            _ = ‖p.coeff k‖ := mul_one _
