import OMAStatements.S_mo_279602
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_279602.main := by
  intro N
  constructor
  · intro z hz
    have hzne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; norm_num at hz
    calc ‖OMA.S_mo_279602.S N z‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖z ^ (OMA.S_mo_279602.H n : ℂ)‖ := norm_sum_le _ _
      _ = ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Complex.cpow_def_of_ne_zero hzne, Complex.norm_exp]
          have hre : (Complex.log z * (OMA.S_mo_279602.H n : ℂ)).re = 0 := by
            simp [Complex.mul_re, Complex.log_re, hz]
          simp [hre]
      _ = N := by simp
  · simp [OMA.S_mo_279602.S]
