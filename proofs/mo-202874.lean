import OMAStatements.S_mo_202874
import Mathlib

open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_202874.main := by
  intro N a b U hU ha hb
  constructor
  · exact (Matrix.unitaryGroup (Fin N) ℂ).mul_mem
      ((Matrix.unitaryGroup (Fin N) ℂ).mul_mem ha hU) hb
  · have norm_eq_one : ∀ (d : Fin N → ℂ),
        Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin N) ℂ →
        ∀ k : Fin N, ‖d k‖ = 1 := fun d hd k => by
      have h1 : (Matrix.diagonal d)ᴴ * Matrix.diagonal d = 1 := Matrix.mem_unitaryGroup_iff'.mp hd
      have hk : star (d k) * d k = 1 := by
        have h := congr_arg (fun M => M k k) h1
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply] using h
      have hre := congr_arg Complex.re hk
      rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re] at hre
      have hsq : ‖d k‖ ^ 2 = 1 := by
        have := Complex.sq_norm (d k)
        simp only [Complex.normSq_apply] at this
        linarith
      nlinarith [norm_nonneg (d k)]
    intro i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, norm_mul, norm_mul,
        norm_eq_one a ha i, norm_eq_one b hb j, one_mul, mul_one]
