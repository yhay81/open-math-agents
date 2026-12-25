import OMAStatements.S_mo_291829
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_291829.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro Ω u t
    constructor
    · unfold OMA.S_mo_291829.phase OMA.S_mo_291829.phase'
      have h1 := (hasDerivAt_pow 4 t).const_mul (1 / 4 : ℂ)
      have h2 := (hasDerivAt_pow 2 t).const_mul (3 / 2 : ℂ)
      have h3 := (hasDerivAt_id t).const_mul ((Ω : ℂ) + Complex.I * (u : ℂ))
      exact ((h1.sub h2).add h3).congr_deriv (by norm_num; ring)
    · unfold OMA.S_mo_291829.phase' OMA.S_mo_291829.phase''
      have h1 := hasDerivAt_pow 3 t
      have h2 := (hasDerivAt_id t).const_mul (3 : ℂ)
      have h3 := hasDerivAt_const t ((Ω : ℂ) + Complex.I * (u : ℂ))
      exact ((h1.sub h2).add h3).congr_deriv (by norm_num)
  · intro Ω u t
    unfold OMA.S_mo_291829.phase' OMA.S_mo_291829.phase''
    constructor
    · rintro ⟨h1, h2⟩
      have hsq : (t - 1) * (t + 1) = 0 := by linear_combination h2 / 3
      rcases mul_eq_zero.mp hsq with ht1 | htm1
      · have ht : t = 1 := sub_eq_zero.mp ht1
        subst ht
        have hc : (Ω : ℂ) + Complex.I * (u : ℂ) = 2 := by linear_combination h1
        have hre := congrArg Complex.re hc
        have him := congrArg Complex.im hc
        simp at hre him
        exact Or.inl ⟨rfl, hre, him⟩
      · have ht : t = -1 := eq_neg_of_add_eq_zero_left htm1
        subst ht
        have hc : (Ω : ℂ) + Complex.I * (u : ℂ) = -2 := by linear_combination h1
        have hre := congrArg Complex.re hc
        have him := congrArg Complex.im hc
        simp at hre him
        exact Or.inr ⟨rfl, hre, him⟩
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> constructor <;> norm_num
  · intro k r
    dsimp only
    have ht4 : ((r : ℂ) * Complex.exp (Complex.I * ((Real.pi / 8 : ℝ) : ℂ))) ^ 4 =
        Complex.I * (r : ℂ) ^ 4 := by
      rw [mul_pow, ← Complex.exp_nat_mul]
      have harg : ((4 : ℕ) : ℂ) * (Complex.I * ((Real.pi / 8 : ℝ) : ℂ)) =
          (Real.pi : ℂ) / 2 * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_pi_div_two_mul_I]
      ring
    have hre : (Complex.I * (k : ℂ) * ((1 / 4 : ℂ) * (Complex.I * (r : ℂ) ^ 4))).re =
        -(k * r ^ 4 / 4) := by
      have heq : Complex.I * (k : ℂ) * ((1 / 4 : ℂ) * (Complex.I * (r : ℂ) ^ 4)) =
          ((-(k * r ^ 4 / 4) : ℝ) : ℂ) := by
        push_cast
        linear_combination (k : ℂ) * (r : ℂ) ^ 4 / 4 * Complex.I_sq
      rw [heq, Complex.ofReal_re]
    refine ⟨ht4, ?_, ?_⟩
    · rw [ht4]; exact hre
    · intro hk hr
      rw [Complex.norm_exp, ht4, hre, Real.exp_lt_one_iff]
      have hr4 : 0 < r ^ 4 := by
        have : r ^ 2 > 0 := sq_pos_of_ne_zero hr
        nlinarith [sq_nonneg r]
      have : 0 < k * r ^ 4 / 4 := by positivity
      linarith
