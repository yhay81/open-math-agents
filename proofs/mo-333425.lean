import OMAStatements.S_mo_333425
import Mathlib

open OMA.S_mo_333425 in
theorem OMA.solution : type_of% @OMA.S_mo_333425.main := by
  constructor
  · intro p
    simp [flow, AddCircle.coe_period]
  · intro p t ht heq
    have h1 : (t : AngleCircle) = 0 := by
      have := congr_arg Prod.fst heq
      dsimp only [flow] at this
      exact add_eq_left.mp this
    have h2 : ((Real.sqrt 2 * t : ℝ) : AngleCircle) = 0 := by
      have := congr_arg Prod.snd heq
      dsimp only [flow] at this
      exact add_eq_left.mp this
    rw [AddCircle.coe_eq_zero_iff] at h1 h2
    rcases h1 with ⟨m, hm⟩
    rcases h2 with ⟨n, hn⟩
    simp only [zsmul_eq_mul, mul_one] at hm hn
    have hm0 : (m : ℝ) ≠ 0 := by linarith
    have hm0z : m ≠ 0 := by exact_mod_cast hm0
    have hrat : (((n : ℚ) / (m : ℚ) : ℚ) : ℝ) = Real.sqrt 2 := by
      push_cast
      rw [div_eq_iff hm0]
      rw [← hm] at hn
      linarith
    exact irrational_sqrt_two ⟨(n : ℚ) / (m : ℚ), hrat⟩
