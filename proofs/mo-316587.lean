import OMAStatements.S_mo_316587
import Mathlib

namespace OMA.P_mo_316587

open OMA.S_mo_316587

end OMA.P_mo_316587

open OMA.P_mo_316587 OMA.S_mo_316587 in
theorem OMA.solution : type_of% @OMA.S_mo_316587.main := by
  intro w₁ w₂ p₁ sig c cZ k k₁ k₂ m lvl z M n φ₁ φ₂
  refine ⟨⟨?_, ?_, ?_⟩, fun hp => by omega, ⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · fin_cases w₁ <;> decide
  · fin_cases w₁ <;> fin_cases w₂ <;> decide
  · intro hw; subst hw; fin_cases w₂ <;> decide
  · unfold csShift; simp
  · unfold csShift
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  · unfold csShift
    rw [norm_mul]
    have hnorm : ‖Complex.exp (2 * Real.pi * Complex.I * ((c / 24 * (k : ℝ) : ℝ) : ℂ))‖ = 1 := by
      have : (2 * (Real.pi : ℂ) * Complex.I * ((c / 24 * (k : ℝ) : ℝ) : ℂ)) =
          ((2 * Real.pi * (c / 24 * (k : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hnorm, one_mul]
  · unfold csShift
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (((cZ : ℝ) / 24 * ((24 * m : ℤ) : ℝ) : ℝ) : ℂ) =
        ((cZ * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  · unfold su2C; norm_num
  · intro hlvl
    unfold su2C
    have hpos : (0 : ℝ) < (lvl : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden : (0 : ℝ) < (lvl : ℝ) + 2 := by linarith
    constructor
    · positivity
    · rw [div_lt_iff₀ hden]; linarith
  · refine ⟨fun x => (φ₁ x)⁻¹ * φ₂ x, fun x => by simp, ?_⟩
    intro g hg
    funext x
    have hx := hg x
    have := congrArg (fun h => (φ₁ x)⁻¹ * h) hx
    simpa [mul_assoc] using this.symm
