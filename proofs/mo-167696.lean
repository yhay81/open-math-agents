import OMAStatements.S_mo_167696
import Mathlib

open OMA.S_mo_167696

theorem OMA.solution : type_of% @OMA.S_mo_167696.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r _
    unfold freeL2
    refine ⟨by simp, by simp; omega, by simp, fun k hk => if_neg hk⟩
  · intro g m b0 b1 b2 hb0 hb2 heq
    have hle : ((g - m - 1 : ℤ) : ℝ) ≤ b1 := by push_cast at heq ⊢; linarith
    refine ⟨hle, fun hdef => ?_⟩
    have h1 : (1 : ℝ) ≤ ((g - m - 1 : ℤ) : ℝ) := by exact_mod_cast (show 1 ≤ g - m - 1 by omega)
    exact ⟨by linarith, by linarith⟩
  · intro d
    exact ⟨by constructor <;> intro h <;> linarith,
      by constructor <;> intro h <;> linarith,
      by constructor <;> intro h <;> linarith,
      by norm_num⟩
  · intro r l d₁ d₂ hr hl hd
    have hb : (1 : ℝ) < 2 * (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    exact Real.rpow_lt_rpow_of_exponent_lt hb (mul_lt_mul_of_pos_right hd hl)
  · intro b1G b1H; ring
