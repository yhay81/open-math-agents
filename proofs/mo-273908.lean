import OMAStatements.S_mo_273908
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_273908.main := by
  constructor
  · intro E _ _ n p A B hn hp
    have hexpand : (fun t : ℝ => (n : ℝ) + ‖A + t • B‖ ^ 2) =
        fun t : ℝ => (n : ℝ) + ‖A‖ ^ 2 + 2 * inner ℝ A B * t + ‖B‖ ^ 2 * t ^ 2 := by
      ext t
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hinner_deriv : HasDerivAt (fun t : ℝ => (n : ℝ) + ‖A + t • B‖ ^ 2)
        (2 * inner ℝ A B) 0 := by
      rw [hexpand]
      have h1 : HasDerivAt (fun t : ℝ => (n : ℝ) + ‖A‖ ^ 2 + 2 * inner ℝ A B * t)
          (2 * inner ℝ A B) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => 2 * inner ℝ A B * t) (2 * inner ℝ A B) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * inner ℝ A B)
        exact hlin.const_add ((n : ℝ) + ‖A‖ ^ 2)
      have h2 : HasDerivAt (fun t : ℝ => ‖B‖ ^ 2 * t ^ 2) 0 0 := by
        have hp2 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖B‖ ^ 2)
        simpa using hp2
      have hsum := h1.fun_add h2
      simpa using hsum
    have hpos : (n : ℝ) + ‖A + (0 : ℝ) • B‖ ^ 2 ≠ 0 := by
      have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hnn : 0 ≤ ‖A + (0 : ℝ) • B‖ ^ 2 := sq_nonneg _
      linarith
    have hrpow := hinner_deriv.rpow_const (p := p / 2) (Or.inl hpos)
    have hmul := hrpow.const_mul (1 / p)
    have hval : (1 / p) * (2 * inner ℝ A B * (p / 2) *
        ((n : ℝ) + ‖A + (0 : ℝ) • B‖ ^ 2) ^ (p / 2 - 1)) =
        ((n : ℝ) + ‖A‖ ^ 2) ^ (p / 2 - 1) * inner ℝ A B := by
      simp only [zero_smul, add_zero]
      field_simp [ne_of_gt hp]
    rwa [hval] at hmul
  · intro E _ _ x w hx
    have hxx : inner ℝ x x = 1 := by
      rw [real_inner_self_eq_norm_sq, hx, one_pow]
    constructor
    · intro horth
      set v : E := w - (inner ℝ w x) • x
      have hxv : inner ℝ x v = 0 := by
        simp only [v, inner_sub_right, inner_smul_right, hxx, mul_one, real_inner_comm x w, sub_self]
      have hwv : inner ℝ w v = 0 := horth v hxv
      have hvv : inner ℝ v v = 0 := by
        calc
          inner ℝ v v = inner ℝ w v - inner ℝ w x * inner ℝ x v := by
            simp only [v, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
          _ = 0 := by rw [hwv, hxv, mul_zero, sub_zero]
      have hv0 : v = 0 := inner_self_eq_zero.mp hvv
      exact sub_eq_zero.mp hv0
    · intro hw v hxv
      rw [hw, inner_smul_left, RCLike.conj_to_real, hxv, mul_zero]
