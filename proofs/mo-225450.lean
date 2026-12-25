import OMAStatements.S_mo_225450
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_225450.main := by
  intro P s i j v hi hj hv c d hcd
  refine ⟨∏ p ∈ s, (j p : ℚ) / i p, ?_, rfl, ?_⟩
  · exact Finset.prod_pos (fun p _ => div_pos (by exact_mod_cast hj p) (by exact_mod_cast hi p))
  · have hpi : (∏ p ∈ s, (i p : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun p _ => by exact_mod_cast (hi p).ne')
    have hpv : (∏ p ∈ s, v p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun p _ => (hv p).ne')
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hcd
    have hcancel : c * (∏ p ∈ s, (j p : ℝ)) = d * (∏ p ∈ s, (i p : ℝ)) := by
      have : (c * (∏ p ∈ s, (j p : ℝ))) * (∏ p ∈ s, v p) =
          (d * (∏ p ∈ s, (i p : ℝ))) * (∏ p ∈ s, v p) := by linarith
      exact mul_right_cancel₀ hpv this
    push_cast
    rw [Finset.prod_div_distrib]
    field_simp [hpi]
    linarith
