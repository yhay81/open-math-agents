import OMAStatements.S_mo_270154
import Mathlib.Tactic.Linarith

theorem OMA.solution : type_of% @OMA.S_mo_270154.main := by
  intro H _ _ D S a
  refine ⟨?_, ?_⟩
  · have hdecomp : (D + S) * a - a * (D + S) = (D * a - a * D) + (S * a - a * S) := by
      simp only [add_mul, mul_add]
      abel
    rw [hdecomp]
    have h1 : ‖(D * a - a * D) + (S * a - a * S)‖ ≤ ‖D * a - a * D‖ + ‖S * a - a * S‖ :=
      norm_add_le _ _
    have h2 : ‖S * a - a * S‖ ≤ ‖S * a‖ + ‖a * S‖ := norm_sub_le _ _
    have h3 : ‖S * a‖ ≤ ‖S‖ * ‖a‖ := ContinuousLinearMap.opNorm_comp_le S a
    have h4 : ‖a * S‖ ≤ ‖a‖ * ‖S‖ := ContinuousLinearMap.opNorm_comp_le a S
    linarith
  · intro hD hS t x y
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, hD x y, hS x y]
