import OMAStatements.S_mo_366411
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
Disproof for MathOverflow 366411: `f(x) = x ^ (-1/2)` is locally integrable on `ℝ`,
but `f(x) * f(x) = x⁻¹` for `x > 0` is not integrable on `[0, 1]`.
Credit: @yhay81
-/

open MeasureTheory Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366411.main) := by
  intro h
  let f : ℝ → ℝ := fun x => x ^ (-(1 / 2 : ℝ))
  have hf : LocallyIntegrable f volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    let M : ℝ := max R 0
    have hKM : K ⊆ Icc (-M) M := by
      intro x hx
      have hx' := hKR hx
      rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hx'
      exact ⟨by linarith [hx'.1, le_max_left R 0], by linarith [hx'.2, le_max_left R 0]⟩
    have hint : IntervalIntegrable f volume (-M) M :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))
    have hIcc : IntegrableOn f (Icc (-M) M) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [le_max_right R 0])).mp hint
    exact hIcc.mono_set hKM
  have hsq : LocallyIntegrable (fun x => f x * f x) volume := h f hf
  have hsqIcc : IntegrableOn (fun x => f x * f x) (Icc (0 : ℝ) 1) volume :=
    hsq.integrableOn_isCompact isCompact_Icc
  have hsqInt : IntervalIntegrable (fun x => f x * f x) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hsqIcc
  have hinvInt : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 := by
    rw [intervalIntegrable_iff] at hsqInt ⊢
    refine hsqInt.congr_fun ?_ measurableSet_uIoc
    intro x hx
    rw [uIoc_of_le zero_le_one] at hx
    show x ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)) = x⁻¹
    rw [← Real.rpow_add hx.1]
    have h1 : -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 := by norm_num
    rw [h1, Real.rpow_neg_one]
  rw [intervalIntegrable_inv_iff] at hinvInt
  rcases hinvInt with h01 | h0mem
  · norm_num at h01
  · exact h0mem (Set.left_mem_uIcc)
