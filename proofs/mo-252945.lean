import OMAStatements.S_mo_252945
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open OMA.S_mo_252945 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_252945.main := by
  intro H _ _ _ _ P _ h2
  dsimp only
  let μ : H := ∫ x, x ∂P
  have h1 : Integrable (fun x : H => x) P := h2.integrable one_le_two
  have hsub : Integrable (fun x : H => μ - x) P := (integrable_const μ).sub h1
  have hsq : Integrable (fun x : H => ‖x - μ‖ ^ 2) P :=
    (h2.sub (memLp_const μ)).norm.integrable_sq
  have hid : ∀ p : H, ∫ x, ‖p - x‖ ^ 2 ∂P = (∫ x, ‖x - μ‖ ^ 2 ∂P) + ‖p - μ‖ ^ 2 := by
    intro p
    have hpt : ∀ x : H, ‖p - x‖ ^ 2 =
        ‖x - μ‖ ^ 2 + ‖p - μ‖ ^ 2 + 2 * @inner ℝ H _ (p - μ) (μ - x) := by
      intro x
      have hdecomp : p - x = (p - μ) + (μ - x) := by abel
      rw [hdecomp, norm_add_sq_real, norm_sub_rev μ x]
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
    have hcross_int : Integrable (fun x : H => 2 * @inner ℝ H _ (p - μ) (μ - x)) P :=
      ((innerSL ℝ (p - μ)).integrable_comp hsub).const_mul 2
    have hcross_zero : ∫ x, 2 * @inner ℝ H _ (p - μ) (μ - x) ∂P = 0 := by
      rw [integral_const_mul]
      have hcomm : ∫ x, @inner ℝ H _ (p - μ) (μ - x) ∂P =
          @inner ℝ H _ (p - μ) (∫ x, (μ - x) ∂P) :=
        (innerSL ℝ (p - μ)).integral_comp_comm hsub
      rw [hcomm, integral_sub (integrable_const μ) h1, integral_const]
      simp [μ]
    have hsqc : Integrable (fun x : H => ‖x - μ‖ ^ 2 + ‖p - μ‖ ^ 2) P :=
      hsq.add (integrable_const _)
    rw [integral_add hsqc hcross_int,
        integral_add hsq (integrable_const _), integral_const, hcross_zero]
    simp
  refine ⟨hid, fun p => ?_⟩
  constructor
  · intro hmin
    have hle := hmin μ
    rw [hid p, hid μ, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hle
    have hnorm0 : ‖p - μ‖ ^ 2 ≤ 0 := by linarith
    have hnorm : ‖p - μ‖ = 0 := by nlinarith [norm_nonneg (p - μ)]
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm)
  · rintro rfl q
    rw [hid μ, hid q, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    linarith [sq_nonneg ‖q - μ‖]
