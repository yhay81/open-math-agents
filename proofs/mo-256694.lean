import OMAStatements.S_mo_256694
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem OMA.solution : type_of% @OMA.S_mo_256694.main := by
  open MeasureTheory in
  intro r u φ f grad_u grad_φ hr
  dsimp only
  set B_r : Set (Fin 2 → ℝ) := {x | (x 0) ^ 2 + (x 1) ^ 2 < r ^ 2}
  set B_2r : Set (Fin 2 → ℝ) := {x | (x 0) ^ 2 + (x 1) ^ 2 < (2 * r) ^ 2}
  set sqNorm : (Fin 2 → ℝ) → ℝ := fun v => (v 0) ^ 2 + (v 1) ^ 2
  set dot2 : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun v w => v 0 * w 0 + v 1 * w 1
  intro hu_nn hφ_one hint1 hint2 hint3 hint4 hint5 hweak
  have hB_r_meas : MeasurableSet B_r := by
    have hcont : Continuous (fun x : Fin 2 → ℝ => (x 0) ^ 2 + (x 1) ^ 2) :=
      ((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)
    exact isOpen_lt hcont continuous_const |>.measurableSet
  have hB_2r_meas : MeasurableSet B_2r := by
    have hcont : Continuous (fun x : Fin 2 → ℝ => (x 0) ^ 2 + (x 1) ^ 2) :=
      ((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)
    exact isOpen_lt hcont continuous_const |>.measurableSet
  have hsub : B_r ⊆ B_2r := by
    intro x hx
    simp only [B_r, B_2r, Set.mem_setOf_eq] at hx ⊢
    nlinarith
  have hyoung : ∀ x ∈ B_2r,
      -(2 * φ x * u x * dot2 (grad_u x) (grad_φ x)) ≤
      (1 / 2 : ℝ) * (φ x ^ 2 * sqNorm (grad_u x)) +
      2 * (u x ^ 2 * sqNorm (grad_φ x)) := by
    intro x _
    simp only [sqNorm, dot2]
    nlinarith [sq_nonneg (φ x * grad_u x 0 + 2 * u x * grad_φ x 0),
      sq_nonneg (φ x * grad_u x 1 + 2 * u x * grad_φ x 1)]
  have hcross_bound :
      -(∫ x in B_2r, 2 * φ x * u x * dot2 (grad_u x) (grad_φ x)) ≤
      (1 / 2 : ℝ) * (∫ x in B_2r, φ x ^ 2 * sqNorm (grad_u x)) +
      2 * (∫ x in B_2r, u x ^ 2 * sqNorm (grad_φ x)) := by
    rw [← integral_neg]
    have hle := setIntegral_mono_on hint2.neg
      ((hint1.const_mul (1 / 2 : ℝ)).add (hint3.const_mul 2)) hB_2r_meas hyoung
    simp only [Pi.neg_apply, Pi.add_apply] at hle
    rw [integral_add (hint1.const_mul _) (hint3.const_mul _),
      integral_const_mul, integral_const_mul] at hle
    exact hle
  have hrhs_bound :
      ∫ x in B_2r, -(f (u x) * u x * φ x ^ 2) ≤
      ∫ x in B_2r, |f (u x)| * u x * φ x ^ 2 := by
    refine setIntegral_mono_on hint5 hint4 hB_2r_meas (fun x hx => ?_)
    have h1 : -f (u x) ≤ |f (u x)| := neg_le_abs (f (u x))
    have h2 : 0 ≤ u x * φ x ^ 2 := mul_nonneg (hu_nn x hx) (sq_nonneg _)
    have := mul_le_mul_of_nonneg_right h1 h2
    linarith
  have hB2r_bound :
      ∫ x in B_2r, φ x ^ 2 * sqNorm (grad_u x) ≤
      4 * (∫ x in B_2r, u x ^ 2 * sqNorm (grad_φ x)) +
      2 * (∫ x in B_2r, |f (u x)| * u x * φ x ^ 2) := by
    linarith
  have hBr_le_B2r :
      ∫ x in B_r, sqNorm (grad_u x) ≤ ∫ x in B_2r, φ x ^ 2 * sqNorm (grad_u x) := by
    have heq : ∫ x in B_r, sqNorm (grad_u x) = ∫ x in B_r, φ x ^ 2 * sqNorm (grad_u x) := by
      refine setIntegral_congr_fun hB_r_meas (fun x hx => ?_)
      rw [hφ_one x hx, one_pow, one_mul]
    rw [heq]
    refine setIntegral_mono_set hint1 ?_ (Filter.Eventually.of_forall hsub)
    filter_upwards with x
    simp only [sqNorm]
    positivity
  linarith
