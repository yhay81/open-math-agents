import OMAStatements.S_mo_409443
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Proof of the explicit 1D Caccioppoli estimate:
1. Pointwise on `[-R, R]`, using `0 < λ ≤ a(x) ≤ Λ`, `c(x) ≥ 0`, and
   `0 ≤ (λ η u' + 2 a η' u)²`, we have
   `(λ / 2) η² (u')² ≤ (a u' (2 η η' u + η² u') + c η² u²) + (2 Λ² / λ) (η')² u²`.
2. Integrating over `[-R, R]` and using the weak equation (`= 0`) gives
   `∫_{-R}^R η² (u')² ≤ (4 Λ² / λ²) ∫_{-R}^R (η')² u²`.
3. Splitting `[-R, R]` at `-r` and `r`, using `η = 1` and `η' = 0` on `[-r, r]`, and
   `(η')² ≤ 1 / (R - r)²` on `[-R, -r]` and `[r, R]` gives the Caccioppoli bound.
-/

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_409443.main := by
  intro r R lam Lam a c u u' η η' hr hrR hlam hlamLam hac hη_in hη'_bd
    ha_c hc_c hu_c hu'_c hη_c hη'_c hweak
  have hR_pos : 0 < R := hr.trans hrR
  have hnegR_le_R : -R ≤ R := by linarith
  have hnegR_le_negr : -R ≤ -r := by linarith
  have hnegr_le_r : -r ≤ r := by linarith
  have hr_le_R : r ≤ R := le_of_lt hrR
  have hRr_pos : 0 < R - r := by linarith
  let L : ℝ → ℝ := fun x => (lam / 2) * ((η x) ^ 2 * (u' x) ^ 2)
  let W : ℝ → ℝ := fun x =>
    a x * u' x * (2 * η x * η' x * u x + (η x) ^ 2 * u' x) + c x * u x * ((η x) ^ 2 * u x)
  let G : ℝ → ℝ := fun x => (2 * Lam ^ 2 / lam) * ((η' x) ^ 2 * (u x) ^ 2)
  have hpt : ∀ x ∈ Set.Icc (-R) R, L x ≤ W x + G x := by
    intro x hx
    obtain ⟨hla, haL, hc0⟩ := hac x hx
    have hsq : 0 ≤ (lam * η x * u' x + 2 * a x * η' x * u x) ^ 2 := sq_nonneg _
    have hc_term : 0 ≤ c x * u x * ((η x) ^ 2 * u x) := by
      have : c x * u x * ((η x) ^ 2 * u x) = c x * (η x) ^ 2 * (u x) ^ 2 := by ring
      rw [this]
      exact mul_nonneg (mul_nonneg hc0 (sq_nonneg _)) (sq_nonneg _)
    have ha_sq : (a x) ^ 2 ≤ Lam ^ 2 := by nlinarith
    have hmul : 2 * lam * L x ≤ 2 * lam * (W x + G x) := by
      have hG : 2 * lam * G x = 4 * Lam ^ 2 * ((η' x) ^ 2 * (u x) ^ 2) := by
        dsimp only [G]
        field_simp [ne_of_gt hlam]
        ring
      have h1 : lam * (η x ^ 2 * u' x ^ 2) ≤ a x * (η x ^ 2 * u' x ^ 2) :=
        mul_le_mul_of_nonneg_right hla (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have h2 : a x ^ 2 * (η' x ^ 2 * u x ^ 2) ≤ Lam ^ 2 * (η' x ^ 2 * u x ^ 2) :=
        mul_le_mul_of_nonneg_right ha_sq (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have h3 : 0 ≤ 2 * lam * (c x * u x * (η x ^ 2 * u x)) := mul_nonneg (by linarith) hc_term
      have h4 : 2 * lam * (a x * u' x * (2 * η x * η' x * u x + η x ^ 2 * u' x)) +
          4 * a x ^ 2 * (η' x ^ 2 * u x ^ 2) - 2 * lam * (lam / 2 * (η x ^ 2 * u' x ^ 2)) =
          (lam * η x * u' x + 2 * a x * η' x * u x) ^ 2 +
            2 * lam * ((a x - lam) * (η x ^ 2 * u' x ^ 2)) := by ring
      have h5 : 0 ≤ 2 * lam * ((a x - lam) * (η x ^ 2 * u' x ^ 2)) :=
        mul_nonneg (by linarith) (mul_nonneg (by linarith) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      dsimp only [L, W]
      rw [mul_add, hG]
      linarith [hsq, h2, h3, h4, h5]
    nlinarith
  have hL_int : IntervalIntegrable L volume (-R) R := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hnegR_le_R]
    exact continuousOn_const.mul ((hη_c.pow 2).mul (hu'_c.pow 2))
  have hW_int : IntervalIntegrable W volume (-R) R := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hnegR_le_R]
    exact ((ha_c.mul hu'_c).mul
      ((((continuousOn_const.mul hη_c).mul hη'_c).mul hu_c).add ((hη_c.pow 2).mul hu'_c))).add
      ((hc_c.mul hu_c).mul ((hη_c.pow 2).mul hu_c))
  have hG_int : IntervalIntegrable G volume (-R) R := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hnegR_le_R]
    exact continuousOn_const.mul ((hη'_c.pow 2).mul (hu_c.pow 2))
  have hmono : (∫ x in (-R)..R, L x) ≤ ∫ x in (-R)..R, (W x + G x) :=
    intervalIntegral.integral_mono_on hnegR_le_R hL_int (hW_int.add hG_int) hpt
  rw [intervalIntegral.integral_add hW_int hG_int, hweak, zero_add] at hmono
  have hL_eq : (∫ x in (-R)..R, L x) = (lam / 2) * ∫ x in (-R)..R, (η x) ^ 2 * (u' x) ^ 2 :=
    intervalIntegral.integral_const_mul _ _
  have hG_eq : (∫ x in (-R)..R, G x) = (2 * Lam ^ 2 / lam) * ∫ x in (-R)..R, (η' x) ^ 2 * (u x) ^ 2 :=
    intervalIntegral.integral_const_mul _ _
  rw [hL_eq, hG_eq] at hmono
  have hmain1 : (∫ x in (-R)..R, (η x) ^ 2 * (u' x) ^ 2) ≤
      (4 * Lam ^ 2 / lam ^ 2) * ∫ x in (-R)..R, (η' x) ^ 2 * (u x) ^ 2 := by
    have hmul : (lam / 2) * (∫ x in (-R)..R, (η x) ^ 2 * (u' x) ^ 2) ≤
        (lam / 2) * ((4 * Lam ^ 2 / lam ^ 2) * ∫ x in (-R)..R, (η' x) ^ 2 * (u x) ^ 2) := by
      have hcoef : (lam / 2) * (4 * Lam ^ 2 / lam ^ 2) = 2 * Lam ^ 2 / lam := by
        field_simp [ne_of_gt hlam]
        ring
      rw [← mul_assoc, hcoef]
      exact hmono
    exact le_of_mul_le_mul_left hmul (by linarith)
  have hηu'_cont : ContinuousOn (fun x => (η x) ^ 2 * (u' x) ^ 2) (Set.Icc (-R) R) :=
    (hη_c.pow 2).mul (hu'_c.pow 2)
  have hη'u_cont : ContinuousOn (fun x => (η' x) ^ 2 * (u x) ^ 2) (Set.Icc (-R) R) :=
    (hη'_c.pow 2).mul (hu_c.pow 2)
  have hsub1 : Set.Icc (-R) (-r) ⊆ Set.Icc (-R) R := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have hsub2 : Set.Icc (-r) r ⊆ Set.Icc (-R) R := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsub3 : Set.Icc r R ⊆ Set.Icc (-R) R := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have hsub12 : Set.Icc (-R) r ⊆ Set.Icc (-R) R := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have hlhs_le : (∫ x in (-r)..r, (u' x) ^ 2) ≤ ∫ x in (-R)..R, (η x) ^ 2 * (u' x) ^ 2 := by
    have h12 := intervalIntegral.integral_add_adjacent_intervals
      ((hηu'_cont.mono hsub1).intervalIntegrable_of_Icc (μ := volume) hnegR_le_negr)
      ((hηu'_cont.mono hsub2).intervalIntegrable_of_Icc (μ := volume) hnegr_le_r)
    have h123 := intervalIntegral.integral_add_adjacent_intervals
      ((hηu'_cont.mono hsub12).intervalIntegrable_of_Icc (μ := volume) (by linarith : -R ≤ r))
      ((hηu'_cont.mono hsub3).intervalIntegrable_of_Icc (μ := volume) hr_le_R)
    have hmid : (∫ x in (-r)..r, (η x) ^ 2 * (u' x) ^ 2) = ∫ x in (-r)..r, (u' x) ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hnegr_le_r] at hx
      rw [(hη_in x hx).1]
      ring
    have hnn1 : 0 ≤ ∫ x in (-R)..(-r), (η x) ^ 2 * (u' x) ^ 2 :=
      intervalIntegral.integral_nonneg hnegR_le_negr fun x _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hnn3 : 0 ≤ ∫ x in r..R, (η x) ^ 2 * (u' x) ^ 2 :=
      intervalIntegral.integral_nonneg hr_le_R fun x _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  have hrhs_le : (∫ x in (-R)..R, (η' x) ^ 2 * (u x) ^ 2) ≤
      (1 / (R - r) ^ 2) * ((∫ x in (-R)..(-r), (u x) ^ 2) + (∫ x in r..R, (u x) ^ 2)) := by
    have h12 := intervalIntegral.integral_add_adjacent_intervals
      ((hη'u_cont.mono hsub1).intervalIntegrable_of_Icc (μ := volume) hnegR_le_negr)
      ((hη'u_cont.mono hsub2).intervalIntegrable_of_Icc (μ := volume) hnegr_le_r)
    have h123 := intervalIntegral.integral_add_adjacent_intervals
      ((hη'u_cont.mono hsub12).intervalIntegrable_of_Icc (μ := volume) (by linarith : -R ≤ r))
      ((hη'u_cont.mono hsub3).intervalIntegrable_of_Icc (μ := volume) hr_le_R)
    have hmid0 : (∫ x in (-r)..r, (η' x) ^ 2 * (u x) ^ 2) = 0 := by
      have hEq : (∫ x in (-r)..r, (η' x) ^ 2 * (u x) ^ 2) = ∫ _ in (-r)..r, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le hnegr_le_r] at hx
        rw [(hη_in x hx).2]
        ring
      rw [hEq, intervalIntegral.integral_zero]
    have hpt_bd : ∀ x ∈ Set.Icc (-R) R, (η' x) ^ 2 * (u x) ^ 2 ≤ (1 / (R - r) ^ 2) * (u x) ^ 2 := by
      intro x hx
      have h1 : |η' x| ≤ 1 / (R - r) := hη'_bd x hx
      have hsq : (η' x) ^ 2 ≤ (1 / (R - r)) ^ 2 := by
        rw [← sq_abs (η' x)]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hsq' : (η' x) ^ 2 ≤ 1 / (R - r) ^ 2 := by
        simpa [div_pow] using hsq
      exact mul_le_mul_of_nonneg_right hsq' (sq_nonneg _)
    have hle1 : (∫ x in (-R)..(-r), (η' x) ^ 2 * (u x) ^ 2) ≤
        (1 / (R - r) ^ 2) * ∫ x in (-R)..(-r), (u x) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hnegR_le_negr
        (by apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hnegR_le_negr]; exact hη'u_cont.mono hsub1)
        (by apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hnegR_le_negr]; exact continuousOn_const.mul ((hu_c.mono hsub1).pow 2))
        (fun x hx => hpt_bd x (hsub1 hx))
    have hle3 : (∫ x in r..R, (η' x) ^ 2 * (u x) ^ 2) ≤
        (1 / (R - r) ^ 2) * ∫ x in r..R, (u x) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hr_le_R
        (by apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hr_le_R]; exact hη'u_cont.mono hsub3)
        (by apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hr_le_R]; exact continuousOn_const.mul ((hu_c.mono hsub3).pow 2))
        (fun x hx => hpt_bd x (hsub3 hx))
    linarith
  have hcoef_nn : 0 ≤ 4 * Lam ^ 2 / lam ^ 2 := by positivity
  have hcomb := mul_le_mul_of_nonneg_left hrhs_le hcoef_nn
  have hcoef_eq : (4 * Lam ^ 2 / lam ^ 2) * (1 / (R - r) ^ 2) =
      4 * Lam ^ 2 / (lam ^ 2 * (R - r) ^ 2) := by
    field_simp [ne_of_gt hlam, ne_of_gt hRr_pos]
  calc (∫ x in (-r)..r, (u' x) ^ 2)
      ≤ ∫ x in (-R)..R, (η x) ^ 2 * (u' x) ^ 2 := hlhs_le
    _ ≤ (4 * Lam ^ 2 / lam ^ 2) * ∫ x in (-R)..R, (η' x) ^ 2 * (u x) ^ 2 := hmain1
    _ ≤ (4 * Lam ^ 2 / lam ^ 2) * ((1 / (R - r) ^ 2) *
          ((∫ x in (-R)..(-r), (u x) ^ 2) + (∫ x in r..R, (u x) ^ 2))) := hcomb
    _ = (4 * Lam ^ 2 / (lam ^ 2 * (R - r) ^ 2)) *
          ((∫ x in (-R)..(-r), (u x) ^ 2) + (∫ x in r..R, (u x) ^ 2)) := by
      rw [← mul_assoc, hcoef_eq]
