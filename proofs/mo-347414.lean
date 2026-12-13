import OMAStatements.S_mo_347414
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace OMA.P_mo_347414

open Filter Topology

private lemma abs_exp_sub_one_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.exp t - 1| ≤ 2 * |t| := by
  have ht_le : t ≤ 1 / 2 := (abs_le.mp ht).2
  have ht_ge : -(1 / 2) ≤ t := (abs_le.mp ht).1
  have hlow : -2 * |t| ≤ Real.exp t - 1 := by
    have h1 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
    have h2 : -|t| ≤ t := neg_abs_le t
    have h3 : 0 ≤ |t| := abs_nonneg t
    linarith
  have hhigh : Real.exp t - 1 ≤ 2 * |t| := by
    have h1 : -t + 1 ≤ Real.exp (-t) := Real.add_one_le_exp (-t)
    have hpos : 0 < 1 - t := by linarith
    have hexp : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hmul : Real.exp t * (1 - t) ≤ 1 := by
      calc Real.exp t * (1 - t)
          ≤ Real.exp t * Real.exp (-t) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos t).le
        _ = 1 := hexp
    have hle : Real.exp t - 1 ≤ t / (1 - t) := by
      have hdiv : Real.exp t ≤ 1 / (1 - t) := (le_div_iff₀ hpos).mpr hmul
      have : 1 / (1 - t) - 1 = t / (1 - t) := by field_simp [hpos.ne']; ring
      linarith
    have hfrac : t / (1 - t) ≤ 2 * |t| := by
      rw [div_le_iff₀ hpos]
      have h1t : 1 / 2 ≤ 1 - t := by linarith
      have ht_abs : t ≤ |t| := le_abs_self t
      nlinarith [abs_nonneg t]
    linarith
  exact abs_le.mpr ⟨by linarith, hhigh⟩

private lemma deriv_conformalLogFactor (n : ℕ) :
    deriv (OMA.S_mo_347414.conformalLogFactor n) =
      fun x => ((n : ℝ) + 1) * Real.cos ((((n : ℝ) + 1) ^ 2) * x) := by
  ext x
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => (((n : ℝ) + 1) ^ 2) * t) (((n : ℝ) + 1) ^ 2) x := by
    simpa using (hasDerivAt_id x).const_mul (((n : ℝ) + 1) ^ 2)
  have h2 : HasDerivAt (fun t : ℝ => Real.sin ((((n : ℝ) + 1) ^ 2) * t))
      (Real.cos ((((n : ℝ) + 1) ^ 2) * x) * (((n : ℝ) + 1) ^ 2)) x :=
    h1.sin
  have h3 := h2.const_mul (1 / ((n : ℝ) + 1))
  have h4 : HasDerivAt (OMA.S_mo_347414.conformalLogFactor n)
      (((n : ℝ) + 1) * Real.cos ((((n : ℝ) + 1) ^ 2) * x)) x := by
    refine h3.congr_deriv ?_
    field_simp
  exact h4.deriv

private lemma deriv_deriv_conformalLogFactor (n : ℕ) (x : ℝ) :
    deriv (deriv (OMA.S_mo_347414.conformalLogFactor n)) x =
      -(((n : ℝ) + 1) ^ 3) * Real.sin ((((n : ℝ) + 1) ^ 2) * x) := by
  rw [deriv_conformalLogFactor n]
  have h1 : HasDerivAt (fun t : ℝ => (((n : ℝ) + 1) ^ 2) * t) (((n : ℝ) + 1) ^ 2) x := by
    simpa using (hasDerivAt_id x).const_mul (((n : ℝ) + 1) ^ 2)
  have h2 : HasDerivAt (fun t : ℝ => Real.cos ((((n : ℝ) + 1) ^ 2) * t))
      (-Real.sin ((((n : ℝ) + 1) ^ 2) * x) * (((n : ℝ) + 1) ^ 2)) x :=
    h1.cos
  have h3 := h2.const_mul ((n : ℝ) + 1)
  have h4 : HasDerivAt (fun t : ℝ => ((n : ℝ) + 1) * Real.cos ((((n : ℝ) + 1) ^ 2) * t))
      (-(((n : ℝ) + 1) ^ 3) * Real.sin ((((n : ℝ) + 1) ^ 2) * x)) x := by
    refine h3.congr_deriv ?_
    ring
  exact h4.deriv

end OMA.P_mo_347414

theorem OMA.solution : type_of% @OMA.S_mo_347414.main := by
  open Filter Topology in
  refine ⟨?_, ?_, ?_⟩
  · intro X d d_seq D ε hD hd_nonneg hd_le hbounds hε δ hδ
    have hD1 : 0 < D + 1 := by linarith
    have hε' := Metric.tendsto_atTop.mp hε (δ / (D + 1)) (div_pos hδ hD1)
    rcases hε' with ⟨N, hN⟩
    refine ⟨N, fun n hn x y => ?_⟩
    have hεn : |ε n| < δ / (D + 1) := by
      simpa [Real.dist_eq] using hN n hn
    have hb := hbounds n x y
    have hdiff : |d_seq n x y - d x y| ≤ |ε n| * d x y := by
      have h1 : -(|ε n| * d x y) ≤ d_seq n x y - d x y := by
        have : -|ε n| ≤ ε n := neg_abs_le (ε n)
        have : ε n ≤ |ε n| := le_abs_self (ε n)
        nlinarith [hb.1, hd_nonneg x y]
      have h2 : d_seq n x y - d x y ≤ |ε n| * d x y := by
        have : ε n ≤ |ε n| := le_abs_self (ε n)
        nlinarith [hb.2, hd_nonneg x y]
      exact abs_le.mpr ⟨h1, h2⟩
    have hleD : |ε n| * d x y ≤ |ε n| * D :=
      mul_le_mul_of_nonneg_left (hd_le x y) (abs_nonneg _)
    have hlt : |ε n| * D < δ := by
      calc |ε n| * D ≤ |ε n| * (D + 1) := by nlinarith [abs_nonneg (ε n)]
        _ < (δ / (D + 1)) * (D + 1) := mul_lt_mul_of_pos_right hεn hD1
        _ = δ := div_mul_cancel₀ δ hD1.ne'
    linarith
  · intro δ hδ
    let η : ℝ := min δ 1
    have hη : 0 < η := lt_min hδ one_pos
    refine ⟨Nat.ceil (4 / η) + 1, fun n hn x => ?_⟩
    have hn1 : (4 / η : ℝ) < (n : ℝ) + 1 := by
      have hceil : 4 / η ≤ (Nat.ceil (4 / η) : ℝ) := Nat.le_ceil (4 / η)
      have hle : (Nat.ceil (4 / η) + 1 : ℕ) ≤ n := hn
      have hcast : ((Nat.ceil (4 / η) : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hle
      linarith
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h4 : 4 / ((n : ℝ) + 1) < η := (div_lt_iff₀ hpos).mpr ((div_lt_iff₀ hη).mp hn1 |> fun h => by linarith)
    have hsin : |Real.sin ((((n : ℝ) + 1) ^ 2) * x)| ≤ 1 := Real.abs_sin_le_one _
    have hu : |2 * OMA.S_mo_347414.conformalLogFactor n x| ≤ 2 / ((n : ℝ) + 1) := by
      unfold OMA.S_mo_347414.conformalLogFactor
      rw [show 2 * (1 / ((n : ℝ) + 1) * Real.sin ((((n : ℝ) + 1) ^ 2) * x)) =
          (2 / ((n : ℝ) + 1)) * Real.sin ((((n : ℝ) + 1) ^ 2) * x) by ring]
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 / ((n : ℝ) + 1) by positivity)]
      calc (2 / ((n : ℝ) + 1)) * |Real.sin ((((n : ℝ) + 1) ^ 2) * x)|
          ≤ (2 / ((n : ℝ) + 1)) * 1 := mul_le_mul_of_nonneg_left hsin (by positivity)
        _ = 2 / ((n : ℝ) + 1) := mul_one _
    have h2eq : 2 * (2 / ((n : ℝ) + 1)) = 4 / ((n : ℝ) + 1) := by ring
    have hle_half : |2 * OMA.S_mo_347414.conformalLogFactor n x| ≤ 1 / 2 := by
      have hη1 : η ≤ 1 := min_le_right δ 1
      linarith
    have hexp := OMA.P_mo_347414.abs_exp_sub_one_le hle_half
    have hηδ : η ≤ δ := min_le_left δ 1
    linarith
  · intro M
    let B : ℝ := max M 0 * Real.exp 2
    refine ⟨Nat.ceil B + 1, fun n hn => ?_⟩
    have hn1 : B < (n : ℝ) + 1 := by
      have hceil : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
      have hcast : ((Nat.ceil B : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1le : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hsq : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have hcube : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 3 := by
      have : ((n : ℝ) + 1) ^ 3 = ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) := by ring
      nlinarith
    constructor
    · refine ⟨Real.pi / (2 * ((n : ℝ) + 1) ^ 2), ?_⟩
      unfold OMA.S_mo_347414.conformalGaussCurvature
      rw [OMA.P_mo_347414.deriv_deriv_conformalLogFactor]
      unfold OMA.S_mo_347414.conformalLogFactor
      have harg : (((n : ℝ) + 1) ^ 2) * (Real.pi / (2 * ((n : ℝ) + 1) ^ 2)) = Real.pi / 2 := by
        field_simp
      rw [harg, Real.sin_pi_div_two, mul_one, mul_one]
      have hexp_ge : Real.exp (-2) ≤ Real.exp (-2 * (1 / ((n : ℝ) + 1))) := by
        apply Real.exp_le_exp.mpr
        have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one hpos).mpr h1le
        linarith
      have hval : -Real.exp (-2 * (1 / ((n : ℝ) + 1))) * -(((n : ℝ) + 1) ^ 3) =
          Real.exp (-2 * (1 / ((n : ℝ) + 1))) * (((n : ℝ) + 1) ^ 3) := by ring
      rw [hval]
      have hstep1 : Real.exp (-2) * ((n : ℝ) + 1) ≤
          Real.exp (-2 * (1 / ((n : ℝ) + 1))) * (((n : ℝ) + 1) ^ 3) :=
        mul_le_mul hexp_ge hcube hpos.le (Real.exp_pos _).le
      have hstep2 : max M 0 < Real.exp (-2) * ((n : ℝ) + 1) := by
        have hmul := mul_lt_mul_of_pos_left hn1 (Real.exp_pos (-2))
        have hcancel : Real.exp (-2) * B = max M 0 := by
          dsimp only [B]
          rw [mul_comm (max M 0), ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        linarith
      have hM : M ≤ max M 0 := le_max_left M 0
      linarith
    · refine ⟨-(Real.pi / (2 * ((n : ℝ) + 1) ^ 2)), ?_⟩
      unfold OMA.S_mo_347414.conformalGaussCurvature
      rw [OMA.P_mo_347414.deriv_deriv_conformalLogFactor]
      unfold OMA.S_mo_347414.conformalLogFactor
      have harg : (((n : ℝ) + 1) ^ 2) * -(Real.pi / (2 * ((n : ℝ) + 1) ^ 2)) = -(Real.pi / 2) := by
        field_simp
      rw [harg, Real.sin_neg, Real.sin_pi_div_two]
      have hval : -Real.exp (-2 * (1 / ((n : ℝ) + 1) * -1)) * (-(((n : ℝ) + 1) ^ 3) * -1) =
          -(Real.exp (2 / ((n : ℝ) + 1)) * (((n : ℝ) + 1) ^ 3)) := by
        have harg2 : -2 * (1 / ((n : ℝ) + 1) * -1) = 2 / ((n : ℝ) + 1) := by ring
        rw [harg2]
        ring
      rw [hval]
      have hexp_ge : 1 ≤ Real.exp (2 / ((n : ℝ) + 1)) := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by positivity)
      have hstep1 : (n : ℝ) + 1 ≤ Real.exp (2 / ((n : ℝ) + 1)) * (((n : ℝ) + 1) ^ 3) := by
        calc (n : ℝ) + 1 = 1 * ((n : ℝ) + 1) := (one_mul _).symm
          _ ≤ Real.exp (2 / ((n : ℝ) + 1)) * (((n : ℝ) + 1) ^ 3) :=
              mul_le_mul hexp_ge hcube hpos.le (Real.exp_pos _).le
      have hB_ge : max M 0 ≤ B := by
        dsimp only [B]
        have h1e : 1 ≤ Real.exp 2 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
        nlinarith [le_max_right M 0]
      have hM : M ≤ max M 0 := le_max_left M 0
      linarith
