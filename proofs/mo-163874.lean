import OMAStatements.S_mo_163874
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_163874.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X _ μ f p B hp hB hbound hint2 hintp
    have hp_pos : 0 < p := by linarith
    have hpt : ∀ x : X, |f x| ^ p ≤ B ^ (p - 2) * |f x| ^ 2 := by
      intro x
      by_cases hfx : |f x| = 0
      · rw [hfx, Real.zero_rpow hp_pos.ne']
        simp
      · have hfx_pos : 0 < |f x| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hfx)
        have hsplit : |f x| ^ p = |f x| ^ (p - 2) * |f x| ^ (2 : ℝ) := by
          rw [← Real.rpow_add hfx_pos]
          congr 1; ring
        rw [hsplit, Real.rpow_two]
        have hle : |f x| ^ (p - 2) ≤ B ^ (p - 2) :=
          Real.rpow_le_rpow hfx_pos.le (hbound x) (by linarith)
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    have hint_le : ∫ x, |f x| ^ p ∂μ ≤ B ^ (p - 2) * ∫ x, |f x| ^ 2 ∂μ := by
      rw [← MeasureTheory.integral_const_mul]
      exact MeasureTheory.integral_mono hintp (hint2.const_mul _) hpt
    have hI2_nonneg : 0 ≤ ∫ x, |f x| ^ 2 ∂μ :=
      MeasureTheory.integral_nonneg (fun x => sq_nonneg _)
    have hIp_nonneg : 0 ≤ ∫ x, |f x| ^ p ∂μ :=
      MeasureTheory.integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) _)
    have hpow := Real.rpow_le_rpow hIp_nonneg hint_le (by positivity : (0 : ℝ) ≤ 1 / p)
    refine hpow.trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg hB _) hI2_nonneg,
      ← Real.rpow_mul hB, ← Real.rpow_mul hI2_nonneg, mul_comm]
    congr 1
    · congr 1; field_simp [hp_pos.ne']
    · congr 1; field_simp [hp_pos.ne']
  · intro M C t hM hC ht
    have ht_pos : 0 < t := by linarith
    constructor
    · rw [show (1 - 2 / 3 : ℝ) = 1 / 3 by norm_num,
        Real.mul_rpow hC (Real.rpow_nonneg ht_pos.le _),
        ← Real.rpow_mul ht_pos.le]
      rw [show (-(3 / 2 : ℝ)) * (1 / 3 : ℝ) = -(1 / 2 : ℝ) by norm_num]
      ring
    · rw [show (2 / 4 : ℝ) = 1 / 2 by norm_num,
        show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
        Real.mul_rpow hC (Real.rpow_nonneg ht_pos.le _),
        ← Real.rpow_mul ht_pos.le]
      rw [show (-(3 / 2 : ℝ)) * (1 / 2 : ℝ) = -(3 / 4 : ℝ) by norm_num]
      ring
  · have hint : ∀ R : ℝ, 1 ≤ R →
        ∫ t in (1 : ℝ)..R, (t ^ (-(3 / 4 : ℝ))) ^ 2 = 2 - 2 * R ^ (-(1 / 2 : ℝ)) := by
      intro R hR
      have hd : ∀ t ∈ Set.uIcc (1 : ℝ) R,
          HasDerivAt (fun s : ℝ => -(2 : ℝ) * s ^ (-(1 / 2 : ℝ))) ((t ^ (-(3 / 4 : ℝ))) ^ 2) t := by
        intro t ht
        rw [Set.uIcc_of_le hR] at ht
        have ht_pos : 0 < t := lt_of_lt_of_le one_pos ht.1
        have hr := (hasDerivAt_id t).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl ht_pos.ne')
        have hm := hr.const_mul (-(2 : ℝ))
        refine hm.congr_deriv ?_
        rw [← Real.rpow_natCast (t ^ (-(3 / 4 : ℝ))) 2, ← Real.rpow_mul ht_pos.le]
        have he1 : (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) := by norm_num
        have he2 : (-(3 / 4 : ℝ)) * ((2 : ℕ) : ℝ) = -(3 / 2 : ℝ) := by norm_num
        rw [he1, he2]
        dsimp only [id_eq]
        ring
      have hc : ContinuousOn (fun t : ℝ => (t ^ (-(3 / 4 : ℝ))) ^ 2) (Set.uIcc (1 : ℝ) R) := by
        rw [Set.uIcc_of_le hR]
        refine ContinuousOn.pow ?_ 2
        exact ContinuousOn.rpow_const continuousOn_id
          (fun t ht => Or.inl (ne_of_gt (lt_of_lt_of_le one_pos ht.1)))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
      rw [Real.one_rpow] at hftc
      linarith
    refine ⟨hint, ?_⟩
    have htend0 : Filter.Tendsto (fun R : ℝ => R ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have htend2 : Filter.Tendsto (fun R : ℝ => 2 - 2 * R ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds 2) := by
      have h1 := tendsto_const_nhds (x := (2 : ℝ)) |>.sub (htend0.const_mul 2)
      simpa using h1
    refine htend2.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
    exact (hint R hR).symm
