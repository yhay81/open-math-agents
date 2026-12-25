import OMAStatements.S_mo_375731
import Mathlib

open OMA.S_mo_375731 Filter Topology

private lemma tendsto_arsinh_mul_div_log {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => Real.arsinh (a * t) / Real.log t) atTop (𝓝 1) := by
  have heq : ∀ᶠ t : ℝ in atTop,
      Real.arsinh (a * t) / Real.log t =
        1 + Real.log (a + Real.sqrt (t⁻¹ ^ 2 + a ^ 2)) / Real.log t := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans ht
    have hlog_ne : Real.log t ≠ 0 := (Real.log_pos ht).ne'
    have hsq : 1 + (a * t) ^ 2 = t ^ 2 * (t⁻¹ ^ 2 + a ^ 2) := by
      field_simp [ht_pos.ne']
    have hsqrt : Real.sqrt (1 + (a * t) ^ 2) = t * Real.sqrt (t⁻¹ ^ 2 + a ^ 2) := by
      rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq ht_pos.le]
    have harg : a * t + Real.sqrt (1 + (a * t) ^ 2) =
        t * (a + Real.sqrt (t⁻¹ ^ 2 + a ^ 2)) := by
      rw [hsqrt]; ring
    rw [Real.arsinh, harg, Real.log_mul ht_pos.ne' (by positivity), add_div, div_self hlog_ne]
  refine (Tendsto.congr' (heq.mono fun _ h => h.symm) ?_)
  have hlog_num : Tendsto (fun t : ℝ => Real.log (a + Real.sqrt (t⁻¹ ^ 2 + a ^ 2)))
      atTop (𝓝 (Real.log (a + Real.sqrt (0 ^ 2 + a ^ 2)))) := by
    refine ContinuousAt.tendsto (Real.continuousAt_log (by positivity)) |>.comp ?_
    refine tendsto_const_nhds.add (Real.continuous_sqrt.continuousAt.tendsto.comp ?_)
    exact (tendsto_inv_atTop_zero.pow 2).add tendsto_const_nhds
  have hdiv : Tendsto (fun t : ℝ => Real.log (a + Real.sqrt (t⁻¹ ^ 2 + a ^ 2)) / Real.log t)
      atTop (𝓝 0) := hlog_num.div_atTop Real.tendsto_log_atTop
  simpa using tendsto_const_nhds.add hdiv

private lemma tendsto_arsinh_mul_div_self {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => Real.arsinh (a * t) / t) atTop (𝓝 0) := by
  have hlog_div : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using isLittleO_log_rpow_atTop one_pos |>.tendsto_div_nhds_zero
  have hprod := (tendsto_arsinh_mul_div_log ha).mul hlog_div
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have hlog_ne : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  field_simp [hlog_ne]

theorem OMA.solution : type_of% @OMA.S_mo_375731.main := by
  intro T _ D
  have h1 : ∀ t : ℝ, 0 ≤ t →
      halfLogDilatation (D.H t) (D.L t) =
        (1 / 2 : ℝ) * Real.arsinh (2 * (D.c₀ * t) / (D.H t - D.L t)) := by
    intro t ht
    have hL : 0 ≤ D.L t := D.hL_nonneg t ht
    have hLH : D.L t < D.H t := D.hH_gt_L t ht
    have hH : 0 < D.H t := lt_of_le_of_lt hL hLH
    have hdiff : 0 < D.H t - D.L t := sub_pos.mpr hLH
    have hsL : 0 ≤ Real.sqrt (D.L t) := Real.sqrt_nonneg _
    have hsH : 0 < Real.sqrt (D.H t) := Real.sqrt_pos.mpr hH
    have hsdiff : 0 < Real.sqrt (D.H t) - Real.sqrt (D.L t) :=
      sub_pos.mpr (Real.sqrt_lt_sqrt hL hLH)
    have hssum : 0 < Real.sqrt (D.H t) + Real.sqrt (D.L t) := by linarith
    have hprod : Real.sqrt (D.H t) * Real.sqrt (D.L t) = D.c₀ * t := by
      rw [← Real.sqrt_mul hH.le, D.hHL t ht, Real.sqrt_sq (mul_nonneg D.hc₀.le ht)]
    have hK_pos : 0 < (Real.sqrt (D.H t) + Real.sqrt (D.L t)) /
        (Real.sqrt (D.H t) - Real.sqrt (D.L t)) := div_pos hssum hsdiff
    have hsq_eq : (Real.sqrt (D.H t) + Real.sqrt (D.L t)) /
        (Real.sqrt (D.H t) - Real.sqrt (D.L t)) =
        2 * (D.c₀ * t) / (D.H t - D.L t) +
          Real.sqrt (1 + (2 * (D.c₀ * t) / (D.H t - D.L t)) ^ 2) := by
      have h1_rad : 1 + (2 * (D.c₀ * t) / (D.H t - D.L t)) ^ 2 =
          ((D.H t + D.L t) / (D.H t - D.L t)) ^ 2 := by
        have hHL := D.hHL t ht
        field_simp [hdiff.ne']
        nlinarith [hHL]
      rw [h1_rad, Real.sqrt_sq (by positivity : 0 ≤ (D.H t + D.L t) / (D.H t - D.L t))]
      have hnum : (Real.sqrt (D.H t) + Real.sqrt (D.L t)) ^ 2 =
          D.H t + D.L t + 2 * (D.c₀ * t) := by
        have := Real.sq_sqrt hH.le
        have := Real.sq_sqrt hL
        nlinarith [hprod]
      have hden : (Real.sqrt (D.H t) - Real.sqrt (D.L t)) *
          (Real.sqrt (D.H t) + Real.sqrt (D.L t)) = D.H t - D.L t := by
        have := Real.sq_sqrt hH.le
        have := Real.sq_sqrt hL
        nlinarith
      field_simp [hsdiff.ne', hdiff.ne']
      nlinarith [hnum, hden]
    simp only [halfLogDilatation, Real.arsinh, hsq_eq]
  have h2 : ∀ t : ℝ, 0 ≤ t →
      (1 / 2 : ℝ) * Real.arsinh (2 * D.c₀ * t / D.j₂) - D.A₁ ≤ dist D.X (D.Y' t) ∧
      dist D.X (D.Y' t) ≤ (1 / 2 : ℝ) * Real.arsinh (2 * D.c₀ * t / D.j₁) + D.A₂ := by
    intro t ht
    have hj1 : 0 < D.j₁ := D.hj₁
    have hj2 : 0 < D.j₂ := lt_of_lt_of_le D.hj₁ D.hj₁₂
    have hdiff : 0 < D.H t - D.L t := sub_pos.mpr (D.hH_gt_L t ht)
    have hnum_nn : 0 ≤ 2 * D.c₀ * t := by have := D.hc₀; positivity
    have hle_lo : 2 * D.c₀ * t / D.j₂ ≤ 2 * (D.c₀ * t) / (D.H t - D.L t) := by
      rw [show 2 * (D.c₀ * t) = 2 * D.c₀ * t by ring]
      exact div_le_div_of_nonneg_left hnum_nn hdiff (D.hJ_hi t ht)
    have hle_hi : 2 * (D.c₀ * t) / (D.H t - D.L t) ≤ 2 * D.c₀ * t / D.j₁ := by
      rw [show 2 * (D.c₀ * t) = 2 * D.c₀ * t by ring]
      exact div_le_div_of_nonneg_left hnum_nn hj1 (D.hJ_lo t ht)
    have hmono := Real.arsinh_strictMono.monotone
    have hlo := D.hdist_lo t ht
    have hhi := D.hdist_hi t ht
    rw [h1 t ht] at hlo hhi
    constructor
    · linarith [hmono hle_lo]
    · linarith [hmono hle_hi]
  have h3 : ∀ t : ℝ, 0 ≤ t →
      t - (1 / 2 : ℝ) * Real.arsinh (2 * D.c₀ * t / D.j₁) - D.A₂ ≤ dist (D.Y t) (D.Y' t) ∧
      dist (D.Y t) (D.Y' t) ≤ t + (1 / 2 : ℝ) * Real.arsinh (2 * D.c₀ * t / D.j₁) + D.A₂ := by
    intro t ht
    have hYt := D.hY_dist t ht
    have hup := (h2 t ht).2
    have htri1 : dist D.X (D.Y t) ≤ dist D.X (D.Y' t) + dist (D.Y' t) (D.Y t) := dist_triangle _ _ _
    have htri2 : dist (D.Y t) (D.Y' t) ≤ dist (D.Y t) D.X + dist D.X (D.Y' t) := dist_triangle _ _ _
    rw [dist_comm (D.Y' t) (D.Y t)] at htri1
    rw [dist_comm (D.Y t) D.X] at htri2
    constructor <;> linarith
  have ha1 : 0 < 2 * D.c₀ / D.j₁ := div_pos (by linarith [D.hc₀]) D.hj₁
  have ha2 : 0 < 2 * D.c₀ / D.j₂ := div_pos (by linarith [D.hc₀]) (lt_of_lt_of_le D.hj₁ D.hj₁₂)
  have h4 : Tendsto (fun t : ℝ => dist D.X (D.Y' t) / Real.log t) atTop (𝓝 (1 / 2 : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun t : ℝ => (1 / 2 : ℝ) * (Real.arsinh ((2 * D.c₀ / D.j₂) * t) / Real.log t) -
        D.A₁ / Real.log t)
      (h := fun t : ℝ => (1 / 2 : ℝ) * (Real.arsinh ((2 * D.c₀ / D.j₁) * t) / Real.log t) +
        D.A₂ / Real.log t) ?_ ?_ ?_ ?_
    · have := ((tendsto_arsinh_mul_div_log ha2).const_mul (1 / 2 : ℝ)).sub
        (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop :
          Tendsto (fun t : ℝ => D.A₁ / Real.log t) atTop (𝓝 0))
      simpa using this
    · have := ((tendsto_arsinh_mul_div_log ha1).const_mul (1 / 2 : ℝ)).add
        (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop :
          Tendsto (fun t : ℝ => D.A₂ / Real.log t) atTop (𝓝 0))
      simpa using this
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      have hlog_pos : 0 < Real.log t := Real.log_pos ht
      have hlo := (h2 t (zero_le_one.trans ht.le)).1
      rw [show (2 * D.c₀ / D.j₂) * t = 2 * D.c₀ * t / D.j₂ by ring]
      rw [show (1 / 2 : ℝ) * (Real.arsinh (2 * D.c₀ * t / D.j₂) / Real.log t) - D.A₁ / Real.log t =
          ((1 / 2 : ℝ) * Real.arsinh (2 * D.c₀ * t / D.j₂) - D.A₁) / Real.log t by ring]
      exact div_le_div_of_nonneg_right hlo hlog_pos.le
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      have hlog_pos : 0 < Real.log t := Real.log_pos ht
      have hhi := (h2 t (zero_le_one.trans ht.le)).2
      rw [show (2 * D.c₀ / D.j₁) * t = 2 * D.c₀ * t / D.j₁ by ring]
      rw [show (1 / 2 : ℝ) * (Real.arsinh (2 * D.c₀ * t / D.j₁) / Real.log t) + D.A₂ / Real.log t =
          ((1 / 2 : ℝ) * Real.arsinh (2 * D.c₀ * t / D.j₁) + D.A₂) / Real.log t by ring]
      exact div_le_div_of_nonneg_right hhi hlog_pos.le
  have h5 : Tendsto (fun t : ℝ => dist (D.Y t) (D.Y' t) / t) atTop (𝓝 (1 : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun t : ℝ => 1 - (1 / 2 : ℝ) * (Real.arsinh ((2 * D.c₀ / D.j₁) * t) / t) - D.A₂ / t)
      (h := fun t : ℝ => 1 + (1 / 2 : ℝ) * (Real.arsinh ((2 * D.c₀ / D.j₁) * t) / t) + D.A₂ / t)
      ?_ ?_ ?_ ?_
    · have := (tendsto_const_nhds (x := (1 : ℝ)).sub
        ((tendsto_arsinh_mul_div_self ha1).const_mul (1 / 2 : ℝ))).sub
        (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun t : ℝ => D.A₂ / t) atTop (𝓝 0))
      simpa using this
    · have := (tendsto_const_nhds (x := (1 : ℝ)).add
        ((tendsto_arsinh_mul_div_self ha1).const_mul (1 / 2 : ℝ))).add
        (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun t : ℝ => D.A₂ / t) atTop (𝓝 0))
      simpa using this
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hlo := (h3 t ht.le).1
      rw [show (2 * D.c₀ / D.j₁) * t = 2 * D.c₀ * t / D.j₁ by ring]
      rw [show 1 - (1 / 2 : ℝ) * (Real.arsinh (2 * D.c₀ * t / D.j₁) / t) - D.A₂ / t =
          (t - (1 / 2 : ℝ) * Real.arsinh (2 * D.c₀ * t / D.j₁) - D.A₂) / t by
        field_simp [ht.ne']]
      exact div_le_div_of_nonneg_right hlo ht.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hhi := (h3 t ht.le).2
      rw [show (2 * D.c₀ / D.j₁) * t = 2 * D.c₀ * t / D.j₁ by ring]
      rw [show 1 + (1 / 2 : ℝ) * (Real.arsinh (2 * D.c₀ * t / D.j₁) / t) + D.A₂ / t =
          (t + (1 / 2 : ℝ) * Real.arsinh (2 * D.c₀ * t / D.j₁) + D.A₂) / t by
        field_simp [ht.ne']]
      exact div_le_div_of_nonneg_right hhi ht.le
  exact ⟨h1, h2, h3, h4, h5⟩
