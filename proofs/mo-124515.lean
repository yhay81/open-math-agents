import OMAStatements.S_mo_124515

open OMA.S_mo_124515

theorem OMA.solution : type_of% @OMA.S_mo_124515.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r lam w m hlam hw i
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin r)), 0 ≤ w j * (m j) ^ 2 := by
      intro j _
      exact mul_nonneg (le_trans (le_of_lt hlam) (hw j)) (sq_nonneg _)
    have hsingle : w i * (m i) ^ 2 ≤ ∑ j : Fin r, w j * (m j) ^ 2 :=
      Finset.single_le_sum hnonneg (Finset.mem_univ i)
    have hle : lam * (m i) ^ 2 ≤ ∑ j : Fin r, w j * (m j) ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_right (hw i) (sq_nonneg _)) hsingle
    have hdiv : (m i) ^ 2 ≤ (∑ j : Fin r, w j * (m j) ^ 2) / lam := by
      exact (le_div_iff₀' hlam).mpr hle
    calc |m i| = Real.sqrt ((m i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((∑ j : Fin r, w j * (m j) ^ 2) / lam) := Real.sqrt_le_sqrt hdiv
  · intro C₁ C₂ C₃ α d hC₁ hC₂ hC₃ hα hd
    let K : ℝ := d * C₂ * Real.log C₁ - Real.log C₃
    refine ⟨d * α * C₂ + 1, Real.exp (max K 0) + 1, by positivity, ?_, ?_⟩
    · have : 0 < Real.exp (max K 0) := Real.exp_pos _
      linarith
    · intro h B hN hB1 hBup
      have hpos : 0 < h := by
        have : 0 < Real.exp (max K 0) := Real.exp_pos _
        linarith
      have hlogh_ge : max K 0 ≤ Real.log h := by
        have hlt : Real.exp (max K 0) < h := by linarith
        have := Real.log_le_log (Real.exp_pos _) (le_of_lt hlt)
        rwa [Real.log_exp] at this
      have hBpos : 0 < B := by linarith
      have hlogB : Real.log B ≤ Real.log C₁ + α * Real.log h := by
        have h1 := Real.log_le_log hBpos hBup
        rw [Real.log_mul (ne_of_gt hC₁) (ne_of_gt (Real.rpow_pos_of_pos hpos α)),
          Real.log_rpow hpos] at h1
        exact h1
      rw [Real.rpow_def_of_pos hpos, ← Real.exp_mul,
        show C₃ = Real.exp (Real.log C₃) from (Real.exp_log hC₃).symm, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hK : K ≤ Real.log h := le_trans (le_max_left _ _) hlogh_ge
      have hmul : -d * C₂ * Real.log B ≥ -d * C₂ * (Real.log C₁ + α * Real.log h) := by
        nlinarith [mul_pos hd hC₂]
      have hKdef : K = d * C₂ * Real.log C₁ - Real.log C₃ := rfl
      linarith
  · intro C₂ κ C hC₂ hκ hC
    let T : ℝ := max 1 ((C / C₂) ^ (1 / (κ - 1)) + 1)
    refine ⟨Real.exp T, ?_, ?_⟩
    · have hT : 0 < T := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      exact Real.one_lt_exp_iff.mpr hT
    · intro h hN
      have hpos : 0 < h := lt_of_lt_of_le (Real.exp_pos T) hN
      have hlogh : T ≤ Real.log h := by
        have := Real.log_le_log (Real.exp_pos T) hN
        rwa [Real.log_exp] at this
      have hlog_pos : 0 < Real.log h :=
        lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hlogh)
      have hκ1 : 0 < κ - 1 := by linarith
      have hbase : (C / C₂) ^ (1 / (κ - 1)) < Real.log h := by
        have := le_trans (le_max_right _ _) hlogh
        linarith
      have hpow : C / C₂ < (Real.log h) ^ (κ - 1) := by
        have hnonneg : 0 ≤ C / C₂ := le_of_lt (div_pos hC hC₂)
        have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hnonneg _) hbase hκ1
        rw [← Real.rpow_mul hnonneg, one_div_mul_cancel (ne_of_gt hκ1), Real.rpow_one] at h1
        exact h1
      have hmul : C * Real.log h < C₂ * ((Real.log h) ^ (κ - 1) * Real.log h) := by
        have h1 : C < C₂ * (Real.log h) ^ (κ - 1) := (div_lt_iff₀' hC₂).mp hpow
        nlinarith
      have hcomb : (Real.log h) ^ (κ - 1) * Real.log h = (Real.log h) ^ κ := by
        rw [← Real.rpow_add_one (ne_of_gt hlog_pos), sub_add_cancel]
      rw [hcomb] at hmul
      rw [Real.rpow_def_of_pos hpos]
      apply Real.exp_lt_exp.mpr
      linarith
  · intro d r z δ hδ hle
    rw [norm_prod]
    calc δ ^ d = ∏ _i : Fin d, δ := by simp
      _ ≤ ∏ i : Fin d, ‖z - r i‖ := by
        apply Finset.prod_le_prod
        · intro _ _; exact hδ
        · intro i _; exact hle i
