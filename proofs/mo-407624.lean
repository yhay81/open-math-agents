import OMAStatements.S_mo_407624

theorem OMA.solution : type_of% @OMA.S_mo_407624.main := by
  intro x T ψ_x c₀ C₁ C₂ θ φ Z hT1 hTx hc₀ hC1 hC2 hθpos hθanti hφpos hφmono hZ hexpl hrec
  have hx1 : 1 ≤ x := le_trans hT1 hTx
  have hx_pos : 0 < x := lt_of_lt_of_le one_pos hx1
  have hT_pos : 0 < T := lt_of_lt_of_le one_pos hT1
  have hlogT_nonneg : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog_le : Real.log T ≤ Real.log x := Real.log_le_log hT_pos hTx
  have hlog_sq_le : (Real.log T) ^ 2 ≤ (Real.log x) ^ 2 :=
    pow_le_pow_left₀ hlogT_nonneg hlog_le 2
  let δ : ℝ := c₀ * θ (2 * T + 1) / φ (2 * T + 1)
  have hθT_pos : 0 < θ (2 * T + 1) := hθpos (2 * T + 1) (by linarith)
  have hφT_pos : 0 < φ (2 * T + 1) := hφpos (2 * T + 1) (by linarith)
  have hterm : ∀ ρ ∈ Z,
      ‖(x : ℂ) ^ ρ / ρ‖ ≤ x * Real.exp (-c₀ * θ (2 * T + 1) * Real.log x / φ (2 * T + 1)) * ‖ρ‖⁻¹ := by
    intro ρ hρ
    rcases hZ ρ hρ with ⟨him, hre⟩
    have hu_nonneg : 0 ≤ 2 * |ρ.im| + 1 := by positivity
    have hu_le : 2 * |ρ.im| + 1 ≤ 2 * T + 1 := by linarith
    have hθ_le : θ (2 * T + 1) ≤ θ (2 * |ρ.im| + 1) := hθanti _ _ hu_nonneg hu_le
    have hφ_le : φ (2 * |ρ.im| + 1) ≤ φ (2 * T + 1) := hφmono _ _ hu_nonneg hu_le
    have hφu_pos : 0 < φ (2 * |ρ.im| + 1) := hφpos _ hu_nonneg
    have hfrac_le : θ (2 * T + 1) / φ (2 * T + 1) ≤ θ (2 * |ρ.im| + 1) / φ (2 * |ρ.im| + 1) := by
      calc θ (2 * T + 1) / φ (2 * T + 1)
          ≤ θ (2 * |ρ.im| + 1) / φ (2 * T + 1) :=
            div_le_div_of_nonneg_right hθ_le hφT_pos.le
        _ ≤ θ (2 * |ρ.im| + 1) / φ (2 * |ρ.im| + 1) :=
            div_le_div_of_nonneg_left (hθpos _ hu_nonneg).le hφu_pos hφ_le
    have hre_le : ρ.re ≤ 1 - δ := by
      dsimp only [δ]
      have hmul : c₀ * (θ (2 * T + 1) / φ (2 * T + 1)) ≤
          c₀ * (θ (2 * |ρ.im| + 1) / φ (2 * |ρ.im| + 1)) :=
        mul_le_mul_of_nonneg_left hfrac_le hc₀.le
      have h1 : c₀ * θ (2 * T + 1) / φ (2 * T + 1) = c₀ * (θ (2 * T + 1) / φ (2 * T + 1)) := by ring
      have h2 : c₀ * θ (2 * |ρ.im| + 1) / φ (2 * |ρ.im| + 1) =
          c₀ * (θ (2 * |ρ.im| + 1) / φ (2 * |ρ.im| + 1)) := by ring
      linarith
    have hcpow_norm : ‖(x : ℂ) ^ ρ‖ = Real.exp (ρ.re * Real.log x) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
        ← Complex.ofReal_log hx_pos.le, Complex.norm_exp]
      simp [mul_comm]
    have hexp_le : Real.exp (ρ.re * Real.log x) ≤
        x * Real.exp (-c₀ * θ (2 * T + 1) * Real.log x / φ (2 * T + 1)) := by
      have hxexp : x * Real.exp (-c₀ * θ (2 * T + 1) * Real.log x / φ (2 * T + 1)) =
          Real.exp (Real.log x + -c₀ * θ (2 * T + 1) * Real.log x / φ (2 * T + 1)) := by
        rw [Real.exp_add, Real.exp_log hx_pos]
      rw [hxexp]
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_right hre_le hlogx_nonneg
      have hrew : (1 - δ) * Real.log x =
          Real.log x + -c₀ * θ (2 * T + 1) * Real.log x / φ (2 * T + 1) := by
        dsimp only [δ]
        ring
      linarith
    rw [norm_div, div_eq_mul_inv, hcpow_norm]
    exact mul_le_mul_of_nonneg_right hexp_le (inv_nonneg.mpr (norm_nonneg ρ))
  have hsum_bound : ‖∑ ρ ∈ Z, (x : ℂ) ^ ρ / ρ‖ ≤
      C₂ * x * (Real.log x) ^ 2 * Real.exp (-c₀ * θ (2 * T + 1) * Real.log x / φ (2 * T + 1)) := by
    calc ‖∑ ρ ∈ Z, (x : ℂ) ^ ρ / ρ‖
        ≤ ∑ ρ ∈ Z, ‖(x : ℂ) ^ ρ / ρ‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z, x * Real.exp (-c₀ * θ (2 * T + 1) * Real.log x / φ (2 * T + 1)) * ‖ρ‖⁻¹ :=
          Finset.sum_le_sum fun ρ hρ => hterm ρ hρ
      _ = x * Real.exp (-c₀ * θ (2 * T + 1) * Real.log x / φ (2 * T + 1)) * ∑ ρ ∈ Z, ‖ρ‖⁻¹ := by
          rw [Finset.mul_sum]
      _ ≤ x * Real.exp (-c₀ * θ (2 * T + 1) * Real.log x / φ (2 * T + 1)) * (C₂ * (Real.log T) ^ 2) :=
          mul_le_mul_of_nonneg_left hrec (by positivity)
      _ ≤ x * Real.exp (-c₀ * θ (2 * T + 1) * Real.log x / φ (2 * T + 1)) * (C₂ * (Real.log x) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_sq_le hC2) (by positivity)
      _ = C₂ * x * (Real.log x) ^ 2 * Real.exp (-c₀ * θ (2 * T + 1) * Real.log x / φ (2 * T + 1)) := by
          ring
  have habs : |ψ_x - x| = ‖((ψ_x : ℂ) - (x : ℂ))‖ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [habs]
  have hsplit : (ψ_x : ℂ) - (x : ℂ) =
      ((ψ_x : ℂ) - (x : ℂ) + ∑ ρ ∈ Z, (x : ℂ) ^ ρ / ρ) - ∑ ρ ∈ Z, (x : ℂ) ^ ρ / ρ := by
    ring
  rw [hsplit]
  have htri := norm_sub_le ((ψ_x : ℂ) - (x : ℂ) + ∑ ρ ∈ Z, (x : ℂ) ^ ρ / ρ) (∑ ρ ∈ Z, (x : ℂ) ^ ρ / ρ)
  linarith
