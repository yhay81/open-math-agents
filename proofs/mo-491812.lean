import OMAStatements.S_mo_491812

theorem OMA.solution : type_of% @OMA.S_mo_491812.main := by
  have hnorm : ∀ τ : ℂ, ‖Complex.exp (2 * Real.pi * Complex.I * τ)‖ = Real.exp (-(2 * Real.pi * τ.im)) := by
    intro τ
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm v hnonneg ⟨i₀, hi₀⟩
    dsimp only
    set hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    set M := Finset.univ.sup' hne v
    have hM_pos : 0 < M := lt_of_lt_of_le hi₀ (Finset.le_sup' v (Finset.mem_univ i₀))
    have hM_le_sum : M ≤ ∑ i, v i := by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne v
      rw [show M = v i from hi]
      exact Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
    have hsum_le : ∑ i, v i ≤ (m : ℝ) * M := by
      calc ∑ i : Fin m, v i ≤ ∑ _i : Fin m, M := Finset.sum_le_sum fun i _ => Finset.le_sup' v (Finset.mem_univ i)
        _ = (m : ℝ) * M := by simp
    have hsum_pos : 0 < ∑ i, v i := lt_of_lt_of_le hM_pos hM_le_sum
    constructor
    · linarith [Real.log_le_log hM_pos hM_le_sum]
    · have hlog := Real.log_le_log hsum_pos hsum_le
      rw [Real.log_mul (by exact_mod_cast hm.ne') hM_pos.ne'] at hlog
      linarith
  · intro τ
    refine ⟨hnorm τ, ?_⟩
    rw [hnorm τ, Real.log_exp]; ring
  · intro g hg τ
    dsimp only
    set hne : (Finset.univ : Finset (Fin g)).Nonempty := ⟨⟨0, hg⟩, Finset.mem_univ _⟩
    set q : Fin g → ℂ := fun k => Complex.exp (2 * Real.pi * Complex.I * τ k)
    constructor
    · obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' hne (fun k => ‖q k‖)
      obtain ⟨k₁, _, hk₁⟩ := Finset.exists_mem_eq_inf' hne (fun k => (τ k).im)
      have hsup_eq : Finset.univ.sup' hne (fun k => ‖q k‖) = Real.exp (-(2 * Real.pi * Finset.univ.inf' hne (fun k => (τ k).im))) := by
        apply le_antisymm
        · rw [Finset.sup'_le_iff]
          intro k _
          rw [hnorm (τ k)]
          apply Real.exp_le_exp.mpr
          have hinf := Finset.inf'_le (fun k => (τ k).im) (Finset.mem_univ k)
          nlinarith [Real.pi_pos]
        · rw [hk₁, ← hnorm (τ k₁)]
          exact Finset.le_sup' (fun k => ‖q k‖) (Finset.mem_univ k₁)
      rw [hsup_eq, Real.log_exp]; ring
    · have hprod : ∏ k : Fin g, ‖q k‖ = Real.exp (-(2 * Real.pi * ∑ k : Fin g, (τ k).im)) := by
        calc ∏ k : Fin g, ‖q k‖ = ∏ k : Fin g, Real.exp (-(2 * Real.pi * (τ k).im)) := Finset.prod_congr rfl fun k _ => hnorm (τ k)
          _ = Real.exp (∑ k : Fin g, -(2 * Real.pi * (τ k).im)) := (Real.exp_sum _ _).symm
          _ = Real.exp (-(2 * Real.pi * ∑ k : Fin g, (τ k).im)) := by rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
      rw [hprod, Real.log_exp]; ring
  · intro τ c C₁ C₂ hC₁ hc₁ hc₂
    dsimp only
    have hc_pos : 0 < c := lt_of_lt_of_le hC₁ hc₁
    have hC₂_pos : 0 < C₂ := lt_of_lt_of_le hc_pos hc₂
    have hq_eq : ‖Complex.exp (2 * Real.pi * Complex.I * τ)‖ = Real.exp (-(2 * Real.pi * τ.im)) := hnorm τ
    rw [hq_eq, Real.log_mul (Real.exp_pos _).ne' hc_pos.ne', Real.log_exp]
    have hval : -( -(2 * Real.pi * τ.im) + Real.log c) - 2 * Real.pi * τ.im = -Real.log c := by ring
    rw [hval, abs_neg]
    have hlo : Real.log C₁ ≤ Real.log c := Real.log_le_log hC₁ hc₁
    have hhi : Real.log c ≤ Real.log C₂ := Real.log_le_log hc_pos hc₂
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log C₁), le_max_left |Real.log C₁| |Real.log C₂|]
    · linarith [le_abs_self (Real.log C₂), le_max_right |Real.log C₁| |Real.log C₂|]
