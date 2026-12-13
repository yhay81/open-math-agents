import OMAStatements.S_mo_504626

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504626.main) := by
  intro h
  -- Counterexample: n = 1, f = fun x => x 0 (generalizes directly to ∏ j, x j), Z = f⁻¹(0), x = 0.
  let f : (Fin 1 → ℂ) → ℂ := fun x => ∏ j : Fin 1, x j
  let Z : Set (Fin 1 → ℂ) := f ⁻¹' {0}
  have hf_cont : Continuous f := by
    refine continuous_finset_prod _ fun j _ => continuous_apply j
  have hZ_closed : IsClosed Z := isClosed_singleton.preimage hf_cont
  have h0Z : (0 : Fin 1 → ℂ) ∈ Z := by simp [Z, f]
  have hf0 : f 0 = 0 := by simp [f]
  obtain ⟨η, hη, hiff⟩ := h 1 le_rfl f Z 0 hf_cont hZ_closed h0Z hf0 1 zero_lt_one
  let r : ℝ := min (1 / 2) (η / 2)
  have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hη)
  have hr_lt1 : r < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hr_ltη : r < η := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη)
  let ε : ℂ := (r : ℂ)
  have hε_norm : ‖ε‖ = r := by
    simp [ε, Complex.norm_real, abs_of_pos hr_pos]
  have hε_pos : 0 < ‖ε‖ := by rw [hε_norm]; exact hr_pos
  have hε_lt : ‖ε‖ < η := by rw [hε_norm]; exact hr_ltη
  have hne : (Metric.ball (0 : Fin 1 → ℂ) 1 ∩ f ⁻¹' {ε}).Nonempty := by
    refine ⟨fun _ => ε, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
      intro _
      rw [hε_norm]
      exact hr_lt1
    · simp [f]
  have hZ_ne := (hiff ε hε_pos hε_lt).mp hne
  rcases hZ_ne with ⟨p, ⟨_, hpZ⟩, hpε⟩
  have h0 : f p = 0 := hpZ
  have h1 : f p = ε := hpε
  have hε0 : ε = 0 := h1.symm.trans h0
  rw [hε0, norm_zero] at hε_pos
  exact lt_irrefl 0 hε_pos
