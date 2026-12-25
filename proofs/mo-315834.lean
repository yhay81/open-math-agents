import OMAStatements.S_mo_315834
import Mathlib

private noncomputable def g (x : ℝ) : ℝ := 1 - Real.cos x + x ^ 2 / (10 * (1 + x ^ 2))
private noncomputable def g' (x : ℝ) : ℝ := Real.sin x + x / (5 * (1 + x ^ 2) ^ 2)
private noncomputable def g'' (x : ℝ) : ℝ :=
  Real.cos x + (1 - 3 * x ^ 2) / (5 * (1 + x ^ 2) ^ 3)

private lemma hasDerivAt_g (x : ℝ) : HasDerivAt g (g' x) x := by
  have hden : (10 : ℝ) * (1 + x ^ 2) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => 1 - Real.cos t) (Real.sin x) x := by
    have := (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)
    exact (this.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => rfl)
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / (10 * (1 + t ^ 2)))
      (x / (5 * (1 + x ^ 2) ^ 2)) x := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x :=
      (hasDerivAt_pow 2 x).congr_deriv (by ring)
    have h0 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x := by
      have := (hasDerivAt_const x (1 : ℝ)).add hp
      exact (this.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => rfl)
    have hq : HasDerivAt (fun t : ℝ => 10 * (1 + t ^ 2)) (20 * x) x := by
      have := h0.const_mul (10 : ℝ)
      exact (this.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => rfl)
    refine (hp.div hq hden).congr_deriv ?_
    field_simp [hden]
    ring
  exact (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => rfl)

private lemma hasDerivAt_g' (x : ℝ) : HasDerivAt g' (g'' x) x := by
  have hden : (5 : ℝ) * (1 + x ^ 2) ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin x
  have h2 : HasDerivAt (fun t : ℝ => t / (5 * (1 + t ^ 2) ^ 2))
      ((1 - 3 * x ^ 2) / (5 * (1 + x ^ 2) ^ 3)) x := by
    have hp : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
    have hp2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x :=
      (hasDerivAt_pow 2 x).congr_deriv (by ring)
    have hinner : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x := by
      have := (hasDerivAt_const x (1 : ℝ)).add hp2
      exact (this.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => rfl)
    have hsq : HasDerivAt (fun t : ℝ => (1 + t ^ 2) ^ 2) (4 * x * (1 + x ^ 2)) x :=
      (hinner.pow 2).congr_deriv (by ring)
    have hq : HasDerivAt (fun t : ℝ => 5 * (1 + t ^ 2) ^ 2) (20 * x * (1 + x ^ 2)) x := by
      have := hsq.const_mul (5 : ℝ)
      exact (this.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => rfl)
    refine (hp.div hq hden).congr_deriv ?_
    field_simp [hden]
    ring
  exact (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => rfl)

theorem OMA.solution : type_of% @OMA.S_mo_315834.main := by
  have hdg : deriv g = g' := funext fun x => (hasDerivAt_g x).deriv
  have hdg' : deriv g' = g'' := funext fun x => (hasDerivAt_g' x).deriv
  have hcont : Continuous g := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_g x).continuousAt
  refine ⟨g, fun x => (hasDerivAt_g x).differentiableAt,
    by rw [hdg]; exact fun x => (hasDerivAt_g' x).differentiableAt, ?_, ?_, ?_, ?_, ?_⟩
  · intro hconv
    have hmid := (hconv.2 (Set.mem_univ (Real.pi / 2)) (Set.mem_univ (3 * Real.pi / 2)))
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hmid
    rw [show (1 / 2 : ℝ) * (Real.pi / 2) + (1 / 2 : ℝ) * (3 * Real.pi / 2) = Real.pi by ring] at hmid
    have hc1 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
    have hc2 : Real.cos (3 * Real.pi / 2) = 0 := by
      rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
          Real.cos_pi_div_two, neg_zero]
    have hc3 : Real.cos Real.pi = -1 := Real.cos_pi
    unfold g at hmid
    rw [hc1, hc2, hc3] at hmid
    have hb1 : (Real.pi / 2) ^ 2 / (10 * (1 + (Real.pi / 2) ^ 2)) ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hb2 : (3 * Real.pi / 2) ^ 2 / (10 * (1 + (3 * Real.pi / 2) ^ 2)) ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hb3 : 0 ≤ Real.pi ^ 2 / (10 * (1 + Real.pi ^ 2)) := by positivity
    linarith
  · intro x hx
    unfold g
    have h0 : 1 - Real.cos 0 + (0 : ℝ) ^ 2 / (10 * (1 + (0 : ℝ) ^ 2)) = 0 := by simp
    rw [h0]
    have hcos : 0 ≤ 1 - Real.cos x := by linarith [Real.cos_le_one x]
    have hpos : 0 < x ^ 2 / (10 * (1 + x ^ 2)) := by positivity
    linarith
  · have hcp : IsCompact (Set.Icc (3 * Real.pi / 2) (5 * Real.pi / 2)) := isCompact_Icc
    have hne : (Set.Icc (3 * Real.pi / 2) (5 * Real.pi / 2)).Nonempty :=
      Set.nonempty_Icc.mpr (by linarith [Real.pi_pos])
    obtain ⟨x₀, hx₀, hmin⟩ := hcp.exists_isMinOn hne hcont.continuousOn
    have h2pi_mem : 2 * Real.pi ∈ Set.Icc (3 * Real.pi / 2) (5 * Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hg_2pi : g (2 * Real.pi) < 1 := by
      unfold g
      rw [Real.cos_two_pi]
      have : (2 * Real.pi) ^ 2 / (10 * (1 + (2 * Real.pi) ^ 2)) < 1 / 10 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have hg_l : 1 ≤ g (3 * Real.pi / 2) := by
      unfold g
      rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
          Real.cos_pi_div_two, neg_zero]
      have : 0 ≤ (Real.pi / 2 + Real.pi) ^ 2 / (10 * (1 + (Real.pi / 2 + Real.pi) ^ 2)) := by positivity
      linarith
    have hg_r : 1 ≤ g (5 * Real.pi / 2) := by
      unfold g
      rw [show (5 * Real.pi / 2 : ℝ) = Real.pi / 2 + 2 * Real.pi by ring, Real.cos_add_two_pi,
          Real.cos_pi_div_two]
      have : 0 ≤ (Real.pi / 2 + 2 * Real.pi) ^ 2 / (10 * (1 + (Real.pi / 2 + 2 * Real.pi) ^ 2)) := by positivity
      linarith
    have hgx₀ : g x₀ < 1 := lt_of_le_of_lt (hmin h2pi_mem) hg_2pi
    have hx₀_l : 3 * Real.pi / 2 < x₀ := lt_of_le_of_ne hx₀.1 (fun h => by rw [← h] at hgx₀; linarith)
    have hx₀_r : x₀ < 5 * Real.pi / 2 := lt_of_le_of_ne hx₀.2 (fun h => by rw [h] at hgx₀; linarith)
    have hpos_x₀ : 0 < x₀ := by linarith [Real.pi_pos]
    have hloc_pos : IsLocalMin g x₀ := by
      rw [IsLocalMin, IsMinFilter]
      exact Filter.eventually_of_mem (Ioo_mem_nhds hx₀_l hx₀_r) (fun y hy => hmin (Set.Ioo_subset_Icc_self hy))
    have heven : ∀ x : ℝ, g (-x) = g x := fun x => by unfold g; simp [Real.cos_neg]
    have hloc_neg : IsLocalMin g (-x₀) := by
      rw [IsLocalMin, IsMinFilter]
      refine Filter.eventually_of_mem (Ioo_mem_nhds (by linarith : -(5 * Real.pi / 2) < -x₀)
        (by linarith : -x₀ < -(3 * Real.pi / 2))) ?_
      intro y hy
      rw [← heven y, heven x₀]
      exact hmin ⟨by linarith [hy.2], by linarith [hy.1]⟩
    exact ⟨x₀, -x₀, by linarith, ne_of_gt hpos_x₀, by linarith, hloc_pos, hloc_neg⟩
  · refine ⟨2, fun x => ?_⟩
    rw [hdg, Real.norm_eq_abs]
    unfold g'
    have h1 : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
    have h2 : |x / (5 * (1 + x ^ 2) ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 5 * (1 + x ^ 2) ^ 2)]
      rw [div_le_one (by positivity)]
      nlinarith [sq_nonneg (|x| - 1), sq_abs x, sq_nonneg (x ^ 2)]
    exact (abs_add_le _ _).trans (by linarith)
  · refine ⟨2, ?_⟩
    rw [hdg]
    refine lipschitzWith_of_nnnorm_deriv_le (fun x => (hasDerivAt_g' x).differentiableAt) ?_
    intro x
    rw [hdg', ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
    show |g'' x| ≤ 2
    unfold g''
    have h1 : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
    have h2 : |(1 - 3 * x ^ 2) / (5 * (1 + x ^ 2) ^ 3)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 5 * (1 + x ^ 2) ^ 3)]
      rw [div_le_one (by positivity)]
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
    exact (abs_add_le _ _).trans (by linarith)
