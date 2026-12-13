import OMAStatements.S_mo_161127
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem OMA.solution : type_of% @OMA.S_mo_161127.main := by
  dsimp only
  have hr : ∀ x : ℝ, 1 ≤ 2 + Real.cos x := fun x => by
    have := Real.neg_one_le_cos x
    linarith
  refine ⟨hr, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro x hx0 hx1
    have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hx1⟩
    have hr_pos : 0 < 2 + Real.cos x := by linarith [hr x]
    rw [neg_neg]
    exact div_pos hcos (by positivity)
  · intro x hx1 hx2
    have hcos : Real.cos x < 0 := by
      have h1 : 0 < Real.pi - x := by linarith
      have h2 : Real.pi - x < Real.pi / 2 := by linarith
      have hpos : 0 < Real.cos (Real.pi - x) := Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
      rw [Real.cos_pi_sub] at hpos
      linarith
    have hr_pos : 0 < 2 + Real.cos x := by linarith [hr x]
    rw [neg_neg]
    exact div_neg_of_neg_of_pos hcos (by positivity)
  · set f : ℝ → ℝ := fun x =>
      - -Real.cos x / ((2 + Real.cos x) * (1 + (-Real.sin x) ^ 2) ^ 2) *
        (2 * Real.pi * (2 + Real.cos x) * Real.sqrt (1 + (-Real.sin x) ^ 2)) with hf_def
    have hf_simp : ∀ x : ℝ,
        f x = Real.cos x * (2 * Real.pi * Real.sqrt (1 + (Real.sin x) ^ 2)) /
          (1 + (Real.sin x) ^ 2) ^ 2 := by
      intro x
      have hr_ne : (2 + Real.cos x) ≠ 0 := by linarith [hr x]
      simp only [hf_def, neg_neg, neg_sq]
      field_simp [hr_ne]
    have hanti : ∀ x : ℝ, f (Real.pi - x) = -f x := by
      intro x
      rw [hf_simp, hf_simp, Real.cos_pi_sub, Real.sin_pi_sub]
      ring
    have hsub := intervalIntegral.integral_comp_sub_left f Real.pi (a := 0) (b := Real.pi)
    simp only [sub_self, sub_zero] at hsub
    have hneg : ∫ x in (0 : ℝ)..Real.pi, f (Real.pi - x) = -(∫ x in (0 : ℝ)..Real.pi, f x) := by
      simp_rw [hanti]
      exact intervalIntegral.integral_neg
    linarith
