import OMAStatements.S_arxiv_2103_15249
import Mathlib

-- Problem: two-sided bound on the second moment of (π/2 − θ)/(2π) (arXiv 2103.15249)
-- With φ = π/2 − θ, cos θ = sin φ and (2/π)|φ| ≤ |sin φ| ≤ |φ| (Jordan), so
-- cos²θ/(4π²) ≤ ((π/2 − θ)/(2π))² ≤ cos²θ/16. Moreover ∫ cos² sin^m = ∫ sin^m − ∫ sin^(m+2)
-- = ∫ sin^m / (m + 2), i.e. the normalized second moment of cos θ is 1/d.

open Real intervalIntegral

open OMA.S_arxiv_2103_15249 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_15249.main := by
  intro d hd
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  set I := ∫ θ in (0)..π, sin θ ^ m with hI
  have hIpos : 0 < I := integral_sin_pow_pos m
  have hC : ∫ θ in (0)..π, cos θ ^ 2 * sin θ ^ m = I / (m + 2) := by
    have e : ∀ θ, cos θ ^ 2 * sin θ ^ m = sin θ ^ m - sin θ ^ (m + 2) := by
      intro θ; rw [cos_sq', pow_add]; ring
    simp only [e]
    rw [integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), integral_sin_pow]
    simp only [sin_zero, sin_pi, zero_pow (Nat.succ_ne_zero _), zero_mul, sub_zero, zero_div,
      zero_add]
    rw [← hI]
    have : (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  -- pointwise bounds
  have jordan : ∀ a : ℝ, 0 ≤ a → a ≤ π / 2 → (2 / π * a) ^ 2 ≤ sin a ^ 2 ∧ sin a ^ 2 ≤ a ^ 2 := by
    intro a h0 h1
    have hs0 : 0 ≤ sin a := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
    have hl := mul_le_sin h0 h1
    have hu := sin_le h0
    have hl0 : 0 ≤ 2 / π * a := by positivity
    exact ⟨pow_le_pow_left₀ hl0 hl 2, pow_le_pow_left₀ hs0 hu 2⟩
  have pw : ∀ θ ∈ Set.Icc (0 : ℝ) π, cos θ ^ 2 / (4 * π ^ 2) ≤ ((π / 2 - θ) / (2 * π)) ^ 2 ∧
      ((π / 2 - θ) / (2 * π)) ^ 2 ≤ cos θ ^ 2 / 16 := by
    intro θ hθ
    have hc : cos θ = sin (π / 2 - θ) := (sin_pi_div_two_sub θ).symm
    have key : (2 / π * (π / 2 - θ)) ^ 2 ≤ cos θ ^ 2 ∧ cos θ ^ 2 ≤ (π / 2 - θ) ^ 2 := by
      rcases le_total 0 (π / 2 - θ) with h | h
      · rw [hc]; exact jordan _ h (by linarith [hθ.1])
      · have h' := jordan (θ - π / 2) (by linarith) (by linarith [hθ.2])
        have e1 : sin (π / 2 - θ) ^ 2 = sin (θ - π / 2) ^ 2 := by
          rw [show π / 2 - θ = -(θ - π / 2) by ring, sin_neg, neg_sq]
        have q1 : (2 / π * (π / 2 - θ)) ^ 2 = (2 / π * (θ - π / 2)) ^ 2 := by ring
        have q2 : (π / 2 - θ) ^ 2 = (θ - π / 2) ^ 2 := by ring
        rw [hc, e1, q1, q2]
        exact h'
    have hpi := pi_pos
    obtain ⟨k1, k2⟩ := key
    constructor
    · rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (2 / π * (π / 2 - θ)) ^ 2 * π ^ 2 = 4 * (π / 2 - θ) ^ 2 := by
        field_simp
        ring
      nlinarith
  have hsm : ∀ θ ∈ Set.Icc (0 : ℝ) π, 0 ≤ sin θ ^ m := fun θ hθ =>
    pow_nonneg (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2) m
  have hJlow : ∫ θ in (0)..π, cos θ ^ 2 * sin θ ^ m / (4 * π ^ 2) ≤
      ∫ θ in (0)..π, ((π / 2 - θ) / (2 * π)) ^ 2 * sin θ ^ m := by
    refine integral_mono_on pi_pos.le (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop) fun θ hθ => ?_
    have := mul_le_mul_of_nonneg_right (pw θ hθ).1 (hsm θ hθ)
    rw [div_mul_eq_mul_div] at this
    linarith [show cos θ ^ 2 * sin θ ^ m / (4 * π ^ 2) = cos θ ^ 2 / (4 * π ^ 2) * sin θ ^ m by ring]
  have hJup : ∫ θ in (0)..π, ((π / 2 - θ) / (2 * π)) ^ 2 * sin θ ^ m ≤
      ∫ θ in (0)..π, cos θ ^ 2 * sin θ ^ m / 16 := by
    refine integral_mono_on pi_pos.le (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop) fun θ hθ => ?_
    have := mul_le_mul_of_nonneg_right (pw θ hθ).2 (hsm θ hθ)
    linarith [show cos θ ^ 2 * sin θ ^ m / 16 = cos θ ^ 2 / 16 * sin θ ^ m by ring]
  rw [integral_div, hC] at hJlow hJup
  have hd' : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
  rw [hd']
  have hm2 : (0 : ℝ) < m + 2 := by positivity
  set J := ∫ θ in (0)..π, ((π / 2 - θ) / (2 * π)) ^ 2 * sin θ ^ m with hJ
  have g1 : 1 / (4 * π ^ 2 * ((m : ℝ) + 2)) ≤ 1 / I * J := by
    rw [show 1 / I * J = J / I by ring, le_div_iff₀ hIpos]
    calc 1 / (4 * π ^ 2 * ((m : ℝ) + 2)) * I = I / (m + 2) / (4 * π ^ 2) := by
          field_simp
      _ ≤ J := hJlow
  have g2 : 1 / I * J ≤ 1 / (16 * ((m : ℝ) + 2)) := by
    rw [show 1 / I * J = J / I by ring, div_le_iff₀ hIpos]
    calc J ≤ I / (m + 2) / 16 := hJup
      _ = 1 / (16 * ((m : ℝ) + 2)) * I := by field_simp
  exact ⟨g1, g2⟩
