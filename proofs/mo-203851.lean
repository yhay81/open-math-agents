import OMAStatements.S_mo_203851
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_203851.main := by
  intro s hs_neg hs_pos hz_s hz_1s hcos_ne
  have hs_ne1 : s ≠ 1 := by
    have := hs_pos 0; simpa using this
  have h1s_ne1 : 1 - s ≠ 1 := by
    intro h; have hs0 : s = 0 := by linear_combination -h
    exact (by simpa using hs_neg 0 : s ≠ 0) hs0
  have h1s_neg : ∀ n : ℕ, 1 - s ≠ -(n : ℂ) := by
    intro n h
    have : s = (n : ℂ) + 1 := by linear_combination -h
    exact hs_pos n this
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero h2_ne hpi_ne
  have h2pi_cpow : ∀ w : ℂ, (2 * (Real.pi : ℂ)) ^ w = (2 : ℂ) ^ w * (Real.pi : ℂ) ^ w := by
    intro w
    have h2r : (0 : ℝ) ≤ 2 := by norm_num
    have hpir : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
    simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using
      Complex.mul_cpow_ofReal_nonneg h2r hpir w
  have h2_sub : (2 : ℂ) * (2 : ℂ) ^ (-s) = (2 : ℂ) ^ (1 - s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ h2_ne, Complex.cpow_one]
  have h2_add : (2 : ℂ) * (2 : ℂ) ^ (s - 1) = (2 : ℂ) ^ s := by
    conv_rhs => rw [show s = 1 + (s - 1) by ring]
    rw [Complex.cpow_add _ _ h2_ne, Complex.cpow_one]
  have heq2_raw := riemannZeta_one_sub hs_neg hs_ne1
  have heq1_raw := riemannZeta_one_sub h1s_neg h1s_ne1
  have hcos_sin : Complex.cos ((Real.pi : ℂ) * (1 - s) / 2) = Complex.sin ((Real.pi : ℂ) * s / 2) := by
    rw [show (Real.pi : ℂ) * (1 - s) / 2 = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * s / 2 by ring]
    exact Complex.cos_pi_div_two_sub _
  rw [sub_sub_cancel, hcos_sin] at heq1_raw
  have h1 : riemannZeta s / riemannZeta (1 - s) =
      (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) * Complex.sin ((Real.pi : ℂ) * s / 2) *
        Complex.Gamma (1 - s) := by
    rw [div_eq_iff hz_1s]
    rw [heq1_raw, show -(1 - s) = s - 1 by ring, h2pi_cpow (s - 1)]
    calc 2 * ((2 : ℂ) ^ (s - 1) * (Real.pi : ℂ) ^ (s - 1)) * Complex.Gamma (1 - s) *
          Complex.sin ((Real.pi : ℂ) * s / 2) * riemannZeta (1 - s)
        = (2 * (2 : ℂ) ^ (s - 1)) * (Real.pi : ℂ) ^ (s - 1) *
          Complex.sin ((Real.pi : ℂ) * s / 2) * Complex.Gamma (1 - s) * riemannZeta (1 - s) := by ring
      _ = (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) *
          Complex.sin ((Real.pi : ℂ) * s / 2) * Complex.Gamma (1 - s) * riemannZeta (1 - s) := by
            rw [h2_add]
  have h2 : riemannZeta (1 - s) / riemannZeta s =
      (2 : ℂ) ^ (1 - s) * (Real.pi : ℂ) ^ (-s) * Complex.cos ((Real.pi : ℂ) * s / 2) *
        Complex.Gamma s := by
    rw [div_eq_iff hz_s]
    rw [heq2_raw, h2pi_cpow (-s)]
    calc 2 * ((2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s)) * Complex.Gamma s *
          Complex.cos ((Real.pi : ℂ) * s / 2) * riemannZeta s
        = (2 * (2 : ℂ) ^ (-s)) * (Real.pi : ℂ) ^ (-s) *
          Complex.cos ((Real.pi : ℂ) * s / 2) * Complex.Gamma s * riemannZeta s := by ring
      _ = (2 : ℂ) ^ (1 - s) * (Real.pi : ℂ) ^ (-s) *
          Complex.cos ((Real.pi : ℂ) * s / 2) * Complex.Gamma s * riemannZeta s := by
            rw [h2_sub]
  have hGs_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hs_neg
  have hG1s_ne : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero h1s_neg
  have h3 : OMA.S_mo_203851.Psi s / OMA.S_mo_203851.Psi (1 - s) =
      Complex.tan ((Real.pi : ℂ) * s / 2) := by
    have hp1 : (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 := by
      simp [Complex.cpow_eq_zero_iff, h2pi_ne]
    have hp2 : (2 * (Real.pi : ℂ)) ^ (-(1 - s)) ≠ 0 := by
      simp [Complex.cpow_eq_zero_iff, h2pi_ne]
    have hPsi_s : OMA.S_mo_203851.Psi s =
        riemannZeta s * riemannZeta (1 - s) / (2 * Complex.cos ((Real.pi : ℂ) * s / 2)) := by
      unfold OMA.S_mo_203851.Psi
      rw [eq_div_iff (mul_ne_zero h2_ne hcos_ne)]
      linear_combination -riemannZeta s * heq2_raw
    have hPsi_1s : OMA.S_mo_203851.Psi (1 - s) * (2 * Complex.sin ((Real.pi : ℂ) * s / 2)) =
        riemannZeta (1 - s) * riemannZeta s := by
      unfold OMA.S_mo_203851.Psi
      linear_combination -riemannZeta (1 - s) * heq1_raw
    rw [Complex.tan_eq_sin_div_cos]
    have hPsi1s_ne : OMA.S_mo_203851.Psi (1 - s) ≠ 0 := by
      unfold OMA.S_mo_203851.Psi
      exact mul_ne_zero (mul_ne_zero hp2 hG1s_ne) (pow_ne_zero 2 hz_1s)
    rw [div_eq_div_iff hPsi1s_ne hcos_ne]
    have hprod_eq : OMA.S_mo_203851.Psi s * (2 * Complex.cos ((Real.pi : ℂ) * s / 2)) =
        OMA.S_mo_203851.Psi (1 - s) * (2 * Complex.sin ((Real.pi : ℂ) * s / 2)) := by
      rw [hPsi_s, div_mul_cancel₀ _ (mul_ne_zero h2_ne hcos_ne), hPsi_1s, mul_comm]
    linear_combination (1 / 2 : ℂ) * hprod_eq
  exact ⟨h1, h2, h3⟩
