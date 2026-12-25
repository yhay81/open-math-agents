import OMAStatements.S_mo_351244
import Mathlib

open OMA.S_mo_351244 PowerSeries MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_351244.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    exact bernoulli_eq_zero_of_odd ⟨k, rfl⟩ (by omega)
  · intro f
    have hev : ∀ n : ℕ, PowerSeries.coeff n (evenPart f) =
        (2 : ℚ)⁻¹ * (PowerSeries.coeff n f + (-1 : ℚ) ^ n * PowerSeries.coeff n f) := by
      intro n
      simp only [evenPart, PowerSeries.coeff_smul, map_add, PowerSeries.coeff_rescale, smul_eq_mul]
    have hodd : ∀ n : ℕ, PowerSeries.coeff n (oddPart f) =
        (2 : ℚ)⁻¹ * (PowerSeries.coeff n f - (-1 : ℚ) ^ n * PowerSeries.coeff n f) := by
      intro n
      simp only [oddPart, PowerSeries.coeff_smul, map_sub, PowerSeries.coeff_rescale, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext n
      simp only [map_add, hev n, hodd n]; ring
    · ext n
      simp only [evenPart, PowerSeries.coeff_smul, map_add, PowerSeries.coeff_rescale, smul_eq_mul]
      have hsq : (-1 : ℚ) ^ (n * 2) = 1 := by
        rw [mul_comm, pow_mul]; norm_num
      ring_nf; rw [hsq]; ring
    · intro k
      rw [hev (2 * k + 1), pow_succ, pow_mul]; norm_num
    · intro k
      rw [hev (2 * k), pow_mul]; norm_num; ring
    · intro k
      rw [hodd (2 * k), pow_mul]; norm_num
    · intro k
      rw [hodd (2 * k + 1), pow_succ, pow_mul]; norm_num; ring
  · let πAT : MvPolynomial (Option ℕ) ℚ →ₐ[ℚ] MvPolynomial (Option ℕ) ℚ :=
      MvPolynomial.aeval (fun o => match o with | none => MvPolynomial.X none | some _ => 0)
    let πsv : MvPolynomial (Option ℕ) ℚ →ₐ[ℚ] MvPolynomial (Option ℕ) ℚ :=
      MvPolynomial.aeval (fun o => match o with | none => 0 | some k => MvPolynomial.X (some k))
    refine ⟨πAT, πsv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply MvPolynomial.algHom_ext; rintro (_ | k) <;> simp [πAT]
    · apply MvPolynomial.algHom_ext; rintro (_ | k) <;> simp [πsv]
    · simp [πAT]
    · intro k; simp [πAT]
    · simp [πsv]
    · intro k; simp [πsv]
    · intro g
      induction g using MvPolynomial.induction_on with
      | C a =>
        simp [πAT, πsv]
      | add p q hp hq =>
        simp only [map_add, hp, hq]
      | mul_X p o hp =>
        cases o <;> simp [πAT, πsv, map_mul]
    · intro g
      induction g using MvPolynomial.induction_on with
      | C a =>
        simp [πAT, πsv]
      | add p q hp hq =>
        simp only [map_add, hp, hq]
      | mul_X p o hp =>
        cases o <;> simp [πAT, πsv, map_mul]
