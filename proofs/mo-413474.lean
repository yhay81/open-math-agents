import OMAStatements.S_mo_413474
import Mathlib

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_413474.main := by
  let u : PowerSeries ℚ := 1 - rescale (-1 : ℚ) (exp ℚ)
  have hce : ∀ c : ℚ, constantCoeff (rescale c (exp ℚ)) = 1 := fun c => by
    rw [← coeff_zero_eq_constantCoeff, coeff_rescale, coeff_exp]; simp
  have hu0 : constantCoeff u = 0 := by
    simp [u, hce]
  have hu_eq : ∃ v : PowerSeries ℚ, u = X * v := by
    refine ⟨mk fun n => coeff (n + 1) u, ?_⟩
    ext n
    cases n with
    | zero => simp [hu0]
    | succ n => simp [coeff_succ_X_mul]
  obtain ⟨v, hv⟩ := hu_eq
  have hv0 : constantCoeff v = 1 := by
    have h1 : coeff 1 u = 1 := by
      simp [u, coeff_rescale, coeff_exp]
    rw [hv, coeff_succ_X_mul, coeff_zero_eq_constantCoeff] at h1
    exact h1
  have hv_unit : IsUnit v := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hv0]
    exact isUnit_one
  let Td : PowerSeries ℚ := ((hv_unit.unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)
  have hTd_v : Td * v = 1 := by
    dsimp [Td]
    have h := hv_unit.unit.inv_mul
    rw [hv_unit.unit_spec] at h
    exact h
  have hTd_u : Td * u = X := by
    rw [hv, show Td * (X * v) = X * (Td * v) by ring, hTd_v, mul_one]
  have hTd0 : constantCoeff Td = 1 := by
    have := congrArg constantCoeff hTd_v
    rw [map_mul, hv0, mul_one, map_one] at this
    exact this
  have hderiv_rescale_exp : ∀ c : ℚ, derivative ℚ (rescale c (exp ℚ)) = C c * rescale c (exp ℚ) := by
    intro c
    ext n
    rw [coeff_derivative, coeff_rescale, coeff_exp, coeff_C_mul, coeff_rescale, coeff_exp]
    have hf : ((n + 1).factorial : ℚ) = ((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ) := by
      exact_mod_cast Nat.factorial_succ n
    have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [pow_succ, hf, map_div₀]
    simp only [map_one, map_mul, map_natCast, Algebra.algebraMap_self_apply]
    push_cast at hn1 ⊢
    field_simp [hn1]
  have hderiv_u : derivative ℚ u = 1 - u := by
    unfold u
    rw [map_sub, derivative_one, zero_sub, hderiv_rescale_exp (-1)]
    simp
  have hmain : ∀ (n : ℕ) (d : ℤ),
      coeff n (rescale (d : ℚ) (exp ℚ) * Td ^ (n + 1)) = Ring.choose ((d : ℚ) + n) n := by
    intro n
    induction n with
    | zero =>
      intro d
      simp [coeff_zero_eq_constantCoeff, hTd0, hce]
    | succ n ih =>
      intro d
      let P : PowerSeries ℚ := rescale (d : ℚ) (exp ℚ) * Td ^ (n + 1)
      have hPu : P * u ^ (n + 1) = rescale (d : ℚ) (exp ℚ) * X ^ (n + 1) := by
        calc P * u ^ (n + 1) = rescale (d : ℚ) (exp ℚ) * (Td * u) ^ (n + 1) := by
              simp only [P, mul_pow]; ring
          _ = rescale (d : ℚ) (exp ℚ) * X ^ (n + 1) := by rw [hTd_u]
      have hdiff := congrArg (derivative ℚ) hPu
      simp only [Derivation.leibniz, smul_eq_mul, derivative_pow, hderiv_u,
        hderiv_rescale_exp (d : ℚ), derivative_X, mul_one] at hdiff
      have hu_ne : u ^ n ≠ 0 := by
        apply pow_ne_zero
        intro h0; have := congrArg (coeff 1) h0
        simp [u, coeff_rescale, coeff_exp] at this
      have hcancel : (derivative ℚ P * u + C ((n + 1 : ℕ) : ℚ) * P * (1 - u)) * u ^ n =
          (C (d : ℚ) * P * u + C ((n + 1 : ℕ) : ℚ) * (rescale (d : ℚ) (exp ℚ) * Td ^ n)) * u ^ n := by
        have hC_nsmul : ∀ (m : ℕ) (f : PowerSeries ℚ), m • f = C (m : ℚ) * f := fun m f => by
          rw [nsmul_eq_mul, map_natCast]
        have hL : (derivative ℚ P * u + C ((n + 1 : ℕ) : ℚ) * P * (1 - u)) * u ^ n =
            u ^ (n + 1) * derivative ℚ P + P * ((n + 1 : ℕ) • u ^ n * (1 - u)) := by
          rw [pow_succ, hC_nsmul]; ring
        have hR : (C (d : ℚ) * P * u + C ((n + 1 : ℕ) : ℚ) * (rescale (d : ℚ) (exp ℚ) * Td ^ n)) * u ^ n =
            C (d : ℚ) * (rescale (d : ℚ) (exp ℚ) * X ^ (n + 1)) +
              C ((n + 1 : ℕ) : ℚ) * (rescale (d : ℚ) (exp ℚ) * (Td * u) ^ n) := by
          rw [← hPu, mul_pow]; ring
        rw [hL, hR, hTd_u, hC_nsmul]
        have hnat_C : ((n + 1 : ℕ) : PowerSeries ℚ) = C ((n + 1 : ℕ) : ℚ) := (map_natCast C (n + 1)).symm
        simp only [Nat.add_sub_cancel, hnat_C] at hdiff ⊢
        linear_combination hdiff
      have hrel : derivative ℚ P * u + C ((n + 1 : ℕ) : ℚ) * P * (1 - u) =
          C (d : ℚ) * P * u + C ((n + 1 : ℕ) : ℚ) * (rescale (d : ℚ) (exp ℚ) * Td ^ n) :=
        mul_right_cancel₀ hu_ne hcancel
      have hrelTd := congrArg (fun f => f * Td) hrel
      have hXrel : X * derivative ℚ P + C ((n + 1 : ℕ) : ℚ) * (P * Td) - C ((n + 1 : ℕ) : ℚ) * (X * P) =
          C (d : ℚ) * (X * P) + C ((n + 1 : ℕ) : ℚ) * P := by
        have h1 : (derivative ℚ P * u + C ((n + 1 : ℕ) : ℚ) * P * (1 - u)) * Td =
            X * derivative ℚ P + C ((n + 1 : ℕ) : ℚ) * (P * Td) - C ((n + 1 : ℕ) : ℚ) * (X * P) := by
          calc _ = (Td * u) * derivative ℚ P + C ((n + 1 : ℕ) : ℚ) * (P * Td) -
                  C ((n + 1 : ℕ) : ℚ) * ((Td * u) * P) := by ring
            _ = _ := by rw [hTd_u]
        have h2 : (C (d : ℚ) * P * u + C ((n + 1 : ℕ) : ℚ) * (rescale (d : ℚ) (exp ℚ) * Td ^ n)) * Td =
            C (d : ℚ) * (X * P) + C ((n + 1 : ℕ) : ℚ) * P := by
          calc _ = C (d : ℚ) * ((Td * u) * P) + C ((n + 1 : ℕ) : ℚ) * (rescale (d : ℚ) (exp ℚ) * Td ^ (n + 1)) := by
                rw [pow_succ]; ring
            _ = _ := by rw [hTd_u]
        rw [h1, h2] at hrelTd
        exact hrelTd
      have hcoef := congrArg (coeff (n + 1)) hXrel
      simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_derivative] at hcoef
      have hsimp : ((n + 1 : ℕ) : ℚ) * coeff (n + 1) (P * Td) =
          ((d : ℚ) + ((n + 1 : ℕ) : ℚ)) * coeff n P := by
        push_cast at hcoef ⊢
        linarith
      have hn1_ne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have heq_rec : coeff (n + 1) (rescale (d : ℚ) (exp ℚ) * Td ^ (n + 2)) =
          ((d : ℚ) + ((n + 1 : ℕ) : ℚ)) / ((n + 1 : ℕ) : ℚ) * coeff n P := by
        rw [show rescale (d : ℚ) (exp ℚ) * Td ^ (n + 2) = P * Td by
          simp only [P, pow_succ]; ring]
        field_simp [hn1_ne]; linarith
      rw [heq_rec, ih d]
      have hchoose : Ring.choose ((d : ℚ) + ((n + 1 : ℕ) : ℚ)) (n + 1) =
          ((d : ℚ) + ((n + 1 : ℕ) : ℚ)) / ((n + 1 : ℕ) : ℚ) * Ring.choose ((d : ℚ) + n) n := by
        have harg : (d : ℚ) + ((n + 1 : ℕ) : ℚ) = (d : ℚ) + n + 1 := by push_cast; ring
        rw [harg]
        have hmul := Ring.choose_add_smul_choose ((d : ℚ) + n) n 1
        simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.cast_one] at hmul
        field_simp [hn1_ne]
        linarith
      exact hchoose.symm
  refine ⟨Td, hTd_u, hmain, fun n d => ?_⟩
  have hd_eq : (d : ℚ) = ((d : ℤ) : ℚ) := by simp
  rw [hd_eq, hmain n (d : ℤ)]
  have hcard : Fintype.card (Sym (Fin (n + 1)) d) = Nat.choose (d + n) n := by
    rw [Sym.card_sym_eq_choose, Fintype.card_fin]
    have h1 : n + 1 + d - 1 = d + n := by omega
    rw [h1, Nat.choose_symm_of_eq_add (by omega : d + n = d + n)]
  rw [hcard]
  have harg : ((d : ℤ) : ℚ) + (n : ℚ) = ((d + n : ℕ) : ℚ) := by push_cast; ring
  rw [harg, Ring.choose_natCast]
