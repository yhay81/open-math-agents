import OMAStatements.S_mo_334813

theorem OMA.solution : type_of% @OMA.S_mo_334813.main := by
  intro M n A d G hn hA hG
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have h2mn_neg : (2 : ℝ) - (n : ℝ) < 0 := by linarith
  constructor
  · -- Part 1: Constant rescaling g' = lam² g leaves A invariant
    intro lam hlam p q hd
    have hlam_pow_pos : 0 < lam ^ ((2 : ℝ) - (n : ℝ)) := Real.rpow_pos_of_pos hlam _
    rw [abs_mul, abs_of_pos hlam_pow_pos, Real.mul_rpow (le_of_lt hlam) (le_of_lt hd)]
    calc
      lam ^ ((2 : ℝ) - (n : ℝ)) * |G p q|
          ≤ lam ^ ((2 : ℝ) - (n : ℝ)) * (A * (d p q) ^ ((2 : ℝ) - (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (hG p q hd) (le_of_lt hlam_pow_pos)
      _ = A * (lam ^ ((2 : ℝ) - (n : ℝ)) * (d p q) ^ ((2 : ℝ) - (n : ℝ))) := by ring
  · -- Part 2: Conformal change with C⁻¹ ≤ u^{2/(n-2)} and C⁻¹ d ≤ d' ≤ C d
    intro C u d' hC hu_pos hu_lb hd' p q hd
    have hinv_u : ∀ x : M, (u x)⁻¹ ≤ C ^ (((n : ℝ) - 2) / 2) := by
      intro x
      have h1 := Real.rpow_le_rpow (by positivity) (hu_lb x)
        (show (0 : ℝ) ≤ ((n : ℝ) - 2) / 2 by positivity)
      rw [← Real.rpow_mul (le_of_lt (hu_pos x))] at h1
      have hcancel : (2 : ℝ) / ((n : ℝ) - 2) * (((n : ℝ) - 2) / 2) = 1 := by
        have hne : (n : ℝ) - 2 ≠ 0 := ne_of_gt hn2_pos
        field_simp [hne]
      rw [hcancel, Real.rpow_one, Real.inv_rpow (le_of_lt hC)] at h1
      have hCpow_pos : 0 < C ^ (((n : ℝ) - 2) / 2) := Real.rpow_pos_of_pos hC _
      exact (inv_le_comm₀ (hu_pos x) hCpow_pos).mpr h1
    have hd'_pos : 0 < d' p q := lt_of_lt_of_le (by positivity) (hd' p q hd).1
    have hd_pow_le : (d p q) ^ ((2 : ℝ) - (n : ℝ)) ≤
        C ^ ((n : ℝ) - 2) * (d' p q) ^ ((2 : ℝ) - (n : ℝ)) := by
      have hd_lb : C⁻¹ * d' p q ≤ d p q := by
        have := (hd' p q hd).2
        rw [inv_mul_le_iff₀ hC]
        exact this
      have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hd_lb (le_of_lt h2mn_neg)
      rw [Real.mul_rpow (by positivity) (le_of_lt hd'_pos),
        Real.inv_rpow (le_of_lt hC), ← Real.rpow_neg (le_of_lt hC)] at hpow
      have hneg : -((2 : ℝ) - (n : ℝ)) = (n : ℝ) - 2 := by ring
      rwa [hneg] at hpow
    have hup := hinv_u p
    have huq := hinv_u q
    have hprod_u : (u p)⁻¹ * (u q)⁻¹ ≤ C ^ ((n : ℝ) - 2) := by
      calc (u p)⁻¹ * (u q)⁻¹
          ≤ C ^ (((n : ℝ) - 2) / 2) * C ^ (((n : ℝ) - 2) / 2) :=
            mul_le_mul hup huq (inv_nonneg.mpr (le_of_lt (hu_pos q))) (by positivity)
        _ = C ^ (((n : ℝ) - 2) / 2 + ((n : ℝ) - 2) / 2) := (Real.rpow_add hC _ _).symm
        _ = C ^ ((n : ℝ) - 2) := by congr 1; ring
    have hC2 : C ^ ((n : ℝ) - 2) * C ^ ((n : ℝ) - 2) = C ^ (2 * ((n : ℝ) - 2)) := by
      rw [← Real.rpow_add hC]
      congr 1
      ring
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (hu_pos p)),
      abs_of_pos (inv_pos.mpr (hu_pos q))]
    calc
      (u p)⁻¹ * (u q)⁻¹ * |G p q|
          ≤ C ^ ((n : ℝ) - 2) * (A * (d p q) ^ ((2 : ℝ) - (n : ℝ))) :=
            mul_le_mul hprod_u (hG p q hd) (abs_nonneg _) (by positivity)
      _ ≤ C ^ ((n : ℝ) - 2) * (A * (C ^ ((n : ℝ) - 2) * (d' p q) ^ ((2 : ℝ) - (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hd_pow_le hA) (by positivity)
      _ = (C ^ ((n : ℝ) - 2) * C ^ ((n : ℝ) - 2)) * A * (d' p q) ^ ((2 : ℝ) - (n : ℝ)) := by ring
      _ = C ^ (2 * ((n : ℝ) - 2)) * A * (d' p q) ^ ((2 : ℝ) - (n : ℝ)) := by rw [hC2]
