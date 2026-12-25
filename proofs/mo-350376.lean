import OMAStatements.S_mo_350376

theorem OMA.solution : type_of% @OMA.S_mo_350376.main := by
  intro x y p q r s hy
  have h1 : ((p : ℝ) * s - r * q) ^ 2 ≤
      (((p + q * x) ^ 2 + (q * y) ^ 2) / y) * (((r + s * x) ^ 2 + (s * y) ^ 2) / y) := by
    rw [div_mul_div_comm, le_div_iff₀ (mul_pos hy hy)]
    have hcs : ((p + q * x) * (r + s * x) + (q * y) * (s * y)) ^ 2 +
        ((p + q * x) * (s * y) - (r + s * x) * (q * y)) ^ 2 =
        ((p + q * x) ^ 2 + (q * y) ^ 2) * ((r + s * x) ^ 2 + (s * y) ^ 2) := by ring
    have hdet : (p + q * x) * (s * y) - (r + s * x) * (q * y) = ((p : ℝ) * s - r * q) * y := by ring
    rw [hdet] at hcs
    nlinarith [sq_nonneg ((p + q * x) * (r + s * x) + (q * y) * (s * y))]
  refine ⟨h1, fun hne => ?_⟩
  have hge1 : (1 : ℝ) ≤ ((p : ℝ) * s - r * q) ^ 2 := by
    have h1z : (1 : ℤ) ≤ (p * s - r * q) ^ 2 := by
      have habs : 1 ≤ |p * s - r * q| := Int.one_le_abs hne
      nlinarith [sq_abs (p * s - r * q)]
    exact_mod_cast h1z
  linarith
