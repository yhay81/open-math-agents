import OMAStatements.S_mo_303403
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_303403.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K r hK
    dsimp only
    set R := 1 / Real.sqrt K
    have hRsq : R ^ 2 = 1 / K := by
      simp only [R, div_pow, one_pow, Real.sq_sqrt (le_of_lt hK)]
    have htrig : Real.sin (r / R) ^ 2 = 1 - Real.cos (r / R) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (r / R)]
    have hKne : K ≠ 0 := ne_of_gt hK
    calc (2 * Real.pi * R * Real.sin (r / R)) ^ 2
        = 4 * Real.pi ^ 2 * R ^ 2 * Real.sin (r / R) ^ 2 := by ring
      _ = 4 * Real.pi ^ 2 * (1 / K) * (1 - Real.cos (r / R) ^ 2) := by rw [hRsq, htrig]
      _ = 4 * Real.pi * (2 * Real.pi * (1 / K) * (1 - Real.cos (r / R))) -
          K * (2 * Real.pi * (1 / K) * (1 - Real.cos (r / R))) ^ 2 := by
          field_simp [hKne]; ring
      _ = 4 * Real.pi * (2 * Real.pi * R ^ 2 * (1 - Real.cos (r / R))) -
          K * (2 * Real.pi * R ^ 2 * (1 - Real.cos (r / R))) ^ 2 := by rw [hRsq]
  · intro K r hK
    dsimp only
    set R := 1 / Real.sqrt (-K)
    have hRsq : R ^ 2 = 1 / (-K) := by
      simp only [R, div_pow, one_pow, Real.sq_sqrt (by linarith : 0 ≤ -K)]
    have hhyp : Real.sinh (r / R) ^ 2 = Real.cosh (r / R) ^ 2 - 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq (r / R)]
    have hKne : K ≠ 0 := ne_of_lt hK
    calc (2 * Real.pi * R * Real.sinh (r / R)) ^ 2
        = 4 * Real.pi ^ 2 * R ^ 2 * Real.sinh (r / R) ^ 2 := by ring
      _ = 4 * Real.pi ^ 2 * (1 / (-K)) * (Real.cosh (r / R) ^ 2 - 1) := by rw [hRsq, hhyp]
      _ = 4 * Real.pi * (2 * Real.pi * (1 / (-K)) * (Real.cosh (r / R) - 1)) -
          K * (2 * Real.pi * (1 / (-K)) * (Real.cosh (r / R) - 1)) ^ 2 := by
          field_simp [hKne]; ring
      _ = 4 * Real.pi * (2 * Real.pi * R ^ 2 * (Real.cosh (r / R) - 1)) -
          K * (2 * Real.pi * R ^ 2 * (Real.cosh (r / R) - 1)) ^ 2 := by rw [hRsq]
  · intro r; ring
  · intro A K₁ K₂ P₁ P₂ hA hK hP₁ hP₂ h1 h2
    have hsq : P₂ ^ 2 < P₁ ^ 2 := by
      have hA2 : 0 < A ^ 2 := sq_pos_of_pos hA
      nlinarith
    nlinarith
