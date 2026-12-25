import OMAStatements.S_mo_410216
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_410216.main := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨Polynomial.C (-1 / 2 : ℚ), Polynomial.C (1 / 4 : ℚ) * Polynomial.X, ?_⟩
    calc Polynomial.C (-1 / 2 : ℚ) * (Polynomial.X ^ 2 - 2) +
            (Polynomial.C (1 / 4 : ℚ) * Polynomial.X) * (2 * Polynomial.X)
        = (Polynomial.C (-1 / 2 : ℚ) + Polynomial.C (1 / 4 : ℚ) * Polynomial.C (2 : ℚ)) * Polynomial.X ^ 2 +
            Polynomial.C (-1 / 2 : ℚ) * Polynomial.C (-2 : ℚ) := by
          simp only [map_ofNat, map_neg]; ring
      _ = Polynomial.C (0 : ℚ) * Polynomial.X ^ 2 + Polynomial.C (1 : ℚ) := by
          simp only [← map_mul, ← map_add]; norm_num
      _ = 1 := by simp
  · ring
  · intro hu
    have hdeg : (Polynomial.X ^ 2 - 2 * Polynomial.X + 2 : Polynomial ℚ).natDegree = 2 := by
      compute_degree!
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro hu
    have hdeg : (Polynomial.X ^ 2 + 2 * Polynomial.X + 2 : Polynomial ℚ).natDegree = 2 := by
      compute_degree!
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
