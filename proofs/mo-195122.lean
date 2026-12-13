import OMAStatements.S_mo_195122

-- Problem: Duality of confluent hypergeometric ODE (MathOverflow 195122)
-- Upstream: statements/mo-195122.lean (OMA.S_mo_195122.main)
-- Credit: @yhay81

namespace OMA.P_mo_195122

open OMA.S_mo_195122

private lemma hasDerivAt_rpow_of_pos {z : ℝ} (hz : 0 < z) (p : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ p) (p * z ^ (p - 1)) z :=
  Real.hasDerivAt_rpow_const (Or.inl hz.ne')

private lemma mul_rpow_eq {z : ℝ} (hz : 0 < z) (p : ℝ) :
    z * z ^ p = z ^ (p + 1) := by
  rw [Real.rpow_add_one hz.ne', mul_comm]

end OMA.P_mo_195122

theorem OMA.solution : type_of% @OMA.S_mo_195122.main := by
  constructor
  · intro a c u u' u'' hu hu'
    refine ⟨fun t => (1 - c) * t ^ (-c) * u t + t ^ (1 - c) * u' t,
      fun t => (1 - c) * (-c) * t ^ (-c - 1) * u t +
        2 * (1 - c) * t ^ (-c) * u' t + t ^ (1 - c) * u'' t, ?_, ?_, ?_⟩
    · intro z hz
      have h1 : HasDerivAt (fun t : ℝ => t ^ (1 - c)) ((1 - c) * z ^ (-c)) z := by
        simpa [show (1 - c) - 1 = -c by ring] using OMA.P_mo_195122.hasDerivAt_rpow_of_pos hz (1 - c)
      exact h1.mul (hu z hz)
    · intro z hz
      have h1 : HasDerivAt (fun t : ℝ => t ^ (-c)) ((-c) * z ^ (-c - 1)) z :=
        OMA.P_mo_195122.hasDerivAt_rpow_of_pos hz (-c)
      have h2 : HasDerivAt (fun t : ℝ => t ^ (1 - c)) ((1 - c) * z ^ (-c)) z := by
        simpa [show (1 - c) - 1 = -c by ring] using OMA.P_mo_195122.hasDerivAt_rpow_of_pos hz (1 - c)
      have ht1 : HasDerivAt (fun t : ℝ => (1 - c) * t ^ (-c) * u t)
          ((1 - c) * ((-c) * z ^ (-c - 1)) * u z + (1 - c) * z ^ (-c) * u' z) z :=
        (h1.const_mul (1 - c)).mul (hu z hz)
      have ht2 : HasDerivAt (fun t : ℝ => t ^ (1 - c) * u' t)
          ((1 - c) * z ^ (-c) * u' z + z ^ (1 - c) * u'' z) z :=
        h2.mul (hu' z hz)
      exact (ht1.add ht2).congr_deriv (by ring)
    · intro z hz
      have hz1 : z * z ^ (-c - 1) = z ^ (-c) := by
        simpa [show (-c - 1) + 1 = -c by ring] using OMA.P_mo_195122.mul_rpow_eq hz (-c - 1)
      have hz2 : z * z ^ (-c) = z ^ (1 - c) := by
        simpa [show -c + 1 = 1 - c by ring] using OMA.P_mo_195122.mul_rpow_eq hz (-c)
      calc
        z * ((1 - c) * (-c) * z ^ (-c - 1) * u z +
            2 * (1 - c) * z ^ (-c) * u' z + z ^ (1 - c) * u'' z) +
          (c - z) * ((1 - c) * z ^ (-c) * u z + z ^ (1 - c) * u' z) -
          a * (z ^ (1 - c) * u z)
        _ = (1 - c) * (-c) * (z * z ^ (-c - 1)) * u z +
            2 * (1 - c) * (z * z ^ (-c)) * u' z +
            z * (z ^ (1 - c) * u'' z) +
            c * (1 - c) * z ^ (-c) * u z -
            (1 - c) * (z * z ^ (-c)) * u z +
            (c - z) * z ^ (1 - c) * u' z -
            a * (z ^ (1 - c) * u z) := by ring
        _ = (1 - c) * (-c) * z ^ (-c) * u z +
            2 * (1 - c) * z ^ (1 - c) * u' z +
            z * (z ^ (1 - c) * u'' z) +
            c * (1 - c) * z ^ (-c) * u z -
            (1 - c) * z ^ (1 - c) * u z +
            (c - z) * z ^ (1 - c) * u' z -
            a * (z ^ (1 - c) * u z) := by rw [hz1, hz2]
        _ = z ^ (1 - c) * (z * u'' z + ((2 - c) - z) * u' z - (1 + a - c) * u z) := by ring
  · decide
