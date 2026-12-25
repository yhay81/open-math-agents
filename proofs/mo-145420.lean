import OMAStatements.S_mo_145420
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_145420.main := by
  intro R _ J A hJ hinj hsurj
  constructor
  · intro hanti
    rcases hsurj A with ⟨C, hC⟩
    refine ⟨-C * J, ?_⟩
    have h2 : (C + C) * J = A * J := by rw [hC]
    have hJA : J * A = -(A * J) := eq_neg_of_add_eq_zero_left hanti
    calc
      A = A * (-1) * (-1) := by noncomm_ring
      _ = -(A * (J * J)) := by rw [hJ]; noncomm_ring
      _ = -(A * J) * J := by rw [← mul_assoc]; noncomm_ring
      _ = J * A * J := by rw [← hJA]
      _ = J * (C + C) * J := by rw [hC]
      _ = (J * C * J) + (J * C * J) := by noncomm_ring
      _ = (-C * J) * J - J * (-C * J) := by
        have h1 : (-C * J) * J = C := by
          rw [mul_assoc, hJ]; noncomm_ring
        have h2' : J * (-C * J) = -(J * C * J) := by noncomm_ring
        rw [h1, h2']
        have hJC : J * (C + C) * J = (C + C) := by
          calc
            J * (C + C) * J = J * A * J := by rw [hC]
            _ = -(A * J) * J := by rw [hJA]
            _ = -(A * (J * J)) := by noncomm_ring
            _ = A := by rw [hJ]; noncomm_ring
            _ = C + C := hC.symm
        calc
          J * C * J + J * C * J = J * (C + C) * J := by noncomm_ring
          _ = C + C := hJC
          _ = C - -(J * C * J) := by
            have heq : J * C * J = C := hinj (by
              calc
                J * C * J + J * C * J = J * (C + C) * J := by noncomm_ring
                _ = C + C := hJC)
            rw [heq]; noncomm_ring
  · rintro ⟨B, rfl⟩
    calc
      J * (B * J - J * B) + (B * J - J * B) * J
          = J * B * J - (J * J) * B + B * (J * J) - J * B * J := by noncomm_ring
      _ = J * B * J - (-1) * B + B * (-1) - J * B * J := by rw [hJ]
      _ = 0 := by noncomm_ring
