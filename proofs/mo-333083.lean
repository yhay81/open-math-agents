import OMAStatements.S_mo_333083
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_333083.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    set m : ℤ := 2 * d - 3
    have h1 : m ^ 2 = 17 := by dsimp only [m]; nlinarith
    have hlo : -4 ≤ m := by nlinarith
    have hhi : m ≤ 4 := by nlinarith
    interval_cases m <;> norm_num at h1
  · intro d hd
    dsimp only
    constructor
    · ring
    · nlinarith
  · intro χ A c k g χC hA hc hg hχC hk
    constructor
    · linarith
    · intro hclt
      -- From k^2 ≤ A*c and 4*A < c + 2 - 2*χ, need 2*c + 4*k + 2 - 2*χ > 0
      -- i.e. (c + 1 - χ) + 2*k > 0. Since k >= -sqrt(A*c), need 4*A*c < (c + 1 - χ)^2
      -- Wait: 4*A*c < (c + 2 - 2*χ)*c ≤ (c + 1 - χ)^2? Check!
      -- (c + 1 - χ)^2 - c*(c + 2 - 2*χ) = (1 - χ)^2 ≥ 0!!
      have hsq : c * (4 * A + 2 * χ - 2) < c * c ∨ c = 0 := by
        by_cases hc0 : c = 0
        · right; exact hc0
        · left; exact mul_lt_mul_of_pos_left hclt (lt_of_le_of_ne hc (Ne.symm hc0))
      rcases hsq with hlt | rfl
      · have hpos1 : 0 < c + 1 - χ := by linarith
        have hpos : 0 < c + 2 * k + 1 - χ := by
          by_cases hk0 : 0 ≤ k
          · linarith
          · have hsq2 : (2 * k) ^ 2 < (c + 1 - χ) ^ 2 := by nlinarith [sq_nonneg (1 - χ)]
            nlinarith
        linarith
      · have : k = 0 := by nlinarith
        linarith
