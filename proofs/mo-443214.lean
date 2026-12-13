import OMAStatements.S_mo_443214
import Mathlib.Data.NNReal.Basic

theorem OMA.solution : type_of% @OMA.S_mo_443214.main := by
  intro A _ ν h0 h1 hmul hmax
  have hneg1 : ν (-1) = 1 := by
    have hsq : ν (-1) * ν (-1) = 1 := by
      rw [← hmul, neg_mul_neg, one_mul, h1]
    rcases lt_trichotomy (ν (-1)) 1 with hlt | heq | hgt
    · exfalso
      have : ν (-1) * ν (-1) < 1 := by
        calc ν (-1) * ν (-1) ≤ ν (-1) * 1 := mul_le_mul_of_nonneg_left (le_of_lt hlt) zero_le
          _ = ν (-1) := mul_one _
          _ < 1 := hlt
      exact ne_of_lt this hsq
    · exact heq
    · exfalso
      have : 1 < ν (-1) * ν (-1) := by
        calc (1 : NNReal) < ν (-1) := hgt
          _ = ν (-1) * 1 := (mul_one _).symm
          _ ≤ ν (-1) * ν (-1) := mul_le_mul_of_nonneg_left (le_of_lt hgt) zero_le
      exact ne_of_gt this hsq
  have hneg : ∀ a : A, ν (-a) = ν a := by
    intro a
    rw [← neg_one_mul, hmul, hneg1, one_mul]
  refine ⟨?_, hneg, ?_⟩
  · intro a b
    exact (hmax a b).trans (max_le (le_add_of_nonneg_right zero_le) (le_add_of_nonneg_left zero_le))
  · intro a b hne
    have haux : ∀ x y : A, ν x < ν y → ν (x + y) = max (ν x) (ν y) := by
      intro x y hlt
      apply le_antisymm (hmax x y)
      rw [max_eq_right (le_of_lt hlt)]
      have hstep : ν y ≤ max (ν (x + y)) (ν x) := by
        calc ν y = ν ((x + y) + (-x)) := by rw [add_neg_cancel_comm]
          _ ≤ max (ν (x + y)) (ν (-x)) := hmax _ _
          _ = max (ν (x + y)) (ν x) := by rw [hneg]
      rcases le_max_iff.mp hstep with h | h
      · exact h
      · exact absurd h (not_le_of_gt hlt)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact haux a b hlt
    · rw [add_comm, max_comm]
      exact haux b a hgt
