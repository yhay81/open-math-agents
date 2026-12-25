import OMAStatements.S_mo_26346
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_26346.main := by
  intro G _ D v k ε hk hε hdual A hA
  constructor
  · have hsum : (∑ g : G, v (D g) / (k + 2)) + (∑ g : G, v g / (k + 2)) = (Fintype.card G : ℝ) := by
      rw [← Finset.sum_add_distrib]
      have hconst : ∀ g : G, v (D g) / (k + 2) + v g / (k + 2) = 1 := by
        intro g
        rw [← add_div, hdual g, div_self hk.ne']
      simp [hconst]
    have heq : ∑ g : G, v (D g) / (k + 2) = ∑ g : G, v g / (k + 2) :=
      Equiv.sum_comp D (fun g => v g / (k + 2))
    linarith
  · calc
      (A.card : ℝ) * (ε * (k + 2)) ^ 2
          = ∑ _g ∈ A, (ε * (k + 2)) ^ 2 := by simp
      _ ≤ ∑ g ∈ A, (v g - (k + 2) / 2) ^ 2 := by
            refine Finset.sum_le_sum fun g hg => ?_
            have h1 : ε * (k + 2) ≤ |v g / (k + 2) - 1 / 2| * (k + 2) :=
              mul_le_mul_of_nonneg_right (hA g hg) hk.le
            have h2 : |v g / (k + 2) - 1 / 2| * (k + 2) = |v g - (k + 2) / 2| := by
              have h3 : (v g / (k + 2) - 1 / 2) * (k + 2) = v g - (k + 2) / 2 := by
                field_simp [hk.ne']
              rw [← h3, abs_mul, abs_of_pos hk]
            rw [h2] at h1
            have hnonneg : 0 ≤ ε * (k + 2) := mul_nonneg hε.le hk.le
            have := sq_le_sq' (by linarith [abs_nonneg (v g - (k + 2) / 2)]) h1
            simpa [sq_abs] using this
      _ ≤ ∑ g : G, (v g - (k + 2) / 2) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun g => sq_nonneg _
