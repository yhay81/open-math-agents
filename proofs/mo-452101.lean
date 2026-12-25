import OMAStatements.S_mo_452101
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_452101.main := by
  intro x y hx hy hne
  have haux : ∀ u v : ℂ, 1 < ‖u‖ → 1 < ‖v‖ → ‖v‖ < ‖u‖ →
      Summable (fun i : ℕ => ‖1 / (u ^ (i + 1) - v ^ (i + 1))‖) := by
    intro u v hu hv hvu
    have hrat_lt : ‖v‖ / ‖u‖ < 1 := (div_lt_one (by linarith)).mpr hvu
    have hrat_nn : 0 ≤ ‖v‖ / ‖u‖ := by positivity
    have hgap : 0 < 1 - ‖v‖ / ‖u‖ := by linarith
    have hinv_lt : ‖u‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hu
    have hgeom : Summable (fun i : ℕ => ((1 - ‖v‖ / ‖u‖)⁻¹ * ‖u‖⁻¹) * (‖u‖⁻¹) ^ i) :=
      (summable_geometric_of_lt_one (by positivity) hinv_lt).mul_left _
    refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_) hgeom
    have hpow_le : ‖v‖ ^ (i + 1) / ‖u‖ ^ (i + 1) ≤ ‖v‖ / ‖u‖ := by
      rw [← div_pow]
      exact pow_le_of_le_one hrat_nn hrat_lt.le (Nat.succ_ne_zero i)
    have hden_ge : (1 - ‖v‖ / ‖u‖) * ‖u‖ ^ (i + 1) ≤ ‖u ^ (i + 1) - v ^ (i + 1)‖ := by
      have h1 : ‖u‖ ^ (i + 1) - ‖v‖ ^ (i + 1) ≤ ‖u ^ (i + 1) - v ^ (i + 1)‖ := by
        simpa [norm_pow] using norm_sub_norm_le (u ^ (i + 1)) (v ^ (i + 1))
      have h2 : (1 - ‖v‖ / ‖u‖) * ‖u‖ ^ (i + 1) ≤ ‖u‖ ^ (i + 1) - ‖v‖ ^ (i + 1) := by
        have hpos : 0 < ‖u‖ ^ (i + 1) := by positivity
        have : ‖v‖ ^ (i + 1) ≤ (‖v‖ / ‖u‖) * ‖u‖ ^ (i + 1) := by
          exact (div_le_iff₀ hpos).mp hpow_le
        linarith
      exact h2.trans h1
    have hpos_lhs : 0 < (1 - ‖v‖ / ‖u‖) * ‖u‖ ^ (i + 1) := by positivity
    rw [norm_div, norm_one]
    calc 1 / ‖u ^ (i + 1) - v ^ (i + 1)‖
        ≤ 1 / ((1 - ‖v‖ / ‖u‖) * ‖u‖ ^ (i + 1)) := one_div_le_one_div_of_le hpos_lhs hden_ge
      _ = ((1 - ‖v‖ / ‖u‖)⁻¹ * ‖u‖⁻¹) * (‖u‖⁻¹) ^ i := by
          rw [pow_succ', one_div, inv_pow, ← mul_inv, ← mul_inv, mul_assoc]
  have hnorm : Summable (fun i : ℕ => ‖1 / (x ^ (i + 1) - y ^ (i + 1))‖) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := haux y x hy hx hlt
      refine h.congr fun i => ?_
      rw [show y ^ (i + 1) - x ^ (i + 1) = -(x ^ (i + 1) - y ^ (i + 1)) by ring,
          div_neg, norm_neg]
    · exact haux x y hx hy hgt
  exact ⟨hnorm.of_norm, hnorm⟩
