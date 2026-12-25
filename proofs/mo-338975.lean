import OMAStatements.S_mo_338975
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_338975.main := by
  refine ⟨?_, by decide, ?_, ?_⟩
  · intro R _ w₁ w₂ x y u
    have h1 : ((u : R) ^ w₁ * (x : R) = (x : R)) ↔ u ^ w₁ = 1 := by
      constructor
      · intro h; apply Units.ext
        have := congrArg (· * (x.inv : R)) h
        simpa [mul_assoc, x.val_inv] using this
      · intro h; have hv := congrArg Units.val h; change (u : R) ^ w₁ = 1 at hv; rw [hv, one_mul]
    have h2 : ((u : R) ^ w₂ * (y : R) = (y : R)) ↔ u ^ w₂ = 1 := by
      constructor
      · intro h; apply Units.ext
        have := congrArg (· * (y.inv : R)) h
        simpa [mul_assoc, y.val_inv] using this
      · intro h; have hv := congrArg Units.val h; change (u : R) ^ w₂ = 1 at hv; rw [hv, one_mul]
    rw [h1, h2]
    constructor
    · rintro ⟨hu1, hu2⟩
      have hd1 : orderOf u ∣ w₁ := orderOf_dvd_of_pow_eq_one hu1
      have hd2 : orderOf u ∣ w₂ := orderOf_dvd_of_pow_eq_one hu2
      exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd hd1 hd2)
    · intro hg
      have hd : orderOf u ∣ Nat.gcd w₁ w₂ := orderOf_dvd_of_pow_eq_one hg
      exact ⟨orderOf_dvd_iff_pow_eq_one.mp (hd.trans (Nat.gcd_dvd_left w₁ w₂)),
             orderOf_dvd_iff_pow_eq_one.mp (hd.trans (Nat.gcd_dvd_right w₁ w₂))⟩
  · intro K _ u
    constructor
    · intro h
      have hv : ((u : K) - 1) * ((u : K) + 1) = 0 := by
        have hval := congrArg Units.val h
        change (u : K) ^ 2 = 1 at hval
        linear_combination hval
      rcases mul_eq_zero.mp hv with h1 | h2
      · exact Or.inl (Units.ext (sub_eq_zero.mp h1))
      · exact Or.inr (Units.ext (eq_neg_of_add_eq_zero_left h2))
    · rintro (rfl | rfl)
      · simp
      · exact Units.ext (by simp [sq])
  · intro R _ y u
    simp only [mul_zero, true_and]
    constructor
    · intro h; apply Units.ext
      have := congrArg (· * (y.inv : R)) h
      simpa [mul_assoc, y.val_inv] using this
    · intro h; have hv := congrArg Units.val h; change (u : R) ^ 3 = 1 at hv; rw [hv, one_mul]
