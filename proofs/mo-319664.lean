import OMAStatements.S_mo_319664
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_319664.main := by
  intro p hp
  have hpr : p.Prime := hp.out
  refine ⟨?_, ?_, ?_⟩
  · intro n x
    exact PadicInt.cast_toZModPow n (n + 1) (Nat.le_succ n) x
  · intro x y h
    have h0 : x - y = 0 := by
      rw [← norm_eq_zero]
      by_contra hne
      have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (show (p : ℝ)⁻¹ < 1 by
        rw [inv_lt_one_iff₀]; right; exact_mod_cast hpr.one_lt)
      have hz : PadicInt.toZModPow n (x - y) = 0 := by
        rw [map_sub, h n, sub_self]
      have hdvd : (p : ℤ_[p]) ^ n ∣ (x - y) := by
        apply Ideal.mem_span_singleton.mp
        rw [← PadicInt.ker_toZModPow, RingHom.mem_ker]
        exact hz
      obtain ⟨q, hq⟩ := hdvd
      have hle : ‖x - y‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
        rw [hq, norm_mul, norm_pow]
        have hpn : ‖(p : ℤ_[p])‖ = (p : ℝ)⁻¹ := PadicInt.norm_p
        rw [hpn, zpow_neg, zpow_natCast, ← inv_pow]
        exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one q)
      rw [zpow_neg, zpow_natCast, ← inv_pow] at hle
      linarith
    exact sub_eq_zero.mp h0
  · intro n x h
    have hp_ne : (p : ℤ_[p]) ^ n ≠ 0 := pow_ne_zero n (by exact_mod_cast hpr.ne_zero)
    exact (mul_eq_zero.mp h).resolve_left hp_ne
