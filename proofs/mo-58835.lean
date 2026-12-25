import OMAStatements.S_mo_58835
import Mathlib

open OMA.S_mo_58835

theorem OMA.solution : type_of% @OMA.S_mo_58835.main := by
  intro p hp n
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp_norm : ‖(p : Padic p)‖ = (p : ℝ)⁻¹ := Padic.norm_p
  have hp_lt1 : ‖(p : Padic p)‖ < 1 := by
    rw [hp_norm]
    exact inv_lt_one_of_one_lt₀ hp_gt1
  refine ⟨?_, hp_lt1, ?_, ?_⟩
  · intro x
    rw [norm_mul, hp_norm]
  · intro v hv i
    rw [norm_mul]
    exact mul_le_one₀ hp_lt1.le (norm_nonneg _) (hv i)
  · intro v
    have hpt : ∀ i : Fin n, ∃ k : ℕ, ‖(p : Padic p) ^ k * v i‖ ≤ 1 := by
      intro i
      obtain ⟨k, hk⟩ := exists_nat_gt ‖v i‖
      refine ⟨k, ?_⟩
      rw [norm_mul, norm_pow, hp_norm, inv_pow]
      have hpow : (k : ℝ) ≤ (p : ℝ) ^ k := by
        have h2 : 2 ≤ p := hp.out.two_le
        have hnat : k ≤ p ^ k := by
          induction k with
          | zero => simp
          | succ k ih =>
              calc k + 1 ≤ 2 ^ (k + 1) := by
                    have := Nat.lt_two_pow_self (n := k + 1); omega
                _ ≤ p ^ (k + 1) := Nat.pow_le_pow_left h2 (k + 1)
        exact_mod_cast hnat
      have hle : ‖v i‖ ≤ (p : ℝ) ^ k := le_trans hk.le hpow
      have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp_pos k
      calc ((p : ℝ) ^ k)⁻¹ * ‖v i‖
          ≤ ((p : ℝ) ^ k)⁻¹ * (p : ℝ) ^ k :=
              mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpk_pos.le)
        _ = 1 := inv_mul_cancel₀ hpk_pos.ne'
    choose kf hkf using hpt
    refine ⟨Finset.univ.sup kf, fun i => ?_⟩
    have hle : kf i ≤ Finset.univ.sup kf := Finset.le_sup (Finset.mem_univ i)
    rw [norm_mul, norm_pow]
    have hmono : ‖(p : Padic p)‖ ^ (Finset.univ.sup kf) ≤ ‖(p : Padic p)‖ ^ (kf i) :=
      pow_le_pow_of_le_one (norm_nonneg _) hp_lt1.le hle
    calc ‖(p : Padic p)‖ ^ (Finset.univ.sup kf) * ‖v i‖
        ≤ ‖(p : Padic p)‖ ^ (kf i) * ‖v i‖ :=
            mul_le_mul_of_nonneg_right hmono (norm_nonneg _)
      _ = ‖(p : Padic p) ^ (kf i) * v i‖ := by rw [norm_mul, norm_pow]
      _ ≤ 1 := hkf i
