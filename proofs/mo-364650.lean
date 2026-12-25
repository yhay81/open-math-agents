import OMAStatements.S_mo_364650
import Mathlib

open OMA.S_mo_364650

private lemma three_pow_odd (k : ℕ) : (3 : ℤ) ^ k % 2 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

private lemma back_rec_b (m : ℕ) : ∃ x : ℕ → ℤ, ∀ n < m, D x n = -1 := by
  let z : ℕ → ℤ := fun n => if n ≤ m then -(((3 : ℤ) ^ (m - n) - 1) / 2) else 0
  refine ⟨z, ?_⟩
  intro n hn
  have h1 : n ≤ m := by omega
  have h2 : n + 1 ≤ m := by omega
  simp only [D, z, h1, h2, ↓reduceIte]
  have hsub : m - n = (m - (n + 1)) + 1 := by omega
  rw [hsub, pow_succ']
  have ho := three_pow_odd (m - (n + 1))
  omega

theorem OMA.solution : type_of% @OMA.S_mo_364650.main := by
  refine ⟨fun _ => 1, fun _ => -1, ?_, ?_, ?_, ?_, ?_⟩
  · intro n; simp [D]
  · rintro ⟨x, hx⟩
    have hpow : ∀ n : ℕ, 2 * x 0 - 1 = 3 ^ n * (2 * x n - 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hn := hx n
        dsimp [D] at hn
        have hstep : 2 * x n - 1 = 3 * (2 * x (n + 1) - 1) := by linarith
        rw [ih, hstep, pow_succ]
        ring
    have hne : (2 * x 0 - 1).natAbs ≠ 0 := by omega
    have hlt : (2 * x 0 - 1).natAbs < 3 ^ (2 * x 0 - 1).natAbs :=
      Nat.lt_pow_self (by norm_num)
    have hdvd : 3 ^ (2 * x 0 - 1).natAbs ∣ (2 * x 0 - 1).natAbs := by
      have hd : (3 ^ (2 * x 0 - 1).natAbs : ℤ) ∣ 2 * x 0 - 1 :=
        ⟨2 * x (2 * x 0 - 1).natAbs - 1, hpow (2 * x 0 - 1).natAbs⟩
      exact_mod_cast Int.natAbs_dvd_natAbs.mpr hd
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
    omega
  · intro m
    exact back_rec_b m
  · intro m
    let z : ℕ → ℤ := fun n => if n ≤ m then (3 : ℤ) ^ (m - n) else 1
    refine ⟨z, ?_, ?_⟩
    · intro n
      by_cases h : n ≤ m
      · simp only [z, h, ↓reduceIte]
        have hodd : ∀ k : ℕ, (3 : ℤ) ^ k % 2 = 1 := by
          intro k
          induction k with
          | zero => norm_num
          | succ k ih => rw [pow_succ]; omega
        exact hodd (m - n)
      · simp [z, h]
    · intro n hn
      have h1 : n ≤ m := by omega
      have h2 : n + 1 ≤ m := by omega
      simp only [D, z, h1, h2, ↓reduceIte]
      have hsub : m - n = (m - (n + 1)) + 1 := by omega
      rw [hsub, pow_succ']
      ring
  · rintro ⟨z, hzmod, hz⟩
    have hpow : ∀ n : ℕ, z 0 = 3 ^ n * z n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hn := hz n
        dsimp [D] at hn
        have hstep : z n = 3 * z (n + 1) := by linarith
        rw [ih, hstep, pow_succ]
        ring
    have hne : (z 0).natAbs ≠ 0 := by
      have h0 : z 0 % 2 = 1 := hzmod 0
      omega
    have hlt : (z 0).natAbs < 3 ^ (z 0).natAbs := Nat.lt_pow_self (by norm_num)
    have hdvd : 3 ^ (z 0).natAbs ∣ (z 0).natAbs := by
      have hd : (3 ^ (z 0).natAbs : ℤ) ∣ z 0 := ⟨z (z 0).natAbs, hpow (z 0).natAbs⟩
      exact_mod_cast Int.natAbs_dvd_natAbs.mpr hd
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
    omega
