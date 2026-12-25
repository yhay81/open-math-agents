import OMAStatements.S_mo_369735
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_369735.main := by
  have hodd : ∀ k : ℕ, OMA.S_mo_369735.oddSum k = k ^ 2 := by
    intro k
    induction k with
    | zero => simp [OMA.S_mo_369735.oddSum]
    | succ k ih =>
      simp only [OMA.S_mo_369735.oddSum, Finset.sum_range_succ] at ih ⊢
      rw [ih]; ring
  constructor
  · intro n
    simp only [OMA.S_mo_369735.alg, hodd]
    apply le_antisymm
    · have hspec := Nat.findGreatest_spec (P := fun k => k ^ 2 ≤ n) (m := 0) (Nat.zero_le n) (by simp)
      exact Nat.le_sqrt'.mpr hspec
    · refine Nat.le_findGreatest ?_ ?_
      · exact Nat.sqrt_le_self n
      · exact Nat.sqrt_le' n
  · intro n d
    have hnn : 0 ≤ Real.sqrt (n : ℝ) * (10 : ℝ) ^ d := by positivity
    symm
    rw [Nat.floor_eq_iff hnn]
    constructor
    · have h1 : (Nat.sqrt (n * 100 ^ d)) ^ 2 ≤ n * 100 ^ d := Nat.sqrt_le' _
      have h2 : ((Nat.sqrt (n * 100 ^ d) : ℝ)) ^ 2 ≤ (Real.sqrt (n : ℝ) * (10 : ℝ) ^ d) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), show ((10 : ℝ) ^ d) ^ 2 = ((100 ^ d : ℕ) : ℝ) by
          push_cast; rw [← pow_mul, mul_comm d 2, pow_mul]; norm_num]
        exact_mod_cast h1
      nlinarith [show (0 : ℝ) ≤ Nat.sqrt (n * 100 ^ d) by positivity]
    · have h1 : n * 100 ^ d < (Nat.sqrt (n * 100 ^ d) + 1) ^ 2 := Nat.lt_succ_sqrt' _
      have h2 : (Real.sqrt (n : ℝ) * (10 : ℝ) ^ d) ^ 2 < ((Nat.sqrt (n * 100 ^ d) + 1 : ℕ) : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), show ((10 : ℝ) ^ d) ^ 2 = ((100 ^ d : ℕ) : ℝ) by
          push_cast; rw [← pow_mul, mul_comm d 2, pow_mul]; norm_num]
        exact_mod_cast h1
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ (by positivity) hge 2
      push_cast at h2
      linarith
