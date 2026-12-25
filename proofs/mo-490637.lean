import OMAStatements.S_mo_490637
import Mathlib

private def fastChoose (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => fastChoose n k * (n - k) / (k + 1)

private theorem fastChoose_eq (n k : ℕ) : fastChoose n k = Nat.choose n k := by
  induction k with
  | zero => simp [fastChoose]
  | succ k ih =>
    rw [fastChoose, ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]

private def fastCheck (n : ℕ) : Bool :=
  let m := n / 3
  let lhs := ∑ k ∈ Finset.Icc 1 m, fastChoose (2 * k - 1) k * fastChoose (n - 2 * k) k
  let rhs := ∑ k ∈ Finset.Icc 1 m, fastChoose (2 * k - 1) k * fastChoose (n - 1 - 2 * k) k
  decide (lhs ≤ 2 * rhs)

theorem OMA.solution : type_of% @OMA.S_mo_490637.main := by
  have hall : ∀ n ∈ Finset.Icc 7 150, fastCheck n = true := by decide +kernel
  intro n hn
  have hchk := hall n hn
  simp only [fastCheck, decide_eq_true_eq] at hchk
  simp only [fastChoose_eq] at hchk
  have hden_pos : (0 : ℚ) < ∑ k ∈ Finset.Icc 1 (n / 3), OMA.S_mo_490637.w k := by
    apply Finset.sum_pos
    · intro k hk
      have hk1 := (Finset.mem_Icc.mp hk).1
      have : 0 < Nat.choose (2 * k - 1) k := Nat.choose_pos (by omega)
      simp only [OMA.S_mo_490637.w]
      exact_mod_cast this
    · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by have := (Finset.mem_Icc.mp hn).1; omega⟩⟩
  simp only [OMA.S_mo_490637.E, ge_iff_le]
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hden_pos]
  have hcast :
      ((∑ k ∈ Finset.Icc 1 (n / 3), Nat.choose (2 * k - 1) k * Nat.choose (n - 2 * k) k : ℕ) : ℚ) ≤
      ((2 * ∑ k ∈ Finset.Icc 1 (n / 3), Nat.choose (2 * k - 1) k * Nat.choose (n - 1 - 2 * k) k : ℕ) : ℚ) := by
    exact_mod_cast hchk
  push_cast at hcast
  simpa [OMA.S_mo_490637.w, Finset.mul_sum] using hcast
