import OMAStatements.S_mo_266525
import Mathlib

open OMA.S_mo_266525

theorem OMA.solution : type_of% @OMA.S_mo_266525.main := by
  have hrec : ∀ n : ℕ, 1 ≤ n →
      4 * ((n : ℝ) + 1) ^ 2 * a (n + 1) = 4 * (n : ℝ) ^ 2 * a n + a (n + 1) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hG1 : Real.Gamma ((n + 1 : ℕ) : ℝ) = (n : ℝ) * Real.Gamma (n : ℝ) := by
      push_cast
      exact Real.Gamma_add_one hn_pos.ne'
    have hG2 : Real.Gamma (((n + 1 : ℕ) : ℝ) + 1 / 2) =
        ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1 / 2) := by
      rw [show ((n + 1 : ℕ) : ℝ) + 1 / 2 = ((n : ℝ) + 1 / 2) + 1 by push_cast; ring]
      exact Real.Gamma_add_one (by positivity)
    unfold a
    rw [hG1, hG2]
    have hne1 : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
    have hne2 : ((n + 1 : ℕ) : ℝ) + 1 / 2 ≠ 0 := by positivity
    have hGne : Real.Gamma ((n : ℝ) + 1 / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    push_cast
    field_simp
    ring
  refine ⟨hrec, ?_⟩
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Finset.Icc_self, Finset.sum_singleton]
      unfold a
      norm_num
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by ring,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hsr : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp
      rw [hsq]
      ring
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      rw [show Finset.Icc 1 (m + 1 + 1) = insert (m + 1 + 1) (Finset.Icc 1 (m + 1)) by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp)]
      rw [ih hm1]
      have hr := hrec (m + 1) hm1
      push_cast at hr ⊢
      linarith
