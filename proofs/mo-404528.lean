import OMAStatements.S_mo_404528
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_404528.main := by
  intro n a b hn ha hb
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  split_ifs with hlt
  · rw [Nat.mod_eq_of_lt hlt, Nat.cast_add, add_div]
  · have hge : n ≤ a + b := le_of_not_gt hlt
    have hsub_lt : a + b - n < n := by omega
    have hmod : (a + b) % n = a + b - n := by
      conv_lhs => rw [show a + b = (a + b - n) + n by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
    rw [hmod, Nat.cast_sub hge, Nat.cast_add]
    field_simp
