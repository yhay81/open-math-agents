import OMAStatements.S_mo_67553
import Mathlib

open OMA.S_mo_67553 in
theorem OMA.solution : type_of% @OMA.S_mo_67553.main := by
  constructor
  · intro R _ fx gx a b; ring
  · intro n hn f g
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
    set mf : ℝ := (∑ j : Fin n, f j) / n
    set mg : ℝ := (∑ j : Fin n, g j) / n
    have hsf : ∑ i : Fin n, (f i - mf) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [mf]
      field_simp [hn0]
      ring
    have hsg : ∑ i : Fin n, (g i - mg) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [mg]
      field_simp [hn0]
      ring
    have hsum : ∑ i : Fin n, ((f i - mf) * (g i - mg) + mf * (g i - mg) + mg * (f i - mf)) =
        ∑ i : Fin n, (f i * g i - mf * mg) :=
      Finset.sum_congr rfl fun i _ => by ring
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsf, hsg, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    rw [hsum]
    field_simp [hn0]
