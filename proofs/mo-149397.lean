import OMAStatements.S_mo_149397
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_149397.main := by
  intro n hn X t ht
  by_contra hall
  push_neg at hall
  have hsum : ∑ i : Fin n, X i < ∑ _i : Fin n, t :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun i _ => hall i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hle : (n : ℝ) * t ≤ ∑ i : Fin n, X i := by
    have := (le_div_iff₀ hnR).mp ht
    linarith
  linarith
