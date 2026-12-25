import OMAStatements.S_mo_432781
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_432781.main := by
  intro p_g q K2 hp hq hK2
  dsimp only
  have hsum_id : ∀ n : ℕ, ∑ a ∈ Finset.range (n + 1), (a : ℚ) = (n : ℚ) * ((n : ℚ) + 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast; ring
  have hsum_sq : ∀ n : ℕ, ∑ a ∈ Finset.range (n + 1), (a : ℚ) ^ 2 =
      (n : ℚ) * ((n : ℚ) + 1) * (2 * (n : ℚ) + 1) / 6 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast; ring
  have hsum_rev : ∀ n : ℕ, ∑ a ∈ Finset.range (n + 1), ((n - a : ℕ) : ℚ) ^ 2 =
      ∑ a ∈ Finset.range (n + 1), (a : ℚ) ^ 2 := by
    intro n
    exact Finset.sum_range_reflect (fun a : ℕ ↦ (a : ℚ) ^ 2) (n + 1)
  have hsum_prod : ∀ n : ℕ, ∑ a ∈ Finset.range (n + 1), (a : ℚ) * ((n - a : ℕ) : ℚ) =
      (n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) - 1) / 6 := by
    intro n
    have hsplit : ∑ a ∈ Finset.range (n + 1), (a : ℚ) * ((n - a : ℕ) : ℚ) =
        (n : ℚ) * (∑ a ∈ Finset.range (n + 1), (a : ℚ)) -
        ∑ a ∈ Finset.range (n + 1), (a : ℚ) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hle : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [Nat.cast_sub hle]
      ring
    rw [hsplit, hsum_id n, hsum_sq n]
    ring
  have hchi : ∀ n : ℕ, OMA.S_mo_432781.chiSymOmega n =
      ((n : ℚ) + 1) * (2 * (n : ℚ) - 1) * ((n : ℚ) - 2) / 2 := by
    intro n
    unfold OMA.S_mo_432781.chiSymOmega
    dsimp only
    have hcore : ∑ a ∈ Finset.range (n + 1),
        (((a : ℚ) ^ 2 + ((n - a : ℕ) : ℚ) ^ 2) * ((9 - 2 * (12 * 1 - 9)) / 2) +
          2 * (a : ℚ) * ((n - a : ℕ) : ℚ) * (12 * 1 - 9)) =
        (3 / 2 : ℚ) * (∑ a ∈ Finset.range (n + 1), (a : ℚ) ^ 2 +
          ∑ a ∈ Finset.range (n + 1), ((n - a : ℕ) : ℚ) ^ 2) +
        6 * ∑ a ∈ Finset.range (n + 1), (a : ℚ) * ((n - a : ℕ) : ℚ) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
      · exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hcore, hsum_rev n, hsum_sq n, hsum_prod n, hsum_id n]
    push_cast
    ring
  refine ⟨by linarith, by linarith, by linarith, by linarith, hchi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hchi 0]; norm_num
  · rw [hchi 1]; norm_num
  · rw [hchi 2]; norm_num
  · rw [hchi 3]; norm_num
  · intro n hn
    rw [hchi n]
    have hnr : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    nlinarith [sq_nonneg ((n : ℚ) - 3)]
  · intro n hn
    have hnr : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    nlinarith
