import OMAStatements.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines
import Mathlib

theorem OMA.solution :
    type_of% @OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines.main := by
  intro n i j hij hj
  have horient : ∀ k : ℕ,
      OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines.orient i j k =
        ((j : ℤ) - i) * ((k : ℤ) - i) * ((k : ℤ) - j) := by
    intro k
    unfold OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines.orient
    ring
  have hbelow :
      OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines.below n i j =
        Finset.Ioo i j := by
    ext k
    simp only [OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines.below,
      Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo, horient]
    constructor
    · rintro ⟨_, hlt⟩
      have hpos : (0 : ℤ) < (j : ℤ) - i := by omega
      have hprod : ((k : ℤ) - i) * ((k : ℤ) - j) < 0 := by nlinarith
      constructor <;> nlinarith
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, ?_⟩
      have h1' : (0 : ℤ) < (k : ℤ) - i := by omega
      have h2' : (k : ℤ) - j < 0 := by omega
      have hji : (0 : ℤ) < (j : ℤ) - i := by omega
      exact mul_neg_of_pos_of_neg (mul_pos hji h1') h2'
  have habove :
      OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines.above n i j =
        Finset.range i ∪ Finset.Ioo j (2 * n) := by
    ext k
    simp only [OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines.above,
      Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ioo, horient]
    constructor
    · rintro ⟨hk, hgt⟩
      have hji : (0 : ℤ) < (j : ℤ) - i := by omega
      have hprod : 0 < ((k : ℤ) - i) * ((k : ℤ) - j) := by nlinarith
      by_cases hki : k < i
      · exact Or.inl hki
      · refine Or.inr ⟨?_, hk⟩
        have : (0 : ℤ) ≤ (k : ℤ) - i := by omega
        nlinarith
    · intro h
      rcases h with hki | ⟨hjk, hk⟩
      · refine ⟨by omega, ?_⟩
        have hji : (0 : ℤ) < (j : ℤ) - i := by omega
        have h1 : (k : ℤ) - i < 0 := by omega
        have h2 : (k : ℤ) - j < 0 := by omega
        exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hji h1) h2
      · refine ⟨hk, ?_⟩
        have hji : (0 : ℤ) < (j : ℤ) - i := by omega
        have h1 : (0 : ℤ) < (k : ℤ) - i := by omega
        have h2 : (0 : ℤ) < (k : ℤ) - j := by omega
        exact mul_pos (mul_pos hji h1) h2
  have hcb :
      (OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines.below n i j).card =
        j - i - 1 := by
    rw [hbelow, Nat.card_Ioo]
  have hca :
      (OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines.above n i j).card =
        i + (2 * n - (j + 1)) := by
    rw [habove, Finset.card_union_of_disjoint]
    · rw [Finset.card_range, Nat.card_Ioo]; omega
    · rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_range, Finset.mem_Ioo] at hk1 hk2
      omega
  refine ⟨hcb, hca, ?_⟩
  rw [hcb, hca]
  omega
