import OMAStatements.S_mo_396345
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_396345.main := by
  have hformula : ∀ (h : ℕ → ℕ → ℕ), (∀ p q : ℕ, h p q = h q p) → ∀ r : ℕ,
      OMA.S_mo_396345.betti h (2 * r + 1) = 2 * ∑ p ∈ Finset.range (r + 1), h p (2 * r + 1 - p) := by
    intro h hsym r
    unfold OMA.S_mo_396345.betti
    have hsplit : Finset.range (2 * r + 1 + 1) =
        Finset.range (r + 1) ∪ (Finset.range (r + 1)).image (fun p ↦ 2 * r + 1 - p) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hx
        by_cases hle : x < r + 1
        · exact Or.inl hle
        · exact Or.inr ⟨2 * r + 1 - x, by omega, by omega⟩
      · rintro (hx | ⟨y, hy, rfl⟩) <;> omega
    have hdisj : Disjoint (Finset.range (r + 1)) ((Finset.range (r + 1)).image (fun p ↦ 2 * r + 1 - p)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_image] at hx1 hx2
      rcases hx2 with ⟨y, hy, rfl⟩
      omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_image]
    · have hrefl : ∑ p ∈ Finset.range (r + 1), h (2 * r + 1 - p) (2 * r + 1 - (2 * r + 1 - p)) =
          ∑ p ∈ Finset.range (r + 1), h p (2 * r + 1 - p) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hle : p ≤ 2 * r + 1 := by
          have := Finset.mem_range.mp hp; omega
        rw [Nat.sub_sub_self hle, hsym]
      rw [hrefl, ← two_mul]
    · intro a ha b hb hab
      have ha' := Finset.mem_range.mp ha
      have hb' := Finset.mem_range.mp hb
      dsimp only at hab
      omega
  have heven : ∀ (h : ℕ → ℕ → ℕ), (∀ p q : ℕ, h p q = h q p) → ∀ r : ℕ,
      Even (OMA.S_mo_396345.betti h (2 * r + 1)) := by
    intro h hsym r
    rw [hformula h hsym r]
    exact even_two_mul _
  refine ⟨heven, hformula, ?_, ?_⟩
  · rintro b ⟨r, hr⟩ h hsym heq
    rw [heq] at hr
    exact hr (heven h hsym r)
  · intro b hb1 h hsym heq
    have := heven h hsym 0
    rw [← heq] at this
    simp [hb1] at this
