import OMAStatements.S_mo_475297
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_475297.main := by
  classical
  intro S eqv five e he a b ha hb
  let f : ℕ → S := fun i => if h : ∃ k : ℕ, i = k ^ 2 then e h.choose else a
  let g : ℕ → S := fun i => if h : ∃ k : ℕ, i = k ^ 2 then e h.choose else b
  have hsq_inj : ∀ k₁ k₂ : ℕ, k₁ ^ 2 = k₂ ^ 2 → k₁ = k₂ := by
    intro k₁ k₂ h
    nlinarith
  have hf_surj : Function.Surjective f := by
    intro s
    obtain ⟨k, rfl⟩ := he s
    refine ⟨k ^ 2, ?_⟩
    have hex : ∃ m : ℕ, k ^ 2 = m ^ 2 := ⟨k, rfl⟩
    simp only [f, dif_pos hex]
    rw [hsq_inj hex.choose k hex.choose_spec.symm]
  have hg_surj : Function.Surjective g := by
    intro s
    obtain ⟨k, rfl⟩ := he s
    refine ⟨k ^ 2, ?_⟩
    have hex : ∃ m : ℕ, k ^ 2 = m ^ 2 := ⟨k, rfl⟩
    simp only [g, dif_pos hex]
    rw [hsq_inj hex.choose k hex.choose_spec.symm]
  refine ⟨f, g, hf_surj, hg_surj, ?_⟩
  intro n
  refine ⟨(Finset.range n).image (fun k => k ^ 2), ?_, ?_⟩
  · exact le_trans Finset.card_image_le (by simp)
  · intro i hi hnot
    have hnsq : ¬ ∃ k : ℕ, i = k ^ 2 := by
      rintro ⟨k, rfl⟩
      have hkn : k < n := by nlinarith
      exact hnot (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hkn, rfl⟩)
    simp only [f, g, dif_neg hnsq]
    exact ⟨ha, hb⟩
