import OMAStatements.S_mo_100029
import Mathlib

open OMA.S_mo_100029

theorem OMA.solution : type_of% @OMA.S_mo_100029.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X L lim hidem
    refine ⟨?_, ?_, ?_⟩
    · intro t₁ t₂ hne
      rw [Set.disjoint_left]
      intro A h1 h2
      exact hne (h1.symm.trans h2)
    · ext A
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨L (lim A), rfl⟩
    · intro t A hA
      refine ⟨?_, hA, hidem A⟩
      show L (lim (lim A)) = t
      rw [hidem A]
      exact hA
  · intro X _ L lim t₁ hcont ht₁ hnn hdrop hgap
    refine ⟨isOpen_lt hcont continuous_const, ?_, ?_⟩
    · intro A hA
      show L A < t₁
      rw [hA]; exact ht₁
    · intro A hA
      have hlt : L (lim A) < t₁ := lt_of_le_of_lt (hdrop A) hA
      rcases hgap A with h0 | hge
      · exact h0
      · exact absurd hlt (not_lt.mpr hge)
  · intro lam hlam
    refine ⟨?_, ?_, fun d hd => by omega⟩
    · norm_num
    · norm_num
