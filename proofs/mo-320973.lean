import OMAStatements.S_mo_320973

theorem OMA.solution : type_of% @OMA.S_mo_320973.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    exact Tropical.untrop_injective (min_self _)
  · intro a b hab
    have hmin : min (Tropical.untrop a) (Tropical.untrop b) = ⊤ := by
      have := congrArg Tropical.untrop hab
      simpa using this
    rw [min_eq_top] at hmin
    exact ⟨Tropical.untrop_injective hmin.1, Tropical.untrop_injective hmin.2⟩
  · intro S R _ _ hidemp ⟨f, hf⟩ x y
    have hzero : ∀ z : S, f z = 0 := by
      intro z
      have h1 : f z + f z = f z := by rw [← map_add, hidemp]
      have h2 : f z + f z = f z + 0 := by rw [add_zero]; exact h1
      exact add_left_cancel h2
    exact hf ((hzero x).trans (hzero y).symm)
