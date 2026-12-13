import OMAStatements.S_mo_122751
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_122751.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k A B _ _ _ _ _ f g h hA
    refine ⟨fun x y => ?_⟩
    have hx : ∀ b : B, b = 0 := fun b => by
      obtain ⟨a, rfl⟩ := (h b).1 (Subsingleton.elim _ _)
      rw [Subsingleton.elim a 0, map_zero]
    rw [hx x, hx y]
  · intro k A B _ _ _ _ _ f g h hA
    have h' : Function.Exact f g.rangeRestrict := by
      intro b
      rw [← h b]
      constructor
      · intro hb; simpa using congrArg Subtype.val hb
      · intro hb; exact Subtype.ext (by simpa using hb)
    have hB : FiniteDimensional k B :=
      Module.Finite.of_exact h' (LinearMap.surjective_rangeRestrict g)
    refine ⟨hB, ?_⟩
    have e1 := LinearMap.finrank_range_add_finrank_ker g
    have hk : LinearMap.ker g = LinearMap.range f := LinearMap.exact_iff.1 h
    have e2 := LinearMap.finrank_range_le f
    have e3 : Module.finrank k (LinearMap.range g) ≤ Module.finrank k A := Submodule.finrank_le _
    rw [hk] at e1
    omega
  · intro k A B _ _ _ _ _ f g h hf hg
    obtain ⟨l, hl⟩ := LinearMap.exists_rightInverse_of_surjective g (LinearMap.range_eq_top.2 hg)
    exact ⟨(h.splitSurjectiveEquiv hf ⟨l, hl⟩).1⟩
