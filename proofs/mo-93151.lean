import OMAStatements.S_mo_93151

-- Problem: Fixed point sets that carry topology (MathOverflow 93151)
-- Proves closedness, compactness, and finiteness of isolated fixed-point sets on compact Hausdorff spaces.

theorem OMA.solution : type_of% @OMA.S_mo_93151.main := by
  intro X _ _ f hf
  have hclosed : IsClosed {x : X | f x = x} := isClosed_eq hf continuous_id
  refine ⟨hclosed, fun _ => hclosed.isCompact, ?_⟩
  intro _ hiso
  classical
  have hcomp : IsCompact {x : X | f x = x} := hclosed.isCompact
  choose U hU_open hU_inter using hiso
  have hcov : {x : X | f x = x} ⊆ ⋃ x : {x : X | f x = x}, U x.1 x.2 := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    have hmem : x ∈ U x hx ∩ {y : X | f y = y} := by
      rw [hU_inter x hx]
      exact Set.mem_singleton x
    exact hmem.1
  rcases hcomp.elim_finite_subcover (fun x : {x : X | f x = x} => U x.1 x.2)
    (fun x => hU_open x.1 x.2) hcov with ⟨t, ht⟩
  have hsub : {x : X | f x = x} ⊆ (t.image Subtype.val : Set X) := by
    intro x hx
    have hx' := ht hx
    simp only [Set.mem_iUnion] at hx'
    rcases hx' with ⟨y, hy_mem, hxU⟩
    have hxy : x ∈ U y.1 y.2 ∩ {z : X | f z = z} := ⟨hxU, hx⟩
    rw [hU_inter y.1 y.2, Set.mem_singleton_iff] at hxy
    subst hxy
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hy_mem)
  exact (t.image Subtype.val).finite_toSet.subset hsub
