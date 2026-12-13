import OMAStatements.S_mo_412755
import Mathlib.GroupTheory.GroupAction.Basic

theorem OMA.solution : type_of% @OMA.S_mo_412755.main := by
  intro G X _ _
  refine ⟨fun x => MulAction.mem_orbit_self x, ?_, ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨x, MulAction.mem_orbit_self x⟩
  · intro x y
    by_cases h : x ∈ MulAction.orbit G y
    · left
      exact MulAction.orbit_eq_iff.mpr h
    · right
      rw [Set.disjoint_left]
      intro z hzx hzy
      have h1 : MulAction.orbit G z = MulAction.orbit G x := MulAction.orbit_eq_iff.mpr hzx
      have h2 : MulAction.orbit G z = MulAction.orbit G y := MulAction.orbit_eq_iff.mpr hzy
      have hxy : MulAction.orbit G x = MulAction.orbit G y := h1.symm.trans h2
      exact h (hxy ▸ MulAction.mem_orbit_self x)
