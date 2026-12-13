import OMAStatements.S_mo_135107
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_135107.main := by
  intro A E Γ _ _ _ i π hi hr hπ s hs
  let S : GroupExtension A E Γ :=
    { inl := i, rightHom := π, inl_injective := hi, range_inl_eq_ker_rightHom := hr,
      rightHom_surjective := hπ }
  let sp : S.Splitting := ⟨s, fun γ => hs γ⟩
  refine ⟨sp.conjAct, fun γ a => S.inl_conjAct_comm, sp.semidirectProductMulEquiv,
    fun a γ => rfl⟩
