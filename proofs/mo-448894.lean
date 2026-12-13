import OMAStatements.S_mo_448894
import Mathlib.CategoryTheory.Limits.ColimitLimit
import Mathlib.CategoryTheory.Limits.Fubini

open OMA.S_mo_448894 CategoryTheory CategoryTheory.Functor CategoryTheory.Limits CategoryTheory.prod CategoryTheory.Prod

theorem OMA.solution : type_of% @OMA.S_mo_448894.main := by
  intro J K C _ _ _ _ _ _ _ F
  refine ⟨?_, ?_⟩
  · refine ⟨colimitLimitToLimitColimit F, ?_, ?_⟩
    · intro j k
      exact ι_colimitLimitToLimitColimit_π F j k
    · intro g hg
      apply limit.hom_ext
      intro j
      apply colimit.hom_ext
      intro k
      rw [hg j k, ι_colimitLimitToLimitColimit_π F j k]
  · refine ⟨colimitCurrySwapCompColimIsoColimitCurryCompColim F, ?_⟩
    intro j k
    exact colimitCurrySwapCompColimIsoColimitCurryCompColim_ι_ι_hom F
