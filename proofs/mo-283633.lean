import OMAStatements.S_mo_283633
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_283633.main := by
  refine ⟨{
    toFunctor := 𝟭 (Type _)
    η := 𝟙 (𝟭 (Type _))
    μ := 𝟙 (𝟭 (Type _))
    ε := 𝟙 (𝟭 (Type _))
    δ := 𝟙 (𝟭 (Type _))
    distributive := 𝟙 (𝟭 (Type _) ⋙ 𝟭 (Type _))
    assoc := fun _ => by simp
    left_unit := fun _ => by simp
    right_unit := fun _ => by simp
    coassoc := fun _ => by simp
    left_counit := fun _ => by simp
    right_counit := fun _ => by simp
    distributive_unit := fun _ => by simp
    distributive_counit := fun _ => by simp
    distributive_mul := fun _ => by simp
    distributive_comul := fun _ => by simp
    unit_counit := fun _ => by simp
    mul_counit := fun _ => by simp
    unit_comul := fun _ => by simp
    mul_comul := fun _ => by simp }, ?_, ?_, ?_, ?_⟩
  · infer_instance
  · infer_instance
  · exact preservesLimitsOfShape_of_natIso Functor.whiskeringLeftObjIdIso.symm
  · exact preservesLimitsOfShape_of_natIso Functor.whiskeringRightObjIdIso.symm
