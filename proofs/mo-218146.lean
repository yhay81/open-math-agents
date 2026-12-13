import OMAStatements.S_mo_218146
import Mathlib.CategoryTheory.Monoidal.Mon

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_218146.main :=
  fun _ _ _ => ⟨Mon.equivLaxMonoidalFunctorPUnit⟩
