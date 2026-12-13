import OMAStatements.S_mo_412694
import Mathlib.CategoryTheory.Endofunctor.Algebra
import Mathlib.CategoryTheory.Limits.Shapes.Terminal

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_412694.main := by
  intro C _ F A hA
  let FA : Endofunctor.Algebra F := ⟨F.obj A.a, F.map A.str⟩
  let f : A ⟶ FA := hA.to FA
  let α : FA ⟶ A := ⟨A.str, rfl⟩
  have h1 : f ≫ α = 𝟙 A := hA.hom_ext (f ≫ α) (𝟙 A)
  have h1f : f.f ≫ A.str = 𝟙 A.a := congrArg Endofunctor.Algebra.Hom.f h1
  have h2f : A.str ≫ f.f = 𝟙 (F.obj A.a) := by
    calc A.str ≫ f.f
        = F.map f.f ≫ F.map A.str := f.h.symm
      _ = F.map (f.f ≫ A.str) := (F.map_comp f.f A.str).symm
      _ = F.map (𝟙 A.a) := by rw [h1f]
      _ = 𝟙 (F.obj A.a) := F.map_id A.a
  exact ⟨⟨f.f, h2f, h1f⟩⟩
