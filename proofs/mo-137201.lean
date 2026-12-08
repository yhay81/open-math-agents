import OMAStatements.S_mo_137201
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.Shapes.Terminal

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_137201.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C _ X Y f g hfgf hgfg
    have h1 : (f ≫ g) ≫ f = f := by rw [Category.assoc, hfgf]
    have h2 : (g ≫ f) ≫ g = g := by rw [Category.assoc, hgfg]
    refine ⟨?_, ?_, h1, hfgf, h2, hgfg⟩
    · rw [← Category.assoc, h1]
    · rw [← Category.assoc, h2]
  · letI : SmallCategory (Fin 2) := Preorder.smallCategory (Fin 2)
    exact ⟨Limits.IsInitial.ofUniqueHom (fun Y => homOfLE (Fin.zero_le Y)) (fun _ _ => Subsingleton.elim _ _)⟩
  · letI : SmallCategory (Fin 2) := Preorder.smallCategory (Fin 2)
    exact ⟨Limits.IsTerminal.ofUniqueHom (fun Y => homOfLE (Fin.le_last Y)) (fun _ _ => Subsingleton.elim _ _)⟩
