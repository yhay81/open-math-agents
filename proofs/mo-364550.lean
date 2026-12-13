import OMAStatements.S_mo_364550
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.EpiMono

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_364550.main := by
  intro C _ U A a f hepi haf
  have hfa : f ≫ a = 𝟙 A := by
    apply (cancel_epi a).mp
    rw [← Category.assoc, haf, Category.id_comp, Category.comp_id]
  exact ⟨⟨⟨f, haf, hfa⟩⟩, hfa⟩
