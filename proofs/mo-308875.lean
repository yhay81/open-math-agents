import OMAStatements.S_mo_308875
import Mathlib

open OMA.S_mo_308875 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_308875.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C _ LKn Ln1 LKn1 q s p M N α
    exact (q ≫ s ≫ p).naturality α
  · intro C _ T a b ι r
    exact ⟨fun h => by rw [← T.map_comp, h, T.map_id],
           fun h => by rw [← T.map_comp, h, T.map_id]⟩
  · intro C _ LKn Ln1 LKn1 q s p M N P α β
    exact (q ≫ s ≫ p).naturality (α ≫ β)
  · intro X π A g hcompat
    refine ⟨fun a => ⟨fun n => g n a, fun n => hcompat n a⟩, fun _ _ => rfl, ?_⟩
    intro h' hh'
    funext a
    apply Subtype.ext; funext n
    exact hh' n a
