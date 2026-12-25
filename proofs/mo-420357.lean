import OMAStatements.S_mo_420357
import Mathlib

namespace OMA.P_mo_420357

open OMA.S_mo_420357 CategoryTheory

end OMA.P_mo_420357

open OMA.P_mo_420357 OMA.S_mo_420357 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_420357.main := by
  intro G _ 𝒞 _ V V₁ V₂ ρ ρ₁ ρ₂ J objFn X₀ X₁ f F i j hij
  refine ⟨?_, ?_, fun j₀ => rfl, rfl, ?_⟩
  · ext g
    change ((localSys ρ).mapIso
      { hom := g
        inv := g⁻¹
        hom_inv_id := inv_mul_cancel g
        inv_hom_id := mul_inv_cancel g }).hom = (ρ g).hom
    rfl
  · exact ⟨{
      toFun := fun τ => ⟨τ.app (SingleObj.star G), fun g => τ.naturality g⟩
      invFun := fun φ =>
        { app := fun _ => φ.1
          naturality := fun _ _ g => φ.2 g }
      left_inv := fun τ => by ext x; cases x; rfl
      right_inv := fun φ => Subtype.ext rfl }⟩
  · rintro rfl
    have heq : hij = 𝟙 i := Subsingleton.elim _ _
    subst heq
    simp [F.map_id]
