import OMAStatements.S_mo_402677
import Mathlib

namespace OMA.P_mo_402677

open OMA.S_mo_402677 CategoryTheory

end OMA.P_mo_402677

open OMA.P_mo_402677 OMA.S_mo_402677 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_402677.main := by
  intro S X Y P _ _ _ _ pXL pXR hX p2L p2R h2 pYL p1L α F A B C _ _ _ _ f g b R _ φ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G
    rw [Adjunction.homEquiv_counit]
    simp only [bcMate, Functor.comp_obj]
    have hnat := h2.counit.naturality (α.app (pXR.obj G) ≫ p1L.map (hX.counit.app G))
    simp only [Functor.comp_map, Functor.id_map, Functor.id_obj] at hnat
    rw [Functor.map_comp, Category.assoc, hnat, ← Category.assoc]
    dsimp only [Functor.comp_obj]
    rw [h2.left_triangle_components, Category.id_comp]
  · simp only [bcMate, Functor.id_obj, Functor.id_map, NatTrans.id_app, Category.id_comp]
    exact hX.right_triangle_components F
  · exact ⟨{
      toFun := fun p => ⟨p.1.1.1, by rw [p.1.2, p.2]⟩
      invFun := fun a => ⟨⟨(a.1, b), a.2⟩, rfl⟩
      left_inv := fun ⟨⟨⟨a, b'⟩, hab⟩, hb⟩ => by
        subst hb; rfl
      right_inv := fun ⟨a, ha⟩ => rfl }⟩
  · refine Finset.sum_bij (fun p _ => p.1.1) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [p.2, hp]
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact Subtype.ext (Prod.ext heq (hp₁.trans hp₂.symm))
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact ⟨⟨(a, b), ha⟩, by simp, rfl⟩
    · intro p _; rfl
