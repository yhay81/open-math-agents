import OMAStatements.S_mo_332279
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_332279.main := by
  intro C D _ _ e
  refine ⟨?_, ?_, ?_⟩
  · intro X Y f
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro h
        have : IsIso (e.functor.map f) := h
        exact isIso_of_fully_faithful e.functor f
      · intro h
        have : IsIso f := h
        infer_instance
    · constructor
      · intro h
        have : Mono (e.functor.map f) := h
        exact e.functor.mono_of_mono_map h
      · intro h
        have : Mono f := h
        infer_instance
    · constructor
      · intro h
        have : Epi (e.functor.map f) := h
        exact e.functor.epi_of_epi_map h
      · intro h
        have : Epi f := h
        infer_instance
  · intro X
    constructor
    · intro hX
      exact ⟨IsInitial.ofIso (hX.isInitialObj e.functor) (Iso.refl _)⟩
    · intro hX
      exact ⟨IsTerminal.ofIso (hX.isTerminalObj e.functor) (Iso.refl _)⟩
  · intro X
    have hf : e.functor.map (e.unitIso.hom.app X) ≫ e.counitIso.hom.app (e.functor.obj X) =
        𝟙 (e.functor.obj X) := e.functor_unitIso_comp X
    have hcomp : e.functor.map (e.unitIso.inv.app X) ≫ e.functor.map (e.unitIso.hom.app X) =
        𝟙 (e.functor.obj (e.inverse.obj (e.functor.obj X))) := by
      rw [← e.functor.map_comp, e.unitIso.inv_hom_id_app]
      exact e.functor.map_id _
    have hinv1 : e.functor.map (e.unitIso.inv.app X) = e.counitIso.hom.app (e.functor.obj X) := by
      have hassoc := Category.assoc (e.functor.map (e.unitIso.inv.app X))
        (e.functor.map (e.unitIso.hom.app X)) (e.counitIso.hom.app (e.functor.obj X))
      rw [hcomp, hf] at hassoc
      exact (Category.comp_id _).symm.trans (hassoc.symm.trans (Category.id_comp _))
    refine ⟨{
      toFun := fun α => {
        hom := e.functor.map α.hom
        inv := e.functor.map α.inv
        hom_inv_id := by rw [← e.functor.map_comp, α.hom_inv_id]; exact e.functor.map_id _
        inv_hom_id := by rw [← e.functor.map_comp, α.inv_hom_id]; exact e.functor.map_id _
      }
      invFun := fun β => {
        hom := e.unitIso.hom.app X ≫ e.inverse.map β.hom ≫ e.unitIso.inv.app X
        inv := e.unitIso.hom.app X ≫ e.inverse.map β.inv ≫ e.unitIso.inv.app X
        hom_inv_id := by
          simp only [Category.assoc, Iso.inv_hom_id_app_assoc, ← e.inverse.map_comp_assoc,
            β.hom_inv_id]
          rw [e.inverse.map_id, Category.id_comp, e.unitIso.hom_inv_id_app]; rfl
        inv_hom_id := by
          simp only [Category.assoc, Iso.inv_hom_id_app_assoc, ← e.inverse.map_comp_assoc,
            β.inv_hom_id]
          rw [e.inverse.map_id, Category.id_comp, e.unitIso.hom_inv_id_app]; rfl
      }
      left_inv := fun α => by
        apply Iso.ext
        change e.unitIso.hom.app X ≫ e.inverse.map (e.functor.map α.hom) ≫ e.unitIso.inv.app X =
          α.hom
        have hnat := e.unitIso.hom.naturality α.hom
        simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map] at hnat
        rw [← Category.assoc, ← hnat, Category.assoc, e.unitIso.hom_inv_id_app]
        exact Category.comp_id _
      right_inv := fun β => by
        apply Iso.ext
        change e.functor.map (e.unitIso.hom.app X ≫ e.inverse.map β.hom ≫ e.unitIso.inv.app X) =
          β.hom
        rw [e.functor.map_comp, e.functor.map_comp, hinv1]
        have hnat := e.counitIso.hom.naturality β.hom
        simp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map, Functor.id_map] at hnat
        rw [hnat, ← Category.assoc, hf]
        exact Category.id_comp _
      map_mul' := fun α₁ α₂ => by
        apply Iso.ext
        change e.functor.map (α₂.hom ≫ α₁.hom) = e.functor.map α₂.hom ≫ e.functor.map α₁.hom
        exact e.functor.map_comp α₂.hom α₁.hom
    }⟩
