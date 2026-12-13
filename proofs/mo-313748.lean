import OMAStatements.S_mo_313748
import Mathlib

open CategoryTheory OMA.S_mo_313748

theorem OMA.solution : type_of% @OMA.S_mo_313748.main := by
  intro C D _ _ F hCore hArr
  have hEss : F.EssSurj := by
    refine ⟨fun Y => ?_⟩
    obtain ⟨X, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := F.core) (Core.mk Y)
    exact ⟨Core.of X, ⟨e.hom.iso⟩⟩
  have hFaith : F.Faithful := by
    refine ⟨fun {X Y} {f g} hfg => ?_⟩
    let af : Arrow C := Arrow.mk f
    let ag : Arrow C := Arrow.mk g
    let uIso : F.mapArrow.obj af ≅ F.mapArrow.obj ag :=
      Arrow.isoMk (Iso.refl (F.obj X)) (Iso.refl (F.obj Y))
        (by change 𝟙 (F.obj X) ≫ F.map g = F.map f ≫ 𝟙 (F.obj Y); simp [hfg])
    let u : F.mapArrow.core.obj (Core.mk af) ⟶ F.mapArrow.core.obj (Core.mk ag) := ⟨uIso⟩
    have hArrFull : F.mapArrow.core.Full := inferInstance
    obtain ⟨v, hv⟩ := hArrFull.map_surjective u
    have hv_left : F.core.map (⟨Arrow.leftFunc.mapIso v.iso⟩ : Core.mk X ⟶ Core.mk X) =
        𝟙 (F.core.obj (Core.mk X)) := by
      ext
      exact congrArg (fun m => m.iso.hom.left) hv
    have hv_right : F.core.map (⟨Arrow.rightFunc.mapIso v.iso⟩ : Core.mk Y ⟶ Core.mk Y) =
        𝟙 (F.core.obj (Core.mk Y)) := by
      ext
      exact congrArg (fun m => m.iso.hom.right) hv
    have hCoreFaith : F.core.Faithful := inferInstance
    have hL_id : (⟨Arrow.leftFunc.mapIso v.iso⟩ : Core.mk X ⟶ Core.mk X) = 𝟙 (Core.mk X) :=
      hCoreFaith.map_injective (by simpa using hv_left)
    have hR_id : (⟨Arrow.rightFunc.mapIso v.iso⟩ : Core.mk Y ⟶ Core.mk Y) = 𝟙 (Core.mk Y) :=
      hCoreFaith.map_injective (by simpa using hv_right)
    have hL_hom : v.iso.hom.left = 𝟙 X := congrArg (fun m => m.iso.hom) hL_id
    have hR_hom : v.iso.hom.right = 𝟙 Y := congrArg (fun m => m.iso.hom) hR_id
    have hw := v.iso.hom.w
    simpa [af, ag, hL_hom, hR_hom] using hw.symm
  have hFull : F.Full := by
    refine ⟨fun {X Y} u => ?_⟩
    obtain ⟨a, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := F.mapArrow.core) (Core.mk (Arrow.mk u))
    let a₀ : Arrow C := Core.of a
    let α : F.mapArrow.obj a₀ ≅ Arrow.mk u := e.hom.iso
    let αL : F.core.obj (Core.mk a₀.left) ⟶ F.core.obj (Core.mk X) := ⟨Arrow.leftFunc.mapIso α⟩
    let αR : F.core.obj (Core.mk a₀.right) ⟶ F.core.obj (Core.mk Y) := ⟨Arrow.rightFunc.mapIso α⟩
    have hCoreFull : F.core.Full := inferInstance
    obtain ⟨β, hβ⟩ := hCoreFull.map_surjective αL
    obtain ⟨γ, hγ⟩ := hCoreFull.map_surjective αR
    refine ⟨β.iso.inv ≫ a₀.hom ≫ γ.iso.hom, ?_⟩
    let l_hom : F.obj a₀.left ⟶ F.obj X := α.hom.left
    let l_inv : F.obj X ⟶ F.obj a₀.left := α.inv.left
    let r_hom : F.obj a₀.right ⟶ F.obj Y := α.hom.right
    have hβ_inv : F.map β.iso.inv = l_inv := by
      have h1 : F.mapIso β.iso = Arrow.leftFunc.mapIso α := congrArg CoreHom.iso hβ
      exact congrArg Iso.inv h1
    have hγ_hom : F.map γ.iso.hom = r_hom := by
      have h1 : F.mapIso γ.iso = Arrow.rightFunc.mapIso α := congrArg CoreHom.iso hγ
      exact congrArg Iso.hom h1
    have hw : F.map a₀.hom ≫ r_hom = l_hom ≫ u := α.hom.w.symm
    have hinv : l_inv ≫ l_hom = 𝟙 (F.obj X) := congrArg CommaMorphism.left α.inv_hom_id
    rw [F.map_comp, F.map_comp, hβ_inv, hγ_hom, hw, ← Category.assoc, hinv, Category.id_comp]
  exact {}
