import OMAStatements.S_mo_479363
import Mathlib

namespace OMA.S_mo_479363.Proof

open CategoryTheory Limits Pretriangulated Localization

universe v u

theorem main_proof :
    ∀ {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
      [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive]
      [Pretriangulated C] [IsTriangulated C]
      (P : ObjectProperty C) [P.IsTriangulated]
      (F : C ⥤ C) [F.CommShift ℤ] [F.IsTriangulated],
      (∀ X : C, P X → P (F.obj X)) →
      ∃ (F' : P.trW.Localization ⥤ P.trW.Localization)
        (_ : F'.CommShift ℤ)
        (_ : F'.IsTriangulated)
        (e : P.trW.Q ⋙ F' ≅ F ⋙ P.trW.Q),
        NatTrans.CommShift e.hom ℤ ∧
        ∀ T : Triangle P.trW.Localization,
          T ∈ distTriang P.trW.Localization →
            F'.mapTriangle.obj T ∈ distTriang P.trW.Localization := by
  intro C _ _ _ _ _ _ _ P _ F _ _ hPF
  have hinv : P.trW.IsInvertedBy (F ⋙ P.trW.Q) := by
    intro X Y f hf
    rw [ObjectProperty.trW_iff] at hf
    obtain ⟨Z, g, h, hT, hZ⟩ := hf
    have hFT : F.mapTriangle.obj (Triangle.mk f g h) ∈ distTriang C :=
      F.map_distinguished _ hT
    have hFtrW : P.trW (F.map f) :=
      ObjectProperty.trW.mk P hFT (hPF Z hZ)
    exact Localization.inverts P.trW.Q P.trW (F.map f) hFtrW
  let F' : P.trW.Localization ⥤ P.trW.Localization :=
    Localization.lift (F ⋙ P.trW.Q) hinv P.trW.Q
  letI : Localization.Lifting P.trW.Q P.trW (F ⋙ P.trW.Q) F' :=
    ⟨Localization.fac (F ⋙ P.trW.Q) hinv P.trW.Q⟩
  letI : F'.CommShift ℤ :=
    Functor.commShiftOfLocalization P.trW.Q P.trW ℤ (F ⋙ P.trW.Q) F'
  let e : P.trW.Q ⋙ F' ≅ F ⋙ P.trW.Q :=
    Localization.Lifting.iso P.trW.Q P.trW (F ⋙ P.trW.Q) F'
  have he : NatTrans.CommShift e.hom ℤ :=
    NatTrans.commShift_iso_hom_of_localization P.trW.Q P.trW ℤ (F ⋙ P.trW.Q) F'
  have htri : F'.IsTriangulated := by
    refine ⟨fun T hT => ?_⟩
    obtain ⟨T₀, isoT, hT₀⟩ := hT
    have hFT₀ : P.trW.Q.mapTriangle.obj (F.mapTriangle.obj T₀) ∈ distTriang P.trW.Localization :=
      P.trW.Q.map_distinguished _ (F.map_distinguished _ hT₀)
    have hmap : F'.mapTriangle.obj (P.trW.Q.mapTriangle.obj T₀) ≅
        P.trW.Q.mapTriangle.obj (F.mapTriangle.obj T₀) := by
      refine Triangle.isoMk _ _ (e.app T₀.obj₁) (e.app T₀.obj₂) (e.app T₀.obj₃) ?_ ?_ ?_
      · exact e.hom.naturality T₀.mor₁
      · exact e.hom.naturality T₀.mor₂
      · dsimp [Functor.mapTriangle, Triangle.mk]
        have hcomm := congrArg (fun α => α.app T₀.obj₁) (he.shift_comm (1 : ℤ))
        dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at hcomm
        have hnat := e.hom.naturality T₀.mor₃
        dsimp only [Functor.comp_map] at hnat
        simp only [Functor.map_comp, Category.assoc]
        rw [Functor.commShiftIso_comp_hom_app P.trW.Q F' (1 : ℤ) T₀.obj₁,
            Functor.commShiftIso_comp_hom_app F P.trW.Q (1 : ℤ) T₀.obj₁] at hcomm
        dsimp only [Functor.comp_obj, Category.assoc] at hcomm
        rw [Category.assoc] at hcomm
        rw [hcomm, reassoc_of% hnat]
    exact isomorphic_distinguished _ hFT₀ _ (F'.mapTriangle.mapIso isoT ≪≫ hmap)
  exact ⟨F', inferInstance, htri, e, he, fun T hT => htri.map_distinguished T hT⟩

end OMA.S_mo_479363.Proof

theorem OMA.solution : type_of% @OMA.S_mo_479363.main :=
  @OMA.S_mo_479363.Proof.main_proof
