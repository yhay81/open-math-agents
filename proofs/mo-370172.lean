import OMAStatements.S_mo_370172
import Mathlib

namespace OMA.P_mo_370172

open OMA.S_mo_370172 CategoryTheory

private lemma part_zigzag {𝒞 : Type u₁} [Category.{v} 𝒞] {𝒟 : Type u₂} [Category.{v} 𝒟]
    {W : MorphismProperty 𝒞} {L : 𝒞 ⥤ 𝒟} (hW : W.IsInvertedBy L)
    {A B C : 𝒞} (f : A ⟶ C) (g : B ⟶ C) (hf : W f) (hg : W g) :
    ∃ e : L.obj A ≅ L.obj B, e.hom ≫ L.map g = L.map f ∧ e.inv ≫ L.map f = L.map g := by
  have : IsIso (L.map f) := hW f hf
  have : IsIso (L.map g) := hW g hg
  refine ⟨asIso (L.map f) ≪≫ (asIso (L.map g)).symm, ?_, ?_⟩
  · change (L.map f ≫ inv (L.map g)) ≫ L.map g = L.map f
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · change (L.map g ≫ inv (L.map f)) ≫ L.map f = L.map g
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

private lemma part_transport {𝒞 : Type u₁} [Category.{v} 𝒞] {𝒟 : Type u₂} [Category.{v} 𝒟]
    {W : MorphismProperty 𝒞} {L : 𝒞 ⥤ 𝒟} (hW : W.IsInvertedBy L)
    (F G : 𝒞 ⥤ 𝒞 ⥤ 𝒞) (η : ∀ X Y : 𝒞, (F.obj X).obj Y ⟶ (G.obj X).obj Y)
    (hη : ∀ X Y : 𝒞, W (η X Y))
    (hFR : ∀ (X : 𝒞) {Y₁ Y₂ : 𝒞} (f : Y₁ ⟶ Y₂), W f → W ((F.obj X).map f))
    (hFL : ∀ {X₁ X₂ : 𝒞} (f : X₁ ⟶ X₂) (Y : 𝒞), W f → W ((F.map f).app Y))
    (αG : ∀ X Y Z : 𝒞, (G.obj ((G.obj X).obj Y)).obj Z ≅ (G.obj X).obj ((G.obj Y).obj Z))
    (X Y Z : 𝒞) :
    Nonempty (L.obj ((F.obj ((F.obj X).obj Y)).obj Z) ≅ L.obj ((F.obj X).obj ((F.obj Y).obj Z))) := by
  have h1 : W ((F.map (η X Y)).app Z) := hFL (η X Y) Z (hη X Y)
  have h2 : W (η ((G.obj X).obj Y) Z) := hη ((G.obj X).obj Y) Z
  have h3 : W ((F.obj X).map (η Y Z)) := hFR X (η Y Z) (hη Y Z)
  have h4 : W (η X ((G.obj Y).obj Z)) := hη X ((G.obj Y).obj Z)
  have : IsIso (L.map ((F.map (η X Y)).app Z)) := hW _ h1
  have : IsIso (L.map (η ((G.obj X).obj Y) Z)) := hW _ h2
  have : IsIso (L.map ((F.obj X).map (η Y Z))) := hW _ h3
  have : IsIso (L.map (η X ((G.obj Y).obj Z))) := hW _ h4
  exact ⟨asIso (L.map ((F.map (η X Y)).app Z)) ≪≫
    asIso (L.map (η ((G.obj X).obj Y) Z)) ≪≫
    L.mapIso (αG X Y Z) ≪≫
    (asIso (L.map (η X ((G.obj Y).obj Z)))).symm ≪≫
    (asIso (L.map ((F.obj X).map (η Y Z)))).symm⟩

end OMA.P_mo_370172

theorem OMA.solution : type_of% @OMA.S_mo_370172.main :=
  fun _ _ _ _ _ _ hW =>
    ⟨fun f g hf hg => OMA.P_mo_370172.part_zigzag hW f g hf hg,
     fun F G η hη hFR hFL αG X Y Z =>
       OMA.P_mo_370172.part_transport hW F G η hη hFR hFL αG X Y Z,
     fun _ _ adj => adj.leftAdjoint_preservesColimits,
     fun f g hf hg => ⟨hg, hf, ⟨g.op⟩, ⟨f.op⟩⟩⟩
