import OMAStatements.S_mo_497428
import Mathlib

open OMA.S_mo_497428
open CategoryTheory

namespace OMA.P_mo_497428

private lemma precomp_η_bijective {C : Type*} [Category* C] (L : IdemLocalization C)
    (X Z : C) (hZ : IsIso (L.η.app Z)) :
    Function.Bijective (fun g : L.F.obj X ⟶ Z => L.η.app X ≫ g) := by
  let _ := hZ
  have _ : IsIso (L.η.app (L.F.obj X)) := L.isIso_η_app_obj X
  have _ : IsIso (L.F.map (L.η.app X)) := L.isIso_map_η_app X
  constructor
  · intro g₁ g₂ h
    have h1 := congrArg L.F.map h
    simp only [Functor.map_comp] at h1
    have h2 : L.F.map g₁ = L.F.map g₂ := (cancel_epi (L.F.map (L.η.app X))).mp h1
    have hn1 : L.η.app (L.F.obj X) ≫ L.F.map g₁ = g₁ ≫ L.η.app Z := (L.η.naturality g₁).symm
    have hn2 : L.η.app (L.F.obj X) ≫ L.F.map g₂ = g₂ ≫ L.η.app Z := (L.η.naturality g₂).symm
    exact (cancel_mono (L.η.app Z)).mp (hn1.symm.trans ((congrArg _ h2).trans hn2))
  · intro f
    refine ⟨L.F.map f ≫ inv (L.η.app Z), ?_⟩
    dsimp only
    have hn : L.η.app X ≫ L.F.map f = f ≫ L.η.app Z := (L.η.naturality f).symm
    rw [← Category.assoc, hn, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

private lemma local_of_iso {C : Type*} [Category* C] (L : IdemLocalization C)
    {X Y : C} (e : X ≅ Y) (hX : IsIso (L.η.app X)) : IsIso (L.η.app Y) := by
  let _ := hX
  have hn : e.hom ≫ L.η.app Y = L.η.app X ≫ L.F.map e.hom := L.η.naturality e.hom
  have _ : IsIso (L.η.app X ≫ L.F.map e.hom) := inferInstance
  have _ : IsIso (e.hom ≫ L.η.app Y) := hn ▸ inferInstance
  exact IsIso.of_isIso_comp_left e.hom (L.η.app Y)

private lemma equiv_of_iso_local {C : Type*} [Category* C] (L : IdemLocalization C)
    {X Y : C} (hX : IsIso (L.η.app X)) (hY : IsIso (L.η.app Y))
    {f : X ⟶ Y} (hf : IsIso (L.F.map f)) : IsIso f := by
  let _ := hX; let _ := hY; let _ := hf
  have hn : f ≫ L.η.app Y = L.η.app X ≫ L.F.map f := L.η.naturality f
  have _ : IsIso (f ≫ L.η.app Y) := hn ▸ inferInstance
  exact IsIso.of_isIso_comp_right f (L.η.app Y)

end OMA.P_mo_497428

open OMA.P_mo_497428

theorem OMA.solution : type_of% @OMA.S_mo_497428.main := by
  intro C _ L K hKL
  have hcomp_iso : Nonempty ((K.F ⋙ L.F) ≅ (L.F ⋙ K.F ⋙ L.F)) := by
    let α : (K.F ⋙ L.F) ⟶ (L.F ⋙ K.F ⋙ L.F) :=
      Functor.whiskerRight (Functor.whiskerRight L.η K.F) L.F
    have _ : ∀ X : C, IsIso (α.app X) := fun X =>
      hKL (L.η.app X) (L.isIso_map_η_app X)
    exact ⟨@asIso _ _ _ _ α (NatIso.isIso_of_isIso_app α)⟩
  refine ⟨hcomp_iso, ?_⟩
  intro hLK
  intro M ηM
  have hM_L : ∀ X : C, IsIso (L.η.app (M.obj X)) := fun X => L.isIso_η_app_obj (K.F.obj X)
  have hM_K : ∀ X : C, IsIso (K.η.app (M.obj X)) := fun X =>
    hLK (K.F.obj X) (K.isIso_η_app_obj X)
  have hη_app_eq : ∀ X : C, ηM.app X = K.η.app X ≫ L.η.app (K.F.obj X) := fun _ => rfl
  have hloc_iff : ∀ X : C, IsIso (ηM.app X) ↔ IsIso (L.η.app X) ∧ IsIso (K.η.app X) := by
    intro X
    constructor
    · intro hηM
      let _ := hηM
      have he : X ≅ M.obj X := asIso (ηM.app X)
      exact ⟨local_of_iso L he.symm (hM_L X), local_of_iso K he.symm (hM_K X)⟩
    · rintro ⟨hL, hK⟩
      let _ := hL; let _ := hK
      have hKLX : IsIso (L.η.app (K.F.obj X)) := local_of_iso L (asIso (K.η.app X)) hL
      rw [hη_app_eq]
      infer_instance
  have hbij : ∀ X Z : C, IsIso (L.η.app Z) → IsIso (K.η.app Z) →
      Function.Bijective (fun g : M.obj X ⟶ Z => ηM.app X ≫ g) := by
    intro X Z hLZ hKZ
    have h1 := precomp_η_bijective L (K.F.obj X) Z hLZ
    have h2 := precomp_η_bijective K X Z hKZ
    have heq : (fun g : M.obj X ⟶ Z => ηM.app X ≫ g) =
        (fun h : K.F.obj X ⟶ Z => K.η.app X ≫ h) ∘
        (fun g : L.F.obj (K.F.obj X) ⟶ Z => L.η.app (K.F.obj X) ≫ g) := by
      funext g; simp [hη_app_eq, Category.assoc]
    rw [heq]
    exact h2.comp h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X
    have h1 : IsIso (ηM.app (M.obj X)) := (hloc_iff (M.obj X)).mpr ⟨hM_L X, hM_K X⟩
    have h2 : IsIso (M.map (ηM.app X)) := by
      change IsIso (L.F.map (K.F.map (K.η.app X ≫ L.η.app (K.F.obj X))))
      rw [Functor.map_comp, Functor.map_comp]
      have _ : IsIso (K.F.map (K.η.app X)) := K.isIso_map_η_app X
      have _ : IsIso (L.F.map (K.F.map (K.η.app X))) := inferInstance
      have _ : IsIso (L.F.map (K.F.map (L.η.app (K.F.obj X)))) :=
        hKL (L.η.app (K.F.obj X)) (L.isIso_map_η_app (K.F.obj X))
      infer_instance
    have h3 : M.map (ηM.app X) = ηM.app (M.obj X) := by
      have hsub := hbij X (M.obj (M.obj X)) (hM_L (M.obj X)) (hM_K (M.obj X))
      have heq : (fun g : M.obj X ⟶ M.obj (M.obj X) => ηM.app X ≫ g) (M.map (ηM.app X)) =
          (fun g : M.obj X ⟶ M.obj (M.obj X) => ηM.app X ≫ g) (ηM.app (M.obj X)) :=
        (ηM.naturality (ηM.app X)).symm
      exact hsub.1 heq
    exact ⟨h1, h2, h3⟩
  · exact hloc_iff
  · exact hbij
  · intro hK_pres_L
    obtain ⟨e1⟩ := hcomp_iso
    let γ : (L.F ⋙ K.F) ⟶ (L.F ⋙ K.F ⋙ L.F) := Functor.whiskerLeft (L.F ⋙ K.F) L.η
    have _ : ∀ X : C, IsIso (γ.app X) := fun X =>
      hK_pres_L (L.F.obj X) (L.isIso_η_app_obj X)
    let e2 : (L.F ⋙ K.F) ≅ (L.F ⋙ K.F ⋙ L.F) :=
      @asIso _ _ _ _ γ (NatIso.isIso_of_isIso_app γ)
    exact ⟨e1.trans e2.symm⟩
