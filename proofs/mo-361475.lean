import OMAStatements.S_mo_361475
import Mathlib

open OMA.S_mo_361475 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_361475.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C _ Y U p
    let toY : Over (Over.mk p) ⥤ Over Y :=
      { obj := fun A => Over.mk A.hom.left
        map := fun φ => Over.homMk φ.left.left (congrArg CommaMorphism.left φ.w)
        map_id := fun _ => by apply Over.OverMorphism.ext; rfl
        map_comp := fun _ _ => by apply Over.OverMorphism.ext; rfl }
    let ofY : Over Y ⥤ Over (Over.mk p) :=
      { obj := fun B =>
          Over.mk (Over.homMk B.hom (by dsimp) : Over.mk (B.hom ≫ p) ⟶ Over.mk p)
        map := fun {B1 B2} ψ => Over.homMk
          (Over.homMk ψ.left (by change ψ.left ≫ B2.hom ≫ p = B1.hom ≫ p; rw [← Category.assoc, ψ.w]) :
            Over.mk (B1.hom ≫ p) ⟶ Over.mk (B2.hom ≫ p))
          (by apply Over.OverMorphism.ext; exact ψ.w)
        map_id := fun _ => by apply Over.OverMorphism.ext; apply Over.OverMorphism.ext; rfl
        map_comp := fun _ _ => by apply Over.OverMorphism.ext; apply Over.OverMorphism.ext; rfl }
    refine ⟨{
      functor := toY
      inverse := ofY
      unitIso := NatIso.ofComponents
        (fun A => Over.isoMk
          (Over.isoMk (Iso.refl A.left.left) (by
            dsimp [toY, ofY]
            rw [Category.id_comp]
            exact A.hom.w))
          (by apply Over.OverMorphism.ext; dsimp [toY, ofY]; exact Category.id_comp A.hom.left))
        (fun φ => by apply Over.OverMorphism.ext; apply Over.OverMorphism.ext; dsimp [toY, ofY]; simp)
      counitIso := NatIso.ofComponents
        (fun B => Over.isoMk (Iso.refl B.left) (by dsimp [toY, ofY]; simp))
        (fun ψ => by apply Over.OverMorphism.ext; dsimp [toY, ofY]; simp)
      functor_unitIso_comp := fun A => by apply Over.OverMorphism.ext; dsimp [toY, ofY]; simp
    }⟩
  · intro C D _ _ L ι adj _ _ Z
    exact inferInstance
  · intro C D _ _ L ι adj _ _ X
    constructor
    · rintro ⟨Z, ⟨e⟩⟩
      have htri : ι.map (adj.counit.app Z) ≫ 𝟙 (ι.obj Z) = ι.map (adj.counit.app Z) :=
        Category.comp_id _
      have hr := adj.right_triangle_components Z
      have : IsIso (adj.counit.app Z) := inferInstance
      have : IsIso (ι.map (adj.counit.app Z)) := inferInstance
      have : IsIso (adj.unit.app (ι.obj Z)) :=
        IsIso.of_isIso_comp_right (adj.unit.app (ι.obj Z)) (ι.map (adj.counit.app Z))
      have hnat := adj.unit.naturality e.hom
      dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hnat
      have heq : adj.unit.app X = e.inv ≫ adj.unit.app (ι.obj Z) ≫ ι.map (L.map e.hom) := by
        rw [← hnat, ← Category.assoc, e.inv_hom_id, Category.id_comp]
      rw [heq]
      infer_instance
    · intro h
      exact ⟨L.obj X, ⟨(asIso (adj.unit.app X)).symm⟩⟩
  · intro C D _ _ L ι adj X Y f
    constructor
    · intro hf Z
      have hbijL : Function.Bijective (fun h : L.obj Y ⟶ Z => L.map f ≫ h) :=
        ⟨fun h1 h2 hh => (cancel_epi (L.map f)).mp hh,
         fun h => ⟨inv (L.map f) ≫ h, by dsimp only; rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]⟩⟩
      have heq : (fun g : Y ⟶ ι.obj Z => f ≫ g) =
          (adj.homEquiv X Z) ∘ (fun h : L.obj Y ⟶ Z => L.map f ≫ h) ∘ (adj.homEquiv Y Z).symm := by
        funext g
        simp only [Function.comp_apply, adj.homEquiv_naturality_left, Equiv.apply_symm_apply]
      rw [heq]
      exact (adj.homEquiv X Z).bijective.comp (hbijL.comp (adj.homEquiv Y Z).symm.bijective)
    · intro hbij
      let φ : L.obj Y ⟶ L.obj X :=
        (adj.homEquiv Y (L.obj X)).symm (Classical.choose ((hbij (L.obj X)).2 (adj.unit.app X)))
      have hφ : f ≫ adj.homEquiv Y (L.obj X) φ = adj.unit.app X := by
        simp only [φ, Equiv.apply_symm_apply]
        exact Classical.choose_spec ((hbij (L.obj X)).2 (adj.unit.app X))
      have hleft : L.map f ≫ φ = 𝟙 (L.obj X) := by
        apply (adj.homEquiv X (L.obj X)).injective
        rw [adj.homEquiv_naturality_left, hφ, adj.homEquiv_unit, ι.map_id]
        exact (Category.comp_id _).symm
      have hright : φ ≫ L.map f = 𝟙 (L.obj Y) := by
        apply (adj.homEquiv Y (L.obj Y)).injective
        apply (hbij (L.obj Y)).1
        change f ≫ adj.homEquiv Y (L.obj Y) (φ ≫ L.map f) =
          f ≫ adj.homEquiv Y (L.obj Y) (𝟙 (L.obj Y))
        rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left,
          ← Category.assoc, hleft, Category.id_comp, Category.comp_id]
      exact ⟨⟨φ, hleft, hright⟩⟩
  · intro C D _ _ L ι adj _ _ X
    constructor
    · intro hη A B f hf
      have hbijι : Function.Bijective (fun g : B ⟶ ι.obj (L.obj X) => f ≫ g) := by
        have hbijL : Function.Bijective (fun h : L.obj B ⟶ L.obj X => L.map f ≫ h) :=
          ⟨fun h1 h2 hh => (cancel_epi (L.map f)).mp hh,
           fun h => ⟨inv (L.map f) ≫ h, by dsimp only; rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]⟩⟩
        have heq : (fun g : B ⟶ ι.obj (L.obj X) => f ≫ g) =
            (adj.homEquiv A (L.obj X)) ∘
              (fun h : L.obj B ⟶ L.obj X => L.map f ≫ h) ∘ (adj.homEquiv B (L.obj X)).symm := by
          funext g; simp only [Function.comp_apply, adj.homEquiv_naturality_left, Equiv.apply_symm_apply]
        rw [heq]
        exact (adj.homEquiv A (L.obj X)).bijective.comp (hbijL.comp (adj.homEquiv B (L.obj X)).symm.bijective)
      let e : X ≅ ι.obj (L.obj X) := asIso (adj.unit.app X)
      have heqX : (fun g : B ⟶ X => f ≫ g) =
          (fun g' : A ⟶ ι.obj (L.obj X) => g' ≫ e.inv) ∘
            (fun g' : B ⟶ ι.obj (L.obj X) => f ≫ g') ∘ (fun g : B ⟶ X => g ≫ e.hom) := by
        funext g; simp [Category.assoc]
      rw [heqX]
      have hpost1 : Function.Bijective (fun g : B ⟶ X => g ≫ e.hom) :=
        ⟨fun g1 g2 hh => (cancel_mono e.hom).mp hh, fun g' => ⟨g' ≫ e.inv, by simp⟩⟩
      have hpost2 : Function.Bijective (fun g' : A ⟶ ι.obj (L.obj X) => g' ≫ e.inv) :=
        ⟨fun g1 g2 hh => (cancel_mono e.inv).mp hh, fun g => ⟨g ≫ e.hom, by simp⟩⟩
      exact hpost2.comp (hbijι.comp hpost1)
    · intro hloc
      have hunit_iso : IsIso (L.map (adj.unit.app X)) := by
        have htri : L.map (adj.unit.app X) ≫ adj.counit.app (L.obj X) = 𝟙 (L.obj X) :=
          adj.left_triangle_components X
        have : IsIso (adj.counit.app (L.obj X)) := inferInstance
        exact IsIso.of_isIso_comp_right (L.map (adj.unit.app X)) (adj.counit.app (L.obj X))
      have hbij := hloc X (ι.obj (L.obj X)) (adj.unit.app X) hunit_iso
      obtain ⟨r, hr⟩ := hbij.2 (𝟙 X)
      dsimp only at hr
      have hleft : r ≫ adj.unit.app X = 𝟙 (ι.obj (L.obj X)) := by
        have h1 : adj.unit.app X ≫ (r ≫ adj.unit.app X) = adj.unit.app X ≫ 𝟙 (ι.obj (L.obj X)) := by
          rw [← Category.assoc, hr]
          exact (Category.id_comp (adj.unit.app X)).trans (Category.comp_id _).symm
        have hbij2 : Function.Bijective (fun g : ι.obj (L.obj X) ⟶ ι.obj (L.obj X) =>
            adj.unit.app X ≫ g) := by
          have hcomp : Function.Bijective (fun h : L.obj (ι.obj (L.obj X)) ⟶ L.obj X =>
              L.map (adj.unit.app X) ≫ h) :=
            ⟨fun h1 h2 hh => (cancel_epi (L.map (adj.unit.app X))).mp hh,
             fun h => ⟨inv (L.map (adj.unit.app X)) ≫ h, by dsimp only; rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]⟩⟩
          have heq : (fun g : ι.obj (L.obj X) ⟶ ι.obj (L.obj X) => adj.unit.app X ≫ g) =
              (adj.homEquiv X (L.obj X)) ∘
                (fun h => L.map (adj.unit.app X) ≫ h) ∘ (adj.homEquiv (ι.obj (L.obj X)) (L.obj X)).symm := by
            funext g
            simp only [Function.comp_apply, adj.homEquiv_naturality_left]
            dsimp only [Functor.comp_obj]
            rw [Equiv.apply_symm_apply]
          rw [heq]
          exact (adj.homEquiv X (L.obj X)).bijective.comp
            (hcomp.comp (adj.homEquiv (ι.obj (L.obj X)) (L.obj X)).symm.bijective)
        exact hbij2.1 h1
      exact ⟨⟨r, hr, hleft⟩⟩
