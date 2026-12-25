import OMAStatements.S_mo_439806
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_439806.main := by
  intro C _ D _ L R adj
  refine ⟨?_, ?_, fun a b d k ↦ by omega⟩
  · intro hunit X Y
    haveI : IsIso adj.unit := hunit
    have hnat : ∀ {U V : C} (k : U ⟶ V), k ≫ adj.unit.app V = adj.unit.app U ≫ R.map (L.map k) :=
      fun k ↦ adj.unit.naturality k
    constructor
    · intro f g hfg
      dsimp only at hfg
      have h1 : adj.unit.app X ≫ R.map (L.map f) = adj.unit.app X ≫ R.map (L.map g) := by
        rw [hfg]
      have h2 : f ≫ adj.unit.app Y = g ≫ adj.unit.app Y := by
        rw [hnat f, hnat g, h1]
      exact (cancel_mono (adj.unit.app Y)).mp h2
    · intro g
      refine ⟨adj.homEquiv X (L.obj Y) g ≫ inv (adj.unit.app Y), ?_⟩
      dsimp only
      apply (adj.homEquiv X (L.obj Y)).injective
      rw [Adjunction.homEquiv_unit, ← hnat]
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · intro hbij
    haveI : L.Full := ⟨fun g ↦ ⟨((hbij _ _).2 g).choose, ((hbij _ _).2 g).choose_spec⟩⟩
    haveI : L.Faithful := ⟨fun h ↦ (hbij _ _).1 h⟩
    exact adj.unit_isIso_of_L_fully_faithful
