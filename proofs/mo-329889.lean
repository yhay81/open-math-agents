import OMAStatements.S_mo_329889
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_329889.main := by
  intro C D _ _ F G adj hG
  constructor
  · intro hE M
    infer_instance
  · intro hu
    have hc : ∀ Y : D, IsIso (adj.counit.app Y) := fun Y => by
      have h1 : IsIso (G.map (adj.counit.app Y)) :=
        isIso_of_hom_comp_eq_id (adj.unit.app (G.obj Y)) (adj.right_triangle_components Y)
      exact isIso_of_reflects_iso _ G
    exact adj.toEquivalence.isEquivalence_inverse
