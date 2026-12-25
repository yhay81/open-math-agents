import OMAStatements.S_mo_320674
import Mathlib

open CategoryTheory OMA.S_mo_320674

theorem OMA.solution : type_of% @OMA.S_mo_320674.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C D _ _ Sinf Ωinf SU ΩU SS ΩS adjInf adjU adjS θ
    let α : ΩU ⋙ Sinf ⟶ Sinf ⋙ ΩS := {
      app := fun X => adjS.homEquiv (Sinf.obj (ΩU.obj X)) (Sinf.obj X)
        (θ.inv.app (ΩU.obj X) ≫ Sinf.map (adjU.counit.app X))
      naturality := fun X Y f => by
        apply (adjS.homEquiv (Sinf.obj (ΩU.obj X)) (Sinf.obj Y)).symm.injective
        dsimp only [Functor.comp_obj, Functor.comp_map]
        rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm,
          Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        have hnat := θ.inv.naturality (ΩU.map f)
        dsimp only [Functor.comp_obj, Functor.comp_map] at hnat ⊢
        have hc := adjU.counit.naturality f
        dsimp only [Functor.comp_map, Functor.id_map] at hc
        rw [reassoc_of% hnat, Category.assoc, ← Sinf.map_comp, hc, Sinf.map_comp] }
    have hα_eq : ∀ X : C, (adjS.homEquiv (Sinf.obj (ΩU.obj X)) (Sinf.obj X)).symm (α.app X) =
        θ.inv.app (ΩU.obj X) ≫ Sinf.map (adjU.counit.app X) := fun X =>
      Equiv.symm_apply_apply _ _
    have hR : Nonempty (ΩS ⋙ Ωinf ≅ Ωinf ⋙ ΩU) :=
      ⟨((adjInf.comp adjS).ofNatIsoLeft θ.symm).rightAdjointUniq (adjU.comp adjInf)⟩
    exact ⟨⟨α, hα_eq⟩, hR⟩
  · intro R _ C n
    exact ⟨⟨Equiv.cast (congrArg C.obj (by omega : n - -1 - 1 = n))⟩,
           ⟨Equiv.cast (congrArg C.obj (by omega : n - 1 - -1 = n))⟩⟩
  · intro R _ _
    constructor
    · exact ⟨fun f g => funext fun h => absurd h.down (by omega)⟩
    · exact ⟨⟨fun _ => 0, fun _ => 1, fun h => zero_ne_one (congrFun h ⟨by omega⟩)⟩⟩
