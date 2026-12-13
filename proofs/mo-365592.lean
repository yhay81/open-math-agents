import OMAStatements.S_mo_365592
import Mathlib.CategoryTheory.Adjunction.Basic

open CategoryTheory OMA.S_mo_365592

theorem OMA.solution : type_of% @OMA.S_mo_365592.main := by
  intro C D S _ _ _ actC actD phi phiL adj σ hσd hσs
  constructor
  · intro c₁ c₂ f s
    unfold oplaxMap
    rw [← adj.homEquiv_naturality_left_symm, ← adj.homEquiv_naturality_right_symm]
    congr 1
    calc
      (actC.map f).app s ≫ (actC.map (adj.unit.app c₂)).app s ≫ σ (phiL.obj c₂) s
          = ((actC.map f).app s ≫ (actC.map (adj.unit.app c₂)).app s) ≫ σ (phiL.obj c₂) s := by
            rw [Category.assoc]
      _ = (actC.map (f ≫ adj.unit.app c₂)).app s ≫ σ (phiL.obj c₂) s := by
            rw [actC.map_comp, NatTrans.comp_app]
      _ = (actC.map (adj.unit.app c₁ ≫ phi.map (phiL.map f))).app s ≫ σ (phiL.obj c₂) s := by
            have hnat : f ≫ adj.unit.app c₂ = adj.unit.app c₁ ≫ phi.map (phiL.map f) :=
              adj.unit.naturality f
            rw [hnat]
      _ = ((actC.map (adj.unit.app c₁)).app s ≫
            (actC.map (phi.map (phiL.map f))).app s) ≫ σ (phiL.obj c₂) s := by
            rw [actC.map_comp, NatTrans.comp_app]
      _ = (actC.map (adj.unit.app c₁)).app s ≫
            ((actC.map (phi.map (phiL.map f))).app s ≫ σ (phiL.obj c₂) s) := by
            rw [Category.assoc]
      _ = (actC.map (adj.unit.app c₁)).app s ≫
            (σ (phiL.obj c₁) s ≫ phi.map ((actD.map (phiL.map f)).app s)) := by
            rw [hσd (phiL.map f) s]
      _ = ((actC.map (adj.unit.app c₁)).app s ≫ σ (phiL.obj c₁) s) ≫
            phi.map ((actD.map (phiL.map f)).app s) := by
            rw [Category.assoc]
  · intro c s₁ s₂ g
    unfold oplaxMap
    rw [← adj.homEquiv_naturality_left_symm, ← adj.homEquiv_naturality_right_symm]
    congr 1
    calc
      (actC.obj c).map g ≫ (actC.map (adj.unit.app c)).app s₂ ≫ σ (phiL.obj c) s₂
          = ((actC.obj c).map g ≫ (actC.map (adj.unit.app c)).app s₂) ≫ σ (phiL.obj c) s₂ := by
            rw [Category.assoc]
      _ = ((actC.map (adj.unit.app c)).app s₁ ≫
            (actC.obj (phi.obj (phiL.obj c))).map g) ≫ σ (phiL.obj c) s₂ := by
            have hnat :
                (actC.obj c).map g ≫ (actC.map (adj.unit.app c)).app s₂ =
                (actC.map (adj.unit.app c)).app s₁ ≫ (actC.obj (phi.obj (phiL.obj c))).map g :=
              (actC.map (adj.unit.app c)).naturality g
            rw [hnat]
      _ = (actC.map (adj.unit.app c)).app s₁ ≫
            ((actC.obj (phi.obj (phiL.obj c))).map g ≫ σ (phiL.obj c) s₂) := by
            rw [Category.assoc]
      _ = (actC.map (adj.unit.app c)).app s₁ ≫
            (σ (phiL.obj c) s₁ ≫ phi.map ((actD.obj (phiL.obj c)).map g)) := by
            rw [hσs (phiL.obj c) g]
      _ = ((actC.map (adj.unit.app c)).app s₁ ≫ σ (phiL.obj c) s₁) ≫
            phi.map ((actD.obj (phiL.obj c)).map g) := by
            rw [Category.assoc]
