import OMAStatements.S_mo_482270
import Mathlib.Logic.Equiv.Defs

open OMA.S_mo_482270

private noncomputable def activeToFun {X Y : Type} {x0 : X}
    (f : ActiveMap X (Option Y) x0 none) (x : {x : X // x ≠ x0}) : Y :=
  (f.toFun x.1).get (Option.isSome_iff_ne_none.mpr fun h => x.2 (f.active x.1 h))

private noncomputable def funToActive {X Y : Type} {x0 : X}
    (g : {x : X // x ≠ x0} → Y) : ActiveMap X (Option Y) x0 none := by
  classical
  exact
    { toFun := fun x => if hx : x = x0 then none else some (g ⟨x, hx⟩)
      map_pt := by simp
      active := fun x hx => by
        by_contra hne
        simp [hne] at hx }

private lemma activeMap_ext {X Y : Type} {x0 : X} {y0 : Y}
    {f₁ f₂ : ActiveMap X Y x0 y0} (h : ∀ x, f₁.toFun x = f₂.toFun x) : f₁ = f₂ := by
  cases f₁
  cases f₂
  congr
  exact funext h

private noncomputable def activeEquiv (X Y : Type) (x0 : X) :
    ActiveMap X (Option Y) x0 none ≃ ({x : X // x ≠ x0} → Y) where
  toFun := activeToFun
  invFun := funToActive
  left_inv := fun f => by
    apply activeMap_ext
    intro x
    classical
    change (if hx : x = x0 then none else some (activeToFun f ⟨x, hx⟩)) = f.toFun x
    split_ifs with hx
    · subst hx
      exact f.map_pt.symm
    · exact Option.some_get _
  right_inv := fun g => by
    funext ⟨x, hx⟩
    classical
    have hval : (funToActive g).toFun x = some (g ⟨x, hx⟩) := by
      change (if h : x = x0 then none else some (g ⟨x, h⟩)) = some (g ⟨x, hx⟩)
      simp [hx]
    have hget : some (activeToFun (funToActive g) ⟨x, hx⟩) = some (g ⟨x, hx⟩) := by
      rw [← hval]
      exact Option.some_get _
    exact Option.some.inj hget

theorem OMA.solution : type_of% @OMA.S_mo_482270.main := by
  refine ⟨activeEquiv, ?_, ?_, ?_⟩
  · intro X Y x0 f x
    exact (Option.some_get _).symm
  · intro X Y Z x0 g f
    funext x
    apply Option.some.inj
    have h1 : some (activeEquiv X Z x0 (compActive (optionMapActive g) f) x) =
        Option.map g (f.toFun x.1) := Option.some_get _
    have h2 : f.toFun x.1 = some (activeEquiv X Y x0 f x) := (Option.some_get _).symm
    rw [h1, h2]
    rfl
  · intro X₁ X₂ Y x₁ x₂ h f
    funext x
    apply Option.some.inj
    have h1 : some (activeEquiv X₁ Y x₁ (compActive f h) x) = f.toFun (h.toFun x.1) :=
      Option.some_get _
    have h2 : some (activeEquiv X₂ Y x₂ f (restrictActive h x)) = f.toFun (h.toFun x.1) :=
      Option.some_get _
    exact h1.trans h2.symm
