import OMAStatements.S_mo_231615
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_231615.main := by
  constructor
  · intro K _ C _ _ δ d hsub i hi
    have : Subsingleton (C i) := hsub i hi
    exact ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  · intro K C₀ C₁ C₂ _ _ _ _ _ _ _ _ _ _ d₀ d₁ hcomp
    have hle : LinearMap.range d₀ ≤ LinearMap.ker d₁ := by
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      exact congrArg (fun f : C₀ →ₗ[K] C₂ ↦ f x) hcomp
    have hr0 := LinearMap.finrank_range_add_finrank_ker d₀
    have hr1 := LinearMap.finrank_range_add_finrank_ker d₁
    have hq2 := Submodule.finrank_quotient_add_finrank (LinearMap.range d₁)
    have hq1 := Submodule.finrank_quotient_add_finrank
      (Submodule.comap (LinearMap.ker d₁).subtype (LinearMap.range d₀))
    have hcomap_eq : Module.finrank K (Submodule.comap (LinearMap.ker d₁).subtype (LinearMap.range d₀)) =
        Module.finrank K (LinearMap.range d₀) := by
      let e : Submodule.comap (LinearMap.ker d₁).subtype (LinearMap.range d₀) ≃ₗ[K] LinearMap.range d₀ :=
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          invFun := fun y ↦ ⟨⟨y.1, hle y.2⟩, y.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      exact e.finrank_eq
    rw [hcomap_eq] at hq1
    omega
