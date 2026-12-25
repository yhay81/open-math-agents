import OMAStatements.S_mo_370953
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_370953.main := by
  intro K V _ _ _ N hN2
  have hle : LinearMap.range N ≤ LinearMap.ker N := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker]
    have hv := congrArg (fun f : Module.End K V ↦ f v) hN2
    rw [pow_two] at hv
    exact hv
  refine ⟨hle, ⟨N.quotKerEquivRange⟩, fun hfin ↦ ?_⟩
  have : FiniteDimensional K V := hfin
  have hr := LinearMap.finrank_range_add_finrank_ker N
  have hq := Submodule.finrank_quotient_add_finrank
    (Submodule.comap (LinearMap.ker N).subtype (LinearMap.range N))
  have hcomap : Module.finrank K (Submodule.comap (LinearMap.ker N).subtype (LinearMap.range N)) =
      Module.finrank K (LinearMap.range N) := by
    let e : Submodule.comap (LinearMap.ker N).subtype (LinearMap.range N) ≃ₗ[K] LinearMap.range N :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, hle y.2⟩, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact e.finrank_eq
  rw [hcomap] at hq
  omega
