import OMAStatements.S_mo_76767
import Mathlib.LinearAlgebra.Dimension.DivisionRing

theorem OMA.solution : type_of% @OMA.S_mo_76767.main := by
  intro K _ TX _ _ _ TY _ _ _ dπ
  have hsurj_dim : Function.Surjective dπ →
      Module.finrank K (LinearMap.ker dπ) + Module.finrank K TY = Module.finrank K TX := by
    intro hsurj
    have hq := Submodule.finrank_quotient_add_finrank (LinearMap.ker dπ)
    have heq : Module.finrank K (TX ⧸ LinearMap.ker dπ) = Module.finrank K TY :=
      (dπ.quotKerEquivOfSurjective hsurj).finrank_eq
    omega
  have hsec_surj : (∃ ds : TY →ₗ[K] TX, dπ ∘ₗ ds = LinearMap.id) → Function.Surjective dπ := by
    rintro ⟨ds, hds⟩ y
    refine ⟨ds y, ?_⟩
    have := congrArg (fun f : TY →ₗ[K] TY => f y) hds
    exact this
  refine ⟨?_, ?_⟩
  · intro hsec
    have hsurj := hsec_surj hsec
    have hadd := hsurj_dim hsurj
    exact ⟨hsurj, hadd, by omega⟩
  · intro hgt
    have hnsurj : ¬ Function.Surjective dπ := fun hsurj => by
      have hadd := hsurj_dim hsurj
      omega
    exact ⟨hnsurj, fun hsec => hnsurj (hsec_surj hsec)⟩
