import OMAStatements.S_mo_481168
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_481168.main := by
  intro L _ ε hsurj
  dsimp only
  let I : Ideal L := RingHom.ker ε
  have hmap_le : ∀ (M N : Type) [AddCommGroup M] [Module L M] [AddCommGroup N] [Module L N]
      (f : M →ₗ[L] N), I • (⊤ : Submodule L M) ≤ (I • (⊤ : Submodule L N)).comap f := by
    intro M N _ _ _ _ f
    refine Submodule.smul_le.mpr fun r hr x _ ↦ ?_
    change f (r • x) ∈ I • (⊤ : Submodule L N)
    rw [map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  refine ⟨⟨RingHom.quotientKerEquivOfSurjective hsurj⟩, ?_, ?_⟩
  · intro M N _ _ _ _ f
    refine ⟨hmap_le M N f, fun hf q ↦ ?_⟩
    obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨m, rfl⟩ := hf n
    refine ⟨Submodule.Quotient.mk m, ?_⟩
    exact Submodule.mapQ_apply _ _ _ _
  · intro M N _ _ _ _ e
    let φ : (M ⧸ (I • (⊤ : Submodule L M))) →ₗ[L] (N ⧸ (I • (⊤ : Submodule L N))) :=
      Submodule.mapQ _ _ e.toLinearMap (hmap_le M N e.toLinearMap)
    let ψ : (N ⧸ (I • (⊤ : Submodule L N))) →ₗ[L] (M ⧸ (I • (⊤ : Submodule L M))) :=
      Submodule.mapQ _ _ e.symm.toLinearMap (hmap_le N M e.symm.toLinearMap)
    refine ⟨LinearEquiv.ofLinearMap φ ψ ?_ ?_⟩
    · ext n
      simp [φ, ψ, Submodule.mapQ_apply]
    · ext m
      simp [φ, ψ, Submodule.mapQ_apply]
