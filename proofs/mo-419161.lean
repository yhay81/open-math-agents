import OMAStatements.S_mo_419161
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Algebra.Group.Center

theorem OMA.solution : type_of% @OMA.S_mo_419161.main := by
  intro k G V _ _ _ _ _ _ _ _ _ hirr z hz
  let f : Module.End k V :=
    { toFun := fun v => z • v
      map_add' := smul_add z
      map_smul' := fun r v => (smul_comm r z v).symm }
  obtain ⟨c, hc⟩ := f.exists_eigenvalue
  have hne : f.eigenspace c ≠ ⊥ := hc
  have hinv : ∀ (g : G) (w : f.eigenspace c), g • (w : V) ∈ f.eigenspace c := by
    intro g w
    rw [Module.End.mem_eigenspace_iff]
    have hw : z • (w : V) = c • (w : V) := Module.End.mem_eigenspace_iff.mp w.2
    have hcomm : g * z = z * g := ((Set.mem_center_iff.mp hz).comm g).symm
    change z • (g • (w : V)) = c • (g • (w : V))
    rw [← mul_smul, ← hcomm, mul_smul, hw, ← smul_comm]
  have htop : f.eigenspace c = ⊤ := (hirr (f.eigenspace c) hinv).resolve_left hne
  have hact : ∀ v : V, z • v = c • v := by
    intro v
    have hv : v ∈ f.eigenspace c := by rw [htop]; trivial
    exact Module.End.mem_eigenspace_iff.mp hv
  have hc0 : c ≠ 0 := by
    intro h0
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    apply hv
    have hzv : z • v = 0 := by rw [hact v, h0, zero_smul]
    calc v = z⁻¹ • (z • v) := (inv_smul_smul z v).symm
      _ = z⁻¹ • 0 := by rw [hzv]
      _ = 0 := smul_zero z⁻¹
  refine ⟨c, hc0, hact, fun v => ?_⟩
  rw [hact v]
  exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
