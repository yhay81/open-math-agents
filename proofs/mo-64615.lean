import OMAStatements.S_mo_64615
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Analysis.Complex.Circle

private noncomputable def dualAut {K : Type} [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] (e : K ≃* K) (he : Continuous e) (he' : Continuous e.symm) :
    MulAut (ContinuousMonoidHom K Circle) :=
  let fwd : ContinuousMonoidHom K K := ⟨e.toMonoidHom, he⟩
  let bwd : ContinuousMonoidHom K K := ⟨e.symm.toMonoidHom, he'⟩
  { toFun := fun χ => χ.comp fwd
    invFun := fun χ => χ.comp bwd
    left_inv := fun χ => ContinuousMonoidHom.ext fun k => by
      show χ (e (e.symm k)) = χ k
      rw [e.apply_symm_apply]
    right_inv := fun χ => ContinuousMonoidHom.ext fun k => by
      show χ (e.symm (e k)) = χ k
      rw [e.symm_apply_apply]
    map_mul' := fun χ₁ χ₂ => ContinuousMonoidHom.ext fun k => rfl }

theorem OMA.solution : type_of% @OMA.S_mo_64615.main := by
  intro K _ _ _ α β F hα hα' hβ hβ' hF hF'
  let αd := dualAut α hα hα'
  let βd := dualAut β hβ hβ'
  let Fd := dualAut F hF hF'
  refine ⟨αd, βd, Fd, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  intro hconj χ
  exact ContinuousMonoidHom.ext fun k => by
    show χ (α k) = χ (F (β (F.symm k)))
    rw [hconj k]
