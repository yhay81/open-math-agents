import OMAStatements.S_mo_269464
import Mathlib.Tactic.Ring

open CategoryTheory OMA.S_mo_269464
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_269464.main := by
  refine ⟨?_, ?_⟩
  · intro C D _ _ e
    refine ⟨⟨e.toAdjunction⟩, ?_⟩
    intro R ⟨adjR⟩
    let isoR : R ≅ e.inverse := adjR.rightAdjointUniq e.toAdjunction
    refine ⟨⟨isoR⟩, ?_, ?_⟩
    · exact ⟨(Functor.isoWhiskerLeft e.functor isoR).trans e.unitIso.symm⟩
    · exact ⟨(Functor.isoWhiskerRight isoR e.functor).trans e.counitIso⟩
  · intro K X Y _ _ _ E f g
    simp only [pairing, integralTransform, LinearMap.coe_mk, AddHom.coe_mk,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
