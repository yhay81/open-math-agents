import OMAStatements.S_mo_129947
import Mathlib

open OMA.S_mo_129947

theorem OMA.solution : type_of% @OMA.S_mo_129947.main := by
  intro N
  refine ⟨?_, MonoidHom.normal_ker _⟩
  ext A
  simp only [SetLike.mem_coe, MonoidHom.mem_ker, Gamma, Set.mem_ofPred_eq]
  rw [Matrix.SpecialLinearGroup.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, eq_comm]
  simp [Matrix.one_apply]
