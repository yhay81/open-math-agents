import OMAStatements.S_mo_281671
import Mathlib

namespace OMA.P_mo_281671

open OMA.S_mo_281671

end OMA.P_mo_281671

open OMA.P_mo_281671 OMA.S_mo_281671 in
theorem OMA.solution : type_of% @OMA.S_mo_281671.main := by
  intro chi g k chiZ totK k0 area R1 R2
  refine ⟨?_, fun h => by omega, fun hk h => by omega, ?_,
    ⟨by unfold isGLSurgery; omega, by unfold isGLSurgery; omega, by unfold isGLSurgery; omega, by unfold isGLSurgery; omega⟩,
    fun j => by unfold isGLSurgery; omega,
    fun h1 h2 => by linarith⟩
  · intro heq hpos
    have hpi : 0 < 2 * Real.pi := by positivity
    have hchi_pos : (0 : ℝ) < (chiZ : ℝ) := by nlinarith
    have hchi_gt : (0 : ℤ) < chiZ := by exact_mod_cast hchi_pos
    omega
  · intro hk0 _ hle
    exact (le_div_iff₀ hk0).mpr (by linarith)
