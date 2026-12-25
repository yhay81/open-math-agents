import OMAStatements.S_mo_300184
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_300184.main := by
  intro K V W _ _ _ _ _ _ _ B hL hR
  have hB_inj : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact hL v fun w ↦ by rw [hv]; rfl
  have hflip_inj : Function.Injective B.flip := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    exact hR w fun v ↦ by rw [← LinearMap.flip_apply, hw]; rfl
  have hle1 : Module.finrank K V ≤ Module.finrank K (Module.Dual K W) :=
    LinearMap.finrank_le_finrank_of_injective hB_inj
  have hle2 : Module.finrank K W ≤ Module.finrank K (Module.Dual K V) :=
    LinearMap.finrank_le_finrank_of_injective hflip_inj
  have hdW : Module.finrank K (Module.Dual K W) = Module.finrank K W :=
    Subspace.dual_finrank_eq
  have hdV : Module.finrank K (Module.Dual K V) = Module.finrank K V :=
    Subspace.dual_finrank_eq
  have hdim_eq : Module.finrank K V = Module.finrank K W := by omega
  have hsurj : Function.Surjective B := by
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq
      ((LinearMap.finrank_range_of_inj hB_inj).trans (hdim_eq.trans hdW.symm))
  refine ⟨⟨LinearEquiv.ofBijective B ⟨hB_inj, hsurj⟩⟩, hdim_eq, ?_⟩
  constructor
  · intro hV
    have h0 : Module.finrank K W = 0 := by rw [← hdim_eq]; exact Module.finrank_zero_of_subsingleton
    exact (Module.finrank_zero_iff (R := K) (M := W)).mp h0
  · intro hW
    have h0 : Module.finrank K V = 0 := by rw [hdim_eq]; exact Module.finrank_zero_of_subsingleton
    exact (Module.finrank_zero_iff (R := K) (M := V)).mp h0
