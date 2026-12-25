import OMAStatements.S_mo_456356
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_456356.main := by
  intro k _ V _ _ _ ω halt hnd W
  have hskew : ∀ u v : V, ω u v = -ω v u := by
    intro u v
    have h0 : ω (u + v) (u + v) = 0 := halt (u + v)
    simp only [map_add, LinearMap.add_apply, halt u, halt v, zero_add, add_zero] at h0
    exact eq_neg_of_add_eq_zero_right h0
  let Φ : V →ₗ[k] Module.Dual k V := ω.flip
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    apply hnd v
    intro w
    exact congrFun (congrArg DFunLike.coe hv) w
  have hΦ_bij : Function.Bijective Φ := by
    have hfr : Module.finrank k V = Module.finrank k (Module.Dual k V) :=
      (Subspace.dual_finrank_eq).symm
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hΦ_inj |> fun hsurj ↦ ⟨hΦ_inj, hsurj⟩
  let res : V →ₗ[k] Module.Dual k W := W.subtype.dualMap.comp Φ
  have hker : LinearMap.ker res = OMA.S_mo_456356.sympOrth ω W := by
    ext v
    simp only [LinearMap.mem_ker, res, LinearMap.comp_apply, Φ]
    constructor
    · intro h w hw
      have := congrArg (fun f : Module.Dual k W ↦ f ⟨w, hw⟩) h
      simpa using this
    · intro h
      ext ⟨w, hw⟩
      exact h w hw
  have hres_surj : Function.Surjective res := by
    have hsub_surj : Function.Surjective (W.subtype.dualMap) :=
      LinearMap.dualMap_surjective_of_injective W.subtype_injective
    exact hsub_surj.comp hΦ_bij.2
  have hrank : Module.finrank k W + Module.finrank k (OMA.S_mo_456356.sympOrth ω W) = Module.finrank k V := by
    have hrn := LinearMap.finrank_range_add_finrank_ker res
    rw [LinearMap.range_eq_top.mpr hres_surj, finrank_top, Subspace.dual_finrank_eq, hker] at hrn
    exact hrn
  refine ⟨hrank, ?_, ?_, ?_⟩
  · intro hiso
    have hle : Module.finrank k W ≤ Module.finrank k (OMA.S_mo_456356.sympOrth ω W) :=
      Submodule.finrank_mono hiso
    omega
  · intro hiso
    constructor
    · intro heq
      rw [← heq] at hrank
      omega
    · intro hge
      apply Submodule.eq_of_le_of_finrank_eq hiso
      have hle : Module.finrank k W ≤ Module.finrank k (OMA.S_mo_456356.sympOrth ω W) :=
        Submodule.finrank_mono hiso
      omega
  · intro hlag
    rw [← hlag] at hrank
    exact ⟨Module.finrank k W, by omega⟩
