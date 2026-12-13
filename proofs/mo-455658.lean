import OMAStatements.S_mo_455658
import Mathlib.RingTheory.Localization.BaseChange

open OMA.S_mo_455658
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_455658.main := by
  intro R K M N _ _ _ _ _ _ _ _ _ _ f hfinj
  have hker : ∀ m : M, f m = 0 → m = 0 := by
    intro m hm
    have hbase : LinearMap.baseChange K f ((1 : K) ⊗ₜ[R] m) = LinearMap.baseChange K f 0 := by
      rw [LinearMap.baseChange_tmul, hm, TensorProduct.tmul_zero, map_zero]
    have htmul : (1 : K) ⊗ₜ[R] m = (1 : K) ⊗ₜ[R] (0 : M) := by
      rw [TensorProduct.tmul_zero]
      exact hfinj hbase
    have hloc : IsLocalizedModule (nonZeroDivisors R) (TensorProduct.mk R K M 1) :=
      inferInstance
    obtain ⟨c, hc⟩ := (hloc.eq_iff_exists.mp htmul)
    rw [smul_zero] at hc
    exact (smul_eq_zero.mp hc).resolve_left (nonZeroDivisors.ne_zero c.2)
  have hinj : Function.Injective f := by
    intro x y hxy
    have hsub : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    exact sub_eq_zero.mp (hker (x - y) hsub)
  exact ⟨hinj, LinearMap.ker_eq_bot.mpr hinj⟩
