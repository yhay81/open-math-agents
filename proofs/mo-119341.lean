import OMAStatements.S_mo_119341
import Mathlib.RingTheory.Kaehler.Basic

open OMA.S_mo_119341

theorem OMA.solution : type_of% @OMA.S_mo_119341.main := by
  intro k R M _ _ _ _ _ _ _
  constructor
  · refine ⟨{
      toFun := fun f =>
        { toLinearMap := f.1
          map_one_eq_zero' := by
            have h := congrArg (fun L : R →ₗ[k] R →ₗ[k] M => L 1 1) f.2
            change f.1 (1 * 1) - (1 : R) • f.1 1 - (1 : R) • f.1 1 = 0 at h
            rw [mul_one, one_smul, sub_self, zero_sub, neg_eq_zero] at h
            exact h
          leibniz' := fun a b => by
            have h := congrArg (fun L : R →ₗ[k] R →ₗ[k] M => L a b) f.2
            change f.1 (a * b) - a • f.1 b - b • f.1 a = 0 at h
            rw [sub_sub, sub_eq_zero] at h
            rw [h, add_comm] }
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun D => ⟨D.toLinearMap, by
        rw [LinearMap.mem_ker]
        ext r₁ r₂
        change D (r₁ * r₂) - r₁ • D r₂ - r₂ • D r₁ = 0
        rw [D.leibniz, add_comm (r₁ • D r₂)]
        abel⟩
      left_inv := fun f => Subtype.ext rfl
      right_inv := fun D => rfl }⟩
  · exact ⟨(KaehlerDifferential.linearMapEquivDerivation (R := k) (S := R) (M := M)).symm⟩
