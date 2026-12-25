import OMAStatements.S_mo_435745
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_435745.main := by
  constructor
  · intro π K _ _ r ρ g
    dsimp only
    constructor
    · intro γ
      have hval : (g * ρ γ * g⁻¹).val = g.val * (ρ γ).val * g.inv := rfl
      have hinv : g.val * g.inv = 1 := g.val_inv
      constructor
      · change (g.val * (ρ γ).val * g.inv).det = (ρ γ).val.det
        rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hinv,
          Matrix.det_one, one_mul]
      · change (g.val * (ρ γ).val * g.inv).trace = (ρ γ).val.trace
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, g.inv_val, one_mul]
    · let e : MonoidHom.range ρ ≃ MonoidHom.range ((MulAut.conj g).toMonoidHom.comp ρ) :=
        { toFun := fun x ↦ ⟨MulAut.conj g x.1, by
            obtain ⟨γ, hγ⟩ := x.2
            exact ⟨γ, by simp [hγ]⟩⟩
          invFun := fun y ↦ ⟨(MulAut.conj g).symm y.1, by
            obtain ⟨γ, hγ⟩ := y.2
            refine ⟨γ, ?_⟩
            have h1 : MulAut.conj g (ρ γ) = y.1 := hγ
            exact ((MulAut.conj g).symm_apply_eq.mpr h1.symm).symm⟩
          left_inv := fun x ↦ Subtype.ext ((MulAut.conj g).symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext ((MulAut.conj g).apply_symm_apply y.1) }
      exact Nat.card_congr e.symm
  · intro G _ _ _ H
    exact ⟨H.le_topologicalClosure, H.isClosed_topologicalClosure, fun K hK hHK ↦
      closure_minimal hHK hK⟩
