import OMAStatements.S_mo_333515
import Mathlib

open OMA.S_mo_333515 in
theorem OMA.solution : type_of% @OMA.S_mo_333515.main := by
  intro R _ _ φ x
  have hstep : ∀ y : R, Irreducible y → Irreducible (φ y) := fun y hy => by
    refine ⟨?_, ?_⟩
    · intro hu
      exact hy.not_isUnit (by simpa using hu.map φ.symm.toMonoidHom)
    · intro a b hab
      have hpre : y = φ.symm a * φ.symm b := by
        apply φ.injective
        simp [hab]
      rcases hy.isUnit_or_isUnit hpre with ha | hb
      · left; simpa using ha.map φ.toMonoidHom
      · right; simpa using hb.map φ.toMonoidHom
  constructor
  · intro hx n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih
  · intro h
    simpa using h 0
