import OMAStatements.S_mo_321002
import Mathlib.RingTheory.Norm.Transitivity

open OMA.S_mo_321002

theorem OMA.solution : type_of% @OMA.S_mo_321002.main := by
  intro K E L _ _ _ _ _ _ _ _ _
  have : FiniteDimensional K L := Module.Finite.trans E L
  constructor
  · let NL : Subgroup Kˣ :=
      { carrier := {k : Kˣ | ∃ x : Lˣ, Algebra.norm K (x : L) = (k : K)}
        one_mem' := ⟨1, by simp⟩
        mul_mem' := by
          rintro a b ⟨x, hx⟩ ⟨y, hy⟩
          exact ⟨x * y, by simp [map_mul, hx, hy]⟩
        inv_mem' := by
          rintro a ⟨x, hx⟩
          refine ⟨x⁻¹, ?_⟩
          have h1 : Algebra.norm K ((x⁻¹ : Lˣ) : L) * (a : K) = 1 := by
            rw [← hx, ← map_mul]
            simp
          have ha : (a : K) ≠ 0 := a.ne_zero
          have h2 : ((a⁻¹ : Kˣ) : K) * (a : K) = 1 := by simp
          exact mul_right_cancel₀ ha (h1.trans h2.symm) }
    exact ⟨NL, fun _ => Iff.rfl⟩
  · intro x
    have hne : Algebra.norm E (x : L) ≠ 0 :=
      (Algebra.norm_eq_zero_iff (R := E) (S := L)).not.mpr x.ne_zero
    refine ⟨Units.mk0 (Algebra.norm E (x : L)) hne, ?_⟩
    exact Algebra.norm_norm (R := K) (S := E)
