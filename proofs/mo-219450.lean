import OMAStatements.S_mo_219450
import Mathlib.Tactic.Ring

namespace OMA_Helpers

open OMA.S_mo_219450

lemma transpose_involutive (R : Type) [CommRing R] (F : Type) [AddCommGroup F] [Module R F]
    (u : F →ₗ[R] (F →ₗ[R] R)) :
    transposeMap R F (transposeMap R F u) = u := by
  ext x y
  rfl

lemma sym_part_mem (R : Type) [CommRing R] [Invertible (2 : R)]
    (F : Type) [AddCommGroup F] [Module R F] (u : F →ₗ[R] (F →ₗ[R] R)) :
    ⅟(2 : R) • (u + transposeMap R F u) ∈ symSubmodule R F := by
  change transposeMap R F (⅟(2 : R) • (u + transposeMap R F u)) =
    ⅟(2 : R) • (u + transposeMap R F u)
  ext x y
  simp [transposeMap, add_comm]

lemma skew_part_mem (R : Type) [CommRing R] [Invertible (2 : R)]
    (F : Type) [AddCommGroup F] [Module R F] (u : F →ₗ[R] (F →ₗ[R] R)) :
    ⅟(2 : R) • (u - transposeMap R F u) ∈ skewSubmodule R F := by
  change transposeMap R F (⅟(2 : R) • (u - transposeMap R F u)) =
    -(⅟(2 : R) • (u - transposeMap R F u))
  ext x y
  simp [transposeMap]
  ring

lemma decomp_eq (R : Type) [CommRing R] [Invertible (2 : R)]
    (F : Type) [AddCommGroup F] [Module R F] (u : F →ₗ[R] (F →ₗ[R] R)) :
    ⅟(2 : R) • (u + transposeMap R F u) + ⅟(2 : R) • (u - transposeMap R F u) = u := by
  ext x y
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
  calc ⅟(2 : R) * (u x y + transposeMap R F u x y) +
        ⅟(2 : R) * (u x y - transposeMap R F u x y)
      = (⅟(2 : R) * (2 : R)) * u x y := by ring
    _ = 1 * u x y := by rw [invOf_mul_self]
    _ = u x y := one_mul _

end OMA_Helpers

open OMA_Helpers OMA.S_mo_219450 in
theorem OMA.solution : type_of% @OMA.S_mo_219450.main := by
  intro R _ _ F _ _
  refine ⟨?_, ?_, ?_⟩
  · ext u x y
    rfl
  · constructor
    · rw [Submodule.disjoint_def]
      intro u hu_sym hu_skew
      have h1 : transposeMap R F u = u := hu_sym
      have h2 : transposeMap R F u = -u := hu_skew
      ext x y
      have hxy : u x y = -(u x y) := by
        have := congrFun (congrArg (fun f => fun a b => f a b) (h1.symm.trans h2)) x
        exact congrFun this y
      have h2u : (2 : R) * u x y = 0 := by
        calc (2 : R) * u x y = u x y + u x y := by ring
          _ = u x y + -(u x y) := by rw [← hxy]
          _ = 0 := add_neg_cancel _
      calc u x y = 1 * u x y := (one_mul _).symm
        _ = (⅟(2 : R) * (2 : R)) * u x y := by rw [invOf_mul_self]
        _ = ⅟(2 : R) * ((2 : R) * u x y) := by ring
        _ = ⅟(2 : R) * 0 := by rw [h2u]
        _ = 0 := mul_zero _
    · rw [codisjoint_iff, eq_top_iff]
      intro u _
      rw [← decomp_eq R F u]
      exact Submodule.add_mem_sup (sym_part_mem R F u) (skew_part_mem R F u)
  · intro u
    exact ⟨sym_part_mem R F u, skew_part_mem R F u, decomp_eq R F u⟩
