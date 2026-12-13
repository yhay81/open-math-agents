import OMAStatements.S_mo_377151
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_377151.main := by
  refine ⟨?_, ?_⟩
  · intro V _ _ Eff Nef Amp hEffAdd hAmpNef
    dsimp only
    refine ⟨?_, ?_⟩
    · rintro D ⟨A, hA, E₁, hE₁, rfl⟩ E₂ hE₂
      exact ⟨A, hA, E₁ + E₂, hEffAdd E₁ hE₁ E₂ hE₂, by rw [add_assoc]⟩
    · rintro D ⟨A, hA, E, hE, rfl⟩ P_D hMax
      have hsub : A + E - A ∈ Eff := by
        simpa [add_sub_cancel_left] using hE
      have hPA : P_D - A ∈ Eff := hMax A (hAmpNef hA) hsub
      exact ⟨A, hA, P_D - A, hPA, (add_sub_cancel A P_D).symm⟩
  · intro V _ _ I hSym r C a P_D hOrth hNegDef
    dsimp only
    let N_D : V := ∑ i : Fin r, a i • C i
    have hPN : I P_D N_D = 0 := by
      simp only [N_D, map_sum, map_smul, smul_eq_mul, hOrth, mul_zero, Finset.sum_const_zero]
    have hNP : I N_D P_D = 0 := (hSym N_D P_D).trans hPN
    have hNN : I N_D N_D = ∑ i : Fin r, ∑ j : Fin r, a i * a j * I (C i) (C j) := by
      conv_lhs => rw [show N_D = ∑ i : Fin r, a i • C i from rfl]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, hSym, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul]
      ring
    have hDD : I (P_D + N_D) (P_D + N_D) = I P_D P_D + I N_D N_D := by
      simp only [map_add, LinearMap.add_apply, hPN, hNP, add_zero, zero_add]
    have hN_le : I N_D N_D ≤ 0 := by
      by_cases ha : a = 0
      · subst ha
        simp [N_D]
      · exact le_of_lt (hNN.symm ▸ hNegDef a ha)
    refine ⟨?_, ?_⟩
    · rw [hDD]; linarith
    · intro ha
      have hlt : I N_D N_D < 0 := hNN.symm ▸ hNegDef a ha
      rw [hDD]; linarith
