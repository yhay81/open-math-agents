import OMAStatements.S_mo_162803
import Mathlib

namespace OMA.P_mo_162803

open OMA.S_mo_162803

end OMA.P_mo_162803

open OMA.P_mo_162803 OMA.S_mo_162803 in
theorem OMA.solution : type_of% @OMA.S_mo_162803.main := by
  intro p s t u w q
  refine ⟨by norm_num [sigmaK, Finset.sum_filter, Finset.sum_range_succ],
    by norm_num [sigmaK, Finset.sum_filter, Finset.sum_range_succ], ?_, ?_, by decide, ?_, ?_, ?_⟩
  · refine ⟨-3661632 + 516865536 * q + 15991962624 * q ^ 2 + 126572544000 * q ^ 3 + 292626432000 * q ^ 4 + 303464448000 * q ^ 5, ?_⟩
    ring
  · intro hw
    unfold modFormDim
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a _ ⟨hle, hmod⟩
    rcases hw with ⟨m, hm⟩
    omega
  · constructor
    · unfold ampP; ring
    · unfold ampP; ring
  · unfold ampP
    have h1 : 1 - (1 - s) = s := by ring
    have h2 : 1 - (1 - t) = t := by ring
    have h3 : 1 - (1 - u) = u := by ring
    rw [h1, h2, h3, inv_div]
  · intro _ _ _ _ _ _ _
    unfold ampP zetaP
    have h1 : -(1 - s) = s - 1 := by ring
    have h2 : -(1 - t) = t - 1 := by ring
    have h3 : -(1 - u) = u - 1 := by ring
    rw [h1, h2, h3]
    rw [← mul_inv, ← mul_inv, ← mul_inv, ← mul_inv, inv_div_inv]
