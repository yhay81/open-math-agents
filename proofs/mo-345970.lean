import OMAStatements.S_mo_345970
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_345970.main := by
  open OMA.S_mo_345970 in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rcases k with _ | _ | _ | k <;>
      simp [Finset.sum_range_succ, bernoulliHalf, binomPMF] <;> norm_num
  · intro k
    rcases k with _ | _ | k <;>
      simp [Finset.sum_range_succ, bernoulliHalf, binomPMF] <;> norm_num
  · rw [tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ, bernoulliHalf]; norm_num
    · intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      simp [bernoulliHalf, show k ≠ 0 by omega, show k ≠ 1 by omega]
  · intro k
    simp only [bernoulliHalf]
    split_ifs <;> norm_num
  · simp [bernoulliHalf]
  · funext k
    rcases k with _ | _ | k <;> simp [binomPMF, bernoulliHalf] <;> norm_num
