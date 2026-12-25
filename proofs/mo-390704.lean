import OMAStatements.S_mo_390704
import Mathlib

namespace OMA.P_mo_390704

open OMA.S_mo_390704

end OMA.P_mo_390704

open OMA.P_mo_390704 OMA.S_mo_390704 in
theorem OMA.solution : type_of% @OMA.S_mo_390704.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ⟨by norm_num, by norm_num, by norm_num⟩⟩
  · norm_num [sigmaK, Finset.sum_filter, Finset.sum_range_succ]
  · norm_num [sigmaK, Finset.sum_filter, Finset.sum_range_succ]
  · norm_num [sigmaK, Finset.sum_filter, Finset.sum_range_succ]
  · norm_num [sigmaK, Finset.sum_filter, Finset.sum_range_succ]
  · norm_num [sigmaK, Finset.sum_filter, Finset.sum_range_succ]
  · norm_num [sigmaK, Finset.sum_filter, Finset.sum_range_succ]
  · norm_num [sigmaK, Finset.sum_filter, Finset.sum_range_succ]
  · norm_num [sigmaK, Finset.sum_filter, Finset.sum_range_succ]
  · norm_num [e4Trunc, sigmaK, Finset.sum_filter, Finset.sum_range_succ]
  · norm_num [e6Trunc, sigmaK, Finset.sum_filter, Finset.sum_range_succ]
  · intro n hn
    interval_cases n <;> decide
  · intro n hn
    interval_cases n <;> decide
