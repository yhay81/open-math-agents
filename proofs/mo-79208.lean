import OMAStatements.S_mo_79208
import Mathlib

namespace OMA.P_mo_79208

open OMA.S_mo_79208

end OMA.P_mo_79208

open OMA.P_mo_79208 OMA.S_mo_79208 in
theorem OMA.solution : type_of% @OMA.S_mo_79208.main := by
  intro K _ H W _ _ _ _ _ _ r c a k m d q X R _ _ S B Bplus
  refine ⟨Submodule.finrank_le _,
    fun hc => div_le_div_of_nonneg_right (by exact_mod_cast Submodule.finrank_le (LinearMap.range r)) (le_of_lt hc),
    fun hr => by rw [hr, LinearMap.range_zero, finrank_bot],
    ?_,
    ?_,
    fun h => Set.subset_iInter h,
    fun hB j => by rw [hB]; exact Set.iInter_subset B j⟩
  · intro hk hm
    have hkp : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hmp : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hfp : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
    push_cast
    rw [mul_pow]
    field_simp [hkp, hmp, hfp]
  · intro hq hpow x hx s hs
    have h0 : (s x) ^ q = 0 := hx (fun y => s y ^ q) (hpow s hs)
    exact IsNilpotent.eq_zero ⟨q, h0⟩
