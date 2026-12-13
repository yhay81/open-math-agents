import OMAStatements.S_mo_486070
import Mathlib.Algebra.Field.Rat
import Mathlib.GroupTheory.OrderOfElement

theorem OMA.solution : type_of% @OMA.S_mo_486070.main := by
  intro H hN
  rw [eq_top_iff]
  intro q _
  have hmem : H.index • (q / (H.index : ℚ)) ∈ H :=
    AddSubgroup.nsmul_index_mem H (q / (H.index : ℚ))
  have hne : (H.index : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have heq : H.index • (q / (H.index : ℚ)) = q := by
    rw [nsmul_eq_mul, mul_div_cancel₀ q hne]
  rwa [heq] at hmem
