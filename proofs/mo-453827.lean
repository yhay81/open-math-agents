import OMAStatements.S_mo_453827
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_453827.main := by
  intro x hx
  have h1mx2 : 0 < 1 - x ^ 2 := by
    have hlt : x ^ 2 < 1 := by nlinarith [abs_lt.mp hx]
    linarith
  have hne : 1 - x ^ 2 ≠ 0 := ne_of_gt h1mx2
  have hg : HasDerivAt (fun y : ℝ => Real.exp (-1 / (1 - y ^ 2)))
      ((-2 * x) / (1 - x ^ 2) ^ 2 * Real.exp (-1 / (1 - x ^ 2))) x := by
    have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    have hden : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x)) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub hpow
    have harg : HasDerivAt (fun y : ℝ => -1 / (1 - y ^ 2))
        ((0 * (1 - x ^ 2) - (-1) * (-(2 * x))) / (1 - x ^ 2) ^ 2) x :=
      (hasDerivAt_const x (-1 : ℝ)).fun_div hden hne
    have hexp := harg.exp
    convert hexp using 1
    field_simp [hne]
    ring
  have heq : OMA.S_mo_453827.mollifier =ᶠ[nhds x] (fun y : ℝ => Real.exp (-1 / (1 - y ^ 2))) := by
    have hmem : {y : ℝ | |y| < 1} ∈ nhds x :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds hx
    filter_upwards [hmem] with y hy
    simp [OMA.S_mo_453827.mollifier, hy]
  have hmx : OMA.S_mo_453827.mollifier x = Real.exp (-1 / (1 - x ^ 2)) := by
    simp [OMA.S_mo_453827.mollifier, hx]
  rw [hmx]
  exact hg.congr_of_eventuallyEq heq
