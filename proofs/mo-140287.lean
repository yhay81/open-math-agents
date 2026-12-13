import OMAStatements.S_mo_140287
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

private lemma nonneg_of_strictConvex {h : ℝ → ℝ}
    (hconv : StrictConvexOn ℝ Set.univ h)
    (hd : HasDerivAt h 0 0) (h0 : h 0 = 0) {x : ℝ} (hx : x ≠ 0) :
    0 ≤ h x := by
  have hcomp : HasDerivAt (fun t : ℝ => h (t * x)) 0 0 := by
    have hmul : HasDerivAt (fun t : ℝ => t * x) (1 * x) (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).mul_const x
    have hd0 : HasDerivAt h 0 (0 * x) := by rwa [zero_mul]
    have h1 : HasDerivAt (fun t : ℝ => h (t * x)) (0 * (1 * x)) 0 :=
      hd0.comp (0 : ℝ) hmul
    simpa using h1
  have htend := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).mono_left
    (nhdsWithin_mono (0 : ℝ) (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) =>
      Set.mem_compl_singleton_iff.mpr (ne_of_gt ht)))
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      t⁻¹ • (h ((0 + t) * x) - h (0 * x)) ≤ h x := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have hlt := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ x) hx.symm
      (by linarith [ht.2] : (0 : ℝ) < 1 - t) ht.1 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_mul, zero_add, h0, sub_zero] at hlt ⊢
    have hle : h (t * x) ≤ t * h x := le_of_lt hlt
    have hinv : t⁻¹ * h (t * x) ≤ t⁻¹ * (t * h x) :=
      mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt ht.1))
    rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt ht.1), one_mul] at hinv
  exact le_of_tendsto htend hev

theorem OMA.solution : type_of% @OMA.S_mo_140287.main := by
  intro h hconv hd h0 x hx
  have hhalf_ne : x / 2 ≠ 0 := by
    intro hdiv
    exact hx (by linarith)
  have hhalf_nonneg : 0 ≤ h (x / 2) := nonneg_of_strictConvex hconv hd h0 hhalf_ne
  have hlt := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ x) hx.symm
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add, h0] at hlt
  have heq : (1 / 2 : ℝ) * x = x / 2 := by ring
  rw [heq] at hlt
  linarith
