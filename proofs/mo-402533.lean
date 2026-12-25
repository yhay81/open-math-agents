import OMAStatements.S_mo_402533
import Mathlib

open OMA.S_mo_402533

theorem OMA.solution : type_of% @OMA.S_mo_402533.main := by
  intro E _ _ u x₀ r α C hr
  have hrp : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  have hsub : ∀ x y : E,
      blowup E u x₀ r α x - blowup E u x₀ r α y =
        (u (x₀ + r • x) - u (x₀ + r • y)) / r ^ α := by
    intro x y; unfold blowup; ring
  have hnorm : ∀ x y : E, ‖(x₀ + r • x) - (x₀ + r • y)‖ ^ α = r ^ α * ‖x - y‖ ^ α := by
    intro x y
    have h1 : (x₀ + r • x) - (x₀ + r • y) = r • (x - y) := by rw [smul_sub]; abel
    rw [h1, norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg _)]
  constructor
  · intro h x y
    rw [hsub, abs_div, abs_of_pos hrp, div_le_iff₀ hrp]
    calc
      |u (x₀ + r • x) - u (x₀ + r • y)|
          ≤ C * ‖(x₀ + r • x) - (x₀ + r • y)‖ ^ α := h _ _
      _ = C * (r ^ α * ‖x - y‖ ^ α) := by rw [hnorm]
      _ = C * ‖x - y‖ ^ α * r ^ α := by ring
  · intro h x y
    have hxy := h (r⁻¹ • (x - x₀)) (r⁻¹ • (y - x₀))
    rw [hsub, abs_div, abs_of_pos hrp, div_le_iff₀ hrp] at hxy
    have hx : x₀ + r • (r⁻¹ • (x - x₀)) = x := by
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]; abel
    have hy : x₀ + r • (r⁻¹ • (y - x₀)) = y := by
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]; abel
    rw [hx, hy] at hxy
    have hn : ‖r⁻¹ • (x - x₀) - r⁻¹ • (y - x₀)‖ ^ α = r ^ (-α) * ‖x - y‖ ^ α := by
      have h1 : r⁻¹ • (x - x₀) - r⁻¹ • (y - x₀) = r⁻¹ • (x - y) := by
        rw [← smul_sub]; congr 1; abel
      rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        Real.mul_rpow (inv_nonneg.mpr hr.le) (norm_nonneg _), Real.inv_rpow hr.le,
        Real.rpow_neg hr.le]
    rw [hn] at hxy
    calc
      |u x - u y| ≤ C * (r ^ (-α) * ‖x - y‖ ^ α) * r ^ α := hxy
      _ = C * ‖x - y‖ ^ α * (r ^ (-α) * r ^ α) := by ring
      _ = C * ‖x - y‖ ^ α * 1 := by
        rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
      _ = C * ‖x - y‖ ^ α := by ring
