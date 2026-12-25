import OMAStatements.S_mo_368491
import Mathlib

namespace OMA.P_mo_368491

open OMA.S_mo_368491

lemma sph_rate (m : ℕ) (hm : 1 ≤ m) (R₀ s : ℝ) (hs : s < R₀ ^ 2 / (2 * (m : ℝ))) :
    ((m : ℝ) / sphR m R₀ s ^ 2) * (R₀ ^ 2 / (2 * (m : ℝ)) - s) = 1 / 2 := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hpos : 0 < R₀ ^ 2 - 2 * (m : ℝ) * s := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))).mp hs
    linarith
  unfold sphR
  rw [Real.sq_sqrt (le_of_lt hpos)]
  calc ((m : ℝ) / (R₀ ^ 2 - 2 * (m : ℝ) * s)) * (R₀ ^ 2 / (2 * (m : ℝ)) - s)
      = ((m : ℝ) / (R₀ ^ 2 - 2 * (m : ℝ) * s)) * ((R₀ ^ 2 - 2 * (m : ℝ) * s) / (2 * (m : ℝ))) := by
        congr 1; field_simp [ne_of_gt hm0]
    _ = ((m : ℝ) / (2 * (m : ℝ))) * ((R₀ ^ 2 - 2 * (m : ℝ) * s) / (R₀ ^ 2 - 2 * (m : ℝ) * s)) := by ring
    _ = 1 / 2 := by
        rw [div_self (ne_of_gt hpos), mul_one]
        field_simp [ne_of_gt hm0]

end OMA.P_mo_368491

open OMA.P_mo_368491 OMA.S_mo_368491 in
theorem OMA.solution : type_of% @OMA.S_mo_368491.main := by
  intro n k R₀ T C A2 lam t
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hn hR₀
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    refine ⟨by positivity,
      by simp [sphR, Real.sqrt_sq (le_of_lt hR₀)],
      by unfold sphR; rw [show R₀ ^ 2 - 2 * (n : ℝ) * (R₀ ^ 2 / (2 * (n : ℝ))) = 0 by field_simp [ne_of_gt hn0]; ring, Real.sqrt_zero],
      ?_,
      fun s hs => le_of_eq (sph_rate n hn R₀ s hs)⟩
    intro s hs
    have hpos : 0 < R₀ ^ 2 - 2 * (n : ℝ) * s := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))).mp hs
      linarith
    refine ⟨?_, sph_rate n hn R₀ s hs⟩
    have hlin : HasDerivAt (fun r : ℝ => R₀ ^ 2 - 2 * (n : ℝ) * r) (-(2 * (n : ℝ))) s := by
      have h0 := (hasDerivAt_const s (R₀ ^ 2)).sub ((hasDerivAt_id s).const_mul (2 * (n : ℝ)))
      refine h0.congr_deriv ?_; ring
    have hsq := hlin.sqrt (ne_of_gt hpos)
    refine hsq.congr_deriv ?_
    unfold sphR
    have hsr : Real.sqrt (R₀ ^ 2 - 2 * (n : ℝ) * s) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    field_simp [hsr]
  · intro hk hR₀ s hs
    exact le_of_eq (sph_rate k hk R₀ s hs)
  · intro hI
    set δ : ℝ := 1 / (max C 0 + 1)
    have hδ : 0 < δ := by positivity
    have h := hI (T - δ) (by linarith)
    dsimp only at h
    have heq : T - (T - δ) = δ := by ring
    rw [heq] at h
    have hsimp : (δ ^ 2)⁻¹ * δ = δ⁻¹ := by field_simp [ne_of_gt hδ]
    rw [hsimp] at h
    have hinv : δ⁻¹ = max C 0 + 1 := by simp [δ]
    rw [hinv] at h
    linarith [le_max_left C 0]
  · intro hlam
    have hne : lam ^ 2 ≠ 0 := by positivity
    field_simp [hne]
