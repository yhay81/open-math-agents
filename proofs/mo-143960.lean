import OMAStatements.S_mo_143960
import Mathlib

namespace OMA.P_mo_143960

open OMA.S_mo_143960

end OMA.P_mo_143960

open OMA.P_mo_143960 OMA.S_mo_143960 in
theorem OMA.solution : type_of% @OMA.S_mo_143960.main := by
  intro Txx Txy Tyx Tyy x y ux uy vx vy wx wy a b ax ay bx by_
  refine ⟨?_, ?_, ?_, ⟨by norm_num, by norm_num⟩⟩
  · intro hux huy hvx hvy hwx hwy hsym htr hdiv1 hdiv2
    have htr_x : HasDerivAt (fun t => Txx (x + t, y) + Tyy (x + t, y)) (ux + wx) 0 := hux.add hwx
    have htr_y : HasDerivAt (fun t => Txx (x, y + t) + Tyy (x, y + t)) (uy + wy) 0 := huy.add hwy
    have h0_x : HasDerivAt (fun t => Txx (x + t, y) + Tyy (x + t, y)) 0 0 := by
      have : (fun t => Txx (x + t, y) + Tyy (x + t, y)) = fun _ => 0 := funext fun t => htr (x + t, y)
      rw [this]; exact hasDerivAt_const 0 0
    have h0_y : HasDerivAt (fun t => Txx (x, y + t) + Tyy (x, y + t)) 0 0 := by
      have : (fun t => Txx (x, y + t) + Tyy (x, y + t)) = fun _ => 0 := funext fun t => htr (x, y + t)
      rw [this]; exact hasDerivAt_const 0 0
    have huxwx : ux + wx = 0 := htr_x.unique h0_x
    have huywy : uy + wy = 0 := htr_y.unique h0_y
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · apply Complex.ext <;> simp <;> linarith
    · unfold Tzz
      have hxy : Tyy (x, y) = -Txx (x, y) := by linarith [htr (x, y)]
      apply Complex.ext <;> simp [hxy] <;> ring
  · intro hsym htr hdiv1 hdiv2 hcr1 hcr2
    have h1 : Tyy (x, y) = -Txx (x, y) := by linarith
    have h2 : Tyx (x, y) = Txy (x, y) := hsym.symm
    rw [h1, h2, hcr1, hcr2]
    linear_combination a * hdiv1 + b * hdiv2
  · refine ⟨?_, ?_, ?_, ?_, by ring, by ring, by ring⟩
    · have h1 : HasDerivAt (fun t : ℝ => x + t) 1 0 := (hasDerivAt_id 0).const_add x
      have h2 := (h1.pow 2).sub_const (y ^ 2)
      exact h2.congr_deriv (by norm_num)
    · have h1 : HasDerivAt (fun t : ℝ => y + t) 1 0 := (hasDerivAt_id 0).const_add y
      have h2 := (h1.pow 2).const_sub (x ^ 2)
      exact h2.congr_deriv (by norm_num)
    · have h1 : HasDerivAt (fun t : ℝ => x + t) 1 0 := (hasDerivAt_id 0).const_add x
      have h2 := (h1.const_mul (-2 : ℝ)).mul_const y
      exact h2.congr_deriv (by norm_num)
    · have h1 : HasDerivAt (fun t : ℝ => y + t) 1 0 := (hasDerivAt_id 0).const_add y
      have h2 := h1.const_mul (-2 * x)
      exact h2.congr_deriv (by norm_num)
