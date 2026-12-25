import OMAStatements.S_mo_352193
import Mathlib

namespace OMA.P_mo_352193

open OMA.S_mo_352193

end OMA.P_mo_352193

open OMA.P_mo_352193 OMA.S_mo_352193 in
theorem OMA.solution : type_of% @OMA.S_mo_352193.main := by
  intro f f' f'' c x t s
  refine ⟨?_, ?_, ?_⟩
  · intro hf hf'
    refine ⟨by simp [dalembert], ?_, ?_, ?_⟩
    · have hp : HasDerivAt (fun r => f (x + c * r)) (f' x * c) 0 := by
        have hlin : HasDerivAt (fun r => x + c * r) c 0 := by
          simpa using ((hasDerivAt_id 0).const_mul c).const_add x
        have h1 : HasDerivAt (fun r => f (x + c * r)) (f' (x + c * 0) * c) 0 :=
          (hf (x + c * 0)).comp 0 hlin
        simpa using h1
      have hm : HasDerivAt (fun r => f (x - c * r)) (f' x * (-c)) 0 := by
        have hlin : HasDerivAt (fun r => x - c * r) (-c) 0 := by
          simpa using ((hasDerivAt_id 0).const_mul c).const_sub x
        have h1 : HasDerivAt (fun r => f (x - c * r)) (f' (x - c * 0) * (-c)) 0 :=
          (hf (x - c * 0)).comp 0 hlin
        simpa using h1
      have hcomb := (hp.add hm).div_const 2
      refine hcomb.congr_deriv ?_; ring
    · have hp : HasDerivAt (fun r => c * f' (x + c * r)) (c * (f'' (x + c * t) * c)) t := by
        have hlin : HasDerivAt (fun r => x + c * r) c t := by
          simpa using ((hasDerivAt_id t).const_mul c).const_add x
        exact ((hf' (x + c * t)).comp t hlin).const_mul c
      have hm : HasDerivAt (fun r => c * f' (x - c * r)) (c * (f'' (x - c * t) * (-c))) t := by
        have hlin : HasDerivAt (fun r => x - c * r) (-c) t := by
          simpa using ((hasDerivAt_id t).const_mul c).const_sub x
        exact ((hf' (x - c * t)).comp t hlin).const_mul c
      refine ((hp.sub hm).div_const 2).congr_deriv ?_; ring
    · have hp : HasDerivAt (fun y => f' (y + c * t)) (f'' (x + c * t)) x := by
        have hlin : HasDerivAt (fun y => y + c * t) 1 x :=
          (hasDerivAt_id x).add_const (c * t)
        have h1 : HasDerivAt (fun y => f' (y + c * t)) (f'' (x + c * t) * 1) x :=
          (hf' (x + c * t)).comp x hlin
        simpa using h1
      have hm : HasDerivAt (fun y => f' (y - c * t)) (f'' (x - c * t)) x := by
        have hlin : HasDerivAt (fun y => y - c * t) 1 x :=
          (hasDerivAt_id x).sub_const (c * t)
        have h1 : HasDerivAt (fun y => f' (y - c * t)) (f'' (x - c * t) * 1) x :=
          (hf' (x - c * t)).comp x hlin
        simpa using h1
      exact (hp.add hm).div_const 2
  · intro ht
    have h2pi : 0 < 2 * Real.pi * t := by positivity
    have hsq_pos : 0 < Real.sqrt (2 * Real.pi * t) := Real.sqrt_pos.mpr h2pi
    have hx_deriv : HasDerivAt (fun y => heatK y t) (-(x / t) * heatK x t) x := by
      have harg : HasDerivAt (fun y : ℝ => -(y ^ 2) / (2 * t)) (-(2 * x) / (2 * t)) x := by
        have := ((hasDerivAt_pow 2 x).neg).div_const (2 * t)
        simpa using this
      have hexp := harg.exp
      have hm := hexp.const_mul (1 / Real.sqrt (2 * Real.pi * t))
      refine hm.congr_deriv ?_
      unfold heatK
      field_simp [ne_of_gt ht, ne_of_gt hsq_pos]
    refine ⟨by unfold heatK; positivity,
      by unfold heatK; simp,
      ?_, hx_deriv, ?_, by ring⟩
    · have hlin : HasDerivAt (fun r : ℝ => 2 * Real.pi * r) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      have hrt : HasDerivAt (fun r : ℝ => Real.sqrt (2 * Real.pi * r))
          ((2 * Real.pi) / (2 * Real.sqrt (2 * Real.pi * t))) t :=
        hlin.sqrt (ne_of_gt h2pi)
      have hinv : HasDerivAt (fun r : ℝ => 1 / Real.sqrt (2 * Real.pi * r))
          (-(2 * Real.pi / (2 * Real.sqrt (2 * Real.pi * t))) / (Real.sqrt (2 * Real.pi * t)) ^ 2) t :=
        (hasDerivAt_const t (1 : ℝ)).div hrt (ne_of_gt hsq_pos) |>.congr_deriv (by ring)
      have harg : HasDerivAt (fun r : ℝ => -(x ^ 2) / (2 * r)) (x ^ 2 / (2 * t ^ 2)) t := by
        have hd : HasDerivAt (fun r : ℝ => 2 * r) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
        have h := (hasDerivAt_const t (-(x ^ 2))).div hd (by positivity : 2 * t ≠ 0)
        refine h.congr_deriv ?_
        field_simp [ne_of_gt ht]
        ring
      have hprod := hinv.mul harg.exp
      refine hprod.congr_deriv ?_
      unfold heatK
      have hsq2 : Real.sqrt (2 * Real.pi * t) ^ 2 = 2 * Real.pi * t := Real.sq_sqrt (le_of_lt h2pi)
      rw [hsq2]
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      field_simp [ne_of_gt ht, hpi, ne_of_gt hsq_pos]
      ring
    · have hf1 : HasDerivAt (fun y : ℝ => -(y / t)) (-(1 / t)) x :=
        ((hasDerivAt_id x).div_const t).neg
      have hprod := hf1.mul hx_deriv
      refine hprod.congr_deriv ?_
      field_simp [ne_of_gt ht]
      ring
  · intro hs ht
    unfold heatK
    have hsq_s : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs)
    have harg : -((Real.sqrt s * x) ^ 2) / (2 * (s * t)) = -(x ^ 2) / (2 * t) := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hs)]
      field_simp [ne_of_gt hs, ne_of_gt ht]
    have hrt : Real.sqrt (2 * Real.pi * (s * t)) = Real.sqrt s * Real.sqrt (2 * Real.pi * t) := by
      rw [show 2 * Real.pi * (s * t) = s * (2 * Real.pi * t) by ring, Real.sqrt_mul (le_of_lt hs)]
    rw [harg, hrt]
    have hrt_t : Real.sqrt (2 * Real.pi * t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    field_simp [hsq_s, hrt_t]
