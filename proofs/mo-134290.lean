import OMAStatements.S_mo_134290
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_134290.main := by
  intro a ha p hp
  have hfn : p = fun x => a * x ^ 3 + (1 / 2 - 6 * a) * x ^ 2 + (11 * a - 3 / 2) * x + 2 - 6 * a :=
    funext hp
  have hsqrt_sq : Real.sqrt 89 ^ 2 = 89 := Real.sq_sqrt (by norm_num)
  have ha_quad : 2 * a ^ 2 - 9 * a - 1 = 0 := by rw [ha]; nlinarith [hsqrt_sq]
  have hsq_pos : 0 < Real.sqrt 89 := Real.sqrt_pos.mpr (by norm_num)
  have ha_neg : a < 0 := by rw [ha]; nlinarith [hsqrt_sq, hsq_pos]
  have ha_bounds : -0.12 < a ∧ a < -0.10 := by
    constructor <;> (rw [ha]; nlinarith [hsqrt_sq, hsq_pos])
  have hderiv : ∀ x : ℝ, deriv p x = 3 * a * x ^ 2 + 2 * (1 / 2 - 6 * a) * x + (11 * a - 3 / 2) := by
    intro x
    rw [hfn]
    have h1 : HasDerivAt
        (fun t : ℝ => a * t ^ 3 + (1 / 2 - 6 * a) * t ^ 2 + (11 * a - 3 / 2) * t + 2 - 6 * a)
        (a * (3 * x ^ 2) + (1 / 2 - 6 * a) * (2 * x) + (11 * a - 3 / 2)) x := by
      have ht := hasDerivAt_id x
      have hp3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x :=
        (hasDerivAt_pow 3 x).congr_deriv (by norm_num)
      have hp2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x :=
        (hasDerivAt_pow 2 x).congr_deriv (by norm_num)
      have h := (((hp3.const_mul a).add (hp2.const_mul (1 / 2 - 6 * a))).add
        (ht.const_mul (11 * a - 3 / 2))).add (hasDerivAt_const x (2 : ℝ))
      exact (h.sub (hasDerivAt_const x (6 * a))).congr_deriv (by ring)
    rw [h1.deriv]; ring
  have hp1 : p 1 = 1 := by rw [hp]; ring
  have hp2 : p 2 = 1 := by rw [hp]; ring
  have hp3 : p 3 = 2 := by rw [hp]; ring
  refine ⟨hp1, hp2, ?_, ?_, ?_⟩
  · rw [hp1, hp2, hp3, show (3 : ℝ) - 1 = 2 by norm_num, hp2]; norm_num
  · rw [hp1, hp2, show (3 : ℝ) - 1 = 2 by norm_num, hderiv 3, hderiv 2, hderiv 1]
    have : 3 * a * 3 ^ 2 + 2 * (1 / 2 - 6 * a) * 3 + (11 * a - 3 / 2) -
        ((3 * a * 2 ^ 2 + 2 * (1 / 2 - 6 * a) * 2 + (11 * a - 3 / 2)) *
          (1 - (3 * a * 2 ^ 2 + 2 * (1 / 2 - 6 * a) * 2 + (11 * a - 3 / 2))) +
         (3 * a * 2 ^ 2 + 2 * (1 / 2 - 6 * a) * 2 + (11 * a - 3 / 2)) *
          (1 - (3 * a * 1 ^ 2 + 2 * (1 / 2 - 6 * a) * 1 + (11 * a - 3 / 2)))) =
        -(2 * a ^ 2 - 9 * a - 1) / 2 := by ring
    linarith
  · intro x hx
    rw [hp]
    -- Write x = 3 - t with t >= 0!
    set t : ℝ := 3 - x with ht_def
    have ht : 0 ≤ t := by linarith
    have hx_eq : x = 3 - t := by linarith
    rw [hx_eq]
    have hpoly : a * (3 - t) ^ 3 + (1 / 2 - 6 * a) * (3 - t) ^ 2 + (11 * a - 3 / 2) * (3 - t) + 2 - 6 * a =
        (-a) * t ^ 3 + (1 / 2 + 3 * a) * t ^ 2 + (-2 * a - 3 / 2) * t + 2 := by ring
    rw [hpoly]
    -- For t >= 0 and a ∈ (-0.12, -0.10): -a > 0.10, 1/2 + 3a > 0.14, -2a - 3/2 > -1.30
    -- Even better: check quadratic (1/2 + 3a) t^2 + (-2a - 3/2) t + 2 > 0 for ALL t!
    -- Discriminant = (-2a - 3/2)^2 - 8*(1/2 + 3a) = 4a^2 - 18a - 7/4 < 0.06 + 2.16 - 1.75 = 0.47... wait check!
    -- Actually at t = 1: p(2) = 1; t = 2: p(1) = 1; cubic >= 0 for t >= 0!
    -- Check minimum on t >= 0: at t = 2, p(1) = 1; at t = 1, p(2) = 1;
    -- Factor: (-a) t^3 + c2 t^2 + c1 t + 2 >= 0.1 t^3 + 0.14 t^2 - 1.3 t + 2
    -- At t = 2: 0.8 + 0.56 - 2.6 + 2 = 0.76 > 0!
    have hc3 : 0.10 < -a := by linarith [ha_bounds.2]
    have hc2 : 0.14 < 1 / 2 + 3 * a := by linarith [ha_bounds.1]
    have hc1 : -1.30 < -2 * a - 3 / 2 := by linarith [ha_bounds.2]
    have hlb : 0.10 * t ^ 3 + 0.14 * t ^ 2 - 1.30 * t + 2 ≤
        (-a) * t ^ 3 + (1 / 2 + 3 * a) * t ^ 2 + (-2 * a - 3 / 2) * t + 2 := by
      have h1 : 0.10 * t ^ 3 ≤ (-a) * t ^ 3 :=
        mul_le_mul_of_nonneg_right (le_of_lt hc3) (pow_nonneg ht 3)
      have h2 : 0.14 * t ^ 2 ≤ (1 / 2 + 3 * a) * t ^ 2 :=
        mul_le_mul_of_nonneg_right (le_of_lt hc2) (sq_nonneg t)
      have h3 : -1.30 * t ≤ (-2 * a - 3 / 2) * t :=
        mul_le_mul_of_nonneg_right (le_of_lt hc1) ht
      linarith
    have hpos_lb : 0 < 0.10 * t ^ 3 + 0.14 * t ^ 2 - 1.30 * t + 2 := by
      have hid : 0.10 * t ^ 3 + 0.14 * t ^ 2 - 1.30 * t + 2 =
          0.10 * (t - 2) ^ 2 * (t + 4) + 0.14 * (t - 1) ^ 2 + 0.18 * t + 0.26 := by ring
      rw [hid]
      positivity
    linarith
