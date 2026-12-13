import OMAStatements.S_mo_319735
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

private lemma integral_sin_sq_mul (n : ℕ) (hn : 0 < n) :
    ∫ x in (0 : ℝ)..Real.pi, (Real.sin ((n : ℝ) * x)) ^ 2 = Real.pi / 2 := by
  set a : ℝ := (n : ℝ)
  have ha : a ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun x => x / 2 - Real.sin (2 * a * x) / (4 * a))
        ((Real.sin (a * x)) ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) x :=
      (hasDerivAt_id x).div_const 2
    have h2 : HasDerivAt (fun x : ℝ => 2 * a * x) (2 * a) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * a)
    have h3 : HasDerivAt (fun x : ℝ => Real.sin (2 * a * x))
        (Real.cos (2 * a * x) * (2 * a)) x :=
      (Real.hasDerivAt_sin (2 * a * x)).comp x h2
    have h4 : HasDerivAt (fun x : ℝ => Real.sin (2 * a * x) / (4 * a))
        ((Real.cos (2 * a * x) * (2 * a)) / (4 * a)) x :=
      h3.div_const (4 * a)
    have h5 : HasDerivAt (fun x => x / 2 - Real.sin (2 * a * x) / (4 * a))
        (1 / 2 - Real.cos (2 * a * x) * (2 * a) / (4 * a)) x := h1.sub h4
    have heq : 1 / 2 - Real.cos (2 * a * x) * (2 * a) / (4 * a) = (Real.sin (a * x)) ^ 2 := by
      have hcos : Real.cos (2 * a * x) = 1 - 2 * (Real.sin (a * x)) ^ 2 := by
        rw [show 2 * a * x = 2 * (a * x) by ring, Real.cos_two_mul']
        have hsc := Real.sin_sq_add_cos_sq (a * x)
        linarith
      rw [hcos]
      field_simp [ha]
      ring
    exact heq ▸ h5
  have hint : IntervalIntegrable (fun x => (Real.sin (a * x)) ^ 2) MeasureTheory.volume 0 Real.pi := by
    exact ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsin_pi : Real.sin (2 * a * Real.pi) = 0 := by
    rw [show 2 * a * Real.pi = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast [a]; ring]
    exact Real.sin_nat_mul_pi (2 * n)
  simp [hsin_pi]

private lemma integral_exp_neg (c : ℝ) (hc : c ≠ 0) :
    ∫ t in (0 : ℝ)..1, Real.exp (-c * t) = (1 - Real.exp (-c)) / c := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => -Real.exp (-c * t) / c) (Real.exp (-c * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => -c * t) (-c) t := by
      simpa using (hasDerivAt_id t).const_mul (-c)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-c * t)) (Real.exp (-c * t) * (-c)) t :=
      (Real.hasDerivAt_exp (-c * t)).comp t h1
    have h3 : HasDerivAt (fun t : ℝ => -Real.exp (-c * t) / c) (-(Real.exp (-c * t) * (-c)) / c) t :=
      h2.neg.div_const c
    convert h3 using 1
    field_simp [hc]
  have hint : IntervalIntegrable (fun t => Real.exp (-c * t)) MeasureTheory.volume 0 1 := by
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319735.main) := by
  intro h
  obtain ⟨C, hC, hbound⟩ := h 1 zero_lt_one 2 (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt C
  set n : ℕ := k + 1
  have hn_pos : 0 < n := Nat.succ_pos k
  set a : ℝ := (n : ℝ)
  have ha_ge1 : (1 : ℝ) ≤ a := by
    dsimp only [a]
    exact_mod_cast hn_pos
  have ha_pos : 0 < a := by linarith
  have ha_gt_C : C < a := by
    have : (k : ℝ) < a := by
      dsimp only [a, n]
      exact_mod_cast Nat.lt_succ_self k
    linarith
  let u : ℝ → ℝ → ℝ → ℝ :=
    fun t x y => Real.exp (-2 * a ^ 2 * t) * Real.sin (a * x) * Real.sin (a * y)
  have hdt : ∀ t x y : ℝ, deriv (fun s => u s x y) t = -2 * a ^ 2 * u t x y := by
    intro t x y
    have h1 : HasDerivAt (fun s : ℝ => -2 * a ^ 2 * s) (-2 * a ^ 2) t := by
      have := (hasDerivAt_id t).const_mul (-2 * a ^ 2)
      rwa [mul_one] at this
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-2 * a ^ 2 * s))
        (Real.exp (-2 * a ^ 2 * t) * (-2 * a ^ 2)) t :=
      (Real.hasDerivAt_exp _).comp t h1
    have h3 : HasDerivAt (fun s : ℝ => u s x y)
        (Real.exp (-2 * a ^ 2 * t) * (-2 * a ^ 2) * Real.sin (a * x) * Real.sin (a * y)) t :=
      (h2.mul_const (Real.sin (a * x))).mul_const (Real.sin (a * y))
    rw [h3.deriv]
    simp only [u]
    ring
  have hdx1 : ∀ t x y : ℝ,
      deriv (fun s => u t s y) x =
        a * Real.exp (-2 * a ^ 2 * t) * Real.cos (a * x) * Real.sin (a * y) := by
    intro t x y
    have h1 : HasDerivAt (fun s : ℝ => a * s) a x := by
      simpa using (hasDerivAt_id x).const_mul a
    have h2 : HasDerivAt (fun s : ℝ => Real.sin (a * s)) (Real.cos (a * x) * a) x :=
      (Real.hasDerivAt_sin _).comp x h1
    have h3 : HasDerivAt (fun s : ℝ => u t s y)
        (Real.exp (-2 * a ^ 2 * t) * (Real.cos (a * x) * a) * Real.sin (a * y)) x :=
      (h2.const_mul (Real.exp (-2 * a ^ 2 * t))).mul_const (Real.sin (a * y))
    rw [h3.deriv]
    ring
  have hdxx : ∀ t x y : ℝ,
      deriv (fun r => deriv (fun s => u t s y) r) x = -a ^ 2 * u t x y := by
    intro t x y
    have hfun : (fun r => deriv (fun s => u t s y) r) =
        (fun r => a * Real.exp (-2 * a ^ 2 * t) * Real.cos (a * r) * Real.sin (a * y)) := by
      funext r; exact hdx1 t r y
    rw [hfun]
    have h1 : HasDerivAt (fun r : ℝ => a * r) a x := by
      simpa using (hasDerivAt_id x).const_mul a
    have h2 : HasDerivAt (fun r : ℝ => Real.cos (a * r)) (-Real.sin (a * x) * a) x :=
      (Real.hasDerivAt_cos _).comp x h1
    have h3 : HasDerivAt
        (fun r : ℝ => a * Real.exp (-2 * a ^ 2 * t) * Real.cos (a * r) * Real.sin (a * y))
        (a * Real.exp (-2 * a ^ 2 * t) * (-Real.sin (a * x) * a) * Real.sin (a * y)) x :=
      (h2.const_mul (a * Real.exp (-2 * a ^ 2 * t))).mul_const (Real.sin (a * y))
    rw [h3.deriv]
    simp only [u]
    ring
  have hdy1 : ∀ t x y : ℝ,
      deriv (fun s => u t x s) y =
        a * Real.exp (-2 * a ^ 2 * t) * Real.sin (a * x) * Real.cos (a * y) := by
    intro t x y
    have h1 : HasDerivAt (fun s : ℝ => a * s) a y := by
      simpa using (hasDerivAt_id y).const_mul a
    have h2 : HasDerivAt (fun s : ℝ => Real.sin (a * s)) (Real.cos (a * y) * a) y :=
      (Real.hasDerivAt_sin _).comp y h1
    have h3 : HasDerivAt (fun s : ℝ => u t x s)
        (Real.exp (-2 * a ^ 2 * t) * Real.sin (a * x) * (Real.cos (a * y) * a)) y :=
      h2.const_mul (Real.exp (-2 * a ^ 2 * t) * Real.sin (a * x))
    rw [h3.deriv]
    ring
  have hdyy : ∀ t x y : ℝ,
      deriv (fun r => deriv (fun s => u t x s) r) y = -a ^ 2 * u t x y := by
    intro t x y
    have hfun : (fun r => deriv (fun s => u t x s) r) =
        (fun r => a * Real.exp (-2 * a ^ 2 * t) * Real.sin (a * x) * Real.cos (a * r)) := by
      funext r; exact hdy1 t x r
    rw [hfun]
    have h1 : HasDerivAt (fun r : ℝ => a * r) a y := by
      simpa using (hasDerivAt_id y).const_mul a
    have h2 : HasDerivAt (fun r : ℝ => Real.cos (a * r)) (-Real.sin (a * y) * a) y :=
      (Real.hasDerivAt_cos _).comp y h1
    have h3 : HasDerivAt
        (fun r : ℝ => a * Real.exp (-2 * a ^ 2 * t) * Real.sin (a * x) * Real.cos (a * r))
        (a * Real.exp (-2 * a ^ 2 * t) * Real.sin (a * x) * (-Real.sin (a * y) * a)) y :=
      h2.const_mul (a * Real.exp (-2 * a ^ 2 * t) * Real.sin (a * x))
    rw [h3.deriv]
    simp only [u]
    ring
  have hpde : ∀ t x y : ℝ,
      deriv (fun s => u s x y) t -
        (deriv (fun r => deriv (fun s => u t s y) r) x +
         deriv (fun r => deriv (fun s => u t x s) r) y) = 0 := by
    intro t x y
    rw [hdt, hdxx, hdyy]
    ring
  have hbc : ∀ t x y : ℝ, (x = 0 ∨ x = Real.pi ∨ y = 0 ∨ y = Real.pi) → u t x y = 0 := by
    intro t x y hxy
    rcases hxy with rfl | rfl | rfl | rfl <;>
      simp [u, a, Real.sin_nat_mul_pi]
  have hineq := hbound u hpde hbc
  have hsin : ∫ x in (0 : ℝ)..Real.pi, (Real.sin (a * x)) ^ 2 = Real.pi / 2 :=
    integral_sin_sq_mul n hn_pos
  have hinit :
      ∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi, |u 0 x y| ^ (2 : ℝ) =
        (Real.pi / 2) ^ 2 := by
    have h1 : ∀ x y : ℝ, |u 0 x y| ^ (2 : ℝ) = (Real.sin (a * x)) ^ 2 * (Real.sin (a * y)) ^ 2 := by
      intro x y
      rw [Real.rpow_two, sq_abs]
      simp only [u, mul_zero, Real.exp_zero, one_mul]
      ring
    simp_rw [h1, intervalIntegral.integral_const_mul, hsin]
    rw [intervalIntegral.integral_mul_const, hsin]
    ring
  have hdt_int :
      ∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi,
        |deriv (fun s => u s x y) t| ^ (2 : ℝ) =
        a ^ 2 * (1 - Real.exp (-4 * a ^ 2)) * (Real.pi / 2) ^ 2 := by
    have h1 : ∀ t x y : ℝ,
        |deriv (fun s => u s x y) t| ^ (2 : ℝ) =
          (4 * a ^ 4 * Real.exp (-(4 * a ^ 2) * t)) *
            ((Real.sin (a * x)) ^ 2 * (Real.sin (a * y)) ^ 2) := by
      intro t x y
      rw [hdt, Real.rpow_two, sq_abs]
      simp only [u]
      have hexp2 : (Real.exp (-2 * a ^ 2 * t)) ^ 2 = Real.exp (-(4 * a ^ 2) * t) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      calc
        (-2 * a ^ 2 * (Real.exp (-2 * a ^ 2 * t) * Real.sin (a * x) * Real.sin (a * y))) ^ 2
            = 4 * a ^ 4 * (Real.exp (-2 * a ^ 2 * t)) ^ 2 *
                ((Real.sin (a * x)) ^ 2 * (Real.sin (a * y)) ^ 2) := by ring
        _ = (4 * a ^ 4 * Real.exp (-(4 * a ^ 2) * t)) *
              ((Real.sin (a * x)) ^ 2 * (Real.sin (a * y)) ^ 2) := by rw [hexp2]
    have h4a_ne : (4 * a ^ 2 : ℝ) ≠ 0 := by positivity
    simp_rw [h1, intervalIntegral.integral_const_mul, hsin,
      intervalIntegral.integral_mul_const, hsin]
    rw [intervalIntegral.integral_const_mul, integral_exp_neg (4 * a ^ 2) h4a_ne,
      show -(4 * a ^ 2) = -4 * a ^ 2 by ring]
    field_simp [h4a_ne]
  have hlap_eq : ∀ t x y : ℝ,
      deriv (fun r => deriv (fun s => u t s y) r) x +
        deriv (fun r => deriv (fun s => u t x s) r) y =
        deriv (fun s => u s x y) t := by
    intro t x y
    rw [hdt, hdxx, hdyy]
    ring
  simp_rw [hlap_eq] at hineq
  rw [hdt_int, hinit] at hineq
  have hpi_pos : 0 < Real.pi / 2 := by positivity
  have hrhs : ((Real.pi / 2) ^ 2) ^ (1 / (2 : ℝ)) = Real.pi / 2 := by
    rw [← Real.rpow_two (Real.pi / 2), ← Real.rpow_mul (le_of_lt hpi_pos)]
    norm_num
  have hdecay : (1 / 4 : ℝ) ≤ 1 - Real.exp (-4 * a ^ 2) := by
    have h4a : (4 : ℝ) ≤ 4 * a ^ 2 := by nlinarith
    have hexp_ge : (5 : ℝ) ≤ Real.exp (4 * a ^ 2) := by
      have h1 := Real.add_one_le_exp (4 * a ^ 2)
      linarith
    have hexp_le : Real.exp (-4 * a ^ 2) ≤ 1 / 5 := by
      rw [show -4 * a ^ 2 = -(4 * a ^ 2) by ring, Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num : (0 : ℝ) < 5) hexp_ge
    linarith
  have hsqrt_ge :
      a * (Real.pi / 2) / 2 ≤
        (a ^ 2 * (1 - Real.exp (-4 * a ^ 2)) * (Real.pi / 2) ^ 2) ^ (1 / (2 : ℝ)) := by
    have hbase : (a * (Real.pi / 2) / 2) ^ 2 ≤
        a ^ 2 * (1 - Real.exp (-4 * a ^ 2)) * (Real.pi / 2) ^ 2 := by
      have hsq : (a * (Real.pi / 2) / 2) ^ 2 = a ^ 2 * (1 / 4) * (Real.pi / 2) ^ 2 := by ring
      rw [hsq]
      nlinarith [sq_nonneg a, sq_nonneg (Real.pi / 2)]
    have hnonneg : 0 ≤ a * (Real.pi / 2) / 2 := by positivity
    calc
      a * (Real.pi / 2) / 2 = ((a * (Real.pi / 2) / 2) ^ 2) ^ (1 / (2 : ℝ)) := by
        rw [← Real.rpow_two (a * (Real.pi / 2) / 2), ← Real.rpow_mul hnonneg]
        norm_num
      _ ≤ (a ^ 2 * (1 - Real.exp (-4 * a ^ 2)) * (Real.pi / 2) ^ 2) ^ (1 / (2 : ℝ)) :=
        Real.rpow_le_rpow (sq_nonneg _) hbase (by norm_num)
  rw [hrhs] at hineq
  nlinarith
