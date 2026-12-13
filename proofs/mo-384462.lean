import OMAStatements.S_mo_384462
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Proof of Parseval second-moment identity and convexity bounds for polynomial Dirichlet models

We expand `‖P(σ, t)‖^2 = Re(P(σ, t) * conj(P(σ, t)))` into a double sum over `m, n : Fin N`,
commute `Complex.reCLM` and the finite sums with the interval integral on `0..T`, and evaluate
each oscillatory integral `∫_0^T exp(i (n - m) (log q) t) dt` via the fundamental theorem of
calculus (`0` for `m ≠ n`, `T` for `m = n`). Parts (2) and (3) follow term-by-term from
monotonicity of `x ↦ q^x` for `q > 1`.
-/

namespace OMA.S_mo_384462_Proof

open OMA.S_mo_384462

private lemma integral_exp_osc {q : ℝ} (hq : 1 < q) (k : ℤ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / Real.log q),
      Complex.exp ((k : ℂ) * (Real.log q : ℂ) * Complex.I * (t : ℂ)) =
    if k = 0 then ((2 * Real.pi / Real.log q : ℝ) : ℂ) else 0 := by
  set T : ℝ := 2 * Real.pi / Real.log q
  have hlog_pos : 0 < Real.log q := Real.log_pos hq
  have hlog_ne : (Real.log q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hlog_pos)
  split
  · rename_i hk
    subst hk
    simp [intervalIntegral.integral_const, Complex.real_smul]
  · rename_i hk
    set c : ℂ := (k : ℂ) * (Real.log q : ℂ) * Complex.I
    have hk_ne : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hc_ne : c ≠ 0 := mul_ne_zero (mul_ne_zero hk_ne hlog_ne) Complex.I_ne_zero
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (c * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) (c * 1) t :=
        Complex.ofRealCLM.hasDerivAt.const_mul c
      have h2 : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (c * (t : ℂ)) * (c * 1) / c) t :=
        h1.cexp.div_const c
      exact h2.congr_deriv (by field_simp [hc_ne])
    have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (c * (x : ℂ)))
        MeasureTheory.volume 0 T := by
      have hcont : Continuous (fun x : ℝ => Complex.exp (c * (x : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      exact hcont.intervalIntegrable 0 T
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hcT : c * (T : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp only [c, T]
      push_cast
      field_simp [hlog_ne]
    rw [hcT, Complex.exp_int_mul_two_pi_mul_I]
    simp

private lemma term_eq {q : ℝ} {N : ℕ} {a : Fin N → ℂ} {σ t : ℝ} (m n : Fin N) :
    (a m * Complex.exp (-(m.val : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) * (Real.log q : ℂ))) *
      starRingEnd ℂ
        (a n * Complex.exp (-(n.val : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) * (Real.log q : ℂ))) =
    (a m * starRingEnd ℂ (a n) *
      Complex.exp ((-(((m.val : ℝ) + (n.val : ℝ)) * σ * Real.log q) : ℝ) : ℂ)) *
      Complex.exp (((((n.val : ℤ) - (m.val : ℤ)) : ℤ) : ℂ) * (Real.log q : ℂ) *
        Complex.I * (t : ℂ)) := by
  rw [map_mul, ← Complex.exp_conj]
  have hconj :
      starRingEnd ℂ (-(n.val : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) * (Real.log q : ℂ)) =
      -(n.val : ℂ) * ((σ : ℂ) - (t : ℂ) * Complex.I) * (Real.log q : ℂ) := by
    simp [sub_eq_add_neg]
  rw [hconj]
  have hexp :
      Complex.exp (-(m.val : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) * (Real.log q : ℂ)) *
        Complex.exp (-(n.val : ℂ) * ((σ : ℂ) - (t : ℂ) * Complex.I) * (Real.log q : ℂ)) =
      Complex.exp ((-(((m.val : ℝ) + (n.val : ℝ)) * σ * Real.log q) : ℝ) : ℂ) *
        Complex.exp (((((n.val : ℤ) - (m.val : ℤ)) : ℤ) : ℂ) * (Real.log q : ℂ) *
          Complex.I * (t : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    a m * Complex.exp (-(m.val : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) * (Real.log q : ℂ)) *
        (starRingEnd ℂ (a n) *
          Complex.exp (-(n.val : ℂ) * ((σ : ℂ) - (t : ℂ) * Complex.I) * (Real.log q : ℂ)))
      = a m * starRingEnd ℂ (a n) *
          (Complex.exp (-(m.val : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) * (Real.log q : ℂ)) *
            Complex.exp (-(n.val : ℂ) * ((σ : ℂ) - (t : ℂ) * Complex.I) * (Real.log q : ℂ))) := by
        ring
    _ = a m * starRingEnd ℂ (a n) *
          (Complex.exp ((-(((m.val : ℝ) + (n.val : ℝ)) * σ * Real.log q) : ℝ) : ℂ) *
            Complex.exp (((((n.val : ℤ) - (m.val : ℤ)) : ℤ) : ℂ) * (Real.log q : ℂ) *
              Complex.I * (t : ℂ))) := by
        rw [hexp]
    _ = _ := by ring

end OMA.S_mo_384462_Proof

theorem OMA.solution : type_of% @OMA.S_mo_384462.main := by
  intro q hq N a σ
  dsimp only
  set T : ℝ := 2 * Real.pi / Real.log q
  have hq_pos : 0 < q := by linarith
  have hlog_pos : 0 < Real.log q := Real.log_pos hq
  have hT_pos : 0 < T := div_pos (by positivity) hlog_pos
  have hT_ne : T ≠ 0 := ne_of_gt hT_pos
  refine ⟨?_, ?_, ?_⟩
  · have hnorm_eq : ∀ t : ℝ,
        ‖OMA.S_mo_384462.dirichletPoly q N a σ t‖ ^ 2 =
        Complex.reCLM
          (OMA.S_mo_384462.dirichletPoly q N a σ t *
            starRingEnd ℂ (OMA.S_mo_384462.dirichletPoly q N a σ t)) := by
      intro t
      change ‖OMA.S_mo_384462.dirichletPoly q N a σ t‖ ^ 2 =
        (OMA.S_mo_384462.dirichletPoly q N a σ t *
          starRingEnd ℂ (OMA.S_mo_384462.dirichletPoly q N a σ t)).re
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [hnorm_eq]
    have hcont_P : Continuous (fun t : ℝ => OMA.S_mo_384462.dirichletPoly q N a σ t) := by
      unfold OMA.S_mo_384462.dirichletPoly
      refine continuous_finset_sum _ fun n _ => ?_
      refine continuous_const.mul (Complex.continuous_exp.comp ?_)
      exact (continuous_const.mul (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))).mul continuous_const
    have hint_prod : IntervalIntegrable
        (fun t : ℝ => OMA.S_mo_384462.dirichletPoly q N a σ t *
          starRingEnd ℂ (OMA.S_mo_384462.dirichletPoly q N a σ t))
        MeasureTheory.volume 0 T :=
      (hcont_P.mul (Complex.continuous_conj.comp hcont_P)).intervalIntegrable 0 T
    rw [ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hint_prod]
    have hexpand : ∀ t : ℝ,
        OMA.S_mo_384462.dirichletPoly q N a σ t *
          starRingEnd ℂ (OMA.S_mo_384462.dirichletPoly q N a σ t) =
        ∑ m : Fin N, ∑ n : Fin N,
          (a m * starRingEnd ℂ (a n) *
            Complex.exp ((-(((m.val : ℝ) + (n.val : ℝ)) * σ * Real.log q) : ℝ) : ℂ)) *
            Complex.exp (((((n.val : ℤ) - (m.val : ℤ)) : ℤ) : ℂ) * (Real.log q : ℂ) *
              Complex.I * (t : ℂ)) := by
      intro t
      unfold OMA.S_mo_384462.dirichletPoly
      rw [map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      exact OMA.S_mo_384462_Proof.term_eq m n
    simp_rw [hexpand]
    have hint_inner : ∀ (m : Fin N), IntervalIntegrable
        (fun t : ℝ => ∑ n : Fin N,
          (a m * starRingEnd ℂ (a n) *
            Complex.exp ((-(((m.val : ℝ) + (n.val : ℝ)) * σ * Real.log q) : ℝ) : ℂ)) *
            Complex.exp (((((n.val : ℤ) - (m.val : ℤ)) : ℤ) : ℂ) * (Real.log q : ℂ) *
              Complex.I * (t : ℂ)))
        MeasureTheory.volume 0 T := by
      intro m
      refine (continuous_finset_sum _ fun n _ => continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 T
    rw [intervalIntegral.integral_finset_sum (fun m _ => hint_inner m)]
    have hsum_eval : ∀ m : Fin N,
        (∫ t in (0 : ℝ)..T, ∑ n : Fin N,
          (a m * starRingEnd ℂ (a n) *
            Complex.exp ((-(((m.val : ℝ) + (n.val : ℝ)) * σ * Real.log q) : ℝ) : ℂ)) *
            Complex.exp (((((n.val : ℤ) - (m.val : ℤ)) : ℤ) : ℂ) * (Real.log q : ℂ) *
              Complex.I * (t : ℂ))) =
        ((T * (‖a m‖ ^ 2 * q ^ (-(2 * (m.val : ℝ)) * σ)) : ℝ) : ℂ) := by
      intro m
      have hint_mn : ∀ n : Fin N, IntervalIntegrable
          (fun t : ℝ =>
            (a m * starRingEnd ℂ (a n) *
              Complex.exp ((-(((m.val : ℝ) + (n.val : ℝ)) * σ * Real.log q) : ℝ) : ℂ)) *
              Complex.exp (((((n.val : ℤ) - (m.val : ℤ)) : ℤ) : ℂ) * (Real.log q : ℂ) *
                Complex.I * (t : ℂ)))
          MeasureTheory.volume 0 T := fun n =>
        (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 T
      rw [intervalIntegral.integral_finset_sum (fun n _ => hint_mn n)]
      have hterm : ∀ n : Fin N,
          (∫ t in (0 : ℝ)..T,
            (a m * starRingEnd ℂ (a n) *
              Complex.exp ((-(((m.val : ℝ) + (n.val : ℝ)) * σ * Real.log q) : ℝ) : ℂ)) *
              Complex.exp (((((n.val : ℤ) - (m.val : ℤ)) : ℤ) : ℂ) * (Real.log q : ℂ) *
                Complex.I * (t : ℂ))) =
          if n = m then ((T * (‖a m‖ ^ 2 * q ^ (-(2 * (m.val : ℝ)) * σ)) : ℝ) : ℂ) else 0 := by
        intro n
        rw [intervalIntegral.integral_const_mul, OMA.S_mo_384462_Proof.integral_exp_osc hq]
        have hiff : ((n.val : ℤ) - (m.val : ℤ) = 0) ↔ n = m := by
          constructor
          · intro h; exact Fin.ext (by omega)
          · intro h; subst h; ring
        by_cases hnm : n = m
        · subst hnm
          rw [if_pos (by ring), if_pos rfl]
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_exp,
            Real.rpow_def_of_pos hq_pos]
          have hexp_eq : -(((n.val : ℝ) + (n.val : ℝ)) * σ * Real.log q) =
              Real.log q * (-(2 * (n.val : ℝ)) * σ) := by ring
          rw [hexp_eq]
          dsimp only [T]
          push_cast
          ring
        · rw [if_neg (mt hiff.mp hnm), if_neg hnm, mul_zero]
      simp_rw [hterm]
      simp
    simp_rw [hsum_eval]
    change T⁻¹ * (∑ m : Fin N, ((T * (‖a m‖ ^ 2 * q ^ (-(2 * (m.val : ℝ)) * σ)) : ℝ) : ℂ)).re = _
    rw [Complex.re_sum]
    simp_rw [Complex.ofReal_re, ← Finset.mul_sum]
    rw [inv_mul_cancel_left₀ hT_ne]
  · intro hσ
    refine Finset.sum_le_sum fun n _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine Real.rpow_le_rpow_of_exponent_le (le_of_lt hq) ?_
    have hn : (0 : ℝ) ≤ (n.val : ℝ) := Nat.cast_nonneg _
    nlinarith
  · intro hσ hN
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    have hn_le : (n.val : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n.val ≤ N - 1)
    have hpow : q ^ (-(2 * (n.val : ℝ)) * σ) ≤
        q ^ (((N - 1 : ℕ) : ℝ) * (1 - 2 * σ)) * q ^ (-(n.val : ℝ)) := by
      rw [← Real.rpow_add hq_pos]
      refine Real.rpow_le_rpow_of_exponent_le (le_of_lt hq) ?_
      nlinarith
    calc
      ‖a n‖ ^ 2 * q ^ (-(2 * (n.val : ℝ)) * σ)
        ≤ ‖a n‖ ^ 2 * (q ^ (((N - 1 : ℕ) : ℝ) * (1 - 2 * σ)) * q ^ (-(n.val : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
      _ = q ^ (((N - 1 : ℕ) : ℝ) * (1 - 2 * σ)) * (‖a n‖ ^ 2 * q ^ (-(n.val : ℝ))) := by ring
