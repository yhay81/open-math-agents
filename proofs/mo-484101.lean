import OMAStatements.S_mo_484101
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Proof of uniqueness of the Wiener martingale problem characteristic-function ODE and
finite-dimensional characteristic functions:
1. Setting `c = (ξ² / 2 : ℂ)` and `ψ(t) = exp(c * (t - s)) * φ(t)`, FTC on `φ(t) = φ(s) - c ∫_s^t φ`
   gives `HasDerivWithinAt ψ 0 (Set.Ici s) t` for every `t ≥ s`. By `Convex.is_const_of_deriv_within_eq_zero`
   on `Set.Ici s`, `ψ(t) = ψ(s) = φ(s)`, hence `φ(t) = φ(s) * exp(-c * (t - s))`.
2. Induction on `m` using `Fin.prod_univ_castSucc` evaluates `Φ (Fin.last m)` as the product of
   the `m` Gaussian increment characteristic factors.
-/

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_484101.main := by
  refine ⟨?_, ?_⟩
  · intro ξ s φ hφ_cont hφ_int t hst
    let c : ℂ := ((ξ ^ 2 / 2 : ℝ) : ℂ)
    let g : ℝ → ℂ := fun x => φ s - c * ∫ r in s..x, φ r
    have hg_eq : Set.EqOn φ g (Set.Ici s) := by
      intro x hx
      have h := hφ_int x hx
      dsimp only [g]
      have : φ x = φ s + (φ x - φ s) := by ring
      rw [this, h]
      ring
    have hg_deriv : ∀ x : ℝ, HasDerivAt g (-c * φ x) x := by
      intro x
      have hint : HasDerivAt (fun y : ℝ => ∫ r in s..y, φ r) (φ x) x :=
        intervalIntegral.integral_hasDerivAt_right
          (hφ_cont.intervalIntegrable s x)
          (hφ_cont.stronglyMeasurableAtFilter volume (nhds x))
          hφ_cont.continuousAt
      have h1 : HasDerivAt g (0 - c * φ x) x :=
        (hasDerivAt_const x (φ s)).sub (hint.const_mul c)
      rwa [zero_sub, ← neg_mul] at h1
    let ψ : ℝ → ℂ := fun x => Complex.exp (c * ((x - s : ℝ) : ℂ)) * g x
    have hψ_deriv : ∀ x ∈ Set.uIcc s t, HasDerivAt ψ 0 x := by
      intro x hx
      rw [Set.uIcc_of_le hst] at hx
      have hg_d : HasDerivAt g (-c * g x) x := by
        rw [← hg_eq hx.1]
        exact hg_deriv x
      have hlin : HasDerivAt (fun y : ℝ => c * ((y - s : ℝ) : ℂ)) c x := by
        have h1 : HasDerivAt (fun y : ℝ => ((y : ℂ) - (s : ℂ))) (1 - 0) x :=
          (Complex.ofRealCLM.hasDerivAt (x := x)).sub (hasDerivAt_const x (s : ℂ))
        have h2 : HasDerivAt (fun y : ℝ => c * ((y : ℂ) - (s : ℂ))) (c * (1 - 0)) x :=
          h1.const_mul c
        have hfun : (fun y : ℝ => c * ((y : ℂ) - (s : ℂ))) =
            fun y : ℝ => c * ((y - s : ℝ) : ℂ) := by
          ext y; simp
        rw [hfun, sub_zero, mul_one] at h2
        exact h2
      have hexp : HasDerivAt (fun y : ℝ => Complex.exp (c * ((y - s : ℝ) : ℂ)))
          (Complex.exp (c * ((x - s : ℝ) : ℂ)) * c) x :=
        hlin.cexp
      have hprod : HasDerivAt ψ
          (Complex.exp (c * ((x - s : ℝ) : ℂ)) * c * g x +
            Complex.exp (c * ((x - s : ℝ) : ℂ)) * (-c * g x)) x :=
        hexp.mul hg_d
      have hzero : Complex.exp (c * ((x - s : ℝ) : ℂ)) * c * g x +
          Complex.exp (c * ((x - s : ℝ) : ℂ)) * (-c * g x) = 0 := by ring
      rwa [hzero] at hprod
    have hψ_const : ψ t = ψ s := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv
        (intervalIntegrable_const (c := (0 : ℂ)))
      rw [intervalIntegral.integral_zero] at hftc
      exact (sub_eq_zero.mp hftc.symm)
    have hψs : ψ s = φ s := by simp [ψ, g]
    have hψt : ψ t = Complex.exp (c * ((t - s : ℝ) : ℂ)) * φ t := by
      dsimp only [ψ]
      rw [← hg_eq hst]
    rw [hψs, hψt] at hψ_const
    have hmul := congrArg (fun z : ℂ => z * Complex.exp (-((ξ ^ 2 / 2 * (t - s) : ℝ) : ℂ))) hψ_const
    have hexp_cancel : Complex.exp (c * ((t - s : ℝ) : ℂ)) *
        Complex.exp (-((ξ ^ 2 / 2 * (t - s) : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have : c * ((t - s : ℝ) : ℂ) + -((ξ ^ 2 / 2 * (t - s) : ℝ) : ℂ) = 0 := by
        dsimp only [c]
        push_cast
        ring
      rw [this, Complex.exp_zero]
    calc φ t = 1 * φ t := (one_mul _).symm
      _ = (Complex.exp (c * ((t - s : ℝ) : ℂ)) *
            Complex.exp (-((ξ ^ 2 / 2 * (t - s) : ℝ) : ℂ))) * φ t := by rw [hexp_cancel]
      _ = (Complex.exp (c * ((t - s : ℝ) : ℂ)) * φ t) *
            Complex.exp (-((ξ ^ 2 / 2 * (t - s) : ℝ) : ℂ)) := by ring
      _ = φ s * Complex.exp (-((ξ ^ 2 / 2 * (t - s) : ℝ) : ℂ)) := hmul
  · intro m
    induction m with
    | zero =>
      intro times ξ Φ h0 _
      simpa using h0
    | succ m ih =>
      intro times ξ Φ h0 hstep
      have hlast : Fin.last (m + 1) = (Fin.last m).succ := rfl
      rw [hlast, hstep (Fin.last m), Fin.prod_univ_castSucc]
      congr 1
      exact ih (fun i => times i.castSucc) (fun i => ξ i.castSucc) (fun i => Φ i.castSucc)
        h0 (fun k => hstep k.castSucc)
