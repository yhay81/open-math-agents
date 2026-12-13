import OMAStatements.S_mo_218276
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring

open OMA.S_mo_218276

private theorem hasDerivAt_rpow_neg (c : ℝ) (hc : 0 < c) :
    HasDerivAt (fun s : ℝ => c ^ (-s)) (-Real.log c) 0 := by
  have heq : (fun s : ℝ => c ^ (-s)) = fun s : ℝ => Real.exp (Real.log c * (-s)) := by
    funext s
    rw [Real.rpow_def_of_pos hc]
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ => Real.log c * (-s)) (Real.log c * (-1)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).neg).const_mul (Real.log c)
  have h2 := h1.exp
  convert h2 using 1
  simp

theorem OMA.solution : type_of% @OMA.S_mo_218276.main := by
  intro m ζ_P lam mu detS hζ hlam hmu hdetS hprod
  dsimp only
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      HasDerivAt (fun s : ℝ => (mu i) ^ (-s) - (lam i) ^ (-s))
        (-Real.log (mu i) - (-Real.log (lam i))) 0 := by
    intro i _
    exact (hasDerivAt_rpow_neg (mu i) (hmu i)).sub (hasDerivAt_rpow_neg (lam i) (hlam i))
  have hsum : HasDerivAt (fun s : ℝ => ∑ i : Fin m, ((mu i) ^ (-s) - (lam i) ^ (-s)))
      (∑ i : Fin m, (-Real.log (mu i) - (-Real.log (lam i)))) 0 := by
    simpa using HasDerivAt.fun_sum hterm
  have htot : HasDerivAt (fun s : ℝ => ζ_P s + ∑ i : Fin m, ((mu i) ^ (-s) - (lam i) ^ (-s)))
      (deriv ζ_P 0 + ∑ i : Fin m, (-Real.log (mu i) - (-Real.log (lam i)))) 0 :=
    hζ.hasDerivAt.add hsum
  have hlog_mu : ∑ i : Fin m, Real.log (mu i) = Real.log (∏ i : Fin m, mu i) := by
    rw [Real.log_prod (fun i _ => (hmu i).ne')]
  have hlog_lam : ∑ i : Fin m, Real.log (lam i) = Real.log (∏ i : Fin m, lam i) := by
    rw [Real.log_prod (fun i _ => (hlam i).ne')]
  have hprod_lam_pos : 0 < ∏ i : Fin m, lam i :=
    Finset.prod_pos (fun i _ => hlam i)
  have hlog_prod : Real.log (∏ i : Fin m, mu i) = Real.log detS + Real.log (∏ i : Fin m, lam i) := by
    rw [hprod, Real.log_mul hdetS.ne' hprod_lam_pos.ne']
  have hsum_val : ∑ i : Fin m, (-Real.log (mu i) - (-Real.log (lam i))) = -Real.log detS := by
    have h1 : ∑ i : Fin m, (-Real.log (mu i) - (-Real.log (lam i))) =
        -(∑ i : Fin m, Real.log (mu i)) + (∑ i : Fin m, Real.log (lam i)) := by
      simp only [sub_neg_eq_add, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [h1, hlog_mu, hlog_lam, hlog_prod]
    ring
  have hderiv : deriv (fun s : ℝ => ζ_P s + ∑ i : Fin m, ((mu i) ^ (-s) - (lam i) ^ (-s))) 0 =
      deriv ζ_P 0 - Real.log detS := by
    rw [htot.deriv, hsum_val, sub_eq_add_neg]
  refine ⟨htot.differentiableAt, hderiv, ?_⟩
  simp only [detZeta, hderiv]
  rw [show -(deriv ζ_P 0 - Real.log detS) = Real.log detS + -deriv ζ_P 0 by ring,
    Real.exp_add, Real.exp_log hdetS]
