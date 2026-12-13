import OMAStatements.S_mo_66706

open OMA.S_mo_66706

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_66706.main) := by
  intro h
  let u : ℝ → ℝ → ℝ := fun x _ => Real.exp (-x)
  have hu : IsLHarmonicOnDisc u := by
    intro x y _
    have hd1 : ∀ t : ℝ, deriv (fun x'' => Real.exp (-x'')) t = -Real.exp (-t) := by
      intro t
      have h1 : HasDerivAt (fun x'' : ℝ => -x'') (-1) t := (hasDerivAt_id t).neg
      have h2 : HasDerivAt (fun x'' : ℝ => Real.exp (-x'')) (Real.exp (-t) * (-1)) t :=
        (Real.hasDerivAt_exp (-t)).comp t h1
      simpa [mul_neg_one] using h2.deriv
    have hd2 : deriv (fun x' => deriv (fun x'' => Real.exp (-x'')) x') x = Real.exp (-x) := by
      have hfun : (fun x' => deriv (fun x'' => Real.exp (-x'')) x') =
          (fun x' => -Real.exp (-x')) := funext hd1
      rw [hfun]
      have h1 : HasDerivAt (fun x' : ℝ => -x') (-1) x := (hasDerivAt_id x).neg
      have h2 : HasDerivAt (fun x' : ℝ => Real.exp (-x')) (Real.exp (-x) * (-1)) x :=
        (Real.hasDerivAt_exp (-x)).comp x h1
      have h3 : HasDerivAt (fun x' : ℝ => -Real.exp (-x')) (-(Real.exp (-x) * (-1))) x := h2.neg
      simpa using h3.deriv
    have hdy : deriv (fun y' => deriv (fun y'' => Real.exp (-x)) y') y = 0 := by
      simp
    simp only [driftedLaplacian, u, hd2, hdy, hd1 x]
    ring
  have hrot := h u hu 0 0 (by norm_num)
  have hv1 : ∀ t : ℝ, deriv (fun y'' : ℝ => Real.exp y'') t = Real.exp t := fun t =>
    (Real.hasDerivAt_exp t).deriv
  have hv2 : deriv (fun y' => deriv (fun y'' : ℝ => Real.exp y'') y') 0 = Real.exp 0 := by
    have hfun : (fun y' => deriv (fun y'' : ℝ => Real.exp y'') y') = Real.exp := funext hv1
    rw [hfun]
    exact (Real.hasDerivAt_exp 0).deriv
  have hdx1 : deriv (fun x' : ℝ => Real.exp (0 : ℝ)) 0 = 0 := by simp
  have hdx2 : deriv (fun x' => deriv (fun x'' : ℝ => Real.exp (0 : ℝ)) x') 0 = 0 := by simp
  simp only [driftedLaplacian, rot90, u, neg_neg, hdx2, hv2, hdx1, Real.exp_zero] at hrot
  norm_num at hrot
