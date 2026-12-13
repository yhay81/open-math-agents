import OMAStatements.S_mo_80625
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

open OMA.S_mo_80625

private lemma hasDerivAt_psi0 (x : ℝ) :
    HasDerivAt psi0 (-(x / 2) * psi0 x) x := by
  have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 4) (-(x / 2)) x := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hneg : HasDerivAt (fun t : ℝ => -(t ^ 2)) (-(2 * x)) x := hsq.neg
    have hdiv : HasDerivAt (fun t : ℝ => -(t ^ 2) / 4) (-(2 * x) / 4) x := hneg.div_const 4
    have hval : -(2 * x) / 4 = -(x / 2) := by ring
    rwa [hval] at hdiv
  have h2 := h1.exp
  have hval : Real.exp (-x ^ 2 / 4) * -(x / 2) = -(x / 2) * psi0 x := by
    unfold psi0; ring
  rwa [hval] at h2

private lemma H_psi0 (x : ℝ) : H psi0 x = (1 / 2) * psi0 x := by
  have hd1 : deriv psi0 = fun t => -(t / 2) * psi0 t := by
    ext t
    exact (hasDerivAt_psi0 t).deriv
  have hd2 : HasDerivAt (fun t : ℝ => -(t / 2) * psi0 t)
      ((-1 / 2) * psi0 x + -(x / 2) * (-(x / 2) * psi0 x)) x := by
    have hl : HasDerivAt (fun t : ℝ => -(t / 2)) (-1 / 2) x := by
      have h1 := ((hasDerivAt_id x).div_const (2 : ℝ)).neg
      have hval : -(1 / (2 : ℝ)) = -1 / 2 := by ring
      rwa [hval] at h1
    exact hl.mul (hasDerivAt_psi0 x)
  unfold H
  rw [hd1, hd2.deriv]
  ring

private lemma comm_HA (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f) (x : ℝ) :
    H (A f) x - A (H f) x = A f x := by
  have hdiff0 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf1_c2 : ContDiff ℝ 2 (deriv f) := by
    have h := hf.contDiffOn.deriv_of_isOpen isOpen_univ (m := 2) (by norm_num)
    simpa [contDiffOn_univ] using h
  have hdiff1 : Differentiable ℝ (deriv f) := hf1_c2.differentiable (by norm_num)
  have hf2_c1 : ContDiff ℝ 1 (deriv (deriv f)) := by
    have h := hf1_c2.contDiffOn.deriv_of_isOpen isOpen_univ (m := 1) (by norm_num)
    simpa [contDiffOn_univ] using h
  have hdiff2 : Differentiable ℝ (deriv (deriv f)) := hf2_c1.differentiable (by norm_num)
  have hAf_d1 : ∀ t : ℝ, HasDerivAt (A f) ((1 / 2) * f t + (t / 2) * deriv f t - deriv (deriv f) t) t := by
    intro t
    have hl : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
    have hm : HasDerivAt (fun s : ℝ => (s / 2) * f s) ((1 / 2) * f t + (t / 2) * deriv f t) t :=
      hl.mul (hdiff0 t).hasDerivAt
    exact hm.sub (hdiff1 t).hasDerivAt
  have hAf_deriv : deriv (A f) = fun t => (1 / 2) * f t + (t / 2) * deriv f t - deriv (deriv f) t := by
    ext t
    exact (hAf_d1 t).deriv
  have hAf_d2 : HasDerivAt (deriv (A f))
      ((1 / 2) * deriv f x + ((1 / 2) * deriv f x + (x / 2) * deriv (deriv f) x) -
        deriv (deriv (deriv f)) x) x := by
    rw [hAf_deriv]
    have h1 : HasDerivAt (fun s : ℝ => (1 / 2) * f s) ((1 / 2) * deriv f x) x :=
      (hdiff0 x).hasDerivAt.const_mul (1 / 2)
    have hl : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
    have h2 : HasDerivAt (fun s : ℝ => (s / 2) * deriv f s)
        ((1 / 2) * deriv f x + (x / 2) * deriv (deriv f) x) x :=
      hl.mul (hdiff1 x).hasDerivAt
    exact (h1.add h2).sub (hdiff2 x).hasDerivAt
  have hHf_d1 : HasDerivAt (H f)
      (-deriv (deriv (deriv f)) x + ((x / 2) * f x + (x ^ 2 / 4) * deriv f x)) x := by
    have h1 : HasDerivAt (fun s : ℝ => -deriv (deriv f) s) (-deriv (deriv (deriv f)) x) x :=
      (hdiff2 x).hasDerivAt.neg
    have hq : HasDerivAt (fun s : ℝ => s ^ 2 / 4) (x / 2) x := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hdiv := hsq.div_const (4 : ℝ)
      have hval : 2 * x / 4 = x / 2 := by ring
      rwa [hval] at hdiv
    have h2 : HasDerivAt (fun s : ℝ => (s ^ 2 / 4) * f s)
        ((x / 2) * f x + (x ^ 2 / 4) * deriv f x) x :=
      hq.mul (hdiff0 x).hasDerivAt
    exact h1.add h2
  have h1 : H (A f) x = -((1 / 2) * deriv f x + ((1 / 2) * deriv f x + (x / 2) * deriv (deriv f) x) -
      deriv (deriv (deriv f)) x) + (x ^ 2 / 4) * A f x := by
    unfold H
    rw [hAf_d2.deriv]
  have h2 : A (H f) x = (x / 2) * H f x -
      (-deriv (deriv (deriv f)) x + ((x / 2) * f x + (x ^ 2 / 4) * deriv f x)) := by
    unfold A
    rw [hHf_d1.deriv]
  rw [h1, h2]
  unfold H A
  ring

private lemma contDiff_A {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (A f) := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := by
    have h := hf.contDiffOn.deriv_of_isOpen isOpen_univ (m := (⊤ : ℕ∞)) (by simp)
    simpa [contDiffOn_univ] using h
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => x / 2) := contDiff_id.div_const 2
  exact (hlin.mul hf).sub hd

private lemma contDiff_psi0 : ContDiff ℝ (⊤ : ℕ∞) psi0 := by
  unfold psi0
  exact ((contDiff_id.pow 2).neg.div_const 4).exp

private lemma A_const_mul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    A (fun t => c * f t) x = c * A f x := by
  unfold A
  rw [deriv_const_mul_field]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_80625.main := by
  refine ⟨H_psi0, comm_HA, ?_⟩
  have hcd : ∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) (A^[n] psi0) := by
    intro n
    induction n with
    | zero => exact contDiff_psi0
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact contDiff_A ih
  intro n
  induction n with
  | zero =>
    intro x
    simpa using H_psi0 x
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply']
    have h3 : ContDiff ℝ 3 (A^[n] psi0) :=
      (hcd n).of_le (WithTop.coe_le_coe.mpr le_top)
    have hcomm := comm_HA (A^[n] psi0) h3 x
    have hH_eq : H (A^[n] psi0) = fun t => ((n : ℝ) + 1 / 2) * (A^[n] psi0) t := by
      ext t
      exact ih t
    rw [hH_eq, A_const_mul] at hcomm
    push_cast
    linarith
