import OMAStatements.S_mo_40897
import Mathlib

open OMA.S_mo_40897

theorem OMA.solution : type_of% @OMA.S_mo_40897.main := by
  intro n w v
  have hd_exp : ∀ (a s : ℝ), HasDerivAt (fun t : ℝ => Real.exp (2 * a * t))
      (Real.exp (2 * a * s) * (2 * a)) s := by
    intro a s
    have hlin : HasDerivAt (fun t : ℝ => 2 * a * t) (2 * a) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * a)
    exact hlin.exp
  have hdF : ∀ s : ℝ, HasDerivAt (knFunc w v) (2 * knMoment w v s) s := by
    intro s
    have hterm : ∀ i : Fin n,
        HasDerivAt (fun t : ℝ => ‖v i‖ ^ 2 * Real.exp (2 * (w i : ℝ) * t))
        (2 * ((w i : ℝ) * ‖v i‖ ^ 2 * Real.exp (2 * (w i : ℝ) * s))) s := by
      intro i
      have h := (hd_exp (w i : ℝ) s).const_mul (‖v i‖ ^ 2)
      have heq : ‖v i‖ ^ 2 * (Real.exp (2 * (w i : ℝ) * s) * (2 * (w i : ℝ))) =
          2 * ((w i : ℝ) * ‖v i‖ ^ 2 * Real.exp (2 * (w i : ℝ) * s)) := by ring
      rwa [heq] at h
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i
    have hfac : (∑ i : Fin n, 2 * ((w i : ℝ) * ‖v i‖ ^ 2 * Real.exp (2 * (w i : ℝ) * s))) =
        2 * knMoment w v s := by
      unfold knMoment; rw [Finset.mul_sum]
    change HasDerivAt (fun t : ℝ => ∑ i : Fin n, ‖v i‖ ^ 2 * Real.exp (2 * (w i : ℝ) * t)) _ s
    rwa [hfac] at hsum
  have hdM : ∀ s : ℝ, HasDerivAt (knMoment w v)
      (2 * ∑ i : Fin n, (w i : ℝ) ^ 2 * ‖v i‖ ^ 2 * Real.exp (2 * (w i : ℝ) * s)) s := by
    intro s
    have hterm : ∀ i : Fin n,
        HasDerivAt (fun t : ℝ => (w i : ℝ) * ‖v i‖ ^ 2 * Real.exp (2 * (w i : ℝ) * t))
        (2 * ((w i : ℝ) ^ 2 * ‖v i‖ ^ 2 * Real.exp (2 * (w i : ℝ) * s))) s := by
      intro i
      have h := (hd_exp (w i : ℝ) s).const_mul ((w i : ℝ) * ‖v i‖ ^ 2)
      have heq : (w i : ℝ) * ‖v i‖ ^ 2 * (Real.exp (2 * (w i : ℝ) * s) * (2 * (w i : ℝ))) =
          2 * ((w i : ℝ) ^ 2 * ‖v i‖ ^ 2 * Real.exp (2 * (w i : ℝ) * s)) := by ring
      rwa [heq] at h
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i
    change HasDerivAt (fun t : ℝ => ∑ i : Fin n, (w i : ℝ) * ‖v i‖ ^ 2 * Real.exp (2 * (w i : ℝ) * t)) _ s
    rwa [← Finset.mul_sum] at hsum
  have hdiffM : Differentiable ℝ (knMoment w v) := fun s => (hdM s).differentiableAt
  have hmono : Monotone (knMoment w v) := by
    refine monotone_of_deriv_nonneg hdiffM fun s => ?_
    rw [(hdM s).deriv]
    have hs : 0 ≤ ∑ i : Fin n, (w i : ℝ) ^ 2 * ‖v i‖ ^ 2 * Real.exp (2 * (w i : ℝ) * s) :=
      Finset.sum_nonneg fun i _ => by positivity
    linarith
  have hstrict : (∃ i : Fin n, w i ≠ 0 ∧ v i ≠ 0) → StrictMono (knMoment w v) := by
    rintro ⟨i₀, hw₀, hv₀⟩
    refine strictMono_of_deriv_pos fun s => ?_
    rw [(hdM s).deriv]
    have hpos_i : 0 < (w i₀ : ℝ) ^ 2 * ‖v i₀‖ ^ 2 * Real.exp (2 * (w i₀ : ℝ) * s) := by
      have hw : (w i₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hw₀
      have hv : ‖v i₀‖ ≠ 0 := norm_ne_zero_iff.mpr hv₀
      positivity
    have hsum_pos : 0 < ∑ i : Fin n, (w i : ℝ) ^ 2 * ‖v i‖ ^ 2 * Real.exp (2 * (w i : ℝ) * s) :=
      lt_of_lt_of_le hpos_i
        (Finset.single_le_sum (f := fun i : Fin n => (w i : ℝ) ^ 2 * ‖v i‖ ^ 2 * Real.exp (2 * (w i : ℝ) * s))
          (fun i _ => by positivity) (Finset.mem_univ i₀))
    linarith
  have hdiffF : Differentiable ℝ (knFunc w v) := fun s => (hdF s).differentiableAt
  refine ⟨hdF, hdM, hmono, hstrict, ?_, ?_⟩
  · intro s₀
    constructor
    · intro hmin
      have hloc : IsLocalMin (knFunc w v) s₀ :=
        Filter.Eventually.of_forall hmin
      have hz := hloc.deriv_eq_zero
      rw [(hdF s₀).deriv] at hz
      linarith
    · intro hM0 s
      rcases le_total s₀ s with hle | hle
      · have hinc : MonotoneOn (knFunc w v) (Set.Ici s₀) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ici s₀)
            hdiffF.continuous.continuousOn hdiffF.differentiableOn fun t ht => ?_
          rw [(hdF t).deriv]
          have : knMoment w v s₀ ≤ knMoment w v t := hmono (le_of_lt (by simpa [interior_Ici] using ht))
          linarith
        exact hinc (le_refl s₀) hle hle
      · have hdec : AntitoneOn (knFunc w v) (Set.Iic s₀) := by
          refine antitoneOn_of_deriv_nonpos (convex_Iic s₀)
            hdiffF.continuous.continuousOn hdiffF.differentiableOn fun t ht => ?_
          rw [(hdF t).deriv]
          have : knMoment w v t ≤ knMoment w v s₀ := hmono (le_of_lt (by simpa [interior_Iic] using ht))
          linarith
        exact hdec hle (le_refl s₀) hle
  · intro hex s₁ s₂ h1 h2
    exact (hstrict hex).injective (h1.trans h2.symm)
