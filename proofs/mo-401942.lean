import OMAStatements.S_mo_401942
import Mathlib

open OMA.S_mo_401942

theorem OMA.solution : type_of% @OMA.S_mo_401942.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q
    refine ⟨?_, ?_⟩
    · rw [Real.le_sqrt (by norm_num) (by nlinarith [sq_nonneg p, sq_nonneg q])]
      nlinarith [sq_nonneg p, sq_nonneg q]
    · constructor
      · intro h
        have hsq : 1 + p ^ 2 + q ^ 2 = 1 := by
          have := congrArg (fun r : ℝ => r ^ 2) h
          rw [Real.sq_sqrt (by nlinarith [sq_nonneg p, sq_nonneg q]), one_pow] at this
          exact this
        exact ⟨by nlinarith [sq_nonneg p, sq_nonneg q], by nlinarith [sq_nonneg p, sq_nonneg q]⟩
      · rintro ⟨rfl, rfl⟩; norm_num
  · intro p q hlt
    refine ⟨?_, ?_⟩
    · rw [Real.sqrt_le_left (by norm_num)]
      nlinarith [sq_nonneg p, sq_nonneg q]
    · constructor
      · intro h
        have hsq : 1 - p ^ 2 - q ^ 2 = 1 := by
          have := congrArg (fun r : ℝ => r ^ 2) h
          rw [Real.sq_sqrt (by linarith), one_pow] at this
          exact this
        exact ⟨by nlinarith [sq_nonneg p, sq_nonneg q], by nlinarith [sq_nonneg p, sq_nonneg q]⟩
      · rintro ⟨rfl, rfl⟩; norm_num
  · intro p q dp dq t
    have hE1 : ∀ s : ℝ, HasDerivAt (fun u : ℝ => 1 + (p + u * dp) ^ 2 + (q + u * dq) ^ 2)
        (2 * (p + s * dp) * dp + 2 * (q + s * dq) * dq) s := fun s => by
      have hp : HasDerivAt (fun u : ℝ => p + u * dp) dp s :=
        ((hasDerivAt_const s p).add ((hasDerivAt_id s).mul_const dp)).congr_deriv (by ring)
      have hq : HasDerivAt (fun u : ℝ => q + u * dq) dq s :=
        ((hasDerivAt_const s q).add ((hasDerivAt_id s).mul_const dq)).congr_deriv (by ring)
      have h := ((hasDerivAt_const s (1 : ℝ)).add (hp.pow 2)).add (hq.pow 2)
      refine h.congr_deriv ?_
      ring
    have hL1 : ∀ s : ℝ, HasDerivAt (fun u : ℝ => 1 - (p + u * dp) ^ 2 - (q + u * dq) ^ 2)
        (-(2 * (p + s * dp) * dp + 2 * (q + s * dq) * dq)) s := fun s => by
      have hp : HasDerivAt (fun u : ℝ => p + u * dp) dp s :=
        ((hasDerivAt_const s p).add ((hasDerivAt_id s).mul_const dp)).congr_deriv (by ring)
      have hq : HasDerivAt (fun u : ℝ => q + u * dq) dq s :=
        ((hasDerivAt_const s q).add ((hasDerivAt_id s).mul_const dq)).congr_deriv (by ring)
      have h := ((hasDerivAt_const s (1 : ℝ)).sub (hp.pow 2)).sub (hq.pow 2)
      refine h.congr_deriv ?_
      ring
    have hEeq : (fun s : ℝ => deriv (fun u : ℝ => 1 + (p + u * dp) ^ 2 + (q + u * dq) ^ 2) s) =
        (fun s : ℝ => 2 * (p + s * dp) * dp + 2 * (q + s * dq) * dq) :=
      funext fun s => (hE1 s).deriv
    have hLeq : (fun s : ℝ => deriv (fun u : ℝ => 1 - (p + u * dp) ^ 2 - (q + u * dq) ^ 2) s) =
        (fun s : ℝ => -(2 * (p + s * dp) * dp + 2 * (q + s * dq) * dq)) :=
      funext fun s => (hL1 s).deriv
    rw [hEeq, hLeq]
    have hdE : HasDerivAt (fun s : ℝ => 2 * (p + s * dp) * dp + 2 * (q + s * dq) * dq)
        (2 * (dp ^ 2 + dq ^ 2)) t := by
      have hp : HasDerivAt (fun s : ℝ => 2 * (p + s * dp) * dp) (2 * dp * dp) t := by
        have h1 : HasDerivAt (fun s : ℝ => p + s * dp) dp t :=
          ((hasDerivAt_const t p).add ((hasDerivAt_id t).mul_const dp)).congr_deriv (by ring)
        exact ((h1.const_mul 2).mul_const dp).congr_deriv (by ring)
      have hq : HasDerivAt (fun s : ℝ => 2 * (q + s * dq) * dq) (2 * dq * dq) t := by
        have h1 : HasDerivAt (fun s : ℝ => q + s * dq) dq t :=
          ((hasDerivAt_const t q).add ((hasDerivAt_id t).mul_const dq)).congr_deriv (by ring)
        exact ((h1.const_mul 2).mul_const dq).congr_deriv (by ring)
      exact (hp.add hq).congr_deriv (by ring)
    exact ⟨hdE, hdE.neg.congr_deriv (by ring)⟩
  · intro θ x y z
    have hcs : Real.cosh θ ^ 2 - Real.sinh θ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq θ
    refine ⟨hcs, ?_, ?_⟩
    · have h1 : deriv Real.cosh = Real.sinh := Real.deriv_cosh
      rw [h1, Real.deriv_sinh]
    · unfold minkQ
      nlinarith [hcs]
