import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3
import Mathlib

/-! Dyadic transfer for the actual Erdős progression-free extremal function.
The reduction R3 of @mucoucah supplies monotonicity and subadditivity. -/

namespace Erdos142Dyadic

open Asymptotics Erdos142 Filter OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- The lower dyadic endpoint controls every positive length within a factor of two. -/
theorem dyadic_sandwich {k N : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N) :
    r k (2 ^ Nat.log 2 N) ≤ r k N ∧ r k N ≤ 2 * r k (2 ^ Nat.log 2 N) := by
  have h₁ := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  rw [pow_succ] at h₂
  refine ⟨r_mono hk h₁, ?_⟩
  calc
    r k N ≤ r k (2 ^ Nat.log 2 N + 2 ^ Nat.log 2 N) := r_mono hk (by omega)
    _ ≤ r k (2 ^ Nat.log 2 N) + r k (2 ^ Nat.log 2 N) := r_add_le hk _ _
    _ = _ := by omega

private theorem log_two_atTop : Tendsto (Nat.log 2) atTop atTop := by
  apply tendsto_atTop.2
  intro j
  filter_upwards [eventually_ge_atTop (2 ^ j)] with N hN
  exact Nat.le_log_of_pow_le (by decide) hN

private theorem pow_two_atTop : Tendsto (fun j : ℕ => 2 ^ j : ℕ → ℕ) atTop atTop := by
  apply tendsto_atTop.2
  intro N
  filter_upwards [eventually_ge_atTop N] with j hj
  exact hj.trans Nat.lt_two_pow_self.le

/-- Replacing a length by its preceding power of two preserves its growth order. -/
theorem isTheta_dyadic_step {k : ℕ} (hk : 2 ≤ k) :
    (fun N : ℕ => (r k N : ℝ)) =Θ[atTop]
      (fun N : ℕ => (r k (2 ^ Nat.log 2 N) : ℝ)) := by
  constructor
  · refine isBigO_iff.mpr ⟨2, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with N hN
    simp only [Real.norm_natCast]
    exact_mod_cast (dyadic_sandwich hk hN).2
  · refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with N hN
    simp only [Real.norm_natCast, one_mul]
    exact_mod_cast (dyadic_sandwich hk hN).1

/-- A dyadic profile of any shape is a Theta candidate on all lengths exactly when
it gives the right order on the dyadic subsequence. -/
theorem isTheta_iff_dyadic {k : ℕ} (hk : 2 ≤ k) (g : ℕ → ℝ) :
    ((fun N : ℕ => (r k N : ℝ)) =Θ[atTop] (fun N : ℕ => g (Nat.log 2 N))) ↔
      ((fun j : ℕ => (r k (2 ^ j) : ℝ)) =Θ[atTop] g) := by
  constructor
  · intro h
    constructor
    · simpa only [Function.comp_def, Nat.log_pow (by decide : 1 < 2)] using
        h.1.comp_tendsto pow_two_atTop
    · simpa only [Function.comp_def, Nat.log_pow (by decide : 1 < 2)] using
        h.2.comp_tendsto pow_two_atTop
  · intro h
    exact (isTheta_dyadic_step hk).trans
      ⟨h.1.comp_tendsto log_two_atTop, h.2.comp_tendsto log_two_atTop⟩

/-- Two eventual pointwise bounds with positive constants on the dyadic subsequence suffice.
No monotonicity or regularity of the proposed profile is required. -/
theorem isTheta_of_dyadic_bounds {k : ℕ} (hk : 2 ≤ k) (g : ℕ → ℝ)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (h : ∀ᶠ j in atTop, c * g j ≤ (r k (2 ^ j) : ℝ) ∧
                         (r k (2 ^ j) : ℝ) ≤ C * g j) :
    (fun N : ℕ => (r k N : ℝ)) =Θ[atTop] (fun N : ℕ => g (Nat.log 2 N)) := by
  apply (isTheta_iff_dyadic hk g).2
  have nonneg (j : ℕ) (hj : (r k (2 ^ j) : ℝ) ≤ C * g j) : 0 ≤ g j := by
    have hprod : 0 ≤ C * g j := (Nat.cast_nonneg _).trans hj
    exact nonneg_of_mul_nonneg_right hprod hC
  constructor
  · refine isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [h] with j hj
    simpa only [Real.norm_natCast, Real.norm_of_nonneg (nonneg j hj.2)] using hj.2
  · refine isBigO_iff.mpr ⟨c⁻¹, ?_⟩
    filter_upwards [h] with j hj
    simp only [Real.norm_natCast, Real.norm_of_nonneg (nonneg j hj.2)]
    calc
      g j = c⁻¹ * (c * g j) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hj.1 (inv_nonneg.mpr hc.le)

end Erdos142Dyadic
