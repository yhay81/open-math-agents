import OMAStatements.S_mo_387402
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Proof of the integrated energy identity, sphere characterization, sharp a priori bound, and
coclosed rigidity for `mo-387402`:
1. If `n = 2` or `η = 0`, either the prefactor `(n - 2)/(2(n - 1))` or `dg - (dg + η)` vanishes.
2. For `n ≥ 3`, `(n - 2)/(2(n - 1)) > 0`, so `⟪df, df - (dg + η)⟫ = 0`; with `⟪df, η⟫ = 0` this
   gives `‖df‖² = ⟪df, dg⟫`.
3. Expanding `‖df - (1/2) • dg‖² = ‖df‖² - ⟪df, dg⟫ + (1/4) ‖dg‖² = ((1/2) ‖dg‖)²` gives the
   sphere identity; Cauchy-Schwarz (`real_inner_le_norm`) gives `‖df‖ ≤ ‖dg‖`; expanding
   `‖df - dg‖² = ‖dg‖² - ‖df‖²` gives `‖df‖ = ‖dg‖ ↔ df = dg`; setting `dg = 0` forces `df = 0`.
-/

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_387402.main := by
  intro E _ _ n df dg η
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl)
    · norm_num
    · simp
  · intro hn horth hpde
    have hn_cast : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hcoeff_pos : 0 < ((n : ℝ) - 2) / (2 * ((n : ℝ) - 1)) := by
      apply div_pos <;> linarith
    have hinner_zero : ⟪df, df - (dg + η)⟫_ℝ = 0 :=
      (mul_eq_zero.mp hpde).resolve_left (ne_of_gt hcoeff_pos)
    have henergy : ‖df‖ ^ 2 = ⟪df, dg⟫_ℝ := by
      rw [inner_sub_right, inner_add_right, horth, add_zero, real_inner_self_eq_norm_sq] at hinner_zero
      linarith
    have hsphere : ‖df - (1 / 2 : ℝ) • dg‖ = (1 / 2 : ℝ) * ‖dg‖ := by
      have hsq : ‖df - (1 / 2 : ℝ) • dg‖ ^ 2 = ((1 / 2 : ℝ) * ‖dg‖) ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), henergy]
        ring
      have h1 : 0 ≤ ‖df - (1 / 2 : ℝ) • dg‖ := norm_nonneg _
      have h2 : 0 ≤ (1 / 2 : ℝ) * ‖dg‖ := by positivity
      nlinarith
    have hle : ‖df‖ ≤ ‖dg‖ := by
      have hcs : ⟪df, dg⟫_ℝ ≤ ‖df‖ * ‖dg‖ := real_inner_le_norm df dg
      have h1 : ‖df‖ ^ 2 ≤ ‖df‖ * ‖dg‖ := henergy ▸ hcs
      by_cases h0 : ‖df‖ = 0
      · rw [h0]; exact norm_nonneg dg
      · have hpos : 0 < ‖df‖ := lt_of_le_of_ne (norm_nonneg df) (Ne.symm h0)
        nlinarith
    have heq_iff : ‖df‖ = ‖dg‖ ↔ df = dg := by
      constructor
      · intro hnorm
        have hdiff_sq : ‖df - dg‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, ← henergy, hnorm]
          ring
        have hdiff0 : ‖df - dg‖ = 0 := sq_eq_zero_iff.mp hdiff_sq
        exact sub_eq_zero.mp (norm_eq_zero.mp hdiff0)
      · intro h
        rw [h]
    have hrigid : dg = 0 → df = 0 := by
      intro hdg
      rw [hdg, norm_zero] at hle
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg df))
    exact ⟨henergy, hsphere, hle, heq_iff, hrigid⟩
