import OMAStatements.S_mo_275273
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

open OMA.S_mo_275273

private lemma hasDerivAt_radialSol_coord {n : ℕ} (hn : 1 ≤ n) (R g : ℝ)
    (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s => radialSol n R g (Function.update x i s)) (t / (n : ℝ)) t := by
  have hn_ne : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact ne_of_gt this
  set C : ℝ := ((∑ j ∈ Finset.univ.erase i, (x j) ^ 2) - R ^ 2) / (2 * (n : ℝ)) + g - R / (n : ℝ)
  have hfn : (fun s => radialSol n R g (Function.update x i s)) =
      fun s => s ^ 2 / (2 * (n : ℝ)) + C := by
    ext s
    unfold radialSol
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    have hrest : ∑ j ∈ Finset.univ.erase i, (Function.update x i s j) ^ 2 =
        ∑ j ∈ Finset.univ.erase i, (x j) ^ 2 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest]
    dsimp [C]
    ring
  rw [hfn]
  have hd : HasDerivAt (fun s : ℝ => s ^ 2 / (2 * (n : ℝ)) + C)
      (((2 : ℕ) : ℝ) * t ^ (2 - 1) * 1 / (2 * (n : ℝ))) t := by
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / (2 * (n : ℝ)))
        (((2 : ℕ) : ℝ) * t ^ (2 - 1) * 1 / (2 * (n : ℝ))) t :=
      ((hasDerivAt_id t).pow 2).div_const (2 * (n : ℝ))
    exact h1.add_const C
  have hval : t / (n : ℝ) = ((2 : ℕ) : ℝ) * t ^ (2 - 1) * 1 / (2 * (n : ℝ)) := by
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    field_simp [hn_ne]
  rw [hval]
  exact hd

theorem OMA.solution : type_of% @OMA.S_mo_275273.main := by
  intro n R g hn hR
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hR_ne : R ≠ 0 := ne_of_gt hR
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Δu = 1
    intro x
    have hterm : ∀ i : Fin n,
        deriv (fun t => deriv (fun s => radialSol n R g (Function.update x i s)) t) (x i) =
          1 / (n : ℝ) := by
      intro i
      have hd1 : (fun t => deriv (fun s => radialSol n R g (Function.update x i s)) t) =
          fun t => t / (n : ℝ) := by
        ext t
        exact (hasDerivAt_radialSol_coord hn R g x i t).deriv
      rw [hd1]
      exact ((hasDerivAt_id (x i)).div_const (n : ℝ)).deriv
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_ne]
  · -- Part 2: Robin boundary condition ∇u · (x/R) + u = g on ∂B_R
    intro x hx
    have hgrad : ∀ i : Fin n,
        deriv (fun s => radialSol n R g (Function.update x i s)) (x i) * (x i / R) =
          (x i) ^ 2 / ((n : ℝ) * R) := by
      intro i
      rw [(hasDerivAt_radialSol_coord hn R g x i (x i)).deriv]
      ring
    simp_rw [hgrad, ← Finset.sum_div, hx]
    unfold radialSol
    rw [hx, sub_self, zero_div, zero_add]
    field_simp [hn_ne, hR_ne]
    ring
  · -- Part 3: Radial ODE reduction V = κ + u = radialVel
    intro x hx
    unfold radialSol radialVel
    rw [hx, sub_self, zero_div, zero_add]
    ring
  · -- Part 4: Strict shrinking when g < 2 √((n - 1) / n)
    intro hn2 hg r hr
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hamgm : 2 * Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) ≤ ((n : ℝ) - 1) / r + r / (n : ℝ) := by
      have hsq := sq_nonneg (Real.sqrt (((n : ℝ) - 1) / r) - Real.sqrt (r / (n : ℝ)))
      have h1 : Real.sqrt (((n : ℝ) - 1) / r) ^ 2 = ((n : ℝ) - 1) / r :=
        Real.sq_sqrt (by positivity)
      have h2 : Real.sqrt (r / (n : ℝ)) ^ 2 = r / (n : ℝ) :=
        Real.sq_sqrt (by positivity)
      have h3 : Real.sqrt (((n : ℝ) - 1) / r) * Real.sqrt (r / (n : ℝ)) =
          Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1
        have hrne : r ≠ 0 := ne_of_gt hr
        field_simp [hrne, hn_ne]
      nlinarith
    unfold radialVel
    rw [neg_div]
    linarith
  · -- Part 5: Positive equilibrium radius when g ≥ 2 √((n - 1) / n)
    intro hn2 hg
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hsqrt_pos : 0 < Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) :=
      Real.sqrt_pos.mpr (by positivity)
    have hg_pos : 0 < g := by linarith
    have hdisc : 0 ≤ (n : ℝ) ^ 2 * g ^ 2 - 4 * (n : ℝ) * ((n : ℝ) - 1) := by
      have hsq : (2 * Real.sqrt (((n : ℝ) - 1) / (n : ℝ))) ^ 2 ≤ g ^ 2 :=
        pow_le_pow_left₀ (by positivity) hg 2
      have hval : (2 * Real.sqrt (((n : ℝ) - 1) / (n : ℝ))) ^ 2 =
          4 * (((n : ℝ) - 1) / (n : ℝ)) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        norm_num
      rw [hval] at hsq
      have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg (n : ℝ))
      have hsimp : (n : ℝ) ^ 2 * (4 * (((n : ℝ) - 1) / (n : ℝ))) =
          4 * (n : ℝ) * ((n : ℝ) - 1) := by
        field_simp [hn_ne]
      linarith
    set r : ℝ := ((n : ℝ) * g + Real.sqrt ((n : ℝ) ^ 2 * g ^ 2 - 4 * (n : ℝ) * ((n : ℝ) - 1))) / 2
    have hr_pos : 0 < r := by
      dsimp [r]
      have : 0 ≤ Real.sqrt ((n : ℝ) ^ 2 * g ^ 2 - 4 * (n : ℝ) * ((n : ℝ) - 1)) := Real.sqrt_nonneg _
      have : 0 < (n : ℝ) * g := mul_pos hn_pos hg_pos
      linarith
    refine ⟨r, hr_pos, ?_⟩
    unfold radialVel
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hquad : r ^ 2 - (n : ℝ) * g * r + (n : ℝ) * ((n : ℝ) - 1) = 0 := by
      dsimp [r]
      have hsq := Real.sq_sqrt hdisc
      nlinarith
    field_simp [hr_ne, hn_ne]
    nlinarith
