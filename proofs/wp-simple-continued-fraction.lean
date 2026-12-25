import OMAStatements.S_wp_simple_continued_fraction
import Mathlib

private lemma step_props (n : ℕ) :
    let p := (OMA.S_wp_simple_continued_fraction.pair n).1
    let q := (OMA.S_wp_simple_continued_fraction.pair n).2
    0 < p ∧ 0 < q ∧
      OMA.S_wp_simple_continued_fraction.convergent n = (p : ℝ) / (q : ℝ) ∧
      p ^ 2 - 2 * q ^ 2 = (-1 : ℤ) ^ (n + 1) := by
  induction n with
  | zero =>
    simp [OMA.S_wp_simple_continued_fraction.pair, OMA.S_wp_simple_continued_fraction.convergent]
  | succ m ih =>
    rcases ih with ⟨hp, hq, hconv, hpell⟩
    set p := (OMA.S_wp_simple_continued_fraction.pair m).1
    set q := (OMA.S_wp_simple_continued_fraction.pair m).2
    change 0 < p + 2 * q ∧ 0 < p + q ∧
      1 + 1 / (OMA.S_wp_simple_continued_fraction.convergent m + 1) =
        ((p + 2 * q : ℤ) : ℝ) / ((p + q : ℤ) : ℝ) ∧
      (p + 2 * q) ^ 2 - 2 * (p + q) ^ 2 = (-1 : ℤ) ^ (m + 1 + 1)
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [hconv]
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have hpqR : (0 : ℝ) < (p : ℝ) + (q : ℝ) := by exact_mod_cast (by omega : 0 < p + q)
      push_cast
      field_simp [hqR.ne', hpqR.ne']
      ring
    · rw [pow_succ (-1 : ℤ) (m + 1), ← hpell]
      ring

theorem OMA.solution : type_of% @OMA.S_wp_simple_continued_fraction.main := by
  intro n
  rcases step_props n with ⟨hp, hq, hconv, hpell⟩
  set p := (OMA.S_wp_simple_continued_fraction.pair n).1
  set q := (OMA.S_wp_simple_continued_fraction.pair n).2
  refine ⟨hp, hq, hconv, hpell, ?_⟩
  rw [hconv]
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : (p : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2 = (-1 : ℝ) ^ (n + 1) := by exact_mod_cast hpell
  have habs_sq : |(p : ℝ) - (q : ℝ) * Real.sqrt 2| * ((p : ℝ) + (q : ℝ) * Real.sqrt 2) = 1 := by
    have hsum_pos : 0 < (p : ℝ) + (q : ℝ) * Real.sqrt 2 := by positivity
    rw [← abs_of_pos hsum_pos, ← abs_mul]
    have hdiff : ((p : ℝ) - (q : ℝ) * Real.sqrt 2) * ((p : ℝ) + (q : ℝ) * Real.sqrt 2) =
        (-1 : ℝ) ^ (n + 1) := by
      nlinarith [hs2, hsq]
    rw [hdiff, abs_pow, abs_neg, abs_one, one_pow]
  have hgt : (q : ℝ) ^ 2 < (q : ℝ) * ((p : ℝ) + (q : ℝ) * Real.sqrt 2) := by
    have h1 : 1 < Real.sqrt 2 := by nlinarith [hs2, hs_pos]
    nlinarith [hqR, hpR]
  have hsub : |(p : ℝ) / (q : ℝ) - Real.sqrt 2| =
      |(p : ℝ) - (q : ℝ) * Real.sqrt 2| / (q : ℝ) := by
    rw [show (p : ℝ) / (q : ℝ) - Real.sqrt 2 = ((p : ℝ) - (q : ℝ) * Real.sqrt 2) / (q : ℝ) by
      field_simp [hqR.ne']]
    rw [abs_div, abs_of_pos hqR]
  rw [hsub]
  have hsum_pos : 0 < (p : ℝ) + (q : ℝ) * Real.sqrt 2 := by positivity
  have hnum : |(p : ℝ) - (q : ℝ) * Real.sqrt 2| = 1 / ((p : ℝ) + (q : ℝ) * Real.sqrt 2) := by
    field_simp [hsum_pos.ne']
    linarith [habs_sq]
  rw [hnum, div_div]
  exact one_div_lt_one_div_of_lt (sq_pos_of_pos hqR) (by linarith [hgt])
