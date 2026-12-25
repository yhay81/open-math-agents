import OMAStatements.S_mo_251368
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_251368.main := by
  have hlow : ∀ m : ℕ, Real.log (m + 1 : ℝ) ≤ (harmonic m : ℝ) := by
    intro m
    induction m with
    | zero => simp [harmonic]
    | succ k ih =>
      have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      have hk2 : (0 : ℝ) < (k + 2 : ℝ) := by positivity
      have hstep : Real.log (k + 2 : ℝ) - Real.log (k + 1 : ℝ) ≤ 1 / (k + 1 : ℝ) := by
        rw [← Real.log_div hk2.ne' hk1.ne']
        have h1 : Real.log ((k + 2 : ℝ) / (k + 1 : ℝ)) ≤ (k + 2 : ℝ) / (k + 1 : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hk2 hk1)
        have h2 : (k + 2 : ℝ) / (k + 1 : ℝ) - 1 = 1 / (k + 1 : ℝ) := by
          field_simp [hk1.ne']
          ring
        linarith
      have hh : (harmonic (k + 1) : ℝ) = (harmonic k : ℝ) + 1 / (k + 1 : ℝ) := by
        simp [harmonic_succ]
      have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k + 2 : ℝ) := by push_cast; ring
      rw [hcast, hh]
      linarith
  have hhigh : ∀ m : ℕ, 1 ≤ m → (harmonic m : ℝ) ≤ 1 + Real.log (m : ℝ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp [harmonic]
    | succ k hk ih =>
      have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      have hstep : 1 / (k + 1 : ℝ) ≤ Real.log (k + 1 : ℝ) - Real.log (k : ℝ) := by
        have h1 : Real.log ((k : ℝ) / (k + 1 : ℝ)) ≤ (k : ℝ) / (k + 1 : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hk0 hk1)
        rw [Real.log_div hk0.ne' hk1.ne'] at h1
        have h2 : (k : ℝ) / (k + 1 : ℝ) - 1 = -(1 / (k + 1 : ℝ)) := by
          field_simp [hk1.ne']
          ring
        linarith
      have hh : (harmonic (k + 1) : ℝ) = (harmonic k : ℝ) + 1 / (k + 1 : ℝ) := by
        simp [harmonic_succ]
      rw [hh]
      push_cast
      linarith
  intro z hz
  constructor
  · intro hsum
    by_contra hge
    push Not at hge
    set c : ℝ := -Real.log z
    have hcle : c ≤ 1 := by
      have : -1 ≤ Real.log z := by
        rw [← Real.log_exp (-1)]
        exact Real.log_le_log (Real.exp_pos _) hge
      linarith
    have hbound : ∀ n : ℕ, Real.exp (-max c 0) / (n + 1 : ℝ) ≤ z ^ (((harmonic (n + 1) : ℚ)) : ℝ) := by
      intro n
      have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hnn : 0 ≤ Real.log (n + 1 : ℝ) := Real.log_nonneg hn1
      have hHnn : 0 ≤ ((harmonic (n + 1) : ℚ) : ℝ) := by
        have := hlow (n + 1)
        have hlog : 0 ≤ Real.log ((n + 1 : ℕ) + 1 : ℝ) :=
          Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)])
        linarith
      rw [Real.rpow_def_of_pos hz]
      have hlogz : Real.log z = -c := by simp [c]
      rw [hlogz]
      have harg : -max c 0 - Real.log (n + 1 : ℝ) ≤ -c * ((harmonic (n + 1) : ℚ) : ℝ) := by
        have hh := hhigh (n + 1) (Nat.succ_pos n)
        push_cast at hh
        have h1 : -max c 0 * ((harmonic (n + 1) : ℚ) : ℝ) ≤ -c * ((harmonic (n + 1) : ℚ) : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hHnn
          linarith [le_max_left c 0]
        have h2 : -max c 0 * (1 + Real.log (n + 1 : ℝ)) ≤ -max c 0 * ((harmonic (n + 1) : ℚ) : ℝ) := by
          apply mul_le_mul_of_nonpos_left hh (by linarith [le_max_right c 0])
        have h3 : max c 0 ≤ 1 := max_le hcle (by norm_num)
        nlinarith
      calc Real.exp (-max c 0) / (n + 1 : ℝ)
          = Real.exp (-max c 0) / Real.exp (Real.log (n + 1 : ℝ)) := by
              rw [Real.exp_log (by positivity)]
        _ = Real.exp (-max c 0 - Real.log (n + 1 : ℝ)) := by rw [← Real.exp_sub]
        _ ≤ Real.exp (-c * ((harmonic (n + 1) : ℚ) : ℝ)) := Real.exp_le_exp.mpr harg
    have hdiv : Summable (fun n : ℕ => Real.exp (-max c 0) / (n + 1 : ℝ)) :=
      Summable.of_nonneg_of_le (fun n => by positivity) hbound hsum
    have hharm : Summable (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) := by
      have h := hdiv.mul_left (Real.exp (max c 0))
      refine h.congr fun n => ?_
      rw [← mul_div_assoc, ← Real.exp_add]
      simp
    have hnat : Summable (fun n : ℕ => (n : ℝ)⁻¹) := by
      rw [← summable_nat_add_iff 1]
      refine hharm.congr fun n => ?_
      push_cast
      rw [one_div]
    exact Real.not_summable_natCast_inv hnat
  · intro hlt
    set c : ℝ := -Real.log z
    have hclt : 1 < c := by
      have : Real.log z < -1 := by
        rw [← Real.log_exp (-1)]
        exact Real.log_lt_log hz hlt
      linarith
    have hp : Summable (fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ (-c)) := by
      have h : Summable (fun n : ℕ => ((n : ℝ) ^ c)⁻¹) := Real.summable_nat_rpow_inv.mpr hclt
      rw [← summable_nat_add_iff 2] at h
      exact h.congr fun n => (Real.rpow_neg (by positivity) c).symm
    refine Summable.of_nonneg_of_le (fun n => (Real.rpow_pos_of_pos hz _).le) (fun n => ?_) hp
    have hlogz : Real.log z = -c := by simp [c]
    rw [Real.rpow_def_of_pos hz, hlogz, Real.rpow_def_of_pos (by positivity)]
    apply Real.exp_le_exp.mpr
    have hh := hlow (n + 1)
    have hcast : ((n + 1 : ℕ) : ℝ) + 1 = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast] at hh
    nlinarith
