import OMAStatements.S_mo_237137
import Mathlib

open OMA.S_mo_237137

theorem OMA.solution : type_of% @OMA.S_mo_237137.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L₁ L₂ h1 h2
    have hp1 : 0 < L₁ := lt_of_lt_of_le zero_lt_one h1
    have hp2 : 0 < L₂ := lt_of_lt_of_le zero_lt_one h2
    refine ⟨Real.log_one, Real.log_nonneg h1, ?_, Real.log_mul hp1.ne' hp2.ne'⟩
    constructor
    · intro h0
      have := congrArg Real.exp h0
      rwa [Real.exp_log hp1, Real.exp_zero] at this
    · intro heq; rw [heq, Real.log_one]
  · intro X Y Z _ _ _ f g L₁ L₂ h1 h2 hf hg
    have hp1 : 0 < L₁ := lt_of_lt_of_le zero_lt_one h1
    have hp2 : 0 < L₂ := lt_of_lt_of_le zero_lt_one h2
    refine ⟨fun x y => ?_, Real.log_mul hp1.ne' hp2.ne'⟩
    calc dist (g (f x)) (g (f y)) ≤ L₂ * dist (f x) (f y) := hg (f x) (f y)
      _ ≤ L₂ * (L₁ * dist x y) := mul_le_mul_of_nonneg_left (hf x y) hp2.le
      _ = (L₁ * L₂) * dist x y := by ring
  · intro S _
    constructor
    · intro h0; exact ⟨fun x y => dist_eq_zero.mp (h0 x y)⟩
    · intro hsub x y; rw [Subsingleton.elim x y, dist_self]
  · intro ε hε
    refine ⟨Real.exp (-ε), Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith), ?_⟩
    intro δ hgt hle
    have hδpos : 0 < δ := lt_trans (Real.exp_pos _) hgt
    have hlog_gt : -ε < Real.log δ := by
      have := Real.log_lt_log (Real.exp_pos _) hgt
      rwa [Real.log_exp] at this
    have hlog_le : Real.log δ ≤ 0 := Real.log_nonpos hδpos.le hle
    rw [abs_of_nonpos hlog_le]
    linarith
