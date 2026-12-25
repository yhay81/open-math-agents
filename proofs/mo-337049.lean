import OMAStatements.S_mo_337049
import Mathlib

open OMA.S_mo_337049

theorem OMA.solution : type_of% @OMA.S_mo_337049.main := by
  intro V W _ _ _ _ X
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hnd B ω B' ω'
    constructor
    · intro h
      constructor
      · apply sub_eq_zero.mp
        apply hnd
        intro E
        have hre := congrArg Complex.re (h 0 E 0)
        simp only [Z, zero_div, zero_mul, sub_zero] at hre
        rw [map_sub, sub_eq_zero]
        exact hre
      · apply sub_eq_zero.mp
        apply hnd
        intro E
        have him := congrArg Complex.im (h 0 E 0)
        simp only [Z, zero_mul, sub_zero] at him
        rw [map_sub, sub_eq_zero]
        exact him
    · rintro ⟨hB, hω⟩ r D s
      simp only [Z, X.restrict, hB, hω]
  · intro B ω x y r D s
    simp only [Z, X.restrict]
    simp only [map_add, map_smul, X.fibre, smul_zero, add_zero]
  · intro hfd hF
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker X.ρ) :=
      Module.finrank_pos_iff.mpr ⟨⟨X.F, X.fibre⟩, 0, by intro h; exact hF (congrArg Subtype.val h)⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker X.ρ
    omega
  · intro B ω r D s hω hr hm him
    simp only [Z, X.restrict] at him ⊢
    simp only [mukaiSq] at hm
    have hH : 0 < X.Q (X.ρ ω) (X.ρ ω) := by
      have := X.restrict ω ω; linarith
    have horth : X.Q (X.ρ ω) (D - r • X.ρ B) = 0 := by
      rw [map_sub, map_smul, smul_eq_mul, X.symm (X.ρ ω) D, X.symm (X.ρ ω) (X.ρ B)]
      linarith
    have hneg : X.Q (D - r • X.ρ B) (D - r • X.ρ B) ≤ 0 := X.hodge (X.ρ ω) _ hH horth
    have hexp : X.Q (D - r • X.ρ B) (D - r • X.ρ B) =
        X.Q D D - 2 * r * X.Q D (X.ρ B) + r ^ 2 * X.Q (X.ρ B) (X.ρ B) := by
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [X.symm (X.ρ B) D]
      ring
    have hω' : 2 < X.Q (X.ρ ω) (X.ρ ω) := by rw [← X.restrict ω ω]; exact hω
    nlinarith [sq_nonneg (r - 1)]
  · intro B ω s hm
    simp only [mukaiSq] at hm
    apply Complex.ext
    · simp only [Z, X.restrict, Complex.ofReal_re]
      linarith
    · simp only [Z, X.restrict, Complex.ofReal_im, one_mul, sub_self]
