import OMAStatements.S_mo_451266
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

theorem OMA.solution : type_of% @OMA.S_mo_451266.main := by
  intro A _ _ _ _ _ _ V B hstar hanti
  have hsq : ∀ a ∈ V, a * a = ((B a a : ℝ) : ℂ) • (1 : A) := by
    intro a ha
    have h2 := hanti a ha a ha
    have hmul : ((2 : ℂ)⁻¹) • (a * a + a * a) = ((2 : ℂ)⁻¹) • (((2 * B a a : ℝ) : ℂ) • (1 : A)) :=
      congrArg (fun x : A => ((2 : ℂ)⁻¹) • x) h2
    have hlhs : ((2 : ℂ)⁻¹) • (a * a + a * a) = a * a := by
      rw [← two_smul ℂ (a * a), smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
    have hrhs : ((2 : ℂ)⁻¹) • (((2 * B a a : ℝ) : ℂ) • (1 : A)) = ((B a a : ℝ) : ℂ) • (1 : A) := by
      rw [smul_smul, Complex.ofReal_mul, Complex.ofReal_ofNat, ← mul_assoc,
        inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul]
    rw [hlhs, hrhs] at hmul
    exact hmul
  have hnonneg : ∀ a ∈ V, 0 ≤ B a a := by
    intro a ha
    by_contra hlt
    push Not at hlt
    set r : ℝ := Real.sqrt (-B a a)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hlt)
    have hr_sq : r ^ 2 = -B a a := Real.sq_sqrt (le_of_lt (neg_pos.mpr hlt))
    set z : ℂ := (r : ℂ) * Complex.I
    set x : A := a + z • (1 : A)
    have hstar_x : star x = a - z • (1 : A) := by
      dsimp only [x, z]
      rw [star_add, hstar a ha, star_smul, star_one, star_mul', Complex.star_def,
        Complex.conj_I, Complex.conj_ofReal]
      rw [mul_neg, neg_smul, sub_eq_add_neg]
    have hprod : star x * x = 0 := by
      rw [hstar_x]
      dsimp only [x]
      rw [sub_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
        one_mul, mul_one, mul_smul_comm, mul_one, hsq a ha, smul_smul]
      have hz2 : z * z = ((B a a : ℝ) : ℂ) := by
        dsimp only [z]
        have h1 : (r : ℂ) ^ 2 = ((-B a a : ℝ) : ℂ) := by exact_mod_cast hr_sq
        calc (r : ℂ) * Complex.I * ((r : ℂ) * Complex.I)
            = (r : ℂ) ^ 2 * (Complex.I * Complex.I) := by ring
          _ = ((-B a a : ℝ) : ℂ) * (-1) := by rw [h1, Complex.I_mul_I]
          _ = ((B a a : ℝ) : ℂ) := by simp
      rw [hz2]
      abel
    have hx_norm : ‖x‖ = 0 := by
      have hnsq : ‖x‖ * ‖x‖ = 0 := by
        rw [← CStarRing.norm_star_mul_self, hprod, norm_zero]
      exact mul_self_eq_zero.mp hnsq
    have hx0 : x = 0 := norm_eq_zero.mp hx_norm
    have ha_neg : a = -z • (1 : A) := by
      have : a + z • (1 : A) = 0 := hx0
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left this
    have ha_pos : a = z • (1 : A) := by
      have hst : star x = 0 := by rw [hx0, star_zero]
      rw [hstar_x] at hst
      exact sub_eq_zero.mp hst
    have h2z : (2 * z) • (1 : A) = 0 := by
      calc (2 * z) • (1 : A) = z • (1 : A) + z • (1 : A) := by rw [two_mul, add_smul]
        _ = z • (1 : A) + a := by rw [← ha_pos]
        _ = z • (1 : A) + (-z • (1 : A)) := by rw [ha_neg]
        _ = 0 := by rw [neg_smul, add_neg_cancel]
    have h2z_ne : (2 * z : ℂ) ≠ 0 := by
      dsimp only [z]
      refine mul_ne_zero (by norm_num) (mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)) Complex.I_ne_zero)
    have h10 : (1 : A) = 0 := (smul_eq_zero.mp h2z).resolve_left h2z_ne
    exact one_ne_zero h10
  have hnorm_sq : ∀ a ∈ V, ‖a‖ ^ 2 = B a a := by
    intro a ha
    have h1 : ‖a‖ ^ 2 = ‖a * a‖ := by
      rw [sq, ← CStarRing.norm_star_mul_self, hstar a ha]
    rw [h1, hsq a ha, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hnonneg a ha), norm_one, mul_one]
  refine ⟨hsq, ?_, ?_⟩
  · intro a ha
    refine ⟨hnonneg a ha, hnorm_sq a ha, ?_⟩
    rw [← hnorm_sq a ha]
    constructor
    · intro h
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    · intro h
      rw [h, norm_zero, zero_pow (by norm_num)]
  · intro a ha b hb
    have hadd : a + b ∈ V := V.add_mem ha hb
    have hsub : a - b ∈ V := V.sub_mem ha hb
    have hsum_sq : (a + b) * (a + b) + (a - b) * (a - b) = 2 • (a * a) + 2 • (b * b) := by
      rw [add_mul, mul_add, mul_add, sub_mul, mul_sub, mul_sub, two_smul, two_smul]
      abel
    rw [hsq (a + b) hadd, hsq (a - b) hsub, hsq a ha, hsq b hb] at hsum_sq
    have hscalar : (((B (a + b) (a + b) + B (a - b) (a - b) : ℝ) : ℂ) -
        ((2 * B a a + 2 * B b b : ℝ) : ℂ)) • (1 : A) = 0 := by
      rw [sub_smul, Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul,
        Complex.ofReal_ofNat, add_smul, add_smul]
      have h2a : ((2 : ℂ) * ((B a a : ℝ) : ℂ)) • (1 : A) = 2 • (((B a a : ℝ) : ℂ) • (1 : A)) := by
        rw [two_mul, add_smul, two_smul]
      have h2b : ((2 : ℂ) * ((B b b : ℝ) : ℂ)) • (1 : A) = 2 • (((B b b : ℝ) : ℂ) • (1 : A)) := by
        rw [two_mul, add_smul, two_smul]
      rw [h2a, h2b, hsum_sq, sub_self]
    have hcz : (((B (a + b) (a + b) + B (a - b) (a - b) : ℝ) : ℂ) -
        ((2 * B a a + 2 * B b b : ℝ) : ℂ)) = 0 :=
      (smul_eq_zero.mp hscalar).resolve_right one_ne_zero
    have hreal : B (a + b) (a + b) + B (a - b) (a - b) = 2 * B a a + 2 * B b b := by
      exact Complex.ofReal_injective (sub_eq_zero.mp hcz)
    rw [hnorm_sq (a + b) hadd, hnorm_sq (a - b) hsub, hnorm_sq a ha, hnorm_sq b hb]
    exact hreal
