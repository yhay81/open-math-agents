import OMAStatements.S_mo_201269
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_201269

private lemma omega3_pow_three : omega3 ^ 3 = 1 := by
  simp only [omega3, ← Complex.exp_nat_mul]
  have h : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma omega3_ne_one : omega3 ≠ 1 := by
  intro h
  have him : omega3.im = (1 : ℂ).im := congrArg Complex.im h
  have h1 : omega3.im = Real.sin (2 * Real.pi / 3) := by
    have heq : 2 * Real.pi * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [omega3, heq, Complex.exp_ofReal_mul_I_im]
  have hpos : 0 < Real.sin (2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  rw [h1, Complex.one_im] at him
  linarith

private lemma omega3_sum_zero : 1 + omega3 + omega3 ^ 2 = 0 := by
  have h : (omega3 - 1) * (1 + omega3 + omega3 ^ 2) = 0 := by
    linear_combination omega3_pow_three
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr omega3_ne_one)

private lemma star_omega3 : star omega3 = omega3 ^ 2 := by
  have hmul : omega3 * star omega3 = 1 := by
    have heq : 2 * Real.pi * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [omega3, heq]
    change Complex.exp _ * starRingEnd ℂ (Complex.exp _) = 1
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    have h0 : ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I +
        ((2 * Real.pi / 3 : ℝ) : ℂ) * (-Complex.I) = 0 := by ring
    rw [h0, Complex.exp_zero]
  have h3 := omega3_pow_three
  have hne : omega3 ≠ 0 := Complex.exp_ne_zero _
  apply mul_left_cancel₀ hne
  rw [hmul]
  linear_combination -h3

private lemma omega3_mul_star (a b : ZMod 3) :
    omega3 ^ a.val * star (omega3 ^ b.val) = omega3 ^ (a - b).val := by
  have hs : star omega3 = omega3 ^ 2 := star_omega3
  have h3 : omega3 ^ 3 = 1 := omega3_pow_three
  have hstar : star (omega3 ^ b.val) = (omega3 ^ 2) ^ b.val := by rw [star_pow, hs]
  rw [hstar, ← pow_mul, ← pow_add]
  have hmod : (a.val + 2 * b.val) % 3 = (a - b).val := by
    fin_cases a <;> fin_cases b <;> decide
  rw [← hmod]
  have hdiv : a.val + 2 * b.val = 3 * ((a.val + 2 * b.val) / 3) + (a.val + 2 * b.val) % 3 :=
    (Nat.div_add_mod _ 3).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul, h3, one_pow, one_mul]

private lemma sum_zmod3_omega3 (a : ZMod 3) :
    ∑ t : ZMod 3, omega3 ^ (t * a).val = if a = 0 then (3 : ℂ) else 0 := by
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have hsum : ∀ f : ZMod 3 → ℂ, ∑ t : ZMod 3, f t = f 0 + f 1 + f 2 := by
    intro f
    rw [huniv]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
      Finset.mem_singleton, show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
      show (1 : ZMod 3) ≠ 2 by decide, or_self, not_false_eq_true]
    ring
  rw [hsum]
  have hs := omega3_sum_zero
  fin_cases a
  · have hv0 : ((0 : ZMod 3) * 0).val = 0 := by decide
    have hv1 : ((1 : ZMod 3) * 0).val = 0 := by decide
    have hv2 : ((2 : ZMod 3) * 0).val = 0 := by decide
    simp only [Fin.zero_eta, Fin.isValue]
    change omega3 ^ ((0 : ZMod 3) * 0).val + omega3 ^ ((1 : ZMod 3) * 0).val +
        omega3 ^ ((2 : ZMod 3) * 0).val = if (0 : ZMod 3) = 0 then 3 else 0
    rw [hv0, hv1, hv2, if_pos rfl]
    norm_num
  · have hv0 : ((0 : ZMod 3) * 1).val = 0 := by decide
    have hv1 : ((1 : ZMod 3) * 1).val = 1 := by decide
    have hv2 : ((2 : ZMod 3) * 1).val = 2 := by decide
    have hne : (1 : ZMod 3) ≠ 0 := by decide
    change omega3 ^ ((0 : ZMod 3) * 1).val + omega3 ^ ((1 : ZMod 3) * 1).val +
        omega3 ^ ((2 : ZMod 3) * 1).val = if (1 : ZMod 3) = 0 then 3 else 0
    rw [hv0, hv1, hv2, if_neg hne, pow_zero, pow_one]
    exact hs
  · have hv0 : ((0 : ZMod 3) * 2).val = 0 := by decide
    have hv1 : ((1 : ZMod 3) * 2).val = 2 := by decide
    have hv2 : ((2 : ZMod 3) * 2).val = 1 := by decide
    have hne : (2 : ZMod 3) ≠ 0 := by decide
    change omega3 ^ ((0 : ZMod 3) * 2).val + omega3 ^ ((1 : ZMod 3) * 2).val +
        omega3 ^ ((2 : ZMod 3) * 2).val = if (2 : ZMod 3) = 0 then 3 else 0
    rw [hv0, hv1, hv2, if_neg hne, pow_zero, pow_one]
    linear_combination hs

private lemma sum_charF3 {n : ℕ} (v : Fin n → ZMod 3) :
    ∑ γ : Fin n → ZMod 3, charF3 γ v = if v = 0 then (3 : ℂ) ^ n else 0 := by
  simp only [charF3]
  rw [← Fintype.prod_sum (fun i t => omega3 ^ (t * v i).val)]
  simp_rw [sum_zmod3_omega3]
  by_cases hv : v = 0
  · subst hv
    simp
  · rw [if_neg hv]
    have hex : ∃ i : Fin n, v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private lemma charF3_mul_star {n : ℕ} (γ x y : Fin n → ZMod 3) :
    charF3 γ x * star (charF3 γ y) = charF3 γ (x - y) := by
  simp only [charF3, Complex.star_def, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := omega3_mul_star (γ i * x i) (γ i * y i)
  simpa only [Complex.star_def, Pi.sub_apply, mul_sub] using h

theorem OMA.solution : type_of% @OMA.S_mo_201269.main := by
  intro n A c hA hc
  dsimp only
  set α : ℝ := (A.card : ℝ) / (3 ^ n : ℝ)
  have hparseval : ∑ γ : Fin n → ZMod 3, ‖fHat A γ‖ ^ 2 = α := by
    apply Complex.ofReal_injective
    have hL : ((∑ γ : Fin n → ZMod 3, ‖fHat A γ‖ ^ 2 : ℝ) : ℂ) =
        ∑ γ : Fin n → ZMod 3, fHat A γ * star (fHat A γ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      change ((‖fHat A γ‖ ^ 2 : ℝ) : ℂ) = fHat A γ * starRingEnd ℂ (fHat A γ)
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hL]
    have hexp : ∑ γ : Fin n → ZMod 3, fHat A γ * star (fHat A γ) =
        (((3 ^ n : ℝ) : ℂ)⁻¹) ^ 2 *
          ∑ x ∈ A, ∑ y ∈ A, ∑ γ : Fin n → ZMod 3, charF3 γ (x - y) := by
      have h1 : ∀ γ : Fin n → ZMod 3,
          fHat A γ * star (fHat A γ) =
            (((3 ^ n : ℝ) : ℂ)⁻¹) ^ 2 *
              ∑ x ∈ A, ∑ y ∈ A, charF3 γ (x - y) := by
        intro γ
        simp only [fHat, map_mul, map_inv₀, map_sum, Complex.star_def, Complex.conj_ofReal]
        have hsq : ((3 ^ n : ℝ) : ℂ)⁻¹ * (∑ x ∈ A, charF3 γ x) *
            (((3 ^ n : ℝ) : ℂ)⁻¹ * ∑ y ∈ A, (starRingEnd ℂ) (charF3 γ y)) =
            (((3 ^ n : ℝ) : ℂ)⁻¹) ^ 2 *
              ((∑ x ∈ A, charF3 γ x) * ∑ y ∈ A, (starRingEnd ℂ) (charF3 γ y)) := by ring
        rw [hsq, Finset.sum_mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        exact charF3_mul_star γ x y
      simp_rw [h1]
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
    rw [hexp]
    simp_rw [sum_charF3, sub_eq_zero]
    have hdiag : ∑ x ∈ A, ∑ y ∈ A, (if x = y then (3 : ℂ) ^ n else 0) =
        (A.card : ℂ) * (3 : ℂ) ^ n := by
      have hinner : ∀ x ∈ A, ∑ y ∈ A, (if x = y then (3 : ℂ) ^ n else 0) = (3 : ℂ) ^ n := by
        intro x hx
        rw [Finset.sum_ite_eq A x (fun _ => (3 : ℂ) ^ n), if_pos hx]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    rw [hdiag]
    have h3ne : ((3 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    simp only [α, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    field_simp
  refine ⟨hparseval, ?_⟩
  set Δ := Finset.univ.filter (fun γ : Fin n → ZMod 3 => c * α ^ 2 ≤ ‖fHat A γ‖)
  have hαpos : 0 < α := by
    simp only [α]
    positivity
  have hsum_le : (Δ.card : ℝ) * (c * α ^ 2) ^ 2 ≤ α := by
    calc
      (Δ.card : ℝ) * (c * α ^ 2) ^ 2
          = ∑ _γ ∈ Δ, (c * α ^ 2) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ γ ∈ Δ, ‖fHat A γ‖ ^ 2 := by
        refine Finset.sum_le_sum fun γ hγ => ?_
        have hge : c * α ^ 2 ≤ ‖fHat A γ‖ := (Finset.mem_filter.mp hγ).2
        have hnn : 0 ≤ c * α ^ 2 := by positivity
        nlinarith
      _ ≤ ∑ γ : Fin n → ZMod 3, ‖fHat A γ‖ ^ 2 := by
        refine Finset.sum_le_univ_sum_of_nonneg fun γ => sq_nonneg _
      _ = α := hparseval
  have hdenom : 0 < c ^ 2 * α ^ 3 := by positivity
  rw [← one_div, le_div_iff₀ hdenom]
  have hrew : (Δ.card : ℝ) * (c ^ 2 * α ^ 3) * α = (Δ.card : ℝ) * (c * α ^ 2) ^ 2 := by ring
  nlinarith
