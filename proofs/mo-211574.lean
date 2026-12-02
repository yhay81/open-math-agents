import OMAStatements.S_mo_211574

/-!
Disproof of OMA.S_mo_211574.main, with the counterexample from the comments.

In `CP¹` (`n = 1`, `d = 3`) take `M = ⟨x²y, xy²⟩` and `M_k = ⟨x²y, xy² + (x+y)³/(k+1)⟩`. The
generators are homogeneous, `x²y, xy²` are independent, and the coefficients converge. `V(M)`
contains `[1:0]`, but `V(M_k)` is empty: `x²y = 0` forces `x = 0` or `y = 0`, and then the
second equation forces the other coordinate to vanish. So `V(M)` is not within `ε` of `V(M_k)`.
-/

namespace OMA.P_mo_211574
open MvPolynomial OMA.S_mo_211574

noncomputable def pp : Fin 2 → MvPolynomial (Fin 2) ℂ := ![X 0 ^ 2 * X 1, X 0 * X 1 ^ 2]

noncomputable def qq (k : ℕ) : Fin 2 → MvPolynomial (Fin 2) ℂ :=
  ![X 0 ^ 2 * X 1, X 0 * X 1 ^ 2 + C (1 / ((k : ℂ) + 1)) * (X 0 + X 1) ^ 3]

lemma hom_a : (X 0 ^ 2 * X 1 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 3 := by
  have := ((isHomogeneous_X ℂ (0 : Fin 2)).pow 2).mul (isHomogeneous_X ℂ (1 : Fin 2))
  simpa using this

lemma hom_b : (X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 3 := by
  have := (isHomogeneous_X ℂ (0 : Fin 2)).mul ((isHomogeneous_X ℂ (1 : Fin 2)).pow 2)
  simpa using this

lemma hom_c (c : ℂ) : (C c * (X 0 + X 1) ^ 3 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 3 := by
  have h1 : (X 0 + X 1 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 1 :=
    (isHomogeneous_X ℂ 0).add (isHomogeneous_X ℂ 1)
  have := (isHomogeneous_C (Fin 2) c).mul (h1.pow 3)
  simpa using this

lemma li : LinearIndependent ℂ pp := by
  rw [pp, LinearIndependent.pair_iff]
  intro s t hst
  have e1 := congrArg (eval ![(1 : ℂ), 1]) hst
  have e2 := congrArg (eval ![(1 : ℂ), 2]) hst
  simp at e1 e2
  constructor
  · linear_combination 2 * e1 - (1/2 : ℂ) * e2
  · linear_combination (1/2 : ℂ) * e2 - e1

lemma conv (i : Fin 2) (m : Fin 2 →₀ ℕ) :
    Filter.Tendsto (fun k => (qq k i).coeff m) Filter.atTop (nhds ((pp i).coeff m)) := by
  fin_cases i
  · simp [qq, pp]
  · simp only [qq, pp, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, coeff_add, coeff_C_mul]
    have h0 : Filter.Tendsto (fun k : ℕ => (1 / ((k : ℂ) + 1))) Filter.atTop (nhds 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h2 := (Complex.continuous_ofReal.tendsto 0).comp this
      simpa [Function.comp_def] using h2
    have := (h0.mul_const (coeff m ((X 0 + X 1) ^ 3 : MvPolynomial (Fin 2) ℂ))).const_add
      (coeff m (X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ))
    simpa using this

lemma empty_q (k : ℕ) (Q : Projectivization ℂ (Fin 2 → ℂ)) : Q ∉ zeroSet (qq k) := by
  intro hQ
  have h0 := hQ 0
  have h1 := hQ 1
  simp only [qq, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow, map_add, eval_X,
    eval_C] at h0 h1
  have hc : (1 / ((k : ℂ) + 1)) ≠ 0 := by
    have : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    simpa using this
  have hne := Q.rep_nonzero
  apply hne
  rcases mul_eq_zero.1 h0 with h | h
  · have ha : Q.rep 0 = 0 := pow_eq_zero_iff (by norm_num) |>.1 h
    rw [ha] at h1
    have hb : Q.rep 1 = 0 := by
      have : 1 / ((k : ℂ) + 1) * Q.rep 1 ^ 3 = 0 := by simpa using h1
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' hc
      · exact pow_eq_zero_iff (by norm_num) |>.1 h'
    funext i; fin_cases i <;> simp [ha, hb]
  · rw [h] at h1
    have ha : Q.rep 0 = 0 := by
      have : 1 / ((k : ℂ) + 1) * Q.rep 0 ^ 3 = 0 := by simpa using h1
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' hc
      · exact pow_eq_zero_iff (by norm_num) |>.1 h'
    funext i; fin_cases i <;> simp [ha, h]

lemma mem_p : Projectivization.mk ℂ (![1, 0] : Fin 2 → ℂ) (by simp) ∈ zeroSet pp := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (![1, 0] : Fin 2 → ℂ) (by simp)
  intro i
  rw [← ha]
  fin_cases i <;> simp [pp]

end OMA.P_mo_211574

open OMA.P_mo_211574 OMA.S_mo_211574 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211574.main) := by
  intro h
  obtain ⟨K, hK⟩ := h 1 3 2 pp qq
    (fun i => by fin_cases i; exacts [hom_a, hom_b])
    (fun k i => by fin_cases i; exacts [hom_a, hom_b.add (hom_c _)])
    li conv 1 one_pos
  obtain ⟨Q, hQ, -⟩ := (hK (K + 1) (by omega)).1 _ mem_p
  exact empty_q _ Q hQ
