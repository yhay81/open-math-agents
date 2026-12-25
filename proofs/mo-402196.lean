import OMAStatements.S_mo_402196
import Mathlib

open OMA.S_mo_402196 Polynomial

private lemma eval_Q_eq_zero {d : ℕ} (y : Fin d → ℂ) (i : Fin d) :
    (Q y).eval (y i) = 0 := by
  simp only [Q, eval_prod, eval_sub, eval_X, eval_C]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

private lemma Q_dvd_iff {d : ℕ} {y : Fin d → ℂ} (hy : Function.Injective y) (P : ℂ[X]) :
    Q y ∣ P ↔ ∀ i : Fin d, P.eval (y i) = 0 := by
  constructor
  · rintro ⟨R, rfl⟩ i; rw [eval_mul, eval_Q_eq_zero, zero_mul]
  · intro h
    have hprod : (∏ i : Fin d, (X - C (y i))) ∣ P := by
      refine Finset.prod_dvd_of_coprime ?_ fun i _ => Polynomial.dvd_iff_isRoot.mpr (h i)
      intro i _ j _ hij
      have hne : y i - y j ≠ 0 := sub_ne_zero.mpr (hy.ne hij)
      have hc : IsCoprime (X - C (y i) : ℂ[X]) (X - C (y j)) :=
        ⟨C (-(y i - y j)⁻¹), C (y i - y j)⁻¹, by
          have : -(y i - y j)⁻¹ * (-(y i)) + (y i - y j)⁻¹ * (-(y j)) = 1 := by
            field_simp [hne]; ring
          calc C (-(y i - y j)⁻¹) * (X - C (y i)) + C (y i - y j)⁻¹ * (X - C (y j))
              = C (-(y i - y j)⁻¹ * (-(y i)) + (y i - y j)⁻¹ * (-(y j))) := by
                  simp only [map_add, map_mul, map_neg]; ring
            _ = 1 := by rw [this, map_one]⟩
      exact hc
    exact hprod

private lemma deriv_prod_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ[X]) :
    derivative (∏ i ∈ s, f i) = ∑ i ∈ s, derivative (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, derivative_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ a := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [ha])]
    ring

private lemma deriv_Q_eval {d : ℕ} (y : Fin d → ℂ) (i : Fin d) :
    (derivative (Q y)).eval (y i) = ∏ j ∈ Finset.univ.erase i, (y i - y j) := by
  have hd : derivative (Q y) = ∑ k : Fin d, ∏ j ∈ Finset.univ.erase k, (X - C (y j)) := by
    unfold Q
    rw [deriv_prod_finset]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [derivative_sub, derivative_X, derivative_C]
  rw [hd, eval_finsetSum, Finset.sum_eq_single i]
  · simp [eval_prod]
  · intro k _ hki
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩) (by simp)
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma deriv_Q_eval_ne_zero {d : ℕ} {y : Fin d → ℂ} (hy : Function.Injective y) (i : Fin d) :
    (derivative (Q y)).eval (y i) ≠ 0 := by
  rw [deriv_Q_eval]
  exact Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (hy.ne (Finset.mem_erase.mp hj).1.symm)

private lemma deriv2_Q_eval {d : ℕ} {y : Fin d → ℂ} (hy : Function.Injective y) (i : Fin d) :
    (derivative (derivative (Q y))).eval (y i) =
      (derivative (Q y)).eval (y i) * ∑ j ∈ Finset.univ.erase i, 2 / (y i - y j) := by
  have hd1 : derivative (Q y) = ∑ k : Fin d, ∏ j ∈ Finset.univ.erase k, (X - C (y j)) := by
    unfold Q; rw [deriv_prod_finset]
    refine Finset.sum_congr rfl fun k _ => by simp [derivative_sub, derivative_X, derivative_C]
  have hd2 : derivative (derivative (Q y)) =
      ∑ k : Fin d, ∑ l ∈ Finset.univ.erase k, ∏ j ∈ (Finset.univ.erase k).erase l, (X - C (y j)) := by
    rw [hd1, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [deriv_prod_finset]
    refine Finset.sum_congr rfl fun l _ => by simp [derivative_sub, derivative_X, derivative_C]
  rw [hd2, eval_finsetSum]
  have hterm : ∀ k : Fin d,
      (∑ l ∈ Finset.univ.erase k, ∏ j ∈ (Finset.univ.erase k).erase l, (X - C (y j))).eval (y i) =
        if k = i then ∑ l ∈ Finset.univ.erase i, ∏ j ∈ (Finset.univ.erase i).erase l, (y i - y j)
        else ∏ j ∈ (Finset.univ.erase k).erase i, (y i - y j) := by
    intro k
    rw [eval_finsetSum]
    split_ifs with hki
    · subst hki; simp [eval_prod]
    · rw [Finset.sum_eq_single i]
      · simp [eval_prod]
      · intro l hl hli
        rw [eval_prod]
        exact Finset.prod_eq_zero
          (Finset.mem_erase.mpr ⟨hli.symm, Finset.mem_erase.mpr ⟨Ne.symm hki, Finset.mem_univ i⟩⟩)
          (by simp)
      · intro hi
        exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hki, Finset.mem_univ i⟩) hi
  simp_rw [hterm]
  have hsplit : (∑ k : Fin d,
      if k = i then ∑ l ∈ Finset.univ.erase i, ∏ j ∈ (Finset.univ.erase i).erase l, (y i - y j)
      else ∏ j ∈ (Finset.univ.erase k).erase i, (y i - y j)) =
      2 * ∑ l ∈ Finset.univ.erase i, ∏ j ∈ (Finset.univ.erase i).erase l, (y i - y j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hrest : ∑ k ∈ Finset.univ.erase i,
        (if k = i then ∑ l ∈ Finset.univ.erase i, ∏ j ∈ (Finset.univ.erase i).erase l, (y i - y j)
         else ∏ j ∈ (Finset.univ.erase k).erase i, (y i - y j)) =
        ∑ k ∈ Finset.univ.erase i, ∏ j ∈ (Finset.univ.erase i).erase k, (y i - y j) :=
      Finset.sum_congr rfl fun k hk => by
        rw [if_neg (Finset.mem_erase.mp hk).1, Finset.erase_right_comm]
    rw [hrest]; ring
  rw [hsplit, deriv_Q_eval, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hprod : ∏ l ∈ Finset.univ.erase i, (y i - y l) =
      (y i - y j) * ∏ l ∈ (Finset.univ.erase i).erase j, (y i - y l) :=
    (Finset.mul_prod_erase _ _ hj).symm
  rw [hprod]
  have hne : y i - y j ≠ 0 := sub_ne_zero.mpr (hy.ne (Finset.mem_erase.mp hj).1.symm)
  field_simp [hne]

private lemma deriv_Q_eval_eq_prod {d : ℕ} (y : Fin d → ℂ) (i : Fin d) :
    (derivative (Q y)).eval (y i) = ∏ j ∈ Finset.univ.erase i, (y i - y j) := deriv_Q_eval y i

private lemma exists_lin_ode_sol (c : ℂ) (g : ℂ[X]) :
    ∃ R : ℂ[X], derivative R + C c * R = g := by
  by_cases hc : c = 0
  · subst hc
    simp only [map_zero, zero_mul, add_zero]
    let R : ℂ[X] := ∑ k ∈ Finset.range (g.natDegree + 1), C (g.coeff k / (k + 1 : ℂ)) * X ^ (k + 1)
    refine ⟨R, ?_⟩
    ext k
    simp only [R, map_sum, derivative_C_mul_X_pow, finsetSum_coeff, coeff_C_mul, coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    by_cases hk : k < g.natDegree + 1
    · rw [Finset.sum_eq_single k]
      · simp [Nat.cast_add, Nat.cast_one]
        have hne : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        field_simp [hne]
      · intro j _ hjk; simp [hjk.symm]
      · intro h; exact absurd (Finset.mem_range.mpr hk) h
    · rw [Finset.sum_eq_zero fun j hj => by simp [show k ≠ j by have := Finset.mem_range.mp hj; omega]]
      exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  · let R : ℂ[X] := ∑ j ∈ Finset.range (g.natDegree + 1),
      C ((-1 : ℂ) ^ j * c⁻¹ ^ (j + 1)) * (derivative^[j] g)
    refine ⟨R, ?_⟩
    have hdeg_iter : ∀ j : ℕ, (derivative^[j] g).natDegree ≤ g.natDegree - j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact (natDegree_derivative_le _).trans (by omega)
    have hzero : derivative^[g.natDegree + 1] g = 0 := by
      have h1 : (derivative^[g.natDegree] g).natDegree = 0 := by
        have := hdeg_iter g.natDegree; omega
      rw [Function.iterate_succ_apply', eq_C_of_natDegree_eq_zero h1, derivative_C]
    have htel : derivative R + C c * R =
        ∑ j ∈ Finset.range (g.natDegree + 1),
          (C ((-1 : ℂ) ^ j * c⁻¹ ^ j) * derivative^[j] g -
           C ((-1 : ℂ) ^ (j + 1) * c⁻¹ ^ (j + 1)) * derivative^[j + 1] g) := by
      simp only [R, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [derivative_C_mul, ← Function.iterate_succ_apply' derivative j g, ← mul_assoc, ← map_mul]
      have h1 : c * ((-1 : ℂ) ^ j * c⁻¹ ^ (j + 1)) = (-1 : ℂ) ^ j * c⁻¹ ^ j := by
        rw [pow_succ']; field_simp [hc]
      have h2 : (-1 : ℂ) ^ j * c⁻¹ ^ (j + 1) = -((-1 : ℂ) ^ (j + 1) * c⁻¹ ^ (j + 1)) := by
        rw [pow_succ]; ring
      rw [h1, h2, map_neg]; ring
    rw [htel, Finset.sum_range_sub' (fun j => C ((-1 : ℂ) ^ j * c⁻¹ ^ j) * derivative^[j] g)]
    simp [hzero]

private lemma lagrange_interp {d : ℕ} {y : Fin d → ℂ} (hy : Function.Injective y) (v : Fin d → ℂ) :
    ∃ P : ℂ[X], ∀ i : Fin d, P.eval (y i) = v i := by
  let P : ℂ[X] := ∑ i : Fin d,
    C (v i / ∏ j ∈ Finset.univ.erase i, (y i - y j)) * ∏ j ∈ Finset.univ.erase i, (X - C (y j))
  refine ⟨P, fun i => ?_⟩
  simp only [P, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  rw [Finset.sum_eq_single i]
  · have hne : (∏ j ∈ Finset.univ.erase i, (y i - y j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (hy.ne (Finset.mem_erase.mp hj).1.symm)
    exact div_mul_cancel₀ _ hne
  · intro k _ hki
    have hz : (∏ j ∈ Finset.univ.erase k, (y i - y j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩) (sub_self _)
    rw [hz, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem OMA.solution : type_of% @OMA.S_mo_402196.main := by
  intro m d z y c hz hy hyz
  refine ⟨?_, ?_, ?_⟩
  · -- (1) expW ≠ 0 and HasDerivAt
    intro k i
    have hprod_z : ∀ j : Fin d, (∏ a : Fin m, (y j - z a) ^ k a) ≠ 0 := fun j =>
      Finset.prod_ne_zero_iff.mpr fun a _ => zpow_ne_zero _ (sub_ne_zero.mpr (hyz j a))
    have hprod_y : ∀ j : Fin d, (∏ l ∈ Finset.univ.erase j, (y j - y l)⁻¹) ≠ 0 := fun j =>
      Finset.prod_ne_zero_iff.mpr fun l hl => inv_ne_zero (sub_ne_zero.mpr (hy.ne (Finset.mem_erase.mp hl).1.symm))
    have hne : expW z k c y ≠ 0 := by
      unfold expW
      exact mul_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun j _ => mul_ne_zero (Complex.exp_ne_zero _) (hprod_z j))
        (Finset.prod_ne_zero_iff.mpr fun j _ => hprod_y j)
    refine ⟨hne, ?_⟩
    -- Rewrite expW(update y i t) = C_const * (exp(c*t) * ∏ a, (t - z a)^(k a)) * ∏_{j≠i} (t - y j)^(-2)
    let f1 : ℂ → ℂ := fun t => Complex.exp (c * t)
    let f2 : ℂ → ℂ := fun t => ∏ a : Fin m, (t - z a) ^ k a
    let f3 : ℂ → ℂ := fun t => ∏ j ∈ Finset.univ.erase i, ((t - y j)⁻¹ * (y j - t)⁻¹)
    let C0 : ℂ :=
      (∏ j ∈ Finset.univ.erase i, (Complex.exp (c * y j) * ∏ a : Fin m, (y j - z a) ^ k a)) *
      (∏ j ∈ Finset.univ.erase i, ∏ l ∈ (Finset.univ.erase j).erase i, (y j - y l)⁻¹)
    have hexp_eq : ∀ t : ℂ, expW z k c (Function.update y i t) = C0 * (f1 t * f2 t * f3 t) := by
      intro t
      unfold expW
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hA : (∏ j ∈ Finset.univ.erase i,
          (Complex.exp (c * Function.update y i t j) * ∏ a, (Function.update y i t j - z a) ^ k a)) =
          ∏ j ∈ Finset.univ.erase i, (Complex.exp (c * y j) * ∏ a, (y j - z a) ^ k a) :=
        Finset.prod_congr rfl fun j hj => by simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      have hB1 : (∏ l ∈ Finset.univ.erase i, (Function.update y i t i - Function.update y i t l)⁻¹) =
          ∏ l ∈ Finset.univ.erase i, (t - y l)⁻¹ :=
        Finset.prod_congr rfl fun l hl => by simp [Function.update_of_ne (Finset.mem_erase.mp hl).1]
      rw [← Finset.mul_prod_erase Finset.univ (fun j => ∏ l ∈ Finset.univ.erase j,
          (Function.update y i t j - Function.update y i t l)⁻¹) (Finset.mem_univ i)]
      have hB2 : (∏ j ∈ Finset.univ.erase i, ∏ l ∈ Finset.univ.erase j,
          (Function.update y i t j - Function.update y i t l)⁻¹) =
          (∏ j ∈ Finset.univ.erase i, (y j - t)⁻¹) *
          (∏ j ∈ Finset.univ.erase i, ∏ l ∈ (Finset.univ.erase j).erase i, (y j - y l)⁻¹) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        rw [← Finset.mul_prod_erase (Finset.univ.erase j) _ (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩)]
        congr 1
        · simp [Function.update_of_ne hji]
        · refine Finset.prod_congr rfl fun l hl => by
            have hli : l ≠ i := (Finset.mem_erase.mp hl).1
            simp [Function.update_of_ne hji, Function.update_of_ne hli]
      rw [hA, hB1, hB2]
      simp only [Function.update_self, C0, f1, f2, f3, Finset.prod_mul_distrib]
      ring
    have hf1 : HasDerivAt f1 (f1 (y i) * c) (y i) := by
      have hlin : HasDerivAt (fun t : ℂ => c * t) c (y i) := by simpa using (hasDerivAt_id (y i)).const_mul c
      exact (Complex.hasDerivAt_exp (c * y i)).comp (y i) hlin
    have hf2 : HasDerivAt f2 (f2 (y i) * ∑ a : Fin m, (k a : ℂ) / (y i - z a)) (y i) := by
      have hterm : ∀ a : Fin m, HasDerivAt (fun t : ℂ => (t - z a) ^ k a)
          ((y i - z a) ^ k a * ((k a : ℂ) / (y i - z a))) (y i) := fun a => by
        have hsub : HasDerivAt (fun t : ℂ => t - z a) 1 (y i) := (hasDerivAt_id (y i)).sub_const (z a)
        have hz_ne : y i - z a ≠ 0 := sub_ne_zero.mpr (hyz i a)
        have hzp := (hasDerivAt_zpow (k a) (y i - z a) (Or.inl hz_ne)).comp (y i) hsub
        refine hzp.congr_deriv ?_
        rw [mul_one, zpow_sub_one₀ hz_ne]; ring
      have hprod := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin m))) fun a _ => hterm a
      refine hprod.congr_deriv ?_
      simp only [f2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ (fun b => (y i - z b) ^ k b) (Finset.mem_univ a)]
      ring
    have hf3 : HasDerivAt f3 (f3 (y i) * ∑ j ∈ Finset.univ.erase i, -(2 / (y i - y j))) (y i) := by
      have hterm : ∀ j ∈ Finset.univ.erase i,
          HasDerivAt (fun t : ℂ => (t - y j)⁻¹ * (y j - t)⁻¹)
            (((y i - y j)⁻¹ * (y j - y i)⁻¹) * (-(2 / (y i - y j)))) (y i) := fun j hj => by
        have hne_ij : y i - y j ≠ 0 := sub_ne_zero.mpr (hy.ne (Finset.mem_erase.mp hj).1.symm)
        have hne_ji : y j - y i ≠ 0 := sub_ne_zero.mpr (hy.ne (Finset.mem_erase.mp hj).1)
        have h1 : HasDerivAt (fun t : ℂ => (t - y j)⁻¹) (-1 / (y i - y j) ^ 2) (y i) :=
          ((hasDerivAt_inv hne_ij).comp (y i) ((hasDerivAt_id (y i)).sub_const (y j))).congr_deriv (by ring)
        have h2 : HasDerivAt (fun t : ℂ => (y j - t)⁻¹) (1 / (y j - y i) ^ 2) (y i) :=
          ((hasDerivAt_inv hne_ji).comp (y i) ((hasDerivAt_id (y i)).const_sub (y j))).congr_deriv (by ring)
        refine (h1.mul h2).congr_deriv ?_
        have : y j - y i = -(y i - y j) := by ring
        rw [this]; field_simp [hne_ij]; ring
      have hprod := HasDerivAt.fun_finsetProd (u := Finset.univ.erase i) hterm
      refine hprod.congr_deriv ?_
      simp only [f3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun l => (y i - y l)⁻¹ * (y l - y i)⁻¹) hj]
      ring
    have hcomb := ((hf1.mul hf2).mul hf3).const_mul C0
    have hy_eq : expW z k c y = C0 * (f1 (y i) * f2 (y i) * f3 (y i)) := by
      have := hexp_eq (y i); rwa [Function.update_eq_self] at this
    refine (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall hexp_eq)).congr_deriv ?_
    rw [hy_eq]; unfold dW
    simp only [Pi.mul_apply, Finset.sum_neg_distrib]
    ring
  · -- (2) Bethe equations ↔ ∃ V, A Q'' - (c A + ∑ κ_a A_a) Q' + V Q = 0
    intro κ
    let A : ℂ[X] := ∏ a : Fin m, (X - C (z a))
    let B : ℂ[X] := C c * A + ∑ a : Fin m, C (κ a) * ∏ b ∈ Finset.univ.erase a, (X - C (z b))
    have hA_eval : ∀ i : Fin d, A.eval (y i) ≠ 0 := fun i => by
      simp only [A, eval_prod, eval_sub, eval_X, eval_C]
      exact Finset.prod_ne_zero_iff.mpr fun a _ => sub_ne_zero.mpr (hyz i a)
    have hB_div_A : ∀ i : Fin d, B.eval (y i) / A.eval (y i) = c + ∑ a : Fin m, κ a / (y i - z a) := by
      intro i
      simp only [B, eval_add, eval_mul, eval_C, eval_finsetSum, eval_prod, eval_sub, eval_X]
      rw [add_div, mul_div_cancel_right₀ _ (hA_eval i), Finset.sum_div]
      congr 1; refine Finset.sum_congr rfl fun a _ => ?_
      have hsplit : A.eval (y i) = (y i - z a) * ∏ b ∈ Finset.univ.erase a, (y i - z b) := by
        simp only [A, eval_prod, eval_sub, eval_X, eval_C]
        exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)).symm
      have hne_za : y i - z a ≠ 0 := sub_ne_zero.mpr (hyz i a)
      have hne_pr : (∏ b ∈ Finset.univ.erase a, (y i - z b)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun b _ => sub_ne_zero.mpr (hyz i b)
      rw [hsplit]; field_simp [hne_za, hne_pr]
    have hdvd_iff : (∃ V : ℂ[X], A * derivative (derivative (Q y)) - B * derivative (Q y) + V * Q y = 0) ↔
        Q y ∣ (A * derivative (derivative (Q y)) - B * derivative (Q y)) := by
      constructor
      · rintro ⟨V, hV⟩; exact ⟨-V, by linear_combination hV⟩
      · rintro ⟨W, hW⟩; exact ⟨-W, by linear_combination hW⟩
    rw [hdvd_iff, Q_dvd_iff hy]
    refine forall_congr' fun i => ?_
    simp only [eval_sub, eval_mul]
    rw [deriv2_Q_eval hy i]
    have hAQ_ne : A.eval (y i) * (derivative (Q y)).eval (y i) ≠ 0 :=
      mul_ne_zero (hA_eval i) (deriv_Q_eval_ne_zero hy i)
    have hrew : dW z κ c y i =
        -(A.eval (y i) * ((derivative (Q y)).eval (y i) * ∑ j ∈ Finset.univ.erase i, 2 / (y i - y j)) -
          B.eval (y i) * (derivative (Q y)).eval (y i)) / (A.eval (y i) * (derivative (Q y)).eval (y i)) := by
      unfold dW; rw [← hB_div_A i]; field_simp [hA_eval i, deriv_Q_eval_ne_zero hy i]; ring
    rw [hrew, div_eq_zero_iff]
    simp only [hAQ_ne, or_false]
    constructor <;> intro h <;> linear_combination -h
  · -- (3) Bethe equations for k : Fin m → ℕ ↔ ∃ P, P' Q + c P Q - P Q' = ∏ (X - z a)^(k a)
    intro k
    let K : ℂ[X] := ∏ a : Fin m, (X - C (z a)) ^ k a
    have hK_eval : ∀ i : Fin d, K.eval (y i) ≠ 0 := fun i => by
      simp only [K, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
      exact Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (sub_ne_zero.mpr (hyz i a))
    have hK_logderiv : ∀ i : Fin d,
        (derivative K).eval (y i) / K.eval (y i) = ∑ a : Fin m, (k a : ℂ) / (y i - z a) := by
      intro i
      have hdK : derivative K = ∑ a : Fin m,
          C (k a : ℂ) * (X - C (z a)) ^ (k a - 1) * ∏ b ∈ Finset.univ.erase a, (X - C (z b)) ^ k b := by
        unfold K; rw [deriv_prod_finset]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
      rw [hdK, eval_finsetSum, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_prod]
      have hsplit : K.eval (y i) =
          (y i - z a) ^ k a * ∏ b ∈ Finset.univ.erase a, (y i - z b) ^ k b := by
        simp only [K, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
        exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)).symm
      have hne_za : y i - z a ≠ 0 := sub_ne_zero.mpr (hyz i a)
      have hne_pr : (∏ b ∈ Finset.univ.erase a, (y i - z b) ^ k b) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun b _ => pow_ne_zero _ (sub_ne_zero.mpr (hyz i b))
      rw [hsplit]
      cases hka : k a with
      | zero => simp
      | succ n =>
        simp only [Nat.add_sub_cancel, pow_succ]
        field_simp [hne_za, hne_pr, pow_ne_zero n hne_za]
    constructor
    · -- →
      intro hdW
      obtain ⟨P0, hP0⟩ := lagrange_interp hy fun i => -K.eval (y i) / (derivative (Q y)).eval (y i)
      let H : ℂ[X] := K - derivative P0 * Q y - C c * P0 * Q y + P0 * derivative (Q y)
      have hH_eval : ∀ i : Fin d, H.eval (y i) = 0 := fun i => by
        simp only [H, eval_add, eval_sub, eval_mul, eval_C, eval_Q_eq_zero, mul_zero, sub_zero, hP0 i]
        have hqne := deriv_Q_eval_ne_zero hy i
        field_simp [hqne]; ring
      obtain ⟨G, hG⟩ := (Q_dvd_iff hy H).mpr hH_eval
      have hG_eval : ∀ i : Fin d, G.eval (y i) = 0 := by
        intro i
        have hder := congrArg (fun p : ℂ[X] => (derivative p).eval (y i)) hG
        have hRHS : (derivative (Q y * G)).eval (y i) = (derivative (Q y)).eval (y i) * G.eval (y i) := by
          simp [derivative_mul, eval_add, eval_mul, eval_Q_eq_zero]
        rw [hRHS] at hder
        simp only [H, map_add, map_sub, derivative_mul, derivative_C, eval_add, eval_sub, eval_mul,
          eval_Q_eq_zero, eval_C, mul_zero, zero_mul, sub_zero, add_zero, zero_add] at hder
        have hqne := deriv_Q_eval_ne_zero hy i
        have h0 := hdW i
        unfold dW at h0
        rw [← hK_logderiv i] at h0
        have hdd := deriv2_Q_eval hy i
        have hP0i := hP0 i
        have hKne := hK_eval i
        have hmul0 : (derivative (Q y)).eval (y i) * G.eval (y i) = K.eval (y i) *
            (c + (derivative K).eval (y i) / K.eval (y i) - ∑ j ∈ Finset.univ.erase i, 2 / (y i - y j)) := by
          rw [← hder, hdd, hP0i]
          field_simp [hqne, hKne]; ring
        rw [h0, mul_zero] at hmul0
        exact (mul_eq_zero.mp hmul0).resolve_left hqne
      obtain ⟨G1, hG1⟩ := (Q_dvd_iff hy G).mpr hG_eval
      obtain ⟨R, hR⟩ := exists_lin_ode_sol c G1
      refine ⟨P0 + Q y * R, ?_⟩
      have hH_eq : H = Q y * Q y * G1 := by rw [hG, hG1, mul_assoc]
      have hder_QR : derivative (Q y * R) = derivative (Q y) * R + Q y * derivative R :=
        derivative_mul
      calc derivative (P0 + Q y * R) * Q y + C c * (P0 + Q y * R) * Q y - (P0 + Q y * R) * derivative (Q y)
          = (derivative P0 * Q y + C c * P0 * Q y - P0 * derivative (Q y)) +
              Q y * Q y * (derivative R + C c * R) := by rw [map_add, hder_QR]; ring
        _ = (derivative P0 * Q y + C c * P0 * Q y - P0 * derivative (Q y)) + H := by rw [hR, hH_eq]
        _ = K := by dsimp only [H]; ring
    · -- ←
      rintro ⟨P, hP⟩ i
      have hev := congrArg (fun p : ℂ[X] => p.eval (y i)) hP
      simp only [eval_sub, eval_add, eval_mul, eval_Q_eq_zero, mul_zero, zero_add, zero_sub] at hev
      have hder := congrArg (fun p : ℂ[X] => (derivative p).eval (y i)) hP
      simp only [map_sub, map_add, derivative_mul, derivative_C, eval_sub, eval_add, eval_mul,
        eval_Q_eq_zero, eval_C, mul_zero, zero_mul, add_zero, zero_add, sub_zero] at hder
      have hqne := deriv_Q_eval_ne_zero hy i
      have hKne := hK_eval i
      unfold dW
      rw [← hK_logderiv i]
      have hdd := deriv2_Q_eval hy i
      have hPi : P.eval (y i) * (derivative (Q y)).eval (y i) = -K.eval (y i) := by linear_combination -hev
      have hK' : (derivative K).eval (y i) =
          c * P.eval (y i) * (derivative (Q y)).eval (y i) - P.eval (y i) * (derivative (derivative (Q y))).eval (y i) := by
        linear_combination -hder
      rw [hK', hdd]
      field_simp [hqne, hKne]
      linear_combination hPi * (c - ∑ j ∈ Finset.univ.erase i, 2 / (y i - y j))
