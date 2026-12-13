import OMAStatements.S_mo_395914
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Polynomial.Roots

namespace OMA.P_mo_395914

open Polynomial Polynomial.Chebyshev

private lemma T_U_step (n : ℕ) :
    T ℂ ((n : ℤ) + 1) = X * T ℂ n + (X ^ 2 - 1) * U ℂ ((n : ℤ) - 1) ∧
    U ℂ n = T ℂ n + X * U ℂ ((n : ℤ) - 1) := by
  induction n with
  | zero =>
    simp [T_zero, T_one, U_zero, U_neg_one]
  | succ m ih =>
    rcases ih with ⟨hT, hU⟩
    have hm1 : ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 2 := by push_cast; ring
    have hm2 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
    constructor
    · rw [hm1, hm2, add_sub_cancel_right, T_add_two, hU]
      calc 2 * X * T ℂ ((m : ℤ) + 1) - T ℂ m
          = X * T ℂ ((m : ℤ) + 1) + X * (X * T ℂ m + (X ^ 2 - 1) * U ℂ ((m : ℤ) - 1)) - T ℂ m := by
            rw [← hT]; ring
        _ = X * T ℂ ((m : ℤ) + 1) + (X ^ 2 - 1) * (T ℂ m + X * U ℂ ((m : ℤ) - 1)) := by ring
    · rw [hm2, add_sub_cancel_right]
      have hU2 : U ℂ ((m : ℤ) + 1) = 2 * X * U ℂ m - U ℂ ((m : ℤ) - 1) := by
        have := U_add_two ℂ ((m : ℤ) - 1)
        simpa [sub_add_cancel, show (m : ℤ) - 1 + 2 = (m : ℤ) + 1 by ring] using this
      rw [hU2, hT, hU]
      ring

private lemma pell_T_U (n : ℕ) :
    (T ℂ n) ^ 2 - 1 = (X ^ 2 - 1) * (U ℂ ((n : ℤ) - 1)) ^ 2 := by
  induction n with
  | zero =>
    simp [T_zero, U_neg_one]
  | succ m ih =>
    rcases T_U_step m with ⟨hT, hU⟩
    have hm1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
    rw [hm1, add_sub_cancel_right, hT, hU]
    have hstep : (X * T ℂ m + (X ^ 2 - 1) * U ℂ ((m : ℤ) - 1)) ^ 2 -
        (X ^ 2 - 1) * (T ℂ m + X * U ℂ ((m : ℤ) - 1)) ^ 2 =
        (T ℂ m) ^ 2 - (X ^ 2 - 1) * (U ℂ ((m : ℤ) - 1)) ^ 2 := by ring
    have h1 : (T ℂ m) ^ 2 - (X ^ 2 - 1) * (U ℂ ((m : ℤ) - 1)) ^ 2 = 1 := by
      calc (T ℂ m) ^ 2 - (X ^ 2 - 1) * (U ℂ ((m : ℤ) - 1)) ^ 2
          = ((T ℂ m) ^ 2 - 1) + 1 - (X ^ 2 - 1) * (U ℂ ((m : ℤ) - 1)) ^ 2 := by ring
        _ = 1 := by rw [ih]; ring
    calc (X * T ℂ m + (X ^ 2 - 1) * U ℂ ((m : ℤ) - 1)) ^ 2 - 1
        = ((T ℂ m) ^ 2 - (X ^ 2 - 1) * (U ℂ ((m : ℤ) - 1)) ^ 2) +
            (X ^ 2 - 1) * (T ℂ m + X * U ℂ ((m : ℤ) - 1)) ^ 2 - 1 := by
          rw [← hstep]; ring
      _ = (X ^ 2 - 1) * (T ℂ m + X * U ℂ ((m : ℤ) - 1)) ^ 2 := by
          rw [h1]; ring

private lemma deriv_T_eval_cos {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (T ℂ n).derivative.eval (Real.cos ((k : ℝ) * Real.pi / n) : ℂ) = 0 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_of_lt (lt_of_le_of_lt hk1 hkn)))
  have hθ_pos : 0 < (k : ℝ) * Real.pi / n := by
    apply div_pos (mul_pos (by exact_mod_cast hk1) Real.pi_pos) hn_pos
  have hθ_lt : (k : ℝ) * Real.pi / n < Real.pi := by
    rw [div_lt_iff₀ hn_pos]
    have hkn' : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin ((k : ℝ) * Real.pi / n) ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
  have hU_real := U_real_cos (θ := (k : ℝ) * Real.pi / n) ((n : ℤ) - 1)
  have hmul_eq : ((((n : ℤ) - 1 : ℤ) : ℝ) + 1) * ((k : ℝ) * Real.pi / n) = (k : ℝ) * Real.pi := by
    push_cast
    field_simp [ne_of_gt hn_pos]
    ring
  rw [hmul_eq, Real.sin_nat_mul_pi] at hU_real
  have hU0_real : (U ℝ ((n : ℤ) - 1)).eval (Real.cos ((k : ℝ) * Real.pi / n)) = 0 :=
    (mul_eq_zero.mp hU_real).resolve_right hsin_ne
  have hU0_complex : (U ℂ ((n : ℤ) - 1)).eval (Real.cos ((k : ℝ) * Real.pi / n) : ℂ) = 0 := by
    have hmap : U ℂ ((n : ℤ) - 1) = (U ℝ ((n : ℤ) - 1)).map Complex.ofRealHom :=
      (map_U Complex.ofRealHom ((n : ℤ) - 1)).symm
    rw [hmap, show (Real.cos ((k : ℝ) * Real.pi / n) : ℂ) =
        Complex.ofRealHom (Real.cos ((k : ℝ) * Real.pi / n)) from rfl,
      eval_map_apply, hU0_real, map_zero]
  rw [T_derivative_eq_U, eval_mul, eval_intCast, hU0_complex, mul_zero]

private lemma eval_T_cos_eq {n k : ℕ} (hn : 1 ≤ n) :
    (T ℂ n).eval (Real.cos ((k : ℝ) * Real.pi / n) : ℂ) = (-1 : ℂ) ^ k := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hcos : ((Real.cos ((k : ℝ) * Real.pi / n) : ℝ) : ℂ) =
      Complex.cos (((k : ℝ) * Real.pi / n : ℝ) : ℂ) :=
    Complex.ofReal_cos _
  rw [hcos, T_complex_cos]
  have harg : ((n : ℤ) : ℂ) * (((k : ℝ) * Real.pi / n : ℝ) : ℂ) = ((k : ℝ) * Real.pi : ℝ) := by
    push_cast
    field_simp [hn0]
  rw [harg, ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
  push_cast
  rfl

end OMA.P_mo_395914

theorem OMA.solution : type_of% @OMA.S_mo_395914.main := by
  open Polynomial Polynomial.Chebyshev in
  intro n hn
  have hpell := OMA.P_mo_395914.pell_T_U n
  refine ⟨hpell, ?_, ?_, fun k _ _ => OMA.P_mo_395914.eval_T_cos_eq hn⟩
  · intro z hz
    rw [T_derivative_eq_U, eval_mul, eval_intCast] at hz
    have hn0 : ((n : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hU0 : (U ℂ ((n : ℤ) - 1)).eval z = 0 := (mul_eq_zero.mp hz).resolve_left hn0
    have hsq : ((T ℂ n).eval z) ^ 2 - 1 = 0 := by
      have := congrArg (Polynomial.eval z) hpell
      simp only [eval_sub, eval_pow, eval_one, eval_mul, eval_X, hU0, zero_pow two_ne_zero,
        mul_zero] at this
      exact this
    have hsq1 : ((T ℂ n).eval z) ^ 2 = 1 := sub_eq_zero.mp hsq
    exact sq_eq_one_iff.mp hsq1
  · intro z
    constructor
    · intro hz
      let p : Polynomial ℂ := (T ℂ n).derivative
      have hp_ne : p ≠ 0 := by
        intro h0
        have hdeg : (T ℂ n).natDegree = n := by
          simp [natDegree_T (R := ℂ) (n : ℤ)]
        have hpos : 0 < (T ℂ n).natDegree := by omega
        have hne_deg : ((T ℂ n).natDegree : ℂ) ≠ 0 := by exact_mod_cast (by omega : (T ℂ n).natDegree ≠ 0)
        have hT_ne : T ℂ n ≠ 0 := by
          intro hT0; rw [hT0, natDegree_zero] at hdeg; omega
        have hlc_ne : (T ℂ n).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hT_ne
        have : p.coeff ((T ℂ n).natDegree - 1) ≠ 0 := by
          dsimp [p]
          rw [coeff_derivative, Nat.sub_add_cancel hpos,
            show (T ℂ n).coeff (T ℂ n).natDegree = (T ℂ n).leadingCoeff from rfl]
          exact mul_ne_zero hlc_ne (by
            rw [← Nat.cast_add_one, Nat.sub_add_cancel hpos]; exact hne_deg)
        rw [h0, coeff_zero] at this
        exact this rfl
      let f : ℕ → ℂ := fun k => (Real.cos ((k : ℝ) * Real.pi / n) : ℂ)
      let S : Finset ℂ := (Finset.Ico 1 n).image f
      have hf_inj : Set.InjOn f (Finset.Ico 1 n : Set ℕ) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
        have hreal : Real.cos ((a : ℝ) * Real.pi / n) = Real.cos ((b : ℝ) * Real.pi / n) :=
          Complex.ofReal_injective hab
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have ha_mem : (a : ℝ) * Real.pi / n ∈ Set.Icc 0 Real.pi := by
          constructor
          · positivity
          · rw [div_le_iff₀ hn_pos]
            have : (a : ℝ) ≤ n := by exact_mod_cast (le_of_lt ha.2)
            nlinarith [Real.pi_pos]
        have hb_mem : (b : ℝ) * Real.pi / n ∈ Set.Icc 0 Real.pi := by
          constructor
          · positivity
          · rw [div_le_iff₀ hn_pos]
            have : (b : ℝ) ≤ n := by exact_mod_cast (le_of_lt hb.2)
            nlinarith [Real.pi_pos]
        have heq_arg : (a : ℝ) * Real.pi / n = (b : ℝ) * Real.pi / n :=
          Real.strictAntiOn_cos.injOn ha_mem hb_mem hreal
        have heq_ab : (a : ℝ) = (b : ℝ) := by
          have := congrArg (fun x => x * (n : ℝ) / Real.pi) heq_arg
          field_simp [ne_of_gt hn_pos, ne_of_gt Real.pi_pos] at this
          exact this
        exact_mod_cast heq_ab
      have hS_card : S.card = n - 1 := by
        rw [Finset.card_image_of_injOn hf_inj, Nat.card_Ico]
      have hS_sub : S ⊆ p.roots.toFinset := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨k, hk, rfl⟩
        rw [Finset.mem_Ico] at hk
        rw [Multiset.mem_toFinset, mem_roots hp_ne, IsRoot.def]
        exact OMA.P_mo_395914.deriv_T_eval_cos hk.1 hk.2
      have hdeg_p : p.natDegree ≤ n - 1 := by
        have hdeg : (T ℂ n).natDegree = n := by simp [natDegree_T (R := ℂ) (n : ℤ)]
        exact le_trans (natDegree_derivative_le _) (by omega)
      have hcard_roots : p.roots.toFinset.card ≤ S.card := by
        calc p.roots.toFinset.card
            ≤ p.roots.card := Multiset.toFinset_card_le _
          _ ≤ p.natDegree := card_roots' p
          _ ≤ n - 1 := hdeg_p
          _ = S.card := hS_card.symm
      have hEq : S = p.roots.toFinset := Finset.eq_of_subset_of_card_le hS_sub hcard_roots
      have hz_mem : z ∈ S := by
        rw [hEq, Multiset.mem_toFinset, mem_roots hp_ne, IsRoot.def]
        exact hz
      rcases Finset.mem_image.mp hz_mem with ⟨k, hk, rfl⟩
      rw [Finset.mem_Ico] at hk
      exact ⟨k, hk.1, hk.2, rfl⟩
    · rintro ⟨k, hk1, hkn, rfl⟩
      exact OMA.P_mo_395914.deriv_T_eval_cos hk1 hkn
