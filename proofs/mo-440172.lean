import OMAStatements.S_mo_440172
import Mathlib

/-!
Proof for mo-440172: the L¹ Markov inequality on `[0,1]` for polynomials of degree at most `m`
(compactness of the unit sphere of coefficient vectors; the integral of `‖q‖` vanishes only for
`q = 0`), rescaled to `[a,b]`. Near each real point of `[0,1]`, `f (·, y)` agrees with its
polynomial, so the partial derivative is the polynomial derivative.
-/

namespace OMA.P_mo_440172

open Polynomial

noncomputable def P {m : ℕ} (c : Fin (m + 1) → ℂ) (z : ℂ) : ℂ :=
  ∑ k : Fin (m + 1), c k * z ^ (k : ℕ)

noncomputable def D {m : ℕ} (c : Fin (m + 1) → ℂ) (z : ℂ) : ℂ :=
  ∑ k : Fin (m + 1), c k * (((k : ℕ) : ℂ) * z ^ ((k : ℕ) - 1))

noncomputable def N {m : ℕ} (c : Fin (m + 1) → ℂ) : ℝ := ∫ t in (0 : ℝ)..1, ‖P c (t : ℂ)‖

noncomputable def G {m : ℕ} (c : Fin (m + 1) → ℂ) : ℝ := ∫ t in (0 : ℝ)..1, ‖D c (t : ℂ)‖

theorem contP {m : ℕ} :
    Continuous fun x : (Fin (m + 1) → ℂ) × ℝ => ‖P x.1 (x.2 : ℂ)‖ := by
  unfold P
  fun_prop

theorem contD {m : ℕ} :
    Continuous fun x : (Fin (m + 1) → ℂ) × ℝ => ‖D x.1 (x.2 : ℂ)‖ := by
  unfold D
  fun_prop

theorem contN {m : ℕ} : Continuous (N (m := m)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (c : Fin (m + 1) → ℂ) (t : ℝ) => ‖P c (t : ℂ)‖) contP continuous_const

theorem contG {m : ℕ} : Continuous (G (m := m)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (c : Fin (m + 1) → ℂ) (t : ℝ) => ‖D c (t : ℂ)‖) contD continuous_const

theorem P_smul {m : ℕ} (s : ℂ) (c : Fin (m + 1) → ℂ) (z : ℂ) : P (s • c) z = s * P c z := by
  simp [P, Finset.mul_sum, mul_assoc]

theorem D_smul {m : ℕ} (s : ℂ) (c : Fin (m + 1) → ℂ) (z : ℂ) : D (s • c) z = s * D c z := by
  simp [D, Finset.mul_sum, mul_assoc]

theorem N_smul {m : ℕ} (s : ℂ) (c : Fin (m + 1) → ℂ) : N (s • c) = ‖s‖ * N c := by
  simp only [N, P_smul, norm_mul]
  exact intervalIntegral.integral_const_mul _ _

theorem G_smul {m : ℕ} (s : ℂ) (c : Fin (m + 1) → ℂ) : G (s • c) = ‖s‖ * G c := by
  simp only [G, D_smul, norm_mul]
  exact intervalIntegral.integral_const_mul _ _

theorem G_nonneg {m : ℕ} (c : Fin (m + 1) → ℂ) : 0 ≤ G c :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _

theorem exists_ne {m : ℕ} (c : Fin (m + 1) → ℂ) (hc : c ≠ 0) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, P c (t : ℂ) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  set Q : ℂ[X] := ∑ k : Fin (m + 1), C (c k) * X ^ (k : ℕ)
  have hQe : ∀ z, Q.eval z = P c z := by
    intro z
    simp [Q, P, eval_finset_sum]
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hinf : ((fun t : ℝ => (t : ℂ)) '' Set.Ioo (0 : ℝ) 1).Infinite :=
      (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).image Complex.ofReal_injective.injOn
    refine hinf.mono ?_
    rintro _ ⟨t, ht, rfl⟩
    simp only [Set.mem_setOf_eq, IsRoot, hQe]
    exact hcon t ht
  apply hc
  funext j
  have := congrArg (fun Q => Polynomial.coeff Q j) hQ
  simp only [Q, finset_sum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
  rw [Finset.sum_eq_single j] at this
  · simpa using this
  · intro k _ hk
    rw [if_neg]
    intro h
    exact hk (Fin.ext h).symm
  · simp

theorem N_pos {m : ℕ} (c : Fin (m + 1) → ℂ) (hc : c ≠ 0) : 0 < N c := by
  obtain ⟨t0, ht0, hne⟩ := exists_ne c hc
  have hcont : Continuous fun t : ℝ => ‖P c (t : ℂ)‖ := by
    unfold P
    fun_prop
  have hopen : IsOpen (Set.Ioo (0 : ℝ) 1 ∩ {t : ℝ | P c (t : ℂ) ≠ 0}) := by
    refine isOpen_Ioo.inter ?_
    have : Continuous fun t : ℝ => P c (t : ℂ) := by
      unfold P
      fun_prop
    exact isOpen_ne_fun this continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen t0 ⟨ht0, hne⟩
  have hl : t0 - ε / 2 ∈ Metric.ball t0 ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    rw [show t0 - ε / 2 - t0 = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
    linarith
  have hr : t0 + ε / 2 ∈ Metric.ball t0 ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    rw [show t0 + ε / 2 - t0 = ε / 2 by ring, abs_of_pos (by linarith)]
    linarith
  have hl' := (hball hl).1
  have hr' := (hball hr).1
  have hpos : 0 < ∫ t in (t0 - ε / 2)..(t0 + ε / 2), ‖P c (t : ℂ)‖ := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact hcont.intervalIntegrable _ _
    · intro t ht
      have htb : t ∈ Metric.ball t0 ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, ht.2]
      exact norm_pos_iff.2 (hball htb).2
    · linarith
  refine lt_of_lt_of_le hpos ?_
  exact intervalIntegral.integral_mono_interval hl'.1.le (by linarith) hr'.2.le
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) (hcont.intervalIntegrable _ _)

theorem markov (m : ℕ) : ∃ C0 : ℝ, ∀ c : Fin (m + 1) → ℂ, G c ≤ C0 * N c := by
  have hS : IsCompact (Metric.sphere (0 : Fin (m + 1) → ℂ) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : Fin (m + 1) → ℂ) 1).Nonempty := by
    refine ⟨fun _ => 1, ?_⟩
    rw [mem_sphere_zero_iff_norm, pi_norm_const]
    simp
  obtain ⟨c0, hc0, hmin⟩ := hS.exists_isMinOn hne contN.continuousOn
  obtain ⟨c1, hc1, hmax⟩ := hS.exists_isMaxOn hne contG.continuousOn
  have hc0ne : c0 ≠ 0 := by
    rintro rfl
    simp at hc0
  have hδ : 0 < N c0 := N_pos c0 hc0ne
  have hG1 : 0 ≤ G c1 := G_nonneg c1
  refine ⟨G c1 / N c0, fun c => ?_⟩
  by_cases hc : c = 0
  · subst hc
    have h0 : (0 : Fin (m + 1) → ℂ) = (0 : ℂ) • (0 : Fin (m + 1) → ℂ) := by simp
    rw [h0, G_smul, N_smul]
    simp
  · have hcn : 0 < ‖c‖ := norm_pos_iff.2 hc
    set u : Fin (m + 1) → ℂ := ((‖c‖⁻¹ : ℝ) : ℂ) • c with hu_def
    have hu : u ∈ Metric.sphere (0 : Fin (m + 1) → ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, hu_def, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hcn), inv_mul_cancel₀ hcn.ne']
    have hcu : c = ((‖c‖ : ℝ) : ℂ) • u := by
      rw [hu_def, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hcn.ne']
      simp
    have h1 : G u ≤ G c1 := hmax hu
    have h2 : N c0 ≤ N u := hmin hu
    rw [hcu, G_smul, N_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcn]
    have hGu : 0 ≤ G u := G_nonneg u
    have key : G u * N c0 ≤ G c1 * N u :=
      calc G u * N c0 ≤ G c1 * N c0 := mul_le_mul_of_nonneg_right h1 hδ.le
        _ ≤ G c1 * N u := mul_le_mul_of_nonneg_left h2 hG1
    have key2 : G u ≤ G c1 / N c0 * N u := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      exact key
    calc ‖c‖ * G u ≤ ‖c‖ * (G c1 / N c0 * N u) := mul_le_mul_of_nonneg_left key2 hcn.le
      _ = G c1 / N c0 * (‖c‖ * N u) := by ring

theorem eval_eq_P {m : ℕ} (q : ℂ[X]) (hq : q.natDegree ≤ m) (z : ℂ) :
    q.eval z = P (fun k : Fin (m + 1) => q.coeff k) z := by
  rw [eval_eq_sum_range' (n := m + 1) (by omega), Finset.sum_range]
  rfl

theorem deriv_eval_eq_D {m : ℕ} (q : ℂ[X]) (hq : q.natDegree ≤ m) (z : ℂ) :
    q.derivative.eval z = D (fun k : Fin (m + 1) => q.coeff k) z := by
  rw [derivative_eval, sum_over_range' _ (by simp) (m + 1) (by omega), Finset.sum_range]
  simp only [D, mul_assoc]

end OMA.P_mo_440172

open Polynomial OMA.P_mo_440172 in
theorem OMA.solution : type_of% @OMA.S_mo_440172.main := by
  intro U hU m hm K hK hUK f hf hpoly
  obtain ⟨C0, hC0⟩ := markov m
  refine ⟨C0, fun a b ha hab hb y hy => ?_⟩
  obtain ⟨p, hpdeg, hp⟩ := hpoly y hy
  have hba : (0 : ℝ) < b - a := sub_pos.2 hab
  have hsub : ∀ x ∈ Set.uIcc a b, ((x : ℂ), y) ∈ U := fun x hx => by
    rw [Set.uIcc_of_le hab.le] at hx
    exact hUK x ⟨ha.trans hx.1, hx.2.trans hb⟩ y hy
  have h1 : ∫ x in a..b, ‖deriv (fun z : ℂ => f (z, y)) (x : ℂ)‖ =
      ∫ x in a..b, ‖p.derivative.eval (x : ℂ)‖ := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    have hev : (fun z : ℂ => f (z, y)) =ᶠ[nhds (x : ℂ)] fun z => p.eval z := by
      have : ∀ᶠ z in nhds (x : ℂ), (z, y) ∈ U :=
        ((Continuous.prodMk_left y).continuousAt).preimage_mem_nhds (hU.mem_nhds (hsub x hx))
      filter_upwards [this] with z hz using hp z hz
    rw [hev.deriv_eq, Polynomial.deriv]
  have h2 : ∫ x in a..b, ‖f ((x : ℂ), y)‖ = ∫ x in a..b, ‖p.eval (x : ℂ)‖ :=
    intervalIntegral.integral_congr fun x hx => by simp only [hp _ (hsub x hx)]
  rw [h1, h2]
  set q : ℂ[X] := p.comp (C ((b - a : ℝ) : ℂ) * X + C (a : ℂ)) with hq_def
  have hqdeg : q.natDegree ≤ m := by
    calc q.natDegree ≤ p.natDegree * (C ((b - a : ℝ) : ℂ) * X + C (a : ℂ)).natDegree :=
          natDegree_comp_le
      _ ≤ m * 1 := Nat.mul_le_mul hpdeg (by compute_degree!)
      _ = m := mul_one m
  have hqe : ∀ t : ℝ, q.eval (t : ℂ) = p.eval (((b - a) * t + a : ℝ) : ℂ) := by
    intro t
    simp [q]
  have hqd : ∀ t : ℝ, q.derivative.eval (t : ℂ) =
      ((b - a : ℝ) : ℂ) * p.derivative.eval (((b - a) * t + a : ℝ) : ℂ) := by
    intro t
    simp [q, derivative_comp]
  have key := hC0 (fun k => q.coeff k)
  simp only [G, N, ← eval_eq_P q hqdeg, ← deriv_eval_eq_D q hqdeg, hqe, hqd, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hba] at key
  rw [intervalIntegral.integral_const_mul] at key
  have e1 := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1)
    (fun x : ℝ => ‖p.derivative.eval (x : ℂ)‖) hba.ne' a
  have e2 := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1)
    (fun x : ℝ => ‖p.eval (x : ℂ)‖) hba.ne' a
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at e1 e2
  rw [e1, e2, mul_inv_cancel_left₀ hba.ne'] at key
  calc _ ≤ _ := key
    _ = _ := by rw [div_eq_mul_inv]; ring
