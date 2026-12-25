import OMAStatements.S_mo_67719

namespace OMA.S_mo_67719_Proof

open OMA.S_mo_67719 Complex Filter Topology Asymptotics

-- Part (1): principal symbol anticommutator
private lemma part1 (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ξ : V) (ω : ExteriorAlgebra ℂ V) :
    ExteriorAlgebra.ι ℂ ξ * CliffordAlgebra.contractLeft (innerSL ℂ ξ).toLinearMap ω +
      CliffordAlgebra.contractLeft (innerSL ℂ ξ).toLinearMap (ExteriorAlgebra.ι ℂ ξ * ω) =
        ((‖ξ‖ : ℂ) ^ 2) • ω := by
  have h := CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm ℂ V))
    (innerSL ℂ ξ).toLinearMap ξ ω
  have hinner : (innerSL ℂ ξ).toLinearMap ξ = (‖ξ‖ : ℂ) ^ 2 := by
    change inner ℂ ξ ξ = (‖ξ‖ : ℂ) ^ 2
    exact inner_self_eq_norm_sq_to_K ξ
  have h' : CliffordAlgebra.contractLeft (innerSL ℂ ξ).toLinearMap (ExteriorAlgebra.ι ℂ ξ * ω) =
      ((‖ξ‖ : ℂ) ^ 2) • ω -
        ExteriorAlgebra.ι ℂ ξ * CliffordAlgebra.contractLeft (innerSL ℂ ξ).toLinearMap ω := by
    change CliffordAlgebra.contractLeft (innerSL ℂ ξ).toLinearMap (CliffordAlgebra.ι (0 : QuadraticForm ℂ V) ξ * ω) = _
    rw [h, hinner]
  rw [h']
  abel

-- Part (2): eigenfunctions of the Kodaira operator on the flat torus
private lemma part2 (d : ℕ) (m : Fin d → ℤ) (x : Fin d → ℝ) :
    kodaira (char m) x = (2 * Real.pi ^ 2 * ∑ i, (m i : ℂ) ^ 2) * char m x := by
  have hterm : ∀ i : Fin d,
      deriv (deriv fun s : ℝ => char m (Function.update x i s)) (x i) =
        -(4 * Real.pi ^ 2 * (m i : ℂ) ^ 2) * char m x := by
    intro i
    let c : ℂ := 2 * Real.pi * I * (m i : ℂ)
    let g : ℝ → ℂ := fun s => 2 * Real.pi * I * ∑ j, (m j : ℂ) * (Function.update x i s j : ℂ)
    have hgd : ∀ s : ℝ, HasDerivAt g c s := by
      intro s
      have hsum : HasDerivAt (fun s : ℝ => ∑ j, (m j : ℂ) * (Function.update x i s j : ℂ))
          (m i : ℂ) s := by
        have h1 : ∀ j : Fin d, HasDerivAt (fun s : ℝ => (m j : ℂ) * (Function.update x i s j : ℂ))
            (if j = i then (m i : ℂ) else 0) s := by
          intro j
          by_cases hji : j = i
          · subst hji
            simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (m j : ℂ)
          · simp only [hji, ite_false, Function.update_of_ne hji]
            exact hasDerivAt_const s _
        have hs := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => h1 j
        simpa [Finset.sum_ite_eq'] using hs
      simpa [c, g] using hsum.const_mul (2 * Real.pi * I)
    have hcd1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => char m (Function.update x i s))
        (c * char m (Function.update x i s)) s := by
      intro s
      have hexp := (hgd s).cexp
      simpa [char, g, mul_comm] using hexp
    have hd1_eq : deriv (fun s : ℝ => char m (Function.update x i s)) =
        fun s : ℝ => c * char m (Function.update x i s) := by
      funext s
      exact (hcd1 s).deriv
    rw [hd1_eq]
    have hd2 := ((hcd1 (x i)).const_mul c).deriv
    rw [hd2, Function.update_eq_self]
    have hc2 : c * c = -(4 * Real.pi ^ 2 * (m i : ℂ) ^ 2) := by
      simp only [c]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [← mul_assoc, hc2]
  unfold kodaira
  simp_rw [hterm]
  rw [← Finset.sum_mul]
  have hneg : ∑ i : Fin d, -(4 * Real.pi ^ 2 * (m i : ℂ) ^ 2) =
      -(4 * Real.pi ^ 2 * ∑ i : Fin d, (m i : ℂ) ^ 2) := by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [hneg]
  ring

-- Helper: 1D Gaussian summability over ℤ
private lemma summable_exp_neg_mul_sq_int {a : ℝ} (ha : 0 < a) :
    Summable fun l : ℤ => Real.exp (-a * (l : ℝ) ^ 2) := by
  have hnat : Summable fun k : ℕ => Real.exp (-a * (k : ℝ) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_
      (summable_geometric_of_lt_one (Real.exp_pos (-a)).le (Real.exp_lt_one_iff.mpr (by linarith)))
    intro k
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (k : ℕ) ≤ k ^ 2 := by nlinarith
      exact_mod_cast this
    nlinarith
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := fun s => match s with
        | Sum.inl k => (k : ℤ)
        | Sum.inr k => -((k + 1 : ℕ) : ℤ)
      invFun := fun l => if 0 ≤ l then Sum.inl l.toNat else Sum.inr ((-l - 1).toNat)
      left_inv := by
        rintro (k | k)
        · simp
        · simp; omega
      right_inv := by
        intro l
        by_cases h : 0 ≤ l
        · simp [h]
        · simp [h]; omega }
  have hnat' : Summable (((fun l : ℤ => Real.exp (-a * (l : ℝ) ^ 2)) ∘ e) ∘ Sum.inl) :=
    hnat.congr fun k => by simp [e]
  have hneg' : Summable (((fun l : ℤ => Real.exp (-a * (l : ℝ) ^ 2)) ∘ e) ∘ Sum.inr) :=
    (hnat.comp_injective Nat.succ_injective).congr fun k => by
      simp only [Function.comp_apply, e, Equiv.coe_fn_mk, Int.cast_neg, Int.cast_natCast,
        neg_sq, Nat.succ_eq_add_one]
  rw [← e.summable_iff]
  exact Summable.sum _ hnat' hneg'

-- Helper: 1D shifted Gaussian summability over ℤ
private lemma summable_exp_neg_sub_sq {t : ℝ} (ht : 0 < t) (y : ℝ) :
    Summable fun l : ℤ => Real.exp (-(y - (l : ℝ)) ^ 2 / (2 * t)) := by
  have hbound := (summable_exp_neg_mul_sq_int (a := (1 : ℝ) / (4 * t)) (by positivity)).mul_left
    (Real.exp (y ^ 2 / (2 * t)))
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_ hbound
  intro l
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : (l : ℝ) ^ 2 ≤ 2 * (y - (l : ℝ)) ^ 2 + 2 * y ^ 2 := by nlinarith [sq_nonneg (2 * y - l)]
  have h2t : 0 < 2 * t := by positivity
  have h4t : 0 < 4 * t := by positivity
  rw [show -((1 : ℝ) / (4 * t)) * (l : ℝ) ^ 2 = -(l : ℝ) ^ 2 / (4 * t) by ring]
  field_simp
  nlinarith

-- Helper: 1D Poisson summation via jacobiTheta₂_functional_equation
private lemma theta_1d {t : ℝ} (ht : 0 < t) (y : ℝ) :
    (∑' m : ℤ, cexp (-(t * (2 * Real.pi ^ 2 * (m : ℂ) ^ 2))) *
        cexp (2 * Real.pi * I * (m : ℂ) * (y : ℂ))) =
      (((Real.sqrt (2 * Real.pi * t))⁻¹ *
        ∑' l : ℤ, Real.exp (-(y - (l : ℝ)) ^ 2 / (2 * t)) : ℝ) : ℂ) := by
  let τ : ℂ := 2 * Real.pi * I * (t : ℂ)
  have h2pit : 0 < 2 * Real.pi * t := by positivity
  have hlhs : (∑' m : ℤ, cexp (-(t * (2 * Real.pi ^ 2 * (m : ℂ) ^ 2))) *
      cexp (2 * Real.pi * I * (m : ℂ) * (y : ℂ))) = jacobiTheta₂ (y : ℂ) τ := by
    unfold jacobiTheta₂ jacobiTheta₂_term
    refine tsum_congr fun m => ?_
    rw [← Complex.exp_add]
    congr 1
    simp only [τ]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hlhs, jacobiTheta₂_functional_equation (y : ℂ) τ]
  have hIτ : -I * τ = ((2 * Real.pi * t : ℝ) : ℂ) := by
    simp only [τ]
    push_cast
    linear_combination (2 * Real.pi * (t : ℂ)) * (-Complex.I_sq)
  have hsqrt : (-I * τ) ^ (1 / 2 : ℂ) = ((Real.sqrt (2 * Real.pi * t) : ℝ) : ℂ) := by
    rw [hIτ, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow h2pit.le, ← Real.sqrt_eq_rpow]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hI : I ≠ 0 := Complex.I_ne_zero
  have hinv_tau : (-1 : ℂ) / τ = I / ((2 * Real.pi * t : ℝ) : ℂ) := by
    simp only [τ]; push_cast; field_simp; rw [Complex.I_sq]
  have hy_tau : (y : ℂ) / τ = -I * (y : ℂ) / ((2 * Real.pi * t : ℝ) : ℂ) := by
    simp only [τ]; push_cast; field_simp; rw [Complex.I_sq]; ring
  have hexp0 : -Real.pi * I * (y : ℂ) ^ 2 / τ = ((-(y ^ 2) / (2 * t) : ℝ) : ℂ) := by
    simp only [τ]; push_cast; field_simp
  rw [hsqrt, hexp0, hy_tau, hinv_tau, one_div, ← Complex.ofReal_inv, mul_assoc,
    Complex.ofReal_mul (Real.sqrt (2 * Real.pi * t))⁻¹]
  congr 1
  unfold jacobiTheta₂ jacobiTheta₂_term
  rw [← tsum_mul_left, Complex.ofReal_tsum]
  refine tsum_congr fun l => ?_
  rw [← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

-- Helper: product of norm-summable complex series over Fin d
private lemma prod_tsum_complex {d : ℕ} (f : Fin d → ℤ → ℂ)
    (hf : ∀ i, Summable fun m => ‖f i m‖) :
    Summable (fun m : Fin d → ℤ => ‖∏ i, f i (m i)‖) ∧
      (∑' m : Fin d → ℤ, ∏ i, f i (m i)) = ∏ i, ∑' m : ℤ, f i m := by
  induction d with
  | zero =>
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    have : (∑' m : Fin 0 → ℤ, ∏ i : Fin 0, f i (m i)) = 1 := by
      rw [tsum_fintype]
      simp
    simp
  | succ d ih =>
    obtain ⟨hs_tail, heq_tail⟩ := ih (fun i => f i.succ) (fun i => hf i.succ)
    have hs_head : Summable fun m : ℤ => ‖f 0 m‖ := hf 0
    have hs_prod : Summable fun p : ℤ × (Fin d → ℤ) => ‖f 0 p.1‖ * ‖∏ i, f i.succ (p.2 i)‖ :=
      hs_head.mul_of_nonneg hs_tail (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    let e : ℤ × (Fin d → ℤ) ≃ (Fin (d + 1) → ℤ) := Fin.consEquiv (fun _ => ℤ)
    have hnorm_eq : ∀ p : ℤ × (Fin d → ℤ),
        ‖∏ i : Fin (d + 1), f i (e p i)‖ = ‖f 0 p.1‖ * ‖∏ i : Fin d, f i.succ (p.2 i)‖ := fun p => by
      rw [Fin.prod_univ_succ, norm_mul]; simp [e]
    have hs_all : Summable fun m : Fin (d + 1) → ℤ => ‖∏ i, f i (m i)‖ := by
      rw [← e.summable_iff]
      exact hs_prod.congr fun p => (hnorm_eq p).symm
    refine ⟨hs_all, ?_⟩
    rw [← e.tsum_eq]
    have hterm_eq : ∀ p : ℤ × (Fin d → ℤ),
        (∏ i : Fin (d + 1), f i (e p i)) = f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i) := fun p => by
      rw [Fin.prod_univ_succ]; simp [e]
    simp_rw [hterm_eq]
    rw [← tsum_mul_tsum_of_summable_norm hs_head hs_tail, heq_tail, Fin.prod_univ_succ]

-- Helper: product of nonnegative summable real series over Fin d
private lemma prod_tsum_real {d : ℕ} (f : Fin d → ℤ → ℝ)
    (hnn : ∀ i m, 0 ≤ f i m) (hf : ∀ i, Summable (f i)) :
    (∑' l : Fin d → ℤ, ∏ i, f i (l i)) = ∏ i, ∑' l : ℤ, f i l := by
  have hc := (prod_tsum_complex (fun i l => ((f i l : ℝ) : ℂ)) (fun i => by
    simpa [Complex.norm_real, Real.norm_of_nonneg (hnn i _)] using hf i)).2
  have hcast : ((∑' l : Fin d → ℤ, ∏ i, f i (l i) : ℝ) : ℂ) =
      ((∏ i, ∑' l : ℤ, f i l : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum, Complex.ofReal_prod]
    simpa [Complex.ofReal_prod, Complex.ofReal_tsum] using hc
  exact Complex.ofReal_injective hcast

-- Part (3): spectral sum = lattice sum of Euclidean heat kernels
private lemma part3 (n : ℕ) (t : ℝ) (x : Fin (2 * n) → ℝ) (ht : 0 < t) :
    heat n t x = (((2 * Real.pi * t) ^ n)⁻¹ *
      ∑' l : Fin (2 * n) → ℤ, Real.exp (-(∑ i, (x i - l i) ^ 2) / (2 * t)) : ℝ) := by
  let g (i : Fin (2 * n)) (m : ℤ) : ℂ :=
    cexp (-(t * (2 * Real.pi ^ 2 * (m : ℂ) ^ 2))) * cexp (2 * Real.pi * I * (m : ℂ) * (x i : ℂ))
  let h (i : Fin (2 * n)) (l : ℤ) : ℝ :=
    Real.exp (-(x i - (l : ℝ)) ^ 2 / (2 * t))
  have hg_summ : ∀ i, Summable fun m : ℤ => ‖g i m‖ := by
    intro i
    have hnorm : (fun m : ℤ => ‖g i m‖) =
        fun m : ℤ => Real.exp (-(2 * Real.pi ^ 2 * t) * (m : ℝ) ^ 2) := by
      funext m
      simp only [g, norm_mul, Complex.norm_exp]
      have hre1 : (-(t * (2 * Real.pi ^ 2 * (m : ℂ) ^ 2))).re =
          -(2 * Real.pi ^ 2 * t) * (m : ℝ) ^ 2 := by
        have : -(t * (2 * Real.pi ^ 2 * (m : ℂ) ^ 2)) =
            ((-(2 * Real.pi ^ 2 * t) * (m : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.ofReal_re]
      have hre2 : (2 * Real.pi * I * (m : ℂ) * (x i : ℂ)).re = 0 := by
        have : 2 * Real.pi * I * (m : ℂ) * (x i : ℂ) =
            ((2 * Real.pi * (m : ℝ) * x i : ℝ) : ℂ) * I := by push_cast; ring
        rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
      rw [hre1, hre2, Real.exp_zero, mul_one]
    rw [hnorm]
    exact summable_exp_neg_mul_sq_int (by positivity)
  have hh_summ : ∀ i, Summable (h i) := fun i => summable_exp_neg_sub_sq ht (x i)
  have hheat_eq : heat n t x = ∑' m : Fin (2 * n) → ℤ, ∏ i : Fin (2 * n), g i (m i) := by
    unfold heat char
    refine tsum_congr fun m => ?_
    simp only [g, Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 2
    · rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
  rw [hheat_eq, (prod_tsum_complex g hg_summ).2]
  simp_rw [show ∀ i, (∑' m : ℤ, g i m) =
      (((Real.sqrt (2 * Real.pi * t))⁻¹ * ∑' l : ℤ, h i l : ℝ) : ℂ) from fun i => theta_1d ht (x i)]
  rw [← Complex.ofReal_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  congr 1
  have hsqrt_pow : ((Real.sqrt (2 * Real.pi * t))⁻¹) ^ (2 * n) = ((2 * Real.pi * t) ^ n)⁻¹ := by
    rw [inv_pow, pow_mul, Real.sq_sqrt (by positivity)]
  rw [hsqrt_pow, ← prod_tsum_real h (fun _ _ => (Real.exp_pos _).le) hh_summ]
  congr 1
  refine tsum_congr fun l => ?_
  simp only [h, ← Real.exp_sum]
  congr 1
  rw [← Finset.sum_div, ← Finset.sum_neg_distrib]

-- Helper: geometric tail bound on ∑_{k ≥ 1} exp (-k² / a) for a ≤ 1
private lemma tsum_exp_neg_nat_sq_tail {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / a) ≤ 2 * Real.exp (-1 / a) := by
  have hr_pos : 0 < Real.exp (-1 / a) := Real.exp_pos _
  have hr_le : Real.exp (-1 / a) ≤ 1 / 2 := by
    have : -1 / a ≤ -1 := by rw [div_le_iff₀ ha0]; linarith
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.exp (-1 / a) ≤ Real.exp (-1) := Real.exp_le_exp.mpr this
      _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
      _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by positivity) he2
      _ = 1 / 2 := by norm_num
  have hgeom : Summable fun k : ℕ => Real.exp (-1 / a) * (Real.exp (-1 / a)) ^ k :=
    (summable_geometric_of_lt_one hr_pos.le (by linarith)).mul_left _
  have hle : ∀ k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / a) ≤
      Real.exp (-1 / a) * (Real.exp (-1 / a)) ^ k := by
    intro k
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hk : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
      have : (k + 1 : ℕ) ≤ (k + 1) ^ 2 := by nlinarith
      exact_mod_cast this
    have : (-1 / a) + (k : ℝ) * (-1 / a) = -((k + 1 : ℕ) : ℝ) / a := by push_cast; ring
    rw [this]
    exact div_le_div_of_nonneg_right (by linarith) ha0.le
  calc ∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / a)
      ≤ ∑' k : ℕ, Real.exp (-1 / a) * (Real.exp (-1 / a)) ^ k :=
        (Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hle hgeom).tsum_le_tsum hle hgeom
    _ = Real.exp (-1 / a) * (1 - Real.exp (-1 / a))⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le (by linarith)]
    _ ≤ Real.exp (-1 / a) * 2 := by
        apply mul_le_mul_of_nonneg_left _ hr_pos.le
        have : (1 / 2 : ℝ) ≤ 1 - Real.exp (-1 / a) := by linarith
        calc (1 - Real.exp (-1 / a))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
          _ = 2 := by norm_num
    _ = 2 * Real.exp (-1 / a) := by ring

-- Helper: 1D Gaussian sum at 0 equals 1 + 2 * tail
private lemma tsum_exp_neg_int_sq_eq {a : ℝ} (ha0 : 0 < a) :
    (∑' l : ℤ, Real.exp (-(l : ℝ) ^ 2 / a)) =
      1 + 2 * ∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / a) := by
  have hs : Summable fun l : ℤ => Real.exp (-(l : ℝ) ^ 2 / a) := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      summable_exp_neg_mul_sq_int (a := 1 / a) (by positivity)
  have hpos : Summable fun k : ℕ => Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / a) := by
    have := hs.comp_injective (fun x y (h : ((x + 1 : ℕ) : ℤ) = ((y + 1 : ℕ) : ℤ)) => by omega)
    simpa [Function.comp_def] using this
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := fun s => match s with
        | Sum.inl k => (k : ℤ)
        | Sum.inr k => -((k + 1 : ℕ) : ℤ)
      invFun := fun l => if 0 ≤ l then Sum.inl l.toNat else Sum.inr ((-l - 1).toNat)
      left_inv := by
        rintro (k | k)
        · simp
        · simp; omega
      right_inv := by
        intro l
        by_cases h : 0 ≤ l
        · simp [h]
        · simp [h]; omega }
  have hnat : Summable fun k : ℕ => Real.exp (-(k : ℝ) ^ 2 / a) := by
    have := hs.comp_injective Nat.cast_injective
    simpa [Function.comp_def] using this
  have hL : Summable ((fun c => Real.exp (-((e c : ℤ) : ℝ) ^ 2 / a)) ∘ Sum.inl) :=
    hnat.congr fun k => by simp [e]
  have hR : Summable ((fun c => Real.exp (-((e c : ℤ) : ℝ) ^ 2 / a)) ∘ Sum.inr) :=
    hpos.congr fun k => by simp [e]; ring
  rw [← e.tsum_eq, Summable.tsum_sum hL hR]
  have hleft : ∑' k : ℕ, Real.exp (-((e (Sum.inl k) : ℤ) : ℝ) ^ 2 / a) =
      1 + ∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / a) := by
    have : (fun k : ℕ => Real.exp (-((e (Sum.inl k) : ℤ) : ℝ) ^ 2 / a)) =
        fun k : ℕ => Real.exp (-(k : ℝ) ^ 2 / a) := by funext k; simp [e]
    rw [this, hnat.tsum_eq_zero_add]
    simp
  have hright : ∑' k : ℕ, Real.exp (-((e (Sum.inr k) : ℤ) : ℝ) ^ 2 / a) =
      ∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / a) :=
    tsum_congr fun k => by simp [e]; ring
  rw [hleft, hright]
  ring

-- Helper: uniform decay bound t^{-m} * exp (-c/t) ≤ m! / c^m for t > 0, c > 0
private lemma pow_inv_mul_exp_neg_div_le {t c : ℝ} (ht : 0 < t) (hc : 0 < c) (m : ℕ) :
    (t ^ m)⁻¹ * Real.exp (-c / t) ≤ (m.factorial : ℝ) / c ^ m := by
  have hu : 0 ≤ c / t := by positivity
  have h := Real.pow_div_factorial_le_exp (c / t) hu m
  have hexp_le : Real.exp (-c / t) ≤ (m.factorial : ℝ) / (c / t) ^ m := by
    rw [show -c / t = -(c / t) by ring, Real.exp_neg]
    have hpos : 0 < (c / t) ^ m / (m.factorial : ℝ) := by positivity
    calc (Real.exp (c / t))⁻¹ ≤ ((c / t) ^ m / (m.factorial : ℝ))⁻¹ := inv_anti₀ hpos h
      _ = (m.factorial : ℝ) / (c / t) ^ m := by rw [inv_div]
  calc (t ^ m)⁻¹ * Real.exp (-c / t)
      ≤ (t ^ m)⁻¹ * ((m.factorial : ℝ) / (c / t) ^ m) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = (m.factorial : ℝ) / c ^ m := by rw [div_pow]; field_simp

-- Part (4): asymptotic expansion on the diagonal
private lemma part4 (n N : ℕ) :
    (fun t : ℝ => heat n t 0 - (((2 * Real.pi * t) ^ n)⁻¹ : ℝ))
      =O[𝓝[>] 0] fun t : ℝ => t ^ N := by
  let C : ℝ := ((2 * Real.pi) ^ n)⁻¹ * ((2 * n : ℕ) : ℝ) * (3 : ℝ) ^ (2 * n) * 4 *
    (((n + N).factorial : ℝ) / (1 / 2 : ℝ) ^ (n + N))
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ⟨ht0, ht1⟩
  rw [part3 n t 0 ht0]
  have hsum_eq :
      (∑' l : Fin (2 * n) → ℤ, Real.exp (-(∑ i, ((0 : Fin (2 * n) → ℝ) i - l i) ^ 2) / (2 * t))) =
        (∑' l : ℤ, Real.exp (-(l : ℝ) ^ 2 / (2 * t))) ^ (2 * n) := by
    have h := prod_tsum_real (d := 2 * n)
      (fun _ l => Real.exp (-(l : ℝ) ^ 2 / (2 * t)))
      (fun _ _ => (Real.exp_pos _).le)
      (fun _ => by simpa using summable_exp_neg_sub_sq ht0 0)
    rw [Finset.prod_const, Finset.card_fin] at h
    rw [← h]
    refine tsum_congr fun l => ?_
    rw [← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib]
    congr 3; simp
  rw [← Complex.ofReal_sub, Complex.norm_real, hsum_eq]
  set S : ℝ := ∑' l : ℤ, Real.exp (-(l : ℝ) ^ 2 / (2 * t))
  set ε : ℝ := S - 1
  have hε_nn : 0 ≤ ε := by
    simp only [ε, S, tsum_exp_neg_int_sq_eq (by positivity : 0 < 2 * t)]
    have : 0 ≤ ∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (2 * t)) :=
      tsum_nonneg fun _ => (Real.exp_pos _).le
    linarith
  have hε_le : ε ≤ 4 * Real.exp (-1 / (2 * t)) := by
    simp only [ε, S, tsum_exp_neg_int_sq_eq (by positivity : 0 < 2 * t)]
    have htail := tsum_exp_neg_nat_sq_tail (a := 2 * t) (by positivity) (by linarith)
    linarith
  have hS_le : S ≤ 3 := by
    have he : Real.exp (-1 / (2 * t)) ≤ 1 / 2 := by
      have : -1 / (2 * t) ≤ -1 := by rw [div_le_iff₀ (by positivity)]; linarith
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc Real.exp (-1 / (2 * t)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr this
        _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
        _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by positivity) he2
        _ = 1 / 2 := by norm_num
    linarith
  have hpow_bound : ∀ m : ℕ, 0 ≤ S ^ m - 1 ∧ S ^ m - 1 ≤ (m : ℝ) * (3 : ℝ) ^ m * ε := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      constructor
      · exact sub_nonneg.mpr (one_le_pow₀ (by linarith : 1 ≤ S))
      · have hsplit : S ^ (m + 1) - 1 = S * (S ^ m - 1) + ε := by simp only [ε]; ring
        rw [hsplit]
        have h1 : S * (S ^ m - 1) ≤ 3 * ((m : ℝ) * (3 : ℝ) ^ m * ε) :=
          mul_le_mul hS_le ihm.2 ihm.1 (by norm_num)
        have h2 : ε ≤ (3 : ℝ) ^ (m + 1) * ε := by
          have : (1 : ℝ) ≤ (3 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
          nlinarith
        push_cast
        rw [pow_succ] at h2 ⊢
        nlinarith
  have hdiff : ((2 * Real.pi * t) ^ n)⁻¹ * S ^ (2 * n) - ((2 * Real.pi * t) ^ n)⁻¹ =
      ((2 * Real.pi * t) ^ n)⁻¹ * (S ^ (2 * n) - 1) := by ring
  rw [hdiff, Real.norm_of_nonneg (mul_nonneg (by positivity) (hpow_bound (2 * n)).1),
    Real.norm_of_nonneg (pow_nonneg ht0.le N)]
  have hdec := pow_inv_mul_exp_neg_div_le ht0 (c := 1 / 2) (by norm_num) (n + N)
  have hpow_split : ((2 * Real.pi * t) ^ n)⁻¹ * Real.exp (-1 / (2 * t)) =
      ((2 * Real.pi) ^ n)⁻¹ * ((t ^ (n + N))⁻¹ * Real.exp (-(1 / 2) / t)) * t ^ N := by
    rw [mul_pow, pow_add, show -1 / (2 * t) = -(1 / 2) / t by ring]
    field_simp
  calc ((2 * Real.pi * t) ^ n)⁻¹ * (S ^ (2 * n) - 1)
      ≤ ((2 * Real.pi * t) ^ n)⁻¹ * (((2 * n : ℕ) : ℝ) * (3 : ℝ) ^ (2 * n) * (4 * Real.exp (-1 / (2 * t)))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (hpow_bound (2 * n)).2.trans (mul_le_mul_of_nonneg_left hε_le (by positivity))
    _ = ((2 * n : ℕ) : ℝ) * (3 : ℝ) ^ (2 * n) * 4 *
          (((2 * Real.pi * t) ^ n)⁻¹ * Real.exp (-1 / (2 * t))) := by ring
    _ = ((2 * n : ℕ) : ℝ) * (3 : ℝ) ^ (2 * n) * 4 *
          (((2 * Real.pi) ^ n)⁻¹ * ((t ^ (n + N))⁻¹ * Real.exp (-(1 / 2) / t)) * t ^ N) := by
        rw [hpow_split]
    _ ≤ ((2 * n : ℕ) : ℝ) * (3 : ℝ) ^ (2 * n) * 4 *
          (((2 * Real.pi) ^ n)⁻¹ * (((n + N).factorial : ℝ) / (1 / 2 : ℝ) ^ (n + N)) * t ^ N) := by
        gcongr
    _ = C * t ^ N := by simp only [C]; ring

-- Helper: 1D uniform bound on shifted Gaussian sum
private lemma tsum_shifted_le_three {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8) (y : ℝ) :
    ∑' l : ℤ, Real.exp (-(y - (l : ℝ)) ^ 2 / (2 * t)) ≤ 3 := by
  let l0 : ℤ := round y
  have hshift : (∑' l : ℤ, Real.exp (-(y - (l : ℝ)) ^ 2 / (2 * t))) =
      ∑' k : ℤ, Real.exp (-(y - (l0 : ℝ) - (k : ℝ)) ^ 2 / (2 * t)) := by
    let e : ℤ ≃ ℤ := Equiv.addLeft l0
    rw [← e.tsum_eq]
    refine tsum_congr fun k => ?_; simp [e]; congr 2; ring
  rw [hshift]
  have hdist : |y - (l0 : ℝ)| ≤ 1 / 2 := abs_sub_round y
  have hle : ∀ k : ℤ, Real.exp (-(y - (l0 : ℝ) - (k : ℝ)) ^ 2 / (2 * t)) ≤
      Real.exp (-(k : ℝ) ^ 2 / (8 * t)) := by
    intro k
    apply Real.exp_le_exp.mpr
    by_cases hk : k = 0
    · subst hk
      simp only [Int.cast_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, neg_zero, zero_div]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [sq_nonneg (y - (l0 : ℝ))]) (by positivity)
    · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      have htri : |(k : ℝ)| / 2 ≤ |y - (l0 : ℝ) - (k : ℝ)| := by
        have h1 : |(k : ℝ)| - |y - (l0 : ℝ)| ≤ |(k : ℝ) - (y - (l0 : ℝ))| :=
          abs_sub_abs_le_abs_sub _ _
        have h2 : |(k : ℝ) - (y - (l0 : ℝ))| = |y - (l0 : ℝ) - (k : ℝ)| := abs_sub_comm _ _
        linarith
      have hsq : (k : ℝ) ^ 2 / 4 ≤ (y - (l0 : ℝ) - (k : ℝ)) ^ 2 := by
        have h1 : (|(k : ℝ)| / 2) ^ 2 ≤ |y - (l0 : ℝ) - (k : ℝ)| ^ 2 :=
          pow_le_pow_left₀ (by positivity) htri 2
        rw [div_pow, sq_abs, sq_abs] at h1
        norm_num at h1
        exact h1
      have : -(y - (l0 : ℝ) - (k : ℝ)) ^ 2 / (2 * t) ≤ -((k : ℝ) ^ 2 / 4) / (2 * t) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith [show -((k : ℝ) ^ 2 / 4) / (2 * t) = -(k : ℝ) ^ 2 / (8 * t) by ring]
  have hs_rhs : Summable fun k : ℤ => Real.exp (-(k : ℝ) ^ 2 / (8 * t)) := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      summable_exp_neg_mul_sq_int (a := 1 / (8 * t)) (by positivity)
  have hs_lhs : Summable fun k : ℤ => Real.exp (-(y - (l0 : ℝ) - (k : ℝ)) ^ 2 / (2 * t)) :=
    Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hle hs_rhs
  have htail := tsum_exp_neg_nat_sq_tail (a := 8 * t) (by positivity) (by linarith)
  have he : Real.exp (-1 / (8 * t)) ≤ 1 / 2 := by
    have : -1 / (8 * t) ≤ -1 := by rw [div_le_iff₀ (by positivity)]; linarith
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.exp (-1 / (8 * t)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr this
      _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
      _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by positivity) he2
      _ = 1 / 2 := by norm_num
  calc ∑' k : ℤ, Real.exp (-(y - (l0 : ℝ) - (k : ℝ)) ^ 2 / (2 * t))
      ≤ ∑' k : ℤ, Real.exp (-(k : ℝ) ^ 2 / (8 * t)) := hs_lhs.tsum_le_tsum hle hs_rhs
    _ = 1 + 2 * ∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (8 * t)) :=
        tsum_exp_neg_int_sq_eq (by positivity)
    _ ≤ 1 + 2 * (2 * Real.exp (-1 / (8 * t))) := by linarith
    _ ≤ 3 := by linarith

-- Part (5): rapid decay off the diagonal
private lemma part5 (n N : ℕ) (x : Fin (2 * n) → ℝ) (hx : ∃ i, ∀ l : ℤ, x i ≠ l) :
    (fun t : ℝ => heat n t x) =O[𝓝[>] 0] fun t : ℝ => t ^ N := by
  obtain ⟨i0, hi0⟩ := hx
  let l0 : ℤ := round (x i0)
  let δ : ℝ := |x i0 - (l0 : ℝ)|
  have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr (hi0 l0))
  have hδ_le : δ ≤ 1 / 2 := abs_sub_round (x i0)
  let c : ℝ := δ ^ 2 / 4
  have hc_pos : 0 < c := by positivity
  let C : ℝ := ((2 * Real.pi) ^ n)⁻¹ * (3 : ℝ) ^ (2 * n) *
    (((n + N).factorial : ℝ) / c ^ (n + N))
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 16 by norm_num)] with t ⟨ht0, ht1⟩
  rw [part3 n t x ht0, Complex.norm_real]
  have hfactor : (∑' l : Fin (2 * n) → ℤ, Real.exp (-(∑ i, (x i - l i) ^ 2) / (2 * t))) =
      ∏ i : Fin (2 * n), ∑' l : ℤ, Real.exp (-(x i - (l : ℝ)) ^ 2 / (2 * t)) := by
    have heq := prod_tsum_real (d := 2 * n)
      (fun i l => Real.exp (-(x i - (l : ℝ)) ^ 2 / (2 * t)))
      (fun _ _ => (Real.exp_pos _).le)
      (fun i => summable_exp_neg_sub_sq ht0 (x i))
    rw [← heq]
    refine tsum_congr fun l => ?_
    rw [← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib]
  rw [hfactor]
  have hi0_bound : ∑' l : ℤ, Real.exp (-(x i0 - (l : ℝ)) ^ 2 / (2 * t)) ≤
      3 * Real.exp (-c / t) := by
    have hshift : (∑' l : ℤ, Real.exp (-(x i0 - (l : ℝ)) ^ 2 / (2 * t))) =
        ∑' k : ℤ, Real.exp (-(x i0 - (l0 : ℝ) - (k : ℝ)) ^ 2 / (2 * t)) := by
      let e : ℤ ≃ ℤ := Equiv.addLeft l0
      rw [← e.tsum_eq]
      refine tsum_congr fun k => ?_; simp [e]; congr 2; ring
    rw [hshift]
    have hle : ∀ k : ℤ, Real.exp (-(x i0 - (l0 : ℝ) - (k : ℝ)) ^ 2 / (2 * t)) ≤
        Real.exp (-c / t) * Real.exp (-(k : ℝ) ^ 2 / (16 * t)) := by
      intro k
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : δ ^ 2 / 2 + (k : ℝ) ^ 2 / 8 ≤ (x i0 - (l0 : ℝ) - (k : ℝ)) ^ 2 := by
        by_cases hk : k = 0
        · subst hk
          simp only [Int.cast_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, zero_div, add_zero, δ, sq_abs]
          nlinarith [sq_nonneg (x i0 - l0)]
        · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
          have htri : |(k : ℝ)| / 2 ≤ |x i0 - (l0 : ℝ) - (k : ℝ)| := by
            have h1 : |(k : ℝ)| - |x i0 - (l0 : ℝ)| ≤ |(k : ℝ) - (x i0 - (l0 : ℝ))| :=
              abs_sub_abs_le_abs_sub _ _
            have h2 : |(k : ℝ) - (x i0 - (l0 : ℝ))| = |x i0 - (l0 : ℝ) - (k : ℝ)| :=
              abs_sub_comm _ _
            linarith
          have hsqk : (k : ℝ) ^ 2 / 4 ≤ (x i0 - (l0 : ℝ) - (k : ℝ)) ^ 2 := by
            have h1 : (|(k : ℝ)| / 2) ^ 2 ≤ |x i0 - (l0 : ℝ) - (k : ℝ)| ^ 2 :=
              pow_le_pow_left₀ (by positivity) htri 2
            rw [div_pow, sq_abs, sq_abs] at h1
            norm_num at h1
            exact h1
          have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith [sq_abs (k : ℝ)]
          have hδ2 : δ ^ 2 ≤ 1 / 4 := by nlinarith
          linarith
      have hc_eq : -c / t + -(k : ℝ) ^ 2 / (16 * t) = -(δ ^ 2 / 2 + (k : ℝ) ^ 2 / 8) / (2 * t) := by
        simp only [c]; ring
      rw [hc_eq]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hs_rhs : Summable fun k : ℤ => Real.exp (-c / t) * Real.exp (-(k : ℝ) ^ 2 / (16 * t)) :=
      (by simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        summable_exp_neg_mul_sq_int (a := 1 / (16 * t)) (by positivity) :
          Summable fun k : ℤ => Real.exp (-(k : ℝ) ^ 2 / (16 * t))).mul_left _
    have hs_lhs : Summable fun k : ℤ => Real.exp (-(x i0 - (l0 : ℝ) - (k : ℝ)) ^ 2 / (2 * t)) :=
      Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hle hs_rhs
    have htail := tsum_exp_neg_nat_sq_tail (a := 16 * t) (by positivity) (by linarith)
    have he : Real.exp (-1 / (16 * t)) ≤ 1 / 2 := by
      have : -1 / (16 * t) ≤ -1 := by rw [div_le_iff₀ (by positivity)]; linarith
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc Real.exp (-1 / (16 * t)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr this
        _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
        _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by positivity) he2
        _ = 1 / 2 := by norm_num
    calc ∑' k : ℤ, Real.exp (-(x i0 - (l0 : ℝ) - (k : ℝ)) ^ 2 / (2 * t))
        ≤ ∑' k : ℤ, Real.exp (-c / t) * Real.exp (-(k : ℝ) ^ 2 / (16 * t)) :=
          hs_lhs.tsum_le_tsum hle hs_rhs
      _ = Real.exp (-c / t) * (1 + 2 * ∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (16 * t))) := by
          rw [tsum_mul_left, tsum_exp_neg_int_sq_eq (by positivity)]
      _ ≤ Real.exp (-c / t) * 3 := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          linarith
      _ = 3 * Real.exp (-c / t) := by ring
  have hprod_le : (∏ i : Fin (2 * n), ∑' l : ℤ, Real.exp (-(x i - (l : ℝ)) ^ 2 / (2 * t))) ≤
      (3 : ℝ) ^ (2 * n) * Real.exp (-c / t) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    have hrest : ∏ i ∈ Finset.univ.erase i0,
        ∑' l : ℤ, Real.exp (-(x i - (l : ℝ)) ^ 2 / (2 * t)) ≤ (3 : ℝ) ^ (2 * n - 1) := by
      calc ∏ i ∈ Finset.univ.erase i0, ∑' l : ℤ, Real.exp (-(x i - (l : ℝ)) ^ 2 / (2 * t))
          ≤ ∏ _i ∈ Finset.univ.erase i0, (3 : ℝ) :=
            Finset.prod_le_prod (fun _ _ => tsum_nonneg fun _ => (Real.exp_pos _).le)
              (fun i _ => tsum_shifted_le_three ht0 (by linarith) (x i))
        _ = (3 : ℝ) ^ (Finset.univ.erase i0).card := by rw [Finset.prod_const]
        _ = (3 : ℝ) ^ (2 * n - 1) := by rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_fin]
    have hcard_pos : 1 ≤ 2 * n := by have := i0.isLt; omega
    calc (∑' l : ℤ, Real.exp (-(x i0 - (l : ℝ)) ^ 2 / (2 * t))) *
            ∏ i ∈ Finset.univ.erase i0, ∑' l : ℤ, Real.exp (-(x i - (l : ℝ)) ^ 2 / (2 * t))
        ≤ (3 * Real.exp (-c / t)) * (3 : ℝ) ^ (2 * n - 1) :=
          mul_le_mul hi0_bound hrest
            (Finset.prod_nonneg fun _ _ => tsum_nonneg fun _ => (Real.exp_pos _).le)
            (by positivity)
      _ = (3 : ℝ) ^ (2 * n) * Real.exp (-c / t) := by
          have : (3 : ℝ) * (3 : ℝ) ^ (2 * n - 1) = (3 : ℝ) ^ (2 * n) := by
            conv_rhs => rw [show 2 * n = (2 * n - 1) + 1 by omega, pow_succ']
          rw [← this]; ring
  have hnn : 0 ≤ ((2 * Real.pi * t) ^ n)⁻¹ *
      ∏ i : Fin (2 * n), ∑' l : ℤ, Real.exp (-(x i - (l : ℝ)) ^ 2 / (2 * t)) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => tsum_nonneg fun _ => (Real.exp_pos _).le)
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (pow_nonneg ht0.le N)]
  have hdec := pow_inv_mul_exp_neg_div_le ht0 hc_pos (n + N)
  have hpow_split : ((2 * Real.pi * t) ^ n)⁻¹ * Real.exp (-c / t) =
      ((2 * Real.pi) ^ n)⁻¹ * ((t ^ (n + N))⁻¹ * Real.exp (-c / t)) * t ^ N := by
    rw [mul_pow, pow_add]; field_simp
  calc ((2 * Real.pi * t) ^ n)⁻¹ *
          ∏ i : Fin (2 * n), ∑' l : ℤ, Real.exp (-(x i - (l : ℝ)) ^ 2 / (2 * t))
      ≤ ((2 * Real.pi * t) ^ n)⁻¹ * ((3 : ℝ) ^ (2 * n) * Real.exp (-c / t)) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = (3 : ℝ) ^ (2 * n) * (((2 * Real.pi * t) ^ n)⁻¹ * Real.exp (-c / t)) := by ring
    _ = (3 : ℝ) ^ (2 * n) * (((2 * Real.pi) ^ n)⁻¹ * ((t ^ (n + N))⁻¹ * Real.exp (-c / t)) * t ^ N) := by
        rw [hpow_split]
    _ ≤ (3 : ℝ) ^ (2 * n) * (((2 * Real.pi) ^ n)⁻¹ * (((n + N).factorial : ℝ) / c ^ (n + N)) * t ^ N) := by
        gcongr
    _ = C * t ^ N := by simp only [C]; ring

end OMA.S_mo_67719_Proof

theorem OMA.solution : type_of% @OMA.S_mo_67719.main :=
  ⟨OMA.S_mo_67719_Proof.part1, OMA.S_mo_67719_Proof.part2,
   OMA.S_mo_67719_Proof.part3, OMA.S_mo_67719_Proof.part4,
   OMA.S_mo_67719_Proof.part5⟩
