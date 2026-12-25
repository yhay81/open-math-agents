import OMAStatements.S_mo_258536
import Mathlib

open OMA.S_mo_258536 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_258536.main := by
  intro n
  unfold K
  have hpi : Fintype.piFinset (fun _ : Fin 1 => Finset.Icc 1 n) =
      (Finset.Icc 1 n).image (fun l : ℕ => fun _ : Fin 1 => l) := by
    ext f
    simp only [Fintype.mem_piFinset, Finset.mem_image, Finset.mem_Icc]
    constructor
    · intro hf; exact ⟨f 0, hf 0, funext fun j => by fin_cases j; rfl⟩
    · rintro ⟨l, hl, rfl⟩ j; fin_cases j; exact hl
  rw [hpi, Finset.prod_image (fun a _ b _ hab => congrFun hab 0)]
  simp only [Fin.sum_univ_one]
  set N : ℕ := 2 * n + 1
  have hNpos : 0 < N := by omega
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hprim : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hNpos.ne'
  let P : Polynomial ℂ := ∑ i ∈ Finset.range N, X ^ i
  let Q : Polynomial ℂ := ∏ l ∈ Finset.Icc 1 (2 * n), (X - C (ζ ^ l))
  have hPQ : P = Q := by
    have hP_mul : (X - 1) * P = X ^ N - 1 := by
      have : ∀ k : ℕ, (X - 1 : Polynomial ℂ) * ∑ i ∈ Finset.range k, X ^ i = X ^ k - 1 := by
        intro k; induction k with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
      exact this N
    have hQ_mul : (X - 1) * Q = ∏ l ∈ Finset.range N, (X - C (ζ ^ l)) := by
      have hsplit : Finset.range N = insert 0 (Finset.Icc 1 (2 * n)) := by
        ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.prod_insert (by simp)]
      simp [Q]
    have hroots : ∏ l ∈ Finset.range N, (X - C (ζ ^ l)) = X ^ N - 1 := by
      have hmem : ∀ l ∈ Finset.range N, (X ^ N - 1 : Polynomial ℂ).IsRoot (ζ ^ l) := by
        intro l _
        simp only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_one]
        rw [← pow_mul, mul_comm l N, pow_mul, hprim.pow_eq_one, one_pow, sub_self]
      have hinj : Set.InjOn (fun l : ℕ => ζ ^ l) (Finset.range N) := by
        intro a ha b hb hab
        exact hprim.injOn_pow ha hb hab
      have hdiv : ∏ l ∈ Finset.range N, (X - C (ζ ^ l)) ∣ X ^ N - 1 := by
        refine Finset.prod_dvd_of_coprime ?_ ?_
        · intro a ha b hb hab
          refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_
          exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun heq => hab (hinj ha hb heq))
        · intro l hl
          exact Polynomial.dvd_iff_isRoot.mpr (hmem l hl)
      have hmonic1 : (∏ l ∈ Finset.range N, (X - C (ζ ^ l))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun l _ => Polynomial.monic_X_sub_C _
      have hmonic2 : (X ^ N - 1 : Polynomial ℂ).Monic :=
        Polynomial.monic_X_pow_sub_C 1 hNpos.ne'
      have hdeg1 : (∏ l ∈ Finset.range N, (X - C (ζ ^ l))).natDegree = N := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun l _ => Polynomial.monic_X_sub_C _)]
        simp [← map_pow, Polynomial.natDegree_X_sub_C]
      have hdeg2 : (X ^ N - 1 : Polynomial ℂ).natDegree = N := by
        simpa using (Polynomial.natDegree_X_pow_sub_C (n := N) (r := (1 : ℂ)))
      rcases hdiv with ⟨r, hr⟩
      have hr0 : r ≠ 0 := fun hz => hmonic2.ne_zero (by rw [hr, hz, mul_zero])
      have hdegr : r.natDegree = 0 := by
        have := congrArg Polynomial.natDegree hr
        rw [Polynomial.natDegree_mul hmonic1.ne_zero hr0, hdeg1, hdeg2] at this
        omega
      have hrC := Polynomial.eq_C_of_natDegree_eq_zero hdegr
      have hlc : r.coeff 0 = 1 := by
        have hlc_eq := congrArg Polynomial.leadingCoeff hr
        rw [hmonic2.leadingCoeff, Polynomial.leadingCoeff_mul, hmonic1.leadingCoeff, one_mul,
          hrC, Polynomial.leadingCoeff_C] at hlc_eq
        exact hlc_eq.symm
      rw [hr, hrC, hlc, map_one, mul_one]
    have hmul_eq : (X - 1 : Polynomial ℂ) * P = (X - 1 : Polynomial ℂ) * Q := by
      rw [hP_mul, ← hroots, ← hQ_mul]
    exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (1 : ℂ)) hmul_eq
  have heval : P.eval (-1) = Q.eval (-1) := congrArg (Polynomial.eval (-1)) hPQ
  have hPeval : P.eval (-1) = 1 := by
    have hmul : (-1 - 1 : ℂ) * P.eval (-1) = (-1 : ℂ) ^ N - 1 := by
      have : ∀ k : ℕ, (X - 1 : Polynomial ℂ) * ∑ i ∈ Finset.range k, X ^ i = X ^ k - 1 := by
        intro k; induction k with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
      have h := congrArg (Polynomial.eval (-1)) (this N)
      simpa [P] using h
    have hpow : (-1 : ℂ) ^ N = -1 := by
      change (-1 : ℂ) ^ (2 * n + 1) = -1
      rw [pow_succ, pow_mul]; norm_num
    rw [hpow] at hmul
    linear_combination -hmul / 2
  have hQeval : Q.eval (-1) =
      ∏ l ∈ Finset.Icc 1 n, (((4 * Real.cos (Real.pi * (l : ℝ) / N) ^ 2 : ℝ) : ℂ)) := by
    rw [show Q.eval (-1) = ∏ l ∈ Finset.Icc 1 (2 * n), (-1 - ζ ^ l) by
      simp [Q, Polynomial.eval_prod]]
    have hpart : Finset.Icc 1 (2 * n) =
        Finset.Icc 1 n ∪ (Finset.Icc 1 n).image (fun l => N - l) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hm : m ≤ n
        · exact Or.inl ⟨h1, hm⟩
        · exact Or.inr ⟨N - m, ⟨by omega, by omega⟩, by omega⟩
      · rintro (⟨h1, h2⟩ | ⟨l, ⟨h1, h2⟩, rfl⟩) <;> omega
    have hdisj : Disjoint (Finset.Icc 1 n) ((Finset.Icc 1 n).image (fun l => N - l)) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      rcases Finset.mem_image.mp hm2 with ⟨l, hl, rfl⟩
      simp only [Finset.mem_Icc] at hm1 hl
      omega
    have hinj_sub : Set.InjOn (fun l : ℕ => N - l) (Finset.Icc 1 n) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      dsimp only at hab
      omega
    rw [hpart, Finset.prod_union hdisj, Finset.prod_image hinj_sub, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l hl => ?_
    have hl_le : l ≤ N := by simp only [Finset.mem_Icc] at hl; omega
    have hpair : ζ ^ (N - l) = starRingEnd ℂ (ζ ^ l) := by
      have hmul : ζ ^ (N - l) * ζ ^ l = 1 := by
        rw [← pow_add, Nat.sub_add_cancel hl_le, hprim.pow_eq_one]
      have hnorm : ζ ^ l * starRingEnd ℂ (ζ ^ l) = 1 := by
        have hz : ζ ^ l = Complex.exp (2 * Real.pi * (l : ℝ) / N * Complex.I) := by
          simp only [ζ, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
        rw [hz, ← Complex.exp_conj]
        simp only [map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
        rw [← Complex.exp_add]
        have hz0 : (2 * (Real.pi : ℂ) * ((l : ℝ) : ℂ) / (N : ℂ) * Complex.I) +
            (2 * (Real.pi : ℂ) * ((l : ℝ) : ℂ) / (N : ℂ) * -Complex.I) = 0 := by ring
        rw [hz0, Complex.exp_zero]
      have hne : ζ ^ l ≠ 0 := by
        intro hz; rw [hz, zero_mul] at hnorm; exact zero_ne_one hnorm
      exact mul_left_cancel₀ hne (by rw [mul_comm, hmul, hnorm])
    rw [hpair]
    have hθ : ζ ^ l = Complex.exp ((2 * (Real.pi * (l : ℝ) / N) : ℝ) * Complex.I) := by
      simp only [ζ, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hprod_val : (-1 - ζ ^ l) * (-1 - starRingEnd ℂ (ζ ^ l)) =
        1 + 2 * ((ζ ^ l).re : ℂ) + (ζ ^ l * starRingEnd ℂ (ζ ^ l)) := by
      have hre : ζ ^ l + starRingEnd ℂ (ζ ^ l) = 2 * ((ζ ^ l).re : ℂ) := by
        simpa [Complex.ofReal_mul] using Complex.add_conj (ζ ^ l)
      linear_combination hre
    rw [hprod_val]
    have hnorm : ζ ^ l * starRingEnd ℂ (ζ ^ l) = 1 := by
      rw [hθ, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      rw [← Complex.exp_add]
      have : ((2 * (Real.pi * (l : ℝ) / N) : ℝ) : ℂ) * Complex.I +
          ((2 * (Real.pi * (l : ℝ) / N) : ℝ) : ℂ) * -Complex.I = 0 := by ring
      rw [this, Complex.exp_zero]
    rw [hnorm]
    have hre_val : (ζ ^ l).re = Real.cos (2 * (Real.pi * (l : ℝ) / N)) := by
      rw [hθ, Complex.exp_ofReal_mul_I_re]
    rw [hre_val]
    have hcos2 : Real.cos (2 * (Real.pi * (l : ℝ) / N)) =
        2 * Real.cos (Real.pi * (l : ℝ) / N) ^ 2 - 1 := Real.cos_two_mul _
    rw [hcos2]
    push_cast
    ring
  rw [hPeval, hQeval] at heval
  have hcast : ((∏ l ∈ Finset.Icc 1 n, 4 * Real.cos (Real.pi * (l : ℝ) / N) ^ 2 : ℝ) : ℂ) =
      (1 : ℂ) := by
    simpa [Complex.ofReal_prod] using heval.symm
  exact_mod_cast hcast
