import OMAStatements.S_mo_268215

theorem OMA.solution : type_of% @OMA.S_mo_268215.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Newton-Girard recurrence
    intro R _ _ Z N _
    have hrefl : ∀ (A : PowerSeries R) (f : ℕ → R) (n : ℕ),
        ∑ x ∈ Finset.range (n + 1), PowerSeries.coeff x A * f (n - x + 1) =
        ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff (n - k) A * f (k + 1) := by
      intro A f n
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h1 : n + 1 - 1 - k = n - k := by omega
      have h2 : n - (n - k) = k := by omega
      rw [h1, h2]
    constructor
    · intro h n
      have hc := congrArg (PowerSeries.coeff n) h
      simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
      rw [hrefl] at hc
      exact hc
    · intro h
      ext n
      simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [hrefl]
      exact h n
  · -- (2) Uniqueness
    intro R _ _ Z N M hZ0 hN hM n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have h1 := congrArg (PowerSeries.coeff n) (hN.symm.trans hM)
      simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        PowerSeries.coeff_mk] at h1
      have hrefl2 : ∀ f : ℕ → R,
          ∑ x ∈ Finset.range (n + 1), PowerSeries.coeff x Z * f (n - x + 1) =
          ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff (n - k) Z * f (k + 1) := by
        intro f
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have h1' : n + 1 - 1 - k = n - k := by omega
        have h2' : n - (n - k) = k := by omega
        rw [h1', h2']
      rw [hrefl2 N, hrefl2 M, Finset.sum_range_succ, Finset.sum_range_succ] at h1
      have hpref : ∑ k ∈ Finset.range n, PowerSeries.coeff (n - k) Z * N (k + 1) =
          ∑ k ∈ Finset.range n, PowerSeries.coeff (n - k) Z * M (k + 1) :=
        Finset.sum_congr rfl fun k hk => by rw [ih k (Finset.mem_range.mp hk)]
      rw [hpref] at h1
      have hlast : PowerSeries.coeff 0 Z * N (n + 1) = PowerSeries.coeff 0 Z * M (n + 1) := by
        simpa using add_left_cancel h1
      have h0 : PowerSeries.coeff 0 Z = 1 := by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hZ0
      simpa [h0] using hlast
  · -- (3) Additivity under products
    intro R _ _ Z1 Z2 N1 N2 h1 h2
    have hderiv_mul : ∀ (A B : PowerSeries R),
        PowerSeries.mk (fun n => ((n + 1 : ℕ) : R) * PowerSeries.coeff (n + 1) (A * B)) =
          PowerSeries.mk (fun n => ((n + 1 : ℕ) : R) * PowerSeries.coeff (n + 1) A) * B +
          A * PowerSeries.mk (fun n => ((n + 1 : ℕ) : R) * PowerSeries.coeff (n + 1) B) := by
      intro A B
      ext n
      simp only [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hrhs :
          (∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : R) * PowerSeries.coeff (k + 1) A * PowerSeries.coeff (n - k) B) +
          (∑ k ∈ Finset.range (n + 1), PowerSeries.coeff (n - k) A * (((k + 1 : ℕ) : R) * PowerSeries.coeff (k + 1) B)) =
          ∑ k ∈ Finset.range (n + 2), ((n + 1 : ℕ) : R) * (PowerSeries.coeff k A * PowerSeries.coeff (n + 1 - k) B) := by
        have h2' : ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff (n - k) A * (((k + 1 : ℕ) : R) * PowerSeries.coeff (k + 1) B) =
            ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k A * (((n + 1 - k : ℕ) : R) * PowerSeries.coeff (n + 1 - k) B) := by
          rw [← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have h1 : n + 1 - 1 - k = n - k := by omega
          have h2 : n - (n - k) = k := by omega
          have h3 : n - k + 1 = n + 1 - k := by omega
          rw [h1, h2, h3]
        have h1' : ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : R) * PowerSeries.coeff (k + 1) A * PowerSeries.coeff (n - k) B =
            ∑ k ∈ Finset.range (n + 2), ((k : ℕ) : R) * PowerSeries.coeff k A * PowerSeries.coeff (n + 1 - k) B := by
          rw [Finset.sum_range_succ' (f := fun k => ((k : ℕ) : R) * PowerSeries.coeff k A * PowerSeries.coeff (n + 1 - k) B)]
          simp [show ∀ k, n + 1 - (k + 1) = n - k by intro k; omega]
        have h2'' : ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k A * (((n + 1 - k : ℕ) : R) * PowerSeries.coeff (n + 1 - k) B) =
            ∑ k ∈ Finset.range (n + 2), PowerSeries.coeff k A * (((n + 1 - k : ℕ) : R) * PowerSeries.coeff (n + 1 - k) B) := by
          symm; rw [Finset.sum_range_succ]; simp
        rw [h1', h2', h2'', ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hnat : ((n + 1 : ℕ) : R) = ((k : ℕ) : R) + ((n + 1 - k : ℕ) : R) := by
          rw [← Nat.cast_add]; exact congrArg (Nat.cast (R := R)) (by omega)
        rw [hnat]; ring
      have hrhs_match :
          ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k A * (((n - k + 1 : ℕ) : R) * PowerSeries.coeff (n - k + 1) B) =
          ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff (n - k) A * (((k + 1 : ℕ) : R) * PowerSeries.coeff (k + 1) B) := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have h1 : n + 1 - 1 - k = n - k := by omega
        have h2 : n - (n - k) = k := by omega
        rw [h1, h2]
      rw [Finset.mul_sum, ← hrhs, ← hrhs_match]
    rw [hderiv_mul Z1 Z2, h1, h2]
    have hadd_mk : PowerSeries.mk (fun n => N1 (n + 1) + N2 (n + 1)) =
        PowerSeries.mk (fun n => N1 (n + 1)) + PowerSeries.mk (fun n => N2 (n + 1)) := by
      ext n; simp [PowerSeries.coeff_mk]
    rw [hadd_mk]; ring
  · -- (4) Geometric factor
    intro R _ _ c
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsum : ∑ k ∈ Finset.range (n + 1), c ^ k * c ^ (n - k + 1) =
        ∑ _k ∈ Finset.range (n + 1), c ^ (n + 1) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [← pow_add]; congr 1
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · -- (5) Functoriality under ring hom
    intro R S _ _ _ _ μ Z N h
    ext n
    have hc := congrArg (fun p => μ (PowerSeries.coeff n p)) h
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, PowerSeries.coeff_map,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_mul, map_sum, map_natCast] at hc ⊢
    exact hc
