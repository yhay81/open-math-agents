import OMAStatements.S_mo_369580
import Mathlib

open OMA.S_mo_369580 LaurentPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_369580.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ I r
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      have hne : k ≠ 0 := ne_of_lt hk
      have h0 : (LaurentPolynomial.C r).coeff k = 0 := by
        change (AddMonoidAlgebra.single (0 : ℤ) r).coeff k = 0
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]
      rw [h0]; exact (I ^ (-k).toNat).zero_mem
    · intro k hk
      have hne : (1 : ℤ) ≠ k := by omega
      have h0 : (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial R).coeff k = 0 := by
        change (AddMonoidAlgebra.single (1 : ℤ) (1 : R)).coeff k = 0
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm]
      rw [h0]; exact (I ^ (-k).toNat).zero_mem
    · have hcoeff : ∀ k : ℤ,
          (LaurentPolynomial.T (-1 : ℤ) * LaurentPolynomial.C r).coeff k =
          if k = -1 then r else 0 := by
        intro k
        change (AddMonoidAlgebra.single (-1 : ℤ) (1 : R) * AddMonoidAlgebra.single (0 : ℤ) r).coeff k = _
        rw [AddMonoidAlgebra.single_mul_single, add_zero, one_mul, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply]
        simp [eq_comm]
      constructor
      · intro hmem
        have h1 := hmem (-1) (by omega)
        rw [hcoeff (-1), if_pos rfl] at h1
        simpa using h1
      · intro hr k hk
        rw [hcoeff k]
        by_cases h : k = -1
        · subst h; simp [hr]
        · simp [h]
  · intro R _ I f
    by_cases hne : f.coeff.support.Nonempty
    · let m : ℤ := f.coeff.support.min' hne
      let N : ℕ := (-m).toNat
      refine ⟨N, fun k hk => ?_⟩
      have hshift : (LaurentPolynomial.T (N : ℤ) * f).coeff k = f.coeff (k - N) := by
        change (AddMonoidAlgebra.single (N : ℤ) (1 : R) * f).coeff k = f.coeff (k - N)
        rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (k - N) (fun m' _ => by omega), one_mul]
      rw [hshift]
      have hnotmem : k - (N : ℤ) ∉ f.coeff.support := by
        intro hmem
        have hge : m ≤ k - (N : ℤ) := Finset.min'_le _ _ hmem
        omega
      have h0 : f.coeff (k - N) = 0 := Finsupp.notMem_support_iff.mp hnotmem
      rw [h0]
      exact (I ^ (-k).toNat).zero_mem
    · refine ⟨0, fun k hk => ?_⟩
      have hf0 : f = 0 := by
        have hs : f.coeff.support = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        exact AddMonoidAlgebra.ext (Finsupp.ext fun j =>
          Finsupp.notMem_support_iff.mp (by rw [hs]; simp))
      rw [hf0, mul_zero]
      exact (reesSubring R I).zero_mem k hk
  · intro R _ I r
    refine ⟨⟨LaurentPolynomial.C r, fun k hk => ?_⟩, ?_⟩
    · have hne : k ≠ 0 := ne_of_lt hk
      have h0 : (LaurentPolynomial.C r).coeff k = 0 := by
        change (AddMonoidAlgebra.single (0 : ℤ) r).coeff k = 0
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]
      rw [h0]; exact (I ^ (-k).toNat).zero_mem
    · change (AddMonoidAlgebra.single (0 : ℤ) r).coeff.sum (fun _ x => x) = r
      rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl]
  · intro k _ n c t x
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro hZ
      funext i
      by_cases hi : i.1 < c
      · simp [hi, hZ i hi]
      · simp [hi]
    · intro ht
      constructor
      · rintro ⟨i, hi, hne⟩
        refine ⟨i, hi, fun hx0 => hne ?_⟩
        simp [hi, hx0]
      · rintro ⟨i, hi, hne⟩
        refine ⟨i, hi, ?_⟩
        simp [hi, ht, hne]
    · intro i hi
      simp [hi]
