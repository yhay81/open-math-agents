import OMAStatements.S_mo_383363

open OMA.S_mo_383363

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383363.main) := by
  rintro ⟨k, hk, hnt, hSurj⟩
  let g : PowerSeries (LaurentPolynomial k) :=
    PowerSeries.mk fun n : ℕ => LaurentPolynomial.T (-(n : ℤ))
  obtain ⟨f, hf⟩ := hSurj g
  let S : Finset ℕ := f.coeff.support.image Int.natAbs
  let N : ℕ := S.sup id + 1
  have hN_not_mem : -(N : ℤ) ∉ f.coeff.support := by
    intro hmem
    have hNatAbs : Int.natAbs (-(N : ℤ)) ∈ S := Finset.mem_image_of_mem Int.natAbs hmem
    have hle : Int.natAbs (-(N : ℤ)) ≤ S.sup id := Finset.le_sup (f := id) hNatAbs
    have hEq : Int.natAbs (-(N : ℤ)) = N := by omega
    omega
  have hfN : f.coeff (-(N : ℤ)) = 0 := Finsupp.notMem_support_iff.mp hN_not_mem
  have hcoeff := congrArg (PowerSeries.coeff (R := LaurentPolynomial k) N) hf
  rw [canonicalMap, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at hcoeff
  have hval := congrArg (fun p : LaurentPolynomial k => p.coeff (-(N : ℤ))) hcoeff
  change (Finsupp.mapRange (PowerSeries.coeff (R := k) N) (map_zero _) f.coeff) (-(N : ℤ)) =
    (LaurentPolynomial.T (-(N : ℤ)) : LaurentPolynomial k).coeff (-(N : ℤ)) at hval
  rw [Finsupp.mapRange_apply, hfN, map_zero] at hval
  have hT : (LaurentPolynomial.T (-(N : ℤ)) : LaurentPolynomial k).coeff (-(N : ℤ)) = 1 := by
    change (Finsupp.single (-(N : ℤ)) (1 : k)) (-(N : ℤ)) = 1
    exact Finsupp.single_eq_same
  rw [hT] at hval
  exact zero_ne_one hval
