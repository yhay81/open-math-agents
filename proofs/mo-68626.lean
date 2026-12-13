import OMAStatements.S_mo_68626

open OMA.S_mo_68626 LaurentPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_68626.main := by
  intro R _
  let S : Submonoid (Polynomial R) := Submonoid.powers (Polynomial.X : Polynomial R)
  have hXunit : IsUnit (Polynomial.toLaurent (Polynomial.X : Polynomial R)) := by
    rw [Polynomial.toLaurent_X]
    exact ⟨⟨T 1, T (-1), by rw [← T_add]; simp, by rw [← T_add]; simp⟩, rfl⟩
  let φ : Localization.Away (Polynomial.X : Polynomial R) →+* LaurentPolynomial R :=
    IsLocalization.Away.lift (x := (Polynomial.X : Polynomial R)) (g := Polynomial.toLaurent) hXunit
  have hφ_mk : ∀ (p : Polynomial R) (n : ℕ),
      φ (IsLocalization.mk' (Localization.Away (Polynomial.X : Polynomial R)) p
        (⟨Polynomial.X ^ n, ⟨n, rfl⟩⟩ : S)) * T (n : ℤ) = Polynomial.toLaurent p := by
    intro p n
    have hspec := IsLocalization.mk'_spec (Localization.Away (Polynomial.X : Polynomial R)) p
      (⟨Polynomial.X ^ n, ⟨n, rfl⟩⟩ : S)
    have h1 := congrArg φ hspec
    rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq,
      Polynomial.toLaurent_X_pow] at h1
    exact h1
  refine ⟨RingEquiv.ofBijective φ ⟨?_, ?_⟩⟩
  · intro a b hab
    obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective S a
    obtain ⟨⟨q, ⟨_, m, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective S b
    have hmul : Polynomial.toLaurent (p * Polynomial.X ^ m) =
        Polynomial.toLaurent (q * Polynomial.X ^ n) := by
      rw [map_mul, map_mul, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_X_pow,
        ← hφ_mk p n, ← hφ_mk q m, hab]
      ring
    have heq : p * Polynomial.X ^ m = q * Polynomial.X ^ n := Polynomial.toLaurent_injective hmul
    rw [IsLocalization.mk'_eq_iff_eq]
    exact congrArg (algebraMap (Polynomial R) (Localization.Away (Polynomial.X : Polynomial R)))
      (by dsimp only; rw [mul_comm, heq, mul_comm])
  · intro f
    obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow f
    refine ⟨IsLocalization.mk' (Localization.Away (Polynomial.X : Polynomial R)) p
      (⟨Polynomial.X ^ n, ⟨n, rfl⟩⟩ : S), ?_⟩
    have h1 := hφ_mk p n
    rw [hp] at h1
    have h2 := congrArg (· * T (-(n : ℤ))) h1
    rw [mul_assoc, mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one, mul_one] at h2
    exact h2
