import OMAStatements.S_mo_242942
import Mathlib

open OMA.S_mo_242942

theorem OMA.solution : type_of% @OMA.S_mo_242942.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ I q
    have hsq : ∀ x y : R ⧸ I ^ 2, q x = 0 → q y = 0 → x * y = 0 := by
      intro x y hx hy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk I a = 0 at hx
      change Ideal.Quotient.mk I b = 0 at hy
      rw [Ideal.Quotient.eq_zero_iff_mem] at hx hy
      change Ideal.Quotient.mk (I ^ 2) (a * b) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, sq]
      exact Ideal.mul_mem_mul hx hy
    refine ⟨Ideal.Quotient.factor_surjective (Ideal.pow_le_self two_ne_zero), ?_, hsq, ?_, ?_⟩
    · intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      constructor
      · intro hx
        change Ideal.Quotient.mk I a = 0 at hx
        exact ⟨a, (Ideal.Quotient.eq_zero_iff_mem).mp hx, rfl⟩
      · rintro ⟨b, hb, hba⟩
        have h1 : q (Ideal.Quotient.mk (I ^ 2) b) = 0 := by
          change Ideal.Quotient.mk I b = 0
          exact (Ideal.Quotient.eq_zero_iff_mem).mpr hb
        rwa [hba] at h1
    · intro r₁ r₂ x hr hx
      have hd : q (r₁ - r₂) = 0 := by rw [map_sub, hr, sub_self]
      exact sub_eq_zero.mp (by rw [← sub_mul]; exact hsq (r₁ - r₂) x hd hx)
    · intro f₁ f₂
      exact Ideal.Quotient.eq
  · intro R _ I M _ _ hann D hleib
    have hvan : ∀ x ∈ I ^ 2, D x = 0 := by
      intro x hx
      rw [sq] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb
        rw [hleib a b, hann a ha (D b), hann b hb (D a), add_zero]
      · intro u v hu hv
        rw [map_add, hu, hv, add_zero]
    exact ⟨hvan, fun f₁ f₂ hdiff => sub_eq_zero.mp (by rw [← map_sub]; exact hvan _ hdiff)⟩
  · intro K _ I f₁ f₂ f₃
    have hx1 : MvPolynomial.X (1 : Fin 3) ∈ I :=
      Ideal.subset_span (by simp)
    have hx2 : MvPolynomial.X (2 : Fin 3) ∈ I :=
      Ideal.subset_span (by simp)
    refine ⟨?_, ?_, ?_⟩
    · have heq : f₁ - f₂ = -(MvPolynomial.X 1 * MvPolynomial.X 1 +
          MvPolynomial.X 2 * MvPolynomial.X 2) := by
        dsimp [f₁, f₂]; ring
      rw [heq]
      apply (I ^ 2).neg_mem
      apply (I ^ 2).add_mem
      · rw [sq]; exact Ideal.mul_mem_mul hx1 hx1
      · rw [sq]; exact Ideal.mul_mem_mul hx2 hx2
    · intro hmem
      let φ : MvPolynomial (Fin 3) K → K :=
        fun p => MvPolynomial.eval 0 (MvPolynomial.pderiv 1 p)
      have hvanI : ∀ r ∈ I, MvPolynomial.eval (0 : Fin 3 → K) r = 0 := by
        intro r hr
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
        · rintro p (rfl | rfl) <;> simp
        · simp
        · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
        · intro a b _ hb; rw [smul_eq_mul, map_mul, hb, mul_zero]
      have hvanI2 : ∀ r ∈ I ^ 2, φ r = 0 := by
        intro r hr
        rw [sq] at hr
        refine Submodule.mul_induction_on hr ?_ ?_
        · intro a ha b hb
          dsimp [φ]
          rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
            hvanI a ha, hvanI b hb]
          simp
        · intro a b ha hb
          dsimp [φ] at ha hb ⊢
          rw [map_add, map_add, ha, hb, add_zero]
      have h0 : φ (f₁ - f₃) = 0 := hvanI2 _ hmem
      have h1 : φ (f₁ - f₃) = 1 := by
        dsimp [φ, f₁, f₃]
        simp [MvPolynomial.pderiv_X_of_ne (show (2 : Fin 3) ≠ 1 by decide)]
      exact one_ne_zero (h1.symm.trans h0)
    · intro j t
      have hzero : MvPolynomial.eval ![t, 0, 0] (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) K) = 0 := by
        simp
      have hzero2 : MvPolynomial.eval ![t, 0, 0] (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) K) = 0 := by
        simp
      dsimp [f₁, f₂]
      simp only [map_add, sq, Derivation.leibniz, smul_eq_mul, map_mul, hzero, hzero2,
        zero_mul, add_zero]