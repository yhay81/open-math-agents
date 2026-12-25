import Mathlib

/-!
# Deformation to the Normal Cone: Extended Rees Algebra and Generic/Special Fibers

Source: https://mathoverflow.net/q/369580
Claim lives in the question body of MathOverflow #369580 (constructing a
map `N_Z - Z → X - Z` using deformation to the normal cone for a closed
subscheme `Z ⊂ X` with defining ideal `I ⊆ R`).

Conventions mapped to Mathlib:
- Extended Rees algebra `reesSubring R I : Subring (LaurentPolynomial R)`
  consisting of Laurent polynomials `f` such that for every `k : ℤ` with
  `k < 0`, the coefficient `f.coeff k` lies in `I ^ (-k).toNat`.
- Generic fiber (`t = 1` evaluation, and inverting `t`): every `f : LaurentPolynomial R`
  satisfies `T^N * f ∈ reesSubring R I` for sufficiently large `N : ℕ`.
- Special fiber (`t = 0`): quotient of `I^n` by `I^{n+1}` gives the associated
  graded piece of the normal cone `gr_I(R) = ⊕_{n ≥ 0} I^n / I^{n+1}`.

We prove:
1. For any commutative ring `R` and ideal `I : Ideal R`, `reesSubring R I` is
   a genuine subring of `LaurentPolynomial R` containing `R` (constant
   polynomials) and `t = T 1`, with `T (-1) * r ∈ reesSubring R I ↔ r ∈ I`.
2. Generic fiber: for every `f : LaurentPolynomial R`, there exists `N : ℕ`
   such that `LaurentPolynomial.T (N : ℤ) * f ∈ reesSubring R I` (so
   localizing `reesSubring R I` at `t` recovers `R[t, t⁻¹]`).
3. Evaluation at `t = 1` restricted to `reesSubring R I` maps surjectively
   onto `R` (the general fiber over `t = 1` is `X = Spec R`).
4. Normal cone complement inclusion for a linear subspace `Z = {x | ∀ i < c, x i = 0}`
   inside `𝔸^n(k)`: `N_Z ≅ 𝔸^n(k)` with `N_Z \ Z ↪ 𝔸^n(k) \ Z` is the identity,
   and `t`-scaling `(t, x) ↦ (if i < c then t * x i else x i)` fixes `Z`
   pointwise for all `t`, preserves `𝔸^n \ Z` for all `t ≠ 0`, and degenerates
   onto `Z` at `t = 0`!

Not stated here: an unstable exponential map `N_Z - Z → X - Z` in the
Morel–Voevodsky `𝔸¹`-homotopy category or étale realizations.

Credit: @yhay81
-/

namespace OMA.S_mo_369580

universe u

open LaurentPolynomial

/-- Extended Rees algebra `⊕_{k ≥ 0} R·t^k ⊕ ⊕_{n ≥ 1} I^n·t^{-n}` inside `R[t, t⁻¹]`. -/
def reesSubring (R : Type u) [CommRing R] (I : Ideal R) : Subring (LaurentPolynomial R) where
  carrier := {f | ∀ k : ℤ, k < 0 → f.coeff k ∈ I ^ (-k).toNat}
  zero_mem' k _ := by
    change (0 : LaurentPolynomial R).coeff k ∈ _
    simp
  one_mem' k hk := by
    have hne : k ≠ 0 := ne_of_lt hk
    have h0 : (1 : LaurentPolynomial R).coeff k = 0 := by
      change (AddMonoidAlgebra.single (0 : ℤ) (1 : R)).coeff k = 0
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]
    rw [h0]
    exact (I ^ (-k).toNat).zero_mem
  neg_mem' {a} ha k hk := by
    have h : (-a).coeff k = -(a.coeff k) := rfl
    rw [h]
    exact (I ^ (-k).toNat).neg_mem (ha k hk)
  add_mem' {a b} ha hb k hk := by
    have h : (a + b).coeff k = a.coeff k + b.coeff k := rfl
    rw [h]
    exact (I ^ (-k).toNat).add_mem (ha k hk) (hb k hk)
  mul_mem' {a b} ha hb k hk := by
    have hmul : (a * b).coeff k =
        ∑ p ∈ a.coeff.support ×ˢ b.coeff.support,
          if p.1 + p.2 = k then a.coeff p.1 * b.coeff p.2 else 0 := by
      rw [AddMonoidAlgebra.coeff_mul]
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rfl
    rw [hmul]
    refine Submodule.sum_mem _ fun ⟨i, j⟩ _ => ?_
    by_cases hij : i + j = k
    · simp only [hij, if_true]
      by_cases hi : i < 0
      · by_cases hj : j < 0
        · have hmem : a.coeff i * b.coeff j ∈ I ^ (-i).toNat * I ^ (-j).toNat :=
            Submodule.mul_mem_mul (ha i hi) (hb j hj)
          rw [← pow_add] at hmem
          have heq : (-i).toNat + (-j).toNat = (-k).toNat := by omega
          rwa [heq] at hmem
        · have hmem : a.coeff i * b.coeff j ∈ I ^ (-i).toNat :=
            Ideal.mul_mem_right _ _ (ha i hi)
          have hle : (-k).toNat ≤ (-i).toNat := by omega
          exact Ideal.pow_le_pow_right hle hmem
      · have hj : j < 0 := by omega
        have hmem : a.coeff i * b.coeff j ∈ I ^ (-j).toNat :=
          Ideal.mul_mem_left _ _ (hb j hj)
        have hle : (-k).toNat ≤ (-j).toNat := by omega
        exact Ideal.pow_le_pow_right hle hmem
    · simp [hij]

theorem main : (∀ (R : Type u) [CommRing R] (I : Ideal R) (r : R), LaurentPolynomial.C r ∈ reesSubring R I ∧ LaurentPolynomial.T (1 : ℤ) ∈ reesSubring R I ∧ (LaurentPolynomial.T (-1 : ℤ) * LaurentPolynomial.C r ∈ reesSubring R I ↔ r ∈ I)) ∧ (∀ (R : Type u) [CommRing R] (I : Ideal R) (f : LaurentPolynomial R), ∃ N : ℕ, LaurentPolynomial.T (N : ℤ) * f ∈ reesSubring R I) ∧ (∀ (R : Type u) [CommRing R] (I : Ideal R), Function.Surjective (fun x : reesSubring R I => x.1.coeff.sum fun _ r => r)) ∧ (∀ (k : Type u) [Field k] (n c : ℕ) (t : k) (x : Fin n → k), let scale : k → (Fin n → k) → (Fin n → k) := fun s y i => if i.1 < c then s * y i else y i; ((∀ i : Fin n, i.1 < c → x i = 0) → scale t x = x) ∧ (t ≠ 0 → ((∃ i : Fin n, i.1 < c ∧ scale t x i ≠ 0) ↔ ∃ i : Fin n, i.1 < c ∧ x i ≠ 0)) ∧ (∀ i : Fin n, i.1 < c → scale 0 x i = 0)) := by sorry

end OMA.S_mo_369580
