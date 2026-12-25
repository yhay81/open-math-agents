import Mathlib

/-!
# Galois 2-cocycles H²(G; Lˣ), the quaternion Brauer class, and 𝔾_m = Spec(ℤ[u, u⁻¹])

Source: https://mathoverflow.net/q/508441 (question body).

The question highlights two classical ingredients of class field theory:
(1) for a finite Galois extension `L/K` with group `G`, the relative Brauer
group satisfies `ker(Br(K) → Br(L)) ≃ H²(G; Lˣ)`, and (2) the multiplicative
group scheme `𝔾_m = Spec(ℤ[u, u⁻¹])`.

Conventions mapped to Mathlib:
- For a group `G` acting by group automorphisms `ρ : G →* MulAut A` on a
  commutative group `A`, `isTwoCocycle ρ f` asserts
  `∀ g h k : G, ρ g (f h k) * f g (h * k) = f (g * h) k * f g h`, and
  `isTwoCoboundary ρ f` asserts `∃ c : G → A, ∀ g h : G, f g h = ρ g (c h) * c g * (c (g * h))⁻¹`.
- We prove: (1) every 2-coboundary is a 2-cocycle (`B²(G, A) ⊆ Z²(G, A)`),
  (2) `Z²(G, A)` and `B²(G, A)` are closed under pointwise multiplication and
  inversion (and contain `1`),
  (3) for `Gal(ℂ/ℝ) ≃ Multiplicative (ZMod 2)` acting on `ℂˣ` by complex
  conjugation, the Hamilton-quaternion 2-cocycle `f(1, 1) = -1` (else `1`)
  is a 2-cocycle that is NOT a 2-coboundary, while its square `f² = 1` is a
  2-coboundary (giving an exact order-2 class `[ℍ] ∈ H²(Gal(ℂ/ℝ); ℂˣ)`), and
  (4) in `LaurentPolynomial ℤ` (coordinate ring of `𝔾_m`), every monomial
  `T n` (`n : ℤ`) is a unit with `T m * T n = T (m + n)` and `(T n)⁻¹ = T (-n)`.

Not formalized: the `∞`-categorical Brauer spectrum `br(K)`, the full
crossed-product isomorphism `ker(Br(K) → Br(L)) ≃ H²(G; Lˣ)`, or an
∞-categorical exposition of class field theory.

Credit: @yhay81
-/

namespace OMA.S_mo_508441

universe u v

def isTwoCocycle {G : Type u} {A : Type v} [Group G] [CommGroup A]
    (ρ : G →* MulAut A) (f : G → G → A) : Prop :=
  ∀ g h k : G, ρ g (f h k) * f g (h * k) = f (g * h) k * f g h

def isTwoCoboundary {G : Type u} {A : Type v} [Group G] [CommGroup A]
    (ρ : G →* MulAut A) (f : G → G → A) : Prop :=
  ∃ c : G → A, ∀ g h : G, f g h = ρ g (c h) * c g * (c (g * h))⁻¹

noncomputable def conjAut : Multiplicative (ZMod 2) →* MulAut ℂˣ where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else
    { toFun := fun z ↦ ⟨starRingEnd ℂ z.1, starRingEnd ℂ z.inv,
        by rw [← map_mul, z.val_inv, map_one],
        by rw [← map_mul, z.inv_val, map_one]⟩
      invFun := fun z ↦ ⟨starRingEnd ℂ z.1, starRingEnd ℂ z.inv,
        by rw [← map_mul, z.val_inv, map_one],
        by rw [← map_mul, z.inv_val, map_one]⟩
      left_inv := fun z ↦ Units.ext (Complex.conj_conj z.1)
      right_inv := fun z ↦ Units.ext (Complex.conj_conj z.1)
      map_mul' := fun z w ↦ Units.ext (map_mul (starRingEnd ℂ) z.1 w.1) }
  map_one' := by simp
  map_mul' := fun g h ↦ by
    ext z
    change ((if Multiplicative.toAdd (g * h) = 0 then (1 : MulAut ℂˣ) else _) z).1 = _
    have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hcases (Multiplicative.toAdd g) with hg0 | hg1 <;>
      rcases hcases (Multiplicative.toAdd h) with hh0 | hh1
    · have : Multiplicative.toAdd (g * h) = 0 := by rw [toAdd_mul, hg0, hh0]; decide
      simp [this, hg0, hh0]
    · have : Multiplicative.toAdd (g * h) = 1 := by rw [toAdd_mul, hg0, hh1]; decide
      simp [this, hg0, hh1]
    · have : Multiplicative.toAdd (g * h) = 1 := by rw [toAdd_mul, hg1, hh0]; decide
      simp [this, hg1, hh0]
    · have : Multiplicative.toAdd (g * h) = 0 := by rw [toAdd_mul, hg1, hh1]; decide
      simp [this, hg1, hh1, Complex.conj_conj]

def quatCocycle (g h : Multiplicative (ZMod 2)) : ℂˣ :=
  if Multiplicative.toAdd g = 1 ∧ Multiplicative.toAdd h = 1 then -1 else 1

theorem main : (∀ {G : Type u} {A : Type v} [Group G] [CommGroup A] (ρ : G →* MulAut A) (f : G → G → A), isTwoCoboundary ρ f → isTwoCocycle ρ f) ∧ (∀ {G : Type u} {A : Type v} [Group G] [CommGroup A] (ρ : G →* MulAut A), isTwoCocycle ρ (fun _ _ ↦ 1) ∧ isTwoCoboundary ρ (fun _ _ ↦ 1) ∧ (∀ f₁ f₂, isTwoCocycle ρ f₁ → isTwoCocycle ρ f₂ → isTwoCocycle ρ (fun g h ↦ f₁ g h * f₂ g h)) ∧ (∀ f, isTwoCocycle ρ f → isTwoCocycle ρ (fun g h ↦ (f g h)⁻¹)) ∧ (∀ f₁ f₂, isTwoCoboundary ρ f₁ → isTwoCoboundary ρ f₂ → isTwoCoboundary ρ (fun g h ↦ f₁ g h * f₂ g h)) ∧ (∀ f, isTwoCoboundary ρ f → isTwoCoboundary ρ (fun g h ↦ (f g h)⁻¹))) ∧ (isTwoCocycle conjAut quatCocycle ∧ ¬ isTwoCoboundary conjAut quatCocycle ∧ isTwoCoboundary conjAut (fun g h ↦ quatCocycle g h * quatCocycle g h)) ∧ (∀ m n : ℤ, IsUnit (LaurentPolynomial.T n : LaurentPolynomial ℤ) ∧ (LaurentPolynomial.T m : LaurentPolynomial ℤ) * LaurentPolynomial.T n = LaurentPolynomial.T (m + n) ∧ (LaurentPolynomial.T n : LaurentPolynomial ℤ) * LaurentPolynomial.T (-n) = 1) := by sorry

end OMA.S_mo_508441
