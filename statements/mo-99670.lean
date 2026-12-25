import Mathlib

/-!
# Nilpotent Thickenings, Square-Zero Deformation Torsors, and Infinitesimal Kernels (MO 99670)

Source: https://mathoverflow.net/q/99670
Claims live in Question body and Comment C[3]:
- Question asks about deforming an abelian scheme along a nilpotent thickening `Spec R → Spec S`
  of Artinian local rings (lifting across nilpotent ideals, reduced by factoring into square-zero
  extensions).
- Comment C[3] notes that when a pullback morphism of group schemes is injective on tangent
  spaces (`H¹(𝒪)`), it is unramified and its kernel has trivial infinitesimal part.

Conventions mapped to Mathlib:
- Given commutative rings `S` (`Type u`) and ideals `I : Ideal S`:
  1. **Square-zero factorization of nilpotent thickenings**: for every `k : ℕ` with `1 ≤ k`, the
     canonical quotient map `Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ k)) :
     (S ⧸ I ^ (k + 1)) →+* (S ⧸ I ^ k)` is surjective and its kernel is **square-zero**
     (`∀ x y ∈ ker, x * y = 0`). Moreover, if `I ^ n = ⊥` (`1 ≤ n`), then `S ⧸ I ^ n ≃+* S`,
     so `S →+* S ⧸ I` factors through `n - 1` successive square-zero thickenings.
  2. **Square-zero deformation torsor under derivations**: for any commutative ring `K : Type u`,
     `K`-algebras `A S R : Type u`, surjective `K`-algebra hom `π : S →ₐ[K] R` whose kernel `I`
     is square-zero (`∀ x y ∈ I, x * y = 0`), and `K`-algebra hom `f₀ : A →ₐ[K] R`:
     - The difference `d a := g₁ a - g₂ a` of any two lifts `g₁, g₂ : A →ₐ[K] S` of `f₀` is an
       `I`-valued `K`-derivation relative to `g₂` (`d a ∈ I`, additive, vanishes on `algebraMap K A k`,
       `d (a * b) = g₂ a * d b + g₂ b * d a`).
     - Conversely, adding any such `I`-valued `K`-derivation `d` to a lift `g` yields another
       `K`-algebra lift `g + d` of `f₀`, giving a bijection between lifts of `f₀` and `I`-valued
       `K`-derivations relative to `g` (in particular, unique lift if only `d = 0` exists).
  3. **Trivial infinitesimal kernel from injective differential**: given a commutative square of
     group homomorphisms `pH.comp f = f₀.comp pG`, `f` maps `ker pG` into `ker pH`, and if the
     restricted differential `ker pG → ker pH` is injective, then `ker f ⊓ ker pG = ⊥`.

What is not stated: Grothendieck's theorem on unobstructedness of abelian schemes (`H²(X, T_X)`
vanishing), Mumford's rigidity theorem recovering the group law, or Bertini's connectedness theorem.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_99670

/-- Predicate for an `I`-valued `K`-derivation `d : A → S` relative to `g : A →ₐ[K] S`. -/
def IsAlgDeriv {K A S : Type u} [CommRing K] [CommRing A] [CommRing S]
    [Algebra K A] [Algebra K S] (I : Set S) (g : A →ₐ[K] S) (d : A → S) : Prop :=
  (∀ a, d a ∈ I) ∧
  (∀ a b, d (a + b) = d a + d b) ∧
  (∀ k : K, d (algebraMap K A k) = 0) ∧
  (∀ a b, d (a * b) = g a * d b + g b * d a)

/-- Factoring nilpotent thickenings into square-zero extensions `S/I^(k+1) → S/I^k`, the
derivation torsor structure on `K`-algebra lifts across square-zero thickenings (plus uniqueness
when derivations vanish), and triviality of `ker f ⊓ ker pG` from an injective differential. -/
theorem main : (∀ (S : Type u) [CommRing S] (I : Ideal S), (∀ k : ℕ, 1 ≤ k → let q : (S ⧸ I ^ (k + 1)) →+* (S ⧸ I ^ k) := Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ k)); Function.Surjective q ∧ ∀ x y, q x = 0 → q y = 0 → x * y = 0) ∧ (∀ n : ℕ, I ^ n = ⊥ → Nonempty ((S ⧸ I ^ n) ≃+* S))) ∧ (∀ (K A S R : Type u) [CommRing K] [CommRing A] [CommRing S] [CommRing R] [Algebra K A] [Algebra K S] [Algebra K R] (π : S →ₐ[K] R), (∀ x y : S, π x = 0 → π y = 0 → x * y = 0) → ∀ (f₀ : A →ₐ[K] R) (g : A →ₐ[K] S), π.comp g = f₀ → Nonempty ({g' : A →ₐ[K] S // π.comp g' = f₀} ≃ {d : A → S // IsAlgDeriv {x : S | π x = 0} g d}) ∧ ((∀ d : A → S, IsAlgDeriv {x : S | π x = 0} g d → d = 0) → ∀ g' : A →ₐ[K] S, π.comp g' = f₀ → g' = g)) ∧ (∀ (G₁ G₀ H₁ H₀ : Type u) [Group G₁] [Group G₀] [Group H₁] [Group H₀] (f : G₁ →* H₁) (f₀ : G₀ →* H₀) (pG : G₁ →* G₀) (pH : H₁ →* H₀), pH.comp f = f₀.comp pG → (∀ x : G₁, pG x = 1 → pH (f x) = 1) ∧ ((∀ x y : G₁, pG x = 1 → pG y = 1 → f x = f y → x = y) → f.ker ⊓ pG.ker = ⊥)) := by sorry

end OMA.S_mo_99670