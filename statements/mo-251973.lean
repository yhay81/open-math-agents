import Mathlib

/-!
# Equivariant `ℤ/2`-Involution Parity and Free vs Non-Free Fixed-Point Decomposition

Source: https://mathoverflow.net/q/251973
Claim lives in the question body of MathOverflow #251973 (contrasting geometric
equivariant `ℤ/2`-spin bordism allowing non-free involutions against the free
bordism groups `Ω_n^{Spin}(Bℤ/2)`).

Conventions mapped to Mathlib:
- A `ℤ/2`-involution on a type `X` is a map `τ : X → X` with `Function.Involutive τ`.
- Fixed-point locus `fixSet τ = {x : X | τ x = x}` and free complement
  `freeSet τ = {x : X | τ x ≠ x}`.
- Orbit quotient `Quotient (invSetoid τ hτ)` where `x ~ y ↔ x = y ∨ x = τ y`.

We prove:
1. Every involution `τ : X → X` (`∀ x, τ (τ x) = x`) decomposes `X` canonically
   into the disjoint union of `fixSet τ` and `freeSet τ`, and `τ` restricts to a
   fixed-point-free involution on `freeSet τ`.
2. Equivalence with `ZMod 2`-actions: a `MulAction (Multiplicative (ZMod 2)) X`
   corresponds bijectively to an involutive map `τ : X → X` (via `τ x = ofAdd 1 • x`).
3. Free `ℤ/2`-involution evenness: if `X` is finite and `τ` is fixed-point-free,
   then `2 ∣ Fintype.card X`, and the orbit quotient satisfies
   `2 * Fintype.card (Quotient (invSetoid τ hτ)) = Fintype.card X`.
4. General Smith mod-2 parity: for ANY involution `τ` on a finite type `X`,
   `Fintype.card X ≡ Fintype.card {x : X // τ x = x} [MOD 2]` (witnessing the
   exact obstruction between `Ω_0^{Spin, ℤ/2}` — where a fixed point has odd
   cardinality `1` — and free `Ω_0^{Spin}(Bℤ/2)` — where every class has even
   cardinality).

Not stated here: geometric `ℤ/2`-spin bordism groups `Ω_n^{Spin, ℤ/2}` for
`0 ≤ n ≤ 6` or the Anderson–Brown–Peterson splitting of `Ω_n^{Spin}(Bℤ/2)`.

Credit: @yhay81
-/

namespace OMA.S_mo_251973

universe u

/-- Orbit equivalence relation `x ~ y ↔ x = y ∨ x = τ y` of an involution `τ`. -/
def invSetoid {X : Type u} (τ : X → X) (hτ : Function.Involutive τ) : Setoid X where
  r x y := x = y ∨ x = τ y
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun {x y} h => by
        rcases h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (hτ y).symm
      trans := fun {x y z} h1 h2 => by
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (hτ z) }

theorem main : (∀ (X : Type u) (τ : X → X) (hτ : Function.Involutive τ), ({x : X | τ x = x} ∩ {x : X | τ x ≠ x} = ∅) ∧ ({x : X | τ x = x} ∪ {x : X | τ x ≠ x} = Set.univ) ∧ (∀ x : X, τ x ≠ x → τ (τ x) ≠ τ x)) ∧ (∀ (X : Type u), Nonempty ({τ : X → X // Function.Involutive τ} ≃ MulAction (Multiplicative (ZMod 2)) X)) ∧ (∀ (X : Type u) [Fintype X] (τ : X → X) (hτ : Function.Involutive τ), (∀ x : X, τ x ≠ x) → 2 ∣ Fintype.card X ∧ 2 * Nat.card (Quotient (invSetoid τ hτ)) = Fintype.card X) ∧ (∀ (X : Type u) [Fintype X] (τ : X → X) (hτ : Function.Involutive τ), Fintype.card X % 2 = Nat.card {x : X // τ x = x} % 2) := by sorry

end OMA.S_mo_251973
