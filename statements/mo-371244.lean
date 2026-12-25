import Mathlib

/-!
# Conjugation-Invariant Real Parts and Rational Subalgebras in Hodge Theory

Source: https://mathoverflow.net/questions/371244 (question body on the
rational de Rham lattice `H^k_{dR}(X_ℚ, ℚ) ⊂ H^k(X, ℂ)` and Dolbeault forms).

Given a `ℂ`-vector space `V` with a conjugate-linear involution
`conj : V → V` (`conj (v + w) = conj v + conj w`, `conj (c • v) = star c • conj v`,
`conj (conj v) = v`):
1. Real-imaginary decomposition: define `V_ℝ := {w : V | conj w = w}`. Every
   `v : V` decomposes uniquely as `v = x + I • y` with `x, y ∈ V_ℝ`, namely
   `x = (1/2) • (v + conj v)` and `y = (-(I/2)) • (v - conj v)`.
2. Hodge symmetry: for subspaces `Hpq, Hqp : Submodule ℂ V` with
   `∀ u, u ∈ Hpq ↔ conj u ∈ Hqp`, if `u ∈ Hpq`, then `u + conj u` and
   `Complex.I • (u - conj u)` both lie in `V_ℝ ∩ (Hpq ⊔ Hqp)`.
3. For a `ℂ`-algebra `A` with a ring involution `conj : A ≃+* A` extending
   complex conjugation on `ℂ`, the fixed subring `{a : A | conj a = a}` is
   closed under addition, multiplication, and `ℚ`-scalar multiplication (preserving
   rational cohomology subalgebras).

What is not formalized: hypercohomology of the algebraic de Rham complex or
formality quasi-isomorphisms of Guillén–Navarro–Pascual–Roig.

Credit: @yhay81
-/

namespace OMA.S_mo_371244

theorem main : (∀ (V : Type) [AddCommGroup V] [Module ℂ V] (conj : V → V), (∀ v w : V, conj (v + w) = conj v + conj w) → (∀ (c : ℂ) (v : V), conj (c • v) = starRingEnd ℂ c • conj v) → (∀ v : V, conj (conj v) = v) → (∀ v : V, ∃! p : V × V, conj p.1 = p.1 ∧ conj p.2 = p.2 ∧ v = p.1 + Complex.I • p.2) ∧ (∀ (Hpq Hqp : Submodule ℂ V), (∀ u : V, u ∈ Hpq ↔ conj u ∈ Hqp) → ∀ u ∈ Hpq, (conj (u + conj u) = u + conj u ∧ u + conj u ∈ Hpq ⊔ Hqp) ∧ (conj (Complex.I • (u - conj u)) = Complex.I • (u - conj u) ∧ Complex.I • (u - conj u) ∈ Hpq ⊔ Hqp))) ∧ (∀ (A : Type) [Ring A] [Algebra ℂ A] (conj : A ≃+* A), (∀ c : ℂ, conj (algebraMap ℂ A c) = algebraMap ℂ A (starRingEnd ℂ c)) → ∀ a b : A, conj a = a → conj b = b → conj (a + b) = a + b ∧ conj (a * b) = a * b ∧ ∀ q : ℚ, conj (algebraMap ℂ A (q : ℂ) * a) = algebraMap ℂ A (q : ℂ) * a) := by sorry

end OMA.S_mo_371244
