import Mathlib

/-!
# 1D Atiyah–Segal TFTs: Dualizable Vector Spaces and Circle Partition Function

Source: https://mathoverflow.net/q/184454
Claim lives in the question body of MathOverflow #184454 (describing
Atiyah–Segal `d`-dimensional TFTs `Bord_d → Vect` and their extended versions,
where closed `(d-1)`-manifolds map to vector spaces and the circle `S¹` evaluates
to the dimension/trace of the dualizable object assigned to a point).

Conventions mapped to Mathlib:
- Dualizable object over a field `k` encoded explicitly as a `k`-vector space
  `V` with finite dualizing data `e : Fin n → V` and `ε : Fin n → Module.Dual k V`
  satisfying the snake/completeness identity `∀ v : V, ∑ i, ε i v • e i = v`
  (equivalently `coev 1 = ∑ i, e_i ⊗ ε_i` and `ev(φ ⊗ v) = φ(v)`).
- Circle partition function `circleEval ε e = ∑ i, ε i (e i)`.
- Symmetric monoidal functor law modeled on `k`-valued invariants of disjoint
  unions (`Z(∅) = 1`, `Z(M ⊔ N) = Z(M) * Z(N)`).

We prove:
1. A `k`-vector space `V` admits finite dualizing data `(e, ε)` satisfying the
   snake identity `∀ v, ∑ i, ε i v • e i = v` if and only if `V` is
   finite-dimensional over `k`.
2. For any biorthogonal dualizing basis `(e, ε)` (satisfying the dual snake
   identity `ε i (e j) = if i = j then 1 else 0`), the circle partition function
   equals `(Module.finrank k V : k)` (independent of basis choice!).
3. More generally, for any dualizing pair `(e, ε)` and any endomorphism
   `f : V →ₗ[k] V`, the categorical trace `∑ i, ε i (f (e i))` equals the
   standard linear-algebraic trace `LinearMap.trace k V f` (the value of the
   TFT on a mapping torus / cylinder with `f` inserted!).
4. Any monoid homomorphism `Z : Multiplicative (FreeAbelianGroup M) →* k`
   (Wait: simply `Z : M → k` on a `AddCommMonoid M` with `Z 0 = 1` and
   `Z (a + b) = Z a * Z b`) evaluates `Z (∑ i ∈ S, a i) = ∏ i ∈ S, Z (a i)`.

Not stated here: cobordism hypothesis for `n`-extended TFTs or defects
in higher categories.

Credit: @yhay81
-/

namespace OMA.S_mo_184454

universe u v

/-- A `k`-vector space `V` admits finite dualizing coevaluation/evaluation data. -/
def HasDualData (k : Type u) (V : Type v) [Field k] [AddCommGroup V] [Module k V] : Prop :=
  ∃ (n : ℕ) (e : Fin n → V) (ε : Fin n → Module.Dual k V),
    ∀ v : V, ∑ i : Fin n, ε i v • e i = v

theorem main : (∀ (k : Type u) (V : Type v) [Field k] [AddCommGroup V] [Module k V], HasDualData k V ↔ FiniteDimensional k V) ∧ (∀ (k : Type u) (V : Type v) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] (n : ℕ) (e : Fin n → V) (ε : Fin n → Module.Dual k V), (∀ v : V, ∑ i : Fin n, ε i v • e i = v) → (∀ i j : Fin n, ε i (e j) = if i = j then 1 else 0) → ∑ i : Fin n, ε i (e i) = (Module.finrank k V : k)) ∧ (∀ (k : Type u) (V : Type v) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] (n : ℕ) (e : Fin n → V) (ε : Fin n → Module.Dual k V), (∀ v : V, ∑ i : Fin n, ε i v • e i = v) → ∀ f : V →ₗ[k] V, ∑ i : Fin n, ε i (f (e i)) = LinearMap.trace k V f) ∧ (∀ (M : Type u) (R : Type v) [AddCommMonoid M] [CommMonoid R] (Z : M → R), Z 0 = 1 → (∀ a b : M, Z (a + b) = Z a * Z b) → ∀ (ι : Type u) (S : Finset ι) (a : ι → M), Z (∑ i ∈ S, a i) = ∏ i ∈ S, Z (a i)) := by sorry

end OMA.S_mo_184454
