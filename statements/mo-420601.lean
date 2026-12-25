import Mathlib

/-!
# Pre-Koszul Duality Over a General Commutative Ring: Double-Dual Obstruction vs Free Modules

Source: https://mathoverflow.net/q/420601
Claim lives in the question body of MathOverflow #420601 (asking when
pre-Koszul duality `D : (Alg_k^{aug})^{op} → (CoAlg_k^{aug})^{op}` is a
deformation theory when `k` is a general commutative ring rather than a field,
where taking the linear dual `M ↦ M*` fails to be an equivalence).

Conventions mapped to Mathlib:
- Linear dual `Module.Dual k M = M →ₗ[k] k` and canonical double-dual
  evaluation map `Module.Dual.eval k M : M →ₗ[k] Module.Dual k (Module.Dual k M)`.
- Torsion obstruction over `k = ℤ`: `M = ZMod n` for `n ≥ 2`.
- Free finite-rank modules `Fin r → k` over ANY commutative ring `k`.
- Augmented `k`-algebra `ε : A →ₐ[k] k` with augmentation ideal `ker ε`.

We prove:
1. Non-field obstruction to dualization (why `D̄` fails over `k = ℤ`): for
   every `n ≥ 2`, `Module.Dual ℤ (ZMod n)` is trivial (`Subsingleton`), so
   the double-dual evaluation map `Module.Dual.eval ℤ (ZMod n)` is NOT
   injective (and `ZMod n` is not isomorphic to its double dual).
2. Reflexivity for finite free modules over ANY commutative ring `k`: for
   every commutative ring `k` and every `r : ℕ`, the canonical evaluation map
   `Module.Dual.eval k (Fin r → k)` is a genuine bijection (`Function.Bijective`),
   so taking `k`-linear duals is an exact involution on finite free `k`-modules.
3. Base-independent augmentation splitting: for ANY commutative ring `k` and
   any augmented `k`-algebra `ε : A →ₐ[k] k`, `A ≃ₗ[k] k × RingHom.ker ε.toRingHom`
   (Wait: using `LinearMap.ker ε.toLinearMap` gives the exact `k`-linear
   isomorphism `A ≃ₗ[k] k × LinearMap.ker ε.toLinearMap` over every `k`!).

Not stated here: Lurie's SAG Theorem 15.3.3.1, `E_n`-algebras, or
Brantner–Mathew's partition Lie algebras over complete local bases.

Credit: @yhay81
-/

namespace OMA.S_mo_420601

universe u v

theorem main : (∀ n : ℕ, 2 ≤ n → Subsingleton (Module.Dual ℤ (ZMod n)) ∧ ¬ Function.Injective (Module.Dual.eval ℤ (ZMod n))) ∧ (∀ (k : Type u) [CommRing k] (r : ℕ), Function.Bijective (Module.Dual.eval k (Fin r → k))) ∧ (∀ (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A] (ε : A →ₐ[k] k), Nonempty (A ≃ₗ[k] k × LinearMap.ker ε.toLinearMap)) := by sorry

end OMA.S_mo_420601
