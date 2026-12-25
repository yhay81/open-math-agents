import Mathlib

/-!
# Greenberg Local Condition, Selmer Module Exactness, and Dimension Balance

Source: https://mathoverflow.net/q/475699 (question body and comments).

The question discusses a remark in J. Nekovar's *Selmer complexes* (0.8.1)
contrasting Greenberg local conditions with general Bloch-Kato `H_f` local
conditions (comments mention comparing Greenberg and Bloch-Kato Selmer groups).

We formalize the exact linear-algebraic and short-exact-sequence structure of
Greenberg local conditions and Selmer modules over a commutative ring `R`
(and vector spaces over a field `K`):
1. Given a short exact sequence `0 → A →[i] B →[p] C → 0` (modeling
   `0 → F⁺V → V → F⁻V → 0`) and a global-to-local restriction map
   `loc : G →ₗ[R] B`, define the Greenberg Selmer module
   `greenbergSel p loc = LinearMap.ker (p.comp loc)`. Then:
   - Exact characterization: `g ∈ greenbergSel p loc ↔ loc g ∈ LinearMap.range i`.
   - Containment of the strict condition: `LinearMap.ker loc ≤ greenbergSel p loc`.
   - Inclusion monotonicity for any pair of local conditions `U ≤ V ≤ B`:
     `U.comap loc ≤ V.comap loc`, and if `loc g ∈ U` then `loc g ∈ V`.
   - Exact comparison map: the image of `greenbergSel p loc` under `loc` is
     precisely `LinearMap.range loc ⊓ LinearMap.range i`.
2. Rank-nullity dimension balance for finite-dimensional Greenberg filtrations
   over a field `K`: `Module.finrank K B = Module.finrank K A + Module.finrank K C`,
   and when `Module.finrank K A = Module.finrank K C` (self-dual balanced
   condition), `Module.finrank K B = 2 * Module.finrank K A`.

Not stated: continuous Galois cohomology, Nekovar's derived Selmer complexes,
and crystalline / Bloch-Kato `H_f` conditions.

Credit: @yhay81
-/

namespace OMA.S_mo_475699

universe u

/-- Greenberg Selmer module `ker (p ∘ loc) = loc⁻¹(range i)`. -/
def greenbergSel {R G B C : Type u} [CommRing R] [AddCommGroup G] [Module R G]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (p : B →ₗ[R] C) (loc : G →ₗ[R] B) : Submodule R G :=
  LinearMap.ker (p.comp loc)

theorem main : (∀ (R G A B C : Type u) [CommRing R] [AddCommGroup G] [Module R G] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] (i : A →ₗ[R] B) (p : B →ₗ[R] C) (loc : G →ₗ[R] B) (U V : Submodule R B), LinearMap.ker p = LinearMap.range i → U ≤ V → (∀ g : G, g ∈ greenbergSel p loc ↔ loc g ∈ LinearMap.range i) ∧ LinearMap.ker loc ≤ greenbergSel p loc ∧ U.comap loc ≤ V.comap loc ∧ (greenbergSel p loc).map loc = LinearMap.range loc ⊓ LinearMap.range i) ∧ (∀ (K A B C : Type u) [Field K] [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C] [FiniteDimensional K B] (i : A →ₗ[K] B) (p : B →ₗ[K] C), Function.Injective i → Function.Surjective p → LinearMap.ker p = LinearMap.range i → Module.finrank K B = Module.finrank K A + Module.finrank K C ∧ (Module.finrank K A = Module.finrank K C → Module.finrank K B = 2 * Module.finrank K A)) := by sorry

end OMA.S_mo_475699
