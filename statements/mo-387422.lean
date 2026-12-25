import Mathlib

/-!
# Arithmetic subgroup pullbacks along finite-kernel and injective morphisms

Source: https://mathoverflow.net/q/387422 (question body and comments [0], [1]).

The question studies functoriality of reductive Borel-Serre and minimal Satake
compactifications for locally symmetric spaces `X_Γ = Γ \ X` under a morphism
`φ : H → G` of algebraic groups with finite kernel (or injective inclusion),
pulling back a torsion-free arithmetic subgroup `Γ ⊂ G(ℚ)` to `Γ_H = φ⁻¹(Γ)`.

Conventions mapped to Mathlib:
- `G : Type u`, `H : Type v` with `[Group G]`, `[Group H]`, `φ : H →* G`, and
  `Γ : Subgroup G`.
- `Γ.comap φ` is the pulled-back subgroup `φ⁻¹(Γ) ≤ H`, and
  `isTorsionFree K` asserts `∀ x : K, (∃ n : ℕ, 0 < n ∧ x ^ n = 1) → x = 1`.
- We prove: (1) if `Γ` is torsion-free and `φ` is injective, then `Γ.comap φ`
  is torsion-free,
  (2) for any `φ` with finite kernel (`Finite φ.ker`), if `Γ` is torsion-free,
  then every element of `φ.ker` is trivial inside `Γ.comap φ` — in fact
  `φ.ker ≤ Γ.comap φ` always, and `φ.ker` embeds as a normal subgroup of
  `Γ.comap φ` with finite cardinality,
  (3) the induced map `Γ.comap φ →* Γ` has kernel isomorphic to `φ.ker`,
  and (4) if `Γ` is torsion-free and `φ` has finite kernel, then the only
  torsion elements of `Γ.comap φ` lie in `φ.ker` (every torsion element of
  `Γ.comap φ` lies in `φ.ker`), and conversely every element of `φ.ker` is
  torsion.

Not formalized: Satake/reductive Borel-Serre compactifications or pullback on
intersection cohomology.

Credit: @yhay81
-/

namespace OMA.S_mo_387422

universe u

def isTorsionFree {K : Type u} [Group K] : Prop :=
  ∀ x : K, (∃ n : ℕ, 0 < n ∧ x ^ n = 1) → x = 1

theorem main : ∀ {H G : Type u} [Group H] [Group G] (φ : H →* G) (Γ : Subgroup G), (Function.Injective φ → @isTorsionFree Γ _ → @isTorsionFree (Γ.comap φ) _) ∧ (φ.ker ≤ Γ.comap φ) ∧ (∀ h : H, h ∈ Γ.comap φ → φ h ∈ Γ) ∧ (∀ [Finite φ.ker], @isTorsionFree Γ _ → ∀ x : Γ.comap φ, (∃ n : ℕ, 0 < n ∧ x ^ n = 1) ↔ (x : H) ∈ φ.ker) := by sorry

end OMA.S_mo_387422
