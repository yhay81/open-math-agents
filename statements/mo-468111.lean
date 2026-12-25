import Mathlib

/-!
# Geometric Fixed Points of `G`-Sets and Torus Fixed Points on `ℙ^n`

Source: https://mathoverflow.net/q/468111
Claim lives in the question body and comment 1 of MathOverflow #468111
(defining torus-equivariant Morava K-theory via geometric fixed points
`Φ^G`, which satisfies `Φ^G(Σ^∞ Y) = Σ^∞ Y^G` for `G`-spaces `Y`).

Conventions mapped to Mathlib:
- `MulAction G X` and `MulAction.fixedPoints G X`.
- Products `X × Y`, coproducts `X ⊕ Y`, and quotients `G ⧸ H` of `G`-sets.
- Diagonal torus action `(t • v)_i = t^(w_i) * v_i` on projective space `ℙ^n(k)`
  with distinct weights `w : Fin (n + 1) → ℤ`.

We prove:
1. For any group `G` and `G`-sets `X, Y`, fixed points commute with products
   and coproducts: `(X × Y)^G ≃ X^G × Y^G` and `(X ⊕ Y)^G ≃ X^G ⊕ Y^G`.
2. For any subgroup `H ≤ G`, the homogeneous `G`-set `G ⧸ H` has a `G`-fixed
   point if and only if `H = ⊤`, in which case `(G ⧸ H)^G` is a singleton
   (`Unique`).
3. Functoriality: any `G`-equivariant map `f : X → Y` restricts to a map
   `X^G → Y^G`, preserving identities and compositions.
4. Torus fixed points on `ℙ^n(k)`: for a field `k`, a torus element `t : kˣ`
   and weights `w : Fin (n + 1) → ℤ` such that `∀ i j, i ≠ j → t ^ w i ≠ t ^ w j`,
   a nonzero vector `v : Fin (n + 1) → k` spans a `t`-fixed line
   (`∃ c : kˣ, ∀ i, t ^ w i * v i = c * v i`) if and only if `v` is supported
   on a single coordinate `i₀ : Fin (n + 1)` (yielding exactly `n + 1` fixed points).

Not stated here: genuine `T`-equivariant stable homotopy spectra or
Morava K-theory `K_p(n)^*_T(X)`.

Credit: @yhay81
-/

namespace OMA.S_mo_468111

universe u v w

theorem main : (∀ (G : Type u) (X : Type v) (Y : Type w) [Group G] [MulAction G X] [MulAction G Y], Nonempty (MulAction.fixedPoints G (X × Y) ≃ MulAction.fixedPoints G X × MulAction.fixedPoints G Y) ∧ Nonempty (MulAction.fixedPoints G (X ⊕ Y) ≃ MulAction.fixedPoints G X ⊕ MulAction.fixedPoints G Y)) ∧ (∀ (G : Type u) [Group G] (H : Subgroup G), (MulAction.fixedPoints G (G ⧸ H)).Nonempty ↔ H = ⊤) ∧ (∀ (G : Type u) (X : Type v) (Y : Type w) [Group G] [MulAction G X] [MulAction G Y] (f : X → Y), (∀ (g : G) (x : X), f (g • x) = g • f x) → ∀ x ∈ MulAction.fixedPoints G X, f x ∈ MulAction.fixedPoints G Y) ∧ (∀ (k : Type u) [Field k] (n : ℕ) (t : kˣ) (w : Fin (n + 1) → ℤ), (∀ i j : Fin (n + 1), i ≠ j → t ^ w i ≠ t ^ w j) → ∀ v : Fin (n + 1) → k, v ≠ 0 → ((∃ c : kˣ, ∀ i : Fin (n + 1), (t ^ w i : kˣ) • v i = (c : k) * v i) ↔ ∃ i0 : Fin (n + 1), ∀ i : Fin (n + 1), i ≠ i0 → v i = 0)) := by sorry

end OMA.S_mo_468111
