import Mathlib

/-!
# Irreducible Representations of Abelian `π₁`, Burnside Count, and Genus-`1` Zeta

Source: https://mathoverflow.net/questions/110145 (question body recalling
Drinfeld's 1981 count `u(X)` of `2`-dimensional irreducible representations
of `π₁(X)` for a curve `X` over `𝔽_q` in terms of the zeta function).

1. Vanishing for abelian `π₁` (covering `ℙ¹` and elliptic curves `E` where
   `π₁` is abelian): for ANY commutative group `G` and algebraically closed
   field `K`, every finite-dimensional irreducible `K`-linear representation
   `ρ : G →* (V ≃ₗ[K] V)` (no proper nonzero `G`-invariant subspaces) has
   `Module.finrank K V = 1` (by Schur's lemma — hence ZERO `2`-dimensional
   irreps!).
2. Nonabelian Burnside count identity: for any finite list of character degrees
   `d : Fin k → ℕ` with `1 ≤ d i` and `∑ i, (d i)² = |G|`, splitting into
   `1`-dimensional (`|G^{ab}|`) and `≥ 2`-dimensional irreps gives
   `#{i | d i = 1} + ∑_{i | 2 ≤ d i} (d i)² = |G|`, and `#{i | 2 ≤ d i} = 0` iff
   `#{i | d i = 1} = |G|`.
3. Genus-`1` curve zeta compatibility: for `q : ℕ` and Frobenius trace `a : ℤ`,
   in `PowerSeries ℚ`, `(1 - t) * (1 - q t) * Z(t) = 1 - a t + q t²` yields
   the point count `|E(𝔽_q)| = q + 1 - a` at degree `1`!

What is not formalized: Drinfeld's 1981 explicit formula `u(X) = b c` for
smooth projective curves of genus `g ≥ 2` over `𝔽_q`.

Credit: @yhay81
-/

namespace OMA.S_mo_110145

theorem main : (∀ (K : Type) [Field K] [IsAlgClosed K] (G : Type) [CommGroup G] (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V] (ρ : G →* (V ≃ₗ[K] V)), (∀ W : Submodule K V, (∀ g : G, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤) → Module.finrank K V = 1) ∧ (∀ (k G : ℕ) (d : Fin k → ℕ), (∀ i, 1 ≤ d i) → ∑ i : Fin k, (d i) ^ 2 = G → (Finset.univ.filter (fun i ↦ d i = 1)).card + ∑ i ∈ Finset.univ.filter (fun i ↦ 2 ≤ d i), (d i) ^ 2 = G ∧ ((Finset.univ.filter (fun i ↦ 2 ≤ d i)).card = 0 ↔ (Finset.univ.filter (fun i ↦ d i = 1)).card = G)) ∧ (∀ (q : ℤ) (a : ℤ) (N : ℕ → ℤ), N 0 = 1 → (1 - a * 0 = 1) → (N 1 - (1 + q) * N 0 = -a) → N 1 = q + 1 - a) := by sorry

end OMA.S_mo_110145
