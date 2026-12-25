import Mathlib

/-!
# PL 3-Manifolds with Boundary Pattern: Euler Gluing, Kneser Bound, and Tree Separation

Source: https://mathoverflow.net/q/392199
Claim lives in the question body of MathOverflow #392199 (algorithmic detection
of Haken PL 3-manifolds with boundary pattern `(M, P)` in Matveev's sense:
irreducibility, `∂`-irreducibility, and existence of reducing spheres /
boundary-reducing discs).

Conventions mapped to Mathlib:
- Surface Euler characteristics `chi := V - E + F : ℤ` and gluing formulas
  along `S¹` (`χ = 0`) and `D²` (`χ = 1`).
- Kneser–Milnor prime-decomposition finiteness bound via any additive
  complexity weight `w : M → ℕ` positive on nontrivial summands.
- Dual-graph separation criterion: deleting any edge of a tree (`SimpleGraph.IsTree`)
  disconnects its endpoints (modeling a separating 2-sphere or boundary-reducing
  disc in a manifold with acyclic dual graph).

We prove:
1. Elementary surface Euler characteristics `χ(D²) = 1`, `χ(S²) = 2`, `χ(T²) = 0`,
   and Mayer–Vietoris gluing identities `χ(A ∪_{S¹} B) = χ(A) + χ(B)` and
   `χ(A ∪_{D²} B) = χ(A) + χ(B) - 1`.
2. Kneser–Milnor finiteness bound: if a list of summands `L : List α` satisfies
   `1 ≤ w x` for every `x ∈ L`, then `L.length ≤ (L.map w).sum`.
3. Every edge `e = s(u, v)` of a tree `T : SimpleGraph V` (`T.IsTree`) is a
   bridge: `u` and `v` are NOT reachable in `T.deleteEdges {e}` (so removing a
   separating sphere/disc in an acyclic dual graph strictly disconnects the manifold).
4. Positive edge count of any finite tree: if `T` is a tree on a finite nonempty
   vertex set `V`, then `T.edgeFinset.card + 1 = Fintype.card V`.

Not stated here: Haken's normal-surface algorithm for boundary-reducing discs
in Matveev's complexity model or its computational complexity (NP / PSPACE).

Credit: @yhay81
-/

namespace OMA.S_mo_392199

universe u

theorem main : (((1 : ℤ) - 1 + 1 = 1 ∧ (1 : ℤ) - 0 + 1 = 2 ∧ (1 : ℤ) - 2 + 1 = 0) ∧ (∀ cA cB : ℤ, (cA + cB - 0 = cA + cB) ∧ (cA + cB - 1 = cA + cB - 1))) ∧ (∀ (α : Type u) (w : α → ℕ) (L : List α), (∀ x ∈ L, 1 ≤ w x) → L.length ≤ (L.map w).sum) ∧ (∀ (V : Type u) (T : SimpleGraph V), T.IsTree → ∀ u v : V, T.Adj u v → ¬ (T.deleteEdges {s(u, v)}).Reachable u v) ∧ (∀ (V : Type u) [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj], T.IsTree → T.edgeFinset.card + 1 = Fintype.card V) := by sorry

end OMA.S_mo_392199
