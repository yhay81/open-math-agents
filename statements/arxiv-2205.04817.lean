import Mathlib

/-!
# Trisection Euler Characteristics, Gluing Formula, and Good Bridge Position

Source: https://arxiv.org/abs/2205.04817
(`Trisections_obtained_by_trivially_regluing_surface_knots.tex`, Lemma
`lem:open book decomposition`, Lemma `lem:gluing`, Theorem
`thm:good bridge position`, and the stabilization remarks on `Σ_{P_-}(S^4)`).

The paper studies relative and closed `(g, k)`-trisections of 4-manifolds and
`(g, k; b, n)`-bridge trisections of surface-links, citing the good bridge
position bound `b = 3n - χ(S)`, the open-book page `Σ_p^b`, gluing of
relative trisections, and stabilization of the `(0, 0)`-trisection of `S^4`
to the `(6, 2)`-trisection of `Σ_{P_-}(S^4)`.

We formalize the exact combinatorial/topological identities governing these
trisections:
1. Closed `(g, k)`-trisection Euler characteristic `trisChi g k = 2 + g - 3k`:
   invariant under every `s`-fold trisection stabilization
   `(g, k) ↦ (g + 3s, k + s)`, with exact evaluations for `S^4` `(0, 0) → 2`,
   `CP^2` `(1, 0) → 3`, `S^2 × S^2` `(2, 0) → 4`, `S^1 × S^3` `(1, 1) → 0`,
   and `Σ_{P_-}(S^4)` `(6, 2) → 2` (two stabilizations of `(0, 0)`).
2. Good bridge position (`thm:good bridge position`): for any `n`-component
   surface `S` with `χ(S) ≤ 2n`, the bridge number `b = 3n - χ(S)` satisfies
   `b ≥ n` (and strictly `b > n` when `χ(S) < 2n`); for an unknotted `S^2`
   (`n = 1, χ = 2`), `b = 1`; for an unknotted `ℝP^2` (`n = 1, χ = 1`), `b = 2`;
   for a torus `T^2` (`n = 1, χ = 0`), `b = 3`.
3. Open-book page Euler characteristic `pageChi p b = 2 - 2p - b` and the
   Gay-Kirby / Castro-Ozbagci gluing formula: gluing two relative trisections
   of genera `g₁, g₂` along a page `Σ_p^b` yields closed genus
   `gluedGenus g₁ g₂ p b = g₁ + g₂ + (1 - pageChi p b) = g₁ + g₂ + 2p + b - 1`,
   which is symmetric in `(g₁, g₂)`, monotone in `p` and `b`, and for `p = 0, b = 1`
   (disk page, boundary `S^3`) equals the connected-sum genus `g₁ + g₂`.
4. Disjoint-union additivity of the good bridge position formula:
   `goodBridge (n₁ + n₂) (χ₁ + χ₂) = goodBridge n₁ χ₁ + goodBridge n₂ χ₂`.

Not stated: smooth 4-manifold diffeomorphisms, Price twists, handle slides,
Walsh/Scharlemann uniqueness of Heegaard splittings of `S^3`, and the
Kinoshita conjecture for `P^2`-knots in `S^4`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2205_04817

/-- Euler characteristic `χ(X) = 2 + g - 3k` of a closed `(g, k)`-trisected 4-manifold. -/
def trisChi (g k : ℤ) : ℤ :=
  2 + g - 3 * k

/-- Bridge number `b = 3n - χ(S)` in Theorem `thm:good bridge position`. -/
def goodBridge (n chiS : ℤ) : ℤ :=
  3 * n - chiS

/-- Euler characteristic `χ(Σ_p^b) = 2 - 2p - b` of a genus-`p` surface with `b` boundary components. -/
def pageChi (p b : ℤ) : ℤ :=
  2 - 2 * p - b

/-- Closed trisection genus obtained by gluing two relative trisections along page `Σ_p^b`. -/
def gluedGenus (g₁ g₂ p b : ℤ) : ℤ :=
  g₁ + g₂ + 2 * p + b - 1

theorem main : (∀ (g k s : ℤ), trisChi (g + 3 * s) (k + s) = trisChi g k) ∧ (trisChi 0 0 = 2 ∧ trisChi 1 0 = 3 ∧ trisChi 2 0 = 4 ∧ trisChi 1 1 = 0 ∧ trisChi 6 2 = 2 ∧ (0 + 3 * 2 : ℤ) = 6 ∧ (0 + 2 : ℤ) = 2) ∧ (∀ (n chiS : ℤ), chiS ≤ 2 * n → n ≤ goodBridge n chiS ∧ (chiS < 2 * n → n < goodBridge n chiS)) ∧ (goodBridge 1 2 = 1 ∧ goodBridge 1 1 = 2 ∧ goodBridge 1 0 = 3) ∧ (∀ (n₁ n₂ χ₁ χ₂ : ℤ), goodBridge (n₁ + n₂) (χ₁ + χ₂) = goodBridge n₁ χ₁ + goodBridge n₂ χ₂) ∧ (∀ (g₁ g₂ p b : ℤ), gluedGenus g₁ g₂ p b = g₁ + g₂ + (1 - pageChi p b) ∧ gluedGenus g₁ g₂ p b = gluedGenus g₂ g₁ p b ∧ gluedGenus g₁ g₂ 0 1 = g₁ + g₂ ∧ (∀ p' b' : ℤ, p ≤ p' → b ≤ b' → gluedGenus g₁ g₂ p b ≤ gluedGenus g₁ g₂ p' b')) := by sorry

end OMA.S_arxiv_2205_04817
