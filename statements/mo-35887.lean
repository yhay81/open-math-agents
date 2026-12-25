import Mathlib

/-!
# Zero-Surgery Homology, Cyclic Covers, and 2-Handle Intersection Form Extension

Source: https://mathoverflow.net/q/35887 (question body and comments).

The question compares the `n`-fold cyclic cover `M_n` of the 0-surgery 3-manifold
`M^3` along a knot `K ⊂ S^3` (which satisfies `H_i(M^3) ≅ H_i(S^1 × S^2)`) with
the `n`-fold branched cyclic cover `L_n` of `S^3` over `K`, asks about bounding
4-manifolds `W_n` (`∂W_n = r L_n` over `ℤ/m`) using the fact that
`Ω(K(ℤ/m, 1)) = ℤ/m` is torsion, and asks how attaching `r` 2-handles to obtain
`V_n` affects the rational intersection form on `H_2(V_n; ℚ)` vs `H_2(W_n; ℚ)`.

We formalize the exact algebraic and combinatorial theorems behind these
constructions:
1. `0`-surgery Betti profile `(1, 1, 1, 1)` of `S^1 × S^2`: alternating Euler
   characteristic equals `0`, and every unbranched `n`-fold cyclic cover
   preserves `χ(M_n) = n * χ(M) = 0`.
2. Torsion killing for `ℤ/m`-valued bordism classes: for every `m : ℕ` and
   `x : ZMod m`, `m • x = 0` (so taking `r = m` disjoint copies kills the class
   in `ZMod m`).
3. Orthogonal 2-handle attachment on a rational intersection form
   `Q : Matrix (Fin d) (Fin d) ℚ` with framing vector `f : Fin r → ℚ`:
   define `Q' = Matrix.fromBlocks Q 0 0 (Matrix.diagonal f)`.
   - Symmetry is preserved: `Q.IsSymm → Q'.IsSymm`.
   - Determinant factorizes: `Q'.det = Q.det * ∏ j : Fin r, f j`.
   - For zero-framed 2-handles (`f = 0`), the quadratic form is unchanged
     (`dotProduct (Sum.elim v w) (Q'.mulVec (Sum.elim v w)) = dotProduct v (Q.mulVec v)`)
     and every attached-handle vector `Sum.elim 0 w` lies in the kernel of `Q'`.
   - For general diagonal framing `f`, counting positive and negative entries
     `posCount f` and `negCount f`, the signature shift is
     `(posCount f : ℤ) - (negCount f : ℤ)`, equal to `r` when all `f j > 0`,
     `-r` when all `f j < 0`, and `0` when all `f j = 0`.
4. Branched `n`-fold cyclic cover Riemann-Hurwitz formula over `S^2` with `b`
   total branch points: `branchEuler n b = 2 * (n : ℤ) - (n - 1) * b` gives
   `branchEuler 2 2 = 2`, `branchEuler 2 4 = 0`, and `branchEuler 2 6 = -2`.

Not stated: 3-manifold Mayer-Vietoris proof of `H_i(M^3) ≅ H_i(S^1 × S^2)`,
construction of the 4-manifold `W_n` via `Ω_3(K(ℤ/m, 1))`, and Casson-Gordon
signatures of `L_n` and `M_n`.

Credit: @yhay81
-/

namespace OMA.S_mo_35887

/-- Block-diagonal intersection form after attaching `r` orthogonal 2-handles with framings `f`. -/
def extendForm {d r : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ) (f : Fin r → ℚ) :
    Matrix (Fin d ⊕ Fin r) (Fin d ⊕ Fin r) ℚ :=
  Matrix.fromBlocks Q 0 0 (Matrix.diagonal f)

/-- Number of strictly positive framing entries. -/
def posCount {r : ℕ} (f : Fin r → ℚ) : ℕ :=
  (Finset.univ.filter fun j : Fin r => 0 < f j).card

/-- Number of strictly negative framing entries. -/
def negCount {r : ℕ} (f : Fin r → ℚ) : ℕ :=
  (Finset.univ.filter fun j : Fin r => f j < 0).card

/-- Riemann-Hurwitz Euler characteristic of an `n`-fold cyclic cover of `S^2` with `b` total branch points. -/
def branchEuler (n b : ℤ) : ℤ :=
  2 * n - (n - 1) * b

theorem main : (∀ n : ℤ, ((1 : ℤ) - 1 + 1 - 1 = 0) ∧ n * ((1 : ℤ) - 1 + 1 - 1) = 0) ∧ (∀ (m : ℕ) (x : ZMod m), m • x = 0) ∧ (∀ (d r : ℕ) (Q : Matrix (Fin d) (Fin d) ℚ) (f : Fin r → ℚ), (Q.IsSymm → (extendForm Q f).IsSymm) ∧ (extendForm Q f).det = Q.det * ∏ j : Fin r, f j ∧ (f = 0 → ∀ (v : Fin d → ℚ) (w : Fin r → ℚ), dotProduct (Sum.elim v w) ((extendForm Q f).mulVec (Sum.elim v w)) = dotProduct v (Q.mulVec v) ∧ (extendForm Q f).mulVec (Sum.elim 0 w) = 0) ∧ ((∀ j : Fin r, 0 < f j) → (posCount f : ℤ) - (negCount f : ℤ) = r) ∧ ((∀ j : Fin r, f j < 0) → (posCount f : ℤ) - (negCount f : ℤ) = -(r : ℤ)) ∧ (f = 0 → (posCount f : ℤ) - (negCount f : ℤ) = 0)) ∧ (branchEuler 2 2 = 2 ∧ branchEuler 2 4 = 0 ∧ branchEuler 2 6 = -2) := by sorry

end OMA.S_mo_35887
