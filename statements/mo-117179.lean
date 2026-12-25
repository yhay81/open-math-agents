import Mathlib

/-!
# Zariski's Lemma, Adjunction for (-1)-Curves, and Castelnuovo Contraction

Source: https://mathoverflow.net/q/117179 (question body and comments).

The question asks about minimal regular models of curves over a non-affine
Dedekind base (referencing Liu's book, Remark 10.1.8, resolving singularities
by blow-ups and contracting vertical `(-1)`-curves via Castelnuovo).

We formalize the three exact intersection-theory theorems governing vertical
fibers and Castelnuovo contraction on a regular fibered surface:
1. Zariski's lemma (exact sum-of-squares negative-semidefiniteness identity):
   given a finite family of vertical components `i : Fin r` with positive
   multiplicities `m i > 0` and symmetric nonnegative off-diagonal intersection
   numbers `I i j = I j i ≥ 0` (`i ≠ j`) satisfying the fiber-balance relation
   `∑ j : Fin r, I i j * m j = 0`, every vertical divisor `D = ∑ a_i E_i` obeys
   `∑ i j, a i * a j * I i j = -(∑ i j, m i * m j * (a i / m i - a j / m j)^2 * I i j) / 2 ≤ 0`!
   (In particular, if `r ≥ 2` and `∃ j ≠ i, I i j > 0`, then `I i i < 0`.)
2. Adjunction formula `2 * pa - 2 = E2 + EK`:
   - For a `(-1)`-curve (`pa = 0`): `E2 = -1 ↔ EK = -1`.
   - For a `(-2)`-curve (`pa = 0`): `E2 = -2 ↔ EK = 0` (persists on minimal
     models of genus `≥ 1` curves!).
3. Castelnuovo contraction invariants: contracting `k` disjoint `(-1)`-curves
   changes `(ρ, K2, e)` to `(ρ - k, K2 + k, e - k)`, preserving Noether's sum
   `K2 + e`, and strictly decreasing the Picard rank `ρ` when `k ≥ 1` (hence
   any sequence of nontrivial contractions terminates in finite steps!).

Not stated: inequivalent definitions of projective morphisms (Liu/Hartshorne vs
EGA) over non-affine Dedekind schemes and scheme-theoretic blow-up/contraction
existence theorems.

Credit: @yhay81
-/

namespace OMA.S_mo_117179

theorem main : (∀ (r : ℕ) (m a : Fin r → ℝ) (I : Fin r → Fin r → ℝ), (∀ i, 0 < m i) → (∀ i j, I j i = I i j) → (∀ i j, i ≠ j → 0 ≤ I i j) → (∀ i, (∑ j : Fin r, I i j * m j) = 0) → (∑ i : Fin r, ∑ j : Fin r, a i * a j * I i j) = -(∑ i : Fin r, ∑ j : Fin r, m i * m j * (a i / m i - a j / m j) ^ 2 * I i j) / 2 ∧ (∑ i : Fin r, ∑ j : Fin r, a i * a j * I i j) ≤ 0 ∧ (∀ i : Fin r, (∃ j : Fin r, j ≠ i ∧ 0 < I i j) → I i i < 0)) ∧ (∀ pa E2 EK : ℤ, 2 * pa - 2 = E2 + EK → (pa = 0 → (E2 = -1 ↔ EK = -1) ∧ (E2 = -2 ↔ EK = 0))) ∧ (∀ (K2 e k : ℤ), (K2 + k) + (e - k) = K2 + e ∧ (∀ f : ℕ → ℕ, ¬ ∀ n : ℕ, f (n + 1) < f n)) := by sorry

end OMA.S_mo_117179
