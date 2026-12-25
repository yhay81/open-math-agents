import Mathlib

/-!
# Compressed Sensing: Null Space Property, Exact L1 Recovery, and Coherence RIP

Source: https://mathoverflow.net/q/191191 (question body and score-5 answer).

The question asks for open problems in compressed sensing, and the answer
highlights basis pursuit (`ℓ₁`-minimization), deterministic vs random
measurement matrices, and limiting linear dependence between columns.

We formalize the two foundational exact recovery theorems of compressed
sensing for a real measurement matrix `A : Matrix (Fin m) (Fin n) ℝ`:
1. Null Space Property implies unique exact `ℓ₁` recovery (basis pursuit):
   if for a support set `S : Finset (Fin n)`, every nonzero kernel vector
   `h ∈ ker A` satisfies `∑ i ∈ S, |h i| < ∑ i ∈ Sᶜ, |h i|`, then for every
   vector `x` supported on `S` (`∀ i ∉ S, x i = 0`) and every feasible vector
   `y` with `A.mulVec y = A.mulVec x` and `y ≠ x`, we have strictly
   `∑ i : Fin n, |x i| < ∑ i : Fin n, |y i|`.
2. Mutual-coherence Gershgorin RIP bound: if the Gram matrix `G = Aᵀ * A` has
   unit diagonal (`∀ i, G i i = 1`) and off-diagonal coherence bounded by `μ ≥ 0`
   (`∀ i j, i ≠ j → |G i j| ≤ μ`), then for every vector `v : Fin n → ℝ`
   supported on a set `S : Finset (Fin n)` of cardinality `s = S.card`,
   `(1 - (s - 1) * μ) * ∑ i, v i ^ 2 ≤ ∑ j, (A.mulVec v j) ^ 2 ≤
   (1 + (s - 1) * μ) * ∑ i, v i ^ 2`.
3. Mutual coherence implies NSP for small sparsity: if `0 ≤ μ` and
   `(2 * S.card - 1) * μ < 1`, then any nonzero vector `h` with
   `G.mulVec h = 0` satisfies the strict `ℓ₁` bound `∑ i ∈ S, |h i| < ∑ i ∈ Sᶜ, |h i|`
   (assuming `G` has unit diagonal and off-diagonal `|G i j| ≤ μ`).

Not stated: random Gaussian/Bernoulli RIP tail bounds, derandomization, and
matching pursuit convergence rates.

Credit: @yhay81
-/

namespace OMA.S_mo_191191

/-- Strict Null Space Property of order `S` for a measurement matrix `A`. -/
def HasNSP {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (S : Finset (Fin n)) : Prop :=
  ∀ h : Fin n → ℝ, h ≠ 0 → A.mulVec h = 0 →
    (∑ i ∈ S, |h i|) < (∑ i ∈ Sᶜ, |h i|)

theorem main : (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (S : Finset (Fin n)) (x y : Fin n → ℝ), HasNSP A S → (∀ i ∉ S, x i = 0) → A.mulVec y = A.mulVec x → y ≠ x → (∑ i : Fin n, |x i|) < (∑ i : Fin n, |y i|)) ∧ (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (S : Finset (Fin n)) (μ : ℝ) (v : Fin n → ℝ), 0 ≤ μ → (∀ i : Fin n, (A.transpose * A) i i = 1) → (∀ i j : Fin n, i ≠ j → |(A.transpose * A) i j| ≤ μ) → (∀ i ∉ S, v i = 0) → (1 - ((S.card : ℝ) - 1) * μ) * (∑ i : Fin n, v i ^ 2) ≤ (∑ j : Fin m, (A.mulVec v j) ^ 2) ∧ (∑ j : Fin m, (A.mulVec v j) ^ 2) ≤ (1 + ((S.card : ℝ) - 1) * μ) * (∑ i : Fin n, v i ^ 2)) ∧ (∀ (n : ℕ) (G : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) (μ : ℝ) (h : Fin n → ℝ), 0 ≤ μ → (∀ i : Fin n, G i i = 1) → (∀ i j : Fin n, i ≠ j → |G i j| ≤ μ) → (2 * (S.card : ℝ) - 1) * μ < 1 → h ≠ 0 → G.mulVec h = 0 → (∑ i ∈ S, |h i|) < (∑ i ∈ Sᶜ, |h i|)) := by sorry

end OMA.S_mo_191191
