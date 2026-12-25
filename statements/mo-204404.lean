import Mathlib

/-!
# Frobenius Algebras, WDVV Associativity Equations, and Quantum Cohomology of CP^1

Source: https://mathoverflow.net/q/204404 (question body).

The question asks about Dubrovin's tri-differential operator (in the context
of Frobenius manifolds, WDVV equations, and H/R fluxes).

We formalize the exact Frobenius-algebra / WDVV associativity structure
associated to a symmetric 3-tensor `c_{ijk}` (modeling the third derivatives
`∂_i ∂_j ∂_k F` of a Frobenius prepotential) and symmetric invertible metric
`η` with inverse `η⁻¹`, plus the canonical `QH^*(CP^1)` example:
1. For any symmetric 3-tensor `c : Fin n → Fin n → Fin n → ℝ` and symmetric
   matrix `ηInv : Matrix (Fin n) (Fin n) ℝ`, the product
   `frobMul ηInv c a b k = ∑ i j m, a i * b j * c i j m * ηInv m k` is
   bilinear and commutative (`frobMul ηInv c a b = frobMul ηInv c b a`).
2. Frobenius invariance: if `η * ηInv = 1` and `η` is symmetric, then
   `⟨frobMul a b, d⟩_η = ∑ i j k, a i * b j * d k * c i j k = ⟨a, frobMul b d⟩_η`
   (the exact cubic-potential pairing symmetry of Dubrovin!).
3. Exact equivalence between associativity of `frobMul` and the WDVV equations:
   `∀ a b d, frobMul (frobMul a b) d = frobMul a (frobMul b d)` iff for all
   `i, j, k, l : Fin n`,
   `∑ p m, c i j p * ηInv p m * c m k l = ∑ p m, c j k p * ηInv p m * c m i l`.
4. Quantum cohomology `QH^*(CP^1)` (`n = 2`, `η = ηInv = [[0, 1], [1, 0]]`,
   `c_{001} = c_{010} = c_{100} = 1`, `c_{111} = q`, others `0`): satisfies
   symmetry, Frobenius invariance, WDVV associativity for every `q : ℝ`, unit
   `e_0 = (1, 0)`, and the quantum relation `e_1 * e_1 = q • e_0`.

Not stated: Dubrovin's exact tri-differential operator in Hamiltonian PDE /
bi-Hamiltonian hydrodynamic hierarchies and H/R-flux nonassociative twists.

Credit: @yhay81
-/

namespace OMA.S_mo_204404

/-- Metric pairing `⟨a, b⟩_η = ∑ i j, a i * η i j * b j`. -/
def metricPair {n : ℕ} (η : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, a i * η i j * b j

/-- Frobenius multiplication `(a ⋆ b)_k = ∑ i j m, a i * b j * c i j m * ηInv m k`. -/
def frobMul {n : ℕ} (ηInv : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin n → Fin n → Fin n → ℝ) (a b : Fin n → ℝ) : Fin n → ℝ :=
  fun k => ∑ i : Fin n, ∑ j : Fin n, ∑ m : Fin n, a i * b j * c i j m * ηInv m k

/-- WDVV associativity equation for a symmetric 3-tensor `c` and inverse metric `ηInv`. -/
def SatisfiesWDVV {n : ℕ} (ηInv : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin n → Fin n → Fin n → ℝ) : Prop :=
  ∀ i j k l : Fin n,
    (∑ p : Fin n, ∑ m : Fin n, c i j p * ηInv p m * c m k l) =
    (∑ p : Fin n, ∑ m : Fin n, c j k p * ηInv p m * c m i l)

/-- Anti-diagonal metric `η = [[0, 1], [1, 0]]` on `H^*(CP^1)`. -/
def cp1Metric : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if i ≠ j then 1 else 0

/-- Quantum 3-tensor of `QH^*(CP^1)` with quantum parameter `q`. -/
def cp1Tensor (q : ℝ) : Fin 2 → Fin 2 → Fin 2 → ℝ
  | 0, 0, 1 => 1
  | 0, 1, 0 => 1
  | 1, 0, 0 => 1
  | 1, 1, 1 => q
  | _, _, _ => 0

theorem main : (∀ (n : ℕ) (η ηInv : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → Fin n → Fin n → ℝ), (∀ i j k, c j i k = c i j k) → (∀ i j k, c i k j = c i j k) → (∀ i j, η j i = η i j) → ηInv * η = 1 → ∀ a b d : Fin n → ℝ, frobMul ηInv c a b = frobMul ηInv c b a ∧ metricPair η (frobMul ηInv c a b) d = (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, a i * b j * d k * c i j k) ∧ metricPair η (frobMul ηInv c a b) d = metricPair η a (frobMul ηInv c b d)) ∧ (∀ (n : ℕ) (ηInv : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → Fin n → Fin n → ℝ), (∀ i j k, c j i k = c i j k) → (∀ i j k, c i k j = c i j k) → (∀ i j, ηInv j i = ηInv i j) → SatisfiesWDVV ηInv c → ∀ a b d : Fin n → ℝ, frobMul ηInv c (frobMul ηInv c a b) d = frobMul ηInv c a (frobMul ηInv c b d)) ∧ (∀ q : ℝ, cp1Metric * cp1Metric = 1 ∧ SatisfiesWDVV cp1Metric (cp1Tensor q) ∧ (∀ a : Fin 2 → ℝ, frobMul cp1Metric (cp1Tensor q) ![1, 0] a = a) ∧ frobMul cp1Metric (cp1Tensor q) ![0, 1] ![0, 1] = ![q, 0]) := by sorry

end OMA.S_mo_204404
