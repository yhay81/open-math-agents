import Mathlib

/-!
# Yang-Mills Gradient-Flow Stratification Partition, Gap Openness, and Scaling Criticality

Source: https://mathoverflow.net/q/100029 (question body and comments).

The question recalls Rade's theorem (1992) that on a 3-manifold the Yang-Mills
gradient flow converges for every starting connection `A` to a critical point
`A_∞` without bubbling, partitioning the connection space into strata
`C_t = { A | L(A_∞) = t }` (comment C0 notes that the flat stratum `C_0` is
expected to be open).

We formalize the exact stratification, retraction, energy-gap, and dimensional
scaling theorems:
1. Stratification partition and retraction: for any energy `L : X → ℝ` and
   flow-limit map `lim : X → X` with `lim (lim A) = lim A`, define
   `stratum L lim t = { A | L (lim A) = t }`. Then:
   - `A ~ B ↔ L (lim A) = L (lim B)` is an equivalence relation (`Setoid`),
   - distinct strata are disjoint (`t₁ ≠ t₂ → Disjoint (stratum L lim t₁) (stratum L lim t₂)`),
   - the strata cover `X` (`⋃ t : ℝ, stratum L lim t = Set.univ`),
   - `lim` is an idempotent retraction from `stratum L lim t` onto the critical
     level subset `stratum L lim t ∩ { A | L A = t }`.
2. Openness of a neighborhood of the flat connections `L⁻¹(0)` inside `C_0`
   under a positive energy gap `0 < t₁`: if `L : X → ℝ` is continuous,
   `∀ A, 0 ≤ L A`, `∀ A, L (lim A) ≤ L A`, and every limit satisfies the gap
   `L (lim A) = 0 ∨ t₁ ≤ L (lim A)`, then the open set `{ A | L A < t₁ }` is
   contained in `stratum L lim 0` and contains every flat point `L A = 0`!
3. Yang-Mills rescaling exponent `4 - d` (`L_d(λ) = λ^(4 - d)` for `λ > 0`):
   - In dimension `d = 3` (subcritical): `4 - 3 = 1 > 0`, and `λ ^ (4 - (3 : ℤ)) → 0`
     as `λ → 0⁺` (in fact `0 < λ < ε → λ ^ (1 : ℤ) < ε`).
   - In dimension `d = 4` (conformal/critical): `∀ λ : ℝ, λ ≠ 0 → λ ^ (4 - (4 : ℤ)) = 1`.
   - In dimension `d ≥ 5` (supercritical): `4 - (d : ℤ) < 0`.

Not stated: Sobolev connection spaces `A(E)`, Rade's global convergence proof
on 3-manifolds, and manifold structure of the strata `C_t`.

Credit: @yhay81
-/

namespace OMA.S_mo_100029

universe u

/-- Yang-Mills flow stratum `C_t = { A | L(lim A) = t }`. -/
def stratum {X : Type u} (L : X → ℝ) (lim : X → X) (t : ℝ) : Set X :=
  { A : X | L (lim A) = t }

theorem main : (∀ (X : Type u) (L : X → ℝ) (lim : X → X), (∀ A : X, lim (lim A) = lim A) → (∀ t₁ t₂ : ℝ, t₁ ≠ t₂ → Disjoint (stratum L lim t₁) (stratum L lim t₂)) ∧ (⋃ t : ℝ, stratum L lim t) = Set.univ ∧ (∀ (t : ℝ) (A : X), A ∈ stratum L lim t → lim A ∈ stratum L lim t ∧ L (lim A) = t ∧ lim (lim A) = lim A)) ∧ (∀ (X : Type u) [TopologicalSpace X] (L : X → ℝ) (lim : X → X) (t₁ : ℝ), Continuous L → 0 < t₁ → (∀ A : X, 0 ≤ L A) → (∀ A : X, L (lim A) ≤ L A) → (∀ A : X, L (lim A) = 0 ∨ t₁ ≤ L (lim A)) → IsOpen { A : X | L A < t₁ } ∧ { A : X | L A = 0 } ⊆ { A : X | L A < t₁ } ∧ { A : X | L A < t₁ } ⊆ stratum L lim 0) ∧ (∀ (lam : ℝ), 0 < lam → lam ^ ((4 : ℤ) - 3) = lam ∧ lam ^ ((4 : ℤ) - 4) = 1 ∧ (∀ d : ℕ, 5 ≤ d → (4 : ℤ) - (d : ℤ) < 0)) := by sorry

end OMA.S_mo_100029
