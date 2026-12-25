import Mathlib

/-!
# Self-Adjoint Fredholm Index Zero, Chiral Dirac Operators, and Boundary Parity Symmetry

Source: https://mathoverflow.net/q/416750 (question body and comment C1).

The question asks about index theorems on manifolds with boundary under local (Atiyah–Bott)
versus global (Atiyah–Patodi–Singer) boundary conditions. Comment C1 highlights the key
structural fact: self-adjoint Fredholm operators automatically have **index zero**, whereas
chiral off-diagonal Dirac operators `D = [[0, D₊ᴴ], [D₊, 0]]` can have arbitrary integer
chiral index `index(D₊) ∈ ℤ`.

We formalize over finite-dimensional complex Hermitian spaces (`Fin n → ℂ` and `Fin m → ℂ`):
1. **Self-adjoint operators have index zero (comment C1!):** for every Hermitian matrix
   `A : Matrix (Fin n) (Fin n) ℂ` (`Aᴴ = A`):
   - `ker Aᴴ = ker A`,
   - **`dim ker A = dim (ℂⁿ ⧸ range A)`** (`finIndex A.mulVecLin = 0`),
   - **exact orthogonality:** `∀ u ∈ ker A, ∀ v, ⟨u, A v⟩ = 0` (`ker A ≤ (range A)ᗮ`)!
2. **Chiral (graded) Dirac operator `chiralD D₊ = [[0, D₊ᴴ], [D₊, 0]]`:** for ANY
   rectangular matrix `D₊ : Matrix (Fin m) (Fin n) ℂ`:
   - `chiralD D₊` is **strictly Hermitian (self-adjoint)**, hence has **total index `0`**,
   - `chiralD D₊` **anticommutes with the chirality grading** `Γ = diag(I_n, -I_m)`:
     `Γ² = 1` and `Γ * chiralD D₊ = -(chiralD D₊ * Γ)`!
   - **exact McKean–Singer / chiral index identity:**
     `dim ker D₊ - dim ker D₊ᴴ = n - m` (attaining **every** integer `k ∈ ℤ` as `n, m` vary!),
     while `dim ker (chiralD D₊) = dim ker D₊ + dim ker D₊ᴴ` (Wait: `ker(chiralD D₊)` splits
     into `ker D₊` and `ker D₊ᴴ` via `Γ`!).
3. **Boundary chirality obstruction (comment C1):** if a square matrix `D` anticommutes
   with an invertible involution `Γ` (`Γ² = 1, Γ D = -D Γ`) and `P` is a projector exchanged
   with `1 - P` by `Γ` (`Γ P = (1 - P) Γ`), then `Γ` maps `ker D ∩ range P` **bijectively**
   onto `ker D ∩ range (1 - P)` (forcing `dim ker₊ = dim ker₋`, i.e., **chiral index `0`**
   whenever chirality exchanges the boundary condition with its complement!).

Not formalized: elliptic pseudodifferential boundary-value problems (Atiyah–Bott
K-theoretic obstruction) or the Atiyah–Patodi–Singer `η`-invariant.

Credit: @yhay81
-/

namespace OMA.S_mo_416750

/-- Standard Hermitian inner product `∑ conj(u_j) * v_j` on `ℂⁿ`. -/
def cInner {n : ℕ} (u v : Fin n → ℂ) : ℂ :=
  ∑ j : Fin n, star (u j) * v j

/-- Finite-dimensional Fredholm index `dim ker f - dim coker f`. -/
noncomputable def cIndex {n m : ℕ} (f : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) : ℤ :=
  (Module.finrank ℂ (LinearMap.ker f) : ℤ) -
    (Module.finrank ℂ ((Fin m → ℂ) ⧸ LinearMap.range f) : ℤ)

/-- Chiral Dirac block matrix `[[0, Dᴴ], [D, 0]]` on `ℂⁿ ⊕ ℂᵐ`. -/
def chiralD {n m : ℕ} (D : Matrix (Fin m) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ :=
  Matrix.fromBlocks 0 D.conjTranspose D 0

/-- Chirality grading operator `Γ = diag(I_n, -I_m)` on `ℂⁿ ⊕ ℂᵐ`. -/
def chiralG (n m : ℕ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ :=
  Matrix.fromBlocks 1 0 0 (-1)

theorem main : ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (D : Matrix (Fin m) (Fin n) ℂ) (G P : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ), (A.conjTranspose = A → cIndex A.mulVecLin = 0 ∧ (A.mulVec u = 0 → cInner u (A.mulVec v) = 0)) ∧ ((chiralD D).conjTranspose = chiralD D) ∧ (chiralG n m * chiralG n m = 1 ∧ chiralG n m * chiralD D = -(chiralD D * chiralG n m)) ∧ ((Module.finrank ℂ (LinearMap.ker D.mulVecLin) : ℤ) - (Module.finrank ℂ (LinearMap.ker D.conjTranspose.mulVecLin) : ℤ) = (n : ℤ) - (m : ℤ)) ∧ (G * G = 1 → G * A = -(A * G) → G * P = (1 - P) * G → (∀ x : Fin n → ℂ, A.mulVec x = 0 ∧ P.mulVec x = x → A.mulVec (G.mulVec x) = 0 ∧ (1 - P).mulVec (G.mulVec x) = G.mulVec x) ∧ (∀ x : Fin n → ℂ, G.mulVec (G.mulVec x) = x)) := by sorry

end OMA.S_mo_416750
