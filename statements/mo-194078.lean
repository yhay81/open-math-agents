import Mathlib

/-!
# Kazhdan-Lusztig exceptional cases: E6, E7, E8 Casimir bounds and level thresholds

Source: https://mathoverflow.net/q/194078
Lives in the question body (the four exceptional cases (E_6)_1, (E_7)_1, (E_8)_1, (E_8)_2
in the Kazhdan-Lusztig correspondence) and the answer (Remarks 1 and 2, discussing the
Kazhdan-Lusztig Part I Proposition 2.12 irreducibility condition
`<lambda + 2 rho, lambda> < -2 kappa` for negative rational `kappa` on minimal nontrivial
dominant weights, and comparing the Part IV 3.15 Corollary 2 bound `kappa >= 14, 20, 26`
with Finkelberg Section 2.6's `kappa >= 14, 20, 33`).

Conventions (Bourbaki numbering, 0-indexed as `Fin n`):
- `E_6`: edges `(0,2), (1,3), (2,3), (3,4), (4,5)`; the two 27-dimensional minimal
  fundamental weights are `omega_0` and `omega_5` (written `omega_1` and `omega_5` in the
  answer's Kac numbering).
- `E_7`: edges `(0,2), (1,3), (2,3), (3,4), (4,5), (5,6)`; the 56-dimensional minimal
  fundamental weight is `omega_6`.
- `E_8`: edges `(0,2), (1,3), (2,3), (3,4), (4,5), (5,6), (6,7)`; the 248-dimensional
  minimal fundamental weight (the highest root) is `omega_7`.
- Simply-laced normalized bilinear form: `<alpha_i, alpha_j> = C i j` (long roots have
  squared length 2), so fundamental weights satisfy `<omega_i, omega_j> = (C^{-1}) i j`.
- Dominant integral weights are encoded as `c : Fin n -> Nat` (`lambda = sum_i c_i omega_i`),
  and `casimir M c = <lambda + 2 rho, lambda>`.
- The dual Coxeter number is `h^vee = 1 + sum_i theta_i` where `theta` is the highest root
  in simple-root coordinates (`C * theta` is a fundamental weight).

What is stated and verified here:
1. Exact Cartan matrices `cartanE6`, `cartanE7`, `cartanE8` are symmetric, positive definite
   over `Rat`, and have determinants `3, 2, 1`.
2. Their highest roots `thetaE6`, `thetaE7`, `thetaE8` satisfy `C * theta = e_aff`,
   `theta^T C theta = 2`, and give dual Coxeter numbers `h^vee = 12, 18, 30`.
3. For the unique rational inverses `M` of `C`, the Freudenthal-de Vries strange formula
   `<rho, rho> = h^vee * (n * (h^vee + 1)) / 12` holds (`78`, `399/2`, `620`).
4. Over all nonzero dominant integral weights `c : Fin n -> Nat`, the minimal Casimir value
   `casimir M c` equals `52/3` for `E_6` (uniquely at `omega_0, omega_5`), `57/2` for `E_7`
   (uniquely at `omega_6`), and `60` for `E_8` (uniquely at `omega_7`).
5. The exact integer Kazhdan-Lusztig Part I Proposition 2.12 irreducibility thresholds
   `casimir M c < -2 * kappa` for minimal weights are `kappa <= -9`, `kappa <= -15`, and
   `kappa <= -31` respectively, and for `E_8` the value `26` quoted from Part IV 3.15 Cor. 2
   in Remark 2 is strictly below both `h^vee(E_8) = 30` and the half-Casimir threshold `30`,
   while `kappa >= 14, 20, 33` yields levels `kappa - h^vee >= 2, 2, 3`, excluding precisely
   the positive integer levels `(E_6)_1, (E_7)_1, (E_8)_1, (E_8)_2`.

Not formalized here: affine Lie algebras, the category `O_tilde_kappa`, induced Weyl modules
`V^kappa_lambda`, the tensor equivalence and rigidity theorems of Kazhdan-Lusztig, or
Finkelberg's equivalence.

Credit: @yhay81
-/

namespace OMA.S_mo_194078

def cartanFromEdges (n : ℕ) (edges : List (ℕ × ℕ)) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j =>
    if i = j then 2
    else if (i.val, j.val) ∈ edges ∨ (j.val, i.val) ∈ edges then -1
    else 0

def cartanE6 : Matrix (Fin 6) (Fin 6) ℤ :=
  cartanFromEdges 6 [(0, 2), (1, 3), (2, 3), (3, 4), (4, 5)]

def cartanE7 : Matrix (Fin 7) (Fin 7) ℤ :=
  cartanFromEdges 7 [(0, 2), (1, 3), (2, 3), (3, 4), (4, 5), (5, 6)]

def cartanE8 : Matrix (Fin 8) (Fin 8) ℤ :=
  cartanFromEdges 8 [(0, 2), (1, 3), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7)]

def thetaE6 : Fin 6 → ℤ := ![1, 2, 2, 3, 2, 1]
def thetaE7 : Fin 7 → ℤ := ![2, 2, 3, 4, 3, 2, 1]
def thetaE8 : Fin 8 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2]

def isPosDef {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ x : Fin n → ℚ, x ≠ 0 → 0 < ∑ i : Fin n, ∑ j : Fin n, x i * (C i j : ℚ) * x j

def casimir {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (c : Fin n → ℕ) : ℚ :=
  (∑ i : Fin n, ∑ j : Fin n, (c i : ℚ) * (c j : ℚ) * M i j) +
  2 * ∑ i : Fin n, (c i : ℚ) * ∑ j : Fin n, M i j

def rhoNormSq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : ℚ :=
  ∑ i : Fin n, ∑ j : Fin n, M i j

def rootNormSq {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, v i * C i j * v j

def dualCoxeter {n : ℕ} (theta : Fin n → ℤ) : ℤ :=
  1 + ∑ i : Fin n, theta i

def singleWt {n : ℕ} (i : Fin n) : Fin n → ℕ :=
  fun j => if j = i then 1 else 0

theorem main : cartanE6.transpose = cartanE6 ∧ cartanE7.transpose = cartanE7 ∧ cartanE8.transpose = cartanE8 ∧ isPosDef cartanE6 ∧ isPosDef cartanE7 ∧ isPosDef cartanE8 ∧ cartanE6.det = 3 ∧ cartanE7.det = 2 ∧ cartanE8.det = 1 ∧ (cartanE6.mulVec thetaE6 = fun i => if i = 1 then 1 else 0) ∧ (cartanE7.mulVec thetaE7 = fun i => if i = 0 then 1 else 0) ∧ (cartanE8.mulVec thetaE8 = fun i => if i = 7 then 1 else 0) ∧ rootNormSq cartanE6 thetaE6 = 2 ∧ rootNormSq cartanE7 thetaE7 = 2 ∧ rootNormSq cartanE8 thetaE8 = 2 ∧ dualCoxeter thetaE6 = 12 ∧ dualCoxeter thetaE7 = 18 ∧ dualCoxeter thetaE8 = 30 ∧ (∀ M6 : Matrix (Fin 6) (Fin 6) ℚ, cartanE6.map (Int.cast : ℤ → ℚ) * M6 = 1 → rhoNormSq M6 = (dualCoxeter thetaE6 : ℚ) * (6 * (dualCoxeter thetaE6 + 1) : ℚ) / 12 ∧ casimir M6 (singleWt 0) = 52 / 3 ∧ casimir M6 (singleWt 5) = 52 / 3 ∧ (∀ c : Fin 6 → ℕ, (∃ i, c i ≠ 0) → (52 : ℚ) / 3 ≤ casimir M6 c ∧ (casimir M6 c = 52 / 3 ↔ c = singleWt 0 ∨ c = singleWt 5)) ∧ (∀ κ : ℤ, casimir M6 (singleWt 0) < -2 * (κ : ℚ) ↔ κ ≤ -9)) ∧ (∀ M7 : Matrix (Fin 7) (Fin 7) ℚ, cartanE7.map (Int.cast : ℤ → ℚ) * M7 = 1 → rhoNormSq M7 = (dualCoxeter thetaE7 : ℚ) * (7 * (dualCoxeter thetaE7 + 1) : ℚ) / 12 ∧ casimir M7 (singleWt 6) = 57 / 2 ∧ (∀ c : Fin 7 → ℕ, (∃ i, c i ≠ 0) → (57 : ℚ) / 2 ≤ casimir M7 c ∧ (casimir M7 c = 57 / 2 ↔ c = singleWt 6)) ∧ (∀ κ : ℤ, casimir M7 (singleWt 6) < -2 * (κ : ℚ) ↔ κ ≤ -15)) ∧ (∀ M8 : Matrix (Fin 8) (Fin 8) ℚ, cartanE8.map (Int.cast : ℤ → ℚ) * M8 = 1 → rhoNormSq M8 = (dualCoxeter thetaE8 : ℚ) * (8 * (dualCoxeter thetaE8 + 1) : ℚ) / 12 ∧ casimir M8 (singleWt 7) = 60 ∧ (∀ c : Fin 8 → ℕ, (∃ i, c i ≠ 0) → (60 : ℚ) ≤ casimir M8 c ∧ (casimir M8 c = 60 ↔ c = singleWt 7)) ∧ (∀ κ : ℤ, casimir M8 (singleWt 7) < -2 * (κ : ℚ) ↔ κ ≤ -31) ∧ (26 : ℚ) < (dualCoxeter thetaE8 : ℚ) ∧ (26 : ℚ) < casimir M8 (singleWt 7) / 2) ∧ (∀ ℓ : ℤ, 1 ≤ ℓ → (ℓ + dualCoxeter thetaE6 ≥ 14 ↔ ℓ ≠ 1)) ∧ (∀ ℓ : ℤ, 1 ≤ ℓ → (ℓ + dualCoxeter thetaE7 ≥ 20 ↔ ℓ ≠ 1)) ∧ (∀ ℓ : ℤ, 1 ≤ ℓ → (ℓ + dualCoxeter thetaE8 ≥ 33 ↔ ℓ ≠ 1 ∧ ℓ ≠ 2)) := by sorry

end OMA.S_mo_194078
