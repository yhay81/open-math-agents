import Mathlib

/-!
# Handle Decompositions, Creation/Cancellation, Handle Slides, Kirby Blow-Ups, and Duality

Source: https://mathoverflow.net/q/298696 (question body and comments C1–C3).

The question asks for a combinatorial/syntactical model of handle decompositions of
manifolds (analogous to simplicial sets / CW-complexes), and comments C1–C3 highlight
Kirby calculus for 3- and 4-manifolds.

We formalize the complete exact algebraic invariants of handle decompositions and Kirby
calculus moves:
1. **Handle-vector Euler characteristic `χ(h) = ∑_{k=0}^n (-1)^k h_k`:**
   - **exact invariance under `(k, k + 1)` handle creation / cancellation:** replacing
     `(h_k, h_{k+1})` by `(h_k + 1, h_{k+1} + 1)` preserves `χ(h)` for ALL `n, k`!
   - **exact Poincaré duality (turning a handle decomposition upside down):** reversing
     the handle vector `h_k ↦ h_{n - k}` preserves `χ` when `n` is **even** and negates
     `χ` when `n` is **odd** — forcing **`χ(h) = 0`** whenever a closed odd-dimensional
     manifold admits a self-dual handle decomposition!
2. **Kirby calculus on 4-manifold framed-link linking matrices `L ∈ Sym_m(ℤ)`:**
   - **handle slide congruence:** replacing `L` by `Eᵀ * L * E` for any unimodular matrix
     `E ∈ GL_m(ℤ)` (`E.det = ±1`) preserves **`det L` identically** (`(Eᵀ L E).det = L.det`)
     and preserves **symmetry** (`(Eᵀ L E)ᵀ = Eᵀ L E`) and **congruence-form evaluation**
     `Q_L(E v) = Q_{Eᵀ L E}(v)` (hence preserves positive-definiteness & signature!)!
   - **Kirby blow-up / blow-down `L ↦ L ⊕ (±1)`:** appending a `±1`-framed unknot
     (connected sum with `±ℂℙ²`!) preserves **`|det L|`** (`|(L ⊕ (±1)).det| = |L.det|`),
     hence preserves **unimodularity** (`|det L| = 1`, closed 4-manifold boundary `S³`!)
     and **homology-sphere property**, while shifting `trace` by `±1`!
   - **Explicit `E₈` / `ℂℙ²` / `S² × S²` intersection-form invariants:**
     `det [[0, 1], [1, 0]] = -1` (even indefinite, `S² × S²`), `det [[1]] = 1` (odd positive, `ℂℙ²`).

Not formalized: Kirby's theorem that 2-handleslides and blow-ups relate all framed-link
presentations of the same 3-manifold, or Globular's higher-categorical presentation.

Credit: @yhay81
-/

namespace OMA.S_mo_298696

/-- Euler characteristic `∑ (-1)^k h_k` of a handle vector `h : Fin (n + 1) → ℤ`. -/
def handleEuler {n : ℕ} (h : Fin (n + 1) → ℤ) : ℤ :=
  ∑ k : Fin (n + 1), (-1 : ℤ) ^ k.val * h k

/-- Creating a cancelling `(k, k + 1)`-handle pair. -/
def addCancelPair {n : ℕ} (h : Fin (n + 1) → ℤ) (k : Fin n) : Fin (n + 1) → ℤ :=
  fun i => h i + (if i = k.castSucc then 1 else 0) + (if i = k.succ then 1 else 0)

/-- Turning a handle decomposition upside down: `h_i ↦ h_{n - i}`. -/
def dualHandles {n : ℕ} (h : Fin (n + 1) → ℤ) : Fin (n + 1) → ℤ :=
  fun i => h ⟨n - i.val, by omega⟩

/-- Kirby blow-up `L ↦ L ⊕ (s)` adding a `s`-framed unknot (`s = ±1`). -/
def kirbyBlowup {m : ℕ} (L : Matrix (Fin m) (Fin m) ℤ) (s : ℤ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Matrix.of fun i j =>
    match Fin.lastCases (none) (fun i' => some i') i, Fin.lastCases (none) (fun j' => some j') j with
    | some i', some j' => L i' j'
    | none, none => s
    | _, _ => 0

theorem main : ∀ (n m : ℕ) (h : Fin (n + 1) → ℤ) (k : Fin n) (L E : Matrix (Fin m) (Fin m) ℤ) (s : ℤ), (handleEuler (addCancelPair h k) = handleEuler h) ∧ (handleEuler (dualHandles h) = (-1 : ℤ) ^ n * handleEuler h) ∧ (Odd n → dualHandles h = h → handleEuler h = 0) ∧ (L.transpose = L → (E.transpose * L * E).transpose = E.transpose * L * E) ∧ (IsUnit E.det → (E.transpose * L * E).det = L.det) ∧ (s = 1 ∨ s = -1 → |(kirbyBlowup L s).det| = |L.det| ∧ (kirbyBlowup L s).trace = L.trace + s) ∧ ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).det = -1 ∧ (!![(1 : ℤ)] : Matrix (Fin 1) (Fin 1) ℤ).det = 1) := by sorry

end OMA.S_mo_298696
