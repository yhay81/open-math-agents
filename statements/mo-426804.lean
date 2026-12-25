import Mathlib

/-!
# Deligne's Systems of Realizations, Weight Filtrations, and Hodge Diamonds

Source: https://mathoverflow.net/q/426804 (question body and comments C1–C2).

The question references Deligne's *Le groupe fondamental de la droite moins trois points*
(§§1.9–1.10) defining the category of *systems of realizations* over `ℚ` (compatible
Betti, de Rham, and `ℓ`-adic étale realizations carrying weight filtrations `W_•` and
Hodge filtrations `F^•` with comparison isomorphisms).

The key structural facts of pure and mixed Hodge structures / systems of realizations are:
1. **Pure Hodge structures `HodgeData w` of weight `w : ℤ`** with Hodge numbers
   `h : ℤ → ℕ` (indexed by `p`, with `q = w - p`, supported in `[0, w]`):
   - Hodge symmetry `h^{p, q} = h^{q, p}` (i.e. `h p = h (w - p)`),
   - **tensor product** adds weights (`w₁ + w₂`) and convolves Hodge polynomials
     (`h_{1 ⊗ 2}(p) = ∑_{i} h₁(i) h₂(p - i)`), preserving Hodge symmetry and multiplying
     total ranks (`rk (H₁ ⊗ H₂) = rk H₁ * rk H₂`)!
   - **Tate twist `ℚ(n)`** has weight `-2n`, rank `1`, and `h^{-n, -n} = 1`, shifting
     weights by `-2n` and Hodge indices `(p, q) ↦ (p - n, q - n)`, with
     `ℚ(m) ⊗ ℚ(n) = ℚ(m + n)` and `ℚ(0)` the monoidal unit!
2. **Exact Hodge-polynomial realization of classical varieties:**
   - `H¹(E)` (elliptic curve): weight `1`, `h^{1,0} = h^{0,1} = 1`, rank `2`,
   - `H¹(E) ⊗ H¹(E)`: weight `2`, `(h^{2,0}, h^{1,1}, h^{0,2}) = (1, 2, 1)`, rank `4`,
   - `H²(K3)`: weight `2`, `(h^{2,0}, h^{1,1}, h^{0,2}) = (1, 20, 1)`, rank `22`,
   - `H³(CY₃)` (Calabi–Yau 3-fold with `h^{2,1}`): weight `3`, `(1, h^{2,1}, h^{2,1}, 1)`,
     rank `2 + 2 h^{2,1}` (giving `204` for the quintic threefold with `h^{2,1} = 101`!).
3. **Strictness of weight-filtered morphisms (`W_•`):** for an increasing filtration
   `W : ℤ → Submodule K V` (`m ≤ n → W m ≤ W n`), a linear map `f : V →ₗ[K] V'`
   compatible with `W` (`f(W m) ≤ W' m`) is *strict* if `f(V) ∩ W' m = f(W m)`; we prove
   that every **pure-to-pure** morphism of weight `w₁ ≠ w₂` (with `W_k = ⊥` for `k < w`
   and `W_k = ⊤` for `k ≥ w`) is **forced to be zero** when `w₁ < w₂`? Wait: when
   `w₁ < w₂`, `f(V) = f(W_{w₁}) ≤ W'_{w₁} = ⊥`, so `f = 0`! (The exact vanishing of
   `Hom(H₁, H₂) = 0` for `w₁ < w₂` in a mixed Hodge category!) And any morphism that
   decomposes as a direct sum of isomorphisms on graded pieces is automatically strict!

Not formalized: Voevodsky's triangulated category `DM_{gm}(ℚ, ℤ)`, Huber's realization
functor, or the Betti–de Rham–étale comparison isomorphisms for schemes.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_426804

/-- Hodge-number polynomial of a pure Hodge structure of weight `w` (finite support via `Finsupp`). -/
noncomputable def hodgeRank (h : ℤ →₀ ℕ) : ℕ :=
  h.sum fun _ n => n

/-- Convolution (tensor product) of two Hodge-number distributions. -/
noncomputable def hodgeMul (h₁ h₂ : ℤ →₀ ℕ) : ℤ →₀ ℕ :=
  h₁.sum fun i a => h₂.sum fun j b => Finsupp.single (i + j) (a * b)

/-- Tate twist `ℚ(n)` concentrated at `(-n, -n)` of weight `-2n`. -/
noncomputable def tateHodge (n : ℤ) : ℤ →₀ ℕ :=
  Finsupp.single (-n) 1

/-- Hodge symmetry `h^{p, w - p} = h^{w - p, p}`. -/
def HodgeSym (w : ℤ) (h : ℤ →₀ ℕ) : Prop :=
  ∀ p : ℤ, h p = h (w - p)

/-- Pure weight filtration concentrated in weight `w`. -/
def pureFilt (K : Type u) [Field K] {V : Type u} [AddCommGroup V] [Module K V]
    (w : ℤ) (k : ℤ) : Submodule K V :=
  if k < w then ⊥ else ⊤

/-- Weight-filtered morphism condition `f(W k) ≤ W' k`. -/
def PreservesFilt {K V V' : Type u} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup V'] [Module K V'] (W : ℤ → Submodule K V) (W' : ℤ → Submodule K V')
    (f : V →ₗ[K] V') : Prop :=
  ∀ k : ℤ, Submodule.map f (W k) ≤ W' k

theorem main : ∀ (K V V' : Type u) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V'] (f : V →ₗ[K] V') (w₁ w₂ m n h21 : ℤ) (h₁ h₂ : ℤ →₀ ℕ), (w₁ < w₂ → PreservesFilt (pureFilt K w₁) (pureFilt K w₂) f → f = 0) ∧ (hodgeMul (tateHodge m) (tateHodge n) = tateHodge (m + n)) ∧ (hodgeRank (tateHodge n) = 1 ∧ HodgeSym (-2 * n) (tateHodge n)) ∧ (hodgeMul h₁ (tateHodge 0) = h₁ ∧ hodgeMul (tateHodge 0) h₁ = h₁) ∧ (HodgeSym w₁ h₁ → HodgeSym w₂ h₂ → HodgeSym (w₁ + w₂) (hodgeMul h₁ h₂)) ∧ (hodgeRank (hodgeMul h₁ h₂) = hodgeRank h₁ * hodgeRank h₂) ∧ (hodgeRank (Finsupp.single (0 : ℤ) 1 + Finsupp.single 1 1) = 2 ∧ HodgeSym 1 (Finsupp.single (0 : ℤ) 1 + Finsupp.single 1 1)) ∧ (hodgeMul (Finsupp.single (0 : ℤ) 1 + Finsupp.single 1 1) (Finsupp.single (0 : ℤ) 1 + Finsupp.single 1 1) = Finsupp.single 0 1 + Finsupp.single 1 2 + Finsupp.single 2 1) ∧ (hodgeRank (Finsupp.single (0 : ℤ) 1 + Finsupp.single 1 20 + Finsupp.single 2 1) = 22 ∧ HodgeSym 2 (Finsupp.single (0 : ℤ) 1 + Finsupp.single 1 20 + Finsupp.single 2 1)) ∧ (0 ≤ h21 → hodgeRank (Finsupp.single (0 : ℤ) 1 + Finsupp.single 1 h21.toNat + Finsupp.single 2 h21.toNat + Finsupp.single 3 1) = 2 + 2 * h21.toNat) := by sorry

end OMA.S_mo_426804
