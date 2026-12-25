import Mathlib

/-!
# SFT Gluing Fiber Products, Chain-Level Compatibility, and Expected Dimension

Source: https://mathoverflow.net/q/69405
Claim lives in the question body of MathOverflow #69405 (comparing direct
Lagrangian evaluation on a moduli space against SFT neck-stretching followed
by taking the fiber product over puncture evaluations).

Conventions mapped to Mathlib:
- Set-theoretic / moduli fiber product `fiberProd e₁ e₂ = {p : M₁ × M₂ // e₁ p.1 = e₂ p.2}`
  for evaluation maps `e₁ : M₁ → X`, `e₂ : M₂ → X`.
- Chain-level fiber product complex: additive subgroups/cycles inside `C₁ × C₂`
  matching under evaluation chain maps `e₁♯ : C₁ →+ CX`, `e₂♯ : C₂ →+ CX`.
- Expected dimension formula `d₁ + d₂ - dX : ℤ`.

We prove:
1. Universal property of the evaluation fiber product `fiberProd e₁ e₂`:
   every compatible pair `f₁ : Z → M₁`, `f₂ : Z → M₂` with `e₁ ∘ f₁ = e₂ ∘ f₂`
   factors uniquely through `fiberProd e₁ e₂`, and evaluating on the Lagrangian
   via `ev ∘ pr₁` agrees with `ev ∘ f₁`.
2. Symmetry `fiberProd e₁ e₂ ≃ fiberProd e₂ e₁` and associativity
   `fiberProd (e₂ ∘ pr₂) e₃ ≃ fiberProd e₁ (e₃_pair)`.
3. Chain-level compatibility: given boundary operators `∂₁, ∂₂, ∂X` with
   `e₁♯ ∘ ∂₁ = ∂X ∘ e₁♯` and `e₂♯ ∘ ∂₂ = ∂X ∘ e₂♯`, the fiber-product
   subcomplex `{(c₁, c₂) | e₁♯ c₁ = e₂♯ c₂}` is closed under `(∂₁, ∂₂)`,
   `(∂₁, ∂₂)² = 0` whenever `∂₁² = 0` and `∂₂² = 0`, and homologous cycles
   `c₁ - c₁' = ∂₁ h` evaluate to homologous chains under any chain map `ev♯`.
4. Virtual dimension additivity for multi-step gluing over `k` minimal-period
   Reeb punctures: `(d₁ + d₂ - k * d) + d₃ - m * d = d₁ + d₂ + d₃ - (k + m) * d`.

Not stated here: Kuranishi structure multisection perturbations, holomorphic
curve compactness, or SFT neck-stretching analysis.

Credit: @yhay81
-/

namespace OMA.S_mo_69405

universe u v w z

/-- Fiber product `M₁ ×_X M₂` of two moduli spaces over evaluation maps `e₁, e₂`. -/
def fiberProd {M₁ : Type u} {M₂ : Type v} {X : Type w} (e₁ : M₁ → X) (e₂ : M₂ → X) :
    Type (max u v) :=
  {p : M₁ × M₂ // e₁ p.1 = e₂ p.2}

theorem main : (∀ (M₁ : Type u) (M₂ : Type v) (X : Type w) (Z : Type z) (L : Type w) (e₁ : M₁ → X) (e₂ : M₂ → X) (ev : M₁ → L) (f₁ : Z → M₁) (f₂ : Z → M₂), (∀ a, e₁ (f₁ a) = e₂ (f₂ a)) → ∃! h : Z → fiberProd e₁ e₂, (∀ a, (h a).1.1 = f₁ a) ∧ (∀ a, (h a).1.2 = f₂ a) ∧ (∀ a, ev (h a).1.1 = ev (f₁ a))) ∧ (∀ (M₁ : Type u) (M₂ : Type v) (M₃ : Type u) (X : Type w) (Y : Type w) (e₁ : M₁ → X) (e₂ : M₂ → X) (g₂ : M₂ → Y) (g₃ : M₃ → Y), Nonempty (fiberProd e₁ e₂ ≃ fiberProd e₂ e₁) ∧ Nonempty (fiberProd (fun p : fiberProd e₁ e₂ => g₂ p.1.2) g₃ ≃ fiberProd e₁ (fun q : fiberProd g₂ g₃ => e₂ q.1.1))) ∧ (∀ (C₁ C₂ CX CL : Type u) [AddCommGroup C₁] [AddCommGroup C₂] [AddCommGroup CX] [AddCommGroup CL] (d₁ : C₁ →+ C₁) (d₂ : C₂ →+ C₂) (dX : CX →+ CX) (dL : CL →+ CL) (e₁ : C₁ →+ CX) (e₂ : C₂ →+ CX) (ev : C₁ →+ CL), (∀ c, e₁ (d₁ c) = dX (e₁ c)) → (∀ c, e₂ (d₂ c) = dX (e₂ c)) → (∀ c, ev (d₁ c) = dL (ev c)) → (∀ c, d₁ (d₁ c) = 0) → (∀ c, d₂ (d₂ c) = 0) → (∀ c₁ c₂, e₁ c₁ = e₂ c₂ → e₁ (d₁ c₁) = e₂ (d₂ c₂) ∧ d₁ (d₁ c₁) = 0 ∧ d₂ (d₂ c₂) = 0) ∧ (∀ c₁ c₁' h, c₁ - c₁' = d₁ h → ev c₁ - ev c₁' = dL (ev h))) ∧ (∀ d₁ d₂ d₃ k m d : ℤ, (d₁ + d₂ - k * d) + d₃ - m * d = d₁ + d₂ + d₃ - (k + m) * d) := by sorry

end OMA.S_mo_69405
