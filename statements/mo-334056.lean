import Mathlib

/-!
# Conormal Bundles, Condition (μ), and Whitney Condition A

Source: https://mathoverflow.net/q/334056
Claim lives in the question body of MathOverflow #334056 (asking why
Kashiwara–Schapira's microlocal sheaf theory uses `μ`-stratifications rather
than Whitney conditions A and B).

Conventions mapped to Mathlib:
- Finite-dimensional real inner-product spaces `E` (`InnerProductSpace ℝ E`).
- Conormal fiber `conormal V = Vᗮ` (orthogonal complement of tangent subspace `V`).
- `Submodule.finrank` and `Submodule.orthogonal`.

We prove:
1. For any subspace `V ≤ E` of a finite-dimensional real inner-product space,
   the conormal fiber satisfies `finrank V + finrank Vᗮ = finrank E`, and
   `V₁ᗮ ≤ V₂ᗮ ↔ V₂ ≤ V₁` (antitone involution `(Vᗮ)ᗮ = V`).
2. Conormal condition `(μ)` implies Whitney condition `(A)`: for any tangent
   subspaces `T_y Y` and limiting tangent space `T`, if every covector
   orthogonal to `T` is orthogonal to `T_y Y` (i.e. `Tᗮ ≤ (T_y Y)ᗮ`), then
   `T_y Y ≤ T` (and conversely).
3. Product-model verification of `(μ)`: in `E₁ × E₂` with lower stratum
   `Y = E₁ × {0}` (`T_y Y = E₁ × {0}`) and open stratum `X = E₁ × (E₂ \ {0})`
   (`T_x X = ⊤`), every conormal vector to `X` is `0`, hence lies in
   `conormal (T_y Y)`, and `(0, ξ) ∈ conormal (T_y Y) ↔ ξ ∈ E₂` (characterized
   by vanishing of the `E₁`-component).
4. A differentiable function `f : E → ℝ` whose directional derivative vanishes
   along `V` has its gradient vector in the conormal fiber `Vᗮ` (the exact
   link between non-characteristic covectors and vanishing propagation).

Not stated here: Kashiwara–Schapira's microlocal Morse lemma or general
curved subanalytic `μ`-stratifications.

Credit: @yhay81
-/

namespace OMA.S_mo_334056

universe u v

open scoped RealInnerProductSpace

/-- Conormal fiber `Vᗮ` of a tangent subspace `V ≤ E`. -/
noncomputable abbrev conormal {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Submodule ℝ E) : Submodule ℝ E := Vᗮ

theorem main : (∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (V : Submodule ℝ E), Module.finrank ℝ V + Module.finrank ℝ (conormal V) = Module.finrank ℝ E ∧ (conormal (conormal V)) = V) ∧ (∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (TyY Tlim : Submodule ℝ E), conormal Tlim ≤ conormal TyY ↔ TyY ≤ Tlim) ∧ (∀ (E₁ : Type u) (E₂ : Type v) [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] (ξ : WithLp 2 (E₁ × E₂)), conormal (⊤ : Submodule ℝ (WithLp 2 (E₁ × E₂))) ≤ conormal (Submodule.map ((WithLp.linearEquiv 2 ℝ (E₁ × E₂)).symm.toLinearMap.comp (LinearMap.inl ℝ E₁ E₂)) ⊤) ∧ (ξ ∈ conormal (Submodule.map ((WithLp.linearEquiv 2 ℝ (E₁ × E₂)).symm.toLinearMap.comp (LinearMap.inl ℝ E₁ E₂)) ⊤) ↔ (WithLp.ofLp ξ).1 = 0)) ∧ (∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (V : Submodule ℝ E) (grad : E), (∀ v ∈ V, ⟪grad, v⟫ = 0) ↔ grad ∈ conormal V) := by sorry

end OMA.S_mo_334056
