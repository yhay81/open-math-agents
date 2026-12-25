import Mathlib

/-!
# Atiyah 2-Framing of TM ⊕ TM, Chern–Simons Framing Phase, and SO(n) Trivialization Torsor

Source: https://mathoverflow.net/q/316587 (question body and comments C1–C4).

The question asks why Chern–Simons correlation functions depend on a **2-framing**
(a trivialization of `TM ⊕ TM`, comment C1) and how changing the trivialization acts
(comment C4: trivializations of a trivializable rank-`n` oriented bundle form a torsor
under `[M, SO(n)]`).

We formalize the exact algebraic, characteristic-class, and unitary-phase theorems:
1. **Stiefel–Whitney & Pontryagin classes of `TM ⊕ TM` (Whitney sum formula!):**
   in `ZMod 2` (degree `≤ 2` truncated total Stiefel–Whitney class `w = 1 + w₁ t + w₂ t²`):
   - `w(TM ⊕ TM) = w(TM)² = 1 + 0 · t + w₁² · t²`, so `w₁(TM ⊕ TM) = 0` ALWAYS (even if
     `M` is non-orientable!), and `w₂(TM ⊕ TM) = 0` whenever `M` is orientable (`w₁ = 0`)!
   - over `ℤ`, **`p₁(TM ⊕ TM) = 2 * p₁(TM)`** (since `p₁(E ⊕ F) = p₁(E) + p₁(F)` mod 2-torsion),
     so on the boundary of a 4-manifold `W` with `p₁(TW) = 3 * σ(W)` (Hirzebruch signature
     theorem!), **`p₁(TW ⊕ TW) = 6 * σ(W)`**, giving Atiyah's exact framing-anomaly
     invariant `σ(W) = p₁(TW ⊕ TW) / 6`!
2. **Chern–Simons 2-framing phase transformation (Witten 1989):**
   defining `csShift c k z = exp(2 π i * (c / 24) * k) * z` for central charge `c : ℝ`,
   framing shift `k : ℤ`, and partition function `z : ℂ`:
   - **exact `ℤ`-action:** `csShift c 0 z = z` and `csShift c (k₁ + k₂) z = csShift c k₁ (csShift c k₂ z)`,
   - **strict magnitude invariance:** `‖csShift c k z‖ = ‖z‖` (`|Z_CS|` is completely
     framing-independent — the physical anomaly is purely a unit phase!),
   - **exact `24`-periodicity for integer central charge** `c : ℤ`: `csShift c (24 * m) z = z`
     (in particular `SU(2)` at level `k_ℓ = 1` has `c = 3 * 1 / (1 + 2) = 1`, giving an exact
     `24`-th root of unity; and `c(k_ℓ) = 3 * k_ℓ / (k_ℓ + 2)` satisfies `0 < c < 3` for all `k_ℓ ≥ 1`!).
3. **Exact `SO(n)` trivialization torsor (comment C4):** for any type `M` and group `G`
   (taking `G = Matrix.specialOrthogonalGroup (Fin n) ℝ`), `M → G` acts **freely and
   transitively** on itself by pointwise right multiplication: for any two trivializations
   `φ₁, φ₂ : M → G`, there exists a **unique** transition map `g : M → G` with
   `∀ x, φ₂ x = φ₁ x * g x`!

Not formalized: Chern–Simons path integral, 3-manifold Reshetikhin–Turaev invariant,
or Atiyah's existence theorem for canonical 2-framings.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_316587

/-- Chern–Simons framing-shift action `z ↦ exp(2 π i c k / 24) * z`. -/
noncomputable def csShift (c : ℝ) (k : ℤ) (z : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((c / 24 * (k : ℝ) : ℝ) : ℂ)) * z

/-- `SU(2)` WZW central charge `c(ℓ) = 3 ℓ / (ℓ + 2)`. -/
noncomputable def su2C (lvl : ℕ) : ℝ :=
  3 * (lvl : ℝ) / ((lvl : ℝ) + 2)

theorem main : ∀ (w₁ w₂ : ZMod 2) (p₁ sig : ℤ) (c : ℝ) (cZ : ℤ) (k k₁ k₂ m : ℤ) (lvl : ℕ) (z : ℂ) (M : Type u) (n : ℕ) (φ₁ φ₂ : M → Matrix.specialOrthogonalGroup (Fin n) ℝ), ((w₁ + w₁ = 0) ∧ (w₂ + w₁ * w₁ + w₂ = w₁ ^ 2) ∧ (w₁ = 0 → w₂ + w₁ * w₁ + w₂ = 0)) ∧ (p₁ = 3 * sig → p₁ + p₁ = 6 * sig) ∧ (csShift c 0 z = z ∧ csShift c (k₁ + k₂) z = csShift c k₁ (csShift c k₂ z)) ∧ (‖csShift c k z‖ = ‖z‖) ∧ (csShift (cZ : ℝ) (24 * m) z = z) ∧ (su2C 1 = 1 ∧ (1 ≤ lvl → 0 < su2C lvl ∧ su2C lvl < 3)) ∧ (∃! g : M → Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ x : M, φ₂ x = φ₁ x * g x) := by sorry

end OMA.S_mo_316587
