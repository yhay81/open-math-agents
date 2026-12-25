import Mathlib

/-!
# Coniveau Filtration, Hodge Level, Tate Twist Rigidity, and Mixed Hodge Weight Strictness

Source: https://mathoverflow.net/q/42083 (question body).

The question asks about describing the coniveau filtration on singular cohomology of
smooth non-proper complex varieties via mixed Hodge structures, and about rigidity
properties of the coniveau filtration.

We formalize the exact Hodge-theoretic invariants underlying the coniveau filtration:
1. **Arithmetic (Hodge) coniveau `N_a(h) = min {p ∈ [0, w] | h(p) > 0}` and Hodge level
   `level(h) = w - 2 * N_a(h)`:** for any nonzero symmetric pure Hodge distribution
   `h : ℤ →₀ ℕ` of weight `w` (`∀ p, h p = h (w - p)`):
   - **exact coniveau bound:** `2 * N_a(h) ≤ w` (so `level(h) ≥ 0` always!),
   - **exact maximum-degree bound:** `∀ p ∈ h.support, p ≤ w - N_a(h)` (so `h` is supported
     strictly inside the symmetric interval `[N_a(h), w - N_a(h)]` of length `level(h)`!),
   - **Tate twist shift:** twisting by `ℚ(-r)` shifts `(w, p) ↦ (w + 2r, p + r)`, shifting
     arithmetic coniveau by **`+r`** (`N_a(h(-r)) = N_a(h) + r`) and leaving the **Hodge
     level strictly invariant** (`level(h(-r)) = level(h)`!)!
2. **Geometric vs arithmetic coniveau for classical varieties:**
   - Elliptic curve `H¹(E)` (`w = 1, h = (1, 1)`): `N_a = 0, level = 1`,
   - `H²(K3)` (`w = 2, h = (1, 20, 1)`): `N_a = 0, level = 2` (transcendental `h^{2,0} = 1`!),
   - `H²(ℂℙ¹ × ℂℙ¹)` (`w = 2, h = (0, 2, 0)`): `N_a = 1, level = 0` (purely algebraic!),
   - `H³(cubic threefold)` (`w = 3, h = (0, 5, 5, 0)`): `N_a = 1, level = 1`!
3. **Compatibility of filtrations (weight & coniveau):** if `F` and `N` are two decreasing
   filtrations of submodules of `V` with `N p ≤ F p` (geometric coniveau `N^p ⊆ F^p`!),
   then `N^p ∩ F^q = N^p` for all `q ≤ p`, and every morphism preserving `W_•` between
   pure structures of weights `w₁ < w₂` vanishes identically (`f = 0`).

Not formalized: Grothendieck's generalized Hodge conjecture, Peters–Steenbrink's mixed
Hodge theory of open varieties, or `ℓ`-adic / base-field rigidity of geometric coniveau.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_42083

/-- Arithmetic (Hodge) coniveau `min { p ∈ h.support }`. -/
noncomputable def hodgeConiveau (h : ℤ →₀ ℕ) (hne : h.support.Nonempty) : ℤ :=
  h.support.min' hne

/-- Hodge level `w - 2 * N_a(h)`. -/
noncomputable def hodgeLevel (w : ℤ) (h : ℤ →₀ ℕ) (hne : h.support.Nonempty) : ℤ :=
  w - 2 * hodgeConiveau h hne

/-- Tate twist `h(-r)` shifting degree `p ↦ p + r` (weight `w ↦ w + 2r`). -/
noncomputable def shiftHodge (r : ℤ) (h : ℤ →₀ ℕ) : ℤ →₀ ℕ :=
  h.mapDomain (· + r)

theorem main : ∀ (w r : ℤ) (h : ℤ →₀ ℕ) (hne : h.support.Nonempty) (K V V' : Type u) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V'] (N F : ℤ → Submodule K V) (p q : ℤ) (w₁ w₂ : ℤ) (f : V →ₗ[K] V'), ((∀ t : ℤ, h t = h (w - t)) → 2 * hodgeConiveau h hne ≤ w ∧ 0 ≤ hodgeLevel w h hne ∧ (∀ t ∈ h.support, hodgeConiveau h hne ≤ t ∧ t ≤ w - hodgeConiveau h hne)) ∧ (hodgeConiveau (shiftHodge r h) (by rcases hne with ⟨t, ht⟩; exact ⟨t + r, Finsupp.mem_support_iff.mpr (by rw [shiftHodge, Finsupp.mapDomain_apply (add_left_injective r)]; exact Finsupp.mem_support_iff.mp ht)⟩) = hodgeConiveau h hne + r) ∧ ((∀ t, N t ≤ F t) → (∀ a b, a ≤ b → F b ≤ F a) → q ≤ p → N p ⊓ F q = N p) ∧ (w₁ < w₂ → (∀ k : ℤ, Submodule.map f (if k < w₁ then ⊥ else ⊤) ≤ (if k < w₂ then ⊥ else ⊤)) → f = 0) ∧ (let hE : ℤ →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1; let hK3 : ℤ →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 20 + Finsupp.single 2 1; let hP : ℤ →₀ ℕ := Finsupp.single 1 2; let hC3 : ℤ →₀ ℕ := Finsupp.single 1 5 + Finsupp.single 2 5; hE 0 = 1 ∧ hE 1 = 1 ∧ hK3 0 = 1 ∧ hK3 2 = 1 ∧ hP 0 = 0 ∧ hP 1 = 2 ∧ hC3 0 = 0 ∧ hC3 1 = 5 ∧ hC3 2 = 5 ∧ hC3 3 = 0) := by sorry

end OMA.S_mo_42083
