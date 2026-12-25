import Mathlib

/-!
# Scaling Invariance of Weierstrass/Néron Differential Ratios and `K3` Analog

Source: https://mathoverflow.net/questions/301181 (question body recalling
the canonical Néron differential `ω` on an elliptic curve and asking about
an analogous canonical differential on `K3` surfaces).

Under an admissible Weierstrass change of variables
`(x, y) ↦ (u² x + r, u³ y + u² s x + t)` (`u ∈ Kˣ`) over a field `K`:
- The invariant differential scales as `ω' = u⁻¹ ω`.
- The Tate invariants scale as `c₄' = u⁻⁴ c₄`, `c₆' = u⁻⁶ c₆`, `Δ' = u⁻¹² Δ`.
1. Consequently the weighted ratios `c₄ / ω⁴`, `c₆ / ω⁶`, and `Δ / ω¹²` are
   strictly invariant, as is the `j`-invariant `j = c₄³ / Δ` (when `Δ ≠ 0`).
2. `12`-th power minimality: for a `p`-adic valuation `v(Δ') = v(Δ) - 12 v(u)`,
   `v(Δ') ≡ v(Δ) (mod 12)`, and shifting `u` by `p^k` changes `v(Δ)` by `-12 k`
   and `v(ω)` by `-k` (so `Δ / ω¹²` is independent of the choice of minimal
   model!).
3. On a `K3` surface (`ω_S` scales by `u⁻¹`), `c₂(S) = 24` and the weight-`2`
   differential scaling gives `(ω_S')² = u⁻² ω_S²`.

What is not formalized: modularity of `K3` surfaces or canonical integral models
of `K3` surfaces over `ℤ`.

Credit: @yhay81
-/

namespace OMA.S_mo_301181

theorem main : (∀ (K : Type) [Field K] (u ω c4 c6 Δ : K), u ≠ 0 → ω ≠ 0 → let ω' := u⁻¹ * ω; let c4' := u⁻¹ ^ 4 * c4; let c6' := u⁻¹ ^ 6 * c6; let Δ' := u⁻¹ ^ 12 * Δ; c4' / ω' ^ 4 = c4 / ω ^ 4 ∧ c6' / ω' ^ 6 = c6 / ω ^ 6 ∧ Δ' / ω' ^ 12 = Δ / ω ^ 12 ∧ (Δ ≠ 0 → c4' ^ 3 / Δ' = c4 ^ 3 / Δ) ∧ (ω' ^ 2 = u⁻¹ ^ 2 * ω ^ 2)) ∧ (∀ (vΔ vω k : ℤ), (vΔ - 12 * k) - 12 * (vω - k) = vΔ - 12 * vω ∧ (12 : ℤ) ∣ (vΔ - 12 * k) - vΔ) := by sorry

end OMA.S_mo_301181
