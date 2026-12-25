import Mathlib

/-!
# Height comparison transfer of the Northcott property and Northcott finiteness for ℚ

Source: https://mathoverflow.net/q/315022 (question body).

In recalling Faltings' proof of the Mordell conjecture, the question notes that
finiteness of abelian varieties with respect to the Faltings height is
inherited from the Northcott property on the modular height via a comparison
inequality between the two heights.

Conventions mapped to Mathlib:
- Define `HasNorthcott (h : α → ℝ) : Prop := ∀ B : ℝ, ({x : α | h x ≤ B}).Finite`.
- For `q : ℚ`, define the naive logarithmic Weil height
  `naiveHeight q := Real.log (max (q.num.natAbs : ℝ) (q.den : ℝ))`.
- We prove:
  (1) comparison transfer: if `HasNorthcott h₂` and there exist `a > 0` and
      `C : ℝ` such that `∀ x, a * h₂ x - C ≤ h₁ x`, then `HasNorthcott h₁`
      (in particular, `∀ x, |h₁ x - h₂ x| ≤ C` implies `HasNorthcott h₁ ↔ HasNorthcott h₂`),
  (2) nonnegativity: `0 ≤ naiveHeight q` for all `q : ℚ`,
  and (3) Northcott finiteness for `ℚ`: `HasNorthcott naiveHeight`.

Not formalized: Faltings heights, Siegel modular stacks `A_g`, or ampleness
of the Hodge bundle `ω_{A/A_g}`.

Credit: @yhay81
-/

namespace OMA.S_mo_315022

universe u

def HasNorthcott {α : Type u} (h : α → ℝ) : Prop :=
  ∀ B : ℝ, ({x : α | h x ≤ B}).Finite

noncomputable def naiveHeight (q : ℚ) : ℝ :=
  Real.log (max (q.num.natAbs : ℝ) (q.den : ℝ))

theorem main : (∀ {α : Type u} (h₁ h₂ : α → ℝ) (a C : ℝ), 0 < a → (∀ x : α, a * h₂ x - C ≤ h₁ x) → HasNorthcott h₂ → HasNorthcott h₁) ∧ (∀ {α : Type u} (h₁ h₂ : α → ℝ) (C : ℝ), (∀ x : α, |h₁ x - h₂ x| ≤ C) → (HasNorthcott h₁ ↔ HasNorthcott h₂)) ∧ (∀ q : ℚ, 0 ≤ naiveHeight q) ∧ HasNorthcott naiveHeight := by sorry

end OMA.S_mo_315022
