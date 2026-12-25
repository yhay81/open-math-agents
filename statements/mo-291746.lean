import Mathlib

/-!
# Regular Representation, Tomita Involution `J`, and Tracial Plancherel Identity

Source: https://mathoverflow.net/q/291746
Claim lives in the question body of MathOverflow #291746 (Dixmier's Plancherel
theorem for unimodular groups `G`: left/right regular representations `λ, ρ`,
involution `J f (x) = star (f x⁻¹)`, natural trace `t(f) = f(1)`, and
decomposition of `L²(G)`).

Conventions mapped to Mathlib:
- Unimodular group modeled by a finite group `G` (`[Group G] [Fintype G] [DecidableEq G]`).
- Left regular action `leftReg g f h := f (g⁻¹ * h)` and right regular action
  `rightReg g f h := f (h * g)`.
- Involution `tomitaJ f h := star (f h⁻¹)`.
- Convolution `conv f₁ f₂ h := ∑ x : G, f₁ x * f₂ (x⁻¹ * h)` and trace `f 1`.

We prove:
1. `leftReg` and `rightReg` are commuting group actions (`leftReg g (rightReg k f) = rightReg k (leftReg g f)`),
   `tomitaJ` is an involution (`tomitaJ (tomitaJ f) = f`), and `tomitaJ`
   intertwines `leftReg` and `rightReg` (`tomitaJ (leftReg g f) = rightReg g (tomitaJ f)`).
2. Unimodular traciality and Plancherel positivity:
   `conv f₁ f₂ 1 = conv f₂ f₁ 1` (traciality of `ε₁`),
   `conv (tomitaJ f) f 1 = ∑ x : G, ((‖f x‖ ^ 2 : ℝ) : ℂ)`,
   `0 ≤ (conv (tomitaJ f) f 1).re`, and `(conv (tomitaJ f) f 1).re = 0 ↔ f = 0`.
3. Unitarity of `leftReg g` and anti-unitarity of `tomitaJ` with respect to the
   `L²(G)` inner product `∑ x : G, star (f₁ x) * f₂ x`.

Not stated here: Harish-Chandra's Plancherel formula for noncompact real
reductive Lie groups over parabolic subgroups `P = MAN` and discrete series.

Credit: @yhay81
-/

namespace OMA.S_mo_291746

universe u

/-- Left regular action `(λ(g) f)(h) = f(g⁻¹ h)`. -/
def leftReg {G : Type u} [Group G] (g : G) (f : G → ℂ) : G → ℂ := fun h => f (g⁻¹ * h)

/-- Right regular action `(ρ(g) f)(h) = f(h g)`. -/
def rightReg {G : Type u} [Group G] (g : G) (f : G → ℂ) : G → ℂ := fun h => f (h * g)

/-- Tomita involution `(J f)(h) = conj(f(h⁻¹))`. -/
def tomitaJ {G : Type u} [Group G] (f : G → ℂ) : G → ℂ := fun h => star (f h⁻¹)

/-- Group-algebra convolution `(f₁ * f₂)(h) = ∑ x, f₁(x) f₂(x⁻¹ h)`. -/
def conv {G : Type u} [Group G] [Fintype G] (f₁ f₂ : G → ℂ) : G → ℂ :=
  fun h => ∑ x : G, f₁ x * f₂ (x⁻¹ * h)

theorem main : (∀ (G : Type u) [Group G] (g k : G) (f : G → ℂ), leftReg g (rightReg k f) = rightReg k (leftReg g f) ∧ tomitaJ (tomitaJ f) = f ∧ tomitaJ (leftReg g f) = rightReg g (tomitaJ f)) ∧ (∀ (G : Type u) [Group G] [Fintype G] (f₁ f₂ f : G → ℂ), conv f₁ f₂ 1 = conv f₂ f₁ 1 ∧ conv (tomitaJ f) f 1 = ∑ x : G, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∧ 0 ≤ (conv (tomitaJ f) f 1).re ∧ ((conv (tomitaJ f) f 1).re = 0 ↔ f = 0)) ∧ (∀ (G : Type u) [Group G] [Fintype G] (g : G) (f₁ f₂ : G → ℂ), (∑ x : G, star (leftReg g f₁ x) * leftReg g f₂ x = ∑ x : G, star (f₁ x) * f₂ x) ∧ (∑ x : G, star (tomitaJ f₁ x) * tomitaJ f₂ x = ∑ x : G, star (f₂ x) * f₁ x)) := by sorry

end OMA.S_mo_291746
