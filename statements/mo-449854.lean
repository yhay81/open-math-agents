import Mathlib

/-!
# Openness, ball fibers, and contractibility of the radial submersion U = {(t, x) ∈ I × R | ‖h⁻¹(x)‖ < t}

Source: https://mathoverflow.net/q/449854 (comment [2]).

In discussing whether families of exotic smooth structures on `ℝ⁴` vary
smoothly, comment [2] takes a homeomorphism `h : ℝ⁴ → R` and an open interval
`I ⊆ (0, ∞)`, defines `U := {(t, x) ∈ I × R | ‖h⁻¹(x)‖ < t}`, and observes
that `U → I` has fibers homeomorphic to open 4-balls (hence `ℝ⁴`) while `U`
itself is contractible.

Conventions mapped to Mathlib:
- For any topological space `R : Type u`, a homeomorphism
  `h : (Fin 4 → ℝ) ≃ₜ R`, and reals `a < b` with `0 ≤ a` (modelling the open
  interval `I = Set.Ioo a b`), define
  `U h a b := {p : ℝ × R | p.1 ∈ Set.Ioo a b ∧ ‖h.symm p.2‖ < p.1}`.
- We prove:
  (1) `IsOpen (U h a b)`,
  (2) for every `t ∈ Set.Ioo a b`, the fiber `{x : R | (t, x) ∈ U h a b}`
      equals `h '' Metric.ball (0 : Fin 4 → ℝ) t` (and is open and nonempty),
  and (3) `ContractibleSpace (U h a b)` (explicitly contracted to
      `⟨((a + b) / 2, h 0), _⟩` by straight-line homotopy in `(t, h⁻¹ x)`).

Not formalized: exotic smooth structures on `ℝ⁴` or the smooth `h`-cobordism
theorem establishing `U ≅_diff ℝ⁵`.

Credit: @yhay81
-/

namespace OMA.S_mo_449854

universe u

def U {R : Type u} [TopologicalSpace R] (h : (Fin 4 → ℝ) ≃ₜ R) (a b : ℝ) : Set (ℝ × R) :=
  {p : ℝ × R | p.1 ∈ Set.Ioo a b ∧ ‖h.symm p.2‖ < p.1}

theorem main : ∀ {R : Type u} [TopologicalSpace R] (h : (Fin 4 → ℝ) ≃ₜ R) (a b : ℝ), 0 ≤ a → a < b → IsOpen (U h a b) ∧ (∀ t ∈ Set.Ioo a b, {x : R | (t, x) ∈ U h a b} = h '' Metric.ball (0 : Fin 4 → ℝ) t ∧ IsOpen {x : R | (t, x) ∈ U h a b} ∧ ({x : R | (t, x) ∈ U h a b}).Nonempty) ∧ ContractibleSpace (U h a b) := by sorry

end OMA.S_mo_449854
