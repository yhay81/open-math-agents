import Mathlib

/-!
# Finite Dimensionality of `CH₀(S)_{deg=0}`: Stabilization and Fiber Dimension Bounds

Source: https://mathoverflow.net/questions/419659 (question body defining
finite dimensionality of `CH₀(S)_{deg=0}` via `dim im(θ_d^S) = 4d - r_d`).

Model the nondecreasing sequence of image dimensions `f d := dim im(θ_d^S)` on a
complex projective surface `S`, where `dim Sym^{d,d}(S) = 4 * d` and `r_d` is
the general fiber dimension (`r_d ≤ 4 * d`, `f d = 4 * d - r_d`):
1. Stabilization: if `f : ℕ → ℕ` is monotone and bounded above (`∃ C, ∀ d, f d ≤ C`),
   then `f` is eventually constant (`∃ N, ∀ d ≥ N, f d = f N`), and its supremum
   is attained (`∃ N, ∀ d, f d ≤ f N`).
2. Fiber-dimension characterization: `∃ C, ∀ d, 4 * d - r d ≤ C` **if and only if**
   `∃ C, ∀ d, 4 * d ≤ r d + C`.

What is not formalized: Mumford's theorem showing that uncountable general
fibers of `θ_d^S` force finite dimensionality of `CH₀(S)_{deg=0}`.

Credit: @yhay81
-/

namespace OMA.S_mo_419659

theorem main : (∀ (f : ℕ → ℕ), Monotone f → (∃ C : ℕ, ∀ d : ℕ, f d ≤ C) → ∃ N : ℕ, ∀ d : ℕ, N ≤ d → f d = f N) ∧ (∀ (r : ℕ → ℕ), (∃ C : ℕ, ∀ d : ℕ, 4 * d - r d ≤ C) ↔ (∃ C : ℕ, ∀ d : ℕ, 4 * d ≤ r d + C)) := by sorry

end OMA.S_mo_419659
