import Mathlib

/-!
# Relative Ampleness Positivity Cone, Twisting by f^*A^m, and Surface Self-Intersection

Source: https://mathoverflow.net/q/142586 (question body and comments).

The question recalls three equivalent characterizations of an `f`-ample line
bundle `L` for a proper morphism `f : X → T` (fibral ampleness, positivity
`D^{dim V} · V > 0` on vertical subvarieties, and ampleness of `L ⊗ f^* A^{⊗ m}`
for large `m` when `A` is ample on `T`) and asks whether they remain equivalent
when `X` is an algebraic space.

We formalize the exact numerical positivity and cone theorems underlying the
twisting characterization `L ⊗ f^* A^{⊗ m}`:
1. Finite-family twisting positivity: given finitely many curve intersection
   pairs `(a i, b i) : ℝ × ℝ` (`i ∈ s`, modeling `(L · C_i, f^* A · C_i)`)
   such that every pair satisfies `0 ≤ b i` and `(b i = 0 → 0 < a i)`
   (fibral positivity on vertical curves!), there exists `M : ℕ` such that for
   every `m ≥ M` and every `i ∈ s`, `0 < a i + (m : ℝ) * b i`!
2. Surface self-intersection positivity: for `(D + m H)^2 = D^2 + 2 m (D · H)
   + m^2 H^2`, if either `0 < H^2`, or (`H^2 = 0 ∧ 0 < D · H`), or
   (`H^2 = 0 ∧ D · H = 0 ∧ 0 < D^2`), then there exists `M : ℕ` such that
   `0 < D^2 + 2 * (m : ℝ) * DH + (m : ℝ)^2 * H^2` for all `m ≥ M`.
3. Convexity of the strictly positive / ample cone: for any index set `S`, the
   cone `{ d : ι → ℝ | ∀ i ∈ S, 0 < ∑ j, d j * c i j }` is closed under
   addition and strictly positive scalar multiplication (`t > 0`).
4. Monotonicity of positivity under pullback base change: if `a > 0` and
   `b ≥ 0`, then `a + m * b > 0` for every `m : ℕ`.

Not stated: proper morphisms of algebraic spaces, theorem of formal functions,
and Lazarsfeld's proof of equivalence of relative ampleness criteria.

Credit: @yhay81
-/

namespace OMA.S_mo_142586

universe u v

theorem main : (∀ (ι : Type u) (s : Finset ι) (a b : ι → ℝ), (∀ i ∈ s, 0 ≤ b i) → (∀ i ∈ s, b i = 0 → 0 < a i) → ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ i ∈ s, 0 < a i + (m : ℝ) * b i) ∧ (∀ D2 DH H2 : ℝ, (0 < H2 ∨ (H2 = 0 ∧ 0 < DH) ∨ (H2 = 0 ∧ DH = 0 ∧ 0 < D2)) → ∃ M : ℕ, ∀ m : ℕ, M ≤ m → 0 < D2 + 2 * (m : ℝ) * DH + (m : ℝ) ^ 2 * H2) ∧ (∀ (α : Type u) (β : Type v) [Fintype β] (S : Set α) (c : α → β → ℝ) (d₁ d₂ : β → ℝ) (t : ℝ), (∀ i ∈ S, 0 < ∑ j : β, d₁ j * c i j) → (∀ i ∈ S, 0 < ∑ j : β, d₂ j * c i j) → 0 < t → (∀ i ∈ S, 0 < ∑ j : β, (d₁ j + d₂ j) * c i j) ∧ (∀ i ∈ S, 0 < ∑ j : β, (t * d₁ j) * c i j)) ∧ (∀ (a b : ℝ) (m : ℕ), 0 < a → 0 ≤ b → 0 < a + (m : ℝ) * b) := by sorry

end OMA.S_mo_142586
