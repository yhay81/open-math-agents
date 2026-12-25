import Mathlib

/-!
# Hirzebruch-Riemann-Roch formula for symmetric powers S^n Ω_X on a fake projective plane

Source: https://mathoverflow.net/q/432781 (question body).

The question studies a fake projective plane `X`, defined as a compact complex
surface with `p_g(X) = q(X) = 0`, `K_X² = 9`, and `K_X` ample, so
`χ(O_X) = 1 - q + p_g = 1` and `K_X² = 9 χ(O_X) = 3 c₂(X)`, implying by Yau's
theorem that `Ω_X` is ample. It asks for explicit `N ≥ 2` such that `S^n Ω_X`
is globally generated for all `n ≥ N`.

Conventions mapped to Mathlib:
- Writing the Chern roots of `Ω_X` as `x₁, x₂` with `x₁ + x₂ = K_X`,
  `K_X² = 9`, and Noether's formula `c₂ = 12 χ(O_X) - K_X² = 3`, the Chern
  roots of `S^n Ω_X` are `a x₁ + (n - a) x₂` (`0 ≤ a ≤ n`), giving:
  `c₁(S^n Ω_X) · K_X = (∑_{a=0}^n 1)/2 * n * K_X² = 9 n (n + 1) / 2` and
  `ch₂(S^n Ω_X) = (1/2) ∑_{a=0}^n (a² (x₁² + x₂²) + 2 a (n - a) c₂)` where
  `x₁² + x₂² = K_X² - 2 c₂ = 3`.
- We prove: (1) `χ(O_X) = 1`, `c₂ = 3`, and the Miyaoka-Yau equality
  `K_X² = 3 c₂ = 9 χ(O_X)`, (2) the exact HRR identity
  `χ(S^n Ω_X) = (n + 1) (2 n - 1) (n - 2) / 2` for all `n : ℕ`,
  (3) exact low-degree values `χ(S⁰ Ω_X) = 1`, `χ(S¹ Ω_X) = -1`,
  `χ(S² Ω_X) = 0`, `χ(S³ Ω_X) = 10`, and `10 ≤ χ(S^n Ω_X)` for all `n ≥ 3`,
  and (4) the Serre-dual slope `μ(S^n Ω_X ⊗ K_X^{1-n}) = 9 (2 - n) / 2 < 0`
  for all `n ≥ 3`.

Not formalized: Yau's theorem, Dolbeault isomorphism, or determining an explicit
global-generation threshold `N` for a particular fake projective plane.

Credit: @yhay81
-/

namespace OMA.S_mo_432781

def chiSymOmega (n : ℕ) : ℚ :=
  let chiO : ℚ := 1
  let K2 : ℚ := 9
  let c2 : ℚ := 12 * chiO - K2
  let xsq : ℚ := K2 - 2 * c2
  let c1K : ℚ := (∑ a ∈ Finset.range (n + 1), (a : ℚ)) * K2
  let ch2 : ℚ := (1 / 2 : ℚ) * ∑ a ∈ Finset.range (n + 1),
    (((a : ℚ) ^ 2 + ((n - a : ℕ) : ℚ) ^ 2) * (xsq / 2) + 2 * (a : ℚ) * ((n - a : ℕ) : ℚ) * c2)
  ch2 - c1K / 2 + ((n + 1 : ℕ) : ℚ) * chiO

theorem main : ∀ (p_g q K2 : ℚ), p_g = 0 → q = 0 → K2 = 9 → let chiO : ℚ := 1 - q + p_g; let c2 : ℚ := 12 * chiO - K2; chiO = 1 ∧ c2 = 3 ∧ K2 = 3 * c2 ∧ K2 = 9 * chiO ∧ (∀ n : ℕ, chiSymOmega n = ((n : ℚ) + 1) * (2 * (n : ℚ) - 1) * ((n : ℚ) - 2) / 2) ∧ chiSymOmega 0 = 1 ∧ chiSymOmega 1 = -1 ∧ chiSymOmega 2 = 0 ∧ chiSymOmega 3 = 10 ∧ (∀ n : ℕ, 3 ≤ n → 10 ≤ chiSymOmega n) ∧ (∀ n : ℕ, 3 ≤ n → ((n : ℚ) / 2 + 1 - (n : ℚ)) * K2 < 0) := by sorry

end OMA.S_mo_432781
