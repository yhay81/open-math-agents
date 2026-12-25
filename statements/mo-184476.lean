import Mathlib

/-!
# Weight-2 Eisenstein series q-expansion identity for Γ₀(N)

Source: https://mathoverflow.net/q/184476 (question body).

The question asks for the moduli interpretation of the Diamond-Shurman basis of
Eisenstein series for `M₂(Γ₀(N))`, and gives the explicit prime-level example
`F = (N - 1)/24 + ∑_{n ≥ 1} σ₁'(n) qⁿ`, where `σ₁'(n) = ∑_{d ∣ n, gcd(d, N) = 1} d`.

Conventions mapped to Mathlib:
- `sigma1 n = ∑ d ∈ n.divisors, d` and
  `sigma1Prime N n = ∑ d ∈ n.divisors.filter (fun d ↦ Nat.Coprime d N), d`.
- We formalize the exact arithmetic and q-series properties of this prime-level
  example: (1) divisor-sum recurrence `σ₁'(n) + N σ₁(n / N) = σ₁(n)` when `N ∣ n`
  and `σ₁'(n) = σ₁(n)` when `¬ N ∣ n`, (2) `σ₁'(N^k) = 1` for all `k : ℕ`,
  (3) multiplicativity of `σ₁' N` on coprime arguments, and (4) the exact
  q-expansion identity `(N - 1)/24 + ∑_{n ≥ 1} σ₁'(n) qⁿ = (N E₂(Nτ) - E₂(τ))/24`
  for all `q : ℂ` with `‖q‖ < 1`, where `E₂(q) = 1 - 24 ∑_{n ≥ 1} σ₁(n) qⁿ`.

Not formalized: the general geometric moduli rule on pairs `(E, φ)` for all
Diamond-Shurman basis elements `(φ, ψ, t)`.

Credit: @yhay81
-/

namespace OMA.S_mo_184476

def sigma1 (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

def sigma1Prime (N n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors.filter (fun d ↦ Nat.Coprime d N), d

noncomputable def eisenstein2Series (q : ℂ) : ℂ :=
  1 - 24 * ∑' n : ℕ, (sigma1 (n + 1) : ℂ) * q ^ (n + 1)

theorem main : ∀ (N : ℕ), N.Prime → (∀ n : ℕ, 0 < n → (N ∣ n → sigma1Prime N n + N * sigma1 (n / N) = sigma1 n) ∧ (¬ N ∣ n → sigma1Prime N n = sigma1 n)) ∧ (∀ k : ℕ, sigma1Prime N (N ^ k) = 1) ∧ (∀ m n : ℕ, Nat.Coprime m n → sigma1Prime N (m * n) = sigma1Prime N m * sigma1Prime N n) ∧ (∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ ↦ (sigma1Prime N (n + 1) : ℂ) * q ^ (n + 1)) ∧ ((N : ℂ) - 1) / 24 + ∑' n : ℕ, (sigma1Prime N (n + 1) : ℂ) * q ^ (n + 1) = ((N : ℂ) * eisenstein2Series (q ^ N) - eisenstein2Series q) / 24) := by sorry

end OMA.S_mo_184476
