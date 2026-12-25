import Mathlib

/-!
# The F_1 analogy: q -> 1 limits of q-integers, GL_n(F_q) order, and q-binomial coefficients

Source: https://mathoverflow.net/q/407448 (question asking whether the `𝔽₁` analogy between
number rings and curves over `𝔽_q` leads to concrete testable predictions).

Formalized faithfully (the core algebraic and analytic `q → 1` degeneration identities behind
the `𝔽₁` philosophy, where `ℙ^{n-1}(𝔽_q) → {1..n}`, `GL_n(𝔽_q) / (𝔽_qˣ)^n → S_n`, and
`Gr(k, n)(𝔽_q) → k`-subsets of `{1..n}`):
1. `q`-integer `qInt n = ∑_{i < n} X^i : Polynomial ℤ` satisfies `(X - 1) * qInt n = X^n - 1`
   and `(qInt n).eval 1 = n`, and analytically `(q^n - 1) / (q - 1) → n` as `q → 1` (`q ≠ 1`).
2. `q`-factorial `qFact n = ∏_{k < n} qInt (k + 1)` satisfies `(qFact n).eval 1 = n!`, and the
   normalized `GL_n(𝔽_q)` order polynomial `glOrderNorm n = X^(n*(n-1)/2) * qFact n` satisfies
   `glOrderNorm n` at `q = 1` equals `n! = |S_n|` (the Weyl group order), with analytic limit
   `q^(n*(n-1)/2) * ∏_{k < n} ((q^(k+1) - 1) / (q - 1)) → n!` as `q → 1` (`q ≠ 1`).
3. Gaussian `q`-binomial polynomial `qBinom n k : Polynomial ℤ` (defined by `q`-Pascal
   recurrence `qBinom (n+1) (k+1) = qBinom n k + X^(k+1) * qBinom n (k+1)`) satisfies:
   - `(qBinom n k).eval 1 = Nat.choose n k`,
   - `q`-factorial identity `qBinom n k * qFact k * qFact (n - k) = qFact n` for `k ≤ n`,
   - symmetry `qBinom n (n - k) = qBinom n k` for `k ≤ n`.

Not formalized: speculative `𝔽₁`-schemes or zeta-function conjectures (explicitly left open by
the question).

Credit: @yhay81
-/

namespace OMA.S_mo_407448

open Polynomial Filter Topology

/-- The `q`-integer polynomial `[n]_q = 1 + q + ... + q^{n-1}`. -/
noncomputable def qInt (n : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range n, X ^ i

/-- The `q`-factorial polynomial `[n]_q! = ∏_{k=1}^n [k]_q`. -/
noncomputable def qFact (n : ℕ) : Polynomial ℤ :=
  ∏ k ∈ Finset.range n, qInt (k + 1)

/-- Normalized order polynomial `|GL_n(𝔽_q)| / (q - 1)^n = q^{n(n-1)/2} [n]_q!`. -/
noncomputable def glOrderNorm (n : ℕ) : Polynomial ℤ :=
  X ^ (n * (n - 1) / 2) * qFact n

/-- Gaussian `q`-binomial coefficient `[n choose k]_q` via the `q`-Pascal recurrence. -/
noncomputable def qBinom : ℕ → ℕ → Polynomial ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qBinom n k + X ^ (k + 1) * qBinom n (k + 1)

theorem main :
    (∀ n : ℕ, (X - 1) * qInt n = X ^ n - 1) ∧
    (∀ n : ℕ, (qInt n).eval 1 = (n : ℤ)) ∧
    (∀ n : ℕ, Tendsto (fun q : ℝ => (q ^ n - 1) / (q - 1)) (𝓝[≠] 1) (𝓝 (n : ℝ))) ∧
    (∀ n : ℕ, (qFact n).eval 1 = (n.factorial : ℤ)) ∧
    (∀ n : ℕ, (glOrderNorm n).eval 1 = (n.factorial : ℤ)) ∧
    (∀ n : ℕ, Tendsto
      (fun q : ℝ => q ^ (n * (n - 1) / 2) * ∏ k ∈ Finset.range n, (q ^ (k + 1) - 1) / (q - 1))
      (𝓝[≠] 1) (𝓝 (n.factorial : ℝ))) ∧
    (∀ n k : ℕ, (qBinom n k).eval 1 = (Nat.choose n k : ℤ)) ∧
    (∀ n k : ℕ, k ≤ n → qBinom n k * qFact k * qFact (n - k) = qFact n) ∧
    (∀ n k : ℕ, k ≤ n → qBinom n (n - k) = qBinom n k) := by sorry

end OMA.S_mo_407448
