import Mathlib

/-!
# Spec(ℤ) in Absolute Geometry (𝔽₁): Tits q → 1 Limits for ℙⁿ and GL_n, and Monoid Primes

Source: https://mathoverflow.net/q/84878 (question body and comments C1, C4).

The question asks about the obstacles to defining `Spec ℤ` in absolute geometry (over
the field with one element `𝔽₁`). Two fundamental anchor facts of `𝔽₁`-geometry
(Tits, Soulé, Deitmar, Borger, Deninger) are:
1. **Tits `q → 1` limits of Chevalley/projective counts:**
   - projective space `ℙⁿ(𝔽_q)` has `∑_{i=0}^n q^i = (q^{n+1} - 1) / (q - 1)` points,
     specializing at `q = 1` to **`|ℙⁿ(𝔽₁)| = n + 1`** (the `n + 1` coordinate vertices!),
   - general linear group `GL_n(𝔽_q)` has order `∏_{i=0}^{n-1} (q^n - q^i) =
     (q - 1)^n · ∏_{i=0}^{n-1} q^i · [n - i]_q`, whose normalized `q → 1` limit is
     **`n! = |S_n| = |W(A_{n-1})|`** (the Weyl group is `GL_n(𝔽₁)`!).
   - similarly `|SL_n(𝔽_q)| = |GL_n(𝔽_q)| / (q - 1)` has normalized limit `n!`, while
     the Grassmannian `Gr(k, n)(𝔽_q)` has `q`-binomial limit `Nat.choose n k` at `q = 1`.
2. **Prime spectrum of the multiplicative monoid `(ℕ, ·)` (`Spec(ℕ, ·)`):**
   in Deitmar's monoid-scheme model of `𝔽₁`-geometry, prime ideals of a commutative
   monoid `M` are proper subsets `P` with `M · P ⊆ P` and `a · b ∈ P → a ∈ P ∨ b ∈ P`.
   For `M = (ℕ, ·)` (the base monoid of `𝔸¹_{𝔽₁}` and the multiplicative skeleton of `ℤ`),
   every prime `p : ℕ` defines a prime monoid ideal `monoidPrime p = {n | p ∣ n}` (with
   `1 ∉ P`, `0 ∈ P`), distinct primes give distinct monoid ideals, and the minimal
   prime `{0}` corresponds to the generic point `Spec ℚ`!

Not formalized: Soulé/Deitmar/Borger/Connes–Consani definitions of `𝔽₁`-schemes,
Deninger's conjectural compactification of `Spec ℤ`, or global `L`-functions.

Credit: @yhay81
-/

namespace OMA.S_mo_84878

/-- Gaussian `q`-integer `[m]_q = ∑_{j=0}^{m-1} q^j`. -/
def qInt (q : ℤ) (m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range m, q ^ j

/-- Cardinality polynomial `|ℙⁿ(𝔽_q)| = [n + 1]_q`. -/
def projCount (q : ℤ) (n : ℕ) : ℤ :=
  qInt q (n + 1)

/-- Cardinality polynomial `|GL_n(𝔽_q)| = ∏_{i=0}^{n-1} (q^n - q^i)`. -/
def glCount (q : ℤ) (n : ℕ) : ℤ :=
  ∏ i ∈ Finset.range n, (q ^ n - q ^ i)

/-- Normalized Tits quotient `∏_{i=0}^{n-1} q^i · [n - i]_q` (`|GL_n(𝔽_q)| / (q - 1)^n`). -/
def glTitsQuot (q : ℤ) (n : ℕ) : ℤ :=
  ∏ i ∈ Finset.range n, q ^ i * qInt q (n - i)

/-- Prime monoid ideal `{n : ℕ | p ∣ n}` in Deitmar's `(ℕ, ·)`. -/
def monoidPrime (p : ℕ) : Set ℕ :=
  {n | p ∣ n}

theorem main : ∀ (n m a b p p' : ℕ) (q : ℤ), ((q - 1) * qInt q m = q ^ m - 1) ∧ (qInt 1 m = (m : ℤ)) ∧ (projCount 1 n = (n : ℤ) + 1) ∧ (glCount q n = (q - 1) ^ n * glTitsQuot q n) ∧ (glTitsQuot 1 n = (n.factorial : ℤ)) ∧ (glCount 2 2 = 6 ∧ glCount 2 3 = 168 ∧ glTitsQuot 1 3 = 6 ∧ glTitsQuot 1 4 = 24) ∧ (Nat.Prime p → 0 ∈ monoidPrime p ∧ 1 ∉ monoidPrime p ∧ (a ∈ monoidPrime p → a * b ∈ monoidPrime p) ∧ (a * b ∈ monoidPrime p → a ∈ monoidPrime p ∨ b ∈ monoidPrime p)) ∧ (Nat.Prime p → Nat.Prime p' → monoidPrime p = monoidPrime p' → p = p') ∧ (0 ∈ ({0} : Set ℕ) ∧ 1 ∉ ({0} : Set ℕ) ∧ (a * b ∈ ({0} : Set ℕ) → a ∈ ({0} : Set ℕ) ∨ b ∈ ({0} : Set ℕ))) := by sorry

end OMA.S_mo_84878
