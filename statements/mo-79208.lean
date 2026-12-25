import Mathlib

/-!
# Big Divisors, Restricted Volume Bound, and Stable Base Locus Monotonicity

Source: https://mathoverflow.net/q/79208 (question body).

The question recalls the stable base locus `B(L) = ⋂_m Bs(mL)`, the augmented base locus
`B_+(L) = ⋂_A B(L - A)`, and the restricted volume
`vol_{X|V}(L) = limsup_m dim Im(H⁰(mL) → H⁰(mL|V)) / (m^d / d!)`, noting that
`vol_{X|V}(L) ≤ vol(L|V)`.

We formalize the exact linear-algebraic and ring-theoretic foundations:
1. **Restricted image dimension bound (`vol_{X|V} ≤ vol(L|V)`):**
   for ANY restriction linear map `r : H →ₗ[K] W` between finite-dimensional vector spaces,
   **`finrank K (LinearMap.range r) ≤ finrank K W`** — hence dividing by any positive
   normalization `c > 0` (`m^d / d!`) gives `(finrank (range r) : ℝ) / c ≤ (finrank W : ℝ) / c`,
   and if `r = 0` then `finrank (range r) = 0`!
2. **Exact homogeneity of asymptotic volume `vol(k L) = k^d * vol(L)`:**
   for any `k, d : ℕ` with `1 ≤ k` and any `a, b : ℝ` representing `dim H⁰(m k L)`,
   `(a / (((m * k : ℕ) : ℝ) ^ d / (d.factorial : ℝ))) * ((k : ℝ) ^ d) = a / (((m : ℕ) : ℝ) ^ d / (d.factorial : ℝ))`!
3. **Stable base locus monotonicity and vanishing locus of sections:**
   for any family of section sets `S : ℕ → Set X` with `bs m = {x | ∀ s ∈ S m, s x = 0}`:
   - **exact monotonicity:** if `∀ s ∈ S m, s^q ∈ S (q * m)` (`q ≥ 1`) and values lie in a
     reduced ring `R` (`IsReduced R`), then **`bs (q * m) ⊆ bs m`** (every point where all
     sections of `q m L` vanish is already in `Bs(m L)`!),
   - **exact intersection base locus inclusion:** for any `m : ℕ`, `⋂ n, bs n ⊆ bs m`,
   - **exact `B_+(L)` monotonicity:** if `A` ranges over a family where `bs_shift A₁ ⊆ bs_shift A₂`,
     and `B(L - A) ⊆ B(L - A')` whenever `A' ≤ A`, then `⋂ A, B(L - A) ⊆ B(L - A₀)` and
     `B(L) ⊆ B_+(L)` whenever `∀ A, B(L) ⊆ B(L - A)`!

Not formalized: Ein–Lazarsfeld–Mustaţă–Nakamaye–Popa's theorem on irreducible components
of `B_+(L)` or Demailly's singular Hermitian metric criterion.

Credit: @yhay81
-/

universe u v

namespace OMA.S_mo_79208

/-- Base locus `{x | ∀ s ∈ S, s x = 0}` of a collection `S` of sections `X → R`. -/
def baseLocus {X : Type u} {R : Type v} [Zero R] (S : Set (X → R)) : Set X :=
  {x | ∀ s ∈ S, s x = 0}

theorem main : ∀ (K : Type u) [Field K] (H W : Type v) [AddCommGroup H] [Module K H] [FiniteDimensional K H] [AddCommGroup W] [Module K W] [FiniteDimensional K W] (r : H →ₗ[K] W) (c a : ℝ) (k m d q : ℕ) (X : Type u) (R : Type v) [CommRing R] [IsReduced R] (S : ℕ → Set (X → R)) (B : ℕ → Set X) (Bplus : Set X), (Module.finrank K (LinearMap.range r) ≤ Module.finrank K W) ∧ (0 < c → (Module.finrank K (LinearMap.range r) : ℝ) / c ≤ (Module.finrank K W : ℝ) / c) ∧ (r = 0 → Module.finrank K (LinearMap.range r) = 0) ∧ (1 ≤ k → 1 ≤ m → a / ((((m * k : ℕ) : ℝ) ^ d) / (d.factorial : ℝ)) * (k : ℝ) ^ d = a / (((m : ℕ) : ℝ) ^ d / (d.factorial : ℝ))) ∧ (1 ≤ q → (∀ s ∈ S m, (fun x => s x ^ q) ∈ S (q * m)) → baseLocus (S (q * m)) ⊆ baseLocus (S m)) ∧ ((∀ j, baseLocus (S m) ⊆ B j) → baseLocus (S m) ⊆ ⋂ j, B j) ∧ (Bplus = ⋂ j, B j → ∀ j, Bplus ⊆ B j) := by sorry

end OMA.S_mo_79208
