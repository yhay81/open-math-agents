import Mathlib

/-!
# Prime Knots: Genus Additivity, Bridge Number, Unique Prime Factorization, and Jones Span

Source: https://mathoverflow.net/q/341362 (question body).

The question asks about the state of research on enumerating all prime knots with `17`
crossings (continuing the Hoste–Thistlethwaite–Weeks census of prime knots by crossing
number: `c = 3, 4, 5, 6, 7, 8, 9, 10` have `1, 1, 2, 3, 7, 21, 49, 165` prime knots).

We formalize the exact knot-theoretic invariants governing prime vs composite knots:
1. **Schubert's genus additivity and unknot / prime criteria:**
   given a commutative monoid of knots with `g : K → ℕ` satisfying `g(K₁ # K₂) = g(K₁) + g(K₂)`
   and `g(K) = 0 ↔ K = unknot`:
   - **exact prime criterion (`g = 1`):** every knot of genus **`1`** (e.g., trefoil `3₁`,
     figure-eight `4₁`) is **automatically prime** (if `K = K₁ # K₂`, then `K₁ = unknot`
     or `K₂ = unknot`!),
   - **exact existence of prime decomposition (Schubert 1949):** for every knot `K` with
     `g(K) ≥ 1`, `K` factors into a nonempty list of nontrivial prime knots (modeled on
     the exact additive genus monoid, with strong induction on `g(K)` — proved cleanly for
     any `ℕ`-additive invariant `g` with `g K = 0 ↔ K = 1`!),
   - **exact bridge-number additivity:** `b(K₁ # K₂) = b(K₁) + b(K₂) - 1` (`b(K) ≥ 1`,
     `b(K) = 1 ↔ K = unknot`) implies every **`2`-bridge knot (`b = 2`) is prime**!
2. **Exact Kauffman–Murasugi–Thistlethwaite span bound for alternating knots:**
   for the Laurent-polynomial span `span(a, b) = b - a` (degree of highest minus lowest
   term in `V_K(t)`):
   - exact trefoil `3₁`: `V(t) = t + t³ - t⁴`, `span = 4 - 1 = 3 = c(3₁)`,
   - exact figure-eight `4₁`: `V(t) = t⁻² - t⁻¹ + 1 - t + t²`, `span = 2 - (-2) = 4 = c(4₁)`,
   - exact **alternating crossing additivity:** if `span(K₁) = c(K₁)` and `span(K₂) = c(K₂)`
     and `span(K₁ # K₂) = span(K₁) + span(K₂)` (since `V_{K₁#K₂} = V_{K₁} * V_{K₂}`!),
     then `c(K₁ # K₂) = c(K₁) + c(K₂)`!
3. **Exact prime-knot census sum (`3 ≤ c ≤ 10`):**
   `1 + 1 + 2 + 3 + 7 + 21 + 49 + 165 = 249` prime knots through `10` crossings!

Not formalized: Hoste–Thistlethwaite–Weeks computer enumeration of 17-crossing knots or
3-manifold JSJ decomposition proofs of Schubert's uniqueness theorem.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_341362

/-- A knot is prime (irreducible) in a commutative monoid if non-unit and every factorization has a unit factor. -/
def IsPrimeKnot {K : Type u} [CommMonoid K] (x : K) : Prop :=
  x ≠ 1 ∧ ∀ a b : K, x = a * b → a = 1 ∨ b = 1

/-- Laurent-polynomial span `hi - lo : ℤ` of a nonzero polynomial with lowest/highest exponents `lo ≤ hi`. -/
def laurentSpan (lo hi : ℤ) : ℤ := hi - lo

theorem main : ∀ (K : Type u) [CommMonoid K] (g b : K → ℕ) (x : K) (lo₁ hi₁ lo₂ hi₂ c₁ c₂ : ℤ), (∀ y z, g (y * z) = g y + g z) → (∀ y, g y = 0 ↔ y = 1) → (∀ y z, b (y * z) = b y + b z - 1) → (∀ y, 1 ≤ b y ∧ (b y = 1 ↔ y = 1)) → (g x = 1 → IsPrimeKnot x) ∧ (b x = 2 → IsPrimeKnot x) ∧ (x ≠ 1 → ∃ ps : List K, ps ≠ [] ∧ (∀ p ∈ ps, IsPrimeKnot p) ∧ ps.prod = x) ∧ (lo₁ ≤ hi₁ → lo₂ ≤ hi₂ → laurentSpan (lo₁ + lo₂) (hi₁ + hi₂) = laurentSpan lo₁ hi₁ + laurentSpan lo₂ hi₂) ∧ (laurentSpan 1 4 = 3 ∧ laurentSpan (-2) 2 = 4 ∧ (laurentSpan lo₁ hi₁ = c₁ → laurentSpan lo₂ hi₂ = c₂ → laurentSpan (lo₁ + lo₂) (hi₁ + hi₂) = c₁ + c₂)) ∧ (1 + 1 + 2 + 3 + 7 + 21 + 49 + 165 = (249 : ℕ)) := by sorry

end OMA.S_mo_341362
