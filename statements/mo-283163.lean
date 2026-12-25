import Mathlib

/-!
# Connectivity-Driven Equivalence of Infinite Coproduct and Product (MO 283163)

Source: https://mathoverflow.net/q/283163
Claims live in Comment C[5]:
- Comment C[5] constructs a family of finite suspension spectra `X_{nk}` (`n, k > 0`) with
  `BP_*(X_{nk}) = Σ^d BP_* / (v_0^{i_0}, ..., v_{n-1}^{i_{n-1}})` where `d ≥ n + k` and `i_t ≥ k`,
  sets `X = ⋁_{n,k} X_{nk}`, and asserts: *"The condition on `d` means that `X = ∏_{n,k} X_{nk}`"*
  (and similarly for `⋁_n X_{n1} = ∏_n X_{n1}`).

Conventions mapped to Mathlib:
- Given a commutative ring `R : Type u` and a double family of `ℕ`-graded `R`-modules
  `M : ℕ → ℕ → ℕ → Type v` (`[∀ n k t, AddCommGroup (M n k t)] [∀ n k t, Module R (M n k t)]`)
  satisfying the connectivity condition `∀ n k t, t < n + k → Subsingleton (M n k t)` (modeling
  `d ≥ n + k` in degree `t`):
  1. **Exact finiteness of active indices**: for every degree `t : ℕ`, the set
     `{p : ℕ × ℕ | p.1 + p.2 ≤ t}` is finite of exact cardinality `(t + 1) * (t + 2) / 2`
     (via `Finset.antidiagonal` / `∑ s ∈ range (t+1), (s+1)`).
  2. **Degreewise coproduct = product**: for every degree `t : ℕ`, the canonical `R`-linear
     comparison map `DirectSum.toPi : (⨁ p : ℕ × ℕ, M p.1 p.2 t) →ₗ[R] (∀ p : ℕ × ℕ, M p.1 p.2 t)`
     (given by `f ↦ fun p => f p`) is an **`R`-linear equivalence** (`Function.Bijective` and
     `Nonempty ((⨁ p : ℕ × ℕ, M p.1 p.2 t) ≃ₗ[R] (∀ p : ℕ × ℕ, M p.1 p.2 t))`).
  3. **Single-sequence version (`⋁_n X_{n1} = ∏_n X_{n1}`)**: for any `N : ℕ → ℕ → Type v` with
     `∀ n t, t < n → Subsingleton (N n t)`, the canonical map
     `(⨁ n : ℕ, N n t) →ₗ[R] (∀ n : ℕ, N n t)` is an `R`-linear equivalence in every degree `t`.
  4. **Necessity of the connectivity condition**: for the constant family `M n k t := ℤ` (with
     `d = 0`), the canonical map `(⨁ p : ℕ × ℕ, ℤ) → (∀ p : ℕ × ℕ, ℤ)` is NOT surjective
     (the constant-`1` element has infinite support).

What is not stated: existence of finite suspension spectra realizing `Σ^d BP_*/(v_0^{i_0}, ..., v_{n-1}^{i_{n-1}})`,
the Chromatic Convergence Theorem of Hopkins–Ravenel, or Barthel's chromatic completion criterion.

Credit: @yhay81
-/

universe u v

namespace OMA.S_mo_283163

/-- The finite triangular index set `{(n, k) ∈ ℕ × ℕ | n + k ≤ t}` of potentially nonzero
summands in degree `t`. -/
def activePairs (t : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (t + 1)).product (Finset.range (t + 1))).filter (fun p => p.1 + p.2 ≤ t)

/-- Canonical `R`-linear comparison map from the direct sum to the direct product. -/
noncomputable def dsToPi {R : Type u} [CommRing R] {ι : Type*} (F : ι → Type v)
    [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)] :
    (DirectSum ι F) →ₗ[R] (∀ i, F i) where
  toFun f i := f i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Exact triangular cardinality `|{(n,k) | n + k ≤ t}| = (t+1)(t+2)/2`, degreewise equivalence
`⨁_{n,k} M_{n,k,t} ≃ₗ ∏_{n,k} M_{n,k,t}` under connectivity `t < n + k → Subsingleton`, the
single-index version `⨁_n N_{n,t} ≃ₗ ∏_n N_{n,t}`, and non-surjectivity for constant `ℤ`. -/
theorem main : (∀ t : ℕ, (∀ p : ℕ × ℕ, p ∈ activePairs t ↔ p.1 + p.2 ≤ t) ∧ 2 * (activePairs t).card = (t + 1) * (t + 2)) ∧ (∀ (R : Type u) [CommRing R] (M : ℕ → ℕ → ℕ → Type v) [∀ n k t, AddCommGroup (M n k t)] [∀ n k t, Module R (M n k t)], (∀ n k t, t < n + k → Subsingleton (M n k t)) → ∀ t : ℕ, Function.Bijective (dsToPi (R := R) (fun p : ℕ × ℕ => M p.1 p.2 t)) ∧ Nonempty (DirectSum (ℕ × ℕ) (fun p : ℕ × ℕ => M p.1 p.2 t) ≃ₗ[R] (∀ p : ℕ × ℕ, M p.1 p.2 t))) ∧ (∀ (R : Type u) [CommRing R] (N : ℕ → ℕ → Type v) [∀ n t, AddCommGroup (N n t)] [∀ n t, Module R (N n t)], (∀ n t, t < n → Subsingleton (N n t)) → ∀ t : ℕ, Function.Bijective (dsToPi (R := R) (fun n : ℕ => N n t))) ∧ ¬ Function.Surjective (dsToPi (R := ℤ) (fun _ : ℕ × ℕ => ℤ)) := by sorry

end OMA.S_mo_283163