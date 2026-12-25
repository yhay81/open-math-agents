import Mathlib

/-!
# Spectral Eigenspace Projection and Smooth vs. Non-Smooth Skyscraper Modules (MO 491484)

Source: https://mathoverflow.net/q/491484
Claims live in Comments C[0]–C[4]:
- Comment C[0] notes that the spectral action of a length-one skyscraper sheaf `k_σ` supported at
  a point `σ` acts as projection onto the `σ`-eigensheaves.
- Comments C[2]–C[4] note that the two actions (from `QCoh` vs. `IndCoh_nilp`) agree at smooth
  points `σ` and differ at non-smooth points.

Conventions mapped to Mathlib:
- **Spectral projection by orthogonal idempotents**: over any commutative ring `R : Type u`, given
  a finite family of pairwise orthogonal idempotents `e : ι → R` (`e i * e i = e i`,
  `i ≠ j → e i * e j = 0`, `∑ i, e i = 1`) acting on an `R`-module `V : Type v`:
  1. Every vector `v : V` decomposes uniquely as `v = ∑ i, e i • v` with `e i • v` in the image
     submodule `range (e i • id)`.
  2. Each `e i` acts as the identity on its own eigenspace and as `0` on every other eigenspace
     (`i ≠ j`).
- **Smooth point (`K[x]`) vs. non-smooth fat point (`K[ε]/(ε²)`) skyscraper resolutions**:
  over any field `K : Type u`, compare the skyscraper module `K` (with variable acting as `0`):
  1. **Smooth point (`K[x]`)**: the map `mulX : Polynomial K →ₗ[Polynomial K] Polynomial K`
     (`f ↦ X * f`) is **injective** (`ker mulX = ⊥`), and its cokernel is `K[x] / (X) ≃ K` via
     `Polynomial.evalRingHom 0` (so `0 → K[x] —×X→ K[x] → K → 0` is a length-1 free resolution,
     and `K` is perfect).
  2. **Non-smooth point (`K[ε]/(ε²) = TrivSqZeroExt K K`)**: the multiplication-by-`ε` endomorphism
     `mulEps` satisfies `ker mulEps = range mulEps` (so the periodic free resolution
     `... —×ε→ R —×ε→ R —×ε→ R → K → 0` is exact in every positive degree and never terminates!),
     the quotient `R / (ε)` is isomorphic to `K` via `TrivSqZeroExt.fst`, and the short exact
     sequence `0 → (ε) → R → K → 0` does **not** split as `R`-modules (so `K` is not projective).

What is not stated: `QCoh(LocSys_{G^∨})`, `IndCoh_nilp`, `DMod(Bun_G)`, Ran spaces, or the de Rham
geometric Langlands equivalence.

Credit: @yhay81
-/

universe u v

namespace OMA.S_mo_491484

/-- Multiplication by `X` as a `Polynomial K`-linear endomorphism. -/
noncomputable def mulX (K : Type u) [Field K] : Polynomial K →ₗ[Polynomial K] Polynomial K :=
  (Polynomial.X : Polynomial K) • LinearMap.id

/-- Multiplication by `ε = inr 1` as a `TrivSqZeroExt K K`-linear endomorphism. -/
def mulEps (K : Type u) [Field K] :
    TrivSqZeroExt K K →ₗ[TrivSqZeroExt K K] TrivSqZeroExt K K :=
  (TrivSqZeroExt.inr (1 : K) : TrivSqZeroExt K K) • LinearMap.id

/-- Orthogonal idempotent spectral decomposition, exact length-1 free resolution of the skyscraper
`K` at the smooth point `0 ∈ 𝔸¹_K`, and exact infinite periodic resolution (plus non-splitting)
of the skyscraper `K` at the singular fat point `Spec K[ε]/(ε²)`. -/
theorem main : (∀ (R : Type u) [CommRing R] (ι : Type u) [Fintype ι] [DecidableEq ι] (e : ι → R), (∀ i, e i * e i = e i) → (∀ i j, i ≠ j → e i * e j = 0) → (∑ i : ι, e i = 1) → ∀ (V : Type v) [AddCommGroup V] [Module R V] (v : V), v = ∑ i : ι, e i • v ∧ (∀ i, e i • (e i • v) = e i • v) ∧ (∀ i j, i ≠ j → e i • (e j • v) = 0) ∧ (∀ w : ι → V, (∀ i, e i • w i = w i) → ∑ i, w i = v → ∀ i, w i = e i • v)) ∧ (∀ (K : Type u) [Field K], LinearMap.ker (mulX K) = ⊥ ∧ (∀ p : Polynomial K, Polynomial.eval 0 p = 0 ↔ p ∈ LinearMap.range (mulX K)) ∧ Function.Surjective (Polynomial.eval (0 : K) : Polynomial K → K)) ∧ (∀ (K : Type u) [Field K], LinearMap.ker (mulEps K) = LinearMap.range (mulEps K) ∧ (∀ p : TrivSqZeroExt K K, p.fst = 0 ↔ p ∈ LinearMap.range (mulEps K)) ∧ Function.Surjective (TrivSqZeroExt.fst : TrivSqZeroExt K K → K) ∧ ¬ ∃ s : K →+ TrivSqZeroExt K K, (∀ r : TrivSqZeroExt K K, ∀ c : K, s (r.fst * c) = r * s c) ∧ ∀ c : K, (s c).fst = c) := by sorry

end OMA.S_mo_491484
