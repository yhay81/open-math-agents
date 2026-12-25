import Mathlib

/-!
# Homological Tor Spectral Sequence Collapse and `Tor_1^ℤ(M, ℤ/nℤ) ≃ M[n]` (MO 508687)

Source: https://mathoverflow.net/q/508687
Claims live in Question body:
- Question examines Lurie's construction of the Tor spectral sequence
  `E²_{p, q} = Tor_p^{π_q R}(π_q M, π_q N) ⇒ π_{p+q}(M ⊗_R N)` using an `S`-free hypercovering
  and the normalized chain complex of `Tor_0(π_q M, π_q P_•)`.

Conventions mapped to Mathlib:
- **Homological spectral sequence collapse onto `p = 0`** (field/flat case): given a homological
  spectral sequence `(E, d)` over a commutative ring `R : Type u` with
  `d r p q p' q' : E r p q →ₗ[R] E r p' q'` (`p' = p - r`, `q' = q + r - 1`) and page isomorphisms
  `E (r + 1) p q ≃ₗ[R] ker d_out ⧸ (range d_in).comap (ker d_out).subtype` for `r ≥ 2`, if `E 2`
  is concentrated in column `p = 0` (`∀ p q, p ≠ 0 → Subsingleton (E 2 p q)` — corresponding to
  vanishing of higher `Tor_p` for `p ≥ 1`), then for every `r ≥ 2`:
  1. `E r p q` remains subsingleton for all `p ≠ 0`,
  2. every differential `d r` vanishes identically, and
  3. `E r 0 q ≃ₗ[R] E 2 0 q` (edge isomorphism onto `Tor_0`).
- **Two-term free resolution computation of `Tor_1` and `Tor_0`**: for any commutative ring
  `R : Type u`, non-zerodivisor `n : R`, and `R`-module `M : Type v`, tensoring the free
  resolution `0 → R —×n→ R → R/(n) → 0` with `M` yields `M —×n→ M` whose:
  1. kernel (`Tor_1^R(M, R/(n))`) is the `n`-torsion submodule `{m : M // n • m = 0}`,
  2. cokernel (`Tor_0^R(M, R/(n))`) is `M ⧸ Submodule.span R {n • m | m : M}`, which is linearly
     equivalent to `M ⊗[R] (R ⧸ Ideal.span {n})`!
  3. Specializing to `R = ℤ` and `n : ℕ` (`1 ≤ n`): for `M = ℤ`, `Tor_1 = 0` and `Tor_0 ≃+ ZMod n`;
     for `M = ZMod n`, `Tor_1 ≃+ ZMod n` and `Tor_0 ≃+ ZMod n`.

What is not stated: `𝔼_∞`-ring spectra, `S`-free hypercoverings in `Mod_R`, the `∞`-categorical
Dold–Kan correspondence, or convergence of the spectral sequence to `π_{p+q}(M ⊗_R N)`.

Credit: @yhay81
-/

universe u v

namespace OMA.S_mo_508687

/-- The multiplication-by-`n` endomorphism of an `R`-module `M`. -/
def mulBy {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] (n : R) :
    M →ₗ[R] M :=
  n • LinearMap.id

/-- Collapse of a homological Tor spectral sequence concentrated in column `p = 0`, identification
of `Tor_0^R(M, R/(n))` with `M ⧸ range (mulBy n)` and `Tor_1^R(M, R/(n))` with `ker (mulBy n)`,
and concrete `ℤ` computations for `M = ℤ` and `M = ZMod n`. -/
theorem main : (∀ (R : Type u) [CommRing R] (E : ℕ → ℤ → ℤ → Type v) [∀ r p q, AddCommGroup (E r p q)] [∀ r p q, Module R (E r p q)] (d : ∀ (r : ℕ) (p q p' q' : ℤ), p' = p - (r : ℤ) → q' = q + (r : ℤ) - 1 → E r p q →ₗ[R] E r p' q'), (∀ (r : ℕ) (p q : ℤ), 2 ≤ r → Nonempty (E (r + 1) p q ≃ₗ[R] ((LinearMap.ker (d r p q (p - (r : ℤ)) (q + (r : ℤ) - 1) rfl rfl)) ⧸ ((LinearMap.range (d r (p + (r : ℤ)) (q - (r : ℤ) + 1) p q (by omega) (by omega))).comap (LinearMap.ker (d r p q (p - (r : ℤ)) (q + (r : ℤ) - 1) rfl rfl)).subtype)))) → (∀ p q, p ≠ 0 → Subsingleton (E 2 p q)) → (∀ r p q, 2 ≤ r → p ≠ 0 → Subsingleton (E r p q)) ∧ (∀ (r : ℕ) p q p' q' (hp : p' = p - (r : ℤ)) (hq : q' = q + (r : ℤ) - 1), 2 ≤ r → d r p q p' q' hp hq = 0) ∧ (∀ r q, 2 ≤ r → Nonempty (E r 0 q ≃ₗ[R] E 2 0 q))) ∧ (∀ (R : Type u) [CommRing R] (n : R) (M : Type v) [AddCommGroup M] [Module R M], Nonempty ((M ⧸ LinearMap.range (mulBy (M := M) n)) ≃ₗ[R] TensorProduct R M (R ⧸ Ideal.span {n})) ∧ (∀ m : M, m ∈ LinearMap.ker (mulBy (M := M) n) ↔ n • m = 0)) ∧ (∀ n : ℕ, 1 ≤ n → Subsingleton (LinearMap.ker (mulBy (R := ℤ) (M := ℤ) (n : ℤ))) ∧ Nonempty ((ℤ ⧸ LinearMap.range (mulBy (R := ℤ) (M := ℤ) (n : ℤ))) ≃+ ZMod n) ∧ Nonempty ((LinearMap.ker (mulBy (R := ℤ) (M := ZMod n) (n : ℤ))) ≃+ ZMod n) ∧ Nonempty ((ZMod n ⧸ LinearMap.range (mulBy (R := ℤ) (M := ZMod n) (n : ℤ))) ≃+ ZMod n)) := by sorry

end OMA.S_mo_508687
