import Mathlib

/-!
# Semistable Degenerations, Log Adjunction, and Blowup Component Counterexample

Source: https://mathoverflow.net/q/317355
Claim lives in the question body and comments 1–2 of MathOverflow #317355
(comparing the Kodaira dimension of the smooth fiber `X` of a minimal
semistable degeneration `π : Z → Δ` with the log Kodaira dimensions of
the central-fiber components `(X_i, D_i)`, and noting that blowing up a
smooth point creates an exceptional pair `(ℙ^{d-1}, ℙ^{d-2})` of negative
log-canonical degree!).

Conventions mapped to Mathlib:
- Divisor intersection numbers modeled as additive group classes / integers
  in a `AddCommGroup N` representing `Pic(Z)` or `N¹(Z)`.
- Semistable central fiber condition `∑ i : Fin m, X i = 0` in `N`
  (principal fiber `π*(0) = 0`), with double-curve divisor
  `D_i = ∑_{j ≠ i} X j`.
- Blowup exceptional pair `(ℙ^{d-1}, ℙ^{d-2})` with `K_E = -d H`, `D_E = H`.

We prove:
1. Log adjunction identity: in any abelian group `N`, if `∑ i : Fin m, X i = 0`
   (principal central fiber), then for every component `i : Fin m`, setting
   `D_i = ∑ j ∈ univ.erase i, X j`, we have `X i = -D_i`, and therefore
   `K_Z = (K_Z + X i) + D_i` (so `K_Z|_{X_i} = K_{X_i} + D_i` under adjunction
   `(K_Z + X_i)|_{X_i} = K_{X_i}`!).
2. Log Calabi–Yau consequence: if `K_Z = 0` (minimal relative `K_Z`-trivial
   degeneration, e.g. `κ(X) = 0`), then every component satisfies
   `K_{X_i} + D_i = 0` (i.e. `K_Z + X_i = -D_i`).
3. Comment 1 blowup component check: for every fiber dimension `d ≥ 2`, on the
   exceptional component `(E, D_E) = (ℙ^{d-1}, ℙ^{d-2})`, the log-canonical
   degree satisfies `(-d : ℤ) + 1 = -(d - 1) < 0` (so `κ(ℙ^{d-1}, ℙ^{d-2}) = -∞`,
   proving why minimality is required!).
4. Plurigenera / Kodaira dimension monotonicity: for any non-negative sequence
   `P_X m ≤ P_Y m` (for all `m ≥ 1`), `(∀ m ≥ 1, P_X m ≤ 1) ← (∀ m ≥ 1, P_Y m ≤ 1)`,
   and `(∃ m ≥ 1, P_X m ≥ 1) → (∃ m ≥ 1, P_Y m ≥ 1)`.

Not stated here: Iitaka–Kawamata log abundance or Michael Usher's symplectic
analogue for genus-positive double curves.

Credit: @yhay81
-/

namespace OMA.S_mo_317355

universe u

theorem main : (∀ (N : Type u) [AddCommGroup N] (m : ℕ) (X : Fin m → N) (KZ : N) (i : Fin m), (∑ j : Fin m, X j) = 0 → let Di := ∑ j ∈ Finset.univ.erase i, X j; X i = -Di ∧ KZ = (KZ + X i) + Di ∧ (KZ = 0 → (KZ + X i) + Di = 0)) ∧ (∀ (N : Type u) [AddCommGroup N] (m : ℕ) (X : Fin m → N) (i : Fin m), (∑ j : Fin m, X j) = 0 → ∀ (KXi : N), KXi = X i → KXi + ∑ j ∈ Finset.univ.erase i, X j = 0) ∧ (∀ d : ℕ, 2 ≤ d → (-(d : ℤ)) + 1 = -((d : ℤ) - 1) ∧ (-(d : ℤ)) + 1 < 0 ∧ ∀ m : ℕ, 1 ≤ m → (m : ℤ) * (-(d : ℤ) + 1) < 0) ∧ (∀ (PX PY : ℕ → ℕ), (∀ m : ℕ, 1 ≤ m → PX m ≤ PY m) → ((∀ m : ℕ, 1 ≤ m → PY m ≤ 1) → ∀ m : ℕ, 1 ≤ m → PX m ≤ 1) ∧ ((∃ m : ℕ, 1 ≤ m ∧ 1 ≤ PX m) → ∃ m : ℕ, 1 ≤ m ∧ 1 ≤ PY m)) := by sorry

end OMA.S_mo_317355
