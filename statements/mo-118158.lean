import Mathlib

/-!
# Localization away from S preserves prime ideals disjoint from S and their residue fields

Source: https://mathoverflow.net/q/118158 (question body).

The question notes that a Galois representation arising from a variety `X`
over a number field `K` is unramified outside a finite set of primes `S` if
`X` extends to a smooth model over `O_K[1/S]`, and asks about analogous
notions of unramifiedness for de Rham cohomology and motives.

Conventions mapped to Mathlib:
- `R : Type u` with `[CommRing R]` models `O_K`, `S : Submonoid R` models the
  multiplicative set inverted in `O_K[1/S]`, and `p : Ideal R` with
  `p.IsMaximal` and `Disjoint (S : Set R) (p : Set R)` models a prime outside `S`.
- Setting `pS := p.map (algebraMap R (Localization S))`, we prove:
  (1) every `s ∈ S` maps to a unit in the residue field `R ⧸ p`,
  (2) `pS` contracts back to `p`: `pS.comap (algebraMap R (Localization S)) = p`,
  (3) `pS ≠ ⊤` (in fact `pS.IsMaximal`), and
  (4) the induced ring map `R ⧸ p →+* Localization S ⧸ pS` is bijective
      (yielding a ring isomorphism `R ⧸ p ≃+* Localization S ⧸ pS`).

Not formalized: smooth models over `O_K[1/S]`, étale/de Rham realizations, or
relative motives.

Credit: @yhay81
-/

namespace OMA.S_mo_118158

universe u

theorem main : ∀ {R : Type u} [CommRing R] (S : Submonoid R) (p : Ideal R), p.IsMaximal → Disjoint (S : Set R) (p : Set R) → let pS : Ideal (Localization S) := p.map (algebraMap R (Localization S)); (∀ s ∈ S, IsUnit (Ideal.Quotient.mk p s)) ∧ pS.comap (algebraMap R (Localization S)) = p ∧ pS ≠ ⊤ ∧ (∃ e : (R ⧸ p) ≃+* (Localization S ⧸ pS), ∀ r : R, e (Ideal.Quotient.mk p r) = Ideal.Quotient.mk pS (algebraMap R (Localization S) r)) := by sorry

end OMA.S_mo_118158
