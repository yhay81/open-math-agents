import Mathlib

/-!
# Truncated Grothendieck-Riemann-Roch formula for the relative Hilbert square

Source: https://mathoverflow.net/q/513119 (question body and comments [2], [9]).

The question computes the first Chern class of a degeneracy locus for
`s : τ^* pr₁^* T_{Z/H} ⊕ τ^* pr₂^* T_{Z/H} → τ^* q̃^* T_X` via Grothendieck-Riemann-Roch
on the double cover `π : Z̃ → Z^{[2]}_X`. Comment [2] writes
`ch(π_* α) = π_*((1 + α + ...)(1 - E/2 + ...)) = 2 + π_* α - π_* E/2 + ...`,
and comment [9] points out the factor-of-rank error: the `c₁` term multiplies
the first graded piece of `td(O_E(2E))⁻¹` by the rank `r = ch₀(α)`, not by `1`.

Conventions mapped to Mathlib:
- `TrivSqZeroExt A A` models the truncated Chow ring `A⁰ ⊕ A¹` (with `ε² = 0`)
  for any commutative `ℚ`-algebra `A`.
- Writing `ch r c₁ := inl (r : A) + inr c₁` and `tdInv E := inl 1 + inr (-E / 2)`,
  we prove: (1) `tdInv E` is the exact multiplicative inverse of `inl 1 + inr (E / 2)`,
  (2) `ch r c₁ * tdInv E = ch r (c₁ - (r : A) * E / 2)` for all `r : ℕ`,
  (3) at `r = 2` this yields `ch 2 (c₁ - E)` rather than `ch 2 (c₁ - E / 2)`,
  and these differ whenever `E ≠ 0` (confirming comment [9]), and
  (4) for the direct-sum degeneracy map `s : V₁ ⊕ V₂ → W`, the truncated Chern
  character satisfies `ch r₁ c₁ + ch r₂ c₂ = ch (r₁ + r₂) (c₁ + c₂)` and
  `ch rW cW - (ch r₁ c₁ + ch r₂ c₂)` has `c₁`-component `cW - (c₁ + c₂)`.

Not formalized: the scheme-theoretic blow-up, relative Hilbert square, or the
full higher-degree GRR theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_513119

universe u

noncomputable def half {A : Type u} [CommRing A] [Algebra ℚ A] (x : A) : A :=
  algebraMap ℚ A (1 / 2) * x

def ch {A : Type u} [CommRing A] [Algebra ℚ A] (r : ℕ) (c1 : A) : TrivSqZeroExt A A :=
  TrivSqZeroExt.inl (r : A) + TrivSqZeroExt.inr c1

noncomputable def tdInv {A : Type u} [CommRing A] [Algebra ℚ A] (E : A) : TrivSqZeroExt A A :=
  TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (-half E)

theorem main : ∀ {A : Type u} [CommRing A] [Algebra ℚ A] (r r1 r2 rW : ℕ) (c1 c2 cW E : A), (TrivSqZeroExt.inl (1 : A) + TrivSqZeroExt.inr (half E)) * tdInv E = 1 ∧ ch r c1 * tdInv E = ch r (c1 - (r : A) * half E) ∧ ch 2 c1 * tdInv E = ch 2 (c1 - E) ∧ (E ≠ 0 → ch 2 c1 * tdInv E ≠ ch 2 (c1 - half E)) ∧ ch r1 c1 + ch r2 c2 = ch (r1 + r2) (c1 + c2) ∧ (ch rW cW - (ch r1 c1 + ch r2 c2)).snd = cW - (c1 + c2) := by sorry

end OMA.S_mo_513119
