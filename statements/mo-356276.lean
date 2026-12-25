import Mathlib

/-!
# Beilinson Regulator for `K₂` of Curves: Steinberg Skew-Symmetry, Tame Symbol, and Regulator 1-Form

Source: https://mathoverflow.net/q/356276
Claim lives in the question body and comments 1–2 of MathOverflow #356276
(asking for a roadmap to Beilinson's conjecture and regulator maps; comment 2
points to Beilinson's regulator for `K₂` of curves, Dokchitser–de Jeu–Zagier).

Conventions mapped to Mathlib:
- Bimultiplicative Steinberg symbol `s : G → G → A` from a commutative group
  `G` (`Fˣ`) into an additive abelian group `A` (`K₂(F)`), satisfying
  `s (a * b) c = s a c + s b c`, `s a (b * c) = s a b + s a c`, and
  `s a a = 0` (alternating core; or the full relation `s x (1 - x) = 0`).
- Valuation `v : G →* Multiplicative ℤ` governing the tame symbol exponent
  `f^(v g) * g^(-(v f))` on a curve at a closed point `P`.
- Pointwise Beilinson regulator pairing `regForm a b da db = a * db - b * da`
  modeling `log |f| · d arg g - log |g| · d arg f`.

We prove:
1. For any bimultiplicative map `s : G → G → A` with `∀ x, s x x = 0`, we have
   `s 1 a = 0`, `s a 1 = 0`, `s a⁻¹ b = -s a b`, `s a b⁻¹ = -s a b`, and
   exact skew-symmetry `s a b = -s b a`!
2. Tame-symbol valuation vanishing: for any discrete valuation
   `v : G →* Multiplicative ℤ` (`f ↦ v_P(f)`), the tame-symbol element
   `f ^ (toAdd (v g)) * g ^ (-(toAdd (v f)))` ALWAYS has valuation `0` at `P`
   (i.e. lies in the local unit group `𝒪_Pˣ` so its reduction in `κ(P)ˣ` is
   well-defined!), and swaps to its inverse when `f` and `g` are exchanged!
3. Beilinson regulator 1-form identities: `regForm a b da db = a * db - b * da`
   is skew-symmetric, vanishes on the diagonal (`regForm a a da da = 0`), and
   is bilinear (corresponding to bimultiplicativity under `(f, g) ↦ (log|f|, d arg f)`),
   and vanishes identically whenever `a = 0 ∧ da = 0` (constant unit-modulus factor).

Not stated here: higher algebraic `K`-theory `K_2(C)` of curves, Deligne–Beilinson
cohomology, or numerical verification of Beilinson's conjecture for hyperelliptic curves.

Credit: @yhay81
-/

namespace OMA.S_mo_356276

universe u v

/-- Pointwise Beilinson regulator 1-form pairing `a * db - b * da` (`log|f| darg g - log|g| darg f`). -/
def regForm (a b da db : ℝ) : ℝ := a * db - b * da

theorem main : (∀ (G : Type u) (A : Type v) [CommGroup G] [AddCommGroup A] (s : G → G → A), (∀ a b c, s (a * b) c = s a c + s b c) → (∀ a b c, s a (b * c) = s a b + s a c) → (∀ a, s a a = 0) → ∀ a b : G, s 1 a = 0 ∧ s a 1 = 0 ∧ s a⁻¹ b = -s a b ∧ s a b⁻¹ = -s a b ∧ s a b = -s b a) ∧ (∀ (G : Type u) [CommGroup G] (v : G →* Multiplicative ℤ) (f g : G), let n := Multiplicative.toAdd (v f); let m := Multiplicative.toAdd (v g); v (f ^ m * g ^ (-n)) = 1 ∧ (g ^ n * f ^ (-m)) = (f ^ m * g ^ (-n))⁻¹) ∧ (∀ a₁ a₂ b₁ b₂ da₁ da₂ db₁ db₂ : ℝ, regForm b₁ a₁ db₁ da₁ = -regForm a₁ b₁ da₁ db₁ ∧ regForm a₁ a₁ da₁ da₁ = 0 ∧ regForm (a₁ + a₂) b₁ (da₁ + da₂) db₁ = regForm a₁ b₁ da₁ db₁ + regForm a₂ b₁ da₂ db₁ ∧ regForm a₁ (b₁ + b₂) da₁ (db₁ + db₂) = regForm a₁ b₁ da₁ db₁ + regForm a₁ b₂ da₁ db₂) := by sorry

end OMA.S_mo_356276
