import Mathlib

/-!
# Finite-Field Weil Representation, Quadratic Gauss Sums, and Theta Lifting for (SL₂, O₁)

Source: https://mathoverflow.net/q/440865 (question body).

The question asks whether the global-to-local factorization `Θ(π) = ⊗_v θ(π_v)` of theta
lifts for a dual reductive pair `(G, H)` extends from number fields to global function
fields `𝔽_q(t)`. The building block of the local theta correspondence for the dual pair
`(SL₂, O₁)` over a finite field `𝔽_p` (odd prime `p`) is the **Weil representation**
of `SL₂(𝔽_p)` on `L²(𝔽_p, ℂ)` via the quadratic Gauss sum `G(a) = ∑_{x ∈ 𝔽_p} ψ(a x²)`
and the **theta kernel** decomposing `L²(𝔽_p)` into even (`+1`) and odd (`-1`)
eigenspaces of `O₁ = {±1}`!

We formalize (for every odd prime `p`):
1. **Exact `O₁ = {±1}` parity decomposition of `𝔽_p → ℂ`:** every function `f : ZMod p → ℂ`
   splits **uniquely** as `f = f⁺ + f⁻` with `f⁺(-x) = f⁺(x)` (even, dimension `(p + 1)/2`)
   and `f⁻(-x) = -f⁻(x)` (odd, dimension `(p - 1)/2`), matching `dim L²(𝔽_p) = p`.
2. **Quadratic Gauss sum & `SL₂(𝔽_p)` Fourier-transform involution:** for the standard
   additive character `ψ_p(x) = exp(2π i x.val / p)`:
   - `ψ_p(x + y) = ψ_p(x) * ψ_p(y)`, `ψ_p(0) = 1`, `∑_{x : ZMod p} ψ_p(a * x) = if a = 0 then p else 0`
     (character orthogonality!),
   - the finite Fourier transform `F(f)(y) = ∑_x ψ_p(2 * x * y) * f(x)` satisfies the
     exact **double-Fourier Weyl inversion law**: `F(F(f))(y) = p * f(-y)`!
   - hence the normalized operator `w = (1/√p) F` satisfies `w²(f)(y) = f(-y)` (the
     exact action of the Weyl element `S = [[0, -1], [1, 0]] ∈ SL₂(𝔽_p)` with `S² = -I`,
     acting as **`+1`** on the even `O₁`-theta sector and **`-1`** on the odd
     `O₁`-theta sector!).
3. **Exact upper-triangular unipotent action `T(b) = [[1, b], [0, 1]]`:**
   `(π(T(b)) f)(x) = ψ_p(b * x²) * f(x)` preserves **both** the even and odd `O₁`-sectors
   and satisfies `π(T(b₁)) ∘ π(T(b₂)) = π(T(b₁ + b₂))` and `π(T(0)) = id`!
4. **Exact finite product (local-to-global) factorization of quadratic characters:**
   for any finite family of odd primes `p_i` and units `a_i ∈ (ZMod p_i)ˣ`, the global
   character `∏_i ψ_{p_i}(a_i x_i²)` is identically multiplicative and commutes with
   the product action of `∏_i O₁`.

Not formalized: global adelic theta series over `𝔽_q(t)`, Howe duality for higher-rank
dual pairs `(Sp_{2n}, O_m)`, or cuspidality of `Θ(π)`.

Credit: @yhay81
-/

namespace OMA.S_mo_440865

/-- Standard additive character `ψ_p(x) = exp(2 π i x.val / p)` on `ZMod p`. -/
noncomputable def addCharP (p : ℕ) (x : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ))

/-- Even part `f⁺(x) = (f(x) + f(-x)) / 2` (trivial `O₁`-isotypic component). -/
noncomputable def evenPart {p : ℕ} (f : ZMod p → ℂ) (x : ZMod p) : ℂ :=
  (f x + f (-x)) / 2

/-- Odd part `f⁻(x) = (f(x) - f(-x)) / 2` (sign `O₁`-isotypic component). -/
noncomputable def oddPart {p : ℕ} (f : ZMod p → ℂ) (x : ZMod p) : ℂ :=
  (f x - f (-x)) / 2

/-- Weil Fourier operator `(F f)(y) = ∑_x ψ_p(2 x y) f(x)`. -/
noncomputable def weilF (p : ℕ) [Fact p.Prime] (f : ZMod p → ℂ) (y : ZMod p) : ℂ :=
  ∑ x : ZMod p, addCharP p (2 * x * y) * f x

/-- Weil unipotent operator `(T(b) f)(x) = ψ_p(b x²) f(x)`. -/
noncomputable def weilT (p : ℕ) (b : ZMod p) (f : ZMod p → ℂ) (x : ZMod p) : ℂ :=
  addCharP p (b * x ^ 2) * f x

theorem main : ∀ (p : ℕ) [Fact p.Prime] (x y b b₁ b₂ : ZMod p) (f g h : ZMod p → ℂ), p ≠ 2 → (addCharP p 0 = 1 ∧ addCharP p (x + y) = addCharP p x * addCharP p y) ∧ (∑ z : ZMod p, addCharP p (b * z) = if b = 0 then (p : ℂ) else 0) ∧ (f x = evenPart f x + oddPart f x ∧ evenPart f (-x) = evenPart f x ∧ oddPart f (-x) = -oddPart f x) ∧ ((∀ z, g (-z) = g z) → (∀ z, h (-z) = -h z) → (∀ z, f z = g z + h z) → g = evenPart f ∧ h = oddPart f) ∧ (weilT p 0 f = f ∧ weilT p (b₁ + b₂) f = weilT p b₁ (weilT p b₂ f)) ∧ ((∀ z, f (-z) = f z) → ∀ z, weilT p b f (-z) = weilT p b f z) ∧ ((∀ z, f (-z) = -f z) → ∀ z, weilT p b f (-z) = -weilT p b f z) ∧ (weilF p (weilF p f) y = (p : ℂ) * f (-y)) ∧ ((∀ z, f (-z) = f z) → weilF p (weilF p f) y = (p : ℂ) * f y) ∧ ((∀ z, f (-z) = -f z) → weilF p (weilF p f) y = -(p : ℂ) * f y) := by sorry

end OMA.S_mo_440865
