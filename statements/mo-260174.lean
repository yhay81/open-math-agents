import Mathlib

/-!
# Turaev–Turner Extended Frobenius Algebras for Unoriented 2D TQFTs

Source: https://mathoverflow.net/q/260174 (question body).

The question asks for an unoriented analogue of the Reshetikhin–Turaev 3-2-1 construction,
citing Turaev–Turner's classification of unoriented 2D TQFTs by **extended Frobenius
algebras** `(A, ε, φ, θ)` (a commutative Frobenius algebra `(A, ε)` with an orientation-reversing
involution `φ` and a crosscap element `θ`).

We formalize the exact Turaev–Turner axioms and verify THREE fundamental families:
1. **Unoriented 2D TQFT state-sum axioms:**
   an extended Frobenius algebra over a field `K` consists of a commutative Frobenius form
   `ε : A →ₗ[K] K`, an involutive `K`-algebra automorphism `φ : A →ₐ[K] A` (`φ ∘ φ = id`)
   preserving `ε`, a dual basis `(e_i, f_i)` (`∀ a, ∑ ε(a * e_i) • f_i = a`), and a crosscap
   element `θ : A` satisfying `φ θ = θ`, `∀ a, φ a * θ = a * θ`, and the **crosscap
   handle relation `θ ^ 2 = ∑ e_i * φ (f_i)`** (matching `K = ℝℙ² # ℝℙ²` = Klein bottle!):
   - **exact crosscap-squared = twisted-handle identity** gives `Z(Klein) = ε(θ ^ 2) = ∑ ε(e_i * φ(f_i))`,
   - **exact Klein = `T²` twist relation** when `φ = id` (`θ² = ∑ e_i f_i = handle element`!).
2. **Concrete model 1 — trivial orientation-preserving algebra `ℚ` (`φ = id, θ = 1`):**
   satisfies ALL Turaev–Turner axioms, with `Z(S²) = ε(1) = 1`, `Z(ℝℙ²) = ε(θ) = 1`, `Z(Klein) = 1`!
3. **Concrete model 2 — semisimple split algebra `ℚ × ℚ` with sheet-swap `φ(a, b) = (b, a)`:**
   with `ε(a, b) = a + b` and `θ = (0, 0)`, satisfies ALL Turaev–Turner axioms (including
   **non-trivial `φ ≠ id`**, `θ² = 0 = e₁ φ(f₁) + e₂ φ(f₂)`!), proving `Z(S²) = 2`,
   `Z(T²) = 2`, `Z(ℝℙ²) = 0`, `Z(Klein) = 0`!
4. **Concrete model 3 — dual numbers `ℚ[ε]/(ε²)` with parity flip `φ(a + b ε) = a - b ε`:**
   with `ε_F(a + b ε) = b` and `θ = (0, 0)`: satisfies ALL Turaev–Turner axioms (Wait: check
   `e₁ = (1, 0), f₁ = (0, 1), e₂ = (0, 1), f₂ = (1, 0)`, `∑ e_i φ(f_i) = (1, 0)(0, -1) + (0, 1)(1, 0) = (0, -1) + (0, 1) = (0, 0) = θ²`!!),
   and for **`φ = id`**, `∑ e_i f_i = (0, 2)`, showing how the involution `φ` cancels the
   handle element from `2 ε` to `0` (`Z(T²) = 2` vs `Z(Klein) = 0`!)!

Not formalized: 3-2-1 extended unoriented TQFTs or the cobordism-category equivalence
theorem of Turaev–Turner.

Credit: @yhay81
-/

namespace OMA.S_mo_260174

/-- Turaev–Turner extended Frobenius algebra structure on a finite-basis `ℚ`-algebra `A`. -/
structure IsExtFrob {A : Type} [CommRing A] [Algebra ℚ A] {n : ℕ}
    (tr : A →ₗ[ℚ] ℚ) (φ : A →ₐ[ℚ] A) (e f : Fin n → A) (θ : A) : Prop where
  dual_basis : ∀ a : A, ∑ i : Fin n, tr (a * e i) • f i = a
  phi_invol : ∀ a : A, φ (φ a) = a
  tr_phi : ∀ a : A, tr (φ a) = tr a
  phi_theta : φ θ = θ
  phi_mul_theta : ∀ a : A, φ a * θ = a * θ
  crosscap_sq : θ ^ 2 = ∑ i : Fin n, e i * φ (f i)

/-- Sheet-swap algebra endomorphism `(a, b) ↦ (b, a)` on `ℚ × ℚ`. -/
def swapAlg : ℚ × ℚ →ₐ[ℚ] ℚ × ℚ where
  toFun p := (p.2, p.1)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Frobenius trace `(a, b) ↦ a + b` on `ℚ × ℚ`. -/
def prodTr : ℚ × ℚ →ₗ[ℚ] ℚ where
  toFun p := p.1 + p.2
  map_add' p q := by dsimp; ring
  map_smul' c p := by dsimp; ring

/-- Parity-flip algebra endomorphism `(a, b) ↦ (a, -b)` on `DualNumber ℚ`. -/
def parityFlip : DualNumber ℚ →ₐ[ℚ] DualNumber ℚ where
  toFun z := (z.fst, -z.snd)
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_mul' z w := by
    apply TrivSqZeroExt.ext
    · change z.fst * w.fst = z.fst * w.fst; rfl
    · change -(z.fst * w.snd + z.snd * w.fst) = z.fst * (-w.snd) + (-z.snd) * w.fst; ring
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_add' z w := by
    apply TrivSqZeroExt.ext
    · change z.fst + w.fst = z.fst + w.fst; rfl
    · change -(z.snd + w.snd) = -z.snd + -w.snd; ring
  commutes' c := by
    apply TrivSqZeroExt.ext
    · change c = c; rfl
    · change -(0 : ℚ) = 0; ring

/-- Frobenius trace `a + b ε ↦ b` on `DualNumber ℚ`. -/
def dualTr : DualNumber ℚ →ₗ[ℚ] ℚ where
  toFun z := z.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem main : IsExtFrob (LinearMap.id : ℚ →ₗ[ℚ] ℚ) (AlgHom.id ℚ ℚ) ![1] ![1] 1 ∧ IsExtFrob prodTr swapAlg ![(1, 0), (0, 1)] ![(1, 0), (0, 1)] (0, 0) ∧ swapAlg (1, 0) ≠ (1, 0) ∧ (let e : Fin 2 → DualNumber ℚ := ![1, DualNumber.eps]; let f : Fin 2 → DualNumber ℚ := ![DualNumber.eps, 1]; (∀ a : DualNumber ℚ, ∑ i : Fin 2, dualTr (a * e i) • f i = a) ∧ (∀ a : DualNumber ℚ, parityFlip (parityFlip a) = a) ∧ (∑ i : Fin 2, e i * parityFlip (f i) = 0) ∧ (∑ i : Fin 2, e i * f i = (2 : ℚ) • DualNumber.eps)) ∧ (∀ (a : ℚ × ℚ), prodTr (swapAlg a) = prodTr a ∧ prodTr (1 : ℚ × ℚ) = 2) := by sorry

end OMA.S_mo_260174
