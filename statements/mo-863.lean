import Mathlib

/-!
# Kato's Logarithmic Structures: Monoid Maps, Divisorial Log Structure, and Groupification

Source: https://mathoverflow.net/q/863 (question body and comments C1–C4).

The question asks about Kato's log motives and logarithmic geometry (founded on Kato's
definition of a log structure `α : M → O_X` inducing an isomorphism `α⁻¹(O_Xˣ) ≃ O_Xˣ`
and its characteristic monoid `M̄ = M / Mˣ`).

We formalize Kato's exact algebraic axioms and the canonical divisorial log structures:
1. **Kato log structures on any commutative monoid / ring `R`:**
   define `IsLogStruct α` for a multiplicative monoid hom `α : M →* R`:
   `∀ m : M, IsUnit (α m) → IsUnit m` together with bijectivity of `α` restricted to
   `α⁻¹(Rˣ) → Rˣ` (equivalently: `∀ m, IsUnit (α m) → IsUnit m`, `∀ m₁ m₂, IsUnit (α m₁) → α m₁ = α m₂ → m₁ = m₂`,
   and `∀ u : Rˣ, ∃ m : M, α m = u`).
   - **Trivial log structure:** the inclusion `Rˣ ↪ R` (`Units.coeHom R`) is a Kato log
     structure for ANY commutative monoid `R`!
   - **Identity / full log structure:** `MonoidHom.id R : R →* R` is a Kato log structure
     for ANY commutative monoid `R`!
   - **Associated log structure of a pre-log structure:** for ANY monoid `M` and hom
     `α : M →* R`, if `IsLogStruct α` then the units map `α` sends `Mˣ` **isomorphically**
     onto `Rˣ` (`Nonempty (Mˣ ≃* Rˣ)`)!
2. **Standard divisorial log structure on a polynomial ring `R[X]` (normal-crossing divisor `X = 0`!):**
   on `M = Multiplicative ℕ × R[X]ˣ`, define `divLog α (n, u) = X ^ n * u`:
   - over ANY integral domain `R` (`IsDomain R`), `divLog` is an **exact Kato log structure**
     on `R[X]` (`X^n * u` is a unit iff `n = 0`, because `natDegree (X^n * u) = n` while
     units in `R[X]` have degree `0`!),
   - **exact characteristic (ghost) monoid:** the quotient of `Multiplicative ℕ × R[X]ˣ`
     by its unit subgroup is canonically **`Multiplicative ℕ`** (`(n, u) ↦ n` has kernel
     precisely `Mˣ = {(0, u)}`!).
3. **Exact Grothendieck groupification of `ℕ`:** `AddMonoidHom.id` embeds `ℕ ↪ ℤ`
   injectively with universal property: every `AddMonoidHom ℕ A` into an `AddCommGroup A`
   extends **uniquely** to an `AddMonoidHom ℤ A`!

Not formalized: Kato's log étale / Kummer étale sites, log de Rham cohomology, or
Kato's log motives.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_863

/-- Kato's log-structure axiom: `α : M →* R` restricts to a bijection `α⁻¹(Rˣ) ≃ Rˣ`. -/
structure IsLogStruct {M R : Type u} [CommMonoid M] [CommMonoid R] (α : M →* R) : Prop where
  isUnit_of_map : ∀ m : M, IsUnit (α m) → IsUnit m
  inj_on_units : ∀ m₁ m₂ : M, IsUnit (α m₁) → α m₁ = α m₂ → m₁ = m₂
  surj_units : ∀ u : Rˣ, ∃ m : M, α m = u.val

/-- Divisorial pre-log structure `(n, u) ↦ X^n * u` on `R[X]` along the divisor `{X = 0}`. -/
noncomputable def divLog {R : Type u} [CommRing R] :
    (Multiplicative ℕ × (Polynomial R)ˣ) →* Polynomial R where
  toFun p := Polynomial.X ^ Multiplicative.toAdd p.1 * p.2.val
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, pow_add, Units.val_mul]
    ring

theorem main : ∀ (R : Type u) [CommRing R] [IsDomain R] (M : Type u) [CommMonoid M] (α : M →* R) (A : Type u) [AddCommGroup A] (φ : ℕ →+ A) (p : Multiplicative ℕ × (Polynomial R)ˣ), IsLogStruct (Units.coeHom R) ∧ IsLogStruct (MonoidHom.id R) ∧ (IsLogStruct α → Nonempty (Mˣ ≃* Rˣ)) ∧ IsLogStruct (divLog (R := R)) ∧ (IsUnit p ↔ Multiplicative.toAdd p.1 = 0) ∧ (∃! ψ : ℤ →+ A, ∀ n : ℕ, ψ n = φ n) := by sorry

end OMA.S_mo_863
