import Mathlib

/-!
# Base Change of Invariant Rings: GIT Quotients Mod `p` vs `p ∣ |G|` (MO 72903)

Source: https://mathoverflow.net/q/72903
Claims live in the Question body and Comments QC[1], QC[2]:
- Question body: in general, the formation of GIT quotients can fail to commute with passing to
  fibers over `ℤ/p`.
- Comment QC[1]: base change holds when `p` does not divide the order of any automorphism group.
- Comment QC[2]: when base change fails, the canonical morphism from the fiber of the invariant
  quotient to the quotient of the fiber is a universal homeomorphism which is purely inseparable,
  and in particular induces a bijection on points over every finite field extension of `ℤ/p`.

Conventions mapped to Mathlib:
- Let `G = ℤ/2ℤ` act on `R[x, y] := MvPolynomial (Fin 2) R` by the sign involution
  `signInv R : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R` sending `X i ↦ -X i`.
- Define the invariant subalgebra `invAlg R := { f | signInv R f = f }`.
- Define the canonical base-change `ZMod p`-algebra homomorphism
  `baseChangeAlg p : (ZMod p) ⊗[ℤ] (invAlg ℤ) →ₐ[ZMod p] invAlg (ZMod p)` sending `c ⊗ f ↦ c • map f`.
- We prove:
  1. **Odd primes `p` (`p ≠ 2`, i.e., `p ∤ |G| = 2`)**: `baseChangeAlg p` is **bijective** (exact
     base change of the GIT quotient `(𝔸²_ℤ // C₂)_p ≅ 𝔸²_{𝔽_p} // C₂`).
  2. **Characteristic `p = 2` (`p ∣ |G| = 2`)**:
     - `invAlg (ZMod 2) = ⊤` (the `C₂`-action is trivial mod `2`).
     - `baseChangeAlg 2` is **injective** and **NOT surjective** (missing `X 0` and `X 1`).
     - **Pure inseparability**: every `g : invAlg (ZMod 2)` satisfies
       `g ^ 2 ∈ (baseChangeAlg 2).range`.
     - **Homeomorphism on `PrimeSpectrum`**: `PrimeSpectrum.comap (baseChangeAlg 2).toRingHom` is
       a **homeomorphism** (`Topology.IsHomeomorph` / `Nonempty (Homeomorph ...)`).
     - **Same points over every perfect field (in particular every finite field `𝔽_{2^k}`)**:
       for every finite field `L` of characteristic `2` (`[Field L] [Finite L] [Algebra (ZMod 2) L]`),
       precomposition with `baseChangeAlg 2` gives a bijection
       `(invAlg (ZMod 2) →ₐ[ZMod 2] L) ≃ ((ZMod 2) ⊗[ℤ] invAlg ℤ →ₐ[ZMod 2] L)`.

What is not stated: the coarse moduli space `M_g` of smooth genus-`g` curves over `ℤ`,
Stichtenoth's automorphism bound, or normality of `M_g × Spec 𝔽_p`.

Credit: @yhay81
-/

namespace OMA.S_mo_72903

open scoped TensorProduct

/-- The sign involution `X i ↦ -X i` on `R[x, y] = MvPolynomial (Fin 2) R`. -/
noncomputable def signInv (R : Type*) [CommRing R] :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  MvPolynomial.aeval (fun i : Fin 2 => -(MvPolynomial.X i))

/-- The `C₂`-invariant subalgebra `R[x, y]^{C₂}`. -/
noncomputable def invAlg (R : Type*) [CommRing R] :
    Subalgebra R (MvPolynomial (Fin 2) R) where
  carrier := { f | signInv R f = f }
  algebraMap_mem' r := by simp [signInv]
  add_mem' {a b} ha hb := by change signInv R (a + b) = a + b; rw [map_add, ha, hb]
  mul_mem' {a b} ha hb := by change signInv R (a * b) = a * b; rw [map_mul, ha, hb]

/-- Reduction mod `p` restricted to `C₂`-invariant polynomials. -/
noncomputable def redInv (p : ℕ) : invAlg ℤ →+* invAlg (ZMod p) where
  toFun f := ⟨MvPolynomial.map (Int.castRingHom (ZMod p)) f.1, by
    change signInv (ZMod p) (MvPolynomial.map (Int.castRingHom (ZMod p)) f.1) = _
    have hcomm : (signInv (ZMod p)).toRingHom.comp (MvPolynomial.map (Int.castRingHom (ZMod p))) =
        (MvPolynomial.map (Int.castRingHom (ZMod p))).comp (signInv ℤ).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [signInv]
      · intro i; simp [signInv]
    have := RingHom.congr_fun hcomm f.1
    change signInv (ZMod p) (MvPolynomial.map (Int.castRingHom (ZMod p)) f.1) =
      MvPolynomial.map (Int.castRingHom (ZMod p)) (signInv ℤ f.1) at this
    rw [this, f.2]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.1 b.1)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a.1 b.1)

/-- Canonical base-change map `(ZMod p) ⊗[ℤ] (ℤ[x, y]^{C₂}) →ₐ[ZMod p] (ZMod p)[x, y]^{C₂}`. -/
noncomputable def baseChangeAlg (p : ℕ) :
    (ZMod p) ⊗[ℤ] invAlg ℤ →ₐ[ZMod p] invAlg (ZMod p) :=
  Algebra.TensorProduct.lift (Algebra.ofId (ZMod p) (invAlg (ZMod p)))
    { toRingHom := redInv p
      commutes' := fun r => Subtype.ext (by simp [redInv, Algebra.algebraMap_eq_smul_one]) }
    (fun _ _ => mul_comm _ _)

/-- Exact base change of `R[x, y]^{C₂}` holds for odd primes `p`, while at `p = 2` the map is
injective, non-surjective, purely inseparable (`g^2 ∈ range`), a homeomorphism on `PrimeSpectrum`,
and bijective on `L`-points for every finite field extension `L / 𝔽₂`. -/
theorem main : (∀ p : ℕ, Nat.Prime p → p ≠ 2 → Function.Bijective (baseChangeAlg p)) ∧ (invAlg (ZMod 2) = ⊤) ∧ Function.Injective (baseChangeAlg 2) ∧ ¬ Function.Surjective (baseChangeAlg 2) ∧ (∀ g : invAlg (ZMod 2), g ^ 2 ∈ (baseChangeAlg 2).range) ∧ IsHomeomorph (PrimeSpectrum.comap (baseChangeAlg 2).toRingHom) ∧ (∀ (L : Type) [Field L] [Finite L] [Algebra (ZMod 2) L], Function.Bijective (fun ψ : invAlg (ZMod 2) →ₐ[ZMod 2] L => ψ.comp (baseChangeAlg 2))) := by sorry

end OMA.S_mo_72903
