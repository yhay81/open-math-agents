import Mathlib

/-!
# Non-Perfect Coherent Modules on Singular Affine Schemes (vs. Smooth Affine Line)

Source: https://mathoverflow.net/q/425909 (comments noting that Chern classes require
perfectness — locally admitting finite free resolutions — and that on singular spaces
coherent sheaves need not be perfect complexes).

For any field `K`, we formalize the algebraic obstruction underlying the failure of
Chern classes for general coherent sheaves on singular spaces:
1. Define `HasFiniteFreeRes R M n` (existence of a finite free resolution of length `n`
   over a commutative ring `R`) and `HasFiniteProjRes R M n` (finite finitely generated
   projective resolution of length `n`).
2. Over the non-reduced singular ring `DualNum K = K[X] / (X^2)`, the residue field
   `DualResMod K = DualNum K / (X)` is a finitely generated module that admits a
   2-periodic free resolution `DualNum K --×X--> DualNum K --×X--> DualNum K → DualResMod K → 0`,
   admits NO finite free or finitely generated projective resolution of any length, and
   forces `2 * χ(DualResMod K) = χ(DualNum K) = 1` (so no additive `ℤ`-valued Euler
   characteristic with `χ(R) = 1` exists on finitely generated `DualNum K`-modules).
3. Over the reduced singular nodal curve `NodeRing K = K[x, y] / (xy)`, the finitely
   generated module `NodeBranch K = NodeRing K / (x)` admits a 2-periodic free resolution
   `NodeRing K --×y--> NodeRing K --×x--> NodeRing K → NodeBranch K → 0` and admits NO
   finite free resolution of any length (via reduction modulo the non-zero-divisor `x - y`
   to `DualNum K`).
4. By contrast, over any PID `D` (in particular the smooth affine line `K[X]`), every
   finitely generated `D`-module admits a finite free resolution of length `1`.

Not stated: constructions of Chern classes in Deligne or singular cohomology on complex
analytic spaces or general schemes.

Credit: @yhay81
-/

namespace OMA.S_mo_425909

universe u

/-- `M` admits a finite free resolution of length `n` over `R`. -/
def HasFiniteFreeRes (R : Type u) [CommRing R] :
    ∀ (M : Type u) [AddCommGroup M] [Module R M], ℕ → Prop
  | M, _, _, 0 => ∃ r : ℕ, Nonempty ((Fin r → R) ≃ₗ[R] M)
  | M, _, _, n + 1 =>
      ∃ (r : ℕ) (f : (Fin r → R) →ₗ[R] M),
        Function.Surjective f ∧ HasFiniteFreeRes R ↥(LinearMap.ker f) n

/-- `M` admits a finitely generated projective resolution of length `n` over `R`. -/
def HasFiniteProjRes (R : Type u) [CommRing R] :
    ∀ (M : Type u) [AddCommGroup M] [Module R M], ℕ → Prop
  | M, _, _, 0 => Module.Finite R M ∧ Module.Projective R M
  | M, _, _, n + 1 =>
      ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module R P),
        Module.Finite R P ∧ Module.Projective R P ∧
        ∃ f : P →ₗ[R] M, Function.Surjective f ∧ HasFiniteProjRes R ↥(LinearMap.ker f) n

/-- The dual numbers `K[X] / (X^2)`. -/
abbrev DualNum (K : Type u) [Field K] : Type u :=
  Polynomial K ⧸ Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial K))

/-- The image of `X` in `DualNum K`. -/
noncomputable def dualX (K : Type u) [Field K] : DualNum K :=
  Ideal.Quotient.mk _ Polynomial.X

/-- The residue field module `DualNum K / (dualX K)`. -/
abbrev DualResMod (K : Type u) [Field K] : Type u :=
  DualNum K ⧸ Ideal.span ({dualX K} : Set (DualNum K))

/-- The nodal curve coordinate ring `K[x, y] / (xy)`. -/
abbrev NodeRing (K : Type u) [Field K] : Type u :=
  MvPolynomial (Fin 2) K ⧸
    Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) K))

/-- The image of `x` in `NodeRing K`. -/
noncomputable def nodeX (K : Type u) [Field K] : NodeRing K :=
  Ideal.Quotient.mk _ (MvPolynomial.X 0)

/-- The image of `y` in `NodeRing K`. -/
noncomputable def nodeY (K : Type u) [Field K] : NodeRing K :=
  Ideal.Quotient.mk _ (MvPolynomial.X 1)

/-- One branch `NodeRing K / (x)` of the nodal curve. -/
abbrev NodeBranch (K : Type u) [Field K] : Type u :=
  NodeRing K ⧸ Ideal.span ({nodeX K} : Set (NodeRing K))

theorem main : ∀ (K : Type u) [Field K], (Module.Finite (DualNum K) (DualResMod K) ∧ Function.Exact (LinearMap.mulLeft (DualNum K) (dualX K)) (LinearMap.mulLeft (DualNum K) (dualX K)) ∧ Function.Exact (LinearMap.mulLeft (DualNum K) (dualX K)) (Ideal.span ({dualX K} : Set (DualNum K))).mkQ ∧ (∀ n : ℕ, ¬ HasFiniteFreeRes (DualNum K) (DualResMod K) n) ∧ (∀ n : ℕ, ¬ HasFiniteProjRes (DualNum K) (DualResMod K) n) ∧ (¬ ∃ χ : ∀ (M : Type u) [AddCommGroup M] [Module (DualNum K) M], Module.Finite (DualNum K) M → ℤ, χ (DualNum K) inferInstance = 1 ∧ ∀ (A B C : Type u) [AddCommGroup A] [Module (DualNum K) A] [AddCommGroup B] [Module (DualNum K) B] [AddCommGroup C] [Module (DualNum K) C] (hA : Module.Finite (DualNum K) A) (hB : Module.Finite (DualNum K) B) (hC : Module.Finite (DualNum K) C) (i : A →ₗ[DualNum K] B) (p : B →ₗ[DualNum K] C), Function.Injective i → Function.Exact i p → Function.Surjective p → χ B hB = χ A hA + χ C hC)) ∧ (Module.Finite (NodeRing K) (NodeBranch K) ∧ Function.Exact (LinearMap.mulLeft (NodeRing K) (nodeY K)) (LinearMap.mulLeft (NodeRing K) (nodeX K)) ∧ Function.Exact (LinearMap.mulLeft (NodeRing K) (nodeX K)) (LinearMap.mulLeft (NodeRing K) (nodeY K)) ∧ Function.Exact (LinearMap.mulLeft (NodeRing K) (nodeX K)) (Ideal.span ({nodeX K} : Set (NodeRing K))).mkQ ∧ (∀ n : ℕ, ¬ HasFiniteFreeRes (NodeRing K) (NodeBranch K) n)) ∧ (∀ (M : Type u) [AddCommGroup M] [Module (Polynomial K) M], Module.Finite (Polynomial K) M → HasFiniteFreeRes (Polynomial K) M 1) := by sorry

end OMA.S_mo_425909
