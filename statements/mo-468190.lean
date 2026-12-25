import Mathlib

/-!
# Product commutation of qcqs scheme functors vs non-quasicompact failure

Source: https://mathoverflow.net/q/468190 (comment C1, referencing Bhatt's theorem that every
quasicompact, quasiseparated scheme viewed as a functor on commutative rings commutes with
arbitrary products).

Formalized faithfully:
1. For any commutative ring `A` and any family of commutative rings `R : I → Type u`,
   the affine scheme functor `Spec A` commutes with arbitrary products:
   `(A →+* ∀ i, R i) ≃ ∀ i, (A →+* R i)`.
2. For any ideal `J : Ideal A`, the closed subscheme functor `V(J) ⊆ Spec A` commutes with
   arbitrary products.
3. For any finite family `f : Fin m → A`, the quasicompact open subscheme functor
   `⋃ j, D(f j) ⊆ Spec A` (represented on `Spec R` by `Ideal.span (Set.range (fun j => φ (f j))) = ⊤`)
   commutes with arbitrary products.
4. For projective space `ℙ^n` trivial-bundle points (unimodular `(n+1)`-tuples up to units
   `Rˣ`), the functor commutes with arbitrary products.
5. Sharpness (failure without quasicompactness): on the countable product `∏_{k : ℕ} ℚ`,
   the family `e : ℕ → ∀ _ : ℕ, ℚ` defined by `e j k = 1` if `j = k` else `0` has every
   component generating the unit ideal in `ℚ`, yet `Ideal.span (Set.range e) ≠ ⊤` in `∏_{k : ℕ} ℚ`.

Not formalized: general non-affine qcqs schemes / algebraic spaces and derived techniques
(pro-étale / cdh descent) used in Bhatt's full paper.

Credit: @yhay81
-/

universe u v w

namespace OMA.S_mo_468190

/-- A morphism `Spec R → ⋃ j, D(f j) ⊆ Spec A` is a ring homomorphism `φ : A →+* R`
such that the images `φ (f j)` generate the unit ideal in `R`. -/
def QcOpenPoint {A : Type u} [CommRing A] {m : ℕ} (f : Fin m → A)
    (R : Type v) [CommRing R] : Type (max u v) :=
  {φ : A →+* R // Ideal.span (Set.range fun j => φ (f j)) = ⊤}

/-- A closed-subscheme point `Spec R → V(J) ⊆ Spec A`. -/
def ClosedPoint {A : Type u} [CommRing A] (J : Ideal A)
    (R : Type v) [CommRing R] : Type (max u v) :=
  {φ : A →+* R // ∀ a ∈ J, φ a = 0}

/-- A unimodular `(n+1)`-tuple over `R`, up to scaling by units `Rˣ` (the trivial-bundle
functor of points of `ℙ^n`). -/
def Unimodular (n : ℕ) (R : Type v) [CommRing R] : Type v :=
  {x : Fin (n + 1) → R // Ideal.span (Set.range x) = ⊤}

def projSetoid (n : ℕ) (R : Type v) [CommRing R] : Setoid (Unimodular n R) where
  r x y := ∃ u : Rˣ, ∀ j, y.1 j = (u : R) * x.1 j
  iseqv :=
    ⟨fun _ => ⟨1, fun _ => by simp⟩,
     fun ⟨u, hu⟩ => ⟨u⁻¹, fun j => by rw [hu j, ← mul_assoc, Units.inv_mul, one_mul]⟩,
     fun ⟨u, hu⟩ ⟨v, hv⟩ => ⟨v * u, fun j => by rw [hv j, hu j, Units.val_mul, mul_assoc]⟩⟩

def TrivialProjPoint (n : ℕ) (R : Type v) [CommRing R] : Type v :=
  Quotient (projSetoid n R)

/-- Standard basis vector `e_j` in `∏_{k : ℕ} ℚ`. -/
def basisSeq (j : ℕ) : ℕ → ℚ :=
  fun k => if j = k then 1 else 0

theorem main : ∀ {A : Type u} [CommRing A] {I : Type w} (R : I → Type v) [∀ i, CommRing (R i)],
    Nonempty ((A →+* ∀ i, R i) ≃ ∀ i, (A →+* R i)) ∧
    (∀ J : Ideal A, Nonempty (ClosedPoint J (∀ i, R i) ≃ ∀ i, ClosedPoint J (R i))) ∧
    (∀ {m : ℕ} (f : Fin m → A),
      Nonempty (QcOpenPoint f (∀ i, R i) ≃ ∀ i, QcOpenPoint f (R i))) ∧
    (∀ n : ℕ,
      Nonempty (TrivialProjPoint n (∀ i, R i) ≃ ∀ i, TrivialProjPoint n (R i))) ∧
    ((∀ k : ℕ, Ideal.span (Set.range fun j : ℕ => basisSeq j k) = ⊤) ∧
      Ideal.span (Set.range basisSeq) ≠ ⊤) := by sorry

end OMA.S_mo_468190
