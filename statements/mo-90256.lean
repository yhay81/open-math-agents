import Mathlib

/-!
# Formal smoothness lifting properties and differential criterion (Beilinson-Drinfeld lemma)

Source: https://mathoverflow.net/q/90256 (question on Beilinson-Drinfeld *Hitchin System*
lemma (362): formally smooth morphisms of ind-schemes via surjective differentials, and
whether it extends to the quotient stack `[G(O)\G(F)/G(O)]`).

Formalized faithfully (the core infinitesimal lifting / formal smoothness engine in algebra
and differential calculus):
1. Categorical infinitesimal lifting property `HasLifting` with respect to a class `SqZero` of
   square-zero closed immersions `i : A → B` (such as `Spec (R / I) ↪ Spec R`):
   - closure under composition (`f : X → Y`, `g : Y → Z` formally smooth ⇒ `g ∘ f` formally smooth);
   - closure under pullback / base change (any pullback square preserves `HasLifting`!).
2. Differential criterion (linearized first-order deformation / submersion mechanism):
   for any surjective `k`-linear map `df : V →ₗ[k] W` over a field `k`:
   - `df` admits a linear right inverse (section) `s : W →ₗ[k] V` with `df ∘ s = id`, and
   - for any `w ∈ W` and any lift `v ∈ V` with `df v = w`, the set of lifts is the affine
     torsor `v + LinearMap.ker df`.
3. Affine formal smoothness of polynomial algebras `𝔸^ι`: for any commutative ring `R`, any
   surjective `R`-algebra homomorphism `π : A →ₐ[R] B` (in particular any square-zero
   thickening), and any index type `ι`, every `R`-algebra map `MvPolynomial ι R →ₐ[R] B` lifts
   along `π` to `MvPolynomial ι R →ₐ[R] A`.

Not formalized: countable inductive limits of schemes (ind-schemes of ind-finite type) or the
loop-group stack `[G(O)\G(F)/G(O)]` (left open by the question).

Credit: @yhay81
-/

universe u v w

namespace OMA.S_mo_90256

/-- Abstract infinitesimal lifting property: for every square-zero closed immersion
`i : A → B` and commutative square `u ∘ i = f ∘ v` (`v : A → X`, `u : B → Y`), there exists
a lift `w : B → X` with `w ∘ i = v` and `f ∘ w = u`. -/
def HasLifting {Obj : Type u} (Hom : Obj → Obj → Type v)
    (comp : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z)
    (SqZero : ∀ {A B}, Hom A B → Prop)
    {X Y : Obj} (f : Hom X Y) : Prop :=
  ∀ {A B : Obj} (i : Hom A B), SqZero i →
    ∀ (v : Hom A X) (u : Hom B Y), comp i u = comp v f →
      ∃ w : Hom B X, comp i w = v ∧ comp w f = u

theorem main :
    (∀ {Obj : Type u} (Hom : Obj → Obj → Type v)
      (comp : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z)
      (_hassoc : ∀ {X Y Z W} (a : Hom X Y) (b : Hom Y Z) (c : Hom Z W),
        comp (comp a b) c = comp a (comp b c))
      (SqZero : ∀ {A B}, Hom A B → Prop)
      {X Y Z : Obj} (f : Hom X Y) (g : Hom Y Z),
      HasLifting Hom comp SqZero f →
      HasLifting Hom comp SqZero g →
      HasLifting Hom comp SqZero (comp f g)) ∧
    (∀ {Obj : Type u} (Hom : Obj → Obj → Type v)
      (comp : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z)
      (_hassoc : ∀ {X Y Z W} (a : Hom X Y) (b : Hom Y Z) (c : Hom Z W),
        comp (comp a b) c = comp a (comp b c))
      (SqZero : ∀ {A B}, Hom A B → Prop)
      {P X Y Y' : Obj} (p₁ : Hom P X) (p₂ : Hom P Y') (f : Hom X Y) (q : Hom Y' Y)
      (_hsq : comp p₁ f = comp p₂ q)
      (_hpull : ∀ {T : Obj} (a : Hom T X) (b : Hom T Y'),
        comp a f = comp b q → ∃! h : Hom T P, comp h p₁ = a ∧ comp h p₂ = b),
      HasLifting Hom comp SqZero f →
      HasLifting Hom comp SqZero p₂) ∧
    (∀ {k : Type u} [Field k] {V W : Type v} [AddCommGroup V] [Module k V]
      [AddCommGroup W] [Module k W] (df : V →ₗ[k] W),
      Function.Surjective df →
      (∃ s : W →ₗ[k] V, df.comp s = LinearMap.id) ∧
      (∀ (w : W) (v : V), df v = w → ∀ v' : V, df v' = w ↔ v' - v ∈ LinearMap.ker df)) ∧
    (∀ {R : Type u} [CommRing R] {A B : Type v} [CommRing A] [CommRing B]
      [Algebra R A] [Algebra R B] (π : A →ₐ[R] B),
      Function.Surjective π →
      ∀ (ι : Type w) (φ : MvPolynomial ι R →ₐ[R] B),
        ∃ ψ : MvPolynomial ι R →ₐ[R] A, π.comp ψ = φ) := by sorry

end OMA.S_mo_90256
