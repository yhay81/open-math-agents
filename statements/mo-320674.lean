import Mathlib

/-!
# Unstable vs. Stable Looping Mates and Stabilization Counterexample

Source: https://mathoverflow.net/questions/320674

MathOverflow question 320674 asks for the relation between
`Σ^∞ Ω_U(X)` and `Ω_S Σ^∞(X)` (for the stabilization adjunction
`Σ^∞ : H ⇄ SH : Ω^∞`, with unstable loop/suspension adjunction `Σ_U ⊣ Ω_U`
and stable equivalence `Σ_S ⊣ Ω_S`), noting that an analogue in the classical
setting is also welcome.

This statement formalizes the exact categorical mate and classical chain-complex
analogue:
1. Given adjunctions `Σinf ⊣ Ωinf` (`C ⇄ D`), `ΣU ⊣ ΩU` (`C ⇄ C`),
   `ΣS ⊣ ΩS` (`D ⇄ D`), and a natural isomorphism `θ : ΣU ⋙ Σinf ≅ Σinf ⋙ ΣS`,
   there is a canonical natural transformation (mate)
   `loopMate : ΩU ⋙ Σinf ⟶ Σinf ⋙ ΩS` whose adjunct under `ΣS ⊣ ΩS` is
   `θ.inv.app (ΩU X) ≫ Σinf.map (εU.app X)`, and whose right-adjoint counterpart
   is a natural isomorphism `ΩS ⋙ Ωinf ≅ Ωinf ⋙ ΩU`.
2. In the classical chain-complex model `ChainCx R` of `ℤ`-graded `R`-modules
   with connective inclusion `Σinf` (non-negatively graded complexes embedded in
   all `ℤ`-graded complexes) and connective truncation `Ωinf = τ_{≥ 0}`:
   - `ΣS = shift (+1)` and `ΩS = shift (-1)` are inverse equivalences on all
     `ℤ`-graded complexes;
   - for the sphere-like degree-0 complex `X = R[0]` with `R` nontrivial,
     `τ_{≥ 0} (ΩS X)` is a subsingleton in degree `-1`, while `ΩS X` is
     nontrivial in degree `-1`, so the connective truncation does not agree
     with stable looping in degree `-1`.

What is not stated: Voevodsky's motivic homotopy categories `H(X)` and `SH(X)`,
Thom spaces `Th(𝒪)` and `Th(L)`, topological spectra, the unstable adjunction
`ΣU ⊣ ΩU` on connective chain complexes, or the degree `n ≥ 0` comparison
isomorphism on chain complexes.

Credit: @yhay81
-/

namespace OMA.S_mo_320674

open CategoryTheory

universe u v

/-- A `ℤ`-graded chain complex of `R`-modules. -/
structure ZChain (R : Type u) [CommRing R] where
  obj : ℤ → Type u
  instAdd : ∀ n, AddCommGroup (obj n)
  instMod : ∀ n, Module R (obj n)
  d : ∀ n : ℤ, @LinearMap R R _ _ (RingHom.id R) (obj n) (obj (n - 1)) (instAdd n).toAddCommMonoid (instAdd (n - 1)).toAddCommMonoid (instMod n) (instMod (n - 1))
  d_sq : ∀ n : ℤ, ∀ x : obj n, d (n - 1) (d n x) = 0

/-- Degree shift `(shiftChain k C)_n = C_{n - k}` (so `shiftChain 1` is suspension, `shiftChain (-1)` is looping). -/
def shiftChain {R : Type u} [CommRing R] (k : ℤ) (C : ZChain R) : ZChain R where
  obj n := C.obj (n - k)
  instAdd n := C.instAdd (n - k)
  instMod n := C.instMod (n - k)
  d n := by
    letI := C.instAdd (n - k); letI := C.instAdd (n - 1 - k)
    letI := C.instMod (n - k); letI := C.instMod (n - 1 - k)
    have hidx : n - k - 1 = n - 1 - k := by omega
    exact {
      toFun := fun x => cast (congrArg C.obj hidx) (C.d (n - k) x)
      map_add' := fun x y => by
        letI := C.instAdd (n - k - 1)
        have hcast : ∀ (m₁ m₂ : ℤ) (hm : m₁ = m₂) (a b : C.obj m₁),
            cast (congrArg C.obj hm)
              (@HAdd.hAdd (C.obj m₁) (C.obj m₁) (C.obj m₁) (@instHAdd _ (C.instAdd m₁).toAdd) a b) =
              @HAdd.hAdd (C.obj m₂) (C.obj m₂) (C.obj m₂) (@instHAdd _ (C.instAdd m₂).toAdd)
                (cast (congrArg C.obj hm) a) (cast (congrArg C.obj hm) b) := by
          rintro m₁ m₂ rfl a b; rfl
        rw [map_add]; exact hcast _ _ hidx _ _
      map_smul' := fun r x => by
        letI := C.instMod (n - k - 1)
        have hcast : ∀ (m₁ m₂ : ℤ) (hm : m₁ = m₂) (a : C.obj m₁),
            cast (congrArg C.obj hm)
              (@HSMul.hSMul R (C.obj m₁) (C.obj m₁) (@instHSMul _ _ (C.instMod m₁).toSMul) r a) =
              @HSMul.hSMul R (C.obj m₂) (C.obj m₂) (@instHSMul _ _ (C.instMod m₂).toSMul)
                r (cast (congrArg C.obj hm) a) := by
          rintro m₁ m₂ rfl a; rfl
        rw [map_smul]; exact hcast _ _ hidx _ }
  d_sq n x := by
    have haux : ∀ (m₁ m₂ : ℤ) (hm : m₁ = m₂) (m₃ : ℤ) (hm2 : m₂ - 1 = m₃) (y : C.obj m₁),
        cast (congrArg C.obj hm2) (C.d m₂ (cast (congrArg C.obj hm) y)) =
        cast (congrArg C.obj (by omega : m₁ - 1 = m₃)) (C.d m₁ y) := by
      rintro m₁ m₂ rfl m₃ rfl y; rfl
    have hcast0 : ∀ (m₁ m₂ : ℤ) (hm : m₁ = m₂) (z : C.obj m₁),
        z = @Zero.zero _ (C.instAdd m₁).toZero →
        cast (congrArg C.obj hm) z = @Zero.zero _ (C.instAdd m₂).toZero := by
      rintro m₁ m₂ rfl z hz; exact hz
    change cast (congrArg C.obj (by omega : n - 1 - k - 1 = n - 1 - 1 - k))
      (C.d (n - 1 - k) (cast (congrArg C.obj (by omega : n - k - 1 = n - 1 - k)) (C.d (n - k) x))) =
      @Zero.zero _ (C.instAdd (n - 1 - 1 - k)).toZero
    rw [haux (n - k - 1) (n - 1 - k) (by omega) (n - 1 - 1 - k) (by omega) (C.d (n - k) x)]
    exact hcast0 _ _ (by omega) _ (C.d_sq (n - k) x)

/-- Connective truncation `τ_{≥ 0}` modeled as `PLift (0 ≤ n) → C.obj n` (trivial in negative degrees). -/
def truncNN {R : Type u} [CommRing R] (C : ZChain R) : ZChain R where
  obj n := PLift (0 ≤ n) → C.obj n
  instAdd n := @Pi.addCommGroup _ _ fun _ => C.instAdd n
  instMod n :=
    letI := C.instAdd n; letI := C.instMod n
    inferInstance
  d n :=
    letI := C.instAdd n; letI := C.instAdd (n - 1)
    letI := C.instMod n; letI := C.instMod (n - 1)
    { toFun := fun f h' => C.d n (f ⟨by have := h'.down; omega⟩)
      map_add' := fun f g => funext fun h' => map_add (C.d n) (f ⟨by have := h'.down; omega⟩) (g ⟨by have := h'.down; omega⟩)
      map_smul' := fun r f => funext fun h' => map_smul (C.d n) r (f ⟨by have := h'.down; omega⟩) }
  d_sq n f := funext fun h' => C.d_sq n (f ⟨by have := h'.down; omega⟩)

/-- The degree-0 complex `R[0]` modeled as `PLift (n = 0) → R`. -/
def deg0Chain (R : Type u) [CommRing R] : ZChain R where
  obj n := PLift (n = 0) → R
  instAdd _ := inferInstance
  instMod _ := inferInstance
  d _ := 0
  d_sq _ _ := rfl

theorem main : (∀ {C D : Type u} [Category.{v} C] [Category.{v} D] (Sinf : C ⥤ D) (Ωinf : D ⥤ C) (SU ΩU : C ⥤ C) (SS ΩS : D ⥤ D) (adjInf : Sinf ⊣ Ωinf) (adjU : SU ⊣ ΩU) (adjS : SS ⊣ ΩS) (θ : SU ⋙ Sinf ≅ Sinf ⋙ SS), (∃ α : ΩU ⋙ Sinf ⟶ Sinf ⋙ ΩS, ∀ X : C, (adjS.homEquiv (Sinf.obj (ΩU.obj X)) (Sinf.obj X)).symm (α.app X) = θ.inv.app (ΩU.obj X) ≫ Sinf.map (adjU.counit.app X)) ∧ Nonempty (ΩS ⋙ Ωinf ≅ Ωinf ⋙ ΩU)) ∧ (∀ (R : Type u) [CommRing R] (C : ZChain R) (n : ℤ), Nonempty ((shiftChain (-1) (shiftChain 1 C)).obj n ≃ C.obj n) ∧ Nonempty ((shiftChain 1 (shiftChain (-1) C)).obj n ≃ C.obj n)) ∧ (∀ (R : Type u) [CommRing R] [Nontrivial R], Subsingleton ((truncNN (shiftChain (-1) (deg0Chain R))).obj (-1)) ∧ Nontrivial ((shiftChain (-1) (deg0Chain R)).obj (-1))) := by sorry

end OMA.S_mo_320674
