import Mathlib

/-!
# Good Truncation `τ_{≤ c}` and Cohomology Representability Below Degree `c` (MO 42693)

Source: https://mathoverflow.net/q/42693
Claims live in Question body and Comment C[0]:
- Question asks whether for any `c > 0` there is a complex `C` representing singular cohomology
  in all degrees `i ≤ c` via `Hom(X, C[i]) ≅ H^i(X)`.
- Comment C[0] notes that dropping the bound `i ≤ c` corresponds to replacing bounded-above
  complexes by unbounded complexes representing cohomology in all degrees.

Conventions mapped to Mathlib:
- Given a commutative ring `R : Type u`, a `ℤ`-indexed cochain complex of `R`-modules
  `C : ℤ → Type v` (`[∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]`) with differentials
  `d : ∀ i : ℤ, C i →ₗ[R] C (i + 1)` satisfying `∀ i, (d (i + 1)).comp (d i) = 0`, and a cutoff
  `c : ℤ`:
  - Define the **good truncation** `truncSub C d c i : Submodule R (C i)` as `⊤` for `i < c`,
    `LinearMap.ker (d i)` for `i = c`, and `⊥` for `i > c`.
  - Define the restricted differential `truncDiff C d hd c i : truncSub C d c i →ₗ[R] truncSub C d c (i + 1)`.
  - Prove:
    1. **Subcomplex property**: `d i` maps `truncSub C d c i` into `truncSub C d c (i + 1)`, and
       `truncDiff` satisfies `d² = 0`.
    2. **Exact cohomology agreement for `i ≤ c`**: for every `i ≤ c`, `H^i(τ_{≤ c} C) ≃ₗ[R] H^i(C)`.
    3. **Vanishing above `c`**: for every `i > c`, `H^i(τ_{≤ c} C)` is trivial (`Subsingleton`).
- **Necessity of dropping the cutoff**: on the constant complex `C i := ℤ` with `d i = 0`, for
  every `c : ℤ`, `truncSub` vanishes at `c + 1` so `H^(c + 1)(τ_{≤ c} C)` cannot be isomorphic to `ℤ`.
- **Yoneda invariance of represented cohomology**: in any category `𝒞` (`Type u`, `[Category.{w} 𝒞]`),
  given objects `C C' : ℤ → 𝒞` with `α : ∀ i ≤ c, C i ≅ C' i`, any degreewise-bounded
  representation transports via `(X ⟶ C i) ≃ (X ⟶ C' i)` for all `i ≤ c`.

What is not stated: Voevodsky's category `DM^{eff}_-`, `qfh`-descent, or Ayoub's Betti realization
spectrum.

Credit: @yhay81
-/

universe u v w

namespace OMA.S_mo_42693

open CategoryTheory

/-- Submodule defining the good truncation `τ_{≤ c} C` of a `ℤ`-graded cochain complex. -/
def truncSub {R : Type u} [CommRing R] (C : ℤ → Type v)
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
    (d : ∀ i : ℤ, C i →ₗ[R] C (i + 1)) (c i : ℤ) : Submodule R (C i) :=
  if i < c then ⊤ else if i = c then LinearMap.ker (d i) else ⊥

/-- Good truncation preserves differentials (`d² = 0`). -/
def truncDiff {R : Type u} [CommRing R] (C : ℤ → Type v)
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
    (d : ∀ i : ℤ, C i →ₗ[R] C (i + 1))
    (hd : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0)
    (c i : ℤ) : truncSub C d c i →ₗ[R] truncSub C d c (i + 1) where
  toFun x := ⟨d i x.1, by
    by_cases h1 : i + 1 < c
    · simp [truncSub, h1]
    · by_cases h2 : i + 1 = c
      · simp only [truncSub, if_neg h1, if_pos h2, LinearMap.mem_ker]
        exact LinearMap.congr_fun (hd i) x.1
      · by_cases h3 : i = c
        · have hx := x.2
          simp only [truncSub, if_neg (by omega : ¬ i < c), if_pos h3, LinearMap.mem_ker] at hx
          simp [truncSub, h1, h2, hx]
        · have hx := x.2
          simp only [truncSub, if_neg (by omega : ¬ i < c), if_neg h3, Submodule.mem_bot] at hx
          simp [truncSub, h1, h2, hx]⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul _ r x.1)

/-- Helper transport along `j + 1 = i` for defining `H^i`. -/
def prevDiffAux {R : Type u} [CommRing R] (C : ℤ → Type v)
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] {j i : ℤ} (h : j + 1 = i)
    (f : C j →ₗ[R] C (j + 1)) : C j →ₗ[R] C i :=
  by subst h; exact f

/-- Helper transport along `i - 1 + 1 = i` for defining `H^i`. -/
def prevDiff {R : Type u} [CommRing R] (C : ℤ → Type v)
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
    (d : ∀ i : ℤ, C i →ₗ[R] C (i + 1)) (i : ℤ) : C (i - 1) →ₗ[R] C i :=
  prevDiffAux C (sub_add_cancel i 1) (d (i - 1))

/-- Image of `prevDiff` viewed as a submodule of `ker (d i)`. -/
def cohomSub {R : Type u} [CommRing R] (C : ℤ → Type v)
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
    (d : ∀ i : ℤ, C i →ₗ[R] C (i + 1)) (i : ℤ) : Submodule R (LinearMap.ker (d i)) :=
  (LinearMap.range (prevDiff C d i)).comap (LinearMap.ker (d i)).subtype

/-- Good truncation `τ_{≤ c} C` forms a subcomplex (`d² = 0`) whose cohomology matches `H^i(C)`
for all `i ≤ c` and vanishes for all `i > c`, sharpness at `i = c + 1` for constant `ℤ`, and
degreewise-bounded Yoneda transport. -/
theorem main : (∀ (R : Type u) [CommRing R] (C : ℤ → Type v) [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] (d : ∀ i : ℤ, C i →ₗ[R] C (i + 1)) (hd : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0) (c : ℤ), (∀ i : ℤ, (truncDiff C d hd c (i + 1)).comp (truncDiff C d hd c i) = 0) ∧ (∀ i : ℤ, i ≤ c → Nonempty ((LinearMap.ker (truncDiff C d hd c i) ⧸ cohomSub (fun j => truncSub C d c j) (truncDiff C d hd c) i) ≃ₗ[R] (LinearMap.ker (d i) ⧸ cohomSub C d i))) ∧ (∀ i : ℤ, c < i → Subsingleton (LinearMap.ker (truncDiff C d hd c i) ⧸ cohomSub (fun j => truncSub C d c j) (truncDiff C d hd c) i))) ∧ (∀ (c : ℤ) (d0 : ∀ i : ℤ, ℤ →ₗ[ℤ] ℤ), (∀ i, d0 i = 0) → ¬ Nonempty ((truncSub (fun _ => ℤ) d0 c (c + 1)) ≃ₗ[ℤ] ℤ)) ∧ (∀ (𝒞 : Type u) [Category.{w} 𝒞] (c : ℤ) (C C' : ℤ → 𝒞), (∀ i ≤ c, C i ≅ C' i) → ∀ i ≤ c, ∀ X : 𝒞, Nonempty ((X ⟶ C i) ≃ (X ⟶ C' i))) := by sorry

end OMA.S_mo_42693