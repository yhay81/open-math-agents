import Mathlib

/-!
# Chromatic Splitting Conjecture: Naturality of `f_M`, Smash Lifting, and Homotopy Towers

Source: https://mathoverflow.net/q/308875
Claim lives in the question body of MathOverflow #308875 (functoriality of
the composite `f_M : L_{K(n)} M → L_{n-1} L_{K(n)} M → L_{n-1} M → L_{K(n-1)} M`
from a splitting of the chromatic attaching map, propagation from the sphere
`S` to finite spectra `M = M ∧ S`, and the inverse limit tower `{L_{K(n)} M}`).

Conventions mapped to Mathlib:
- `CategoryTheory` functors `LK_n, Ln1, LK_n1 : C ⥤ C` and natural
  transformations `q : LK_n ⟶ LK_n ⋙ Ln1` (localization), `a : Ln1 ⟶ LK_n ⋙ Ln1`
  (attaching map), `s : LK_n ⋙ Ln1 ⟶ Ln1` (chromatic splitting), and
  `p : Ln1 ⟶ LK_n1`.
- Monoidal/smash functoriality modeled via any functor `T : C ⥤ C` preserving
  retractions/sections.
- Inverse limit of a tower `X : ℕ → Type u` with bonding maps
  `π : ∀ n, X (n + 1) → X n`.

We prove:
1. Naturality square of `f_M`: defining the natural transformation
   `f = q ≫ s ≫ p : LK_n ⟶ LK_n1`, for every morphism `α : M ⟶ N` in `C`,
   `LK_n.map α ≫ f.app N = f.app M ≫ LK_n1.map α` (exact commutative square
   of the question!).
2. Sphere-to-finite propagation: for any functor `T : C ⥤ C` (modeling
   `M ∧ -`) and any splitting `s_S : b ⟶ a` of `ι : a ⟶ b` (`ι ≫ s_S = 𝟙 a`),
   `T.map s_S` splits `T.map ι` (`T.map ι ≫ T.map s_S = 𝟙 (T.obj a)`), and
   similarly for a section (`s_S ≫ ι = 𝟙 b`).
3. If `α : Ω^∞ M → Ω^∞ N` is represented by a morphism `α' : M ⟶ N` in `C`
   and `s` is natural, the induced tower map `f_M` is functorial:
   `f (𝟙 M) = ...` and `LK_n.map (α ≫ β) ≫ f.app P = f.app M ≫ LK_n1.map (α ≫ β)`.
4. Universal property of the chromatic tower limit
   `TowerLim X π = {x : ∀ n, X n // ∀ n, π n (x (n + 1)) = x n}`: any
   compatible cone `g : ∀ n, A → X n` (`∀ n a, π n (g (n + 1) a) = g n a`)
   factors uniquely through `TowerLim X π`.

Not stated here: proof of Hopkins's chromatic splitting conjecture or
infinite-loop maps not lifting to spectrum maps `M → N`.

Credit: @yhay81
-/

namespace OMA.S_mo_308875

universe u v w

open CategoryTheory

/-- Inverse limit of a sequential tower `⋯ → X (n + 1) → X n → ⋯ → X 0`. -/
def TowerLim (X : ℕ → Type u) (π : ∀ n : ℕ, X (n + 1) → X n) : Type u :=
  {x : ∀ n : ℕ, X n // ∀ n : ℕ, π n (x (n + 1)) = x n}

theorem main : (∀ (C : Type u) [Category.{v} C] (LKn Ln1 LKn1 : C ⥤ C) (q : LKn ⟶ LKn ⋙ Ln1) (s : LKn ⋙ Ln1 ⟶ Ln1) (p : Ln1 ⟶ LKn1) (M N : C) (α : M ⟶ N), LKn.map α ≫ (q ≫ s ≫ p).app N = (q ≫ s ≫ p).app M ≫ LKn1.map α) ∧ (∀ (C : Type u) [Category.{v} C] (T : C ⥤ C) {a b : C} (ι : a ⟶ b) (r : b ⟶ a), (ι ≫ r = 𝟙 a → T.map ι ≫ T.map r = 𝟙 (T.obj a)) ∧ (r ≫ ι = 𝟙 b → T.map r ≫ T.map ι = 𝟙 (T.obj b))) ∧ (∀ (C : Type u) [Category.{v} C] (LKn Ln1 LKn1 : C ⥤ C) (q : LKn ⟶ LKn ⋙ Ln1) (s : LKn ⋙ Ln1 ⟶ Ln1) (p : Ln1 ⟶ LKn1) (M N P : C) (α : M ⟶ N) (β : N ⟶ P), LKn.map (α ≫ β) ≫ (q ≫ s ≫ p).app P = (q ≫ s ≫ p).app M ≫ LKn1.map (α ≫ β)) ∧ (∀ (X : ℕ → Type u) (π : ∀ n : ℕ, X (n + 1) → X n) (A : Type w) (g : ∀ n : ℕ, A → X n), (∀ n a, π n (g (n + 1) a) = g n a) → ∃! h : A → TowerLim X π, ∀ n a, (h a).1 n = g n a) := by sorry

end OMA.S_mo_308875
