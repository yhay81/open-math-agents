import Mathlib

/-!
# Pseudo-Anosov Monodromy on SL(2, ℤ), Hyperbolic Stretching, and Mapping Torus Eigenlines

Source: https://mathoverflow.net/q/290198 (question body and comments C1–C2).

The question studies the ending lamination theorem for a hyperbolic 3-manifold end
associated to the stable lamination of a pseudo-Anosov surface diffeomorphism `f`, asking
whether the end is asymptotically isometric to a `ℤ`-cover of the mapping torus with
monodromy `f`.

We formalize the exact linear-algebraic and hyperbolic-dynamics prototype — a hyperbolic
(Anosov) monodromy `A ∈ SL(2, ℤ)` with `|tr A| > 2` (the canonical genus-1 pseudo-Anosov
mapping torus, exemplified by Arnold's cat map `A = [[2, 1], [1, 1]]`):
1. **Hyperbolic eigenvalues of `A ∈ SL(2, ℤ)` with `tr A > 2`:**
   setting `λ₊ = (t + √(t² - 4)) / 2` and `λ₋ = (t - √(t² - 4)) / 2` (where `t = tr A : ℝ`):
   - `λ₊ * λ₋ = 1` and `λ₊ + λ₋ = t` (exact roots of `x² - t x + 1 = 0`),
   - **strict hyperbolicity:** `1 < λ₊` and `0 < λ₋ < 1` (unique expanding and contracting
     directions, generating the stable/unstable invariant foliations/laminations!),
   - **exact `ℤ`-action scaling:** for all `m, n : ℤ`, `λ₊^(m + n) = λ₊^m * λ₊^n`,
     `λ₋^n = (λ₊^n)⁻¹`, and `m < n → λ₊^m < λ₊^n` (free properly discontinuous `ℤ`-cover
     deck action along the fiber-length coordinate!).
2. **Exact explicit eigenlines of Arnold's cat map `A = [[2, 1], [1, 1]]` (`det = 1, tr = 3`):**
   for `φ = (1 + √5) / 2` (`φ² = φ + 1`), prove `A.mulVec ![φ, 1] = φ² • ![φ, 1]` and
   `A.mulVec ![1 - φ, 1] = (1 - φ) ^ 2 • ![1 - φ, 1]` (exact unstable and stable
   invariant foliations with irrational slope `φ` and stretch factor `φ² = (3 + √5) / 2 > 1`!),
   plus `A.det = 1` and `A.trace = 3`.
3. **Bi-Lipschitz / quasi-isometry equivalence relation (comment C1):**
   define `IsBiLip C f` (`C ≥ 1` and `C⁻¹ d(x,y) ≤ d(f x, f y) ≤ C d(x,y)`) on any
   `MetricSpace`, proving `id` is `1`-bi-Lipschitz and composition of `C₁`- and `C₂`-bi-Lipschitz
   maps is `(C₁ * C₂)`-bi-Lipschitz!

Not formalized: Thurston's ending lamination theorem, pseudo-Anosov diffeomorphisms on
genus `g ≥ 2` surfaces, or pointed Gromov–Hausdorff convergence of degenerated ends.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_290198

/-- Arnold's cat map monodromy `[[2, 1], [1, 1]] ∈ SL(2, ℤ)` (genus-1 Anosov prototype). -/
def catMat : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 1], ![1, 1]]

/-- `C`-bi-Lipschitz map between metric spaces. -/
def IsBiLip {X Y : Type u} [MetricSpace X] [MetricSpace Y] (C : ℝ) (f : X → Y) : Prop :=
  1 ≤ C ∧ ∀ x y : X, C⁻¹ * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ C * dist x y

theorem main : ∀ (t : ℝ) (m n : ℤ) (X Y Z : Type u) [MetricSpace X] [MetricSpace Y] [MetricSpace Z] (C₁ C₂ : ℝ) (f : X → Y) (g : Y → Z), (2 < t → let lp := (t + Real.sqrt (t ^ 2 - 4)) / 2; let lm := (t - Real.sqrt (t ^ 2 - 4)) / 2; lp + lm = t ∧ lp * lm = 1 ∧ 1 < lp ∧ 0 < lm ∧ lm < 1 ∧ lp ^ (m + n) = lp ^ m * lp ^ n ∧ lm ^ n = (lp ^ n)⁻¹ ∧ (m < n → lp ^ m < lp ^ n)) ∧ (let φ := (1 + Real.sqrt 5) / 2; catMat.det = 1 ∧ catMat.trace = 3 ∧ catMat.mulVec ![φ, 1] = (φ ^ 2) • ![φ, 1] ∧ catMat.mulVec ![1 - φ, 1] = ((1 - φ) ^ 2) • ![1 - φ, 1]) ∧ (IsBiLip 1 (id : X → X) ∧ (IsBiLip C₁ f → IsBiLip C₂ g → IsBiLip (C₁ * C₂) (g ∘ f))) := by sorry

end OMA.S_mo_290198
