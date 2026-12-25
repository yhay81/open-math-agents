import Mathlib

/-!
# Toric Hypersurface Cohomology Ring Image

Source: https://mathoverflow.net/q/130369
The claim lives in comment score 1 on question 130369: let `T` be a nonsingular
projective toric variety, `X` a smooth ample hypersurface in `T`, `ω ∈ H²(T)`
the class of `X`, and `K ⊂ H*(T)` the kernel of multiplication by `ω`; then the
image of `H*(T)` in `H*(X)` as a ring is isomorphic to `H*(T) / K`.

Conventions mapped to Mathlib:
- Even-degree rational cohomology rings `H*(T; ℚ)` and `H*(X; ℚ)` are modeled as
  `ℕ`-graded commutative `ℚ`-algebras `H, G : Type u` with `Hgr j` representing
  `H^{2j}(T; ℚ)` and `Ggr j` representing `H^{2j}(X; ℚ)`.
- `mulKer ω` is the ideal `LinearMap.ker (LinearMap.mulRight H ω)` of elements
  annihilated by `ω`.
- Part 1 establishes `RingHom.ker iStar.toRingHom = mulKer ω` and a `ℚ`-algebra
  isomorphism `(H ⧸ mulKer ω) ≃ₐ[ℚ] iStar.range` from graded direct-sum
  decompositions, Poincaré duality for `H` and `G`, the projection formula
  `intX (iStar x) = intT (x * ω)`, Hard Lefschetz injectivity of `· * ω` in
  degrees `2 * j < d - 1`, and Lefschetz hyperplane surjectivity in degrees
  `2 * j ≤ d - 1`.
- Part 2 verifies the graded decomposition, top-degree vanishing, multiplicative
  grading, Poincaré duality nondegeneracy, and Hard Lefschetz injectivity of
  multiplication by `d₁ • h₁ + d₂ • h₂` (`d₁ ≠ 0`, `d₂ ≠ 0`, `2 * j < n + m`)
  for the concrete Stanley-Reisner cohomology ring
  `ProdProjRing n m = ℚ[h₁, h₂] / (h₁^{n+1}, h₂^{m+1})` of `ℙⁿ × ℙᵐ`.

Not stated: singular cohomology functors of complex toric varieties and general
Hard Lefschetz / Lefschetz hyperplane theorems for arbitrary smooth projective
toric varieties are not formalized in Mathlib and are taken as hypotheses in
Part 1 (and explicitly verified for `ℙⁿ × ℙᵐ` in Part 2).

Credit: @yhay81
-/

namespace OMA.S_mo_130369

universe u

def mulKer {H : Type u} [CommRing H] (ω : H) : Ideal H :=
  LinearMap.ker (LinearMap.mulRight H ω)

noncomputable def prodProjIdeal (n m : ℕ) : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {MvPolynomial.X 0 ^ (n + 1), MvPolynomial.X 1 ^ (m + 1)}

abbrev ProdProjRing (n m : ℕ) : Type :=
  MvPolynomial (Fin 2) ℚ ⧸ prodProjIdeal n m

noncomputable def prodProjH1 (n m : ℕ) : ProdProjRing n m :=
  Ideal.Quotient.mk (prodProjIdeal n m) (MvPolynomial.X 0)

noncomputable def prodProjH2 (n m : ℕ) : ProdProjRing n m :=
  Ideal.Quotient.mk (prodProjIdeal n m) (MvPolynomial.X 1)

noncomputable def prodProjGr (n m j : ℕ) : Submodule ℚ (ProdProjRing n m) :=
  Submodule.span ℚ {x | ∃ a b : ℕ, a + b = j ∧ x = prodProjH1 n m ^ a * prodProjH2 n m ^ b}

noncomputable def prodProjIntAux (n m : ℕ) : MvPolynomial (Fin 2) ℚ →ₗ[ℚ] ℚ where
  toFun p := MvPolynomial.coeff (Finsupp.single 0 n + Finsupp.single 1 m) p
  map_add' p q := MvPolynomial.coeff_add _ p q
  map_smul' c p := by simp [MvPolynomial.coeff_smul]

noncomputable def prodProjInt (n m : ℕ) : ProdProjRing n m →ₗ[ℚ] ℚ :=
  Submodule.liftQ ((prodProjIdeal n m).restrictScalars ℚ) (prodProjIntAux n m) (by
    intro p hp
    let top : Fin 2 →₀ ℕ := Finsupp.single 0 n + Finsupp.single 1 m
    change MvPolynomial.coeff top p = 0
    rcases Ideal.mem_span_pair.mp hp with ⟨q0, q1, hq⟩
    rw [← hq, MvPolynomial.coeff_add, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    have hkill : ∀ (q : MvPolynomial (Fin 2) ℚ) (i : Fin 2) (k : ℕ),
        top i < k →
        ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal top,
          MvPolynomial.coeff uv.1 q * MvPolynomial.coeff uv.2 (MvPolynomial.X i ^ k) = 0 := by
      intro q i k hik
      refine Finset.sum_eq_zero fun uv huv => ?_
      have hsum : uv.1 i + uv.2 i = top i := by
        have := congr_arg (fun f : Fin 2 →₀ ℕ => f i) (Finset.HasAntidiagonal.mem_antidiagonal.mp huv)
        simpa [Finsupp.add_apply] using this
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      have hne : Finsupp.single i k ≠ uv.2 := by
        intro heq
        have := congr_arg (fun f : Fin 2 →₀ ℕ => f i) heq
        simp [Finsupp.single_eq_same] at this
        omega
      simp [hne]
    rw [hkill q0 0 (n + 1) (by simp [top]), hkill q1 1 (m + 1) (by simp [top]), add_zero])

theorem main : (∀ (H G : Type u) [CommRing H] [Algebra ℚ H] [CommRing G] [Algebra ℚ G] (d : ℕ), 1 ≤ d → ∀ (Hgr : ℕ → Submodule ℚ H) (Ggr : ℕ → Submodule ℚ G) (iStar : H →ₐ[ℚ] G) (ω : H) (intT : H →ₗ[ℚ] ℚ) (intX : G →ₗ[ℚ] ℚ), (∀ x : H, ∃ f : ℕ →₀ H, (∀ j, f j ∈ Hgr j) ∧ x = f.sum fun _ y => y) → (∀ f : ℕ →₀ H, (∀ j, f j ∈ Hgr j) → (f.sum fun _ y => y) = 0 → ∀ j, f j = 0) → (∀ x : G, ∃ g : ℕ →₀ G, (∀ j, g j ∈ Ggr j) ∧ x = g.sum fun _ y => y) → (∀ g : ℕ →₀ G, (∀ j, g j ∈ Ggr j) → (g.sum fun _ y => y) = 0 → ∀ j, g j = 0) → (∀ j, d < j → Hgr j = ⊥) → (∀ j, d - 1 < j → Ggr j = ⊥) → ω ∈ Hgr 1 → (∀ j x, x ∈ Hgr j → x * ω ∈ Hgr (j + 1)) → (∀ j x, x ∈ Hgr j → iStar x ∈ Ggr j) → (∀ x : H, intX (iStar x) = intT (x * ω)) → (∀ j, j ≤ d → ∀ x ∈ Hgr j, (∀ y ∈ Hgr (d - j), intT (x * y) = 0) → x = 0) → (∀ j, j ≤ d - 1 → ∀ z ∈ Ggr j, (∀ w ∈ Ggr (d - 1 - j), intX (z * w) = 0) → z = 0) → (∀ j, 2 * j < d - 1 → ∀ x ∈ Hgr j, x * ω = 0 → x = 0) → (∀ j, 2 * j ≤ d - 1 → ∀ w ∈ Ggr j, ∃ y ∈ Hgr j, iStar y = w) → (∀ x : H, iStar x = 0 ↔ x * ω = 0) ∧ Nonempty ((H ⧸ mulKer ω) ≃ₐ[ℚ] iStar.range)) ∧ (∀ (n m : ℕ) (d1 d2 : ℚ), d1 ≠ 0 → d2 ≠ 0 → (∀ x : ProdProjRing n m, ∃ f : ℕ →₀ ProdProjRing n m, (∀ j, f j ∈ prodProjGr n m j) ∧ x = f.sum fun _ y => y) ∧ (∀ f : ℕ →₀ ProdProjRing n m, (∀ j, f j ∈ prodProjGr n m j) → (f.sum fun _ y => y) = 0 → ∀ j, f j = 0) ∧ (∀ j, n + m < j → prodProjGr n m j = ⊥) ∧ (∀ j x, x ∈ prodProjGr n m j → x * (d1 • prodProjH1 n m + d2 • prodProjH2 n m) ∈ prodProjGr n m (j + 1)) ∧ (∀ j, j ≤ n + m → ∀ x ∈ prodProjGr n m j, (∀ y ∈ prodProjGr n m (n + m - j), prodProjInt n m (x * y) = 0) → x = 0) ∧ (∀ j, 2 * j < n + m → ∀ x ∈ prodProjGr n m j, x * (d1 • prodProjH1 n m + d2 • prodProjH2 n m) = 0 → x = 0)) := by sorry

end OMA.S_mo_130369
