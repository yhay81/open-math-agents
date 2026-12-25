import Mathlib

/-!
# Homotopy excision, Blakers-Massey critical group, and Freudenthal suspension range

Source: https://mathoverflow.net/q/262207 (answer A1, citing Blakers-Massey III (1953) on the
algebraic determination of the critical group via the generalized Whitehead product
`π_m(A, C) ⊗ π_n(B, C) → π_{m+n-1}(X; A, B)`).

Formalized faithfully (exact algebraic triad homotopy sequence mechanism, with connectivity
parameters shifted as `m' = m + 1`, `n' = n + 1` so `m' + n' - 1 = m + n + 1` definitionally):
1. Triad exact sequence deduction: for a sequence of abelian groups / `ℤ`-modules representing
   `π_{q+1}(X; A, B) --δ--> π_q(A, C) --exc--> π_q(X, B) --j--> π_q(X; A, B)`,
   if `π_q(X; A, B)` is trivial (`Subsingleton`) for all `q ≤ m + n + 1`, then
   `exc q` is bijective for all `q < m + n + 1` and surjective for `q = m + n + 1`.
2. Critical group quotient (Blakers-Massey III): if `w : A0 ⊗[ℤ] B0 ≃ₗ[ℤ] π_{m+n+2}(X; A, B)`
   is an isomorphism onto the critical triad group and `π_{m+n+1}(X; A, B)` is trivial, then
   `exc (m + n + 1)` is surjective, its kernel equals `LinearMap.range (δ (m + n + 1) ∘ₗ w)`,
   and `π_{m+n+1}(X, B)` is isomorphic to `π_{m+n+1}(A, C) ⧸ LinearMap.range (δ (m + n + 1) ∘ₗ w)`.
3. Freudenthal suspension specialization: when `m = k` and `n = k + 1` (for `(k + 1)`-connected
   cones `C₊X, C₋X`), `exc q` is bijective for `q ≤ 2k + 1` (i.e., `q < 2k + 2`) and surjective
   for `q = 2k + 2`, with critical triad group `π_{2k+3}(X; A, B)` governed by `A0 ⊗[ℤ] B0`.

Not formalized: construction of the topological homotopy triad groups `π_q(X; A, B)` or the
geometric proof of the Blakers-Massey connectivity theorem.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_262207

open TensorProduct

theorem main :
    ∀ {m n : ℕ}
      (relAC relXB triad : ℕ → Type u)
      [∀ q, AddCommGroup (relAC q)] [∀ q, AddCommGroup (relXB q)] [∀ q, AddCommGroup (triad q)]
      (exc : ∀ q, relAC q →ₗ[ℤ] relXB q)
      (jmap : ∀ q, relXB q →ₗ[ℤ] triad q)
      (bdry : ∀ q, triad (q + 1) →ₗ[ℤ] relAC q)
      (_hex1 : ∀ q, Function.Exact (bdry q) (exc q))
      (_hex2 : ∀ q, Function.Exact (exc q) (jmap q))
      (_hconn : ∀ q, q ≤ m + n + 1 → Subsingleton (triad q))
      {A0 B0 : Type u} [AddCommGroup A0] [AddCommGroup B0]
      (w : (A0 ⊗[ℤ] B0) ≃ₗ[ℤ] triad (m + n + 2)),
      (∀ q, q < m + n + 1 → Function.Bijective (exc q)) ∧
      Function.Surjective (exc (m + n + 1)) ∧
      LinearMap.ker (exc (m + n + 1)) = LinearMap.range ((bdry (m + n + 1)).comp w.toLinearMap) ∧
      Nonempty ((relAC (m + n + 1) ⧸ LinearMap.range ((bdry (m + n + 1)).comp w.toLinearMap)) ≃ₗ[ℤ]
        relXB (m + n + 1)) ∧
      (∀ k : ℕ, m = k → n = k + 1 →
        (∀ q, q < 2 * k + 2 → Function.Bijective (exc q)) ∧
        Function.Surjective (exc (2 * k + 2))) := by sorry

end OMA.S_mo_262207
