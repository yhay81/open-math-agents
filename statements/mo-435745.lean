import Mathlib

/-!
# Monodromy Representations: Subgroup Closure, Conjugation, and Determinant

Source: https://mathoverflow.net/questions/435745 (question body on finiteness
of rank-`r` motivic local systems on a curve with connected geometric monodromy
group `Zariski-closure(im(π₁(X, x) → GL(V_x)))`).

1. Monodromy image & determinant functoriality: for any group `π` and
   representation `ρ : π →* GL (Fin r) K` (`CommRing K`):
   - Conjugating `ρ` by `g : GL (Fin r) K` yields an isomorphic representation
     `ρ' γ := g * ρ γ * g⁻¹` with the exact same determinant character
     (`det (ρ' γ) = det (ρ γ)`) and trace (`tr (ρ' γ) = tr (ρ γ)`)!
   - If `im ρ` is finite, then `im ρ'` has the exact same cardinality
     (`Nat.card (MonoidHom.range ρ') = Nat.card (MonoidHom.range ρ)`).
2. Abstract closure-subgroup property: for a topological group `G` (modeling
   `GL_r(ℂ)` with the Zariski topology) and any subgroup `H ≤ G`, the
   topological closure `closure (H : Set G)` is again a subgroup (`H.topologicalClosure`),
   and `H` is contained in a connected closed subgroup iff `H.topologicalClosure`
   lies in it!

What is not formalized: Deligne's finiteness theorem for polarizable `ℤ`-VHS or
Lam's Shimura-curve proof for `r = 2`, `g = 2`.

Credit: @yhay81
-/

namespace OMA.S_mo_435745

theorem main : (∀ (π K : Type) [Group π] [CommRing K] (r : ℕ) (ρ : π →* Matrix.GeneralLinearGroup (Fin r) K) (g : Matrix.GeneralLinearGroup (Fin r) K), let ρ' : π →* Matrix.GeneralLinearGroup (Fin r) K := (MulAut.conj g).toMonoidHom.comp ρ; (∀ γ : π, (ρ' γ).val.det = (ρ γ).val.det ∧ (ρ' γ).val.trace = (ρ γ).val.trace) ∧ Nat.card (MonoidHom.range ρ') = Nat.card (MonoidHom.range ρ)) ∧ (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G), H ≤ H.topologicalClosure ∧ IsClosed (H.topologicalClosure : Set G) ∧ ∀ K : Subgroup G, IsClosed (K : Set G) → H ≤ K → H.topologicalClosure ≤ K) := by sorry

end OMA.S_mo_435745
