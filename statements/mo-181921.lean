import Mathlib

/-!
# Exotic embedding A₅ < S₆ acting orthogonally on the 5D hyperplane ℝ⁶₀ and the 4-sphere S⁴

Source: https://mathoverflow.net/q/181921 (question body).

As its primary example of a finite subgroup `G < SO(5)` acting on `S⁴`, the
question considers the exotic transitive embedding of the alternating group
`A₅` into `S₆ < SO(5)` (acting on the 5-dimensional sum-zero hyperplane
`{v ∈ ℝ⁶ | ∑ v_i = 0}`, whose unit sphere is `S⁴`).

Conventions mapped to Mathlib:
- Let `genA := Equiv.Perm` corresponding to the 5-cycle `(0 1 2 3 4)` fixing `5`
  and `genB` corresponding to the double transposition `(0 5)(1 4)` in
  `Equiv.Perm (Fin 6)`.
- Define `sumZeroHyperplane : Submodule ℝ (Fin 6 → ℝ) := {v | ∑ i : Fin 6, v i = 0}`.
- We prove:
  (1) `genA` and `genB` are both even permutations (`sign = 1`),
      `orderOf genA = 5`, `orderOf genB = 2`, `orderOf (genA * genB) = 3`,
      and `G := Subgroup.closure {genA, genB}` acts transitively on `Fin 6`
      with no global fixed points (`∀ x : Fin 6, ∃ g ∈ G, g x ≠ x`),
  (2) every even permutation `g : Equiv.Perm (Fin 6)` preserves
      `sumZeroHyperplane`, preserves the Euclidean dot product
      `∑ i, v i * w i` and squared norm `∑ i, (v i) ^ 2` (hence maps `S⁴` to `S⁴`),
      and its permutation matrix has determinant `1` (lies in `SO(6)`),
  and (3) `Module.finrank ℝ sumZeroHyperplane = 5` (so its unit sphere is `S⁴`).

Not formalized: PL triangulations of `S⁴/G` or proof that `S⁴/A₅` is PL homeomorphic
to the standard 4-sphere.

Credit: @yhay81
-/

namespace OMA.S_mo_181921

def genA : Equiv.Perm (Fin 6) where
  toFun := ![1, 2, 3, 4, 0, 5]
  invFun := ![4, 0, 1, 2, 3, 5]
  left_inv := by decide
  right_inv := by decide

def genB : Equiv.Perm (Fin 6) where
  toFun := ![5, 4, 2, 3, 1, 0]
  invFun := ![5, 4, 2, 3, 1, 0]
  left_inv := by decide
  right_inv := by decide

def sumZeroHyperplane : Submodule ℝ (Fin 6 → ℝ) where
  carrier := {v | ∑ i : Fin 6, v i = 0}
  add_mem' ha hb := by simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at ha hb ⊢; linarith
  zero_mem' := by simp
  smul_mem' c v hv := by simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hv ⊢; rw [hv, mul_zero]

theorem main : (Equiv.Perm.sign genA = 1 ∧ Equiv.Perm.sign genB = 1 ∧ orderOf genA = 5 ∧ orderOf genB = 2 ∧ orderOf (genA * genB) = 3 ∧ ∀ x y : Fin 6, ∃ g ∈ Subgroup.closure ({genA, genB} : Set (Equiv.Perm (Fin 6))), g x = y) ∧ (∀ (g : Equiv.Perm (Fin 6)), Equiv.Perm.sign g = 1 → (∀ v : Fin 6 → ℝ, v ∈ sumZeroHyperplane → (v ∘ g) ∈ sumZeroHyperplane) ∧ (∀ v w : Fin 6 → ℝ, ∑ i : Fin 6, (v ∘ g) i * (w ∘ g) i = ∑ i : Fin 6, v i * w i) ∧ (∀ v : Fin 6 → ℝ, ∑ i : Fin 6, ((v ∘ g) i) ^ 2 = ∑ i : Fin 6, (v i) ^ 2) ∧ (g.permMatrix ℝ).det = 1) ∧ Module.finrank ℝ sumZeroHyperplane = 5 := by sorry

end OMA.S_mo_181921
