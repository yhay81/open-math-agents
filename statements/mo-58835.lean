import Mathlib

/-!
# Canonical Z_p-Integral Lattice Structure in Q_p^n and p-Power Spanning

Source: https://mathoverflow.net/q/58835 (question body and comment C0).

The question asks about Wintenberger's structures (comment C0 explains that
these are canonical `ℤ_p`-integral structures on de Rham cohomology over the
ring of Witt vectors `W(k)` of a perfect field of characteristic `p`).

We formalize the foundational `p`-adic integral lattice theory for any prime
`p` in `ℚ_[p]` (`Padic p`) and `ℚ_[p]^n`:
1. The standard `ℤ_[p]`-integral lattice
   `intLattice p n = { v : Fin n → ℚ_[p] | ∀ i, ‖v i‖ ≤ 1 }` is a
   `Submodule ℤ_[p] (Fin n → ℚ_[p])` (closed under `0`, `+`, `-`, and
   `ℤ_[p]`-scalar multiplication).
2. `p`-contraction: multiplication by `(p : ℚ_[p])` strictly scales the norm
   by `p⁻¹` (`‖(p : ℚ_[p]) * x‖ = (p : ℝ)⁻¹ * ‖x‖`), satisfies
   `‖(p : ℚ_[p])‖ < 1`, and maps `intLattice p n` into itself.
3. Rational spanning (integrality up to inverting `p`): for every vector
   `v : Fin n → ℚ_[p]`, there exists `k : ℕ` such that
   `(p : ℚ_[p]) ^ k • v ∈ intLattice p n` (so `intLattice p n ⊗_{ℤ_p} ℚ_p = ℚ_p^n`!).

Not stated: Witt vectors `W(k)`, de Rham cohomology of smooth proper schemes
over `W(k)`, and Wintenberger's crystalline/integral structures.

Credit: @yhay81
-/

namespace OMA.S_mo_58835

/-- Standard `ℤ_[p]`-integral lattice `{ v ∈ ℚ_[p]^n | ∀ i, ‖v i‖ ≤ 1 }`. -/
def intLattice (p : ℕ) [Fact p.Prime] (n : ℕ) : Submodule (PadicInt p) (Fin n → Padic p) where
  carrier := { v | ∀ i : Fin n, ‖v i‖ ≤ 1 }
  add_mem' {u v} hu hv i := by
    calc ‖u i + v i‖ ≤ max ‖u i‖ ‖v i‖ := Padic.nonarchimedean (u i) (v i)
      _ ≤ 1 := max_le (hu i) (hv i)
  zero_mem' i := by simp
  smul_mem' c {v} hv i := by
    change ‖(c : Padic p) * v i‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ (PadicInt.norm_le_one c) (norm_nonneg _) (hv i)

theorem main : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), (∀ x : Padic p, ‖(p : Padic p) * x‖ = (p : ℝ)⁻¹ * ‖x‖) ∧ ‖(p : Padic p)‖ < 1 ∧ (∀ v : Fin n → Padic p, v ∈ intLattice p n → (fun i => (p : Padic p) * v i) ∈ intLattice p n) ∧ (∀ v : Fin n → Padic p, ∃ k : ℕ, (fun i => (p : Padic p) ^ k * v i) ∈ intLattice p n) := by sorry

end OMA.S_mo_58835
