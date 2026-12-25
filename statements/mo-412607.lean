import Mathlib

/-!
# Locally Symmetric Spaces: Point Stabilizer `Γ ∩ K` and Cartan Involution

Source: https://mathoverflow.net/questions/412607 (question body on the locally
symmetric space `X := Γ \ (G(ℝ)⁺ / K)` and real algebraic structures).

1. Basepoint stabilizer in `Γ \ (G / K)`: for any group `G` and subgroups
   `Γ, K ≤ G`, the left action of `Γ` on `G ⧸ K` has stabilizer at `1 K`
   precisely `Γ ∩ K` (`∀ γ : Γ, γ • (1 : G ⧸ K) = 1 ↔ (γ : G) ∈ K`).
2. Cartan involution on `GL_n(ℝ)`: `θ(M) := (Mᵀ)⁻¹` is an involutive group
   automorphism of `GL (Fin n) ℝ` (`θ (θ M) = M`, `θ (M * N) = θ M * θ N`),
   whose fixed subgroup `{M | θ M = M}` is precisely the orthogonal group
   `O_n(ℝ) := {M | Mᵀ * M = 1}`!

What is not formalized: constructing a natural real algebraic structure on
non-Hermitian locally symmetric spaces `Γ \ (G(ℝ)⁺ / K)`.

Credit: @yhay81
-/

namespace OMA.S_mo_412607

theorem main : (∀ (G : Type) [Group G] (Γ K : Subgroup G) (γ : Γ), (γ : G) • (QuotientGroup.mk (1 : G) : G ⧸ K) = QuotientGroup.mk (1 : G) ↔ (γ : G) ∈ K) ∧ (∀ n : ℕ, let θ : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ := fun M ↦ ⟨M.inv.transpose, M.val.transpose, by rw [← Matrix.transpose_mul, M.val_inv, Matrix.transpose_one], by rw [← Matrix.transpose_mul, M.inv_val, Matrix.transpose_one]⟩; (∀ M, θ (θ M) = M) ∧ (∀ M N, θ (M * N) = θ M * θ N) ∧ (∀ M, θ M = M ↔ M.val.transpose * M.val = 1)) := by sorry

end OMA.S_mo_412607
