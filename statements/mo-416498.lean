import Mathlib

/-!
# Symmetric-Group Stabilization, Block-Sum Conjugacy, and Sign Surjectivity (Barratt-Priddy)

Source: https://mathoverflow.net/q/416498 (question body and comments).

The question discusses the Barratt-Priddy theorem
`H_*(Σ_∞) ≅ H_*(Ω_0^∞ S^∞)` and the Barratt-Priddy-Quillen equivalence
`BΣ_∞^+ ≃ Ω_0^∞ S^∞` relating the stable homology of symmetric groups to the
algebraic `K`-theory of finite sets.

We formalize the foundational group-theoretic and `E_∞`-structure theorems on
the family of symmetric groups `Equiv.Perm (Fin n)`:
1. Stabilization embedding `stabEmb n : Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n + 1))`
   (extending a permutation by fixing `Fin.last n`) is an injective group
   homomorphism fixing the new point.
2. Block-sum homomorphism
   `blockSum m n : Equiv.Perm (Fin m) × Equiv.Perm (Fin n) →* Equiv.Perm (Fin (m + n))`
   (via `finSumFinEquiv` and `Equiv.Perm.sumCongr`) is an injective group
   homomorphism.
3. Homotopy commutativity of the block-sum pairing (the `BΣ_∞` symmetric
   monoidal twist): there exists a fixed permutation
   `t : Equiv.Perm (Fin (m + n))` (independent of `σ, τ`!) such that for all
   `σ : Equiv.Perm (Fin m)` and `τ : Equiv.Perm (Fin n)`,
   `t * blockSum m n (σ, τ) * t⁻¹ = blockSum n m (τ, σ)` (as maps via
   `Equiv.cast (congrArg Fin (add_comm m n))`).
4. Cardinality `Fintype.card (Equiv.Perm (Fin n)) = n.factorial` and
   surjectivity of `Equiv.Perm.sign : Equiv.Perm (Fin n) →* ℤˣ` for `2 ≤ n`.

Not stated: group homology `H_*(Σ_∞)`, Quillen's `+`-construction, infinite loop
space `Ω_0^∞ S^∞`, and the Barratt-Priddy-Quillen theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_416498

/-- Stabilization embedding `Σ_n ↪ Σ_{n+1}` fixing `Fin.last n`. -/
noncomputable def stabEmb (n : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n + 1)) where
  toFun σ := Equiv.Perm.extendDomain σ
    (Equiv.ofBijective (fun i : Fin n => (⟨i.castSucc, Fin.castSucc_ne_last i⟩ : { x : Fin (n + 1) // x ≠ Fin.last n })) (by
      constructor
      · intro i j h
        exact Fin.castSucc_injective n (congrArg Subtype.val h)
      · rintro ⟨x, hx⟩
        exact ⟨x.castPred hx, Subtype.ext (Fin.castSucc_castPred x hx)⟩))
  map_one' := by simp [Equiv.Perm.extendDomain_one]
  map_mul' σ τ := by simp [Equiv.Perm.extendDomain_mul]

/-- Block-sum homomorphism `Σ_m × Σ_n → Σ_{m+n}` via `finSumFinEquiv`. -/
def blockSum (m n : ℕ) : Equiv.Perm (Fin m) × Equiv.Perm (Fin n) →* Equiv.Perm (Fin (m + n)) where
  toFun p := finSumFinEquiv.symm.trans ((Equiv.sumCongr p.1 p.2).trans finSumFinEquiv)
  map_one' := by ext x; simp
  map_mul' p q := by
    ext x
    simp only [Equiv.Perm.mul_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    cases finSumFinEquiv.symm x <;> rfl

theorem main : (∀ n : ℕ, Function.Injective (stabEmb n) ∧ ∀ σ : Equiv.Perm (Fin n), stabEmb n σ (Fin.last n) = Fin.last n) ∧ (∀ m n : ℕ, Function.Injective (blockSum m n)) ∧ (∀ m n : ℕ, ∃ t : Fin (m + n) ≃ Fin (n + m), ∀ (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) (x : Fin (m + n)), t (blockSum m n (σ, τ) x) = blockSum n m (τ, σ) (t x)) ∧ (∀ n : ℕ, Fintype.card (Equiv.Perm (Fin n)) = n.factorial ∧ (2 ≤ n → Function.Surjective (Equiv.Perm.sign : Equiv.Perm (Fin n) →* ℤˣ))) := by sorry

end OMA.S_mo_416498
