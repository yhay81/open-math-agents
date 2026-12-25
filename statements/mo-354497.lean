import Mathlib

/-!
# Mapping Torus, Twisted Strips, and Radial Liouville Vector Field

Source: https://mathoverflow.net/q/354497
Claim lives in the question body of MathOverflow #354497 (SFT compactness
for Floer cohomology `HF*(φ)` of a symplectomorphism `φ`, relating
`φ`-twisted strips `u(s, t + 1) = φ(u(s, t))` with horizontal sections of
the mapping torus `M_φ`, asymptotic fixed points `x_± ∈ Fix(φ)`, and a
contact-type hypersurface `S`).

Conventions mapped to Mathlib:
- Mapping torus `MappingTorus M φ` as `Quotient` of `M × ℝ` by the `ℤ`-action
  `k • (x, t) = (φ^k x, t - k)`.
- Standard symplectic form `stdSymp` and radial Liouville vector field
  `liouvilleVec p = (1/2) • p` on `(Fin n → ℝ) × (Fin n → ℝ)`.
- `Matrix.det` for nondegenerate linear symplectomorphisms (`1 ∉ spec(A)`).

We prove:
1. On the mapping torus `M_φ = (M × ℝ) / ℤ` (for any bijection `φ : Equiv.Perm M`),
   every fiber `x ↦ [(x, t₀)]` is injective, and the shift satisfies
   `[(φ x, t)] = [(x, t + 1)]`.
2. Any `φ`-twisted strip `u : ℝ → ℝ → M` (`∀ s t, u s (t + 1) = φ (u s t)`)
   induces a well-defined `1`-periodic horizontal section `t ↦ [(u s t, t)]`
   of the mapping torus projection `M_φ → ℝ / ℤ`, and any constant-in-`t`
   asymptotic limit `x` satisfies `x ∈ Function.fixedPoints φ`.
3. On `ℝ^{2n}`, the radial Liouville vector field `Z(p) = (1/2) • p` has
   primitive 1-form `λ_p(v) = stdSymp (Z p) v` satisfying
   `λ_p(v) - λ_v(p) = stdSymp p v` (i.e. `dλ = ω₀`), and is strictly outward
   transverse to every sphere `‖p‖² = r²` (`r > 0`).
4. For any matrix `A : Matrix (Fin d) (Fin d) ℝ`, `1` is not an eigenvalue
   (`(A - 1).det ≠ 0`) if and only if `0` is the unique fixed point of `A`.

Not stated here: SFT compactness for pseudoholomorphic curves with neck-stretching
along a contact hypersurface `S`.

Credit: @yhay81
-/

namespace OMA.S_mo_354497

universe u

/-- Mapping-torus equivalence relation `(x, t) ~ (φ^k x, t + k)` on `M × ℝ`. -/
def mtSetoid {M : Type u} (φ : Equiv.Perm M) : Setoid (M × ℝ) where
  r a b := ∃ k : ℤ, (φ ^ k) a.1 = b.1 ∧ a.2 + (k : ℝ) = b.2
  iseqv :=
    ⟨fun a => ⟨0, by simp, by simp⟩,
     fun ⟨k, h1, h2⟩ => ⟨-k, by rw [← h1]; simp [← Equiv.Perm.mul_apply], by push_cast; linarith⟩,
     fun ⟨k1, h1, h2⟩ ⟨k2, h3, h4⟩ =>
       ⟨k2 + k1, by rw [zpow_add, Equiv.Perm.mul_apply, h1, h3], by push_cast; linarith⟩⟩

/-- Mapping torus `M_φ = (M × ℝ) / ℤ`. -/
def MappingTorus {M : Type u} (φ : Equiv.Perm M) : Type u := Quotient (mtSetoid φ)

/-- Standard symplectic form on `ℝ^{2n} = (Fin n → ℝ) × (Fin n → ℝ)`. -/
def stdSymp {n : ℕ} (u v : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  ∑ i : Fin n, (u.1 i * v.2 i - u.2 i * v.1 i)

/-- Radial Liouville 1-form `λ_p(v) = (1/2) ω₀(p, v)`. -/
noncomputable def liouvilleForm {n : ℕ} (p v : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * stdSymp p v

theorem main : (∀ (M : Type u) (φ : Equiv.Perm M) (t0 : ℝ), Function.Injective (fun x : M => (Quotient.mk (mtSetoid φ) (x, t0) : MappingTorus φ)) ∧ ∀ (x : M) (t : ℝ), Quotient.mk (mtSetoid φ) (φ x, t + 1) = Quotient.mk (mtSetoid φ) (x, t)) ∧ (∀ (M : Type u) (φ : Equiv.Perm M) (u : ℝ → ℝ → M), (∀ s t, u s (t + 1) = φ (u s t)) → (∀ s t, Quotient.mk (mtSetoid φ) (u s (t + 1), t + 1) = Quotient.mk (mtSetoid φ) (u s t, t)) ∧ (∀ x : M, (∀ t, u 0 t = x) → φ x = x)) ∧ (∀ (n : ℕ) (p v : (Fin n → ℝ) × (Fin n → ℝ)), liouvilleForm p v - liouvilleForm v p = stdSymp p v ∧ (p ≠ 0 → 0 < ∑ i : Fin n, (((1 / 2 : ℝ) * p.1 i) * p.1 i + ((1 / 2 : ℝ) * p.2 i) * p.2 i))) ∧ (∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ), (A - 1).det ≠ 0 ↔ ∀ v : Fin d → ℝ, A.mulVec v = v → v = 0) := by sorry

end OMA.S_mo_354497
