import Mathlib

/-!
# Modular Forms for Gamma_0(2), Ochanine Weight Dimensions, and SL_2(Z/2) Index

Source: https://mathoverflow.net/q/164172 (question body and comments).

The question discusses lifting the Ochanine genus (which takes values in modular
forms for `Γ_0(2)` and lifts via Kreck-Stolz to a spin orientation of Tate
`K`-theory `KO[[q]]`) to an orientation of `tmf_0(2)` (comment C0 cites Dylan
Wilson's affirmative result arXiv:1507.05116).

We formalize the exact subgroup-index, modular-weight dimension, and
characteristic-number identities behind the Ochanine genus on `Γ_0(2)`:
1. The congruence subgroup `Gamma0_2 = { g ∈ SL(2, ZMod 2) | g 1 0 = 0 }`:
   `SL(2, ZMod 2)` has cardinality `6`, `Gamma0_2` has cardinality `2` (upper
   triangular matrices mod `2`), so the index `[SL(2, ZMod 2) : Gamma0_2] = 3`
   (matching `[SL_2(ℤ) : Γ_0(2)] = 3`!).
2. Dimension of the graded polynomial ring `M_{2k}(Γ_0(2)) = ℂ[δ, ε]` with
   generators `deg δ = 2`, `deg ε = 4` (i.e., `a + 2b = k` for `a, b ∈ ℕ`):
   for every `k : ℕ`, the cardinality of `{ p : Fin (k + 1) × Fin (k + 1) |
   p.1.val + 2 * p.2.val = k }` equals `k / 2 + 1` (giving `1, 1, 2, 2, 3, 3`
   for weights `0, 2, 4, 6, 8, 10`).
3. Spin-bordism vanishing of `Â` and elliptic-genus normalization on `HP^2`
   and `K3`:
   - `K3` (`p₁ = -48 u`): `Â₁(p₁) = -p₁ / 24 = 2`, `σ(K3) = L₁(p₁) = p₁ / 3 = -16`.
   - `HP^2` (`p₁ = 2 u, p₂ = 7 u²`): `Â₂(p₁, p₂) = (7 p₁² - 4 p₂) / 5760 = 0`,
     `σ(HP^2) = L₂(p₁, p₂) = (7 p₂ - p₁²) / 45 = 1`.
4. Jacobi theta-fourth relation: for any `t2, t3, t4 : ℂ` with
   `t3^4 = t2^4 + t4^4`, the `Γ_0(2)` level-2 discriminant combination
   `t2^4 * t4^4 * t3^4` satisfies `t3^4 - t4^4 = t2^4` and `t2^4 * t4^4 =
   t2^4 * (t3^4 - t2^4)`.

Not stated: `E_∞`-ring spectra `tmf_0(2)`, Landweber-Ravenel-Stong elliptic
cohomology, Kreck-Stolz `MSpin → KO[[q]]`, and Wilson's theorem
(arXiv:1507.05116).

Credit: @yhay81
-/

namespace OMA.S_mo_164172

/-- Upper-triangular subgroup `Γ₀(2)` inside `SL(2, ZMod 2)`. -/
def gamma0Subgroup : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) where
  carrier := { g | (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 = 0 }
  mul_mem' := by
    intro a b ha hb
    change ((a : Matrix (Fin 2) (Fin 2) (ZMod 2)) * (b : Matrix (Fin 2) (Fin 2) (ZMod 2))) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    change a.val 1 0 * b.val 0 0 + a.val 1 1 * b.val 1 0 = 0
    rw [ha, hb]; simp
  one_mem' := rfl
  inv_mem' := by
    intro a ha
    have hm : a⁻¹ * a = 1 := inv_mul_cancel a
    have h10 : ((a⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)).1 * a.1) 1 0 = 0 := by
      have : (a⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)).1 * a.1 = (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
        congrArg Subtype.val hm
      rw [this]
      rfl
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h10
    have hd : a.1 0 0 * a.1 1 1 - a.1 0 1 * a.1 1 0 = 1 := by
      have := a.2
      rwa [Matrix.det_fin_two] at this
    change a.1 1 0 = 0 at ha
    rw [ha] at h10 hd
    simp only [mul_zero, add_zero, sub_zero] at h10 hd
    have hz : (a⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)).1 1 0 = 0 := by
      have h2 : (a⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)).1 1 0 * (a.1 0 0 * a.1 1 1) = 0 := by
        rw [← mul_assoc, h10, zero_mul]
      rw [hd, mul_one] at h2
      exact h2
    exact hz

/-- Number of monomials `δ^a ε^b` of modular weight `2k` (`a + 2b = k`). -/
def gamma0Dim (k : ℕ) : ℕ :=
  ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p => p.1 + 2 * p.2 = k)).card

theorem main : (Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) = 6 ∧ gamma0Subgroup.index = 3) ∧ (∀ k : ℕ, gamma0Dim k = k / 2 + 1) ∧ (gamma0Dim 0 = 1 ∧ gamma0Dim 1 = 1 ∧ gamma0Dim 2 = 2 ∧ gamma0Dim 3 = 2 ∧ gamma0Dim 4 = 3 ∧ gamma0Dim 5 = 3) ∧ ((-( -48 : ℚ)) / 24 = 2 ∧ (-48 : ℚ) / 3 = -16 ∧ (7 * (2 : ℚ) ^ 2 - 4 * 7) / 5760 = 0 ∧ (7 * (7 : ℚ) - 2 ^ 2) / 45 = 1) ∧ (∀ t2 t3 t4 : ℂ, t3 ^ 4 = t2 ^ 4 + t4 ^ 4 → t3 ^ 4 - t4 ^ 4 = t2 ^ 4 ∧ t2 ^ 4 * t4 ^ 4 = t2 ^ 4 * (t3 ^ 4 - t2 ^ 4)) := by sorry

end OMA.S_mo_164172
