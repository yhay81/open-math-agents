import OMAStatements.S_mo_56267
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Proof of Euler characteristic identities for exact six-term cyclic sequences

For finite abelian groups, Lagrange's theorem and the first isomorphism theorem give
`Nat.card G = Nat.card f.ker * Nat.card f.range` for each homomorphism `f`.
Substituting `f_i.range = f_{i+1}.ker` yields identical six-factor products on both sides.
For finite-dimensional vector spaces, rank-nullity gives
`finrank V_i = finrank (range g_i) + finrank (ker g_i)`, and substituting exactness cancels
the six terms identically.
-/

namespace OMA.S_mo_56267_Proof

private lemma card_eq_ker_mul_range {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) :
    Nat.card G = Nat.card f.ker * Nat.card f.range := by
  have h1 : f.ker.index * Nat.card f.ker = Nat.card G := f.ker.index_mul_card
  have h2 : f.ker.index = Nat.card (G ⧸ f.ker) := AddSubgroup.index_eq_card f.ker
  have h3 : Nat.card (G ⧸ f.ker) = Nat.card f.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv
  rw [← h1, h2, h3, mul_comm]

end OMA.S_mo_56267_Proof

theorem OMA.solution : type_of% @OMA.S_mo_56267.main := by
  constructor
  · intro A₀ A₁ A₂ A₃ A₄ A₅ _ _ _ _ _ _ _ _ _ _ _ _ f₀ f₁ f₂ f₃ f₄ f₅ h0 h1 h2 h3 h4 h5
    have c0 := OMA.S_mo_56267_Proof.card_eq_ker_mul_range f₀
    have c1 := OMA.S_mo_56267_Proof.card_eq_ker_mul_range f₁
    have c2 := OMA.S_mo_56267_Proof.card_eq_ker_mul_range f₂
    have c3 := OMA.S_mo_56267_Proof.card_eq_ker_mul_range f₃
    have c4 := OMA.S_mo_56267_Proof.card_eq_ker_mul_range f₄
    have c5 := OMA.S_mo_56267_Proof.card_eq_ker_mul_range f₅
    rw [c0, c1, c2, c3, c4, c5, ← h0, ← h1, ← h2, ← h3, ← h4, ← h5]
    ring
  · intro k _ V₀ V₁ V₂ V₃ V₄ V₅ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g₀ g₁ g₂ g₃ g₄ g₅
      h0 h1 h2 h3 h4 h5
    have r0 := LinearMap.finrank_range_add_finrank_ker g₀
    have r1 := LinearMap.finrank_range_add_finrank_ker g₁
    have r2 := LinearMap.finrank_range_add_finrank_ker g₂
    have r3 := LinearMap.finrank_range_add_finrank_ker g₃
    have r4 := LinearMap.finrank_range_add_finrank_ker g₄
    have r5 := LinearMap.finrank_range_add_finrank_ker g₅
    rw [← r0, ← r1, ← r2, ← r3, ← r4, ← r5, ← h0, ← h1, ← h2, ← h3, ← h4, ← h5]
    ring
