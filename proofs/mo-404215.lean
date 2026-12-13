import OMAStatements.S_mo_404215
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Index

open OMA.S_mo_404215

theorem OMA.solution : type_of% @OMA.S_mo_404215.main := by
  classical
  intro G _ N hN hidx
  have hInnNormal : (innSubgroup N).Normal := {
    conj_mem := by
      rintro _ ⟨n, rfl⟩ φ
      refine ⟨φ n, ?_⟩
      apply MulEquiv.ext
      intro x
      simp [MulAut.conj_apply, MulAut.mul_apply, map_mul, map_inv]
  }
  refine ⟨hInnNormal, ?_⟩
  have hcard : Nat.card (G ⧸ N) = 2 := hidx
  have hfin : Finite (G ⧸ N) := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  have hfcard : Fintype.card (G ⧸ N) = 2 := by
    rw [← Nat.card_eq_fintype_card, hcard]
  have htwo : ∀ a b : G ⧸ N, a ≠ 1 → b ≠ 1 → a = b := by
    intro a b ha hb
    by_contra hne
    have h3 : ({(1 : G ⧸ N), a, b} : Finset (G ⧸ N)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne]
      · simp [ha.symm, hb.symm]
    have hle : ({(1 : G ⧸ N), a, b} : Finset (G ⧸ N)).card ≤ Fintype.card (G ⧸ N) :=
      Finset.card_le_univ _
    omega
  have hmk_one : ∀ g : G, (g : G ⧸ N) = 1 ↔ g ∈ N := by
    intro g
    have h1 : (g : G ⧸ N) = ((1 : G) : G ⧸ N) ↔ g⁻¹ * 1 ∈ N := QuotientGroup.eq
    simpa using h1
  intro g₁ g₂ hg₁ hg₂
  have hq₁_ne : (g₁ : G ⧸ N) ≠ 1 := fun h => hg₁ ((hmk_one g₁).mp h)
  have hq₂_ne : (g₂ : G ⧸ N) ≠ 1 := fun h => hg₂ ((hmk_one g₂).mp h)
  have hq_eq : (g₁ : G ⧸ N) = (g₂ : G ⧸ N) := htwo _ _ hq₁_ne hq₂_ne
  have hg12 : g₁⁻¹ * g₂ ∈ N := QuotientGroup.eq.mp hq_eq
  have hg1sq : g₁ ^ 2 ∈ N := by
    have hpow : (g₁ : G ⧸ N) ^ 2 = 1 := by
      by_contra hne
      have heq : (g₁ : G ⧸ N) ^ 2 = (g₁ : G ⧸ N) := htwo _ _ hne hq₁_ne
      rw [sq] at heq
      exact hq₁_ne (mul_left_cancel (heq.trans (mul_one _).symm))
    rw [← QuotientGroup.mk_pow] at hpow
    exact (hmk_one (g₁ ^ 2)).mp hpow
  refine ⟨hg1sq, hg12, ?_, ?_⟩
  · rw [QuotientGroup.eq]
    refine ⟨⟨g₁⁻¹ * g₂, hg12⟩, ?_⟩
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    change (g₁⁻¹ * g₂) * x.1 * (g₁⁻¹ * g₂)⁻¹ = g₁⁻¹ * (g₂ * x.1 * g₂⁻¹) * g₁
    simp [mul_assoc]
  · rw [← QuotientGroup.mk_pow]
    have h1 : ((conjOn N g₁ ^ 2 : MulAut N) : MulAut N ⧸ innSubgroup N) =
        ((1 : MulAut N) : MulAut N ⧸ innSubgroup N) := by
      rw [QuotientGroup.eq]
      have hmem : conjOn N g₁ ^ 2 ∈ innSubgroup N := by
        refine ⟨⟨g₁ ^ 2, hg1sq⟩, ?_⟩
        apply MulEquiv.ext
        intro x
        apply Subtype.ext
        change g₁ ^ 2 * x.1 * (g₁ ^ 2)⁻¹ = g₁ * (g₁ * x.1 * g₁⁻¹) * g₁⁻¹
        simp [sq, mul_assoc]
      simpa using (innSubgroup N).inv_mem hmem
    exact h1
