import OMAStatements.S_mo_264933
import Mathlib

open OMA.S_mo_264933
open scoped commutatorElement

theorem OMA.solution : type_of% @OMA.S_mo_264933.main := by
  intro G _ k
  have hchar : ∀ n : ℕ, ∀ φ : G ≃* G, (lcs G n).map φ.toMonoidHom = lcs G n := by
    intro n
    induction n with
    | zero =>
        intro φ
        change (⊤ : Subgroup G).map φ.toMonoidHom = ⊤
        rw [Subgroup.map_top_of_surjective φ.toMonoidHom φ.surjective]
    | succ n ih =>
        intro φ
        change ⁅lcs G n, (⊤ : Subgroup G)⁆.map φ.toMonoidHom = ⁅lcs G n, (⊤ : Subgroup G)⁆
        rw [Subgroup.map_commutator, ih φ,
          Subgroup.map_top_of_surjective φ.toMonoidHom φ.surjective]
  have hnorm_lcs : ∀ n : ℕ, (lcs G n).Normal := by
    intro n
    refine ⟨fun x hx g => ?_⟩
    have := hchar n (MulAut.conj g)
    have hmem : (MulAut.conj g) x ∈ (lcs G n).map (MulAut.conj g).toMonoidHom :=
      ⟨x, hx, rfl⟩
    rw [this] at hmem
    exact hmem
  have hdesc : ∀ n : ℕ, lcs G (n + 1) ≤ lcs G n := by
    intro n
    change ⁅lcs G n, (⊤ : Subgroup G)⁆ ≤ lcs G n
    rw [Subgroup.commutator_le]
    intro a ha b _
    have := hnorm_lcs n
    have hc : a * (b * a⁻¹ * b⁻¹) = ⁅a, b⁆ := by
      simp [commutatorElement_def, mul_assoc]
    rw [← hc]
    exact (lcs G n).mul_mem ha ((hnorm_lcs n).conj_mem a⁻¹ ((lcs G n).inv_mem ha) b)
  refine ⟨hchar k, hdesc, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun φ hφ ψ g => ?_⟩
    change g⁻¹ * (ψ * φ * ψ⁻¹) g ∈ lcs G k
    have hmem : (ψ⁻¹ g)⁻¹ * φ (ψ⁻¹ g) ∈ lcs G k := hφ (ψ⁻¹ g)
    have hmap : ψ ((ψ⁻¹ g)⁻¹ * φ (ψ⁻¹ g)) ∈ (lcs G k).map ψ.toMonoidHom :=
      ⟨_, hmem, rfl⟩
    rw [hchar k ψ] at hmap
    have heq : ψ ((ψ⁻¹ g)⁻¹ * φ (ψ⁻¹ g)) = g⁻¹ * (ψ * φ * ψ⁻¹) g := by
      rw [map_mul, map_inv, show ψ (ψ⁻¹ g) = g from ψ.apply_symm_apply g]
      rfl
    rw [← heq]
    exact hmap
  · intro φ hφ g
    exact hdesc k (hφ g)
  · ext φ
    simp [johnsonSubgroup, lcs]
  · intro φ hφ g
    have hcomm : g⁻¹ * φ g ∈ commutator G := by
      have h1 : g⁻¹ * φ g ∈ lcs G 1 := hφ g
      change g⁻¹ * φ g ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ at h1
      exact h1
    have hq : Abelianization.of (g⁻¹ * φ g) = 1 :=
      (Abelianization.ker_of G ▸ hcomm : g⁻¹ * φ g ∈ (Abelianization.of : G →* Abelianization G).ker)
    rw [map_mul, map_inv] at hq
    exact (eq_of_inv_mul_eq_one hq).symm
