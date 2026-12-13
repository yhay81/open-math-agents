import OMAStatements.S_mo_278118
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block

namespace OMA.P_mo_278118

open OMA.S_mo_278118

private lemma borel_transvection {K : Type} [Field K] {n : ℕ}
    (hn : 0 < n) (j : Fin n) (hj : j ≠ ⟨0, hn⟩) :
    isBorel ((1 : Matrix (Fin n) (Fin n) K) + Matrix.single ⟨0, hn⟩ j (1 : K)) := by
  let E : Matrix (Fin n) (Fin n) K := 1 + Matrix.single ⟨0, hn⟩ j (1 : K)
  have hup : E.BlockTriangular id := by
    intro a b hab
    change (1 : Matrix (Fin n) (Fin n) K) a b + Matrix.single ⟨0, hn⟩ j (1 : K) a b = 0
    have hne : a ≠ b := ne_of_gt hab
    have h0 : a ≠ ⟨0, hn⟩ := by
      intro ha
      have hlt : b.val < a.val := hab
      rw [ha] at hlt
      exact Nat.not_lt_zero b.val hlt
    simp [Matrix.one_apply_ne hne, h0.symm]
  refine ⟨?_, ?_⟩
  · have hdet : E.det = 1 := by
      rw [Matrix.det_of_upperTriangular hup]
      refine Finset.prod_eq_one fun i _ => ?_
      change (1 : Matrix (Fin n) (Fin n) K) i i + Matrix.single ⟨0, hn⟩ j (1 : K) i i = 1
      have hne : ¬ (⟨0, hn⟩ = i ∧ j = i) := by
        rintro ⟨h1, h2⟩
        exact hj (h2.trans h1.symm)
      simp [Matrix.one_apply_eq, Matrix.single_apply, hne]
    rw [hdet]
    exact isUnit_one
  · intro a b hab
    exact hup hab

end OMA.P_mo_278118

theorem OMA.solution : type_of% @OMA.S_mo_278118.main := by
  open OMA.S_mo_278118 in
  intro K _ n m hm1 hmn
  have hn : 0 < n := by omega
  have hinv : ∀ (g : Matrix (Fin n) (Fin n) K), isBorel g →
      ∀ v ∈ stdFlag K n m, g.mulVec v ∈ stdFlag K n m := by
    intro g hg v hv i hi
    change ∑ j : Fin n, g i j * v j = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hji : j < i
    · rw [hg.2 i j hji, zero_mul]
    · have hij : i.val ≤ j.val := not_lt.mp hji
      rw [hv j (le_trans hi hij), mul_zero]
  have he0 : ∀ (W : Submodule K (Fin n → K)),
      W ≤ stdFlag K n m →
      (∀ g, isBorel g → ∀ w ∈ W, g.mulVec w ∈ W) →
      W ≠ ⊥ →
      Pi.single (⟨0, hn⟩ : Fin n) (1 : K) ∈ W := by
    intro W _ hW hWne
    have hex : ∃ w ∈ W, w ≠ 0 := by
      by_contra h
      push Not at h
      apply hWne
      rw [eq_bot_iff]
      intro w hw
      exact h w hw
    rcases hex with ⟨w, hwW, hw0⟩
    by_cases hother : ∃ j : Fin n, j ≠ ⟨0, hn⟩ ∧ w j ≠ 0
    · rcases hother with ⟨j, hj0, hwj⟩
      let E : Matrix (Fin n) (Fin n) K := 1 + Matrix.single ⟨0, hn⟩ j (1 : K)
      have hEb : isBorel E := OMA.P_mo_278118.borel_transvection hn j hj0
      have hEw : E.mulVec w ∈ W := hW E hEb w hwW
      have hdiff : E.mulVec w - w ∈ W := W.sub_mem hEw hwW
      have heq : E.mulVec w - w = w j • Pi.single (⟨0, hn⟩ : Fin n) (1 : K) := by
        ext i
        simp only [E, Matrix.add_mulVec, Matrix.one_mulVec, add_sub_cancel_left,
          Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hi : i = ⟨0, hn⟩
        · subst hi
          rw [if_pos rfl, mul_one, Finset.sum_eq_single j]
          · simp [Matrix.single_apply]
          · intro k _ hkj
            simp [Matrix.single_apply, hkj.symm]
          · intro hjmem
            exact (hjmem (Finset.mem_univ j)).elim
        · rw [if_neg hi, mul_zero]
          refine Finset.sum_eq_zero fun k _ => ?_
          simp [Matrix.single_apply, Ne.symm hi]
      rw [heq] at hdiff
      have hsmul := W.smul_mem (w j)⁻¹ hdiff
      simpa [smul_smul, inv_mul_cancel₀ hwj] using hsmul
    · push Not at hother
      have hw0' : w ⟨0, hn⟩ ≠ 0 := by
        intro h0
        apply hw0
        funext i
        by_cases hi : i = ⟨0, hn⟩
        · subst hi; exact h0
        · exact hother i hi
      have heq : w = w ⟨0, hn⟩ • Pi.single (⟨0, hn⟩ : Fin n) (1 : K) := by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hi : i = ⟨0, hn⟩
        · subst hi; simp
        · rw [if_neg hi, mul_zero]; exact hother i hi
      rw [heq] at hwW
      have hsmul := W.smul_mem (w ⟨0, hn⟩)⁻¹ hwW
      simpa [smul_smul, inv_mul_cancel₀ hw0'] using hsmul
  refine ⟨hinv, he0, ?_⟩
  intro W₁ W₂ h1 h2 hW1 hW2 _ hinf
  by_contra hboth
  push Not at hboth
  have hm1 : Pi.single (⟨0, hn⟩ : Fin n) (1 : K) ∈ W₁ := he0 W₁ h1 hW1 hboth.1
  have hm2 : Pi.single (⟨0, hn⟩ : Fin n) (1 : K) ∈ W₂ := he0 W₂ h2 hW2 hboth.2
  have hmem : Pi.single (⟨0, hn⟩ : Fin n) (1 : K) ∈ W₁ ⊓ W₂ := ⟨hm1, hm2⟩
  rw [hinf, Submodule.mem_bot] at hmem
  have h10 : (1 : K) = 0 := by
    have := congrFun hmem ⟨0, hn⟩
    simpa [Pi.single_eq_same] using this
  exact one_ne_zero h10
