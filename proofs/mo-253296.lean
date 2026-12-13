import OMAStatements.S_mo_253296

/-!
Proof of `OMA.S_mo_253296.main` (MathOverflow 253296).
Credit: @yhay81
-/

theorem OMA.solution : type_of% @OMA.S_mo_253296.main := by
  intro V R _ _ _ _ G _ σ
  dsimp only
  have hPA : ∀ i j, (σ.permMatrix R * G.adjMatrix R) i j = G.adjMatrix R (σ i) j := by
    intro i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
    · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    · intro k _ hk
      have hne : σ i ≠ k := fun h => hk h.symm
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hAP : ∀ i j, (G.adjMatrix R * σ.permMatrix R) i j = G.adjMatrix R i (σ.symm j) := by
    intro i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm j)]
    · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    · intro k _ hk
      have hne : σ k ≠ j := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  constructor
  · ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
    · rw [hPA]
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        SimpleGraph.adjMatrix_apply]
    · intro k _ hk
      have hne : σ j ≠ k := fun h => hk h.symm
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · constructor
    · intro hcomm u v
      have hij : G.adjMatrix R (σ u) (σ v) = G.adjMatrix R u v := by
        have h1 := congrFun (congrFun hcomm u) (σ v)
        rw [hPA, hAP, Equiv.symm_apply_apply] at h1
        exact h1
      simp only [SimpleGraph.adjMatrix_apply] at hij
      by_cases huv : G.Adj u v <;> by_cases hsuv : G.Adj (σ u) (σ v) <;>
        simp [huv, hsuv] at hij ⊢
    · intro haut
      ext i j
      rw [hPA, hAP]
      simp only [SimpleGraph.adjMatrix_apply]
      have hiff : G.Adj (σ i) j ↔ G.Adj i (σ.symm j) := by
        simpa [Equiv.apply_symm_apply] using (haut i (σ.symm j)).symm
      by_cases h : G.Adj i (σ.symm j)
      · simp [h, hiff.mpr h]
      · simp [h, mt hiff.mp h]
