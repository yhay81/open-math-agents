import OMAStatements.S_mo_416498
import Mathlib

open OMA.S_mo_416498

theorem OMA.solution : type_of% @OMA.S_mo_416498.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, ?_⟩
    · intro σ τ h
      ext i
      have hi := Equiv.congr_fun h i.castSucc
      have hne : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
      have hσ : stabEmb n σ i.castSucc = (σ i).castSucc := by
        unfold stabEmb
        simp only [MonoidHom.coe_mk, OneHom.coe_mk]
        exact Equiv.Perm.extendDomain_apply_image σ _ i
      have hτ : stabEmb n τ i.castSucc = (τ i).castSucc := by
        unfold stabEmb
        simp only [MonoidHom.coe_mk, OneHom.coe_mk]
        exact Equiv.Perm.extendDomain_apply_image τ _ i
      rw [hσ, hτ] at hi
      exact congrArg Fin.val (Fin.castSucc_injective n hi)
    · intro σ
      unfold stabEmb
      simp only [MonoidHom.coe_mk, OneHom.coe_mk]
      exact Equiv.Perm.extendDomain_apply_not_subtype σ _ (by simp)
  · intro m n p q h
    have h1 : p.1 = q.1 := by
      ext i
      have hi := Equiv.congr_fun h (finSumFinEquiv (Sum.inl i))
      simp only [blockSum, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.trans_apply,
        Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl] at hi
      have := finSumFinEquiv.injective hi
      exact congrArg Fin.val (Sum.inl.inj this)
    have h2 : p.2 = q.2 := by
      ext j
      have hj := Equiv.congr_fun h (finSumFinEquiv (Sum.inr j))
      simp only [blockSum, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.trans_apply,
        Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr] at hj
      have := finSumFinEquiv.injective hj
      exact congrArg Fin.val (Sum.inr.inj this)
    exact Prod.ext h1 h2
  · intro m n
    refine ⟨finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin m) (Fin n)).trans finSumFinEquiv), ?_⟩
    intro σ τ x
    simp only [blockSum, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.trans_apply,
      Equiv.symm_apply_apply]
    cases finSumFinEquiv.symm x <;> rfl
  · intro n
    refine ⟨?_, ?_⟩
    · rw [Fintype.card_perm, Fintype.card_fin]
    · intro hn u
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨1, map_one _⟩
      · let i0 : Fin n := ⟨0, by omega⟩
        let i1 : Fin n := ⟨1, by omega⟩
        have hne : i0 ≠ i1 := fun h => by
          have hv : (0 : ℕ) = 1 := congrArg Fin.val h
          exact Nat.zero_ne_one hv
        exact ⟨Equiv.swap i0 i1, Equiv.Perm.sign_swap hne⟩
