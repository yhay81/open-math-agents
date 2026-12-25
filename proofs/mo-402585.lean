import OMAStatements.S_mo_402585
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402585.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R M _ _ _ hss
    refine ⟨?_, ?_, ?_⟩
    · intro N
      obtain ⟨C, hC⟩ := hss N
      exact ⟨C, ⟨(Submodule.quotientEquivOfIsCompl C N hC.symm).symm⟩⟩
    · intro Q
      obtain ⟨N, hN⟩ := hss Q
      exact ⟨N, ⟨Submodule.quotientEquivOfIsCompl Q N hN⟩⟩
    · intro U W hUW
      obtain ⟨C₀, hC₀⟩ := hss U
      let S : Submodule R M := W ⊓ C₀
      obtain ⟨C, hC⟩ := hss S
      refine ⟨S, ⟨C, hC⟩, ?_⟩
      have hcomplW : IsCompl (U.comap W.subtype) (S.comap W.subtype) := by
        constructor
        · rw [Submodule.disjoint_def]
          rintro ⟨w, hw⟩ hU hS
          apply Subtype.ext
          exact Submodule.disjoint_def.mp hC₀.disjoint w hU hS.2
        · rw [codisjoint_iff]
          ext ⟨w, hw⟩
          simp only [Submodule.mem_sup, Submodule.mem_top, iff_true]
          have hwtop : w ∈ U ⊔ C₀ := by rw [hC₀.sup_eq_top]; trivial
          obtain ⟨u, hu, c, hc, rfl⟩ := Submodule.mem_sup.mp hwtop
          have hcW : c ∈ W := by
            have := W.sub_mem hw (hUW hu)
            simpa using this
          refine ⟨⟨u, hUW hu⟩, hu, ⟨c, hcW⟩, ⟨hcW, hc⟩, by ext; simp⟩
      let e1 : (W ⧸ U.comap W.subtype) ≃ₗ[R] (S.comap W.subtype) :=
        Submodule.quotientEquivOfIsCompl _ _ hcomplW
      let e2 : (S.comap W.subtype) ≃ₗ[R] S :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2⟩
          left_inv := fun x => by ext; rfl
          right_inv := fun x => by ext; rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact ⟨e1.trans e2⟩
  · intro k W hW
    have hsum : ∀ (V : Multiset ℤ), (V.map (fun w => k - w)).sum + V.sum = k * (V.card : ℤ) := by
      intro V
      induction V using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
          Nat.cast_one]
        linarith
    have h := hsum W
    unfold OMA.S_mo_402585.weightsSymmetric at hW
    rw [hW] at h
    linarith
  · intro k t W hW
    unfold OMA.S_mo_402585.weightsSymmetric at hW ⊢
    rw [Multiset.map_map]
    calc W.map ((fun w => k + 2 * t - w) ∘ (· + t))
        = W.map ((· + t) ∘ (fun w => k - w)) := by
            congr 1; funext w; dsimp; ring
      _ = (W.map (fun w => k - w)).map (· + t) := by rw [← Multiset.map_map]
      _ = W.map (· + t) := by rw [hW]
