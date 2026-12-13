import OMAStatements.S_mo_198920
import Mathlib.GroupTheory.Perm.Fin

open OMA.S_mo_198920

theorem OMA.solution : type_of% @OMA.S_mo_198920.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B C _ _ _ _ α β
    constructor
    · intro h a
      have ha : a ∈ (β.comp α).ker := by
        change β (α a) = 1
        exact Subsingleton.elim _ _
      rw [h] at ha
      exact ha
    · intro h
      ext a
      simp [h a, Subsingleton.elim (β 1) 1]
  · intro A B C _ _ _ _ α β
    constructor
    · intro h b
      have hb : β b ∈ (β.comp α).range := by
        rw [h]
        exact ⟨b, rfl⟩
      rcases hb with ⟨a, ha⟩
      have ha1 : a = 1 := Subsingleton.elim a 1
      rw [← ha, ha1]
      simp
    · intro h
      ext c
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨α a, rfl⟩
      · rintro ⟨b, rfl⟩
        refine ⟨1, ?_⟩
        simp [h b]
  · let B := Equiv.Perm (Fin 3)
    let A := commutator B
    let α : A →* B := A.subtype
    refine ⟨A, B, inferInstance, inferInstance, α, ?_, ?_⟩
    · have hmap : ∀ x : Abelianization A, Abelianization.map α x = 1 := by
        intro x
        induction x using QuotientGroup.induction_on with
        | H a =>
          change Abelianization.map α (Abelianization.of a) = 1
          rw [Abelianization.map_of]
          exact (QuotientGroup.eq_one_iff (α a)).2 a.2
      ext x
      simp [hmap x]
    · intro hfast
      let σ : B := Equiv.swap 0 1
      let τ : B := Equiv.swap 1 2
      let c : A := ⟨σ * τ * σ⁻¹ * τ⁻¹,
        Subgroup.commutator_mem_commutator (Subgroup.mem_top σ) (Subgroup.mem_top τ)⟩
      have hne : α c ≠ 1 := by
        intro h1
        have h0 : (α c) (0 : Fin 3) = (1 : B) (0 : Fin 3) := congrArg (fun f : B => f 0) h1
        change (σ * τ * σ⁻¹ * τ⁻¹) (0 : Fin 3) = 0 at h0
        have hval : (σ * τ * σ⁻¹ * τ⁻¹) (0 : Fin 3) ≠ 0 := by decide
        exact hval h0
      have hmem : c ∈ ((1 : B →* Unit).comp α).ker := by
        change (1 : Unit) = 1
        rfl
      rw [hfast] at hmem
      exact hne hmem
