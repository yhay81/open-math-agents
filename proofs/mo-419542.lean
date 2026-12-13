import OMAStatements.S_mo_419542

namespace OMA_Helpers

open CategoryTheory TopologicalSpace OMA.S_mo_419542

private def principalSubterminal {C : Type} [Category.{0} C] (c : C) : PresheafSubterminal C where
  carrier := {X : C | Nonempty (X ⟶ c)}
  downward_closed f h := h.map (fun g => f ≫ g)

private lemma exists_completely_join_prime {C : Type} [Category.{0} C] (c : C) :
    ∃ p : PresheafSubterminal C,
      (∃ q : PresheafSubterminal C, q < p) ∧
      ∀ (F : Set (PresheafSubterminal C)) (s : PresheafSubterminal C),
        IsLUB F s → p ≤ s → ∃ a ∈ F, p ≤ a := by
  refine ⟨principalSubterminal c, ?_, ?_⟩
  · refine ⟨⟨∅, fun _ h => h⟩, ?_⟩
    rw [lt_iff_le_and_ne]
    refine ⟨Set.empty_subset _, ?_⟩
    intro heq
    have hc : c ∈ (principalSubterminal c).carrier := ⟨𝟙 c⟩
    rw [← heq] at hc
    exact hc
  · intro F s hs hps
    have hcs : c ∈ s.carrier := hps ⟨𝟙 c⟩
    -- Build the union of all carriers in F, which is an upper bound of F.
    let U : PresheafSubterminal C :=
      { carrier := ⋃ a ∈ F, a.carrier
        downward_closed := fun f hx => by
          rcases Set.mem_iUnion₂.mp hx with ⟨a, haF, hxa⟩
          exact Set.mem_iUnion₂.mpr ⟨a, haF, a.downward_closed f hxa⟩ }
    have hU : U ∈ upperBounds F := by
      intro a haF x hx
      exact Set.mem_iUnion₂.mpr ⟨a, haF, hx⟩
    have hsU : s ≤ U := hs.2 hU
    have hcU : c ∈ U.carrier := hsU hcs
    rcases Set.mem_iUnion₂.mp hcU with ⟨a, haF, hca⟩
    refine ⟨a, haF, ?_⟩
    intro X ⟨f⟩
    exact a.downward_closed f hca

private lemma opens_real_no_completely_join_prime (U : Opens ℝ)
    (hnonempty : ∃ V : Opens ℝ, V < U) :
    ¬ (∀ (F : Set (Opens ℝ)) (s : Opens ℝ), IsLUB F s → U ≤ s → ∃ a ∈ F, U ≤ a) := by
  intro hprime
  rcases hnonempty with ⟨V, hVU⟩
  have hU_ne : (U : Set ℝ).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hle : U ≤ V := by
      intro x hx
      rw [← SetLike.mem_coe, h] at hx
      exact hx.elim
    exact not_lt_of_ge hle hVU
  rcases hU_ne with ⟨x, hxU⟩
  rcases Metric.isOpen_iff.mp U.isOpen x hxU with ⟨ε, hε, hball⟩
  -- For every y ∈ U, U \ {y} is open and strictly contained in U.
  let F : Set (Opens ℝ) := {W : Opens ℝ | ∃ y ∈ U, W = ⟨(U : Set ℝ) \ {y}, U.isOpen.sdiff isClosed_singleton⟩}
  have hLUB : IsLUB F U := by
    refine ⟨?_, ?_⟩
    · rintro W ⟨y, _, rfl⟩ z hz
      exact hz.1
    · intro B hB z hzU
      have hne_exists : ∃ y ∈ U, y ≠ z := by
        by_cases hzx : z = x
        · refine ⟨x + ε / 2, ?_, ?_⟩
          · apply hball
            rw [Metric.mem_ball, Real.dist_eq]
            simp only [add_sub_cancel_left, abs_of_pos (half_pos hε)]
            linarith
          · linarith
        · exact ⟨x, hxU, Ne.symm hzx⟩
      rcases hne_exists with ⟨y, hyU, hyz⟩
      let W : Opens ℝ := ⟨(U : Set ℝ) \ {y}, U.isOpen.sdiff isClosed_singleton⟩
      have hWF : W ∈ F := ⟨y, hyU, rfl⟩
      have hzW : z ∈ W := ⟨hzU, fun h => hyz h.symm⟩
      exact hB hWF hzW
  rcases hprime F U hLUB le_rfl with ⟨W, ⟨y, hyU, rfl⟩, hUW⟩
  exact (hUW hyU).2 rfl

end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419542.main) := by
  rintro ⟨C, _, ⟨e⟩⟩
  by_cases hC : Nonempty C
  · rcases hC with ⟨c⟩
    rcases OMA_Helpers.exists_completely_join_prime c with ⟨p, ⟨q, hqp⟩, hprime⟩
    have hlt : e.symm q < e.symm p := e.symm.lt_iff_lt.mpr hqp
    apply OMA_Helpers.opens_real_no_completely_join_prime (e.symm p) ⟨e.symm q, hlt⟩
    intro F s hs hle
    have hs' : IsLUB (e '' F) (e s) := e.isLUB_image.mpr (by simpa using hs)
    have hle' : p ≤ e s := by
      have := e.le_iff_le.mpr hle
      simpa using this
    rcases hprime (e '' F) (e s) hs' hle' with ⟨b, ⟨a, haF, rfl⟩, hpb⟩
    refine ⟨a, haF, ?_⟩
    have := e.symm.le_iff_le.mpr hpb
    simpa using this
  · -- If C is empty, PresheafSubterminal C is a Subsingleton, contradicting ⊥ < ⊤ in Opens ℝ.
    have hbot_lt_top : (⊥ : TopologicalSpace.Opens ℝ) < (⊤ : TopologicalSpace.Opens ℝ) := by
      rw [lt_iff_le_and_ne]
      refine ⟨bot_le, ?_⟩
      intro h
      have h0 : (0 : ℝ) ∈ (⊤ : TopologicalSpace.Opens ℝ) := trivial
      rw [← h] at h0
      exact h0
    have hlt : e ⊥ < e ⊤ := e.lt_iff_lt.mpr hbot_lt_top
    have heq : e ⊥ = e ⊤ := by
      apply le_antisymm hlt.le
      intro x _
      exact (hC ⟨x⟩).elim
    exact hlt.ne heq
