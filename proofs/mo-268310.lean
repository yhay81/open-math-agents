import OMAStatements.S_mo_268310

namespace MO268310Proof

open Cardinal Ordinal OMA.S_mo_268310

private lemma card_countableSubsets (α : Type) (hinf : ℵ₀ ≤ #α) :
    #(CountableSubsets α) = (#α) ^ ℵ₀ := by
  apply le_antisymm
  · -- Upper bound: every countably infinite subset is the range of some `ℕ → α`
    have hex : ∀ S : CountableSubsets α, ∃ f : ℕ → α, Set.range f = S.1 := by
      intro S
      have heq : #ℕ = #S.1 := by rw [Cardinal.mk_nat, S.2]
      obtain ⟨e⟩ := Cardinal.eq.mp heq
      refine ⟨fun n => (e n).1, ?_⟩
      ext x
      constructor
      · rintro ⟨n, rfl⟩
        exact (e n).2
      · intro hx
        exact ⟨e.symm ⟨x, hx⟩, by simp⟩
    let pick : CountableSubsets α → (ℕ → α) := fun S => Classical.choose (hex S)
    have hpick_inj : Function.Injective pick := by
      intro S₁ S₂ h
      have h1 : Set.range (pick S₁) = S₁.1 := Classical.choose_spec (hex S₁)
      have h2 : Set.range (pick S₂) = S₂.1 := Classical.choose_spec (hex S₂)
      apply Subtype.ext
      rw [← h1, ← h2]
      exact congrArg Set.range h
    have hle := Cardinal.mk_le_of_injective hpick_inj
    simpa only [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.mk_nat] using hle
  · -- Lower bound: `α ≃ ℕ × α`, embed `ℕ → α` via graphs
    have hmul : #(ℕ × α) = #α := by
      rw [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_id, Cardinal.lift_id,
        Cardinal.mul_eq_right hinf hinf (ne_of_gt Cardinal.aleph0_pos)]
    obtain ⟨e⟩ := Cardinal.eq.mp hmul
    let mkGraph : (ℕ → α) → CountableSubsets α := fun f =>
      ⟨Set.range (fun n : ℕ => e (n, f n)), by
        have hinj : Function.Injective (fun n : ℕ => e (n, f n)) := by
          intro n₁ n₂ h
          have hpair := e.injective h
          exact (Prod.mk.inj hpair).1
        rw [Cardinal.mk_range_eq _ hinj, Cardinal.mk_nat]⟩
    have hmkGraph_inj : Function.Injective mkGraph := by
      intro f₁ f₂ h
      have hset : Set.range (fun n : ℕ => e (n, f₁ n)) = Set.range (fun n : ℕ => e (n, f₂ n)) :=
        congrArg Subtype.val h
      funext n
      have hmem : e (n, f₁ n) ∈ Set.range (fun k : ℕ => e (k, f₂ k)) := by
        rw [← hset]
        exact ⟨n, rfl⟩
      obtain ⟨k, hk⟩ := hmem
      have hpair := e.injective hk
      obtain ⟨hkn, hval⟩ := Prod.mk.inj hpair
      rw [hkn] at hval
      exact hval.symm
    have hle := Cardinal.mk_le_of_injective hmkGraph_inj
    simpa only [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.mk_nat] using hle

private lemma aleph0_lt_cof_pow_aleph0 (α : Type) (hinf : ℵ₀ ≤ #α) :
    ℵ₀ < ((#α) ^ ℵ₀).ord.cof := by
  have hge2 : (1 : Cardinal.{0}) < #α := lt_of_lt_of_le Cardinal.one_lt_aleph0 hinf
  have hkonig := Cardinal.lt_cof_ord_power le_rfl hge2
  exact hkonig

private theorem main_proof :
    ∀ (α : Type), ℵ₀ ≤ #α →
      #(CountableSubsets α) = (#α) ^ ℵ₀ ∧
      ℵ₀ < ((#α) ^ ℵ₀).ord.cof ∧
      Set.univ ∉ NonMaximalFamily α ∧
      (∀ X Y : Set (CountableSubsets α), X ⊆ Y → Y ∈ NonMaximalFamily α → X ∈ NonMaximalFamily α) ∧
      (∀ f : ℕ → Set (CountableSubsets α),
        (∀ n, f n ∈ NonMaximalFamily α) → (⋃ n, f n) ∈ NonMaximalFamily α) := by
  intro α hinf
  have hcard := card_countableSubsets α hinf
  have hcof := aleph0_lt_cof_pow_aleph0 α hinf
  refine ⟨hcard, hcof, ?_, ?_, ?_⟩
  · -- Set.univ ∉ NonMaximalFamily α
    show ¬ #((Set.univ : Set (CountableSubsets α))) < (#α) ^ ℵ₀
    rw [Cardinal.mk_univ, hcard]
    exact lt_irrefl _
  · -- downward closed
    intro X Y hXY hY
    exact lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hXY) hY
  · -- countably additive (σ-complete)
    intro f hf
    show #(⋃ n, f n : Set (CountableSubsets α)) < (#α) ^ ℵ₀
    have hle_sum : #(⋃ n, f n : Set (CountableSubsets α)) ≤ Cardinal.sum (fun n => #(f n)) :=
      Cardinal.mk_iUnion_le_sum_mk
    have hsum_lt : Cardinal.sum (fun n => #(f n)) < (#α) ^ ℵ₀ := by
      have hcard_lt : #ℕ < ((#α) ^ ℵ₀).ord.cof := by
        rwa [Cardinal.mk_nat]
      have hsup_lt : (⨆ n : ℕ, #(f n)) < (#α) ^ ℵ₀ :=
        Cardinal.iSup_lt_of_lt_cof_ord hcard_lt hf
      have h2le : (2 : Cardinal.{0}) ≤ #α :=
        le_trans (le_of_lt (Cardinal.natCast_lt_aleph0 (n := 2))) hinf
      have hnat_lt : ℵ₀ < (#α) ^ ℵ₀ :=
        lt_of_lt_of_le (Cardinal.cantor ℵ₀) (Cardinal.power_le_power_right h2le)
      have hpow_inf : ℵ₀ ≤ (#α) ^ ℵ₀ := hnat_lt.le
      have hbdd : BddAbove (Set.range (fun n : ℕ => #(f n))) :=
        ⟨(#α) ^ ℵ₀, by rintro _ ⟨n, rfl⟩; exact (hf n).le⟩
      have hle_mul : Cardinal.sum (fun n : ℕ => #(f n)) ≤ ℵ₀ * (⨆ n : ℕ, #(f n)) := by
        calc Cardinal.sum (fun n : ℕ => #(f n))
            ≤ Cardinal.sum (fun _ : ℕ => ⨆ n : ℕ, #(f n)) :=
              Cardinal.sum_le_sum _ _ (fun n => le_ciSup hbdd n)
          _ = #ℕ * (⨆ n : ℕ, #(f n)) := Cardinal.sum_const' _ _
          _ = ℵ₀ * (⨆ n : ℕ, #(f n)) := by rw [Cardinal.mk_nat]
      exact lt_of_le_of_lt hle_mul (Cardinal.mul_lt_of_lt hpow_inf hnat_lt hsup_lt)
    exact lt_of_le_of_lt hle_sum hsum_lt

end MO268310Proof

theorem OMA.solution : type_of% @OMA.S_mo_268310.main := MO268310Proof.main_proof
