import OMAStatements.S_mo_266787

open Cardinal OMA.S_mo_266787

private lemma bddAbove_powLt (κ : Cardinal.{0}) :
    BddAbove (Set.range fun μ : {μ : Cardinal.{0} // μ < κ} => (2 : Cardinal.{0}) ^ μ.1) :=
  ⟨(2 : Cardinal.{0}) ^ κ, by
    rintro _ ⟨μ, rfl⟩
    exact Cardinal.power_le_power_left two_ne_zero μ.2.le⟩

theorem OMA.solution : type_of% @OMA.S_mo_266787.main := by
  intro hMP
  constructor
  · intro μ hμ
    have hlt : ℵ₀ < Order.succ μ := lt_of_le_of_lt hμ (Order.lt_succ μ)
    have hreg : (Order.succ μ).IsRegular := Cardinal.isRegular_succ hμ
    have : Nonempty {ν : Cardinal.{0} // ν < Order.succ μ} := ⟨⟨μ, Order.lt_succ μ⟩⟩
    have hpow : powLt (Order.succ μ) = (2 : Cardinal.{0}) ^ μ := by
      apply le_antisymm
      · refine ciSup_le fun ν => ?_
        exact Cardinal.power_le_power_left two_ne_zero (Order.le_of_lt_succ ν.2)
      · exact le_ciSup (bddAbove_powLt (Order.succ μ)) ⟨μ, Order.lt_succ μ⟩
    rw [← hpow]
    exact hMP (Order.succ μ) hlt hreg
  · rintro ⟨κ, hκ_unc, hκ_reg, hκ_strong⟩
    have : Nonempty {μ : Cardinal.{0} // μ < κ} := ⟨⟨ℵ₀, hκ_unc⟩⟩
    have hle : powLt κ ≤ κ := ciSup_le fun μ => (hκ_strong μ.1 μ.2).le
    rw [hMP κ hκ_unc hκ_reg] at hle
    exact not_lt_of_ge hle (Order.lt_succ κ)
