import OMAStatements.S_mo_283443

namespace MO283443Proof

open Cardinal Ordinal Order

private theorem main_proof :
    (∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → κ < ((2 : Cardinal.{0}) ^ κ).ord.cof) ∧
    ((ℵ_ (ω : Ordinal.{0})).ord.cof = ℵ₀ ∧ (2 : Cardinal.{0}) ^ ℵ₀ ≠ ℵ_ (ω : Ordinal.{0})) ∧
    (∀ κ : Cardinal.{0}, ℵ₀ ≤ κ →
      (ℵ_ (succ κ).ord).ord.cof = succ κ ∧ κ < (ℵ_ (succ κ).ord).ord.cof) := by
  have hkonig : ∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → κ < ((2 : Cardinal.{0}) ^ κ).ord.cof :=
    fun κ hκ => Cardinal.lt_cof_ord_power hκ one_lt_two
  have hω_cof : (ℵ_ (ω : Ordinal.{0})).ord.cof = ℵ₀ := by
    rw [Cardinal.ord_aleph,
      Ordinal.cof_map_of_isNormal Ordinal.isNormal_omega Ordinal.isSuccLimit_omega0,
      Ordinal.cof_omega0]
  have hnch : (2 : Cardinal.{0}) ^ ℵ₀ ≠ ℵ_ (ω : Ordinal.{0}) := by
    intro h
    have hlt := hkonig ℵ₀ le_rfl
    rw [h, hω_cof] at hlt
    exact lt_irrefl ℵ₀ hlt
  refine ⟨hkonig, ⟨hω_cof, hnch⟩, ?_⟩
  intro κ hκ
  have hsucc_ge : ℵ₀ ≤ succ κ := hκ.trans (le_succ κ)
  have hlim : IsSuccLimit (succ κ).ord := Cardinal.isSuccLimit_ord hsucc_ge
  have hreg : (succ κ).IsRegular := Cardinal.isRegular_succ hκ
  have hcof : (ℵ_ (succ κ).ord).ord.cof = succ κ := by
    rw [Cardinal.ord_aleph,
      Ordinal.cof_map_of_isNormal Ordinal.isNormal_omega hlim, hreg.cof_ord]
  exact ⟨hcof, by rw [hcof]; exact lt_succ κ⟩

end MO283443Proof

theorem OMA.solution : type_of% @OMA.S_mo_283443.main := MO283443Proof.main_proof
