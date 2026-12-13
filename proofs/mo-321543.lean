import OMAStatements.S_mo_321543
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

namespace MO321543Proof

open Cardinal Ordinal Order

private lemma beth_omega_singular : (ℶ_ (ω : Ordinal.{0})).IsSingular := by
  have hstrong : IsStrongLimit (ℶ_ (ω : Ordinal.{0})) :=
    Cardinal.isStrongLimit_beth.mpr Ordinal.isSuccLimit_omega0.isSuccPrelimit
  have hlt_w : (ℵ₀ : Cardinal.{0}) < ℶ_ (ω : Ordinal.{0}) := by
    have h0 : (ℶ_ (0 : Ordinal.{0})) = ℵ₀ := Cardinal.beth_zero
    rw [← h0]
    exact Cardinal.isNormal_beth.strictMono Ordinal.omega0_pos
  rw [Cardinal.isSingular_iff]
  refine ⟨hstrong.aleph0_le, ?_⟩
  -- Show (ℶ_ ω).ord = ⨆ n : ℕ, (ℶ_ n).ord, hence its cofinality is cof ℕ = ℵ₀ < ℶ_ ω
  let f : ℕ → Ordinal.{0} := fun n => (ℶ_ (n : Ordinal.{0})).ord
  have hf_strict : StrictMono f := fun m n hmn =>
    Cardinal.ord_lt_ord.mpr (Cardinal.isNormal_beth.strictMono (Nat.cast_lt.mpr hmn))
  have hbdd : BddAbove (Set.range f) :=
    ⟨(ℶ_ (ω : Ordinal.{0})).ord, by
      rintro _ ⟨n, rfl⟩
      exact (Cardinal.ord_lt_ord.mpr
        (Cardinal.isNormal_beth.strictMono (Ordinal.natCast_lt_omega0 n))).le⟩
  have hsup_eq : (ℶ_ (ω : Ordinal.{0})).ord = ⨆ n : ℕ, f n := by
    apply le_antisymm
    · rw [Cardinal.ord_le]
      have hcard_le : ∀ n : ℕ, ℶ_ (n : Ordinal.{0}) ≤ (⨆ k : ℕ, f k).card := fun n => by
        rw [← Cardinal.card_ord (ℶ_ (n : Ordinal.{0}))]
        exact Ordinal.card_le_card (le_ciSup hbdd n)
      rw [Cardinal.beth_limit Ordinal.isSuccLimit_omega0]
      have : Nonempty (Set.Iio (ω : Ordinal.{0})) := ⟨⟨0, Ordinal.omega0_pos⟩⟩
      refine ciSup_le (fun ⟨a, ha⟩ => ?_)
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ha
      exact hcard_le n
    · exact ciSup_le (fun n => (Cardinal.ord_lt_ord.mpr
        (Cardinal.isNormal_beth.strictMono (Ordinal.natCast_lt_omega0 n))).le)
  have hcof_eq : (ℶ_ (ω : Ordinal.{0})).ord.cof = ℵ₀ := by
    rw [hsup_eq, Ordinal.cof_iSup hf_strict]
    exact Order.cof_eq_aleph0
  rw [hcof_eq]
  exact ne_of_lt hlt_w

private theorem main_proof :
    (∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → (IsSuccLimit κ ↔ IsSuccLimit ((2 : Cardinal.{0}) ^ κ))) →
    (ℵ_ (ω : Ordinal.{0}) < (2 : Cardinal.{0}) ^ ℵ₀) ∧
    (∃ κ : Cardinal.{0}, IsStrongLimit κ ∧ IsSingular κ ∧ succ κ < (2 : Cardinal.{0}) ^ κ) := by
  intro H
  have hlim_c : IsSuccLimit ((2 : Cardinal.{0}) ^ ℵ₀) :=
    (H ℵ₀ le_rfl).mp Cardinal.isStrongLimit_aleph0.isSuccLimit
  have hge_w : ℵ_ (ω : Ordinal.{0}) ≤ (2 : Cardinal.{0}) ^ ℵ₀ := by
    by_contra hlt
    push Not at hlt
    have hc_ge : (ℵ₀ : Cardinal.{0}) ≤ (2 : Cardinal.{0}) ^ ℵ₀ := (Cardinal.cantor ℵ₀).le
    obtain ⟨o, ho⟩ := Cardinal.mem_range_aleph_iff.mpr hc_ge
    have ho_lt : o < ω := by
      rw [← ho] at hlt
      exact Cardinal.isNormal_aleph.strictMono.lt_iff_lt.mp hlt
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ho_lt
    cases n with
    | zero =>
      rw [Nat.cast_zero, Cardinal.aleph_zero] at ho
      exact ne_of_gt (Cardinal.cantor ℵ₀) ho.symm
    | succ k =>
      have hsucc_eq : ℵ_ ((k + 1 : ℕ) : Ordinal.{0}) = succ (ℵ_ (k : Ordinal.{0})) := by
        rw [Nat.cast_add, Nat.cast_one, ← Cardinal.succ_aleph]
      rw [hsucc_eq] at ho
      rw [← ho] at hlim_c
      exact Order.not_isSuccLimit_succ _ hlim_c
  have hne_w : (2 : Cardinal.{0}) ^ ℵ₀ ≠ ℵ_ (ω : Ordinal.{0}) := by
    intro h
    have hkonig : ℵ₀ < ((2 : Cardinal.{0}) ^ ℵ₀).ord.cof :=
      Cardinal.lt_cof_ord_power le_rfl one_lt_two
    have hcof_w : (ℵ_ (ω : Ordinal.{0})).ord.cof = ℵ₀ := by
      rw [Cardinal.ord_aleph,
        Ordinal.cof_map_of_isNormal Ordinal.isNormal_omega Ordinal.isSuccLimit_omega0,
        Ordinal.cof_omega0]
    rw [h, hcof_w] at hkonig
    exact lt_irrefl ℵ₀ hkonig
  refine ⟨lt_of_le_of_ne hge_w hne_w.symm, ?_⟩
  let κ : Cardinal.{0} := ℶ_ (ω : Ordinal.{0})
  have hstrong : IsStrongLimit κ :=
    Cardinal.isStrongLimit_beth.mpr Ordinal.isSuccLimit_omega0.isSuccPrelimit
  have hsing : IsSingular κ := beth_omega_singular
  have hlim_pow : IsSuccLimit ((2 : Cardinal.{0}) ^ κ) :=
    (H κ hstrong.aleph0_le).mp hstrong.isSuccLimit
  have hle : succ κ ≤ (2 : Cardinal.{0}) ^ κ := Order.succ_le_of_lt (Cardinal.cantor κ)
  have hne : succ κ ≠ (2 : Cardinal.{0}) ^ κ := fun h =>
    Order.not_isSuccLimit_succ κ (h ▸ hlim_pow)
  exact ⟨κ, hstrong, hsing, lt_of_le_of_ne hle hne⟩

end MO321543Proof

theorem OMA.solution : type_of% @OMA.S_mo_321543.main := MO321543Proof.main_proof
