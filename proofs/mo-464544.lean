import OMAStatements.S_mo_464544
import Mathlib

open OMA.S_mo_464544

namespace OMA_Helpers

private lemma collection_separation_imp_replacement {U : Type} (mem : U → U → Prop)
    (hCol : Collection mem) (hSep : Separation mem) : Replacement mem := by
  intro a φ hfunc
  obtain ⟨c, hc⟩ := hCol a φ (fun x hx => let ⟨y, hy, _⟩ := hfunc x hx; ⟨y, hy⟩)
  obtain ⟨b, hb⟩ := hSep c (fun y => ∃ x : U, mem x a ∧ φ x y)
  refine ⟨b, fun y => ?_⟩
  rw [hb]
  constructor
  · exact And.right
  · rintro ⟨x, hxa, hφxy⟩
    refine ⟨?_, x, hxa, hφxy⟩
    obtain ⟨y', hy'c, hφxy'⟩ := hc x hxa
    obtain ⟨_, _, huniq⟩ := hfunc x hxa
    have hy_eq : y = y' := (huniq y hφxy).trans (huniq y' hφxy').symm
    exact hy_eq ▸ hy'c

private lemma replacement_empty_imp_separation {U : Type} (mem : U → U → Prop)
    (hRep : Replacement mem) (hEmp : HasEmpty mem) : Separation mem := by
  intro a P
  by_cases hne : ∃ x₀ : U, mem x₀ a ∧ P x₀
  · obtain ⟨x₀, hx₀a, hPx₀⟩ := hne
    let φ : U → U → Prop := fun x y => (P x ∧ y = x) ∨ (¬ P x ∧ y = x₀)
    have hfunc : ∀ x : U, mem x a → ∃! y : U, φ x y := by
      intro x _
      by_cases hPx : P x
      · refine ⟨x, Or.inl ⟨hPx, rfl⟩, fun y hy => ?_⟩
        rcases hy with ⟨_, rfl⟩ | ⟨hnPx, _⟩
        · rfl
        · exact absurd hPx hnPx
      · refine ⟨x₀, Or.inr ⟨hPx, rfl⟩, fun y hy => ?_⟩
        rcases hy with ⟨hPx', _⟩ | ⟨_, rfl⟩
        · exact absurd hPx' hPx
        · rfl
    obtain ⟨b, hb⟩ := hRep a φ hfunc
    refine ⟨b, fun y => ?_⟩
    rw [hb]
    constructor
    · rintro ⟨x, hxa, ⟨hPx, rfl⟩ | ⟨_, rfl⟩⟩
      · exact ⟨hxa, hPx⟩
      · exact ⟨hx₀a, hPx₀⟩
    · rintro ⟨hya, hPy⟩
      exact ⟨y, hya, Or.inl ⟨hPy, rfl⟩⟩
  · obtain ⟨e, he⟩ := hEmp
    refine ⟨e, fun x => ⟨fun h => absurd h (he x), fun hx => absurd ⟨x, hx⟩ hne⟩⟩

private lemma collection_without_separation :
    ∃ (U : Type) (mem : U → U → Prop),
      HasEmpty mem ∧ Collection mem ∧ ¬ Separation mem ∧ ¬ Replacement mem := by
  let mem : Bool → Bool → Prop := fun _ y => y = true
  have hEmp : HasEmpty mem := ⟨false, fun _ h => Bool.false_ne_true h⟩
  have hCol : Collection mem := by
    intro a φ htot
    refine ⟨true, fun x hxa => ?_⟩
    obtain ⟨y, hφ⟩ := htot x hxa
    exact ⟨y, rfl, hφ⟩
  have hNotSep : ¬ Separation mem := by
    intro hSep
    obtain ⟨b, hb⟩ := hSep true (fun x => x = true)
    cases b with
    | false =>
      have h := (hb true).mpr ⟨rfl, rfl⟩
      exact Bool.false_ne_true h
    | true =>
      have h := ((hb false).mp rfl).2
      exact Bool.false_ne_true h
  have hNotRep : ¬ Replacement mem := fun hRep =>
    hNotSep (replacement_empty_imp_separation mem hRep hEmp)
  exact ⟨Bool, mem, hEmp, hCol, hNotSep, hNotRep⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_464544.main :=
  ⟨OMA_Helpers.collection_separation_imp_replacement,
   OMA_Helpers.replacement_empty_imp_separation,
   OMA_Helpers.collection_without_separation⟩
