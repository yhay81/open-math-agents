import OMAStatements.S_mo_402858
import Mathlib

namespace OMA.S_mo_402858.Proof

theorem solution :
    (∀ A : Set ZFSet.{0}, (∃ B : Set ZFSet.{0}, ElemOf A B) ↔ IsSetClass A) ∧
    ¬ IsSetClass russell ∧
    (∀ B : Set ZFSet.{0}, ¬ ElemOf russell B) ∧
    (∃ A : Set ZFSet.{0}, A = russell) ∧
    singletonClass russell = ∅ ∧
    (∀ A : Set ZFSet.{0}, ¬ IsSetClass A ↔ singletonClass A = ∅) ∧
    (∀ x : ZFSet.{0}, singletonClass (toClass x) = {x}) ∧
    russell = Set.univ ∧
    ¬ IsSetClass Set.univ := by
  have h1 : ∀ A : Set ZFSet.{0}, (∃ B : Set ZFSet.{0}, ElemOf A B) ↔ IsSetClass A := by
    intro A
    constructor
    · rintro ⟨_, x, hx, _⟩; exact ⟨x, hx⟩
    · rintro ⟨x, hx⟩; exact ⟨Set.univ, x, hx, Set.mem_univ x⟩
  have h2 : ¬ IsSetClass russell := by
    rintro ⟨x, hx⟩
    have hmem : x ∈ x ↔ x ∉ x := by
      have := Set.ext_iff.1 hx x
      exact this
    tauto
  have h3 : ∀ B : Set ZFSet.{0}, ¬ ElemOf russell B := fun B h => h2 ((h1 russell).1 ⟨B, h⟩)
  have h4 : ∃ A : Set ZFSet.{0}, A = russell := ⟨russell, rfl⟩
  have h6 : ∀ A : Set ZFSet.{0}, ¬ IsSetClass A ↔ singletonClass A = ∅ := by
    intro A
    rw [Set.eq_empty_iff_forall_notMem]
    simp only [IsSetClass, singletonClass, Set.mem_ofPred_eq, not_exists]
  have h5 : singletonClass russell = ∅ := (h6 russell).1 h2
  have h7 : ∀ x : ZFSet.{0}, singletonClass (toClass x) = {x} := by
    intro x
    ext y
    simp only [singletonClass, toClass, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      apply ZFSet.ext
      intro z
      exact Set.ext_iff.1 h z
    · rintro rfl; rfl
  have h8 : russell = Set.univ := by
    ext x
    simp only [russell, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro hx
    have hne : ({x} : ZFSet.{0}) ≠ ∅ := by
      intro h
      have : x ∈ (∅ : ZFSet.{0}) := h ▸ (ZFSet.mem_singleton.2 rfl)
      exact ZFSet.notMem_empty x this
    obtain ⟨y, hy, hdisj⟩ := ZFSet.regularity {x} hne
    have hyx : y = x := ZFSet.mem_singleton.1 hy
    rw [hyx] at hdisj
    have hxmem : x ∈ ({x} : ZFSet.{0}) ∩ x := ZFSet.mem_inter.2 ⟨ZFSet.mem_singleton.2 rfl, hx⟩
    rw [hdisj] at hxmem
    exact ZFSet.notMem_empty x hxmem
  have h9 : ¬ IsSetClass Set.univ := h8 ▸ h2
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end OMA.S_mo_402858.Proof

theorem OMA.solution : type_of% @OMA.S_mo_402858.main :=
  OMA.S_mo_402858.Proof.solution
