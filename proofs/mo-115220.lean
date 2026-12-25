import OMAStatements.S_mo_115220
import Mathlib.Data.Complex.Basic
import Mathlib.Logic.Equiv.Basic

open OMA.S_mo_115220

theorem OMA.solution : type_of% @OMA.S_mo_115220.main := by
  intro X
  have hcomp : ∀ (A B : Chart X) (u : Equiv.Perm X),
      (∀ i, Poly A (B.coord i ∘ u)) → ∀ f, Poly B f → Poly A (f ∘ u) := by
    intro A B u hcoord f hf
    induction hf with
    | const c => exact Poly.const c
    | var i => exact hcoord i
    | add _ _ ih1 ih2 => exact Poly.add ih1 ih2
    | mul _ _ ih1 ih2 => exact Poly.mul ih1 ih2
  have hpart1 : ∀ (A B : Chart X) (u : Equiv.Perm X),
      PolynomialIso A B u ↔ ∀ f, Poly B f ↔ Poly A (f ∘ u) := by
    intro A B u
    constructor
    · rintro ⟨hAB, hBA⟩ f
      constructor
      · exact hcomp A B u hAB f
      · intro hA
        have h := hcomp B A u.symm hBA (f ∘ u) hA
        have heq : (f ∘ u) ∘ u.symm = f := by funext x; simp
        rwa [heq] at h
    · intro h
      refine ⟨fun i => (h (B.coord i)).mp (Poly.var i), fun j => ?_⟩
      have hj : (A.coord j ∘ u.symm) ∘ u = A.coord j := by funext x; simp
      exact (h (A.coord j ∘ u.symm)).mpr (by rw [hj]; exact Poly.var j)
  refine ⟨hpart1, ?_⟩
  intro H hrefl hsymm htrans
  have horb_iff : ∀ A B : Chart X, (∃ u ∈ H, PolynomialIso A B u) ↔ orbit H A = orbit H B := by
    intro A B
    constructor
    · rintro ⟨u, hu, hiso⟩
      have hset : ∀ f, Poly B f ↔ Poly A (f ∘ u) := (hpart1 A B u).mp hiso
      ext S
      simp only [orbit, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨u.symm.trans w, htrans _ (hsymm u hu) _ hw, ?_⟩
        ext f
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro hf
          apply (hset (f ∘ (u.symm.trans w))).mpr
          have heq : (f ∘ (u.symm.trans w)) ∘ u = f ∘ w := by
            funext x; simp
          rwa [heq]
        · intro hf
          have h1 := (hset (f ∘ (u.symm.trans w))).mp hf
          have heq : (f ∘ (u.symm.trans w)) ∘ u = f ∘ w := by
            funext x; simp
          rwa [heq] at h1
      · rintro ⟨w, hw, rfl⟩
        refine ⟨u.trans w, htrans _ hu _ hw, ?_⟩
        ext f
        simp only [Set.mem_ofPred_eq]
        have heq : (f ∘ w) ∘ u = f ∘ (u.trans w) := by
          funext x; simp
        rw [← heq]
        exact hset (f ∘ w)
    · intro horb
      have hBmem : {f | Poly B f} ∈ orbit H B :=
        ⟨Equiv.refl X, hrefl, by ext f; simp⟩
      rw [← horb] at hBmem
      obtain ⟨u, hu, hS⟩ := hBmem
      refine ⟨u, hu, (hpart1 A B u).mpr fun f => ?_⟩
      have := Set.ext_iff.mp hS f
      simpa using this
  refine ⟨horb_iff, ?_⟩
  intro C A hA
  constructor
  · intro hall
    ext S
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨B, hB, rfl⟩
      exact (horb_iff B A).mp (hall B hB A hA)
    · rintro rfl
      exact ⟨A, hA, rfl⟩
  · intro hsing B hB D hD
    have hBA : orbit H B = orbit H A := by
      have : orbit H B ∈ ({orbit H A} : Set _) := hsing ▸ ⟨B, hB, rfl⟩
      simpa using this
    have hDA : orbit H D = orbit H A := by
      have : orbit H D ∈ ({orbit H A} : Set _) := hsing ▸ ⟨D, hD, rfl⟩
      simpa using this
    exact (horb_iff B D).mpr (hBA.trans hDA.symm)
