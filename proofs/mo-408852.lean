import OMAStatements.S_mo_408852
import Mathlib

open CategoryTheory OMA.S_mo_408852

theorem OMA.solution : type_of% @OMA.S_mo_408852.main := by
  constructor
  · intro C D _ _ L₁ L₂ R adj₁ adj₂
    exact ⟨adj₁.leftAdjointUniq adj₂⟩
  · intro k A M _ _ _ _ _ tr
    have hiff : commSub k A ≤ LinearMap.ker tr ↔ ∀ a b : A, tr (a * b) = tr (b * a) := by
      constructor
      · intro hle a b
        have hmem : a * b - b * a ∈ commSub k A :=
          Submodule.subset_span ⟨a, b, rfl⟩
        have hz : tr (a * b - b * a) = 0 := LinearMap.mem_ker.mp (hle hmem)
        rw [map_sub] at hz
        exact sub_eq_zero.mp hz
      · intro hcyc
        unfold commSub
        rw [Submodule.span_le]
        rintro _ ⟨a, b, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hcyc a b, sub_self]
    refine ⟨hiff, fun hcyc => ?_⟩
    have hle : commSub k A ≤ LinearMap.ker tr := hiff.mpr hcyc
    refine ⟨Submodule.liftQ (commSub k A) tr hle, fun a => rfl, ?_⟩
    intro g hg
    apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H a =>
        exact hg a
