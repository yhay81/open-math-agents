import OMAStatements.S_mo_420740
import Mathlib

open OMA.S_mo_420740

theorem OMA.solution : type_of% @OMA.S_mo_420740.main := by
  have hind : ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [Algebra.IsSeparable K L],
      IndFiniteEtale K L := by
    intro K L _ _ _ _ s
    let E : IntermediateField K L := IntermediateField.adjoin K (s : Set L)
    have : Finite (s : Set L) := s.finite_toSet
    have hfd : Module.Finite K E :=
      IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
    have : Algebra.IsSeparable K E :=
      Algebra.isSeparable_tower_bot_of_isSeparable K E L
    have : Algebra.FormallyEtale K E := Algebra.FormallyEtale.of_isSeparable K E
    have : Algebra.FinitePresentation K E := Algebra.FinitePresentation.of_finiteType.mp inferInstance
    exact ⟨E, fun x hx => IntermediateField.subset_adjoin K (s : Set L) hx, hfd,
      ⟨inferInstance, inferInstance⟩⟩
  have hiff : ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [Algebra.IsSeparable K L],
      Algebra.Etale K L ↔ Module.Finite K L := by
    intro K L _ _ _ _
    constructor
    · intro het
      have : Algebra.FinitePresentation K L := het.finitePresentation
      have : Algebra.FiniteType K L := Algebra.FiniteType.of_finitePresentation
      exact Algebra.IsIntegral.finite
    · intro hfin
      have : Module.Finite K L := hfin
      have : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
      have : Algebra.FinitePresentation K L := Algebra.FinitePresentation.of_finiteType.mp inferInstance
      exact ⟨inferInstance, inferInstance⟩
  refine ⟨fun K L _ _ _ _ => ⟨hind K L, hiff K L⟩, ?_⟩
  intro K _ _
  have hinf : ¬ Module.Finite K (AlgebraicClosure K) := by
    intro hfin
    have : Finite (AlgebraicClosure K) := Module.finite_of_finite K
    exact not_finite (AlgebraicClosure K)
  refine ⟨hind K (AlgebraicClosure K), ?_, fun het => hinf ((hiff K (AlgebraicClosure K)).mp het)⟩
  exact Algebra.FormallyEtale.of_isSeparable K (AlgebraicClosure K)
