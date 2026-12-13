import OMAStatements.S_mo_104584
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Ideal.Quotient.Operations

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_104584.main := by
  intro k F ι _ _ _ A hfg hff hexh
  have hfield : ∀ i, IsField (A i) := by
    intro i
    have : Module.FaithfullyFlat (A i) F := hff i
    refine
      { exists_pair_ne := ⟨0, 1, zero_ne_one⟩
        mul_comm := mul_comm
        mul_inv_cancel := fun {a} ha => ?_ }
    have haF : (a : F) ≠ 0 := by
      intro h0
      exact ha (Subtype.ext h0)
    have htriv : ¬ Nontrivial ((A i ⧸ Ideal.span ({a} : Set (A i))) ⊗[A i] F) := by
      intro hnt
      have hall : ∀ z : (A i ⧸ Ideal.span ({a} : Set (A i))) ⊗[A i] F, z = 0 := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => rfl
        | tmul q x =>
          have hx : x = a • ((a : F)⁻¹ * x) := by
            change x = (a : F) * ((a : F)⁻¹ * x)
            rw [← mul_assoc, mul_inv_cancel₀ haF, one_mul]
          rw [hx, ← TensorProduct.smul_tmul]
          have hq : a • q = 0 := by
            induction q using Submodule.Quotient.induction_on with
            | _ b =>
              change Submodule.Quotient.mk (a * b) = 0
              rw [Submodule.Quotient.mk_eq_zero]
              exact Ideal.mul_mem_right b _ (Ideal.subset_span (Set.mem_singleton a))
          rw [hq, TensorProduct.zero_tmul]
        | add u v hu hv => rw [hu, hv, add_zero]
      rcases hnt with ⟨z₁, z₂, hne⟩
      exact hne ((hall z₁).trans (hall z₂).symm)
    have hnotnt : ¬ Nontrivial (A i ⧸ Ideal.span ({a} : Set (A i))) := by
      intro hnt
      exact htriv ((Module.FaithfullyFlat.nontrivial_tensorProduct_iff_left
        (R := A i) (M := A i ⧸ Ideal.span ({a} : Set (A i))) (N := F)).2 hnt)
    have htop : Ideal.span ({a} : Set (A i)) = ⊤ := by
      by_contra hne
      apply hnotnt
      refine ⟨⟨Ideal.Quotient.mk _ 0, Ideal.Quotient.mk _ 1, fun h => ?_⟩⟩
      have h1 : (1 : A i) ∈ Ideal.span ({a} : Set (A i)) := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, ← h, map_zero]
      exact hne (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    rw [Ideal.span_singleton_eq_top] at htop
    rcases htop with ⟨u, hu⟩
    exact ⟨(u⁻¹ : (A i)ˣ), by rw [← hu, Units.mul_inv]⟩
  refine ⟨hfield, ?_⟩
  constructor
  intro x
  rcases hexh x with ⟨i, hxi⟩
  let _ : Field (A i) := (hfield i).toField
  have _ : Algebra.FiniteType k (A i) := (Subalgebra.fg_iff_finiteType (A i)).1 (hfg i)
  have _ : Module.Finite k (A i) := finite_of_finite_type_of_isJacobsonRing k (A i)
  have halg : IsAlgebraic k (⟨x, hxi⟩ : A i) := Algebra.IsAlgebraic.isAlgebraic (⟨x, hxi⟩ : A i)
  rcases halg with ⟨p, hp0, hpeval⟩
  refine ⟨p, hp0, ?_⟩
  have h1 := congrArg (A i).val hpeval
  rw [map_zero] at h1
  change Polynomial.aeval ((A i).val ⟨x, hxi⟩) p = 0
  rw [Polynomial.aeval_algHom_apply]
  exact h1
