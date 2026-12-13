import OMAStatements.S_mo_94903
import Mathlib.Analysis.LocallyConvex.WithSeminorms

open OMA.S_mo_94903

namespace OMA.P_mo_94903

theorem projective_dual_iff {E ι : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [Nonempty ι] (p : SeminormFamily ℝ E ι)
    (hp : WithSeminorms p) (hdir : Directed (· ≤ ·) p) (f : E →ₗ[ℝ] ℝ) :
    Continuous f ↔ ∃ i : ι, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, |f x| ≤ C * p i x := by
  constructor
  · intro hf
    let q : Seminorm ℝ E := (normSeminorm ℝ ℝ).comp f
    have hq_cont : Continuous q := continuous_norm.comp hf
    obtain ⟨s, C, -, hle⟩ := Seminorm.bound_of_continuous hp q hq_cont
    have hdom : ∀ t : Finset ι, ∃ i : ι, ∀ j ∈ t, p j ≤ p i := by
      classical
      intro t
      induction t using Finset.induction_on with
      | empty =>
        obtain ⟨i₀⟩ := ‹Nonempty ι›
        exact ⟨i₀, by simp⟩
      | @insert a s' _ ih =>
        obtain ⟨i', hi'⟩ := ih
        obtain ⟨i, hia, hii'⟩ := hdir a i'
        refine ⟨i, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact hia
        · exact (hi' j hj').trans hii'
    obtain ⟨i, hi⟩ := hdom s
    refine ⟨i, (C : ℝ), NNReal.coe_nonneg C, fun x => ?_⟩
    have hx : q x ≤ (C • s.sup p) x := hle x
    have hsup : (s.sup p) x ≤ p i x := by
      have hle_sup : s.sup p ≤ p i := Finset.sup_le fun j hj => hi j hj
      exact hle_sup x
    have h1 : |f x| ≤ (C : ℝ) * (s.sup p) x := by
      simpa [q, Real.norm_eq_abs, FunLike.coe_smul, Pi.smul_apply, NNReal.smul_def,
        smul_eq_mul] using hx
    exact h1.trans (mul_le_mul_of_nonneg_left hsup (NNReal.coe_nonneg C))
  · rintro ⟨i, C, hC, hbound⟩
    have hbdd : Seminorm.IsBounded p (fun _ : Fin 1 => normSeminorm ℝ ℝ) f := by
      intro _
      refine ⟨{i}, ⟨C, hC⟩, ?_⟩
      intro x
      simp only [Finset.sup_singleton, Seminorm.comp_apply, coe_normSeminorm, Real.norm_eq_abs]
      exact hbound x
    exact WithSeminorms.continuous_of_isBounded hp (norm_withSeminorms ℝ ℝ) f hbdd

theorem inductive_dual_iff {I E : Type} {F : I → Type} [∀ i, TopologicalSpace (F i)]
    [AddCommGroup E] [Module ℝ E] (ι : ∀ i, F i → E) (f : E →ₗ[ℝ] ℝ) :
    @Continuous E ℝ (lcInductiveTopology ι) _ f ↔ ∀ i, Continuous (f ∘ ι i) := by
  constructor
  · intro hf i
    let _ : TopologicalSpace E := lcInductiveTopology ι
    have hι : Continuous (ι i) :=
      continuous_sInf_rng.mpr fun t ht => ht.2.2.2 i
    exact hf.comp hι
  · intro hcomp
    let tf : TopologicalSpace E := TopologicalSpace.induced f inferInstance
    let _ : TopologicalSpace E := tf
    have hws : WithSeminorms (fun _ : Fin 1 => (normSeminorm ℝ ℝ).comp f) :=
      f.withSeminorms_induced (norm_withSeminorms ℝ ℝ)
    have htf_mem : tf ∈ { t : TopologicalSpace E |
        let _ := t
        LocallyConvexSpace ℝ E ∧
        IsTopologicalAddGroup E ∧
        ContinuousSMul ℝ E ∧
        ∀ i, Continuous (ι i) } := by
      refine ⟨hws.toLocallyConvexSpace, hws.topologicalAddGroup, hws.continuousSMul, fun i => ?_⟩
      exact continuous_induced_rng.mpr (hcomp i)
    have hle : lcInductiveTopology ι ≤ tf := sInf_le htf_mem
    exact (@continuous_iff_le_induced E ℝ f (lcInductiveTopology ι) _).mpr hle

end OMA.P_mo_94903

theorem OMA.solution : type_of% @OMA.S_mo_94903.main :=
  ⟨fun p hp hdir f => OMA.P_mo_94903.projective_dual_iff p hp hdir f,
   fun ι f => OMA.P_mo_94903.inductive_dual_iff ι f⟩
