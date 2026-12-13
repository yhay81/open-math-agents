import OMAStatements.S_mo_497924
import Mathlib.RingTheory.Ideal.Quotient.Operations

open OMA.S_mo_497924

private lemma evalRel_add {R : Type} [CommRing R] {e d : ℕ}
    (u v : Fin e ⊕ Fin d → R) (i : Fin e) :
    evalRel (u + v) i = evalRel u i + evalRel v i := by
  simp only [evalRel, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  ring

private lemma evalRel_smul {R : Type} [CommRing R] {e d : ℕ}
    (r : R) (u : Fin e ⊕ Fin d → R) (i : Fin e) :
    evalRel (r • u) i = MvPolynomial.C r * evalRel u i := by
  simp only [evalRel, Pi.smul_apply, smul_eq_mul, map_mul, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma evalRel_zero {R : Type} [CommRing R] {e d : ℕ} (i : Fin e) :
    evalRel (0 : Fin e ⊕ Fin d → R) i = 0 := by
  simp [evalRel]

theorem OMA.solution : type_of% @OMA.S_mo_497924.main := by
  intro R _ e d K hK
  have hfg : (grassIdeal R e d K).FG := by
    rcases hK with ⟨S, hS⟩
    classical
    refine ⟨(S ×ˢ (Finset.univ : Finset (Fin e))).image (fun p => evalRel p.1 p.2), ?_⟩
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro q hq
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hq) with ⟨⟨w, i⟩, hwi, rfl⟩
      have hw : w ∈ K := by
        rw [← hS]
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_product.mp hwi).1)
      exact Ideal.subset_span ⟨w, hw, i, rfl⟩
    · rw [grassIdeal, Ideal.span_le]
      rintro q ⟨w, hw, i, rfl⟩
      rw [← hS] at hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        apply Ideal.subset_span
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨(x, i), Finset.mem_product.mpr ⟨Finset.mem_coe.mp hx, Finset.mem_univ i⟩, rfl⟩)
      | zero =>
        rw [evalRel_zero]
        exact Submodule.zero_mem _
      | add x y _ _ hx hy =>
        rw [evalRel_add]
        exact Submodule.add_mem _ hx hy
      | smul r x _ hx =>
        rw [evalRel_smul]
        exact Ideal.mul_mem_left _ (MvPolynomial.C r) hx
  have hfp : Algebra.FinitePresentation R
      (MvPolynomial (Fin e × Fin d) R ⧸ grassIdeal R e d K) :=
    Algebra.FinitePresentation.quotient hfg
  refine ⟨hfg, hfp, ?_⟩
  intro B _ _ φ
  rw [grassIdeal, Ideal.span_le]
  constructor
  · intro h w hw i
    have hmem : evalRel w i ∈ RingHom.ker φ.toRingHom := h ⟨w, hw, i, rfl⟩
    rw [RingHom.mem_ker] at hmem
    simpa [evalRel, map_add, map_sum, map_mul, AlgHom.commutes] using hmem
  · rintro h q ⟨w, hw, i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simpa [evalRel, map_add, map_sum, map_mul, AlgHom.commutes] using h w hw i
