import OMAStatements.S_mo_114697
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open OMA.S_mo_114697

private lemma alternating_map_lincomb {V ι : Type} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [DecidableEq ι]
    (u : AlternatingMap ℝ V ℝ ι) (M : Matrix ι ι ℝ) (w : ι → V) :
    u (fun p => ∑ q : ι, M p q • w q) = M.det * u w := by
  classical
  have h1 : u (fun p => ∑ q : ι, M p q • w q) =
      ∑ σ : ι → ι, (∏ p : ι, M p (σ p)) * u (fun p => w (σ p)) := by
    have hsum := u.toMultilinearMap.map_sum_finset (fun p q => M p q • w q) (fun _ => Finset.univ)
    change u (fun p => ∑ q ∈ Finset.univ, M p q • w q) = _ at hsum
    rw [hsum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simpa [smul_eq_mul] using u.map_smul_univ (fun p => M p (σ p)) (fun p => w (σ p))
  rw [h1]
  have h2 : ∑ σ : ι → ι, (∏ p : ι, M p (σ p)) * u (fun p => w (σ p)) =
      ∑ e : Equiv.Perm ι, (∏ p : ι, M p (e p)) * u (w ∘ e) := by
    have hsub : (Finset.univ.image (fun e : Equiv.Perm ι => (e : ι → ι))) ⊆ Finset.univ :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · exact Finset.sum_image (fun e₁ _ e₂ _ he => DFunLike.coe_injective he)
    · intro σ _ hnot
      have hnotinj : ¬ Function.Injective σ := by
        intro hinj
        have hbij : Function.Bijective σ := Finite.injective_iff_bijective.1 hinj
        exact hnot (Finset.mem_image.2 ⟨Equiv.ofBijective σ hbij, Finset.mem_univ _, rfl⟩)
      simp only [Function.Injective, not_forall] at hnotinj
      obtain ⟨p₁, p₂, heq, hne⟩ := hnotinj
      have hu0 : u (fun p => w (σ p)) = 0 :=
        u.map_eq_zero_of_eq (fun p => w (σ p)) (congrArg w heq) hne
      rw [hu0, mul_zero]
  rw [h2, ← Matrix.det_transpose, Matrix.det_apply']
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [u.map_perm w e]
  simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_114697.main := by
  intro V _ _ k m u H v b b' C A hH hb' hA
  let M : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ :=
    Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 C A
  have hMdet : M.det = A.det := by
    simp [M, Matrix.det_fromBlocks_zero₁₂]
  have helim : Sum.elim v b' = fun p => ∑ q : Fin k ⊕ Fin m, M p q • Sum.elim v b q := by
    ext p
    cases p with
    | inl i =>
      simp only [Sum.elim_inl, Fintype.sum_sum_type, M, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hne
        simp [Matrix.one_apply, hne.symm]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
    | inr j =>
      simp only [Sum.elim_inr, Fintype.sum_sum_type, M, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂]
      exact hb' j
  have hnum : |u (Sum.elim v b')| = |A.det| * |u (Sum.elim v b)| := by
    rw [helim, alternating_map_lincomb, hMdet, abs_mul]
  let G : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => H (b i) (b j)
  let G' : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => H (b' i) (b' j)
  have hG' : G' = A * G * A.transpose := by
    ext i j
    simp only [G', G, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hb' i, map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply,
        map_sum, LinearMap.sum_apply]
    have hzero1 : ∑ r : Fin k, H (C i r • v r) (b' j) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [map_smul, LinearMap.smul_apply, (hH r _).1, smul_zero]
    rw [hzero1, zero_add]
    have hstep : ∀ s : Fin m,
        H (A i s • b s) (b' j) =
          ∑ t : Fin m, A i s * H (b s) (b t) * A j t := by
      intro s
      rw [hb' j, map_smul, LinearMap.smul_apply, map_add, map_sum, map_sum]
      have hzero2 : ∑ r' : Fin k, H (b s) (C j r' • v r') = 0 := by
        refine Finset.sum_eq_zero fun r' _ => ?_
        rw [map_smul, (hH r' _).2, smul_zero]
      rw [hzero2, zero_add, Finset.smul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_smul, smul_eq_mul, smul_eq_mul]
      ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_mul]
  have hdetG' : G'.det = A.det ^ 2 * G.det := by
    rw [hG', Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hden : Real.sqrt |G'.det| = |A.det| * Real.sqrt |G.det| := by
    rw [hdetG', abs_mul, abs_pow, Real.sqrt_mul (sq_nonneg |A.det|), Real.sqrt_sq (abs_nonneg _)]
  change |u (Sum.elim v b')| / Real.sqrt |G'.det| = |u (Sum.elim v b)| / Real.sqrt |G.det|
  rw [hnum, hden, mul_div_mul_left _ _ (abs_ne_zero.2 hA)]
