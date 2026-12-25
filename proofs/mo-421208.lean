import OMAStatements.S_mo_421208
import Mathlib

open OMA.S_mo_421208
open scoped Matrix

private lemma toC_zero {N : ℕ} : toC (0 : Fin N → ℝ) = 0 := by ext i; simp [toC]
private lemma toC_add {N : ℕ} (v w : Fin N → ℝ) : toC (v + w) = toC v + toC w := by
  ext i; simp [toC]
private lemma toC_sub {N : ℕ} (v w : Fin N → ℝ) : toC (v - w) = toC v - toC w := by
  ext i; simp [toC]
private lemma toC_smul {N : ℕ} (r : ℝ) (v : Fin N → ℝ) : toC (r • v) = (r : ℂ) • toC v := by
  ext i; simp [toC]
private lemma toC_inj {N : ℕ} : Function.Injective (toC (N := N)) := fun v w h =>
  funext fun i => Complex.ofReal_injective (congr_fun h i)

private lemma conjV_add {N : ℕ} (v w : Fin N → ℂ) : conjV (v + w) = conjV v + conjV w := by
  ext i; simp [conjV]
private lemma conjV_smul {N : ℕ} (c : ℂ) (v : Fin N → ℂ) :
    conjV (c • v) = (starRingEnd ℂ) c • conjV v := by
  ext i; simp [conjV]
private lemma conjV_conjV {N : ℕ} (v : Fin N → ℂ) : conjV (conjV v) = v := by
  ext i; simp [conjV]
private lemma conjV_toC {N : ℕ} (v : Fin N → ℝ) : conjV (toC v) = toC v := by
  ext i; simp [conjV, toC]
private lemma add_conjV_eq_toC {N : ℕ} (w : Fin N → ℂ) :
    w + conjV w = toC (fun i => 2 * (w i).re) := by
  ext i; simp [conjV, toC, Complex.add_conj]

private lemma linIndep_conjV {N b : ℕ} {g : Fin b → Fin N → ℂ} (hg : LinearIndependent ℂ g) :
    LinearIndependent ℂ (fun j => conjV (g j)) := by
  rw [Fintype.linearIndependent_iff] at hg ⊢
  intro c hc
  have h1 : ∑ j, (starRingEnd ℂ) (c j) • g j = 0 := by
    have hconj := congr_arg conjV hc
    have hzero : conjV (0 : Fin N → ℂ) = 0 := by ext i; simp [conjV]
    rw [hzero] at hconj
    have hsum : conjV (∑ j, c j • conjV (g j)) = ∑ j, (starRingEnd ℂ) (c j) • g j := by
      ext i
      simp only [conjV, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
    rwa [hsum] at hconj
  intro j
  have := hg (fun j => (starRingEnd ℂ) (c j)) h1 j
  simpa using congr_arg (starRingEnd ℂ) this

private lemma contDiffOn_matrix_inv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {N : ℕ} {M : E → Matrix (Fin N) (Fin N) ℂ}
    (hM : ∀ i j, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => M t i j) U)
    (hdet : ∀ t ∈ U, (M t).det ≠ 0) :
    ∀ i j, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (M t)⁻¹ i j) U := by
  have hdet_cd : ∀ (m : ℕ) (A : E → Matrix (Fin m) (Fin m) ℂ),
      (∀ i j, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => A t i j) U) →
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (A t).det) U := by
    intro m A hA
    have heq : (fun t => (A t).det) = fun t =>
        ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin m, A t (σ i) i :=
      funext fun t => by rw [Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul ?_
    have hprod_cd : ∀ (S : Finset (Fin m)),
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => ∏ i ∈ S, A t (σ i) i) U := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty] using contDiffOn_const
      | insert i S hi ih =>
        have : (fun t => ∏ j ∈ insert i S, A t (σ j) j) =
            fun t => A t (σ i) i * ∏ j ∈ S, A t (σ j) j :=
          funext fun t => Finset.prod_insert hi
        rw [this]
        exact (hA (σ i) i).mul ih
    exact hprod_cd Finset.univ
  have hdet_inv : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => ((M t).det)⁻¹) U :=
    (hdet_cd N M hM).inv hdet
  intro i j
  have heq : (fun t => (M t)⁻¹ i j) = fun t =>
      ((M t).det)⁻¹ * (M t).adjugate i j := funext fun t => by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
    simp [Ring.inverse_eq_inv']
  rw [heq]
  refine hdet_inv.mul ?_
  have hadj : (fun t => (M t).adjugate i j) = fun t =>
      (Matrix.updateRow (M t) j (Pi.single (M := fun _ => ℂ) i (1 : ℂ))).det :=
    funext fun t => Matrix.adjugate_apply (M t) i j
  rw [hadj]
  refine hdet_cd N _ fun p q => ?_
  by_cases hp : p = j
  · subst hp
    have : (fun t => Matrix.updateRow (M t) p (Pi.single (M := fun _ => ℂ) i (1 : ℂ)) p q) =
        fun _ => Pi.single (M := fun _ => ℂ) i (1 : ℂ) q := funext fun t => by simp
    rw [this]; exact contDiffOn_const
  · have : (fun t => Matrix.updateRow (M t) j (Pi.single (M := fun _ => ℂ) i (1 : ℂ)) p q) =
        fun t => M t p q := funext fun t => by simp [hp]
    rw [this]; exact hM p q

private lemma isCompl_finrank_eq {N a b : ℕ} {f : Fin a → Fin N → ℂ} {g : Fin b → Fin N → ℂ}
    (hf : LinearIndependent ℂ f) (hg : LinearIndependent ℂ g)
    (hcompl : IsCompl (Submodule.span ℂ (Set.range f)) (Submodule.span ℂ (Set.range fun j => conjV (g j)))) :
    a + b = N := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℂ (Set.range f)) (Submodule.span ℂ (Set.range fun j => conjV (g j)))
  rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
    Module.finrank_pi, Fintype.card_fin] at h1
  rw [finrank_span_eq_card hf, finrank_span_eq_card (linIndep_conjV hg),
    Fintype.card_fin, Fintype.card_fin] at h1
  exact h1.symm

private lemma real11_finrank {N a b : ℕ} {f : Fin a → Fin N → ℂ} {g : Fin b → Fin N → ℂ}
    (hf : LinearIndependent ℂ f) (hg : LinearIndependent ℂ g)
    (hle : ∀ j, g j ∈ Submodule.span ℂ (Set.range f))
    (hcompl : IsCompl (Submodule.span ℂ (Set.range f)) (Submodule.span ℂ (Set.range fun j => conjV (g j)))) :
    Module.finrank ℝ (Real11 (Submodule.span ℂ (Set.range f))) + b = a := by
  let F1 := Submodule.span ℂ (Set.range f)
  let Gbar := Submodule.span ℂ (Set.range fun j => conjV (g j))
  have habN : a + b = N := isCompl_finrank_eq hf hg hcompl
  let pG : (Fin N → ℂ) →ₗ[ℂ] Gbar := Submodule.linearProjOfIsCompl Gbar F1 hcompl.symm
  let eG : Gbar ≃ₗ[ℂ] (Fin b → ℂ) :=
    (LinearEquiv.ofEq _ _ rfl).trans
      ((Module.Basis.span (linIndep_conjV hg)).equivFun)
  let φ : (Fin N → ℝ) →ₗ[ℝ] (Fin b → ℂ) :=
    { toFun := fun v => eG (pG (toC v))
      map_add' := fun v w => by rw [toC_add, map_add, map_add]
      map_smul' := fun r v => by
        rw [toC_smul]
        change eG (pG ((r : ℂ) • toC v)) = r • eG (pG (toC v))
        rw [map_smul, map_smul]; rfl }
  have hker : LinearMap.ker φ = Real11 F1 := by
    ext v
    change eG (pG (toC v)) = 0 ↔ toC v ∈ F1
    rw [map_eq_zero_iff eG eG.injective]
    exact Submodule.linearProjOfIsCompl_apply_eq_zero_iff hcompl.symm
  have hsurj : Function.Surjective φ := by
    intro z
    let w : Fin N → ℂ := ∑ j : Fin b, z j • conjV (g j)
    have hw_G : w ∈ Gbar := Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hcw_F : conjV w ∈ F1 := by
      have heq : conjV w = ∑ j : Fin b, (starRingEnd ℂ) (z j) • g j := by
        ext i; simp [w, conjV, map_sum, map_mul]
      rw [heq]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (hle j)
    let v : Fin N → ℝ := fun i => 2 * (w i).re
    refine ⟨v, ?_⟩
    have hv_eq : toC v = w + conjV w := (add_conjV_eq_toC w).symm
    change eG (pG (toC v)) = z
    rw [hv_eq, map_add]
    have hp1 : pG w = ⟨w, hw_G⟩ := Submodule.linearProjOfIsCompl_apply_left hcompl.symm ⟨w, hw_G⟩
    have hp2 : pG (conjV w) = 0 :=
      (Submodule.linearProjOfIsCompl_apply_eq_zero_iff hcompl.symm).mpr hcw_F
    rw [hp1, hp2, add_zero]
    ext j
    let B := Module.Basis.span (linIndep_conjV hg)
    have hw_eq : (⟨w, hw_G⟩ : Gbar) = ∑ k : Fin b, z k • B k := by
      apply Subtype.ext
      change w = Submodule.subtype Gbar (∑ k, z k • B k)
      simp only [map_sum, map_smul, Submodule.coe_subtype, B, Module.Basis.span_apply, w]
    change B.repr ⟨w, hw_G⟩ j = z j
    rw [hw_eq, map_sum, Finsupp.finset_sum_apply]
    rw [Finset.sum_eq_single j]
    · rw [map_smul, B.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · intro k _ hkj
      rw [map_smul, B.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne hkj.symm, smul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ j)).elim
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker] at hrn
  have hdim_Cb : Module.finrank ℝ (Fin b → ℂ) = 2 * b := by
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex]
    ring
  have hdim_RN : Module.finrank ℝ (Fin N → ℝ) = N := by
    rw [Module.finrank_pi, Fintype.card_fin]
  rw [hdim_Cb, hdim_RN] at hrn
  dsimp only [F1] at hrn
  omega

theorem OMA.solution : type_of% @OMA.S_mo_421208.main := by
  refine ⟨?_, ?_⟩
  · intro E _ _ U N a b f g hU ⟨hsm_f, hsm_g, hind_f, hind_g, hle_g, hodge⟩
    have hrank : ∀ t ∈ U,
        Module.finrank ℝ (Real11 (Submodule.span ℂ (Set.range fun i => f i t))) + b = a :=
      fun t ht => real11_finrank (hind_f t ht) (hind_g t ht) (hle_g t ht) (hodge t ht)
    refine ⟨hrank, ?_⟩
    intro t₀ ht₀
    have habN : a + b = N := isCompl_finrank_eq (hind_f t₀ ht₀) (hind_g t₀ ht₀) (hodge t₀ ht₀)
    have hblea : b ≤ a := by
      have := hrank t₀ ht₀; omega
    let eqv : Fin a ⊕ Fin b ≃ Fin N := (finSumFinEquiv).trans (finCongr habN)
    let M : E → Matrix (Fin N) (Fin N) ℂ := fun t =>
      Matrix.of fun r c =>
        match eqv.symm c with
        | Sum.inl i => f i t r
        | Sum.inr j => conjV (g j t) r
    have hM_cd : ∀ r c, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => M t r c) U := by
      intro r c
      dsimp only [M, Matrix.of_apply]
      cases eqv.symm c with
      | inl i => exact (contDiffOn_pi.mp (hsm_f i)) r
      | inr j =>
        have hc : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => g j t r) U :=
          (contDiffOn_pi.mp (hsm_g j)) r
        exact Complex.conjCLE.contDiff.comp_contDiffOn hc
    have hM_det : ∀ t ∈ U, (M t).det ≠ 0 := by
      intro t ht
      have hcols : LinearIndependent ℂ (fun c : Fin N => fun r : Fin N => M t r c) := by
        rw [Fintype.linearIndependent_iff]
        intro d hd
        let d1 : Fin a → ℂ := fun i => d (eqv (Sum.inl i))
        let d2 : Fin b → ℂ := fun j => d (eqv (Sum.inr j))
        have hsum_split : (∑ i : Fin a, d1 i • f i t) + (∑ j : Fin b, d2 j • conjV (g j t)) = 0 := by
          rw [← hd]
          conv_rhs => rw [← eqv.sum_comp]
          rw [Fintype.sum_sum_type]
          congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by simp [M, d1, d2]
        have h1_mem : ∑ i : Fin a, d1 i • f i t ∈ Submodule.span ℂ (Set.range fun i => f i t) :=
          Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        have h2_mem : ∑ j : Fin b, d2 j • conjV (g j t) ∈
            Submodule.span ℂ (Set.range fun j => conjV (g j t)) :=
          Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        have h1_eq : ∑ i : Fin a, d1 i • f i t = -(∑ j : Fin b, d2 j • conjV (g j t)) :=
          eq_neg_of_add_eq_zero_left hsum_split
        have h1_0 : ∑ i : Fin a, d1 i • f i t = 0 := by
          have hinf : ∑ i : Fin a, d1 i • f i t ∈
              Submodule.span ℂ (Set.range fun i => f i t) ⊓
                Submodule.span ℂ (Set.range fun j => conjV (g j t)) :=
            ⟨h1_mem, by rw [h1_eq]; exact Submodule.neg_mem _ h2_mem⟩
          rwa [(hodge t ht).inf_eq_bot, Submodule.mem_bot] at hinf
        have h2_0 : ∑ j : Fin b, d2 j • conjV (g j t) = 0 := by
          rwa [h1_0, zero_add] at hsum_split
        have hd1 := Fintype.linearIndependent_iff.mp (hind_f t ht) d1 h1_0
        have hd2 := Fintype.linearIndependent_iff.mp (linIndep_conjV (hind_g t ht)) d2 h2_0
        intro c
        obtain ⟨s, rfl⟩ := eqv.surjective c
        cases s with
        | inl i => exact hd1 i
        | inr j => exact hd2 j
      intro h0
      have hsing : ∃ v : Fin N → ℂ, v ≠ 0 ∧ (M t).mulVec v = 0 :=
        Matrix.exists_mulVec_eq_zero_iff.mpr h0
      obtain ⟨v, hv, hMv⟩ := hsing
      have hv0 : v = 0 := funext (Fintype.linearIndependent_iff.mp hcols v (by
        ext r; simpa [Matrix.mulVec, dotProduct, mul_comm] using congr_fun hMv r))
      exact hv hv0
    have hMinv_cd := contDiffOn_matrix_inv hM_cd hM_det
    -- Smooth projection Q : E → (Fin N → ℝ) → (Fin N → ℝ) onto Real11 (F1 t)
    let wPart : E → (Fin N → ℝ) → (Fin N → ℂ) := fun t v =>
      ∑ j : Fin b, ((M t)⁻¹.mulVec (toC v) (eqv (Sum.inr j))) • conjV (g j t)
    let Q : E → (Fin N → ℝ) → (Fin N → ℝ) := fun t v i =>
      v i - 2 * (wPart t v i).re
    have hQ_mem : ∀ t ∈ U, ∀ v : Fin N → ℝ,
        Q t v ∈ Real11 (Submodule.span ℂ (Set.range fun i => f i t)) := by
      intro t ht v
      change toC (Q t v) ∈ Submodule.span ℂ (Set.range fun i => f i t)
      have hdecomp : toC v =
          (∑ i : Fin a, ((M t)⁻¹.mulVec (toC v) (eqv (Sum.inl i))) • f i t) + wPart t v := by
        have hmul : (M t).mulVec ((M t)⁻¹.mulVec (toC v)) = toC v := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hM_det t ht)),
            Matrix.one_mulVec]
        ext r
        have hr := congr_fun hmul r
        conv_lhs => rw [← hr]
        simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, wPart]
        conv_lhs => rw [← eqv.sum_comp]
        rw [Fintype.sum_sum_type]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by simp [M, mul_comm]
      have hw_F1 : conjV (wPart t v) ∈ Submodule.span ℂ (Set.range fun i => f i t) := by
        have heq : conjV (wPart t v) =
            ∑ j : Fin b, (starRingEnd ℂ) ((M t)⁻¹.mulVec (toC v) (eqv (Sum.inr j))) • g j t := by
          ext r; simp [wPart, conjV, map_sum, map_mul]
        rw [heq]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hle_g t ht j)
      have hQ_eq : toC (Q t v) =
          (∑ i : Fin a, ((M t)⁻¹.mulVec (toC v) (eqv (Sum.inl i))) • f i t) - conjV (wPart t v) := by
        have h1 : toC (Q t v) = toC v - (wPart t v + conjV (wPart t v)) := by
          rw [add_conjV_eq_toC, ← toC_sub]; rfl
        rw [h1]
        conv_lhs => arg 1; rw [hdecomp]
        abel
      rw [hQ_eq]
      refine Submodule.sub_mem _ ?_ hw_F1
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hQ_id : ∀ t ∈ U, ∀ v ∈ Real11 (Submodule.span ℂ (Set.range fun i => f i t)),
        Q t v = v := by
      intro t ht v hv
      have hdecomp : toC v =
          (∑ i : Fin a, ((M t)⁻¹.mulVec (toC v) (eqv (Sum.inl i))) • f i t) + wPart t v := by
        have hmul : (M t).mulVec ((M t)⁻¹.mulVec (toC v)) = toC v := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hM_det t ht)),
            Matrix.one_mulVec]
        ext r
        have hr := congr_fun hmul r
        conv_lhs => rw [← hr]
        simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, wPart]
        conv_lhs => rw [← eqv.sum_comp]
        rw [Fintype.sum_sum_type]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by simp [M, mul_comm]
      have hw_mem : wPart t v ∈
          Submodule.span ℂ (Set.range fun i => f i t) ⊓
            Submodule.span ℂ (Set.range fun j => conjV (g j t)) := by
        refine ⟨?_, Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩
        have : wPart t v = toC v - ∑ i : Fin a, ((M t)⁻¹.mulVec (toC v) (eqv (Sum.inl i))) • f i t :=
          eq_sub_of_add_eq' hdecomp.symm
        rw [this]
        exact Submodule.sub_mem _ hv (Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      rw [(hodge t ht).inf_eq_bot, Submodule.mem_bot] at hw_mem
      ext i; simp [Q, hw_mem]
    have hQ_cd : ∀ v : Fin N → ℝ, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => Q t v) U := by
      intro v
      refine contDiffOn_pi.mpr fun r => ?_
      have hw_cd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => wPart t v r) U := by
        have heq : (fun t => wPart t v r) = fun t =>
            ∑ j : Fin b, ((∑ c : Fin N, (M t)⁻¹ (eqv (Sum.inr j)) c * toC v c) *
              (starRingEnd ℂ) (g j t r)) := funext fun t => by
          simp [wPart, Matrix.mulVec, dotProduct, conjV]
        rw [heq]
        refine ContDiffOn.sum fun j _ => ?_
        refine (ContDiffOn.sum fun c _ => (hMinv_cd _ _).mul contDiffOn_const).mul ?_
        exact Complex.conjCLE.contDiff.comp_contDiffOn ((contDiffOn_pi.mp (hsm_g j)) r)
      exact contDiffOn_const.sub (contDiffOn_const.mul (Complex.reCLM.contDiff.comp_contDiffOn hw_cd))
    -- Pick a basis of Real11 (F1 t₀) of size a - b
    have hdim0 : Module.finrank ℝ (Real11 (Submodule.span ℂ (Set.range fun i => f i t₀))) = a - b := by
      have := hrank t₀ ht₀; omega
    let B0 : Module.Basis (Fin (a - b)) ℝ (Real11 (Submodule.span ℂ (Set.range fun i => f i t₀))) :=
      Module.finBasisOfFinrankEq ℝ _ hdim0
    let e : Fin (a - b) → E → Fin N → ℝ := fun i t => Q t (B0 i).1
    have he0 : ∀ i, e i t₀ = (B0 i).1 := fun i => hQ_id t₀ ht₀ (B0 i).1 (B0 i).2
    have hind0 : LinearIndependent ℝ (fun i => e i t₀) := by
      have : (fun i => e i t₀) = fun i => (B0 i).1 := funext he0
      rw [this]
      exact B0.linearIndependent.map' (Real11 _).subtype (Submodule.ker_subtype _)
    -- Extract a nonzero (a-b)×(a-b) minor at t₀ via full row/column rank
    have hminor : ∃ row : Fin (a - b) → Fin N,
        (Matrix.of fun k i : Fin (a - b) => e i t₀ (row k)).det ≠ 0 := by
      let S : Set (Fin N) := Set.univ
      let col : Fin N → (Fin (a - b) → ℝ) := fun r i => e i t₀ r
      have hspan : Submodule.span ℝ (Set.range col) = ⊤ := by
        by_contra hne
        have hlt : Module.finrank ℝ (Submodule.span ℝ (Set.range col)) < a - b := by
          have h := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
          rwa [finrank_top, Module.finrank_pi, Fintype.card_fin] at h
        obtain ⟨ψ, hψ_ne, hψ_ker⟩ : ∃ ψ : (Fin (a - b) → ℝ) →ₗ[ℝ] ℝ, ψ ≠ 0 ∧
            ∀ r : Fin N, ψ (col r) = 0 := by
          let W := Submodule.span ℝ (Set.range col)
          have hq_pos : 0 < Module.finrank ℝ ((Fin (a - b) → ℝ) ⧸ W) := by
            have htot : Module.finrank ℝ ((Fin (a - b) → ℝ) ⧸ W) + Module.finrank ℝ W = a - b := by
              have h := Submodule.finrank_quotient_add_finrank W
              rwa [Module.finrank_pi, Fintype.card_fin] at h
            dsimp only [W] at htot
            linarith
          let Bq := Module.finBasisOfFinrankEq ℝ ((Fin (a - b) → ℝ) ⧸ W) rfl
          let α : ((Fin (a - b) → ℝ) ⧸ W) →ₗ[ℝ] ℝ := Bq.coord ⟨0, hq_pos⟩
          refine ⟨α.comp W.mkQ, ?_, fun r => ?_⟩
          · intro hz
            have h1 : α (Bq ⟨0, hq_pos⟩) = 1 := by simp [α]
            obtain ⟨x, hx⟩ := Submodule.mkQ_surjective W (Bq ⟨0, hq_pos⟩)
            have h0 : α (W.mkQ x) = 0 := congr_arg (fun φ => φ x) hz
            rw [hx, h1] at h0
            exact one_ne_zero h0
          · change α (Submodule.Quotient.mk (col r)) = 0
            rw [(Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span ⟨r, rfl⟩), map_zero]
        let c : Fin (a - b) → ℝ := fun i => ψ (Pi.single i 1)
        have hc_sum : ∑ i : Fin (a - b), c i • e i t₀ = 0 := by
          ext r
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          have hcol : col r = ∑ i : Fin (a - b), e i t₀ r • Pi.single i (1 : ℝ) := by
            ext i; simp [col, Pi.single_apply]
          have hr := hψ_ker r
          rw [hcol, map_sum] at hr
          simpa [c, map_smul, smul_eq_mul, mul_comm] using hr
        have hc0 := Fintype.linearIndependent_iff.mp hind0 c hc_sum
        apply hψ_ne
        apply LinearMap.ext; intro u
        have hv : u = ∑ i : Fin (a - b), u i • Pi.single (M := fun _ => ℝ) i (1 : ℝ) := by
          ext i; simp [Pi.single_apply]
        rw [hv, map_sum]
        simp [c, map_smul, smul_eq_mul, hc0]
      obtain ⟨t, ht_sub, ht_span, ht_ind⟩ := exists_linearIndependent ℝ (Set.range col)
      haveI : Finite t := Set.Finite.to_subtype ((Set.finite_range col).subset ht_sub)
      haveI : Fintype t := Fintype.ofFinite t
      have hcard_t : Fintype.card t = a - b := by
        have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range (Subtype.val : t → _))) = a - b := by
          rw [Subtype.range_coe, ht_span, hspan, finrank_top, Module.finrank_pi, Fintype.card_fin]
        rw [finrank_span_eq_card ht_ind] at h1
        exact h1
      let et : Fin (a - b) ≃ t := (Fintype.equivFinOfCardEq hcard_t).symm
      have hex_r : ∀ k : Fin (a - b), ∃ r : Fin N, col r = (et k).1 :=
        fun k => ht_sub (et k).2
      choose row hrow using hex_r
      refine ⟨row, ?_⟩
      intro hdet0
      obtain ⟨c, hc_ne, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      -- Transpose: rows of M are linearly independent since col (row k) = et k!
      have hdetT : (Matrix.of fun k i : Fin (a - b) => e i t₀ (row k))ᵀ.det = 0 := by
        rwa [Matrix.det_transpose]
      obtain ⟨d, hd_ne, hMTd⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
      have hsum_d : ∑ k : Fin (a - b), d k • (et k).1 = 0 := by
        ext i
        have hi := congr_fun hMTd i
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
          Pi.zero_apply] at hi
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        refine (Finset.sum_congr rfl fun k _ => ?_).trans hi
        rw [← hrow k]; dsimp only [col]; ring
      have hd0 : ∀ k, d k = 0 := by
        have hlin : LinearIndependent ℝ (fun k : Fin (a - b) => (et k).1) :=
          ht_ind.comp et et.injective
        exact Fintype.linearIndependent_iff.mp hlin d hsum_d
      exact hd_ne (funext hd0)
    obtain ⟨row, hrow_det⟩ := hminor
    let minor : E → Matrix (Fin (a - b)) (Fin (a - b)) ℝ := fun t =>
      Matrix.of fun k i => e i t (row k)
    have hminor_det_cd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (minor t).det) U := by
      have heq : (fun t => (minor t).det) = fun t =>
          ∑ σ : Equiv.Perm (Fin (a - b)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i : Fin (a - b), e i t (row (σ i)) :=
        funext fun t => by rw [Matrix.det_apply]; simp [minor, Units.smul_def, zsmul_eq_mul]
      rw [heq]
      refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul ?_
      have hprod_cd : ∀ (S : Finset (Fin (a - b))),
          ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => ∏ i ∈ S, e i t (row (σ i))) U := by
        intro S
        classical
        induction S using Finset.induction_on with
        | empty => simpa only [Finset.prod_empty] using contDiffOn_const
        | insert i S hi ih =>
          have : (fun t => ∏ j ∈ insert i S, e j t (row (σ j))) =
              fun t => e i t (row (σ i)) * ∏ j ∈ S, e j t (row (σ j)) :=
            funext fun t => Finset.prod_insert hi
          rw [this]
          exact ((contDiffOn_pi.mp (hQ_cd (B0 i).1)) (row (σ i))).mul ih
      exact hprod_cd Finset.univ
    let V : Set E := U ∩ {t | (minor t).det ≠ 0}
    have hV_open : IsOpen V := by
      have hcont : ContinuousOn (fun t => (minor t).det) U := hminor_det_cd.continuousOn
      exact hcont.isOpen_inter_preimage hU isOpen_ne
    have ht0_V : t₀ ∈ V := ⟨ht₀, hrow_det⟩
    refine ⟨V, Set.inter_subset_left, hV_open, ht0_V, e,
      fun i => (hQ_cd (B0 i).1).mono Set.inter_subset_left, ?_⟩
    intro t htV
    have hdet_ne : (minor t).det ≠ 0 := htV.2
    have hind_t : LinearIndependent ℝ (fun i => e i t) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hMc : (minor t).mulVec c = 0 := by
        ext k
        have hk := congr_fun hc (row k)
        simpa [minor, Matrix.mulVec, dotProduct, mul_comm] using hk
      have hc0 : c = 0 := by
        have h1 := congr_arg ((minor t)⁻¹.mulVec) hMc
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne),
          Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        exact h1
      exact fun i => congr_fun hc0 i
    refine ⟨hind_t, ?_⟩
    have hle_t : Submodule.span ℝ (Set.range fun i => e i t) ≤
        Real11 (Submodule.span ℂ (Set.range fun i => f i t)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hQ_mem t htV.1 (B0 i).1
    refine Submodule.eq_of_le_of_finrank_eq hle_t ?_
    rw [finrank_span_eq_card hind_t, Fintype.card_fin]
    have := hrank t htV.1; omega
  · intro t
    have hne : (![(1 : ℂ), t] : Fin 2 → ℂ) ≠ 0 := fun h0 => one_ne_zero (congr_fun h0 0)
    have hdim1 : Module.finrank ℂ (Submodule.span ℂ {(![1, t] : Fin 2 → ℂ)}) = 1 :=
      finrank_span_singleton hne
    refine ⟨hdim1, ?_⟩
    by_cases him : t.im = 0
    · rw [if_pos him]
      have hreal : (t.re : ℂ) = t := by apply Complex.ext <;> simp [him]
      have heq : Real11 (Submodule.span ℂ {(![1, t] : Fin 2 → ℂ)}) =
          Submodule.span ℝ {(![1, t.re] : Fin 2 → ℝ)} := by
        ext v; constructor
        · intro hv
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv
          have h0 : c = (v 0 : ℂ) := by simpa [toC] using congr_fun hc 0
          have h1 : c * t = (v 1 : ℂ) := by simpa [toC] using congr_fun hc 1
          rw [h0, ← hreal] at h1
          have hv1 : v 0 * t.re = v 1 := by exact_mod_cast h1
          rw [Submodule.mem_span_singleton]
          refine ⟨v 0, ?_⟩
          ext i; fin_cases i <;> simp [hv1]
        · intro hv
          obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hv
          change toC (r • ![1, t.re]) ∈ Submodule.span ℂ {![1, t]}
          rw [Submodule.mem_span_singleton]
          refine ⟨(r : ℂ), ?_⟩
          ext i; fin_cases i <;> simp [toC, hreal]
      rw [heq]
      exact finrank_span_singleton (fun h0 => one_ne_zero (congr_fun h0 0))
    · rw [if_neg him]
      have hbot : Real11 (Submodule.span ℂ {(![1, t] : Fin 2 → ℂ)}) = ⊥ := by
        ext v
        simp only [Submodule.mem_bot]
        constructor
        · intro hv
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv
          have h0 : c = (v 0 : ℂ) := by simpa [toC] using congr_fun hc 0
          have h1 : c * t = (v 1 : ℂ) := by simpa [toC] using congr_fun hc 1
          rw [h0] at h1
          have him1 := congr_arg Complex.im h1
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him1
          have hv0 : v 0 = 0 := (mul_eq_zero.mp him1).resolve_right him
          have hv1 : v 1 = 0 := by
            rw [hv0, Complex.ofReal_zero, zero_mul] at h1
            exact Complex.ofReal_injective h1.symm
          ext i; fin_cases i <;> assumption
        · rintro rfl; exact Submodule.zero_mem _
      rw [hbot, finrank_bot]
