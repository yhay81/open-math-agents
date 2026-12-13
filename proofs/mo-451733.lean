import OMAStatements.S_mo_451733
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Separable

open OMA.S_mo_451733 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_451733.main := by
  intro K L _ _ _ f hirr hsep hsplit
  classical
  have : IsSplittingField K L f := hsplit
  have : Normal K L := Normal.of_isSplittingField f
  have : FiniteDimensional K L := IsSplittingField.finiteDimensional L f
  have hf_ne : f ≠ 0 := hirr.ne_zero
  have hlc_ne : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf_ne
  have hfmap_ne : f.map (algebraMap K L) ≠ 0 :=
    Polynomial.map_ne_zero hf_ne
  let f₀ : Polynomial K := f * C f.leadingCoeff⁻¹
  have hf₀_monic : f₀.Monic := monic_mul_leadingCoeff_inv hf_ne
  have hf₀_irr : Irreducible f₀ :=
    Associated.irreducible ⟨(isUnit_C.mpr (inv_ne_zero hlc_ne).isUnit).unit, rfl⟩ hirr
  have hmin : ∀ r : L, r ∈ (f.map (algebraMap K L)).roots → minpoly K r = f₀ := by
    intro r hr
    have hroot : aeval r f = 0 := by
      rw [aeval_def, eval₂_eq_eval_map]
      exact (mem_roots hfmap_ne).mp hr
    have hroot0 : aeval r f₀ = 0 := by
      simp [f₀, hroot]
    exact (minpoly.eq_of_irreducible_of_monic hf₀_irr hroot0 hf₀_monic).symm
  have hint : ∀ r : L, r ∈ (f.map (algebraMap K L)).roots → IsIntegral K r := by
    intro r hr
    refine ⟨f₀, hf₀_monic, ?_⟩
    have hroot : aeval r f = 0 := by
      rw [aeval_def, eval₂_eq_eval_map]
      exact (mem_roots hfmap_ne).mp hr
    simp [f₀, eval₂_mul, ← aeval_def, hroot]
  have hle : ∀ α β : L,
      α ∈ (f.map (algebraMap K L)).roots →
      β ∈ (f.map (algebraMap K L)).roots →
      rootQuantum K L f α ≤ rootQuantum K L f β := by
    intro α β hα hβ
    let pbα := IntermediateField.adjoin.powerBasis (hint α hα)
    let pbβ := IntermediateField.adjoin.powerBasis (hint β hβ)
    have hmp_eq : minpoly K pbα.gen = minpoly K pbβ.gen := by
      have h1 : minpoly K pbα.gen = minpoly K α :=
        (minpoly.algHom_eq (IntermediateField.val _) (IntermediateField.val _).injective pbα.gen).symm
      have h2 : minpoly K pbβ.gen = minpoly K β :=
        (minpoly.algHom_eq (IntermediateField.val _) (IntermediateField.val _).injective pbβ.gen).symm
      rw [h1, h2, hmin α hα, hmin β hβ]
    let e : IntermediateField.adjoin K ({α} : Set L) ≃ₐ[K]
        IntermediateField.adjoin K ({β} : Set L) :=
      pbα.equivOfMinpoly pbβ hmp_eq
    let φ : IntermediateField.adjoin K ({α} : Set L) →ₐ[K] L :=
      (IntermediateField.val _).comp e.toAlgHom
    let σ : L →ₐ[K] L := φ.liftNormal L
    have hσα : σ α = β := by
      have hcomm := φ.liftNormal_commutes L (⟨α, IntermediateField.subset_adjoin K {α} rfl⟩ :
        IntermediateField.adjoin K ({α} : Set L))
      change σ α = (e ⟨α, IntermediateField.subset_adjoin K {α} rfl⟩ : L) at hcomm
      have hgen : e pbα.gen = pbβ.gen := PowerBasis.equivOfMinpoly_gen pbα pbβ hmp_eq
      have hval := congrArg Subtype.val hgen
      exact hcomm.trans hval
    unfold rootQuantum
    refine Finset.card_le_card_of_injOn σ ?_ ?_
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter, Multiset.mem_toFinset] at hr ⊢
      refine ⟨?_, ?_⟩
      · rw [mem_roots hfmap_ne]
        have hr0 : aeval r f = 0 := by
          rw [aeval_def, eval₂_eq_eval_map]
          exact (mem_roots hfmap_ne).mp hr.1
        have hσ0 : aeval (σ r) f = 0 := by
          rw [aeval_algHom_apply, hr0, map_zero]
        rwa [aeval_def, eval₂_eq_eval_map] at hσ0
      · have hle_comap : IntermediateField.adjoin K ({α} : Set L) ≤
            (IntermediateField.adjoin K ({β} : Set L)).comap σ := by
          rw [IntermediateField.adjoin_le_iff]
          intro x hx
          simp only [Set.mem_singleton_iff] at hx
          change σ x ∈ IntermediateField.adjoin K ({β} : Set L)
          rw [hx, hσα]
          exact IntermediateField.subset_adjoin K {β} rfl
        exact hle_comap hr.2
    · intro x _ y _ hxy
      exact σ.injective hxy
  have hindep : ∀ α β : L,
      α ∈ (f.map (algebraMap K L)).roots →
      β ∈ (f.map (algebraMap K L)).roots →
      rootQuantum K L f α = rootQuantum K L f β := fun α β hα hβ =>
    le_antisymm (hle α β hα hβ) (hle β α hβ hα)
  refine ⟨hindep, ?_⟩
  intro α hα
  let R : Finset L := (f.map (algebraMap K L)).roots.toFinset
  have hR_card : R.card = f.natDegree := by
    have hnodup : (f.map (algebraMap K L)).roots.Nodup :=
      nodup_roots (hsep.map)
    rw [Multiset.toFinset_card_of_nodup hnodup]
    have hsplits := IsSplittingField.splits L f
    rw [← hsplits.natDegree_eq_card_roots, natDegree_map]
  have hmem_iff : ∀ r ∈ R, ∀ γ ∈ R,
      r ∈ IntermediateField.adjoin K ({γ} : Set L) ↔
      IntermediateField.adjoin K ({r} : Set L) = IntermediateField.adjoin K ({γ} : Set L) := by
    intro r hr γ hγ
    have hr' : r ∈ (f.map (algebraMap K L)).roots := Multiset.mem_toFinset.mp hr
    have hγ' : γ ∈ (f.map (algebraMap K L)).roots := Multiset.mem_toFinset.mp hγ
    constructor
    · intro hmem
      have hsub : IntermediateField.adjoin K ({r} : Set L) ≤
          IntermediateField.adjoin K ({γ} : Set L) := by
        rw [IntermediateField.adjoin_le_iff]
        intro x hx
        simp only [Set.mem_singleton_iff] at hx
        rwa [hx]
      have hfr1 : Module.finrank K (IntermediateField.adjoin K ({r} : Set L)) = f₀.natDegree := by
        rw [IntermediateField.adjoin.finrank (hint r hr'), hmin r hr']
      have hfr2 : Module.finrank K (IntermediateField.adjoin K ({γ} : Set L)) = f₀.natDegree := by
        rw [IntermediateField.adjoin.finrank (hint γ hγ'), hmin γ hγ']
      have hsub_eq : (IntermediateField.adjoin K ({r} : Set L)).toSubmodule =
          (IntermediateField.adjoin K ({γ} : Set L)).toSubmodule :=
        Submodule.eq_of_le_of_finrank_eq hsub (hfr1.trans hfr2.symm)
      ext x
      exact SetLike.ext_iff.mp hsub_eq x
    · intro heq
      rw [← heq]
      exact IntermediateField.subset_adjoin K {r} rfl
  let g : L → IntermediateField K L := fun r => IntermediateField.adjoin K ({r} : Set L)
  have hpart := Finset.card_eq_sum_card_fiberwise (f := g) (s := R) (t := R.image g)
    (fun r hr => Finset.mem_image_of_mem g hr)
  have hfib : ∀ F ∈ R.image g, (R.filter (fun r => g r = F)).card = rootQuantum K L f α := by
    intro F hF
    obtain ⟨γ, hγR, rfl⟩ := Finset.mem_image.mp hF
    have hγ' : γ ∈ (f.map (algebraMap K L)).roots := Multiset.mem_toFinset.mp hγR
    have hfilt : R.filter (fun r => g r = g γ) =
        R.filter (fun r => r ∈ IntermediateField.adjoin K ({γ} : Set L)) := by
      ext r
      simp only [Finset.mem_filter]
      exact and_congr_right fun hr => (hmem_iff r hr γ hγR).symm
    rw [hfilt]
    have hq : (R.filter (fun r => r ∈ IntermediateField.adjoin K ({γ} : Set L))).card =
        rootQuantum K L f γ := by
      unfold rootQuantum
      congr 1
    rw [hq, hindep γ α hγ' hα]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hpart
  rw [← hR_card, hpart]
  exact dvd_mul_left _ _
