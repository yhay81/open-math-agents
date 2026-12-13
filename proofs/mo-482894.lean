import OMAStatements.S_mo_482894
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.StdBasis

open OMA.S_mo_482894

namespace OMA.P_mo_482894

theorem every_finite_complex_isGeometric {V : Type} [Fintype V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) : IsGeometric K := by
  let d : ℕ := Fintype.card V
  let e : V ≃ Fin d := Fintype.equivFin V
  let φ : V → (Fin d → ℝ) := fun v => Pi.single (e v) 1
  have hφ_inj : Function.Injective φ := by
    intro u v h
    have h1 := congrFun h (e u)
    simp only [φ, Pi.single_apply, ite_true] at h1
    by_contra hne
    have hene : e u ≠ e v := fun he => hne (e.injective he)
    simp [hene] at h1
  refine ⟨d, φ, hφ_inj, ?_, ?_⟩
  · intro σ _
    have hlin : LinearIndependent ℝ (fun i : Fin d => (Pi.single i (1 : ℝ) : Fin d → ℝ)) := by
      convert (Pi.basisFun ℝ (Fin d)).linearIndependent using 1
      ext i j
      exact (congrFun (Pi.basisFun_apply ℝ (Fin d) i) j).symm
    have hcomp : LinearIndependent ℝ (fun v : σ => φ v.1) :=
      hlin.comp (fun v : σ => e v.1) (fun a b h => Subtype.ext (e.injective h))
    exact hcomp.affineIndependent
  · intro σ _ τ _
    apply Set.Subset.antisymm
    · intro x hx
      have hprop (s : Finset V) (hs : x ∈ convexHull ℝ (φ '' (s : Set V))) :
          (∀ i : Fin d, 0 ≤ x i) ∧ (∑ i : Fin d, x i = 1) ∧ (∀ v : V, v ∉ s → x (e v) = 0) := by
        let C : Set (Fin d → ℝ) :=
          {z | (∀ i, 0 ≤ z i) ∧ (∑ i, z i = 1) ∧ ∀ v : V, v ∉ s → z (e v) = 0}
        have hC_conv : Convex ℝ C := by
          intro y hy z hz a b ha hb hab
          refine ⟨fun i => ?_, ?_, fun v hv => ?_⟩
          · exact add_nonneg (mul_nonneg ha (hy.1 i)) (mul_nonneg hb (hz.1 i))
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, hy.2.1, hz.2.1, mul_one, hab]
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy.2.2 v hv, hz.2.2 v hv,
              mul_zero, add_zero]
        have hsub : φ '' (s : Set V) ⊆ C := by
          rintro _ ⟨v, hv, rfl⟩
          refine ⟨fun i => ?_, ?_, fun w hw => ?_⟩
          · by_cases hi : i = e v <;> simp [φ, hi]
          · simp [φ, Pi.single_apply]
          · have hne : e w ≠ e v := fun h => hw (e.injective h ▸ hv)
            simp [φ, hne]
        exact convexHull_min hsub hC_conv hs
      have hσ := hprop σ hx.1
      have hτ := hprop τ hx.2
      have hzero : ∀ v : V, v ∉ σ ∩ τ → x (e v) = 0 := by
        intro v hv
        rw [Finset.mem_inter, not_and_or] at hv
        rcases hv with hv | hv
        · exact hσ.2.2 v hv
        · exact hτ.2.2 v hv
      let w : V → ℝ := fun v => x (e v)
      have hw_sum : ∑ v ∈ σ ∩ τ, w v = 1 := by
        have h1 : ∑ v ∈ σ ∩ τ, w v = ∑ v : V, w v := by
          refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hzero v hv
        rw [h1]
        have h2 : ∑ v : V, x (e v) = ∑ i : Fin d, x i :=
          Fintype.sum_equiv e (fun v => x (e v)) x (fun _ => rfl)
        rw [h2, hσ.2.1]
      have hx_eq : (σ ∩ τ).centerMass w φ = x := by
        rw [Finset.centerMass_eq_of_sum_1 (σ ∩ τ) φ hw_sum]
        ext i
        obtain ⟨u, rfl⟩ := e.surjective i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, φ, Pi.single_apply, mul_ite,
          mul_one, mul_zero]
        have hiff : ∀ v : V, (e u = e v) ↔ (v = u) := fun v =>
          ⟨fun h => (e.injective h).symm, fun h => by rw [h]⟩
        simp only [hiff]
        by_cases hu : u ∈ σ ∩ τ
        · simp [hu, w]
        · simp [hu, hzero u hu]
      rw [← hx_eq]
      exact Finset.centerMass_mem_convexHull (σ ∩ τ)
        (fun v _ => hσ.1 (e v))
        (by rw [hw_sum]; exact zero_lt_one)
        (fun v hv => Set.mem_image_of_mem φ hv)
    · refine Set.subset_inter ?_ ?_
      · exact convexHull_mono (Set.image_mono (by exact_mod_cast Finset.inter_subset_left))
      · exact convexHull_mono (Set.image_mono (by exact_mod_cast Finset.inter_subset_right))

end OMA.P_mo_482894

open OMA.P_mo_482894 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482894.main) := by
  rintro ⟨V, V', _, _, _, _, K, K', _, _, hnot⟩
  exact hnot (every_finite_complex_isGeometric K')
