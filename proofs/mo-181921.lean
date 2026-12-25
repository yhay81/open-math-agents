import OMAStatements.S_mo_181921
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_181921.main := by
  have hsA : Equiv.Perm.sign OMA.S_mo_181921.genA = 1 := by decide
  have hsB : Equiv.Perm.sign OMA.S_mo_181921.genB = 1 := by decide
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hoA : orderOf OMA.S_mo_181921.genA = 5 := by
    apply orderOf_eq_prime
    · decide
    · decide
  have hoB : orderOf OMA.S_mo_181921.genB = 2 := by
    apply orderOf_eq_prime
    · decide
    · decide
  have hoAB : orderOf (OMA.S_mo_181921.genA * OMA.S_mo_181921.genB) = 3 := by
    apply orderOf_eq_prime
    · decide
    · decide
  have htrans : ∀ x y : Fin 6, ∃ g ∈ Subgroup.closure ({OMA.S_mo_181921.genA, OMA.S_mo_181921.genB} : Set (Equiv.Perm (Fin 6))), g x = y := by
    set G := Subgroup.closure ({OMA.S_mo_181921.genA, OMA.S_mo_181921.genB} : Set (Equiv.Perm (Fin 6)))
    have hA : OMA.S_mo_181921.genA ∈ G := Subgroup.subset_closure (by simp)
    have hB : OMA.S_mo_181921.genB ∈ G := Subgroup.subset_closure (by simp)
    have hto0 : ∀ y : Fin 6, ∃ g ∈ G, g 0 = y := by
      intro y
      fin_cases y
      · exact ⟨1, G.one_mem, by decide⟩
      · exact ⟨OMA.S_mo_181921.genA, hA, by decide⟩
      · exact ⟨OMA.S_mo_181921.genA ^ 2, G.pow_mem hA 2, by decide⟩
      · exact ⟨OMA.S_mo_181921.genA ^ 3, G.pow_mem hA 3, by decide⟩
      · exact ⟨OMA.S_mo_181921.genA ^ 4, G.pow_mem hA 4, by decide⟩
      · exact ⟨OMA.S_mo_181921.genB, hB, by decide⟩
    intro x y
    rcases hto0 x with ⟨gx, hgx, hx0⟩
    rcases hto0 y with ⟨gy, hgy, hy0⟩
    refine ⟨gy * gx⁻¹, G.mul_mem hgy (G.inv_mem hgx), ?_⟩
    rw [Equiv.Perm.mul_apply, ← hx0, show gx⁻¹ (gx 0) = 0 from gx.symm_apply_apply 0, hy0]
  have horth : ∀ g : Equiv.Perm (Fin 6), Equiv.Perm.sign g = 1 →
      (∀ v : Fin 6 → ℝ, v ∈ OMA.S_mo_181921.sumZeroHyperplane → (v ∘ g) ∈ OMA.S_mo_181921.sumZeroHyperplane) ∧
      (∀ v w : Fin 6 → ℝ, ∑ i : Fin 6, (v ∘ g) i * (w ∘ g) i = ∑ i : Fin 6, v i * w i) ∧
      (∀ v : Fin 6 → ℝ, ∑ i : Fin 6, ((v ∘ g) i) ^ 2 = ∑ i : Fin 6, (v i) ^ 2) ∧
      (g.permMatrix ℝ).det = 1 := by
    intro g hg
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v hv
      change ∑ i : Fin 6, v (g i) = 0
      rw [Equiv.sum_comp g v]
      exact hv
    · intro v w
      exact Equiv.sum_comp g (fun i ↦ v i * w i)
    · intro v
      exact Equiv.sum_comp g (fun i ↦ (v i) ^ 2)
    · rw [Matrix.det_permutation, hg]
      norm_num
  have hdim : Module.finrank ℝ OMA.S_mo_181921.sumZeroHyperplane = 5 := by
    let φ : (Fin 6 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ ∑ i : Fin 6, v i
        map_add' := fun u v ↦ Finset.sum_add_distrib
        map_smul' := fun c v ↦ by simp [Finset.mul_sum] }
    have hker : LinearMap.ker φ = OMA.S_mo_181921.sumZeroHyperplane := by
      ext v; rfl
    have hsurj : Function.Surjective φ := fun r ↦
      ⟨Pi.single 0 r, by simp [φ]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hker, Module.finrank_pi_fintype] at hrn
    simp at hrn
    omega
  exact ⟨⟨hsA, hsB, hoA, hoB, hoAB, htrans⟩, horth, hdim⟩
