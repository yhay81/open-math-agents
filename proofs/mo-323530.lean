import OMAStatements.S_mo_323530
import Mathlib

open OMA.S_mo_323530

theorem OMA.solution : type_of% @OMA.S_mo_323530.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    exact ⟨by push_cast; ring, rfl, by norm_num⟩
  · intro P₁ P₂ Psum h1 h2 hglue
    have hm1 : sInf {k : ℕ | P₁ k} ∈ {k : ℕ | P₁ k} := Nat.sInf_mem h1
    have hm2 : sInf {k : ℕ | P₂ k} ∈ {k : ℕ | P₂ k} := Nat.sInf_mem h2
    exact Nat.sInf_le (hglue _ _ hm1 hm2)
  · intro k
    refine ⟨Module.finrank_fin_fun ℤ, by ring, by push_cast; ring⟩
  · intro k m f hsurj
    let g : (Fin k → ℤ) →ₗ[ℤ] (Fin m → ℤ) :=
      { toFun := fun c => ∑ i : Fin k, c i • Multiplicative.toAdd (f (FreeGroup.of i))
        map_add' := fun c1 c2 => by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r c => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
    have hg_surj : Function.Surjective g := by
      intro y
      obtain ⟨w, hw⟩ := hsurj (Multiplicative.ofAdd y)
      have hin : ∀ u : FreeGroup (Fin k),
          ∃ c : Fin k → ℤ, g c = Multiplicative.toAdd (f u) := fun u => by
        refine FreeGroup.induction_on u ?_ ?_ ?_ ?_
        · refine ⟨0, ?_⟩
          simp [g]
        · intro i
          refine ⟨Pi.single (M := fun _ : Fin k => ℤ) i 1, ?_⟩
          change ∑ j : Fin k, (Pi.single (M := fun _ : Fin k => ℤ) i 1 j) • Multiplicative.toAdd (f (FreeGroup.of j)) =
            Multiplicative.toAdd (f (FreeGroup.of i))
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · rintro i ⟨c, hc⟩
          refine ⟨-c, ?_⟩
          rw [map_neg, hc, map_inv, toAdd_inv]
        · rintro u1 u2 ⟨c1, hc1⟩ ⟨c2, hc2⟩
          refine ⟨c1 + c2, ?_⟩
          rw [map_add, hc1, hc2, map_mul, toAdd_mul]
      obtain ⟨c, hc⟩ := hin w
      refine ⟨c, ?_⟩
      rw [hc, hw]
      rfl
    have hmod_le : ∀ (v : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)),
        Function.Surjective v → m ≤ k := fun v hv => by
      have hle := LinearMap.finrank_le_finrank_of_surjective hv
      simpa using hle
    let g2 : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
      { toFun := fun c j => ∑ i : Fin k, c i * (Multiplicative.toAdd (f (FreeGroup.of i)) j : ZMod 2)
        map_add' := fun c1 c2 => by
          funext j
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r c => by
          funext j
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply] }
    have hg2_surj : Function.Surjective g2 := by
      intro y
      let yZ : Fin m → ℤ := fun j => (y j).val
      obtain ⟨c, hc⟩ := hg_surj yZ
      refine ⟨fun i => (c i : ZMod 2), ?_⟩
      funext j
      have hcj := congrFun hc j
      have hcast := congrArg (Int.cast : ℤ → ZMod 2) hcj
      dsimp only [g, g2, yZ] at hcast ⊢
      push_cast at hcast
      simpa [ZMod.natCast_zmod_val, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcast
    exact hmod_le g2 hg2_surj
