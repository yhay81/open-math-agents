import OMAStatements.S_mo_301834
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301834.main := by
  intro ι _ K _ _ _ T _ _ e
  have hdim : Module.finrank ℚ T = ∑ i : ι, Module.finrank ℚ (K i) := by
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  have hpos : ∀ i : ι, 1 ≤ Module.finrank ℚ (K i) := fun i ↦ Module.finrank_pos
  have hle : Fintype.card ι ≤ Module.finrank ℚ T := by
    rw [hdim]
    calc Fintype.card ι = ∑ _i : ι, 1 := by simp [Finset.sum_const]
      _ ≤ ∑ i : ι, Module.finrank ℚ (K i) := Finset.sum_le_sum fun i _ ↦ hpos i
  refine ⟨hdim, hpos, hle, ?_, ?_⟩
  · rw [hdim]
    constructor
    · intro heq
      have hsum : ∑ _i : ι, 1 = ∑ i : ι, Module.finrank ℚ (K i) := by
        simpa [Finset.sum_const] using heq
      have hzero : ∀ i ∈ (Finset.univ : Finset ι), 1 = Module.finrank ℚ (K i) :=
        (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hpos i)).mp hsum
      exact fun i ↦ (hzero i (Finset.mem_univ i)).symm
    · intro hall
      calc Fintype.card ι = ∑ _i : ι, 1 := by simp [Finset.sum_const]
        _ = ∑ i : ι, Module.finrank ℚ (K i) := Finset.sum_congr rfl fun i _ ↦ (hall i).symm
  · intro i
    have hinj : Function.Injective (algebraMap ℚ (K i)) := RingHom.injective _
    have hrange_eq : LinearMap.range (Algebra.linearMap ℚ (K i)) = ⊤ ↔ Function.Surjective (algebraMap ℚ (K i)) := by
      constructor
      · intro htop y
        have hy : y ∈ LinearMap.range (Algebra.linearMap ℚ (K i)) := htop ▸ Submodule.mem_top
        exact hy
      · intro hsurj
        exact LinearMap.range_eq_top.mpr hsurj
    rw [← hrange_eq]
    have hfr_range : Module.finrank ℚ (LinearMap.range (Algebra.linearMap ℚ (K i))) = 1 := by
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self]
    constructor
    · intro h1
      exact Submodule.eq_top_of_finrank_eq (hfr_range.trans h1.symm)
    · intro htop
      have := congrArg (fun S : Submodule ℚ (K i) ↦ Module.finrank ℚ S) htop
      simpa [hfr_range, finrank_top] using this.symm
