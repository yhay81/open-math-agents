import OMAStatements.S_mo_497333

open scoped DirectSum

namespace OMA_Helpers

open OMA.S_mo_497333

lemma coordIdem_mul_of_ne {m n : ℤ} (h : m ≠ n) : coordIdem m * coordIdem n = 0 := by
  funext k
  simp only [Pi.mul_apply, Pi.zero_apply, coordIdem]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) h
  · simp
  · simp
  · simp

lemma sumMap_of (M : Type) [AddCommGroup M] [Module ProdInt M]
    (k : ℤ) (y : weightSummand M k) :
    sumMap M (DirectSum.of (fun i => weightSummand M i) k y) = y.1 := by
  change DirectSum.toModule ProdInt ℤ M (fun i => (weightSummand M i).subtype)
    (DirectSum.lof ProdInt ℤ (fun i => weightSummand M i) k y) = y.1
  rw [DirectSum.toModule_lof]
  rfl

lemma proj_comp_sum (M : Type) [AddCommGroup M] [Module ProdInt M]
    (x : ⨁ n : ℤ, weightSummand M n) (n : ℤ) :
    projMap M (sumMap M x) n = x n := by
  induction x using DirectSum.induction_on with
  | zero =>
    simp
  | of k y =>
    apply Subtype.ext
    change coordIdem n • (sumMap M (DirectSum.of (fun i => weightSummand M i) k y)) =
      ((DirectSum.of (fun i => weightSummand M i) k y) n : M)
    rw [sumMap_of]
    by_cases hnk : n = k
    · subst hnk
      rw [DirectSum.of_eq_same]
      exact y.2
    · rw [DirectSum.of_eq_of_ne (β := fun i => weightSummand M i) k n y hnk]
      have hy : coordIdem k • y.1 = y.1 := y.2
      calc coordIdem n • y.1
          = coordIdem n • (coordIdem k • y.1) := by rw [hy]
        _ = (coordIdem n * coordIdem k) • y.1 := by rw [smul_smul]
        _ = (0 : ProdInt) • y.1 := by rw [coordIdem_mul_of_ne hnk]
        _ = 0 := zero_smul _ _
  | add x₁ x₂ ih₁ ih₂ =>
    rw [map_add, map_add, Pi.add_apply, ih₁, ih₂, DirectSum.add_apply]

lemma sumMap_injective (M : Type) [AddCommGroup M] [Module ProdInt M] :
    Function.Injective (sumMap M) := by
  intro x₁ x₂ h
  ext n
  have h1 := proj_comp_sum M x₁ n
  have h2 := proj_comp_sum M x₂ n
  rw [← h1, ← h2, h]

lemma sum_enlarge (M : Type) [AddCommGroup M] [Module ProdInt M]
    {m : M} {s t : Finset ℤ} (hst : s ⊆ t) (hm : m = ∑ n ∈ s, coordIdem n • m) :
    m = ∑ n ∈ t, coordIdem n • m := by
  conv_lhs => rw [hm]
  refine Finset.sum_subset hst fun k _ hks => ?_
  calc coordIdem k • m
      = coordIdem k • ∑ n ∈ s, coordIdem n • m := by conv_lhs => rw [hm]
    _ = ∑ n ∈ s, coordIdem k • (coordIdem n • m) := Finset.smul_sum
    _ = ∑ n ∈ s, (0 : M) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hkn : k ≠ n := fun h => hks (h ▸ hn)
        rw [smul_smul, coordIdem_mul_of_ne hkn, zero_smul]
    _ = 0 := Finset.sum_const_zero

lemma sumMap_bijective_iff (M : Type) [AddCommGroup M] [Module ProdInt M] :
    Function.Bijective (sumMap M) ↔
      ∀ m : M, ∃ s : Finset ℤ, m = ∑ n ∈ s, coordIdem n • m := by
  constructor
  · intro hbij m
    obtain ⟨x, rfl⟩ := hbij.2 m
    induction x using DirectSum.induction_on with
    | zero =>
      exact ⟨∅, by simp⟩
    | of k z =>
      refine ⟨{k}, ?_⟩
      rw [sumMap_of, Finset.sum_singleton]
      exact z.2.symm
    | add y₁ y₂ ih₁ ih₂ =>
      obtain ⟨s₁, h₁⟩ := ih₁
      obtain ⟨s₂, h₂⟩ := ih₂
      refine ⟨s₁ ∪ s₂, ?_⟩
      have h₁' := sum_enlarge M (t := s₁ ∪ s₂) Finset.subset_union_left h₁
      have h₂' := sum_enlarge M (t := s₁ ∪ s₂) Finset.subset_union_right h₂
      calc sumMap M (y₁ + y₂)
          = sumMap M y₁ + sumMap M y₂ := map_add _ _ _
        _ = (∑ n ∈ s₁ ∪ s₂, coordIdem n • sumMap M y₁) +
            (∑ n ∈ s₁ ∪ s₂, coordIdem n • sumMap M y₂) := by rw [← h₁', ← h₂']
        _ = ∑ n ∈ s₁ ∪ s₂, (coordIdem n • sumMap M y₁ + coordIdem n • sumMap M y₂) :=
            Finset.sum_add_distrib.symm
        _ = ∑ n ∈ s₁ ∪ s₂, coordIdem n • sumMap M (y₁ + y₂) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [map_add, smul_add]
  · intro hfin
    refine ⟨sumMap_injective M, fun m => ?_⟩
    obtain ⟨s, hm⟩ := hfin m
    refine ⟨∑ n ∈ s, DirectSum.of (fun i => weightSummand M i) n (projMap M m n), ?_⟩
    rw [map_sum]
    conv_rhs => rw [hm]
    refine Finset.sum_congr rfl fun n _ => ?_
    exact sumMap_of M n (projMap M m n)

lemma sumMap_prodInt_not_surjective : ¬ Function.Surjective (sumMap ProdInt) := by
  classical
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj (1 : ProdInt)
  have hmem : ∀ k : ℤ, k ∉ x.support → (sumMap ProdInt x) k = 0 := by
    intro k hk
    have hp := congrArg (fun u : weightSummand ProdInt k => u.1 k) (proj_comp_sum ProdInt x k)
    have hxk : x k = 0 := DFinsupp.notMem_support_iff.mp hk
    rw [hxk] at hp
    change (coordIdem k * sumMap ProdInt x) k = 0 at hp
    simpa [Pi.mul_apply, coordIdem] using hp
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k ∉ x.support := Infinite.exists_notMem_finset x.support
  have h0 : (1 : ProdInt) k = 0 := by
    rw [← hx]
    exact hmem k hk
  exact one_ne_zero h0

end OMA_Helpers

open OMA_Helpers OMA.S_mo_497333 in
theorem OMA.solution : type_of% @OMA.S_mo_497333.main :=
  ⟨fun M _ _ => ⟨sumMap_injective M, proj_comp_sum M, sumMap_bijective_iff M⟩,
   sumMap_prodInt_not_surjective⟩
