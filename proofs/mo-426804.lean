import OMAStatements.S_mo_426804
import Mathlib

namespace OMA.P_mo_426804

open OMA.S_mo_426804

lemma hodgeMul_apply (h₁ h₂ : ℤ →₀ ℕ) (p : ℤ) :
    hodgeMul h₁ h₂ p = h₁.sum fun i a => h₂.sum fun j b => if i + j = p then a * b else 0 := by
  unfold hodgeMul
  simp only [Finsupp.sum]
  rw [Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finsupp.single_apply]

lemma hodgeMul_apply_sum (h₁ h₂ : ℤ →₀ ℕ) (p : ℤ) :
    hodgeMul h₁ h₂ p = ∑ i ∈ h₁.support, h₁ i * h₂ (p - i) := by
  rw [hodgeMul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc ∑ j ∈ h₂.support, (if i + j = p then h₁ i * h₂ j else 0)
      = ∑ j ∈ h₂.support, (if j = p - i then h₁ i * h₂ j else 0) :=
        Finset.sum_congr rfl fun j _ => by
          have : (i + j = p) ↔ (j = p - i) := by omega
          simp [this]
    _ = if p - i ∈ h₂.support then h₁ i * h₂ (p - i) else 0 := by
        rw [Finset.sum_ite_eq']
    _ = h₁ i * h₂ (p - i) := by
        split_ifs with hm
        · rfl
        · rw [Finsupp.notMem_support_iff.mp hm, mul_zero]

lemma hodgeMul_single_left (i : ℤ) (a : ℕ) (h : ℤ →₀ ℕ) :
    hodgeMul (Finsupp.single i a) h = h.sum fun j b => Finsupp.single (i + j) (a * b) := by
  unfold hodgeMul
  exact Finsupp.sum_single_index (by simp [Finsupp.sum])

lemma hodgeMul_single_single (i j : ℤ) (a b : ℕ) :
    hodgeMul (Finsupp.single i a) (Finsupp.single j b) = Finsupp.single (i + j) (a * b) := by
  rw [hodgeMul_single_left]
  exact Finsupp.sum_single_index (by simp)

lemma hodgeMul_add_left (f g h : ℤ →₀ ℕ) :
    hodgeMul (f + g) h = hodgeMul f h + hodgeMul g h := by
  ext p
  simp only [Finsupp.add_apply, hodgeMul_apply_sum]
  have hs : (f + g).support ⊆ f.support ∪ g.support := Finsupp.support_add
  have hf : ∑ i ∈ (f + g).support, (f i + g i) * h (p - i) =
      ∑ i ∈ f.support ∪ g.support, (f i + g i) * h (p - i) := by
    refine Finset.sum_subset hs fun i _ hi => ?_
    have hz : f i + g i = 0 := by
      simpa [Finsupp.add_apply] using Finsupp.notMem_support_iff.mp hi
    rw [hz, zero_mul]
  rw [hf]
  simp_rw [add_mul, Finset.sum_add_distrib]
  congr 1
  · symm; refine Finset.sum_subset Finset.subset_union_left fun i _ hi => by
      rw [Finsupp.notMem_support_iff.mp hi, zero_mul]
  · symm; refine Finset.sum_subset Finset.subset_union_right fun i _ hi => by
      rw [Finsupp.notMem_support_iff.mp hi, zero_mul]

lemma hodgeMul_add_right (f g h : ℤ →₀ ℕ) :
    hodgeMul f (g + h) = hodgeMul f g + hodgeMul f h := by
  ext p
  simp only [Finsupp.add_apply, hodgeMul_apply_sum, mul_add, Finset.sum_add_distrib]

lemma hodgeRank_single (i : ℤ) (a : ℕ) : hodgeRank (Finsupp.single i a) = a := by
  unfold hodgeRank
  exact Finsupp.sum_single_index rfl

lemma hodgeRank_add (f g : ℤ →₀ ℕ) : hodgeRank (f + g) = hodgeRank f + hodgeRank g := by
  unfold hodgeRank
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

lemma hodgeRank_mul (h₁ h₂ : ℤ →₀ ℕ) :
    hodgeRank (hodgeMul h₁ h₂) = hodgeRank h₁ * hodgeRank h₂ := by
  unfold hodgeRank hodgeMul
  have hsum_add : ∀ (s : Finset ℤ) (F : ℤ → (ℤ →₀ ℕ)),
      (∑ i ∈ s, F i).sum (fun _ n => n) = ∑ i ∈ s, (F i).sum (fun _ n => n) := by
    intro s F
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        ih, Finset.sum_cons]
  calc (h₁.sum fun i a => h₂.sum fun j b => Finsupp.single (i + j) (a * b)).sum (fun _ n => n)
      = ∑ i ∈ h₁.support, (∑ j ∈ h₂.support, Finsupp.single (i + j) (h₁ i * h₂ j)).sum (fun _ n => n) :=
        hsum_add h₁.support _
    _ = ∑ i ∈ h₁.support, ∑ j ∈ h₂.support, h₁ i * h₂ j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsum_add h₂.support]
        refine Finset.sum_congr rfl fun j _ => Finsupp.sum_single_index rfl
    _ = (∑ i ∈ h₁.support, h₁ i) * (∑ j ∈ h₂.support, h₂ j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

end OMA.P_mo_426804

open OMA.P_mo_426804 OMA.S_mo_426804 in
theorem OMA.solution : type_of% @OMA.S_mo_426804.main := by
  intro K V V' _ _ _ _ _ f w₁ w₂ m n h21 h₁ h₂
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, hodgeRank_mul h₁ h₂,
    ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro hlt hpf
    have h := hpf w₁
    simp only [pureFilt, lt_irrefl, ite_false, hlt, ite_true, le_bot_iff] at h
    ext v
    have hv : f v ∈ Submodule.map f ⊤ := ⟨v, trivial, rfl⟩
    rw [h] at hv
    exact hv
  · unfold tateHodge
    rw [hodgeMul_single_single, mul_one, show -m + -n = -(m + n) by omega]
  · unfold tateHodge; exact hodgeRank_single (-n) 1
  · intro p; unfold tateHodge
    simp only [Finsupp.single_apply]
    have : (-n = p) ↔ (-n = -2 * n - p) := by omega
    simp [this]
  · ext p; simp only [tateHodge, hodgeMul_apply_sum, neg_zero, Finsupp.single_apply]
    have : ∀ i, h₁ i * (if 0 = p - i then 1 else 0) = if i = p then h₁ p else 0 := fun i => by
      by_cases hi : i = p
      · subst hi; simp
      · have hne : (0 : ℤ) ≠ p - i := by omega
        simp [hi, hne]
    simp_rw [this]
    rw [Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · exact (Finsupp.notMem_support_iff.mp hm).symm
  · unfold tateHodge
    rw [hodgeMul_single_left]
    ext p
    simp only [neg_zero, zero_add, one_mul, Finsupp.sum]
    rw [Finsupp.finsetSum_apply]
    simp_rw [Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · exact (Finsupp.notMem_support_iff.mp hm).symm
  · intro hs1 hs2 p
    rw [hodgeMul_apply_sum, hodgeMul_apply_sum]
    have hsup1 : ∀ i, i ∈ h₁.support ↔ w₁ - i ∈ h₁.support := fun i => by
      simp only [Finsupp.mem_support_iff, ne_eq, ← hs1 i]
    refine Finset.sum_bij (fun i _ => w₁ - i)
      (fun i hi => (hsup1 i).mp hi)
      (fun i₁ _ i₂ _ h => by omega)
      (fun j hj => ⟨w₁ - j, (hsup1 (w₁ - j)).mpr (by simpa [sub_sub_cancel] using hj), by omega⟩)
      (fun i _ => ?_)
    rw [hs1 i, hs2 (p - i)]
    congr 1; congr 1; omega
  · rw [hodgeRank_add, hodgeRank_single, hodgeRank_single]
  · intro p; simp only [Finsupp.add_apply, Finsupp.single_apply]
    by_cases h0 : p = 0
    · subst h0; norm_num
    · by_cases h1 : p = 1
      · subst h1; norm_num
      · have h0' : (0 : ℤ) ≠ 1 - p := by omega
        have h1' : (1 : ℤ) ≠ 1 - p := by omega
        simp [Ne.symm h0, Ne.symm h1, h0', h1']
  · rw [hodgeMul_add_left, hodgeMul_add_right, hodgeMul_add_right,
      hodgeMul_single_single, hodgeMul_single_single, hodgeMul_single_single,
      hodgeMul_single_single]
    ext p; simp only [Finsupp.add_apply, Finsupp.single_apply]
    by_cases h0 : p = 0
    · subst h0; norm_num
    · by_cases h1 : p = 1
      · subst h1; norm_num
      · by_cases h2 : p = 2
        · subst h2; norm_num
        · simp [Ne.symm h0, Ne.symm h1, Ne.symm h2]
  · simp only [hodgeRank_add, hodgeRank_single]
  · intro p; simp only [Finsupp.add_apply, Finsupp.single_apply]
    by_cases h0 : p = 0
    · subst h0; norm_num
    · by_cases h1 : p = 1
      · subst h1; norm_num
      · by_cases h2 : p = 2
        · subst h2; norm_num
        · have h0' : (0 : ℤ) ≠ 2 - p := by omega
          have h1' : (1 : ℤ) ≠ 2 - p := by omega
          have h2' : (2 : ℤ) ≠ 2 - p := by omega
          simp [Ne.symm h0, Ne.symm h1, Ne.symm h2, h0', h1', h2']
  · intro _; simp only [hodgeRank_add, hodgeRank_single]; ring
