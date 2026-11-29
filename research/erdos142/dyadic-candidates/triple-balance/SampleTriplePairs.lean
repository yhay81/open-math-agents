import ThreeCopies

/-! Fixed-size sampling in start-and-step coordinates. -/

namespace Erdos142TripleBalance

open Finset

def tripleSites (p : ℕ × ℕ) : Finset ℕ := {p.1,p.1+p.2,p.1+2*p.2}

private theorem tripleSites_size {p : ℕ × ℕ} (hp : 0 < p.2) :
    (tripleSites p).card = 3 := by
  have h₁ : p.1 ≠ p.1+p.2 := by omega
  have h₂ : p.1 ≠ p.1+2*p.2 := by omega
  have h₃ : p.1+p.2 ≠ p.1+2*p.2 := by omega
  have hn₀ : p.1 ∉ ({p.1+p.2,p.1+2*p.2} : Finset ℕ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have hn₁ : p.1+p.2 ∉ ({p.1+2*p.2} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  unfold tripleSites
  rw [Finset.card_insert_of_notMem hn₀, Finset.card_insert_of_notMem hn₁, Finset.card_singleton]

private theorem triple_restrict (N : ℕ) {A X : Finset ℕ} (hAX : A ⊆ X) :
    triplePairs N A = (triplePairs N X).filter (fun p => tripleSites p ⊆ A) := by
  ext p
  simp only [triplePairs, tripleSites, mem_filter, insert_subset_iff, singleton_subset_iff]
  have h₀ : p.1 ∈ A → p.1 ∈ X := fun h => hAX h
  have h₁ : p.1+p.2 ∈ A → p.1+p.2 ∈ X := fun h => hAX h
  have h₂ : p.1+2*p.2 ∈ A → p.1+2*p.2 ∈ X := fun h => hAX h
  tauto

/-- A sample of prescribed size retains at least the exact fixed-size expectation,
directly in start-and-step coordinates. -/
theorem exists_rich_sample (N v : ℕ) (X : Finset ℕ) (hv : 3 ≤ v) (hX : v ≤ X.card) :
    ∃ A ⊆ X, A.card = v ∧
      (triplePairs N X).card * v.choose 3 ≤ (triplePairs N A).card * X.card.choose 3 := by
  classical
  let edges := triplePairs N X
  let layer := X.powersetCard v
  have sizes {p : ℕ × ℕ} (hp : p ∈ edges) : tripleSites p ⊆ X ∧ (tripleSites p).card = 3 := by
    simp only [edges,triplePairs,mem_filter,mem_product,mem_Icc] at hp
    refine ⟨?_,tripleSites_size hp.1.1.2.1⟩
    simpa only [tripleSites,insert_subset_iff,singleton_subset_iff] using hp.2
  have sumCounts : ∑ A ∈ layer, (triplePairs N A).card =
      edges.card * (X.card-3).choose (v-3) := by
    calc
      _ = ∑ A ∈ layer, ∑ p ∈ edges, if tripleSites p ⊆ A then 1 else 0 := by
        apply sum_congr rfl
        intro A hA
        have hs := (mem_powersetCard.mp hA).1
        rw [triple_restrict N hs]
        simp [edges]
      _ = ∑ p ∈ edges, ∑ A ∈ layer, if tripleSites p ⊆ A then 1 else 0 := sum_comm
      _ = ∑ _p ∈ edges, (X.card-3).choose (v-3) := by
        apply sum_congr rfl
        intro p hp
        obtain ⟨hs,hc⟩ := sizes hp
        simpa [layer,hc] using
          card_filter_powersetCard_subset (tripleSites p) X v hs (hc.trans_le hv)
      _ = _ := by simp
  have nonempty : layer.Nonempty := by
    apply Finset.card_pos.mp
    dsimp [layer]
    rw [card_powersetCard]
    exact Nat.choose_pos hX
  obtain ⟨A,hA,hmax⟩ := exists_max_image layer (fun A => (triplePairs N A).card) nonempty
  obtain ⟨hs,hcard⟩ := mem_powersetCard.mp hA
  refine ⟨A,hs,hcard,?_⟩
  have hb : edges.card * (X.card-3).choose (v-3) ≤
      X.card.choose v * (triplePairs N A).card := by
    calc
      _ = _ := sumCounts.symm
      _ ≤ ∑ _B ∈ layer, (triplePairs N A).card := sum_le_sum hmax
      _ = _ := by simp [layer]
  have hm := Nat.mul_le_mul_left (X.card.choose 3) hb
  have hid := Nat.choose_mul (n := X.card) hv
  change edges.card * v.choose 3 ≤ _
  have hlast : X.card.choose v * (edges.card * v.choose 3) ≤
      X.card.choose v * ((triplePairs N A).card * X.card.choose 3) := by
    calc
      _ = edges.card*(X.card.choose v*v.choose 3) := by ring
      _ = _ := by rw [hid]
      _ = X.card.choose 3*(edges.card*(X.card-3).choose (v-3)) := by ring
      _ ≤ _ := hm
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hlast (Nat.choose_pos hX)

end Erdos142TripleBalance

#print axioms Erdos142TripleBalance.exists_rich_sample
