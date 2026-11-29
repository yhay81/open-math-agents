import MeanFromCells
import LocalSamples

/-! Finite construction of a size-adjusted sample at the exact interval mean. -/

namespace Erdos142TripleCells

open Finset

theorem nearMean_from_samples {l u g N : ℕ} (X Y Z : Finset ℕ)
    (hN : 0 < N.choose 3) (ambient : X ∪ Z.image (4*l + ·) ⊆ Icc 1 N)
    (boundX : ∀ x ∈ X, x < l) (boundZ : ∀ z ∈ Z, z < l) (ys : Y ⊆ X)
    (freeX : freeFour X) (freeZ : freeFour Z) (hu : 3 ≤ u) (hY : u ≤ Y.card)
    (fill : ∀ t ≤ 2*u, ∃ C ⊆ Z, C.card=g ∧ (triples C).card=t)
    (poor : (triples Y).card*u.choose 3*N.choose 3 ≤
      ((intervalEdges N).card*(u+g).choose 3)*Y.card.choose 3)
    (rich : ((intervalEdges N).card*(u+g).choose 3)*X.card.choose 3 ≤
      (triples X).card*u.choose 3*N.choose 3) :
    ∃ A ⊆ X ∪ Z.image (4*l + ·), A ⊆ Icc 1 N ∧ A.card=u+g ∧ freeFour A ∧
      2*|(((intervalEdges N).filter (· ⊆ A)).card : ℤ)*N.choose 3 -
        ((intervalEdges N).card : ℤ)*A.card.choose 3| ≤ N.choose 3 := by
  have hX := hY.trans (Finset.card_le_card ys)
  obtain ⟨lo,loY,_,_,lc,_,hl,_⟩ := samples_bracket_mean Y hu hY
  obtain ⟨_,_,hi,hiX,_,hc,_,hh⟩ := samples_bracket_mean X hu hX
  apply nearMean_of_adjustable X Z lo hi hN ambient boundX boundZ freeX freeZ
    (loY.trans ys) hiX lc hc fill
  · apply Nat.le_of_mul_le_mul_left (c:=Y.card.choose 3) _ (Nat.choose_pos (hu.trans hY))
    calc
      _ = ((triples lo).card*Y.card.choose 3)*N.choose 3 := by ring
      _ ≤ ((triples Y).card*u.choose 3)*N.choose 3 := Nat.mul_le_mul_right _ hl
      _ ≤ _ := poor
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_left (c:=X.card.choose 3) _ (Nat.choose_pos (hu.trans hX))
    calc
      _ = ((intervalEdges N).card*(u+g).choose 3)*X.card.choose 3 := by ring
      _ ≤ _ := rich
      _ ≤ ((triples hi).card*X.card.choose 3)*N.choose 3 := Nat.mul_le_mul_right _ hh
      _ = _ := by ring

end Erdos142TripleCells
