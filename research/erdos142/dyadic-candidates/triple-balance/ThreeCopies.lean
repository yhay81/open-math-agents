import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1
import Mathlib.Combinatorics.Pigeonhole

/-! A quantitative separated-copy construction on the positive integers.
The all-positive difference bridge and extremizer are the registered R2 lemmas.
The separated-translate device follows Fox and Pohoata. -/
namespace Erdos142TripleBalance

open Finset Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R2
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1

def copies (B : Finset ℕ) (L b : ℕ) : Finset ℕ :=
  B ∪ B.image (6*L + ·) ∪ B.image (b + ·)

private theorem mem_copies {B : Finset ℕ} {L b x : ℕ} :
    x ∈ copies B L b ↔ ∃ o, (o = 0 ∨ o = 6*L ∨ o = b) ∧ ∃ y ∈ B, x = o+y := by
  simp only [copies, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ((h | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩)
    · exact ⟨0, Or.inl rfl, x, h, by omega⟩
    · exact ⟨_, Or.inr (Or.inl rfl), y, hy, rfl⟩
    · exact ⟨_, Or.inr (Or.inr rfl), y, hy, rfl⟩
  · rintro ⟨o, ho, y, hy, rfl⟩
    rcases ho with rfl | rfl | rfl
    · exact Or.inl (Or.inl (by simpa using hy))
    · exact Or.inl (Or.inr ⟨y, hy, rfl⟩)
    · exact Or.inr ⟨y, hy, rfl⟩

theorem copies_properties {B : Finset ℕ} {L b : ℕ}
    (hB : B ⊆ Icc 1 L) (fB : (B : Set ℕ).IsAPOfLengthFree 4)
    (lo : 10*L ≤ b) (hi : b ≤ 14*L) :
    B ⊆ copies B L b ∧ copies B L b ⊆ Icc 1 (15*L) ∧
    (copies B L b).card = 3*B.card ∧
    ((copies B L b : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4 := by
  classical
  have hbnd {x : ℕ} (hx : x ∈ B) := Finset.mem_Icc.mp (hB hx)
  have hdisj₁ : Disjoint B (B.image (6*L + ·)) := by
    apply Finset.disjoint_left.mpr
    rintro z hz hz'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz'
    have := hbnd hz
    have := hbnd hy
    omega
  have hdisj₂ : Disjoint (B ∪ B.image (6*L + ·)) (B.image (b + ·)) := by
    apply Finset.disjoint_left.mpr
    rintro z hz hz'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz'
    have := hbnd hy
    rcases Finset.mem_union.mp hz with ht | ht
    · have := hbnd ht
      omega
    · obtain ⟨w, hw, eq⟩ := Finset.mem_image.mp ht
      have := hbnd hw
      omega
  refine ⟨(Finset.subset_union_left.trans Finset.subset_union_left), ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨o,ho,y,hy,rfl⟩ := mem_copies.mp hz
    have := hbnd hy
    apply Finset.mem_Icc.mpr
    rcases ho with rfl | rfl | rfl <;> omega
  · rw [copies, Finset.card_union_of_disjoint hdisj₂, Finset.card_union_of_disjoint hdisj₁,
      Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h),
      Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)]
    omega
  · apply free_of_noAP (k := 4) (by decide)
    rintro ⟨a,d,hd,h⟩
    have envelope (i : ℕ) (hit : i < 4) :
        (0 < a+i*d ∧ a+i*d ≤ L) ∨ (6*L < a+i*d ∧ a+i*d ≤ 7*L) ∨
        (b < a+i*d ∧ a+i*d ≤ b+L) := by
      obtain ⟨o,ho,y,hy,eq⟩ := mem_copies.mp (h i hit)
      have := hbnd hy
      rcases ho with rfl | rfl | rfl <;> omega
    have same : ∃ o, (o = 0 ∨ o = 6*L ∨ o = b) ∧ o < a ∧ a+3*d ≤ o+L := by
      have short : d ≤ L := by
        by_contra! hlong
        have m₁ : 6*L < a+d := by
          rcases envelope 1 (by decide) with t | t | t <;> omega
        have m₂ : b < a+2*d := by
          rcases envelope 2 (by decide) with t | t | t <;> omega
        rcases envelope 3 (by decide) with t | t | t <;> omega
      rcases envelope 0 (by decide) with t₀ | t₀ | t₀
      · refine ⟨0, Or.inl rfl, by omega, ?_⟩
        rcases envelope 3 (by decide) with t | t | t <;> omega
      · refine ⟨6*L, Or.inr (Or.inl rfl), by omega, ?_⟩
        rcases envelope 3 (by decide) with t | t | t <;> omega
      · refine ⟨b, Or.inr (Or.inr rfl), by omega, ?_⟩
        rcases envelope 3 (by decide) with t | t | t <;> omega
    obtain ⟨o,ho,ha,hend⟩ := same
    apply no_positive_step (by decide : 1 < 4) fB ⟨a-o,d,hd,?_⟩
    intro i hit
    obtain ⟨v,hv,y,hy,eq⟩ := mem_copies.mp (h i hit)
    have := hbnd hy
    have hlast := Nat.mul_le_mul_right d (show i ≤ 3 by omega)
    have sameOff : o = v := by
      rcases ho with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> omega
    have eq' : a-o+i*d = y := by omega
    exact eq' ▸ hy

/-- Ordered start and positive step, in the same interval convention as R4.H1. -/
def triplePairs (N : ℕ) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 N ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => p.1 + 2*p.2 ≤ N)).filter
    (fun p => p.1 ∈ S ∧ p.1+p.2 ∈ S ∧ p.1+2*p.2 ∈ S)

theorem rich_copies {B : Finset ℕ} {L N : ℕ} (hB : B ⊆ Icc 1 L)
    (fB : (B : Set ℕ).IsAPOfLengthFree 4) (hN : 15*L ≤ N) :
    ∃ X ⊆ Icc 1 (15*L), B ⊆ X ∧ X.card = 3*B.card ∧
      (X : Set ℕ).IsAPOfLengthFree 4 ∧ B.card^3 ≤ (4*L+1)*(triplePairs N X).card := by
  classical
  let S := B ×ˢ (B ×ˢ B)
  let tag := fun p : ℕ × ℕ × ℕ => p.1+p.2.2+2*(L-p.2.1)
  let bins := range (4*L+1)
  let fibre := fun j => S.filter (fun p => tag p = j)
  have bnd {x : ℕ} (hx : x ∈ B) := Finset.mem_Icc.mp (hB hx)
  have mapsto (x) (hx : x ∈ S) : tag x ∈ bins := by
    obtain ⟨h₁,h₂,h₃⟩ : x.1 ∈ B ∧ x.2.1 ∈ B ∧ x.2.2 ∈ B := by simpa [S] using hx
    have := bnd h₁
    have := bnd h₂
    have := bnd h₃
    simp only [bins, Finset.mem_range, tag]
    omega
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image bins (fun j => (fibre j).card)
    (by exact ⟨0, Finset.mem_range.mpr (by omega)⟩)
  have hj' : j < 4*L+1 := Finset.mem_range.mp hj
  let b := 14*L-j
  have hlo : 10*L ≤ b := by dsimp [b]; omega
  have hhi : b ≤ 14*L := Nat.sub_le _ _
  obtain ⟨hBX,hs,cX,fX⟩ := copies_properties hB fB hlo hhi
  refine ⟨copies B L b,hs,hBX,cX,fX,?_⟩
  have sumFib : S.card = ∑ t ∈ bins, (fibre t).card :=
    Finset.card_eq_sum_card_fiberwise mapsto
  have bound : B.card^3 ≤ (4*L+1)*(fibre j).card := by
    calc
      _ = S.card := by simp [S, pow_succ, Nat.mul_assoc]
      _ = _ := sumFib
      _ ≤ ∑ _t ∈ bins, (fibre j).card := Finset.sum_le_sum hm
      _ = _ := by simp [bins]
  apply bound.trans
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ × ℕ => (p.1,6*L+p.2.1-p.1))
  · rintro ⟨x,y,z⟩ hp
    obtain ⟨⟨hx,hy,hz⟩,hjx⟩ : (x ∈ B ∧ y ∈ B ∧ z ∈ B) ∧ x+z+2*(L-y)=j := by
      simpa [fibre, S, tag] using hp
    have := bnd hx
    have := bnd hy
    have := bnd hz
    let d := 6*L+y-x
    have hm : x+d=6*L+y := by dsimp [d]; omega
    have hh : x+2*d=b+z := by dsimp [d,b]; omega
    change (x,d) ∈ triplePairs N (copies B L b)
    simp only [triplePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨⟨by omega,by omega⟩,⟨by dsimp [d]; omega, by dsimp [d]; omega⟩⟩,by omega⟩,
      hBX hx, hm ▸ mem_copies.mpr ⟨_,Or.inr (Or.inl rfl),y,hy,rfl⟩,
      hh ▸ mem_copies.mpr ⟨_,Or.inr (Or.inr rfl),z,hz,rfl⟩⟩
  · rintro ⟨x,y,z⟩ hp ⟨x',y',z'⟩ hp' eq
    obtain ⟨⟨hx,hy,hz⟩,hjx⟩ : (x ∈ B ∧ y ∈ B ∧ z ∈ B) ∧ x+z+2*(L-y)=j := by
      simpa [fibre, S, tag] using hp
    obtain ⟨⟨hx',hy',hz'⟩,hjx'⟩ : (x' ∈ B ∧ y' ∈ B ∧ z' ∈ B) ∧ x'+z'+2*(L-y')=j := by
      simpa [fibre, S, tag] using hp'
    have := bnd hx
    have := bnd hy
    have := bnd hx'
    have := bnd hy'
    simp only [Prod.mk.injEq] at eq ⊢
    omega

theorem rich_extremizer (L N : ℕ) (hN : 15*L ≤ N) :
    ∃ X ⊆ Icc 1 (15*L), X.card = 3*r 4 L ∧ (X : Set ℕ).IsAPOfLengthFree 4 ∧
      (r 4 L)^3 ≤ (4*L+1)*(triplePairs N X).card := by
  obtain ⟨B,hB,fB,hc⟩ := extremizer (by decide : 1 < 4) L
  obtain ⟨X,hX,hsub,hcard,hf,hT⟩ := rich_copies hB fB hN
  exact ⟨X,hX,by simpa [hc] using hcard,hf,by simpa [hc] using hT⟩

/-- A three-free cell is contained in the rich common four-free envelope. -/
theorem rich_three_cell (L N : ℕ) (hN : 15*L ≤ N) :
    ∃ B ⊆ Icc 1 L, B.card = r 3 L ∧ (B : Set ℕ).IsAPOfLengthFree 3 ∧
      ∃ X ⊆ Icc 1 (15*L), B ⊆ X ∧ X.card = 3*B.card ∧
        (X : Set ℕ).IsAPOfLengthFree 4 ∧ B.card^3 ≤ (4*L+1)*(triplePairs N X).card := by
  obtain ⟨B,hB,fB,hc⟩ := extremizer (by decide : 1 < 3) L
  have f4 : (B : Set ℕ).IsAPOfLengthFree 4 := by
    apply free_of_noAP (k := 4) (by decide)
    rintro ⟨a,d,hd,h⟩
    exact no_positive_step (by decide : 1 < 3) fB
      ⟨a,d,hd,fun i hi => h i (hi.trans_le (by decide : 3 ≤ 4))⟩
  exact ⟨B,hB,hc,fB,rich_copies hB f4 hN⟩

end Erdos142TripleBalance

#print axioms Erdos142TripleBalance.rich_extremizer

#print axioms Erdos142TripleBalance.rich_three_cell
