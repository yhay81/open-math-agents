import ThreeCopies
import OfficialBridge
import LocalSamples

/-! Fixed-size zero and positive options inside the same four-progression-free cell.
The underlying rich envelope is the three-copy theorem of Erdos142TripleBalance. -/

namespace Erdos142TripleCells

open Erdos142 Finset

private theorem six_choose_three (x : ℕ) : 6*x.choose 3 = x*(x-1)*(x-2) := by
  have h₂ : x.choose 2*2=x*(x-1) := by simpa using Nat.choose_succ_right_eq x 1
  have h₃ : x.choose 3*3=x.choose 2*(x-2) := Nat.choose_succ_right_eq x 2
  calc
    _ = (x.choose 3*3)*2 := by ring
    _ = (x.choose 2*2)*(x-2) := by rw [h₃]; ring
    _ = _ := by rw [h₂]

theorem sample_gain {b s K T W : ℕ} (hb : 3 ≤ b) (hs : b ≤ s)
    (rich : s^3 ≤ K*T) (sampled : T*b.choose 3 ≤ W*(3*s).choose 3) :
    b*(b-1)*(b-2) ≤ 27*K*W ∧ 2*b^3 ≤ 243*K*W := by
  have cap : 6*(3*s).choose 3 ≤ (3*s)^3 := by
    rw [six_choose_three]
    calc
      _ ≤ (3*s)*(3*s)*(3*s) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.sub_le _ _)
      _ = _ := by ring
  have combined : s^3*(6*b.choose 3) ≤ s^3*(27*K*W) := by
    calc
      _ ≤ (K*T)*(6*b.choose 3) := Nat.mul_le_mul_right _ rich
      _ = (6*K)*(T*b.choose 3) := by ring
      _ ≤ (6*K)*(W*(3*s).choose 3) := Nat.mul_le_mul_left _ sampled
      _ = (K*W)*(6*(3*s).choose 3) := by ring
      _ ≤ (K*W)*(3*s)^3 := Nat.mul_le_mul_left _ cap
      _ = _ := by ring
  have out := Nat.le_of_mul_le_mul_left combined (pow_pos (show 0 < s by omega) 3)
  rw [six_choose_three] at out
  have cost : 2*b^3 ≤ 9*(b*(b-1)*(b-2)) := by
    calc
      _ = b*((2*b)*b) := by ring
      _ ≤ b*((3*(b-1))*(3*(b-2))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
      _ = _ := by ring
  exact ⟨out,cost.trans (by calc
    _ ≤ 9*(27*K*W) := Nat.mul_le_mul_left 9 out
    _ = _ := by ring)⟩

theorem adjustable_rich_cell (L b : ℕ) (hb : 3 ≤ b) (bl : b ≤ r 3 L) :
    ∃ Q ⊆ Icc 1 (15*L), freeFour Q ∧
      ∃ P₀ ⊆ Q, ∃ P₁ ⊆ Q, P₀.card=b ∧ P₁.card=b ∧ (triples P₀).card=0 ∧
        0<(triples P₁).card ∧ b*(b-1)*(b-2) ≤ 27*(4*L+1)*(triples P₁).card ∧
        2*b^3 ≤ 243*(4*L+1)*(triples P₁).card := by
  classical
  obtain ⟨B,_,cB,fB,Q,qI,bq,cQ,fQ,rich⟩ :=
    Erdos142TripleBalance.rich_three_cell L (15*L) le_rfl
  obtain ⟨P₀,pB,c₀⟩ := Finset.exists_subset_card_eq (s:=B) (show b ≤ B.card by simpa [cB] using bl)
  have b₃ := labels_of_official fB
  have zero : triples P₀=∅ := (freeLabels_iff P₀).mp
    (fun x hx y hy z hz eq => b₃ x (pB hx) y (pB hy) z (pB hz) eq)
  have bQ : b ≤ Q.card := by omega
  obtain ⟨_,_,P₁,pQ,_,c₁,_,high⟩ := samples_bracket_mean Q hb bQ
  change B.card^3 ≤ (4*L+1)*(intervalPairs (15*L) Q).card at rich
  rw [intervalPairs_count qI] at rich
  rw [cQ] at high
  obtain ⟨ineq,ineq'⟩ := sample_gain hb (show b ≤ B.card by omega) rich high
  have pos : 0<(triples P₁).card := by
    by_contra! h
    have hz : (triples P₁).card=0 := by omega
    rw [hz,Nat.mul_zero] at ineq
    have h' : 0 < b*(b-1)*(b-2) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    omega
  exact ⟨Q,qI,(official_four_iff Q).mp fQ,P₀,pB.trans bq,P₁,pQ,c₀,c₁,
    by simp [zero],pos,ineq,ineq'⟩

theorem triple_count_le_square (S : Finset ℕ) : (triples S).card ≤ S.card^2 := by
  calc
    _ ≤ (S ×ˢ S).card := by
      apply Finset.card_le_card_of_injOn (fun (v : Triple) => (v.1,v.2.1))
      · rintro ⟨a,b,c⟩ h
        obtain ⟨ha,hb,_,_,_⟩ := mem_triples.mp h
        exact Finset.mem_product.mpr ⟨ha,hb⟩
      · rintro ⟨a,b,c⟩ h ⟨x,y,z⟩ h' he
        obtain ⟨_,_,_,_,hm⟩ := mem_triples.mp h
        obtain ⟨_,_,_,_,hm'⟩ := mem_triples.mp h'
        change (a,b)=(x,y) at he
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl,rfl⟩ := he
        have hz : c=z := by omega
        simp [hz]
    _ = _ := by rw [Finset.card_product,pow_two]

theorem adjustable_from_extremizer (L b : ℕ) (hL : 0 < L) (hb : 3 ≤ b) (bl : b ≤ r 3 L) :
    ∃ W : ℕ, 0 < W ∧ W ≤ b^2 ∧ b*(b-1)*(b-2) ≤ 27*(4*L+1)*W ∧ 2*b^3 ≤ 243*(4*L+1)*W ∧
      ∀ (h M : ℕ) (D : Finset ℕ), D ⊆ range M → freeLabels D → h+(W-1) ≤ D.card →
        ∃ Y ⊆ range (4*(15*L+1)*M), freeFour Y ∧
          ∀ t < (h+1)*W, ∃ C ⊆ Y, C.card=h*b+(W-1)*3 ∧ (triples C).card=t := by
  obtain ⟨Q,qI,fq,P₀,p₀,P₁,p₁,c₀,c₁,z,pos,low,low'⟩ := adjustable_rich_cell L b hb bl
  let W := (triples P₁).card
  have boundQ : ∀ a ∈ Q, a < 15*L+1 := by
    intro a ha
    have h := (Finset.mem_Icc.mp (qI ha)).2
    omega
  refine ⟨W,pos,by simpa [W,c₁] using triple_count_le_square P₁,low,low',?_⟩
  intro h M D dm fd enough
  obtain ⟨Y,sub,fy,counts⟩ := fill_labels D P₀ P₁ Q fd pos (show 4 < 15*L+1 by omega)
    enough boundQ fq p₀ p₁ c₀ c₁ z rfl
  refine ⟨Y,?_,fy,counts⟩
  intro x hx
  apply Finset.mem_range.mpr
  apply packed_lt (fun u hu => Finset.mem_range.mp (dm hu)) (P:=fun _ => Q ∪ unitHost) _ x (sub hx)
  intro _ _ a ha
  rcases Finset.mem_union.mp ha with ha | ha
  · exact boundQ a ha
  · simp [unitHost] at ha
    omega

end Erdos142TripleCells
