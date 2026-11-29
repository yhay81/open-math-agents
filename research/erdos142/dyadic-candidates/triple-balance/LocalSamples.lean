import FixedSizeMean
import StartStep

/-! Fixed-size poor and rich samples for the same interval triple count. -/

namespace Erdos142TripleCells

open Finset
open scoped BigOperators

private theorem edge_info {S : Finset ℕ} {e : Finset ℕ} (h : e ∈ edges S) :
    e ⊆ S ∧ e.card=3 := by
  obtain ⟨⟨a,b,c⟩,ht,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨ha,hb,hc,hl,hm⟩ := mem_triples.mp ht
  constructor
  · intro z hz
    simp [edgeOf] at hz
    rcases hz with rfl|rfl|rfl
    · exact ha
    · exact hb
    · exact hc
  · have h₀ : a ∉ ({b,c} : Finset ℕ) := by simp only [Finset.mem_insert,Finset.mem_singleton]; omega
    have h₁ : b ∉ ({c} : Finset ℕ) := by simp only [Finset.mem_singleton]; omega
    change ({a,b,c} : Finset ℕ).card=3
    rw [Finset.card_insert_of_notMem h₀,Finset.card_insert_of_notMem h₁,Finset.card_singleton]

private theorem edges_restrict {A S : Finset ℕ} (sub : A ⊆ S) :
    (edges S).filter (· ⊆ A) = edges A := by
  ext e
  constructor
  · intro he
    obtain ⟨he,hA⟩ := Finset.mem_filter.mp he
    obtain ⟨⟨a,b,c⟩,ht,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨_,_,_,hl,hm⟩ := mem_triples.mp ht
    exact Finset.mem_image.mpr ⟨(a,b,c),mem_triples.mpr
      ⟨hA (by simp [edgeOf]),hA (by simp [edgeOf]),hA (by simp [edgeOf]),hl,hm⟩,rfl⟩
  · intro he
    refine Finset.mem_filter.mpr ⟨?_,(edge_info he).1⟩
    obtain ⟨⟨a,b,c⟩,ht,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨ha,hb,hc,hl,hm⟩ := mem_triples.mp ht
    exact Finset.mem_image.mpr ⟨(a,b,c),mem_triples.mpr
      ⟨sub ha,sub hb,sub hc,hl,hm⟩,rfl⟩

theorem samples_bracket_mean (X : Finset ℕ) {v : ℕ} (hv : 3 ≤ v) (hx : v ≤ X.card) :
    ∃ lo ⊆ X, ∃ hi ⊆ X, lo.card=v ∧ hi.card=v ∧
      (triples lo).card*X.card.choose 3 ≤ (triples X).card*v.choose 3 ∧
      (triples X).card*v.choose 3 ≤ (triples hi).card*X.card.choose 3 := by
  classical
  let L := X.powersetCard v
  have hL : L.Nonempty := by
    obtain ⟨A,sub,ca⟩ := Finset.exists_subset_card_eq hx
    exact ⟨A,Finset.mem_powersetCard.mpr ⟨sub,ca⟩⟩
  let F := fun A : Finset ℕ => (triples A).card*X.card.choose 3
  obtain ⟨lo,hlo,low⟩ := Finset.exists_min_image L F hL
  obtain ⟨hi,hhi,high⟩ := Finset.exists_max_image L F hL
  obtain ⟨loX,cl⟩ := Finset.mem_powersetCard.mp hlo
  obtain ⟨hiX,ch⟩ := Finset.mem_powersetCard.mp hhi
  have mean : ∑ A ∈ L, F A = L.card * ((triples X).card * v.choose 3) := by
    have hsum := Erdos142TripleBalance.sum_induced_counts X (edges X) 3 v hv (fun _ he => edge_info he)
    have htotal : ∑ A ∈ L, (triples A).card = (triples X).card*(X.card-3).choose (v-3) := by
      rw [←card_edges X, ←hsum]
      exact Finset.sum_congr rfl (fun A hA => by
        rw [edges_restrict (Finset.mem_powersetCard.mp hA).1,card_edges])
    dsimp only [F]
    rw [←Finset.sum_mul,htotal,show L.card=X.card.choose v from Finset.card_powersetCard _ _]
    have eq := Nat.choose_mul (n:=X.card) hv
    calc
      _ = (triples X).card * (X.card.choose 3*(X.card-3).choose (v-3)) := by ring
      _ = _ := by rw [←eq]; ring
  have low' : L.card*F lo ≤ ∑ A ∈ L, F A := by
    calc
      _ = ∑ _A ∈ L, F lo := by simp
      _ ≤ _ := Finset.sum_le_sum low
  have high' : ∑ A ∈ L, F A ≤ L.card*F hi := by
    calc
      _ ≤ ∑ _A ∈ L, F hi := Finset.sum_le_sum high
      _ = _ := by simp
  rw [mean] at low' high'
  exact ⟨lo,loX,hi,hiX,cl,ch,Nat.le_of_mul_le_mul_left low' (Finset.card_pos.mpr hL),
    Nat.le_of_mul_le_mul_left high' (Finset.card_pos.mpr hL)⟩

end Erdos142TripleCells
