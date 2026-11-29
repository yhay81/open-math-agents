import TripleCells
import Mathlib.Data.Nat.Choose.Basic

namespace Erdos142TripleCells

open Finset

theorem triples_mono {A B : Finset ℕ} (sub : A ⊆ B) : triples A ⊆ triples B := by
  rintro ⟨a,b,c⟩ ht
  obtain ⟨ha,hb,hc,hl,hm⟩ := mem_triples.mp ht
  exact mem_triples.mpr ⟨sub ha,sub hb,sub hc,hl,hm⟩

theorem freeFour_mono {A B : Finset ℕ} (sub : A ⊆ B) (free : freeFour B) : freeFour A := by
  intro a d hd h₀ h₁ h₂ h₃
  exact free a d hd (sub h₀) (sub h₁) (sub h₂) (sub h₃)

theorem touches_at_most_twice (S : Finset ℕ) (y : ℕ) :
    ((triples S).filter (fun v => y=v.1 ∨ y=v.2.1 ∨ y=v.2.2)).card ≤ 2*S.card := by
  classical
  let mid := (triples S).filter (fun v => y=v.2.1)
  let ends := (triples S).filter (fun v => y=v.1 ∨ y=v.2.2)
  have hm : mid.card ≤ S.card := by
    apply Finset.card_le_card_of_injOn (fun (v : Triple) => v.1)
    · rintro ⟨a,b,c⟩ ht
      exact (mem_triples.mp (Finset.mem_filter.mp ht).1).1
    · rintro ⟨a,b,c⟩ ht ⟨p,q,r⟩ ht' he
      obtain ⟨hh,hy⟩ := Finset.mem_filter.mp ht
      obtain ⟨hh',hy'⟩ := Finset.mem_filter.mp ht'
      obtain ⟨_,_,_,_,ha⟩ := mem_triples.mp hh
      obtain ⟨_,_,_,_,hb⟩ := mem_triples.mp hh'
      change y=b at hy
      change y=q at hy'
      change a=p at he
      have eq₁ : b=q := by omega
      have eq₂ : c=r := by omega
      simp [he,eq₁,eq₂]
  have he : ends.card ≤ S.card := by
    apply Finset.card_le_card_of_injOn (fun (v : Triple) => v.2.1)
    · rintro ⟨a,b,c⟩ ht
      exact (mem_triples.mp (Finset.mem_filter.mp ht).1).2.1
    · rintro ⟨a,b,c⟩ ht ⟨p,q,r⟩ ht' he
      obtain ⟨hh,hy⟩ := Finset.mem_filter.mp ht
      obtain ⟨hh',hy'⟩ := Finset.mem_filter.mp ht'
      obtain ⟨_,_,_,hl,ha⟩ := mem_triples.mp hh
      obtain ⟨_,_,_,hl',hb⟩ := mem_triples.mp hh'
      change y=a ∨ y=c at hy
      change y=p ∨ y=r at hy'
      change b=q at he
      have eq₀ : a=p := by omega
      have eq₂ : c=r := by omega
      simp [he,eq₀,eq₂]
  have sub : (triples S).filter (fun v => y=v.1 ∨ y=v.2.1 ∨ y=v.2.2) ⊆ mid ∪ ends := by
    intro v hv
    obtain ⟨hv,h⟩ := Finset.mem_filter.mp hv
    rcases h with h | h | h
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv,Or.inl h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv,Or.inr h⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (by omega))

theorem exchange_count (S : Finset ℕ) {x y : ℕ} (hx : x ∈ S) (hy : y ∉ S) :
    (triples (insert y (S.erase x))).card ≤ (triples S).card + 2*S.card := by
  classical
  let A := insert y (S.erase x)
  have hy' : y ∉ S.erase x := fun h => hy ((Finset.erase_subset _ _) h)
  have ca : A.card=S.card := by
    rw [show A=insert y (S.erase x) from rfl, Finset.card_insert_of_notMem hy',
      Finset.card_erase_of_mem hx]
    have hpos := Finset.card_pos.mpr ⟨x,hx⟩
    omega
  let touch := (triples A).filter (fun v => y=v.1 ∨ y=v.2.1 ∨ y=v.2.2)
  have sub : triples A ⊆ triples S ∪ touch := by
    rintro ⟨a,b,c⟩ ht
    by_cases hit : y=a ∨ y=b ∨ y=c
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht,hit⟩)
    · obtain ⟨ha,hb,hc,hl,hm⟩ := mem_triples.mp ht
      have old (v : ℕ) (hv : v ∈ A) (hne : y≠v) : v ∈ S := by
        have hv' := Finset.mem_insert.mp hv
        rcases hv' with h | h
        · exact False.elim (hne h.symm)
        · exact (Finset.erase_subset x S) h
      exact Finset.mem_union_left _ (mem_triples.mpr
        ⟨old a ha (fun h => hit (Or.inl h)),old b hb (fun h => hit (Or.inr (Or.inl h))),
          old c hc (fun h => hit (Or.inr (Or.inr h))),hl,hm⟩)
  have hct : touch.card ≤ 2*S.card := by
    simpa only [ca] using touches_at_most_twice A y
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (by omega))

theorem nearest_between (P D lo hi : ℕ) (hD : 0<D) (hl : lo*D≤P) (hh : P≤hi*D) :
    ∃ t, lo≤t ∧ t≤hi ∧ 2*|(t : ℤ)*D - P| ≤ D := by
  have hd : P/D * D + P%D = P := by simpa [Nat.mul_comm] using Nat.div_add_mod P D
  have hr := Nat.mod_lt P hD
  have hlow : lo ≤ P/D := (Nat.le_div_iff_mul_le hD).mpr hl
  have hhigh : P/D ≤ hi := by
    by_contra! h
    have h' := Nat.mul_le_mul_right D (show hi+1 ≤ P/D by omega)
    rw [Nat.add_mul,Nat.one_mul] at h'
    omega
  have hz : ((P/D : ℕ) : ℤ)*D + (P%D : ℕ) = P := by exact_mod_cast hd
  by_cases small : 2*(P%D) ≤ D
  · refine ⟨P/D,hlow,hhigh,?_⟩
    rw [abs_of_nonpos (by omega)]
    omega
  · refine ⟨P/D+1,by omega,?_,?_⟩
    · by_contra! h
      have he : hi = P/D := by omega
      rw [he] at hh
      omega
    · simp only [Nat.cast_add,Nat.cast_one]
      rw [add_mul,one_mul,abs_of_nonneg (by omega)]
      omega

theorem realize_between {l u g : ℕ} (X Y lo hi : Finset ℕ)
    (boundX : ∀ x ∈ X, x < l) (boundY : ∀ y ∈ Y, y < l)
    (loX : lo ⊆ X) (hiX : hi ⊆ X) (lc : lo.card=u) (hc : hi.card=u)
    (fill : ∀ t ≤ 2*u, ∃ C ⊆ Y, C.card=g ∧ (triples C).card=t)
    {v : ℕ} (fl : (triples lo).card≤v) (fh : v≤(triples hi).card) :
    ∃ A ⊆ X ∪ Y.image (4*l + ·), A.card=u+g ∧ (triples A).card=v := by
  classical
  obtain ⟨S,sX,sc,z,hz,he⟩ := Erdos142TripleBalance.exchange_integer_fill X lo hi u
    (fun S => (triples S).card) v (2*u) loX hiX lc hc fl fh (by
      intro U _ hU x hx y _ hy
      simpa [hU] using exchange_count U hx hy)
  obtain ⟨C,cY,cc,ct⟩ := fill z hz
  have h := separated_union S C (fun x h => boundX x (sX h)) (fun y h => boundY y (cY h))
  refine ⟨S ∪ C.image (4*l + ·),Finset.union_subset_union sX (Finset.image_subset_image cY),?_,?_⟩
  · simpa [sc,cc] using h.1
  · exact h.2.1.trans (by simpa [ct] using he)

theorem nearMean_of_adjustable {l u g N : ℕ} (X Y lo hi : Finset ℕ)
    (hN : 0<N.choose 3) (ambient : X ∪ Y.image (4*l + ·) ⊆ Finset.Icc 1 N)
    (boundX : ∀ x ∈ X, x < l) (boundY : ∀ y ∈ Y, y < l)
    (freeX : freeFour X) (freeY : freeFour Y)
    (loX : lo ⊆ X) (hiX : hi ⊆ X) (lc : lo.card=u) (hc : hi.card=u)
    (fill : ∀ t ≤ 2*u, ∃ C ⊆ Y, C.card=g ∧ (triples C).card=t)
    (fl : (triples lo).card*N.choose 3 ≤ (intervalEdges N).card*(u+g).choose 3)
    (fh : (intervalEdges N).card*(u+g).choose 3 ≤ (triples hi).card*N.choose 3) :
    ∃ A ⊆ X ∪ Y.image (4*l + ·), A ⊆ Finset.Icc 1 N ∧ A.card=u+g ∧ freeFour A ∧
      2*|(((intervalEdges N).filter (· ⊆ A)).card : ℤ)*N.choose 3 -
        ((intervalEdges N).card : ℤ)*A.card.choose 3| ≤ N.choose 3 := by
  obtain ⟨v,lv,hv,near⟩ := nearest_between ((intervalEdges N).card*(u+g).choose 3)
    (N.choose 3) (triples lo).card (triples hi).card hN fl fh
  obtain ⟨A,sub,ca,ct⟩ := realize_between X Y lo hi boundX boundY loX hiX lc hc fill lv hv
  have aI := sub.trans ambient
  refine ⟨A,sub,aI,ca,freeFour_mono sub ((separated_union X Y boundX boundY).2.2 freeX freeY),?_⟩
  rw [intervalEdges_count aI,ct,ca]
  simpa only [Nat.cast_mul] using near

end Erdos142TripleCells
