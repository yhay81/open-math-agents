import MeanFromCells

namespace Erdos142TripleCells

open Finset

theorem touches_double_le_three (S : Finset ℕ) {y : ℕ} (hyS : y ∈ S) :
    2*((triples S).filter (fun v => y=v.1 ∨ y=v.2.1 ∨ y=v.2.2)).card ≤ 3*(S.card-1) := by
  classical
  let mid := (triples S).filter (fun v => y=v.2.1)
  let ends := (triples S).filter (fun v => y=v.1 ∨ y=v.2.2)
  have mid_info {v : Triple} (hv : v ∈ mid) :
      v.1 ∈ S ∧ v.2.2 ∈ S ∧ v.1 < y ∧ y < v.2.2 ∧
        v.1+v.2.2=y+y ∧ v.2.1=y := by
    obtain ⟨ht,hm⟩ := Finset.mem_filter.mp hv
    rcases v with ⟨a,b,c⟩
    obtain ⟨ha,_,hc,hl,he⟩ := mem_triples.mp ht
    change y=b at hm
    subst b
    exact ⟨ha,hc,hl,(show y<c by omega),he,rfl⟩
  let lo := mid.image Prod.fst
  let hi := mid.image (fun v => v.2.2)
  have calc₁ : lo.card = mid.card := by
    apply Finset.card_image_iff.mpr
    intro v hv w hw he
    have v₀ := mid_info hv
    have w₀ := mid_info hw
    exact Prod.ext he (Prod.ext (by omega) (by omega))
  have calc₂ : hi.card = mid.card := by
    apply Finset.card_image_iff.mpr
    intro v hv w hw he
    have v₀ := mid_info hv
    have w₀ := mid_info hw
    change v.2.2 = w.2.2 at he
    exact Prod.ext (by omega) (Prod.ext (by omega) he)
  have di : Disjoint lo hi := by
    apply Finset.disjoint_left.mpr
    rintro v hv hw
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp hw
    have x₀ := (mid_info ha).2.2.1
    have x₁ := (mid_info hb).2.2.2.1
    change b.2.2=a.1 at he
    omega
  have hsub : lo ∪ hi ⊆ S.erase y := by
    intro z hz
    rcases Finset.mem_union.mp hz with hk | hk
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hk
      have h := mid_info hv
      exact Finset.mem_erase.mpr ⟨ne_of_lt h.2.2.1,h.1⟩
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hk
      have h := mid_info hv
      exact Finset.mem_erase.mpr ⟨ne_of_gt h.2.2.2.1,h.2.1⟩
  have doubled := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint di,calc₁,calc₂,Finset.card_erase_of_mem hyS] at doubled
  have ec : ends.card ≤ (S.erase y).card := by
    apply Finset.card_le_card_of_injOn (fun (v : Triple) => v.2.1)
    · rintro ⟨a,b,c⟩ ht
      obtain ⟨ht,hh⟩ := Finset.mem_filter.mp ht
      obtain ⟨_,hb,_,hl,hm⟩ := mem_triples.mp ht
      change y=a ∨ y=c at hh
      exact Finset.mem_erase.mpr ⟨(show b≠y by omega),hb⟩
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
  rw [Finset.card_erase_of_mem hyS] at ec
  have sub : (triples S).filter (fun v => y=v.1 ∨ y=v.2.1 ∨ y=v.2.2) ⊆ mid ∪ ends := by
    intro v hv
    obtain ⟨hv,h⟩ := Finset.mem_filter.mp hv
    rcases h with h | h | h
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv,Or.inl h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv,Or.inr h⟩)
  have hc := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  omega

private theorem exchange_touch_bound (S : Finset ℕ) (x y : ℕ) :
    let A := insert y (S.erase x)
    (triples A).card ≤ (triples S).card +
      ((triples A).filter (fun v => y=v.1 ∨ y=v.2.1 ∨ y=v.2.2)).card := by
  classical
  let A := insert y (S.erase x)
  let touch := (triples A).filter (fun v => y=v.1 ∨ y=v.2.1 ∨ y=v.2.2)
  have sub : triples A ⊆ triples S ∪ touch := by
    rintro ⟨a,b,c⟩ ht
    by_cases hit : y=a ∨ y=b ∨ y=c
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht,hit⟩)
    · obtain ⟨ha,hb,hc,hl,hm⟩ := mem_triples.mp ht
      have old (v : ℕ) (hv : v ∈ A) (hne : y≠v) : v ∈ S := by
        rcases Finset.mem_insert.mp hv with h | h
        · exact False.elim (hne h.symm)
        · exact (Finset.erase_subset x S) h
      exact Finset.mem_union_left _ (mem_triples.mpr
        ⟨old a ha (fun h => hit (Or.inl h)),old b hb (fun h => hit (Or.inr (Or.inl h))),
          old c hc (fun h => hit (Or.inr (Or.inr h))),hl,hm⟩)
  exact (Finset.card_le_card sub).trans (Finset.card_union_le _ _)

theorem exchange_sharp (S : Finset ℕ) {x y : ℕ} (hx : x ∈ S) (hy : y ∉ S) :
    2*|((triples (insert y (S.erase x))).card : ℤ) - (triples S).card| ≤
      3*((S.card-1 : ℕ) : ℤ) := by
  classical
  let A := insert y (S.erase x)
  have hy' : y ∉ S.erase x := fun hs => hy ((Finset.erase_subset x S) hs)
  have hxy : x≠y := fun he => hy (he ▸ hx)
  have ca : A.card = S.card := by
    rw [show A=insert y (S.erase x) from rfl,Finset.card_insert_of_notMem hy',
      Finset.card_erase_of_mem hx]
    have hpos := Finset.card_pos.mpr ⟨x,hx⟩
    omega
  have ya : y ∈ A := Finset.mem_insert_self _ _
  have back : insert x (A.erase y) = S := by simp [A,hy',Finset.insert_erase hx]
  have fwd := exchange_touch_bound S x y
  have rev := exchange_touch_bound A y x
  change (triples A).card ≤ (triples S).card +
    ((triples A).filter (fun v => y=v.1 ∨ y=v.2.1 ∨ y=v.2.2)).card at fwd
  rw [back] at rev
  have t₁ := touches_double_le_three A ya
  rw [ca] at t₁
  have t₀ := touches_double_le_three S hx
  change 2*|((triples A).card : ℤ) - (triples S).card| ≤ _
  rcases le_total ((triples A).card : ℤ) ((triples S).card : ℤ) with hp | hp
  · rw [abs_of_nonpos (by omega)]
    omega
  · rw [abs_of_nonneg (by omega)]
    omega

end Erdos142TripleCells
