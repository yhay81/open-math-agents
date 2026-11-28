import Mathlib

/-! Exact upper bounds for integer masks that exclude three-term progressions with odd step. -/
namespace Erdos142OddMasks

open Finset
open scoped Pointwise

/-- Only positive odd differences are forbidden. Sites are indexed starting at zero. -/
def Free (s : Finset ℕ) : Prop :=
  ∀ a d : ℕ, d % 2 = 1 → a ∈ s → a + d ∈ s → a + 2*d ∉ s

private def slots (w p r : ℕ) := (range w).image (fun i => p*i + r)

private theorem slots_card (w p r : ℕ) (hp : 0 < p) : (slots w p r).card = w := by
  have hinj : Function.Injective (fun i : ℕ => p*i+r) := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_left hp (Nat.add_right_cancel h)
  rw [slots, card_image_of_injective _ hinj, card_range]

private theorem pair_bound {s a b opp avail : Finset ℕ} {r t : ℕ}
    (hf : Free s) (ha : a.Nonempty) (hb : b.Nonempty)
    (ha' : ∀ x ∈ a, x ∈ s ∧ x % 4 = r) (hb' : ∀ x ∈ b, x ∈ s ∧ x % 4 = t)
    (hd : t = r+2)
    (ho : opp ⊆ s) (hoa : opp ⊆ avail)
    (hmid : ∀ x ∈ a, ∀ y ∈ b, (x+y)/2 ∈ avail) :
    a.card + b.card + opp.card ≤ avail.card + 1 := by
  classical
  let mids := (a+b).image (fun v => v/2)
  have remsum {z : ℕ} (hz : z ∈ a+b) : z % 4 = (r+t)%4 := by
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hz
    have h := (ha' u hu).2
    have h' := (hb' v hv).2
    omega
  have inj : Set.InjOn (fun v : ℕ => v/2) (a+b : Finset ℕ) := by
    intro x hx y hy he
    have hx' := remsum hx
    have hy' := remsum hy
    change x/2=y/2 at he
    omega
  have hmcard : mids.card = (a+b).card := card_image_of_injOn inj
  have hdis : Disjoint mids opp := by
    apply disjoint_left.mpr
    intro v hvm hvo
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hvm
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    obtain ⟨hxs, hxr⟩ := ha' _ hx
    obtain ⟨hys, hyr⟩ := hb' _ hy
    have hcenter := ho hvo
    by_cases hxy : x ≤ y
    · let d := (y-x)/2
      have hdodd : d%2=1 := by dsimp [d]; omega
      have he : (x+y)/2 = x + d := by dsimp [d]; omega
      have hlast : y=x+2*d := by dsimp [d]; omega
      exact hf x d hdodd hxs (he ▸ hcenter) (hlast ▸ hys)
    · let d := (x-y)/2
      have hdodd : d%2=1 := by dsimp [d]; omega
      have he : (x+y)/2 = y + d := by dsimp [d]; omega
      have hlast : x=y+2*d := by dsimp [d]; omega
      exact hf y d hdodd hys (he ▸ hcenter) (hlast ▸ hxs)
  have haall : mids ∪ opp ⊆ avail := by
    apply union_subset _ hoa
    intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    exact hmid x hx y hy
  have hcap := card_le_card haall
  rw [card_union_of_disjoint hdis, hmcard] at hcap
  have hsum := cauchy_davenport_add_of_linearOrder_isCancelAdd ha hb
  omega

/-- In an interval with 4m+3 sites the number of occupied sites is at most 2m+2. -/
theorem interval_four_add_three {s : Finset ℕ} (m : ℕ) (hs : s ⊆ range (4*m+3))
    (hf : Free s) : s.card ≤ 2*m+2 := by
  classical
  let C (r : ℕ) := s.filter (fun x => x%4=r)
  let E := C 0 ∪ C 2
  let O := C 1 ∪ C 3
  have key {r x : ℕ} (h : x ∈ C r) : x ∈ s ∧ x%4=r := mem_filter.mp h
  have bound {x : ℕ} (h : x ∈ s) : x < 4*m+3 := mem_range.mp (hs h)
  have dis {r t : ℕ} (h : r ≠ t) : Disjoint (C r) (C t) :=
    disjoint_left.mpr (fun _ hx hy => h ((key hx).2.symm.trans (key hy).2))
  have ep {x : ℕ} (hx : x ∈ E) : x∈s ∧ x%2=0 := by
    rcases mem_union.mp hx with h|h <;> obtain ⟨hx,hr⟩ := key h <;> exact ⟨hx,by omega⟩
  have op {x : ℕ} (hx : x ∈ O) : x∈s ∧ x%2=1 := by
    rcases mem_union.mp hx with h|h <;> obtain ⟨hx,hr⟩ := key h <;> exact ⟨hx,by omega⟩
  have dEO : Disjoint E O := disjoint_left.mpr (fun _ he ho => by
    have h := (ep he).2; have hh := (op ho).2; omega)
  have parts : E ∪ O = s := by
    ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with h|h
      · exact (ep h).1
      · exact (op h).1
    · intro hx
      simp only [E, O, C, mem_union, mem_filter, hx, true_and]
      omega
  have htotal : s.card = E.card+O.card := by rw [← card_union_of_disjoint dEO, parts]
  have hE : E.card = (C 0).card + (C 2).card := card_union_of_disjoint (dis (by decide))
  have hO : O.card = (C 1).card + (C 3).card := card_union_of_disjoint (dis (by decide))
  have rbound (r : ℕ) : (C r).card ≤ m+1 := by
    have hsub : C r ⊆ slots (m+1) 4 r := by
      intro x hx
      obtain ⟨hxs,hxr⟩ := key hx
      have hh := bound hxs
      exact mem_image.mpr ⟨x/4,mem_range.mpr (by omega),by omega⟩
    simpa only [slots_card _ _ _ (by decide : 0<4)] using card_le_card hsub
  by_cases e0 : (C 0).Nonempty ∧ (C 2).Nonempty
  · let avail := slots (2*m+1) 2 1
    have os : O ⊆ avail := by
      intro x hx
      obtain ⟨hy,hpar⟩ := op hx
      have hh := bound hy
      exact mem_image.mpr ⟨x/2,mem_range.mpr (by omega),by omega⟩
    have hl : ∀ x ∈ C 0, ∀ y ∈ C 2, (x+y)/2 ∈ avail := by
      intro x hx y hy
      obtain ⟨hxs,hxr⟩ := key hx
      obtain ⟨hys,hyr⟩ := key hy
      have hx' := bound hxs
      have hy' := bound hys
      exact mem_image.mpr ⟨(x+y)/4,mem_range.mpr (by omega),by omega⟩
    have hh := pair_bound hf e0.1 e0.2 (fun _ hx => key hx) (fun _ hx => key hx)
      (r := 0) (t := 2) (by decide) (fun _ hx => (op hx).1) os hl
    rw [show avail.card = 2*m+1 from slots_card _ _ _ (by decide)] at hh
    omega
  by_cases o1 : (C 1).Nonempty ∧ (C 3).Nonempty
  · let allEven := slots (2*m+2) 2 0
    have evenMem {x : ℕ} (hx : x < 4*m+3) (hp : x%2=0) : x ∈ allEven :=
      mem_image.mpr ⟨x/2,mem_range.mpr (by omega),by omega⟩
    have miss : 0 ∉ E ∨ 4*m+2 ∉ E := by
      by_contra! h
      have hzero : 0 ∈ C 0 := mem_filter.mpr ⟨(ep h.1).1,by decide⟩
      have hhigh : 4*m+2 ∈ C 2 := mem_filter.mpr ⟨(ep h.2).1,by omega⟩
      exact e0 ⟨⟨0,hzero⟩,⟨_,hhigh⟩⟩
    obtain ⟨z,hz, hzmiss⟩ : ∃ z, (z=0 ∨ z=4*m+2) ∧ z ∉ E := by
      rcases miss with h|h
      · exact ⟨0,Or.inl rfl,h⟩
      · exact ⟨_,Or.inr rfl,h⟩
    let avail := allEven.erase z
    have es : E ⊆ avail := by
      intro x hx
      exact mem_erase.mpr ⟨fun h => hzmiss (h ▸ hx),evenMem (bound (ep hx).1) (ep hx).2⟩
    have hl : ∀ x ∈ C 1, ∀ y ∈ C 3, (x+y)/2 ∈ avail := by
      intro x hx y hy
      obtain ⟨hxs,hxr⟩ := key hx
      obtain ⟨hys,hyr⟩ := key hy
      have hx' := bound hxs
      have hy' := bound hys
      exact mem_erase.mpr ⟨by rcases hz with h|h <;> omega,evenMem (by omega) (by omega)⟩
    have hh := pair_bound hf o1.1 o1.2 (fun _ hx => key hx) (fun _ hx => key hx)
      (r := 1) (t := 3) (by decide) (fun _ hx => (ep hx).1) es hl
    have hz' : z ∈ allEven := evenMem (by rcases hz with h|h <;> omega) (by rcases hz with h|h <;> omega)
    have hc : avail.card + 1 = 2*m+2 := by
      rw [show avail.card + 1 = allEven.card from card_erase_add_one hz',slots_card _ _ _ (by decide)]
    omega
  have small {r t : ℕ} (h : ¬((C r).Nonempty ∧ (C t).Nonempty)) :
      (C r).card + (C t).card ≤ m+1 := by
    by_cases hr : (C r).Nonempty
    · have ht := not_nonempty_iff_eq_empty.mp (fun ht => h ⟨hr,ht⟩)
      simpa [ht] using rbound r
    · have h0 := not_nonempty_iff_eq_empty.mp hr
      simpa [h0] using rbound t
  have he' := small e0
  have ho' := small o1
  omega

/-- A cardinality with both a matching upper bound and a realizing witness. -/
def Exact (n v : ℕ) : Prop :=
  (∀ s : Finset ℕ, s ⊆ range n → Free s → s.card ≤ v) ∧
    ∃ s : Finset ℕ, s ⊆ range n ∧ Free s ∧ s.card = v

private theorem make_even {l : ℕ} (hl : 0 < l) :
    ∃ s : Finset ℕ, s ⊆ range (2*l) ∧ Free s ∧ s.card = l+1 := by
  let odds := slots l 2 1
  let s := insert 0 odds
  have ho {x : ℕ} (h : x ∈ odds) : x%2=1 ∧ x<2*l := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have hi' := mem_range.mp hi
    omega
  have hsite {x : ℕ} (h : x ∈ s) : x=0 ∨ x%2=1 :=
    (mem_insert.mp h).imp_right (fun hx => (ho hx).1)
  refine ⟨s, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact mem_range.mpr (by omega)
    · exact mem_range.mpr (ho h).2
  · intro a d hd h₀ h₁ h₂
    have h0 := hsite h₀
    have h1 := hsite h₁
    have h2 := hsite h₂
    omega
  · have hz : 0 ∉ odds := by intro h; have := (ho h).1; omega
    rw [show s.card = odds.card+1 from card_insert_of_notMem hz,slots_card _ _ _ (by decide)]

private theorem upper_extend {s : Finset ℕ} {n v : ℕ}
    (h : ∀ t : Finset ℕ, t ⊆ range n → Free t → t.card ≤ v)
    (hs : s ⊆ range (n+1)) (hf : Free s) : s.card ≤ v+1 := by
  have hsub : s.erase n ⊆ range n := by
    intro x hx
    obtain ⟨hne,hxs⟩ := mem_erase.mp hx
    have := mem_range.mp (hs hxs)
    exact mem_range.mpr (by omega)
  have hfree : Free (s.erase n) := by
    intro a d hd h0 h1 h2
    exact hf a d hd (mem_erase.mp h0).2 (mem_erase.mp h1).2 (mem_erase.mp h2).2
  have hh := h _ hsub hfree
  by_cases hn : n ∈ s
  · have hc := card_erase_add_one hn
    omega
  · rw [erase_eq_of_notMem hn] at hh
    omega

/-- Every positive interval of length divisible by four. -/
theorem exact_four_mul (m : ℕ) (hm : 0 < m) : Exact (4*m) (2*m+1) := by
  constructor
  · intro s hs hf
    have hlen : 4 * (m-1) + 3 + 1 = 4*m := by omega
    have hh := upper_extend (n := 4*(m-1)+3) (v:=2*(m-1)+2) (fun _ => interval_four_add_three (m-1)) (hlen.symm ▸ hs) hf
    omega
  · have h := make_even (l := 2*m) (by omega)
    rwa [show 2*(2*m) = 4*m by omega] at h

/-- Both endpoints can be retained in addition to the odd-indexed sites. -/
theorem exact_four_add_one (m : ℕ) (hm : 0 < m) : Exact (4*m+1) (2*m+2) := by
  constructor
  · intro s hs hf
    exact interval_four_add_three m (hs.trans (range_mono (by omega))) hf
  · let odds := slots (2*m) 2 1
    let ends := insert (4*m) (insert 0 odds)
    have ho {x : ℕ} (h : x ∈ odds) : x%2=1 ∧ x < 4*m := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have := mem_range.mp hi
      omega
    have hsite {x : ℕ} (hx : x∈ends) : (x=0 ∨ x=4*m ∨ x%2=1) ∧ x≤4*m := by
      rcases mem_insert.mp hx with rfl|h
      · omega
      rcases mem_insert.mp h with rfl|h
      · omega
      obtain ⟨hp,hl⟩ := ho h
      omega
    refine ⟨ends,fun x hx => mem_range.mpr (by have := (hsite hx).2; omega), ?_, ?_⟩
    · intro a d hd h₀ h₁ h₂
      have h0 := hsite h₀
      have h1 := hsite h₁
      have h2 := hsite h₂
      omega
    · have hz : 0 ∉ odds := by intro h; have := (ho h).1; omega
      have hlast : 4*m ∉ insert 0 odds := by
        intro h
        rcases mem_insert.mp h with h|h
        · omega
        · have := (ho h).2; omega
      rw [show ends.card = (insert 0 odds).card+1 from card_insert_of_notMem hlast,
          card_insert_of_notMem hz,slots_card _ _ _ (by decide)]

theorem exact_four_add_two (m : ℕ) : Exact (4*m+2) (2*m+2) := by
  constructor
  · intro s hs hf
    exact interval_four_add_three m (hs.trans (range_mono (by omega))) hf
  · have h := make_even (l := 2*m+1) (by omega)
    rwa [show 2*(2*m+1) = 4*m+2 by omega] at h

theorem exact_four_add_three (m : ℕ) : Exact (4*m+3) (2*m+2) := by
  refine ⟨fun s => interval_four_add_three m, ?_⟩
  obtain ⟨s,hs,hf,hc⟩ := (exact_four_add_two m).2
  exact ⟨s,hs.trans (range_mono (by omega)),hf,hc⟩

theorem exact_zero : Exact 0 0 := by
  constructor
  · intro s hs _
    simpa using card_le_card hs
  · exact ⟨∅,by simp,by simp [Free],by simp⟩

theorem exact_one : Exact 1 1 := by
  constructor
  · intro s hs _
    simpa using card_le_card hs
  · refine ⟨{0},by simp,?_,by simp⟩
    intro a d hd h0 h1 _
    simp only [mem_singleton] at h0 h1
    omega

end Erdos142OddMasks
