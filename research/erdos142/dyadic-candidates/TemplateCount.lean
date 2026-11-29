import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Enumeration of prime-square extremal hole templates. -/

namespace Erdos142TemplateCount

open Finset
variable {p : ℕ} [Fact p.Prime]
abbrev F (p : ℕ) := ZMod p
abbrev Pt (p : ℕ) := F p × F p

/-- One full column and the graph of an arbitrary function on the remaining columns. -/
def IsTemplate (B : Finset (Pt p)) : Prop :=
  ∃ (t : F p) (f : F p → F p), ∀ x y : F p, (x,y) ∈ B ↔ x = t ∨ y = f x

noncomputable def family (p : ℕ) [Fact p.Prime] : Finset (Finset (Pt p)) := by
  classical
  exact univ.filter IsTemplate

theorem mem_family (B : Finset (Pt p)) : B ∈ family p ↔ IsTemplate B := by
  classical
  simp [family]

/-- The value at zero gives the full column. All nonzero arguments label singleton columns. -/
noncomputable def encode (h : F p → F p) : Finset (Pt p) := by
  classical
  exact univ.filter (fun b => b.1 = h 0 ∨ b.2 = h (b.1 - h 0))

lemma mem_encode (h : F p → F p) (x y : F p) :
    (x,y) ∈ encode h ↔ x = h 0 ∨ y = h (x-h 0) := by
  classical
  simp [encode]

lemma full_column (h : F p → F p) (t : F p) :
    (∀ y, (t,y) ∈ encode h) ↔ t = h 0 := by
  constructor
  · intro all
    by_contra ne
    have hz := ((mem_encode h t 0).mp (all 0)).resolve_left ne
    have ho := ((mem_encode h t 1).mp (all 1)).resolve_left ne
    exact zero_ne_one (hz.trans ho.symm)
  · intro eq y
    exact (mem_encode ..).mpr (Or.inl eq)

lemma encode_injective : Function.Injective (encode (p:=p)) := by
  intro h k sets
  have h0 : h 0 = k 0 := (full_column k (h 0)).mp (by
    rw [←sets]
    exact (full_column h (h 0)).mpr rfl)
  funext z
  by_cases hz : z = 0
  · simpa [hz] using h0
  · have hx : z+h 0 ≠ h 0 := by simpa using hz
    have hm : (z+h 0,h z) ∈ encode h := (mem_encode ..).mpr (Or.inr (by simp))
    rw [sets] at hm
    have he := ((mem_encode ..).mp hm).resolve_left (by rwa [←h0])
    simpa only [←h0,add_sub_cancel_right] using he

lemma image_iff (B : Finset (Pt p)) : (∃ h : F p → F p, encode h = B) ↔ IsTemplate B := by
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨h 0,fun x => h (x-h 0),mem_encode h⟩
  · rintro ⟨t,f,hB⟩
    let h (z:F p) := if z=0 then t else f (z+t)
    have h0 : h 0=t := by simp [h]
    refine ⟨h,?_⟩
    ext ⟨x,y⟩
    rw [mem_encode,hB,h0]
    by_cases hx:x=t
    · simp [hx]
    · have hz := sub_ne_zero.mpr hx
      simp [h,hx,hz]

/-- There are exactly p^p different sets of holes of the classified form. -/
theorem family_card (p : ℕ) [Fact p.Prime] : (family p).card = p^p := by
  classical
  have e : family p = univ.image (encode (p:=p)) := by
    ext B
    rw [mem_family,mem_image]
    simpa using (image_iff B).symm
  rw [e,card_image_of_injective _ encode_injective,card_univ]
  simp [F,ZMod.card]

end Erdos142TemplateCount

#print axioms Erdos142TemplateCount.family_card
