import CyclicRigidity
import TemplateCount

/-! Enumeration of maximum progression-free subsets of the original cyclic group. -/

namespace Erdos142PrimeSquareExtremalCount
open Finset Erdos142FiberCRT Erdos142CyclicPrimeSquare Erdos142PlaneBlocking
open Erdos142CyclicColumnTranslation

variable {p : ℕ} [Fact p.Prime]

noncomputable def extremizers (p : ℕ) [Fact p.Prime] : Finset (Finset (ZMod (p^2))) := by
  classical
  exact univ.filter (fun A => free p A ∧ A.card=(p-1)^2)

theorem mem_extremizers (A : Finset (C p)) :
    A ∈ extremizers p ↔ free p A ∧ A.card=(p-1)^2 := by
  classical
  simp [extremizers]

lemma holes_iff (A : Finset (C p)) :
    A ∈ extremizers p ↔ holes A ∈ Erdos142TemplateCount.family p := by
  rw [mem_extremizers,Erdos142CyclicRigidity.classify,Erdos142TemplateCount.mem_family]
  constructor
  · rintro ⟨t,f,h⟩
    exact ⟨t,f,fun x y => (mem_holes A x y).trans (h x y)⟩
  · rintro ⟨t,f,h⟩
    exact ⟨t,f,fun x y => (mem_holes A x y).symm.trans (h x y)⟩

theorem holes_bijective : Function.Bijective (holes (p:=p)) := by
  classical
  constructor
  · intro A B he
    exact compl_injective (map_injective _ he)
  · intro B
    refine ⟨(B.map (digits (p:=p)).toEmbedding)ᶜ,?_⟩
    simp [holes,map_map]

/-- The number of maximum p-term-AP-free subsets of the cyclic group of order p² is p^p. -/
theorem count (p : ℕ) [Fact p.Prime] : (extremizers p).card = p^p := by
  classical
  have e : (extremizers p).image holes = Erdos142TemplateCount.family p := by
    ext B
    constructor
    · intro hb
      obtain ⟨A,ha,rfl⟩ := mem_image.mp hb
      exact (holes_iff A).mp ha
    · intro hb
      obtain ⟨A,rfl⟩ := holes_bijective.2 B
      exact mem_image.mpr ⟨A,(holes_iff A).mpr hb,rfl⟩
  calc (extremizers p).card = ((extremizers p).image holes).card :=
        (card_image_of_injective _ holes_bijective.1).symm
       _ = p^p := e ▸ Erdos142TemplateCount.family_card p

/-- Equivalently, maximal *cardinality* can be specified without putting its known value into
the predicate. -/
theorem intrinsically_maximum (A : Finset (C p)) :
    A ∈ extremizers p ↔ free p A ∧ ∀ B : Finset (C p), free p B → B.card≤A.card := by
  rw [mem_extremizers]
  constructor
  · rintro ⟨ha,hc⟩
    exact ⟨ha,fun B hb => hc ▸ Erdos142CyclicPrimeSquare.upper hb⟩
  · rintro ⟨ha,hmax⟩
    obtain ⟨B,hb,hs⟩ := (Erdos142CyclicPrimeSquare.exact_size p).1
    exact ⟨ha,le_antisymm (Erdos142CyclicPrimeSquare.upper ha) (hs ▸ hmax B hb)⟩

open scoped Classical in
/-- Direct intrinsic counting statement, with no presumed maximum size in the filter. -/
theorem count_maximum (p : ℕ) [Fact p.Prime] :
    ((univ : Finset (Finset (ZMod (p^2)))).filter
      (fun A => free p A ∧ ∀ B : Finset (ZMod (p^2)), free p B → B.card≤A.card)).card = p^p := by
  have eq : (univ.filter (fun A : Finset (ZMod (p^2)) =>
      free p A ∧ ∀ B : Finset (ZMod (p^2)), free p B → B.card≤A.card)) = extremizers p := by
    ext A
    rw [intrinsically_maximum]
    simp
  rw [eq,count]

end Erdos142PrimeSquareExtremalCount
#print axioms Erdos142PrimeSquareExtremalCount.count
#print axioms Erdos142PrimeSquareExtremalCount.intrinsically_maximum
#print axioms Erdos142PrimeSquareExtremalCount.count_maximum
