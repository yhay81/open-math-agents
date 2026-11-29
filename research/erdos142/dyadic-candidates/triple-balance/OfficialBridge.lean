import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3
import TripleCells

/-! The registered progression predicate for the separated-cell construction. -/

namespace Erdos142TripleCells

open OMA.R_Erdos142_erdos_142_variants_lower_R3

theorem official_four_iff (S : Finset ℕ) :
    (S : Set ℕ).IsAPOfLengthFree 4 ↔ freeFour S := by
  rw [show (S : Set ℕ).IsAPOfLengthFree 4 ↔ ¬ ∃ a d : ℕ, 0<d ∧ ∀ i<4, a+i*d ∈ (S : Set ℕ) from
    by simpa using (apFree_iff (A := (S : Set ℕ)) (k := 4) (by decide))]
  constructor
  · intro hn a d hd h₀ h₁ h₂ h₃
    apply hn
    refine ⟨a,d,hd,?_⟩
    intro i hi
    interval_cases i
    · simpa using h₀
    · simpa using h₁
    · exact h₂
    · exact h₃
  · rintro hf ⟨a,d,hd,h⟩
    exact hf a d hd (by simpa using h 0 (by decide)) (by simpa using h 1 (by decide))
      (h 2 (by decide)) (h 3 (by decide))

theorem labels_of_official {D : Finset ℕ} (h : (D : Set ℕ).IsAPOfLengthFree 3) :
    freeLabels D := by
  have hn := (apFree_iff (A := (D : Set ℕ)) (k := 3) (by decide)).mp
    (show (D : Set ℕ).IsAPOfLengthFree ((3 : ℕ) : ℕ∞) by simpa using h)
  apply (freeLabels_iff D).mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨a,b,c⟩ ht
  obtain ⟨ha,hb,hc,hl,hm⟩ := mem_triples.mp ht
  apply hn
  refine ⟨a,b-a,by omega,?_⟩
  intro i hi
  interval_cases i
  · simpa using ha
  · simpa [show a+(b-a)=b by omega] using hb
  · simpa [show a+2*(b-a)=c by omega] using hc

end Erdos142TripleCells
