import TripleCells

namespace Erdos142TripleCells

open Finset

/-- Definitionally the same start-and-step set as in the three-copy estimates. -/
def intervalPairs (N : ℕ) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 N ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => p.1+2*p.2≤N)).filter
    (fun p => p.1∈S ∧ p.1+p.2∈S ∧ p.1+2*p.2∈S)

theorem intervalPairs_count {N : ℕ} {S : Finset ℕ} (sub : S ⊆ Icc 1 N) :
    (intervalPairs N S).card = (triples S).card := by
  classical
  let F := fun p : ℕ × ℕ => (p.1,p.1+p.2,p.1+2*p.2)
  have inj : Function.Injective F := by
    rintro ⟨a,d⟩ ⟨b,e⟩ h
    change (a,a+d,a+2*d)=(b,b+e,b+2*e) at h
    simp only [Prod.mk.injEq] at h
    have h₀ : a=b := h.1
    have h₁ : d=e := by omega
    simp [h₀,h₁]
  have img : (intervalPairs N S).image F = triples S := by
    ext ⟨a,b,c⟩
    constructor
    · intro h
      obtain ⟨⟨x,d⟩,mem,hf⟩ := Finset.mem_image.mp h
      change (x,x+d,x+2*d)=(a,b,c) at hf
      cases hf
      obtain ⟨h₀,h₁⟩ := Finset.mem_filter.mp mem
      have hd := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₀).1).2).1
      exact mem_triples.mpr ⟨h₁.1,h₁.2.1,h₁.2.2,by omega,by omega⟩
    · intro h
      obtain ⟨ha,hb,hc,hl,hm⟩ := mem_triples.mp h
      have ha' := Finset.mem_Icc.mp (sub ha)
      have hc' := Finset.mem_Icc.mp (sub hc)
      have h₁ : a+(b-a)=b := by omega
      have h₂ : a+2*(b-a)=c := by omega
      refine Finset.mem_image.mpr ⟨(a,b-a),Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_,?_⟩,?_⟩,?_⟩
      · exact Finset.mem_product.mpr ⟨sub ha,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
      · change a+2*(b-a)≤N
        omega
      · simpa [h₁,h₂] using (show a∈S ∧ b∈S ∧ c∈S from ⟨ha,hb,hc⟩)
      · simp [F,h₁,h₂]
  rw [← img,Finset.card_image_of_injective _ inj]

end Erdos142TripleCells
