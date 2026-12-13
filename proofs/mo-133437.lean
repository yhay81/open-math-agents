import OMAStatements.S_mo_133437

-- Problem: Product of two free ultrafilters on ℕ (MathOverflow 133437)
-- Upstream: statements/mo-133437.lean (OMA.S_mo_133437.main)
-- Credit: @yhay81

namespace OMA.P_mo_133437

private lemma finite_notMem {ω : Ultrafilter ℕ} (hfree : ∀ n : ℕ, ({n} : Set ℕ) ∉ ω)
    {s : Set ℕ} (hs : s.Finite) : s ∉ ω :=
  Set.Finite.induction_on s hs Ultrafilter.empty_notMem fun {a t} _ _ ih hmem => by
    rw [Set.insert_eq] at hmem
    rcases (Ultrafilter.union_mem_iff).mp hmem with ha | ht
    · exact hfree a ha
    · exact ih ht

end OMA.P_mo_133437

theorem OMA.solution : type_of% @OMA.S_mo_133437.main := by
  intro ω ω' hω hω'
  refine ⟨Ultrafilter.bind ω (fun k => ω'.map (fun n => (k, n))), ?_, ?_⟩
  · intro A
    rfl
  · intro F hF hmem
    have hset : {k : ℕ | {n : ℕ | (k, n) ∈ F} ∈ ω'} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have hslice : {n : ℕ | (k, n) ∈ F}.Finite :=
        hF.preimage (fun a _ b _ hab => (Prod.mk.inj hab).2)
      exact OMA.P_mo_133437.finite_notMem hω' hslice
    have hempty : (∅ : Set ℕ) ∈ ω := hset ▸ hmem
    exact Ultrafilter.empty_notMem hempty
