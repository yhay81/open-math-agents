import OMAStatements.S_mo_426736
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Connected.Basic

theorem OMA.solution : type_of% @OMA.S_mo_426736.main := by
  intro A _ _ f hf x y
  have hclopen : IsClopen (f ⁻¹' {f x}) :=
    ⟨(isClosed_discrete {f x}).preimage hf, (isOpen_discrete {f x}).preimage hf⟩
  have hne : (f ⁻¹' {f x}).Nonempty := ⟨x, rfl⟩
  have huniv : f ⁻¹' {f x} = Set.univ :=
    hclopen.eq_univ hne
  have hy : y ∈ f ⁻¹' {f x} := by rw [huniv]; trivial
  exact hy.symm
