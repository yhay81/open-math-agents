import OMAStatements.S_mo_485341

namespace OMA_Helpers

lemma isClosed_injective {X : Type} [TopologicalSpace X] [DiscreteTopology X] :
    IsClosed {f : X → X | Function.Injective f} := by
  rw [← isOpen_compl_iff]
  have hEq : {f : X → X | Function.Injective f}ᶜ =
      ⋃ (a : X) (b : X) (_ : a ≠ b), {f : X → X | f a = f b} := by
    ext f
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Function.Injective, not_forall,
      Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨a, b, hab, hne⟩
      exact ⟨a, b, hne, hab⟩
    · rintro ⟨a, b, hne, hab⟩
      exact ⟨a, b, hab, hne⟩
  rw [hEq]
  refine isOpen_iUnion fun a => isOpen_iUnion fun b => isOpen_iUnion fun _ => ?_
  have hcont : Continuous (fun f : X → X => (f a, f b)) :=
    (continuous_apply a).prodMk (continuous_apply b)
  exact isOpen_discrete {p : X × X | p.1 = p.2} |>.preimage hcont

end OMA_Helpers

open OMA_Helpers in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485341.main) := by
  rintro ⟨X, _, _, hnt, hdense⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  have hsub : {f : X → X | Function.Bijective f} ⊆ {f : X → X | Function.Injective f} :=
    fun _ hf => hf.1
  have hcl : closure {f : X → X | Function.Bijective f} ⊆
      {f : X → X | Function.Injective f} :=
    closure_minimal hsub isClosed_injective
  have hconst_mem : (fun _ : X => a) ∈ closure {f : X → X | Function.Bijective f} :=
    hdense (fun _ : X => a)
  have hconst_inj : Function.Injective (fun _ : X => a) := hcl hconst_mem
  exact hab (hconst_inj rfl)
