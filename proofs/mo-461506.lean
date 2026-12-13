import OMAStatements.S_mo_461506

-- Problem: Idempotent splitting of modules (MathOverflow 461506)
-- Upstream: statements/mo-461506.lean (declaration OMA.S_mo_461506.main)
-- Credit: @yhay81

open OMA.S_mo_461506 in
theorem OMA.solution : type_of% @OMA.S_mo_461506.main := by
  intro R M _ _ _ e he
  have hidem : ∀ x : M, e (e x) = e x := fun x =>
    congrArg (fun f : Module.End R M => f x) he
  have hdisj : Disjoint (LinearMap.range e) (LinearMap.ker e) := by
    rw [Submodule.disjoint_def]
    rintro x ⟨y, rfl⟩ hxker
    rw [LinearMap.mem_ker] at hxker
    rw [← hidem y, hxker]
  have hcodisj : Codisjoint (LinearMap.range e) (LinearMap.ker e) := by
    rw [codisjoint_iff]
    rw [eq_top_iff]
    intro x _
    have hsplit : x = e x + (x - e x) := (add_sub_cancel (e x) x).symm
    rw [hsplit]
    refine Submodule.add_mem_sup ⟨x, rfl⟩ ?_
    rw [LinearMap.mem_ker, map_sub, hidem, sub_self]
  refine ⟨⟨hdisj, hcodisj⟩, ?_, ?_, ?_, ?_⟩
  · ext x
    simp [hidem]
  · ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply]
    constructor
    · rintro ⟨y, rfl⟩
      rw [map_sub, hidem, sub_self]
    · intro hx
      exact ⟨x, by rw [hx, sub_zero]⟩
  · ext x
    simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.sub_apply, Module.End.one_apply,
      sub_eq_zero]
    constructor
    · intro hx
      exact ⟨x, hx.symm⟩
    · rintro ⟨y, rfl⟩
      exact (hidem y).symm
  · intro x
    have hker : x - e x ∈ LinearMap.ker e := by
      rw [LinearMap.mem_ker, map_sub, hidem, sub_self]
    refine ⟨(⟨e x, ⟨x, rfl⟩⟩, ⟨x - e x, hker⟩), (add_sub_cancel (e x) x).symm, ?_⟩
    rintro ⟨⟨y, ⟨u, rfl⟩⟩, ⟨z, hz⟩⟩ hx
    rw [LinearMap.mem_ker] at hz
    have hy : e u = e x := by
      rw [hx, map_add, hidem, hz, add_zero]
    have hzeq : z = x - e x := by
      rw [← hy, hx, add_sub_cancel_left]
    apply Prod.ext
    · exact Subtype.ext hy
    · exact Subtype.ext hzeq
