import OMAStatements.S_mo_324409
import Mathlib.GroupTheory.Perm.Fin

private lemma stab_decompose_fst (τ : MulAction.stabilizer (alternatingGroup (Fin 6)) (0 : Fin 6)) :
    (Equiv.Perm.decomposeFin τ.1.1).1 = 0 := by
  have h : τ.1.1 0 = 0 := MulAction.mem_stabilizer_iff.mp τ.2
  simpa [Equiv.Perm.decomposeFin] using h

private lemma stab_decompose_eq (τ : MulAction.stabilizer (alternatingGroup (Fin 6)) (0 : Fin 6)) :
    Equiv.Perm.decomposeFin.symm (0, (Equiv.Perm.decomposeFin τ.1.1).2) = τ.1.1 := by
  calc Equiv.Perm.decomposeFin.symm (0, (Equiv.Perm.decomposeFin τ.1.1).2)
      = Equiv.Perm.decomposeFin.symm (Equiv.Perm.decomposeFin τ.1.1) :=
          congrArg Equiv.Perm.decomposeFin.symm (Prod.ext (stab_decompose_fst τ).symm rfl)
    _ = τ.1.1 := Equiv.Perm.decomposeFin.symm_apply_apply τ.1.1

private def embFin5 : alternatingGroup (Fin 5) →
    MulAction.stabilizer (alternatingGroup (Fin 6)) (0 : Fin 6) := fun σ =>
  ⟨⟨Equiv.Perm.decomposeFin.symm (0, σ.1), by
      rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.decomposeFin.symm_sign]
      simpa using Equiv.Perm.mem_alternatingGroup.mp σ.2⟩,
    by
      change Equiv.Perm.decomposeFin.symm (0, σ.1) 0 = 0
      exact Equiv.Perm.decomposeFin_symm_apply_zero 0 σ.1⟩

private def projFin5 :
    MulAction.stabilizer (alternatingGroup (Fin 6)) (0 : Fin 6) →
    alternatingGroup (Fin 5) := fun τ =>
  ⟨(Equiv.Perm.decomposeFin τ.1.1).2, by
    have hsign := Equiv.Perm.decomposeFin.symm_sign (0 : Fin 6) (Equiv.Perm.decomposeFin τ.1.1).2
    rw [stab_decompose_eq τ] at hsign
    rw [Equiv.Perm.mem_alternatingGroup]
    have hτ := Equiv.Perm.mem_alternatingGroup.mp τ.1.2
    simpa [hτ] using hsign.symm⟩

private lemma embFin5_mul (σ τ : alternatingGroup (Fin 5)) :
    embFin5 (σ * τ) = embFin5 σ * embFin5 τ := by
  apply Subtype.ext
  apply Subtype.ext
  ext x
  refine Fin.cases ?_ (fun i => ?_) x
  · simp [embFin5, Equiv.Perm.decomposeFin_symm_apply_zero]
  · simp [embFin5, Equiv.Perm.decomposeFin_symm_apply_succ]

private lemma swap_mul_swap_mem {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    Equiv.swap a b * Equiv.swap c d ∈ alternatingGroup (Fin n) := by
  rw [Equiv.Perm.mem_alternatingGroup, map_mul,
    Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hcd]
  decide

theorem OMA.solution : type_of% @OMA.S_mo_324409.main := by
  refine ⟨alternatingGroup.isSimpleGroup (by simp), ?_,
    alternatingGroup.isSimpleGroup (by simp), ?_, ?_⟩
  · refine ⟨⟨Equiv.swap (0 : Fin 6) 1 * Equiv.swap 1 2, swap_mul_swap_mem (by decide) (by decide)⟩,
      ⟨Equiv.swap (0 : Fin 6) 1 * Equiv.swap 1 3, swap_mul_swap_mem (by decide) (by decide)⟩, ?_⟩
    intro h
    have h0 := congrFun (congrArg (fun g : alternatingGroup (Fin 6) => (g.1 : Fin 6 → Fin 6)) h) 0
    revert h0; decide
  · refine ⟨⟨Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2, swap_mul_swap_mem (by decide) (by decide)⟩,
      ⟨Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 3, swap_mul_swap_mem (by decide) (by decide)⟩, ?_⟩
    intro h
    have h0 := congrFun (congrArg (fun g : alternatingGroup (Fin 5) => (g.1 : Fin 5 → Fin 5)) h) 0
    revert h0; decide
  · refine ⟨(MulEquiv.mk (Equiv.mk embFin5 projFin5 ?_ ?_) embFin5_mul).symm⟩
    · intro σ
      apply Subtype.ext
      simp [embFin5, projFin5]
    · intro τ
      apply Subtype.ext
      apply Subtype.ext
      exact stab_decompose_eq τ
