import OMAStatements.S_mo_485648

/-!
# Proof of chain-antichain intersection and weak Dilworth bound

If `x, y ∈ C ∩ A` with `x ≠ y`, then `C` being a chain makes `x` and `y` comparable,
contradicting `A` being an antichain. If `P` is covered by `k` chains `C : Fin k → Set P`,
choosing for each `a ∈ A` an index `i : Fin k` with `a ∈ C i` gives an injective map from `A`
into `Finset.univ : Finset (Fin k)`, whence `A.card ≤ k`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_485648.main := by
  have hsub : ∀ (P : Type) [PartialOrder P] (C A : Set P),
      IsChain (· ≤ ·) C → IsAntichain (· ≤ ·) A → (C ∩ A).Subsingleton := by
    intro P _ C A hC hA x hx y hy
    by_contra hne
    rcases hC hx.1 hy.1 hne with hle | hle
    · exact hA hx.2 hy.2 hne hle
    · exact hA hy.2 hx.2 (Ne.symm hne) hle
  refine ⟨hsub, ?_⟩
  intro P _ k C hC hcov A hA
  let f : P → Fin k := fun x => Classical.choose (hcov x)
  have hf_mem : ∀ x : P, x ∈ C (f x) := fun x => Classical.choose_spec (hcov x)
  have hle : A.card ≤ (Finset.range k).card := by
    refine Finset.card_le_card_of_injOn (fun x => (f x).val)
      (fun x _ => Finset.mem_range.mpr (f x).isLt) ?_
    intro x hx y hy hfxy
    have hf_eq : f x = f y := Fin.ext hfxy
    have hxC : x ∈ C (f x) := hf_mem x
    have hyC : y ∈ C (f x) := by rw [hf_eq]; exact hf_mem y
    exact hsub P (C (f x)) (A : Set P) (hC (f x)) hA ⟨hxC, hx⟩ ⟨hyC, hy⟩
  simpa using hle
