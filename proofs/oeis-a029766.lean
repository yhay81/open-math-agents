import OMAStatements.S_oeis_a029766
import Mathlib

open OMA.S_oeis_a029766 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a029766.main) := by
  intro h
  have h3 := h 3 (by decide)
  have hval : Nat.factorial 3 * a040039 (3 - 1) = 12 := by
    have hb0 : binaryPartitions 0 = 1 := by rw [binaryPartitions]; simp
    have hb1 : binaryPartitions 1 = 1 := by rw [binaryPartitions]; simp
    have hb2 : binaryPartitions 2 = 2 := by rw [binaryPartitions]; simp [hb1]
    simp [a040039, hb2]
    decide
  rw [hval] at h3
  have hcard_le : Nat.card (UnaryBinary 3) ≤ 9 := by
    classical
    let all : Finset (Sym2 (Fin 3)) := Finset.univ.filter (fun e => ¬ e.IsDiag)
    have hall : all.card = 3 := by decide
    let S : Finset (Finset (Sym2 (Fin 3)) × Fin 3) := (all.powersetCard 2) ×ˢ Finset.univ
    have hS : S.card = 9 := by
      rw [Finset.card_product, Finset.card_powersetCard, hall, Finset.card_univ, Fintype.card_fin]
      decide
    let f : UnaryBinary 3 → {p // p ∈ S} := fun ⟨⟨G, r⟩, htree, _⟩ =>
      ⟨(G.edgeFinset, r), by
        refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.mem_univ r⟩
        · intro e he
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he)⟩
        · have := htree.card_edgeFinset
          simp at this
          exact this⟩
    have hfinj : Function.Injective f := by
      rintro ⟨⟨G₁, r₁⟩, _, _⟩ ⟨⟨G₂, r₂⟩, _, _⟩ heq
      have hpair := congr_arg Subtype.val heq
      have hE : G₁.edgeFinset = G₂.edgeFinset := congr_arg Prod.fst hpair
      have hr : r₁ = r₂ := congr_arg Prod.snd hpair
      have hG : G₁ = G₂ := by
        ext u v
        have hmem := Finset.ext_iff.mp hE s(u, v)
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet] at hmem
        exact hmem
      subst hG; subst hr; rfl
    have hle := Nat.card_le_card_of_injective f hfinj
    have hScard : Nat.card {p // p ∈ S} = 9 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, hS]
    omega
  omega
