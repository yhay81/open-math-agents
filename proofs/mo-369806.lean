import OMAStatements.S_mo_369806
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Algebra.MulAction

theorem OMA.solution : type_of% @OMA.S_mo_369806.main := by
  intro G X _ _ _ _ _ _
  have hproper : IsProperMap (fun p : G × X => (p.1 • p.2, p.2)) := by
    let e : G × X → G × (X × X) := fun p => (p.1, p.1 • p.2, p.2)
    have he_cont : Continuous e :=
      continuous_fst.prodMk ((continuous_fst.smul continuous_snd).prodMk continuous_snd)
    let r : G × (X × X) → G × X := fun q => (q.1, q.2.2)
    have hr_cont : Continuous r :=
      continuous_fst.prodMk (continuous_snd.comp continuous_snd)
    have hre : Function.LeftInverse r e := fun _ => rfl
    have he_emb : Topology.IsEmbedding e := hre.isEmbedding hr_cont he_cont
    have he_range : Set.range e = {q : G × (X × X) | q.1 • q.2.2 = q.2.1} := by
      ext ⟨g, y, x⟩
      simp only [Set.mem_range, Set.mem_ofPred_eq, e]
      constructor
      · rintro ⟨⟨g', x'⟩, h⟩
        simp only [Prod.mk.injEq] at h
        rw [← h.1, ← h.2.2, h.2.1]
      · intro h
        exact ⟨(g, x), by simp [h]⟩
    have he_closed : IsClosed (Set.range e) := by
      rw [he_range]
      exact isClosed_eq (continuous_fst.smul (continuous_snd.comp continuous_snd))
        (continuous_fst.comp continuous_snd)
    have he_cemb : Topology.IsClosedEmbedding e := ⟨he_emb, he_closed⟩
    have hcomp : (fun p : G × X => (p.1 • p.2, p.2)) = Prod.snd ∘ e := rfl
    rw [hcomp]
    exact (isProperMap_snd_of_compactSpace (X := G) (Y := X × X)).comp he_cemb.isProperMap
  exact ⟨hproper, fun K hK => hproper.isCompact_preimage hK⟩
