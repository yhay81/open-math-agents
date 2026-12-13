import OMAStatements.S_mo_352170

namespace OMA_Helpers

open OMA.S_mo_352170

lemma cone_isAlexOpen {T : Type} [PartialOrder T] (s : T) : IsAlexOpen (cone s) :=
  fun _ hx _ hxy => le_trans hx hxy

lemma cone_nonempty {T : Type} [PartialOrder T] (s : T) : (cone s).Nonempty :=
  ⟨s, le_rfl⟩

lemma cone_subset_of_mem {T : Type} [PartialOrder T] {U : Set T} (hU : IsAlexOpen U)
    {s : T} (hs : s ∈ U) : cone s ⊆ U :=
  fun y hy => hU s hs y hy

lemma strictMono_of_step {T : Type} [PartialOrder T] (f : ℕ → T)
    (hstep : ∀ k : ℕ, f k < f (k + 1)) : StrictMono f :=
  strictMono_nat_of_lt_succ hstep

end OMA_Helpers

open OMA_Helpers OMA.S_mo_352170 in
theorem OMA.solution : type_of% @OMA.S_mo_352170.main := by
  intro T _ hPruned hNoChain
  refine ⟨?_, ?_, ?_⟩
  · intro U hUopen ⟨t, htU⟩
    obtain ⟨s, hts⟩ := hPruned t
    have hsU : s ∈ U := hUopen t htU s (le_of_lt hts)
    refine ⟨⟨cone s, s, hsU, ⟨t, htU, hts⟩, rfl⟩, ?_⟩
    rintro V ⟨u, huU, _, rfl⟩
    exact ⟨cone_isAlexOpen u, cone_nonempty u, cone_subset_of_mem hUopen huU⟩
  · intro U hPlay hQ
    have hex : ∀ k : ℕ, ∃ s ∈ U (2 * k), (∃ t ∈ U (2 * k), t < s) ∧ U (2 * k + 1) = cone s :=
      fun k => hQ k
    choose s _ hgt hcone using hex
    refine hNoChain ⟨s, strictMono_of_step s fun k => ?_⟩
    obtain ⟨t, ht, hts⟩ := hgt (k + 1)
    have hsub : U (2 * (k + 1)) ⊆ U (2 * k + 1) := by
      have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [this]
      exact hPlay.2 (2 * k + 1)
    have ht_cone : t ∈ cone (s k) := hcone k ▸ hsub ht
    exact lt_of_le_of_lt ht_cone hts
  · intro U hPlay hQ
    have hex : ∀ k : ℕ, ∃ s ∈ U (2 * k + 1),
        (∃ t ∈ U (2 * k + 1), t < s) ∧ U (2 * k + 2) = cone s :=
      fun k => hQ k
    choose s _ hgt hcone using hex
    refine hNoChain ⟨s, strictMono_of_step s fun k => ?_⟩
    obtain ⟨t, ht, hts⟩ := hgt (k + 1)
    have hsub : U (2 * (k + 1) + 1) ⊆ U (2 * k + 2) := by
      have : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
      rw [this]
      exact hPlay.2 (2 * k + 2)
    have ht_cone : t ∈ cone (s k) := hcone k ▸ hsub ht
    exact lt_of_le_of_lt ht_cone hts
