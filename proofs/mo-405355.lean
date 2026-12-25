import OMAStatements.S_mo_405355
import Mathlib

open OMA.S_mo_405355

theorem OMA.solution : type_of% @OMA.S_mo_405355.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X
    classical
    refine ⟨fun S => Finset.card_pos.mpr S.2, ?_, ?_, ?_⟩
    · refine ⟨{
        toFun := fun S => ⟨⟨S.1.card, Finset.card_pos.mpr S.2⟩, ⟨S, rfl⟩⟩
        invFun := fun ⟨_, ⟨S, _⟩⟩ => S
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨n, hn⟩, ⟨S, hS⟩⟩ => by
          have heq : S.1.card = n := hS
          subst heq; rfl }⟩
    · intro n hn
      have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      let toFun : Quotient (PermSetoid X n) → Stratum X n :=
        Quotient.lift
          (fun p : Conf X n =>
            ⟨⟨Finset.univ.image p.1, Finset.univ_nonempty.image p.1⟩,
              by rw [Finset.card_image_of_injective _ p.2, Finset.card_fin]⟩)
          (fun p q ⟨σ, hσ⟩ => by
            apply Subtype.ext; apply Subtype.ext
            ext x
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, rfl⟩
              exact ⟨σ.symm i, by simpa using (hσ (σ.symm i)).symm⟩
            · rintro ⟨j, rfl⟩
              exact ⟨σ j, hσ j⟩)
      have hinj : Function.Injective toFun := by
        intro a b hab
        obtain ⟨p, rfl⟩ := Quotient.exists_rep a
        obtain ⟨q, rfl⟩ := Quotient.exists_rep b
        apply Quotient.sound
        have hset : Finset.univ.image p.1 = Finset.univ.image q.1 :=
          congrArg (fun s : Stratum X n => s.1.1) hab
        have hmem : ∀ i : Fin n, ∃ j : Fin n, p.1 j = q.1 i := fun i => by
          have : q.1 i ∈ Finset.univ.image p.1 := by
            rw [hset]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
          simpa [Finset.mem_image] using this
        let f : Fin n → Fin n := fun i => Classical.choose (hmem i)
        have hf : ∀ i, p.1 (f i) = q.1 i := fun i => Classical.choose_spec (hmem i)
        have hfinj : Function.Injective f := fun i₁ i₂ h => by
          apply q.2
          rw [← hf i₁, ← hf i₂, h]
        have hfbij : Function.Bijective f := Finite.injective_iff_bijective.mp hfinj
        exact ⟨Equiv.ofBijective f hfbij, hf⟩
      have hsurj : Function.Surjective toFun := by
        rintro ⟨⟨S, _⟩, hcard⟩
        have hbij : Nonempty (Fin n ≃ S) :=
          ⟨Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hcard])⟩
        obtain ⟨e⟩ := hbij
        let p : Conf X n := ⟨fun i => (e i).1, fun i j h => e.injective (Subtype.ext h)⟩
        refine ⟨Quotient.mk (PermSetoid X n) p, ?_⟩
        apply Subtype.ext; apply Subtype.ext
        ext x
        change x ∈ Finset.univ.image p.1 ↔ x ∈ S
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact (e i).2
        · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp [p]⟩
      exact ⟨Equiv.ofBijective toFun ⟨hinj, hsurj⟩⟩
    · intro _ m p
      refine ⟨(Finset.card_image_le).trans (by rw [Finset.card_fin]), ?_⟩
      constructor
      · intro hcard
        exact Finset.injOn_of_card_image_eq (by rw [Finset.card_fin]; exact hcard) |> fun hinj =>
          fun i j hij => hinj (Finset.mem_univ i) (Finset.mem_univ j) hij
      · intro hinj
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  · intro X _ _ n γ hcont t₀ x₀ ⟨i₀, hi₀⟩
    refine ⟨fun t => (γ t).1 i₀, ⟨hcont i₀, hi₀, fun t => ⟨i₀, rfl⟩⟩, ?_⟩
    rintro lift ⟨hlcont, hlt₀, hmem⟩
    let S : Fin n → Set (Set.Icc (0 : ℝ) 1) := fun i => {t | lift t = (γ t).1 i}
    have hclosed : ∀ i : Fin n, IsClosed (S i) := fun i =>
      isClosed_eq hlcont (hcont i)
    have hdisj : ∀ i j : Fin n, i ≠ j → Disjoint (S i) (S j) := fun i j hij =>
      Set.disjoint_left.mpr fun t hti htj => hij ((γ t).2 (hti.symm.trans htj))
    have hcov : ∀ t : Set.Icc (0 : ℝ) 1, ∃ i : Fin n, t ∈ S i := fun t => by
      obtain ⟨i, hi⟩ := hmem t
      exact ⟨i, hi.symm⟩
    have hcompl : (S i₀)ᶜ = ⋃ (j : {j : Fin n // j ≠ i₀}), S j.1 := by
      ext t
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Subtype.exists]
      constructor
      · intro hnot
        obtain ⟨j, hj⟩ := hcov t
        have hne : j ≠ i₀ := fun heq => hnot (heq ▸ hj)
        exact ⟨j, hne, hj⟩
      · rintro ⟨j, hne, hj⟩ hi
        exact Set.disjoint_left.mp (hdisj i₀ j hne.symm) hi hj
    have hopen : IsOpen (S i₀) := by
      rw [← isClosed_compl_iff, hcompl]
      exact isClosed_iUnion_of_finite (fun j => hclosed j.1)
    have hclopen : IsClopen (S i₀) := ⟨hclosed i₀, hopen⟩
    have hne : (S i₀).Nonempty := ⟨t₀, hlt₀.trans hi₀.symm⟩
    have huniv : S i₀ = Set.univ := by
      have : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
        isConnected_iff_connectedSpace.mp (isConnected_Icc zero_le_one)
      exact (isClopen_iff.mp hclopen).resolve_left hne.ne_empty
    funext t
    have : t ∈ S i₀ := by rw [huniv]; trivial
    exact this
  · refine ⟨fun _ => (0 : ℝ), fun t => (t : ℝ), continuous_const, continuous_subtype_val,
      ?_, rfl, ?_⟩
    · intro heq
      have := congrFun heq ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
      norm_num at this
    · intro t
      by_cases ht : (t : ℝ) = 0
      · simp [ht]
      · simp [ht, Finset.card_pair (Ne.symm ht)]