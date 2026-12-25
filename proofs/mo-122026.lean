import OMAStatements.S_mo_122026

open OMA.S_mo_122026

private lemma inner_eq_of_isom {f : ℝ × ℝ → ℝ × ℝ} (hf : IsEuclidIsom f) (h0 : f (0, 0) = (0, 0))
    (p q : ℝ × ℝ) :
    (f p).1 * (f q).1 + (f p).2 * (f q).2 = p.1 * q.1 + p.2 * q.2 := by
  have hp := hf p (0, 0)
  have hq := hf q (0, 0)
  have hpq := hf p q
  rw [h0] at hp hq
  dsimp only at hp hq hpq
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_122026.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G X _ _ x₀ Z
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro hsurj g
        obtain ⟨⟨h, hh0⟩, hh⟩ := hsurj (QuotientGroup.mk' (ptStab G X Z) g)
        refine ⟨h, hh0, ?_⟩
        have heq : (QuotientGroup.mk' (ptStab G X Z) h) = QuotientGroup.mk' (ptStab G X Z) g := hh
        exact (QuotientGroup.eq.mp heq.symm)
      · intro h y
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (ptStab G X Z) y
        obtain ⟨h', hh0, hmem⟩ := h g
        refine ⟨⟨h', hh0⟩, ?_⟩
        change QuotientGroup.mk' (ptStab G X Z) h' = QuotientGroup.mk' (ptStab G X Z) g
        exact (QuotientGroup.eq.mpr hmem).symm
    · constructor
      · intro hinj g hg0 hgn
        have : (⟨g, hg0⟩ : baseStab G X x₀ Z) = 1 := by
          apply hinj
          change QuotientGroup.mk' (ptStab G X Z) g = 1
          exact (QuotientGroup.eq_one_iff g).mpr hgn
        exact congr_arg Subtype.val this
      · intro h
        rw [injective_iff_map_eq_one]
        intro ⟨g, hg0⟩ hmap
        have hgn : g ∈ ptStab G X Z := (QuotientGroup.eq_one_iff g).mp hmap
        exact Subtype.ext (h g hg0 hgn)
    · constructor
      · rintro ⟨hinj, hsurj⟩ g
        obtain ⟨h, hh⟩ := hsurj (QuotientGroup.mk' (ptStab G X Z) g)
        refine ⟨h.1, ⟨h.2, (QuotientGroup.eq.mp hh.symm)⟩, ?_⟩
        · rintro k ⟨hk0, hkmem⟩
          have heq : QuotientGroup.mk' (ptStab G X Z) k = QuotientGroup.mk' (ptStab G X Z) h.1 := by
            have hk1 : QuotientGroup.mk' (ptStab G X Z) g = QuotientGroup.mk' (ptStab G X Z) k :=
              QuotientGroup.eq.mpr hkmem
            exact hk1.symm.trans hh.symm
          have : (⟨k, hk0⟩ : baseStab G X x₀ Z) = h := hinj heq
          exact congr_arg Subtype.val this
      · intro h
        constructor
        · rw [injective_iff_map_eq_one]
          intro ⟨g, hg0⟩ hmap
          have hgn : g ∈ ptStab G X Z := (QuotientGroup.eq_one_iff g).mp hmap
          obtain ⟨k, _, huniq⟩ := h 1
          have hg1 := huniq g ⟨hg0, by simpa using hgn⟩
          have h11 := huniq 1 ⟨one_smul G x₀, by simp⟩
          exact Subtype.ext (hg1.trans h11.symm)
        · intro y
          obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (ptStab G X Z) y
          obtain ⟨k, ⟨hk0, hkmem⟩, _⟩ := h g
          refine ⟨⟨k, hk0⟩, ?_⟩
          change QuotientGroup.mk' (ptStab G X Z) k = QuotientGroup.mk' (ptStab G X Z) g
          exact (QuotientGroup.eq.mpr hkmem).symm
  · intro f z₁ z₂ hf h0 h1 h2 hdet p
    have hd1 : (f p).1 * z₁.1 + (f p).2 * z₁.2 = p.1 * z₁.1 + p.2 * z₁.2 := by
      have := inner_eq_of_isom hf h0 p z₁
      rwa [h1] at this
    have hd2 : (f p).1 * z₂.1 + (f p).2 * z₂.2 = p.1 * z₂.1 + p.2 * z₂.2 := by
      have := inner_eq_of_isom hf h0 p z₂
      rwa [h2] at this
    have hx : (z₁.1 * z₂.2 - z₁.2 * z₂.1) * ((f p).1 - p.1) = 0 := by
      have e1 : (f p).1 * z₁.1 + (f p).2 * z₁.2 - (p.1 * z₁.1 + p.2 * z₁.2) = 0 := by linarith
      have e2 : (f p).1 * z₂.1 + (f p).2 * z₂.2 - (p.1 * z₂.1 + p.2 * z₂.2) = 0 := by linarith
      calc (z₁.1 * z₂.2 - z₁.2 * z₂.1) * ((f p).1 - p.1)
          = z₂.2 * ((f p).1 * z₁.1 + (f p).2 * z₁.2 - (p.1 * z₁.1 + p.2 * z₁.2)) -
            z₁.2 * ((f p).1 * z₂.1 + (f p).2 * z₂.2 - (p.1 * z₂.1 + p.2 * z₂.2)) := by ring
        _ = 0 := by rw [e1, e2]; ring
    have hy : (z₁.1 * z₂.2 - z₁.2 * z₂.1) * ((f p).2 - p.2) = 0 := by
      have e1 : (f p).1 * z₁.1 + (f p).2 * z₁.2 - (p.1 * z₁.1 + p.2 * z₁.2) = 0 := by linarith
      have e2 : (f p).1 * z₂.1 + (f p).2 * z₂.2 - (p.1 * z₂.1 + p.2 * z₂.2) = 0 := by linarith
      calc (z₁.1 * z₂.2 - z₁.2 * z₂.1) * ((f p).2 - p.2)
          = z₁.1 * ((f p).1 * z₂.1 + (f p).2 * z₂.2 - (p.1 * z₂.1 + p.2 * z₂.2)) -
            z₂.1 * ((f p).1 * z₁.1 + (f p).2 * z₁.2 - (p.1 * z₁.1 + p.2 * z₁.2)) := by ring
        _ = 0 := by rw [e1, e2]; ring
    have hfx : (f p).1 = p.1 := by
      have := (mul_eq_zero.mp hx).resolve_left hdet
      linarith
    have hfy : (f p).2 = p.2 := by
      have := (mul_eq_zero.mp hy).resolve_left hdet
      linarith
    exact Prod.ext hfx hfy
  · intro ψ hψ hshift h0
    have h_a : ψ (1 / 2, 0) = (1 / 2, 1) := by simpa using hshift 0
    have h_b : ψ (1 / 2, 1) = (1 / 2, 2) := by
      have := hshift 1
      norm_num at this
      exact this
    have eq1 := hψ (1 / 2, 0) (0, 0)
    rw [h_a, h0] at eq1
    norm_num at eq1
