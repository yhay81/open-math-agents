import OMAStatements.S_mo_385417
import Mathlib.Algebra.Field.Rat

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_385417.main) := by
  intro h
  have hbij : ∀ (p : Ideal ℚ) [p.IsPrime],
      Function.Bijective (Localization.localRingHom (p.comap (RingHom.fst ℚ ℚ)) p
        (RingHom.fst ℚ ℚ) rfl) := by
    intro p hp
    have hp_bot : p = ⊥ := Ideal.eq_bot_of_prime p
    subst hp_bot
    set φ : ℚ × ℚ →+* ℚ := RingHom.fst ℚ ℚ
    set f := Localization.localRingHom ((⊥ : Ideal ℚ).comap φ) (⊥ : Ideal ℚ) φ rfl
    constructor
    · -- Injective
      intro x y hxy
      induction x using Localization.induction_on with
      | H a =>
        induction y using Localization.induction_on with
        | H b =>
          rcases a with ⟨⟨a₁, a₂⟩, ⟨⟨s₁, s₂⟩, hs⟩⟩
          rcases b with ⟨⟨b₁, b₂⟩, ⟨⟨t₁, t₂⟩, ht⟩⟩
          have hs1 : s₁ ≠ 0 := fun hs0 => hs (by simp [φ, hs0])
          have ht1 : t₁ ≠ 0 := fun ht0 => ht (by simp [φ, ht0])
          have hs' : s₁ ∈ (⊥ : Ideal ℚ).primeCompl := fun hmem => hs1 (by simpa using hmem)
          have ht' : t₁ ∈ (⊥ : Ideal ℚ).primeCompl := fun hmem => ht1 (by simpa using hmem)
          have hf_eq : (Localization.mk a₁ ⟨s₁, hs'⟩ : Localization.AtPrime (⊥ : Ideal ℚ)) =
              Localization.mk b₁ ⟨t₁, ht'⟩ := by
            simpa [f, φ] using hxy
          rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hf_eq
          rcases hf_eq with ⟨⟨c, hc⟩, hceq⟩
          have hc0 : c ≠ 0 := fun h0 => hc (by simp [h0])
          have h1 : t₁ * a₁ = s₁ * b₁ := mul_left_cancel₀ hc0 (by simpa using hceq)
          rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          refine ⟨⟨(1, 0), fun hmem => by simp [φ] at hmem⟩, ?_⟩
          apply Prod.ext
          · simpa [mul_comm] using h1
          · simp
    · -- Surjective
      intro y
      induction y using Localization.induction_on with
      | H a =>
        rcases a with ⟨a, ⟨s, hs⟩⟩
        have hs0 : s ≠ 0 := fun h0 => hs (by simp [h0])
        refine ⟨Localization.mk (a, 0) ⟨(s, 0), fun hmem =>
          hs0 (by simpa [SetLike.mem_coe, Ideal.mem_comap, φ] using hmem)⟩, ?_⟩
        simp [f, φ]
  obtain ⟨e⟩ := h (ℚ × ℚ) ℚ (RingHom.fst ℚ ℚ) hbij
  have hprod : e (1, 0) * e (0, 1) = 0 := by
    rw [← map_mul]
    have : ((1, 0) : ℚ × ℚ) * (0, 1) = 0 := by simp
    rw [this, map_zero]
  rcases mul_eq_zero.mp hprod with h1 | h2
  · have h10 : ((1, 0) : ℚ × ℚ) = 0 := e.injective (by rw [h1, map_zero])
    exact one_ne_zero (congrArg Prod.fst h10)
  · have h01 : ((0, 1) : ℚ × ℚ) = 0 := e.injective (by rw [h2, map_zero])
    exact one_ne_zero (congrArg Prod.snd h01)
