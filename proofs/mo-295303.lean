import OMAStatements.S_mo_295303

-- Problem: Modules over ℤ_p are not semisimple (MathOverflow 295303)
-- Upstream: statements/mo-295303.lean (declaration OMA.S_mo_295303.main)
-- Credit: @yhay81

open OMA.S_mo_295303 in
theorem OMA.solution : type_of% @OMA.S_mo_295303.main := by
  intro p hp
  have hp_prime : p.Prime := hp.out
  have hno_compl : ¬ ∃ K : Ideal ℤ_[p], IsCompl (Ideal.span {(p : ℤ_[p])}) K := by
    rintro ⟨K, hcompl⟩
    set I : Ideal ℤ_[p] := Ideal.span {(p : ℤ_[p])}
    have hp_ne_zero : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp_prime.ne_zero
    have hI_ne_top : I ≠ ⊤ := by
      intro htop
      have h1 : (1 : ℤ_[p]) ∈ I := htop ▸ Submodule.mem_top
      rw [Ideal.mem_span_singleton] at h1
      rcases h1 with ⟨y, hy⟩
      have hnorm : ‖(1 : ℤ_[p])‖ = ‖(p : ℤ_[p])‖ * ‖y‖ := by
        rw [hy, norm_mul]
      rw [norm_one, PadicInt.norm_p] at hnorm
      have hy1 : ‖y‖ ≤ 1 := PadicInt.norm_le_one y
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp_prime.pos
      have hle : (p : ℝ)⁻¹ * ‖y‖ ≤ (p : ℝ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hy1 (inv_nonneg.2 hp_pos.le)
      have h1le : (1 : ℝ) ≤ (p : ℝ)⁻¹ := by linarith
      have hp_le1 : (p : ℝ) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left h1le hp_pos.le
        rwa [mul_one, mul_inv_cancel₀ hp_pos.ne'] at this
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      linarith
    have hK_ne_bot : K ≠ ⊥ := by
      intro hbot
      apply hI_ne_top
      have := hcompl.sup_eq_top
      rwa [hbot, sup_bot_eq] at this
    obtain ⟨k, hkK, hk0⟩ := (Submodule.ne_bot_iff K).1 hK_ne_bot
    have hpkI : (p : ℤ_[p]) * k ∈ I := by
      rw [mul_comm]
      exact I.mul_mem_left k (Ideal.subset_span (Set.mem_singleton _))
    have hpkK : (p : ℤ_[p]) * k ∈ K := K.mul_mem_left (p : ℤ_[p]) hkK
    have hpk_inf : (p : ℤ_[p]) * k ∈ I ⊓ K := ⟨hpkI, hpkK⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hpk_inf
    rcases mul_eq_zero.1 hpk_inf with h | h
    · exact hp_ne_zero h
    · exact hk0 h
  refine ⟨hno_compl, fun hss => ?_⟩
  have hcomp : ComplementedLattice (Submodule ℤ_[p] ℤ_[p]) := inferInstance
  exact hno_compl (hcomp.exists_isCompl (Ideal.span {(p : ℤ_[p])}))
