import OMAStatements.S_mo_371244
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371244.main := by
  refine ⟨?_, ?_⟩
  · intro V _ _ conj hadd hsmul hinv
    have hneg : ∀ v : V, conj (-v) = -conj v := fun v ↦ by
      have := hsmul (-1) v; simpa using this
    have hsub : ∀ v w : V, conj (v - w) = conj v - conj w := fun v w ↦ by
      rw [sub_eq_add_neg, hadd, hneg, ← sub_eq_add_neg]
    constructor
    · intro v
      let x : V := ((2 : ℂ)⁻¹) • (v + conj v)
      let y : V := (-(Complex.I / 2)) • (v - conj v)
      refine ⟨(x, y), ⟨?_, ?_, ?_⟩, ?_⟩
      · simp only [x, hsmul, hadd, hinv, add_comm]
        congr 1; simp [map_ofNat]
      · simp only [y, hsmul, hsub, hinv]
        have hc : starRingEnd ℂ (-(Complex.I / 2)) = Complex.I / 2 := by
          simp [map_ofNat]; ring
        rw [hc, show conj v - v = -(v - conj v) by abel, smul_neg, ← neg_smul]
      · simp only [x, y, smul_smul]
        have hI : Complex.I * -(Complex.I / 2) = (2 : ℂ)⁻¹ := by
          rw [mul_neg, ← mul_div_assoc, Complex.I_mul_I]; ring
        rw [hI, ← smul_add, show v + conj v + (v - conj v) = (2 : ℂ) • v by
          rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]; abel,
          smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
      · rintro ⟨x', y'⟩ ⟨hx', hy', hv⟩
        have hcv : conj v = x' - Complex.I • y' := by
          rw [hv, hadd, hsmul, hx', hy', Complex.conj_I, neg_smul, ← sub_eq_add_neg]
        apply Prod.ext
        · change x' = x
          dsimp only [x]; rw [hcv, hv]
          rw [show x' + Complex.I • y' + (x' - Complex.I • y') = (2 : ℂ) • x' by
            rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]; abel,
            smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
        · change y' = y
          dsimp only [y]; rw [hcv, hv]
          rw [show x' + Complex.I • y' - (x' - Complex.I • y') = (2 * Complex.I) • y' by
            rw [show (2 * Complex.I : ℂ) = Complex.I + Complex.I by ring, add_smul]; abel,
            smul_smul]
          have hc : -(Complex.I / 2) * (2 * Complex.I) = 1 := by
            ring_nf; rw [Complex.I_sq]; norm_num
          rw [hc, one_smul]
    · intro Hpq Hqp hsym u hu
      have hcu : conj u ∈ Hqp := (hsym u).mp hu
      have h1 : u + conj u ∈ Hpq ⊔ Hqp :=
        add_mem (Submodule.mem_sup_left hu) (Submodule.mem_sup_right hcu)
      have h2 : Complex.I • (u - conj u) ∈ Hpq ⊔ Hqp :=
        Submodule.smul_mem _ _ (sub_mem (Submodule.mem_sup_left hu) (Submodule.mem_sup_right hcu))
      refine ⟨⟨by rw [hadd, hinv, add_comm], h1⟩, ⟨?_, h2⟩⟩
      rw [hsmul, hsub, hinv, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
  · intro A _ _ conj halg a b ha hb
    refine ⟨by rw [map_add, ha, hb], by rw [map_mul, ha, hb], fun q ↦ ?_⟩
    rw [map_mul, halg, ha, show starRingEnd ℂ (q : ℂ) = (q : ℂ) from map_ratCast _ q]
