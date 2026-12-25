import OMAStatements.S_mo_205972
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_205972.main := by
  intro P _ _ _ M hdiag htri
  have hinj : Function.Injective M.mulVec := by
    intro f g hfg
    have h0 : M.mulVec (f - g) = 0 := by
      rw [Matrix.mulVec_sub, hfg, sub_self]
    suffices hzero : ∀ p : P, (f - g) p = 0 by
      funext p; exact sub_eq_zero.mp (hzero p)
    intro p
    induction p using WellFoundedLT.induction with
    | ind p ih =>
      have hp := congrFun h0 p
      change ∑ q : P, M p q * (f - g) q = 0 at hp
      rw [Finset.sum_eq_single p] at hp
      · rw [hdiag p, one_mul] at hp; exact hp
      · intro q _ hne
        by_cases hM : M p q = 0
        · rw [hM, zero_mul]
        · have hlt : q < p := lt_of_le_of_ne (htri p q hM) hne
          rw [ih q hlt, mul_zero]
      · intro h; exact (h (Finset.mem_univ p)).elim
  have hsurj : Function.Surjective M.mulVec := by
    classical
    intro c
    let F : P → ℤ := WellFoundedLT.fix (fun p ih ↦
      c p - ∑ q : P, if h : q < p then M p q * ih q h else 0)
    refine ⟨F, funext fun p ↦ ?_⟩
    change ∑ q : P, M p q * F q = c p
    rw [← Finset.add_sum_erase Finset.univ (fun q ↦ M p q * F q) (Finset.mem_univ p)]
    rw [hdiag p, one_mul]
    have hF_eq : F p = c p - ∑ q : P, if h : q < p then M p q * F q else 0 :=
      WellFoundedLT.fix_eq _ p
    have hsum_eq : ∑ q ∈ Finset.univ.erase p, M p q * F q =
        ∑ q : P, if q < p then M p q * F q else 0 := by
      rw [← Finset.add_sum_erase Finset.univ (fun q : P ↦ if q < p then M p q * F q else 0)
        (Finset.mem_univ p)]
      simp only [lt_irrefl, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hne : q ≠ p := (Finset.mem_erase.mp hq).1
      by_cases hlt : q < p
      · simp [hlt]
      · have hM0 : M p q = 0 := by
          by_contra hm
          exact hlt (lt_of_le_of_ne (htri p q hm) hne)
        simp [hlt, hM0]
    have hsum_dite : (∑ q : P, if h : q < p then M p q * F q else 0) =
        ∑ q : P, if q < p then M p q * F q else 0 := by
      refine Finset.sum_congr rfl fun q _ ↦ by by_cases h : q < p <;> simp
    rw [hF_eq, hsum_dite, hsum_eq]
    ring
  have hbij : Function.Bijective M.mulVec := ⟨hinj, hsurj⟩
  refine ⟨hbij, fun c ↦ ?_, ?_⟩
  · obtain ⟨f, hf⟩ := hsurj c
    exact ⟨f, hf, fun g hg ↦ hinj (hg.trans hf.symm)⟩
  · intro f hf p hmin
    have hp := congrFun hf p
    change ∑ q : P, M p q * f q = 1 at hp
    rw [Finset.sum_eq_single p] at hp
    · rw [hdiag p, one_mul] at hp; exact hp
    · intro q _ hne
      by_cases hM : M p q = 0
      · rw [hM, zero_mul]
      · exact (hne (hmin q (htri p q hM))).elim
    · intro h; exact (h (Finset.mem_univ p)).elim
