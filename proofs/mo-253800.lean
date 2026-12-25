import OMAStatements.S_mo_253800
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_253800.main := by
  intro L _ σ hinv hnt
  refine ⟨?_, ?_, ?_⟩
  · intro x h1 h2
    apply hnt x
    have hx : x = -x := h1.symm.trans h2
    rw [show (2 : ℤ) • x = x + x by rw [two_zsmul]]
    conv_rhs => rw [← add_neg_cancel x]
    exact congrArg (x + ·) hx
  · intro x
    refine ⟨?_, ?_, ?_⟩
    · change σ (x + σ x) = x + σ x
      rw [map_add, hinv, add_comm]
    · change σ (x - σ x) = -(x - σ x)
      rw [map_sub, hinv]; abel
    · rw [two_zsmul]; abel
  · intro f lam mu hplus hminus
    have h2f : ∀ x : L, (2 : ℤ) • f x = (lam + mu) • x + (lam - mu) • σ x := by
      intro x
      have hp : x + σ x ∈ OMA.S_mo_253800.plusSub σ := by
        change σ (x + σ x) = x + σ x; rw [map_add, hinv, add_comm]
      have hm : x - σ x ∈ OMA.S_mo_253800.minusSub σ := by
        change σ (x - σ x) = -(x - σ x); rw [map_sub, hinv]; abel
      calc (2 : ℤ) • f x = f ((2 : ℤ) • x) := (map_zsmul f 2 x).symm
        _ = f ((x + σ x) + (x - σ x)) := by congr 1; rw [two_zsmul]; abel
        _ = f (x + σ x) + f (x - σ x) := map_add f _ _
        _ = lam • (x + σ x) + mu • (x - σ x) := by rw [hplus _ hp, hminus _ hm]
        _ = (lam + mu) • x + (lam - mu) • σ x := by
            rw [smul_add, smul_sub, add_smul, sub_smul]; abel
    refine ⟨h2f, ?_⟩
    rintro ⟨x₀, hx₀⟩
    have heven : Even (lam - mu) := by
      rcases Int.even_or_odd (lam - mu) with he | ⟨k, hk⟩
      · exact he
      · exfalso
        have hfx₀ := h2f x₀
        refine hx₀ (f x₀ - mu • x₀ - k • (x₀ + σ x₀)) ?_
        have h1 : (2 : ℤ) • (f x₀ - mu • x₀ - k • (x₀ + σ x₀)) =
            (2 : ℤ) • f x₀ - (2 * mu) • x₀ - (2 * k) • (x₀ + σ x₀) := by
          rw [smul_sub, smul_sub, smul_smul, smul_smul]
        rw [h1, hfx₀]
        have hlam : lam + mu = 2 * mu + (2 * k + 1) := by linarith
        rw [hlam, hk, add_smul, add_smul, add_smul, one_smul, smul_add, one_smul]
        abel
    obtain ⟨b, hb⟩ := heven
    have hb' : lam - mu = 2 * b := by linarith
    refine ⟨⟨b, hb⟩, mu + b, b, fun x => ?_⟩
    have hdiff : (2 : ℤ) • (f x - ((mu + b) • x + b • σ x)) = 0 := by
      rw [smul_sub, h2f x, smul_add, smul_smul, smul_smul]
      rw [show lam + mu = 2 * (mu + b) by linarith, hb', sub_self]
    exact sub_eq_zero.mp (hnt _ hdiff)
