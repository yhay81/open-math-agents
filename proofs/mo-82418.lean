import OMAStatements.S_mo_82418
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_82418.main := by
  intro R P _ _ K h0 hadd
  set S := OMA.S_mo_82418.Ksubmonoid K h0 hadd
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lam
    exact IsLocalization.map_units (Localization S) (⟨K lam, lam, rfl⟩ : S)
  · intro lam mu a
    unfold OMA.S_mo_82418.fracOf
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, hadd]
    ring
  · intro hnzd lam mu a b
    unfold OMA.S_mo_82418.fracOf
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    constructor
    · rintro ⟨⟨_, nu, rfl⟩, heq⟩
      have hdiff : (a * K mu - b * K lam) * K nu = 0 := by
        dsimp only at heq
        linear_combination heq
      exact sub_eq_zero.mp (hnzd nu _ hdiff)
    · intro heq
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul]
      linear_combination heq
  · intro lam mu a b
    unfold OMA.S_mo_82418.fracOf
    constructor
    · rw [Localization.add_mk]
      have hsub : (⟨K lam, lam, rfl⟩ : S) * ⟨K mu, mu, rfl⟩ = ⟨K (lam + mu), lam + mu, rfl⟩ :=
        Subtype.ext (hadd lam mu).symm
      rw [hsub]
      congr 1
      ring
    · rw [Localization.mk_mul]
      have hsub : (⟨K lam, lam, rfl⟩ : S) * ⟨K mu, mu, rfl⟩ = ⟨K (lam + mu), lam + mu, rfl⟩ :=
        Subtype.ext (hadd lam mu).symm
      rw [hsub]
