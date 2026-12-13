import OMAStatements.S_mo_177326

theorem OMA.solution : type_of% @OMA.S_mo_177326.main := by
  intro L _ D hdense
  classical
  let f : L → (D → Bool) := fun x d => decide ((d : L) < x)
  have hf : Function.Injective f := by
    intro x y hxy
    rcases lt_trichotomy x y with hlt | heq | hgt
    · obtain ⟨d, hd, hxd, hdy⟩ := hdense x y hlt
      have hval := congrFun hxy ⟨d, hd⟩
      simp only [f, decide_eq_true_iff, decide_eq_false_iff_not] at hval
      have h1 : decide (d < x) = false := decide_eq_false (not_lt.mpr hxd.le)
      have h2 : decide (d < y) = true := decide_eq_true hdy
      rw [h1, h2] at hval
      exact absurd hval (by decide)
    · exact heq
    · obtain ⟨d, hd, hyd, hdx⟩ := hdense y x hgt
      have hval := congrFun hxy ⟨d, hd⟩
      have h1 : decide (d < x) = true := decide_eq_true hdx
      have h2 : decide (d < y) = false := decide_eq_false (not_lt.mpr hyd.le)
      simp only [f] at hval
      rw [h1, h2] at hval
      exact absurd hval (by decide)
  calc Cardinal.mk L ≤ Cardinal.mk (D → Bool) := Cardinal.mk_le_of_injective hf
    _ = Cardinal.mk Bool ^ Cardinal.mk D := (Cardinal.power_def Bool D).symm
    _ = (2 : Cardinal.{0}) ^ Cardinal.mk D := by rw [Cardinal.mk_bool]
