import OMAStatements.S_mo_406568
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_406568.main := by
  constructor
  · intro S T
    constructor
    · intro h
      ext s
      simp only [Set.mem_univ, iff_true]
      by_contra hs
      have hle : Submodule.span ℤ ((fun s : S => (Finsupp.single s (1 : ℤ) : S →₀ ℤ)) '' T) ≤
          LinearMap.ker (Finsupp.lapply (R := ℤ) s) := by
        rw [Submodule.span_le]
        rintro _ ⟨t, ht, rfl⟩
        change (Finsupp.single t (1 : ℤ)) s = 0
        have hne : s ≠ t := fun heq => hs (heq ▸ ht)
        exact Finsupp.single_eq_of_ne hne
      have hmem : Finsupp.single s (1 : ℤ) ∈ LinearMap.ker (Finsupp.lapply (R := ℤ) s) :=
        hle (by rw [h]; trivial)
      change (Finsupp.single s (1 : ℤ)) s = 0 at hmem
      simp at hmem
    · rintro rfl
      rw [Set.image_univ, eq_top_iff]
      intro f _
      refine Finsupp.induction_linear f (Submodule.zero_mem _)
        (fun _ _ ha hb => Submodule.add_mem _ ha hb) (fun s c => ?_)
      have hgen : Finsupp.single s (1 : ℤ) ∈
          Submodule.span ℤ (Set.range fun s : S => (Finsupp.single s (1 : ℤ) : S →₀ ℤ)) :=
        Submodule.subset_span ⟨s, rfl⟩
      have heq : Finsupp.single s c = c • Finsupp.single s (1 : ℤ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [heq]
      exact Submodule.smul_mem _ c hgen
  · intro p hp
    have hp2 : 2 ≤ p := hp.out.two_le
    have hlt : ‖(p : PadicInt p)‖ < ‖(1 : PadicInt p)‖ := by
      rw [norm_one, PadicInt.norm_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
    have hnorm : ‖(1 + (p : PadicInt p))‖ = 1 := by
      rw [PadicInt.norm_add_eq_max_of_ne hlt.ne', max_eq_left hlt.le, norm_one]
    have hunit : IsUnit (1 + (p : PadicInt p)) := PadicInt.isUnit_iff.mpr hnorm
    obtain ⟨u, hu⟩ := hunit
    refine ⟨((u⁻¹ : (PadicInt p)ˣ) : PadicInt p), (u⁻¹).isUnit, fun n hn => ?_⟩
    have hmul : (1 + (p : PadicInt p)) * (n : PadicInt p) = 1 := by
      rw [← hu, ← hn, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hcast : (((1 + (p : ℤ)) * n : ℤ) : PadicInt p) = ((1 : ℤ) : PadicInt p) := by
      push_cast; exact hmul
    have hint : (1 + (p : ℤ)) * n = 1 := Int.cast_injective hcast
    have hdvd : (1 + (p : ℤ)) ∣ 1 := ⟨n, hint.symm⟩
    have hle : 1 + (p : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hdvd
    omega
