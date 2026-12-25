import OMAStatements.S_mo_315022
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_315022.main := by
  have htrans : ∀ {α : Type _} (h₁ h₂ : α → ℝ) (a C : ℝ), 0 < a →
      (∀ x : α, a * h₂ x - C ≤ h₁ x) → OMA.S_mo_315022.HasNorthcott h₂ → OMA.S_mo_315022.HasNorthcott h₁ := by
    intro α h₁ h₂ a C ha hcmp hN B
    refine (hN ((B + C) / a)).subset fun x hx ↦ ?_
    change h₂ x ≤ (B + C) / a
    rw [le_div_iff₀ ha]
    have h1 : h₁ x ≤ B := hx
    linarith [hcmp x]
  refine ⟨htrans, ?_, ?_, ?_⟩
  · intro α h₁ h₂ C habs
    constructor
    · intro hN1
      refine htrans h₂ h₁ 1 C one_pos (fun x ↦ ?_) hN1
      have := (abs_le.mp (habs x)).2; linarith
    · intro hN2
      refine htrans h₁ h₂ 1 C one_pos (fun x ↦ ?_) hN2
      have := (abs_le.mp (habs x)).1; linarith
  · intro q
    unfold OMA.S_mo_315022.naiveHeight
    apply Real.log_nonneg
    have hden : (1 : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast q.pos
    exact le_trans hden (le_max_right _ _)
  · intro B
    let M : ℕ := Nat.ceil (Real.exp (max B 0))
    let S : Set ℚ := (fun p : Fin (2 * M + 1) × Fin (M + 1) ↦ ((p.1 : ℤ) - (M : ℤ)) / (p.2 : ℤ)) '' Set.univ
    have hfinS : S.Finite := Set.finite_univ.image _
    refine hfinS.subset fun q hq ↦ ?_
    change OMA.S_mo_315022.naiveHeight q ≤ B at hq
    unfold OMA.S_mo_315022.naiveHeight at hq
    have hden_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
    have hmax_pos : 0 < max (q.num.natAbs : ℝ) (q.den : ℝ) := lt_of_lt_of_le hden_pos (le_max_right _ _)
    have hmax_le : max (q.num.natAbs : ℝ) (q.den : ℝ) ≤ (M : ℝ) := by
      have hexp : max (q.num.natAbs : ℝ) (q.den : ℝ) ≤ Real.exp B := by
        rw [← Real.exp_log hmax_pos]; exact Real.exp_le_exp.mpr hq
      have h1 : Real.exp B ≤ Real.exp (max B 0) := Real.exp_le_exp.mpr (le_max_left _ _)
      have h2 : Real.exp (max B 0) ≤ (M : ℝ) := Nat.le_ceil _
      linarith
    have hnum_le : q.num.natAbs ≤ M := by
      exact_mod_cast le_trans (le_max_left _ _) hmax_le
    have hden_le : q.den ≤ M := by
      exact_mod_cast le_trans (le_max_right _ _) hmax_le
    have hi_lt : (q.num + (M : ℤ)).toNat < 2 * M + 1 := by
      have habs : |q.num| ≤ (M : ℤ) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast hnum_le
      have h1 := (abs_le.mp habs).1
      have h2 := (abs_le.mp habs).2
      omega
    have hnonneg : 0 ≤ q.num + (M : ℤ) := by
      have habs : |q.num| ≤ (M : ℤ) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast hnum_le
      linarith [(abs_le.mp habs).1]
    refine ⟨(⟨(q.num + (M : ℤ)).toNat, hi_lt⟩, ⟨q.den, by omega⟩), Set.mem_univ _, ?_⟩
    dsimp only
    have hnum_eq : (((q.num + (M : ℤ)).toNat : ℕ) : ℤ) - (M : ℤ) = q.num := by omega
    have hnum_q : (((q.num + (M : ℤ)).toNat : ℤ) : ℚ) - ((M : ℤ) : ℚ) = (q.num : ℚ) := by exact_mod_cast hnum_eq
    rw [hnum_q]
    exact q.num_div_den
