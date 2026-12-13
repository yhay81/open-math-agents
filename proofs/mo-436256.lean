import OMAStatements.S_mo_436256
import Mathlib.Tactic.Ring

open scoped RealInnerProductSpace

private lemma norm_sum_smul_sq {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (ε : Fin n → ℝ) (d : Fin n → H) :
    ‖∑ i, ε i • d i‖ ^ 2 = ∑ i, ∑ j, ε i * ε j * ⟪d i, d j⟫ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_left, inner_smul_right, conj_trivial]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_436256.main := by
  intro H _ _ n ε hε
  constructor
  · intro d horth
    have hcalc : ∀ (s : Fin n → ℝ), (∀ i, (s i) ^ 2 = 1) →
        ‖∑ i, s i • d i‖ ^ 2 = ∑ i, ‖d i‖ ^ 2 := fun s hs => by
      rw [norm_sum_smul_sq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [real_inner_self_eq_norm_sq, ← sq, hs i, one_mul]
      · intro j _ hji
        rw [horth i j hji.symm, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h1 := hcalc ε hε
    have h2 := hcalc (fun _ => 1) (fun _ => by norm_num)
    simp only [one_smul] at h2
    exact ⟨h1, h1.trans h2.symm⟩
  · intro m p d horth
    have hcalc : ∀ (s : Fin n → ℝ), (∀ i, (s i) ^ 2 = 1) →
        ∑ ω, p ω * ‖∑ i, s i • d i ω‖ ^ 2 = ∑ i, ∑ ω, p ω * ‖d i ω‖ ^ 2 := fun s hs => by
      simp_rw [norm_sum_smul_sq, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun ω _ => ?_
        rw [real_inner_self_eq_norm_sq]
        have hsi : s i * s i = 1 := by rw [← sq, hs i]
        calc p ω * (s i * s i * ‖d i ω‖ ^ 2) = p ω * (1 * ‖d i ω‖ ^ 2) := by rw [hsi]
          _ = p ω * ‖d i ω‖ ^ 2 := by ring
      · intro j _ hji
        have hpull : ∑ ω, p ω * (s i * s j * ⟪d i ω, d j ω⟫) =
            s i * s j * ∑ ω, p ω * ⟪d i ω, d j ω⟫ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ => by ring
        rw [hpull, horth i j hji.symm, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h1 := hcalc ε hε
    have h2 := hcalc (fun _ => 1) (fun _ => by norm_num)
    simp only [one_smul] at h2
    exact h1.trans h2.symm
