import OMAStatements.S_mo_508651
import Mathlib

open OMA.S_mo_508651

namespace OMA.P_mo_508651

private lemma hOp_single (j : ℝ) (n : ℕ) (r : ℝ) :
    hOp j (Finsupp.single n r) = Finsupp.single n ((j + 2 * (n : ℝ)) * r) := by
  simp [hOp]

private lemma eOp_single (j : ℝ) (n : ℕ) (r : ℝ) :
    eOp j (Finsupp.single n r) = Finsupp.single (n + 1) (raiseCoeff j n * r) := by
  simp [eOp]

private lemma fOp_single_zero (j : ℝ) (r : ℝ) :
    fOp j (Finsupp.single 0 r) = 0 := by
  simp [fOp]

private lemma fOp_single_succ (j : ℝ) (n : ℕ) (r : ℝ) :
    fOp j (Finsupp.single (n + 1) r) = Finsupp.single n (-(raiseCoeff j n) * r) := by
  simp [fOp]

private lemma raiseCoeff_sq {j : ℝ} (hj : 0 < j) (n : ℕ) :
    raiseCoeff j n * raiseCoeff j n = ((n : ℝ) + 1) * ((n : ℝ) + j) := by
  unfold raiseCoeff
  exact Real.mul_self_sqrt (by positivity)

private lemma ip_single_left (n : ℕ) (r : ℝ) (w : ℕ →₀ ℝ) :
    ip (Finsupp.single n r) w = r * w n := by
  unfold ip
  rw [Finsupp.sum_single_index (by simp)]

private lemma ip_add_left (v₁ v₂ w : ℕ →₀ ℝ) :
    ip (v₁ + v₂) w = ip v₁ w + ip v₂ w := by
  unfold ip
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

private lemma ip_add_right (v w₁ w₂ : ℕ →₀ ℝ) :
    ip v (w₁ + w₂) = ip v w₁ + ip v w₂ := by
  unfold ip
  simp only [Finsupp.add_apply, mul_add]
  exact Finsupp.sum_add

end OMA.P_mo_508651

open OMA.P_mo_508651

theorem OMA.solution : type_of% @OMA.S_mo_508651.main := by
  intro j hj
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- [H, E] = 2E
    apply Finsupp.lhom_ext; intro n r
    change hOp j (eOp j (Finsupp.single n r)) - eOp j (hOp j (Finsupp.single n r)) =
      (2 : ℝ) • eOp j (Finsupp.single n r)
    rw [eOp_single, hOp_single, hOp_single, eOp_single, Finsupp.smul_single, smul_eq_mul,
      ← Finsupp.single_sub]
    congr 1; push_cast; ring
  · -- [H, F] = -2F
    apply Finsupp.lhom_ext; intro n r
    cases n with
    | zero =>
      change hOp j (fOp j (Finsupp.single 0 r)) - fOp j (hOp j (Finsupp.single 0 r)) =
        (-2 : ℝ) • fOp j (Finsupp.single 0 r)
      rw [fOp_single_zero, hOp_single, fOp_single_zero, map_zero, sub_self, smul_zero]
    | succ m =>
      change hOp j (fOp j (Finsupp.single (m + 1) r)) - fOp j (hOp j (Finsupp.single (m + 1) r)) =
        (-2 : ℝ) • fOp j (Finsupp.single (m + 1) r)
      rw [fOp_single_succ, hOp_single, hOp_single, fOp_single_succ, Finsupp.smul_single,
        smul_eq_mul, ← Finsupp.single_sub]
      congr 1; push_cast; ring
  · -- [E, F] = H
    apply Finsupp.lhom_ext; intro n r
    cases n with
    | zero =>
      change eOp j (fOp j (Finsupp.single 0 r)) - fOp j (eOp j (Finsupp.single 0 r)) =
        hOp j (Finsupp.single 0 r)
      rw [fOp_single_zero, map_zero, eOp_single, fOp_single_succ, hOp_single, zero_sub,
        ← Finsupp.single_neg]
      congr 1
      have hsq := raiseCoeff_sq hj 0
      push_cast at hsq ⊢
      linear_combination r * hsq
    | succ m =>
      change eOp j (fOp j (Finsupp.single (m + 1) r)) - fOp j (eOp j (Finsupp.single (m + 1) r)) =
        hOp j (Finsupp.single (m + 1) r)
      rw [fOp_single_succ, eOp_single, eOp_single, fOp_single_succ, hOp_single, ← Finsupp.single_sub]
      congr 1
      have hsq1 := raiseCoeff_sq hj m
      have hsq2 := raiseCoeff_sq hj (m + 1)
      push_cast at hsq1 hsq2 ⊢
      linear_combination r * (hsq2 - hsq1)
  · -- Casimir = j² - 2j
    apply Finsupp.lhom_ext; intro n r
    cases n with
    | zero =>
      change hOp j (hOp j (Finsupp.single 0 r)) - (2 : ℝ) • hOp j (Finsupp.single 0 r) +
        (4 : ℝ) • eOp j (fOp j (Finsupp.single 0 r)) =
        (j ^ 2 - 2 * j) • Finsupp.single 0 r
      rw [hOp_single, hOp_single, fOp_single_zero, map_zero, smul_zero, add_zero,
        Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, ← Finsupp.single_sub]
      congr 1; push_cast; ring
    | succ m =>
      change hOp j (hOp j (Finsupp.single (m + 1) r)) - (2 : ℝ) • hOp j (Finsupp.single (m + 1) r) +
        (4 : ℝ) • eOp j (fOp j (Finsupp.single (m + 1) r)) =
        (j ^ 2 - 2 * j) • Finsupp.single (m + 1) r
      rw [hOp_single, hOp_single, fOp_single_succ, eOp_single,
        Finsupp.smul_single, Finsupp.smul_single, Finsupp.smul_single,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, ← Finsupp.single_sub, ← Finsupp.single_add]
      congr 1
      have hsq := raiseCoeff_sq hj m
      push_cast at hsq ⊢
      linear_combination (-4 * r) * hsq
  · -- Raising norm & nonvanishing
    intro n
    have hcpos : 0 < raiseCoeff j n := Real.sqrt_pos.mpr (by positivity)
    refine ⟨?_, ?_, ?_⟩
    · rw [eOp_single, ip_single_left, Finsupp.single_eq_same, mul_one]
      exact raiseCoeff_sq hj n
    · intro h
      rw [eOp_single] at h
      have := congrArg (fun f : ℕ →₀ ℝ => f (n + 1)) h
      simp at this
      linarith
    · intro h
      rw [fOp_single_succ] at h
      have := congrArg (fun f : ℕ →₀ ℝ => f n) h
      simp at this
      linarith
  · exact fOp_single_zero j 1
  · intro m n hne
    rw [ip_single_left, Finsupp.single_eq_of_ne hne, mul_zero]
  · intro v w
    constructor
    · induction v using Finsupp.induction_linear with
      | zero => simp [ip]
      | add v₁ v₂ ih1 ih2 =>
        rw [map_add, ip_add_left, ip_add_left, ih1, ih2]; ring
      | single n r =>
        rw [eOp_single, ip_single_left]
        induction w using Finsupp.induction_linear with
        | zero => simp [ip]
        | add w₁ w₂ ih1 ih2 =>
          rw [Finsupp.add_apply, mul_add, (fOp j).map_add, ip_add_right, ih1, ih2]; ring
        | single m s =>
          rw [ip_single_left]
          cases m with
          | zero =>
            rw [fOp_single_zero, Finsupp.single_eq_of_ne (Nat.succ_ne_zero n)]
            simp
          | succ k =>
            rw [fOp_single_succ, Finsupp.single_apply, Finsupp.single_apply]
            by_cases hnk : n = k
            · subst hnk; simp; ring
            · simp [Ne.symm hnk]
    · induction v using Finsupp.induction_linear with
      | zero => simp [ip]
      | add v₁ v₂ ih1 ih2 =>
        rw [map_add, ip_add_left, ip_add_left, ih1, ih2]
      | single n r =>
        rw [hOp_single, ip_single_left]
        induction w using Finsupp.induction_linear with
        | zero => simp [ip]
        | add w₁ w₂ ih1 ih2 =>
          rw [Finsupp.add_apply, mul_add, (hOp j).map_add, ip_add_right, ih1, ih2]
        | single m s =>
          rw [hOp_single, ip_single_left, Finsupp.single_apply, Finsupp.single_apply]
          by_cases hnm : n = m
          · subst hnm; simp; ring
          · simp [Ne.symm hnm]