import OMAStatements.S_mo_476159
import Mathlib.Tactic.Linarith

open OMA.S_mo_476159

private lemma switchDiff_eq_sigma' {σ σ' x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    switchDiff σ σ' x = σ' := by
  unfold switchDiff
  rw [if_neg (not_lt.mpr h1), if_pos h0]

private lemma switchDiff_eq_sigma {σ σ' x : ℝ} (h1 : 1 < x) :
    switchDiff σ σ' x = σ := by
  unfold switchDiff
  rw [if_pos h1]

private lemma sum_eq_zero_of_le_one (σ σ' : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx0 : 0 < x 0) (hmono : StrictMono x) (hlast : x (Fin.last n) ≤ 1) :
    (∑ k : Fin n, |switchDiff σ σ' (x k.succ) - switchDiff σ σ' (x k.castSucc)|) = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  have h1 : 0 < x k.castSucc := lt_of_lt_of_le hx0 (hmono.monotone (Fin.zero_le _))
  have h2 : 0 < x k.succ := lt_of_lt_of_le hx0 (hmono.monotone (Fin.zero_le _))
  have h3 : x k.castSucc ≤ 1 := le_trans (hmono.monotone (Fin.le_last _)) hlast
  have h4 : x k.succ ≤ 1 := le_trans (hmono.monotone (Fin.le_last _)) hlast
  rw [switchDiff_eq_sigma' h2 h4, switchDiff_eq_sigma' h1 h3, sub_self, abs_zero]

private lemma tv_aux (σ σ' : ℝ) :
    ∀ (n : ℕ) (x : Fin (n + 1) → ℝ),
      0 < x 0 → StrictMono x →
      (∑ k : Fin n, |switchDiff σ σ' (x k.succ) - switchDiff σ σ' (x k.castSucc)|) ≤ |σ - σ'| ∧
      (x 0 ≤ 1 → 1 < x (Fin.last n) →
        (∑ k : Fin n, |switchDiff σ σ' (x k.succ) - switchDiff σ σ' (x k.castSucc)|) = |σ - σ'|) := by
  intro n
  induction n with
  | zero =>
    intro x _ _
    constructor
    · simp [abs_nonneg]
    · intro h0 h1
      have : Fin.last 0 = 0 := rfl
      rw [this] at h1
      linarith
  | succ n ih =>
    intro x hx0 hmono
    let x' : Fin (n + 1) → ℝ := fun i => x i.castSucc
    have hx'0 : 0 < x' 0 := hx0
    have hmono' : StrictMono x' := fun i j hij => hmono (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hsplit :
        (∑ k : Fin (n + 1), |switchDiff σ σ' (x k.succ) - switchDiff σ σ' (x k.castSucc)|) =
        (∑ k : Fin n, |switchDiff σ σ' (x' k.succ) - switchDiff σ σ' (x' k.castSucc)|) +
          |switchDiff σ σ' (x (Fin.last (n + 1))) - switchDiff σ σ' (x' (Fin.last n))| := by
      rw [Fin.sum_univ_castSucc]
      rfl
    rw [hsplit]
    obtain ⟨ih_le, ih_eq⟩ := ih x' hx'0 hmono'
    by_cases hprev : 1 < x' (Fin.last n)
    · have hcur : 1 < x (Fin.last (n + 1)) :=
        lt_trans hprev (hmono (Fin.castSucc_lt_last (Fin.last n)))
      rw [switchDiff_eq_sigma hcur, switchDiff_eq_sigma hprev, sub_self, abs_zero, add_zero]
      exact ⟨ih_le, fun h0 _ => ih_eq h0 hprev⟩
    · have hprev_le : x' (Fin.last n) ≤ 1 := not_lt.mp hprev
      rw [sum_eq_zero_of_le_one σ σ' x' hx'0 hmono' hprev_le, zero_add]
      have hprev_pos : 0 < x' (Fin.last n) := lt_of_lt_of_le hx'0 (hmono'.monotone (Fin.zero_le _))
      by_cases hcur : 1 < x (Fin.last (n + 1))
      · rw [switchDiff_eq_sigma hcur, switchDiff_eq_sigma' hprev_pos hprev_le]
        exact ⟨le_rfl, fun _ _ => rfl⟩
      · have hcur_le : x (Fin.last (n + 1)) ≤ 1 := not_lt.mp hcur
        have hcur_pos : 0 < x (Fin.last (n + 1)) :=
          lt_of_lt_of_le hx0 (hmono.monotone (Fin.zero_le _))
        rw [switchDiff_eq_sigma' hcur_pos hcur_le, switchDiff_eq_sigma' hprev_pos hprev_le,
          sub_self, abs_zero]
        exact ⟨abs_nonneg _, fun _ hcontra => absurd hcontra hcur⟩

theorem OMA.solution : type_of% @OMA.S_mo_476159.main := by
  intro σ σ' hσ hσ'
  refine ⟨⟨lt_min hσ hσ', ?_⟩, ?_, tv_aux σ σ'⟩
  · intro x hx
    unfold switchDiff
    split_ifs
    · exact ⟨min_le_left σ σ', le_max_left σ σ'⟩
    · exact ⟨min_le_right σ σ', le_max_right σ σ'⟩
  · intro x hx
    unfold switchDiff
    rw [if_neg (by linarith), if_neg (not_lt.mpr hx)]
