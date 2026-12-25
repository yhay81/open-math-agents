import OMAStatements.S_mo_96347
import Mathlib

open OMA.S_mo_96347

theorem OMA.solution : type_of% @OMA.S_mo_96347.main := by
  intro p hp hp' n
  have h1p : 0 < 1 - p := by linarith
  have hpos : ∀ k, ∀ x ∈ weights p k, 0 < x := by
    intro k
    induction k with
    | zero => intro x hx; simp [weights] at hx; subst hx; norm_num
    | succ k ih =>
      intro x hx
      simp only [weights, List.mem_append, List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · exact mul_pos h1p (ih y hy)
      · exact mul_pos hp (ih y hy)
  have hent_app : ∀ xs ys : List ℝ, entropy (xs ++ ys) = entropy xs + entropy ys := by
    intro xs ys
    induction xs with
    | nil => simp [entropy]
    | cons x xs ih => simp [entropy, ih, add_assoc]
  have hent_map : ∀ (c : ℝ) (xs : List ℝ), 0 < c → (∀ x ∈ xs, 0 < x) →
      entropy (xs.map (c * ·)) = c * entropy xs - c * Real.log c * xs.sum := by
    intro c xs hc hxs
    induction xs with
    | nil => simp [entropy]
    | cons x xs ih =>
      have hx : 0 < x := hxs x (by simp)
      have ih' := ih fun y hy => hxs y (by simp [hy])
      simp only [List.map_cons, entropy, List.sum_cons, ih']
      rw [Real.log_mul (ne_of_gt hc) (ne_of_gt hx)]
      ring
  have hsum_map : ∀ (c : ℝ) (xs : List ℝ), (xs.map (c * ·)).sum = c * xs.sum := by
    intro c xs; induction xs with
    | nil => simp
    | cons x xs ih => simp [ih, mul_add]
  have hsum : ∀ k, (weights p k).sum = 1 := by
    intro k
    induction k with
    | zero => simp [weights]
    | succ k ih =>
      simp only [weights, List.sum_append, hsum_map, ih]
      ring
  refine ⟨hsum n, ?_⟩
  induction n with
  | zero => simp [weights, entropy]
  | succ k ih =>
    simp only [weights, hent_app,
      hent_map (1 - p) (weights p k) h1p (hpos k),
      hent_map p (weights p k) hp (hpos k),
      ih, hsum k]
    push_cast
    ring
