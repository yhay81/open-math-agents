import OMAStatements.S_mo_515218
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_515218.main := by
  intro K A _ _ _ ν D c
  have hmin_add : ∀ x y : WithTop ℤ, min x y + c = min (x + c) (y + c) := by
    intro x y
    rcases le_total x y with h | h
    · rw [min_eq_left h, min_eq_left (add_le_add h le_rfl)]
    · rw [min_eq_right h, min_eq_right (add_le_add h le_rfl)]
  have hmul : ∀ f g : A, ν f ≤ ν (D f) + c → ν g ≤ ν (D g) + c →
      ν (f * g) ≤ ν (D (f * g)) + c := by
    intro f g hf hg
    have hle1 : ν (f * g) ≤ ν (f * D g) + c := by
      rw [ν.map_mul, ν.map_mul, add_assoc]; exact add_le_add le_rfl hg
    have hle2 : ν (f * g) ≤ ν (g * D f) + c := by
      rw [mul_comm f g, ν.map_mul, ν.map_mul, add_assoc]; exact add_le_add le_rfl hf
    have hmin : min (ν (f * D g)) (ν (g * D f)) + c ≤ ν (D (f * g)) + c := by
      refine add_le_add ?_ le_rfl
      rw [D.leibniz]
      simp only [smul_eq_mul]
      exact ν.map_add _ _
    have hle_min : ν (f * g) ≤ min (ν (f * D g)) (ν (g * D f)) + c := by
      rw [hmin_add]
      exact le_min hle1 hle2
    exact le_trans hle_min hmin
  refine ⟨hmul, ?_, ?_⟩
  · intro n f hn hf
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => simpa using hf
      | succ k =>
        rw [pow_succ]
        exact hmul (f ^ (k + 1)) f (ih (by omega)) hf
  · intro f g hf hg
    have hmin : min (ν (D f)) (ν (D g)) + c ≤ ν (D (f + g)) + c := by
      refine add_le_add ?_ le_rfl
      rw [map_add]
      exact ν.map_add _ _
    have h1 : min (ν f) (ν g) ≤ min (ν (D f)) (ν (D g)) + c := by
      rw [hmin_add]
      exact min_le_min hf hg
    exact le_trans h1 hmin
