import OMAStatements.S_mo_404890
import Mathlib

namespace OMA.P_mo_404890

open OMA.S_mo_404890

lemma toomStep_tri {s : ℤ × ℤ → Bool} {L B R : ℤ} (h : suppInTri s L B R) :
    suppInTri (toomStep s) L B (R - 1) := by
  intro ⟨x, y⟩ htrue
  unfold toomStep maj3 at htrue
  have hcases : (s (x, y) = true ∧ s (x, y + 1) = true) ∨
      (s (x, y + 1) = true ∧ s (x + 1, y) = true) ∨
      (s (x, y) = true ∧ s (x + 1, y) = true) := by
    revert htrue
    cases s (x, y) <;> cases s (x, y + 1) <;> cases s (x + 1, y) <;> decide
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := h (x, y) h1; have := h (x, y + 1) h2; dsimp only at *; omega
  · have := h (x, y + 1) h1; have := h (x + 1, y) h2; dsimp only at *; omega
  · have := h (x, y) h1; have := h (x + 1, y) h2; dsimp only at *; omega

lemma toomStep_iter_tri (t : ℕ) {s : ℤ × ℤ → Bool} {L B R : ℤ} (h : suppInTri s L B R) :
    suppInTri (toomStep^[t] s) L B (R - t) := by
  induction t generalizing s R with
  | zero => simpa using h
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    have h1 := ih (toomStep_tri h)
    simpa [show R - 1 - (t : ℤ) = R - ((t + 1 : ℕ) : ℤ) by push_cast; omega] using h1

lemma maj1Step_block {u : ℤ → Bool} {p q : ℤ} (hpq : p < q)
    (hu : ∀ x, p ≤ x → x ≤ q → u x = true) :
    ∀ x, p ≤ x → x ≤ q → maj1Step u x = true := by
  intro x hpx hxq
  unfold maj1Step maj3
  by_cases hx : x = p
  · subst hx
    rw [hu x (le_refl _) (le_of_lt hpq), hu (x + 1) (by omega) (by omega)]
    cases u (x - 1) <;> rfl
  · rw [hu (x - 1) (by omega) (by omega), hu x hpx hxq]
    cases u (x + 1) <;> rfl

end OMA.P_mo_404890

open OMA.P_mo_404890 OMA.S_mo_404890 in
theorem OMA.solution : type_of% @OMA.S_mo_404890.main := by
  intro a b c a' b' c' s s' u L B R t p q
  refine ⟨by revert a b c; decide, by revert a b c a' b' c'; decide,
    fun h => toomStep_iter_tri t h, ?_, ?_, ?_, ?_, ?_⟩
  · intro h hlt
    funext x
    cases hx : toomStep^[t] s x
    · rfl
    · have := toomStep_iter_tri t h x hx
      omega
  · intro hle x hx
    unfold toomStep at hx ⊢
    revert hx
    have h1 := hle x
    have h2 := hle (x.1, x.2 + 1)
    have h3 := hle (x.1 + 1, x.2)
    cases hcx : s x <;> cases hcn : s (x.1, x.2 + 1) <;> cases hce : s (x.1 + 1, x.2) <;>
      cases hdx : s' x <;> cases hdn : s' (x.1, x.2 + 1) <;> cases hde : s' (x.1 + 1, x.2) <;>
      simp_all [maj3]
  · intro hpq hu
    induction t with
    | zero => simpa using hu
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact maj1Step_block hpq ih
  · intro hpq
    funext x
    unfold maj1Step segInd maj3
    by_cases h1 : p ≤ x - 1 ∧ x - 1 ≤ q <;>
      by_cases h2 : p ≤ x ∧ x ≤ q <;>
      by_cases h3 : p ≤ x + 1 ∧ x + 1 ≤ q <;>
      simp only [h1, h2, h3, decide_true, decide_false] <;> first | rfl | omega
  · funext x
    unfold maj1Step segInd maj3
    by_cases h1 : p ≤ x - 1 ∧ x - 1 ≤ p <;>
      by_cases h2 : p ≤ x ∧ x ≤ p <;>
      by_cases h3 : p ≤ x + 1 ∧ x + 1 ≤ p <;>
      simp only [h1, h2, h3, decide_true, decide_false] <;> first | rfl | omega
