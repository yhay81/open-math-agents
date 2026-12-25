import OMAStatements.S_mo_435725
import Mathlib

open OMA.S_mo_435725 in
theorem OMA.solution : type_of% @OMA.S_mo_435725.main := by
  intro V _ D hD p hp U u v hgap σ hU
  classical
  have hsum_p : ∑ x : V, p (σ x) = ∑ x : V, p x :=
    Equiv.sum_comp σ p
  have haux : ∀ a b : V, D a b = D u v → p a + p b = p u + p v → σ a ≠ b := by
    intro a b hDab hpab hσ
    have hlow : D a b + ∑ x ∈ Finset.univ.erase a, (p x + p (σ x)) ≤ ∑ x : V, D x (σ x) := by
      have h1 : ∑ x : V, D x (σ x) = D a (σ a) + ∑ x ∈ Finset.univ.erase a, D x (σ x) :=
        (Finset.add_sum_erase Finset.univ (fun x => D x (σ x)) (Finset.mem_univ a)).symm
      rw [h1, hσ]
      have h2 : ∑ x ∈ Finset.univ.erase a, (p x + p (σ x)) ≤
          ∑ x ∈ Finset.univ.erase a, D x (σ x) :=
        Finset.sum_le_sum fun x _ => hp x (σ x)
      linarith
    have htot : ∑ x : V, (p x + p (σ x)) = 2 * ∑ x : V, p x := by
      rw [Finset.sum_add_distrib, hsum_p]; ring
    have herase : ∑ x ∈ Finset.univ.erase a, (p x + p (σ x)) =
        2 * (∑ x : V, p x) - (p a + p (σ a)) := by
      have h1 : ∑ x : V, (p x + p (σ x)) = (p a + p (σ a)) + ∑ x ∈ Finset.univ.erase a, (p x + p (σ x)) :=
        (Finset.add_sum_erase Finset.univ (fun x => p x + p (σ x)) (Finset.mem_univ a)).symm
      linarith
    rw [herase, hσ, hDab, hpab] at hlow
    linarith
  exact ⟨haux u v rfl rfl, haux v u (hD v u) (add_comm _ _)⟩
