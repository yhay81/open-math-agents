import OMAStatements.S_mo_403372
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_403372.main := by
  intro p q _ _ hpq a b c d hab hcd
  let e : ZMod (p * q) ≃ ZMod p × ZMod q := (ZMod.chineseRemainder hpq).toEquiv
  have hcard : (OMA.S_mo_403372.survivors p q hpq a b c d).card =
      ((Finset.univ.erase a |>.erase b) ×ˢ (Finset.univ.erase c |>.erase d)).card := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      simp only [OMA.S_mo_403372.survivors, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨⟨hx.2.1, hx.1⟩, ⟨hx.2.2.2, hx.2.2.1⟩⟩
    · intro x₁ _ x₂ _ h; exact e.injective h
    · intro y hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true] at hy
      simp only [OMA.S_mo_403372.survivors, Finset.mem_filter, Finset.mem_univ, true_and]
      change (e (e.symm y)).1 ≠ a ∧ (e (e.symm y)).1 ≠ b ∧ (e (e.symm y)).2 ≠ c ∧ (e (e.symm y)).2 ≠ d
      rw [e.apply_symm_apply]
      exact ⟨hy.1.2, hy.1.1, hy.2.2, hy.2.1⟩
  rw [hcard, Finset.card_product]
  have hcp : ((Finset.univ : Finset (ZMod p)).erase a |>.erase b).card = p - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, ZMod.card]
    omega
  have hcq : ((Finset.univ : Finset (ZMod q)).erase c |>.erase d).card = q - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hcd.symm, Finset.mem_univ d⟩),
        Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, ZMod.card]
    omega
  rw [hcp, hcq]
