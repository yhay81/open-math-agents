import OMAStatements.S_mo_408304
import Mathlib

open OMA.S_mo_408304

theorem OMA.solution : type_of% @OMA.S_mo_408304.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M _ N rev h
    refine ⟨?_, ?_, ?_⟩
    · intro x₁ x₂ y₁ y₂ hx hy
      change (x₁ + y₁) + rev (x₂ + y₂) ∈ N
      rw [map_add, show (x₁ + y₁) + (rev x₂ + rev y₂) = (x₁ + rev x₂) + (y₁ + rev y₂) by abel]
      exact N.add_mem hx hy
    · intro x
      change x + rev 0 ∈ N ↔ x ∈ N
      rw [map_zero, add_zero]
    · intro x
      change (x + rev x) + rev 0 ∈ N
      rw [map_zero, add_zero]
      exact h.2.1 x
  · intro S T _ _ NS revS hS NT revT hT F hrev hpres
    have hmap : ∀ x y, cobordRel NS revS x y → cobordRel NT revT (F x) (F y) := by
      intro x y hxy
      change F x + revT (F y) ∈ NT
      rw [← hrev y, ← map_add]
      exact hpres _ hxy
    refine ⟨hmap, ?_⟩
    intro hsurj hrefl
    let φ : Quotient (cobordSetoid NS revS hS) → Quotient (cobordSetoid NT revT hT) :=
      Quotient.lift (fun x => Quotient.mk _ (F x)) (fun x y hxy => Quotient.sound (hmap x y hxy))
    refine ⟨φ, ⟨?_, ?_⟩, fun _ => rfl, fun x y => by change Quotient.mk _ (F (x + y)) = _; rw [map_add]⟩
    · intro a b hab
      obtain ⟨x, rfl⟩ := Quotient.exists_rep a
      obtain ⟨y, rfl⟩ := Quotient.exists_rep b
      have hrel : cobordRel NT revT (F x) (F y) := Quotient.exact hab
      change F x + revT (F y) ∈ NT at hrel
      rw [← hrev y, ← map_add] at hrel
      exact Quotient.sound (hrefl _ hrel)
    · intro b
      obtain ⟨t, rfl⟩ := Quotient.exists_rep b
      obtain ⟨s, rfl⟩ := hsurj t
      exact ⟨Quotient.mk _ s, rfl⟩
  · let toZ : Bordism0 → ℤ :=
      Quotient.lift (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))
        (fun p q h => by
          change p.1 + q.2 = p.2 + q.1 at h
          omega)
    refine ⟨{
      toFun := toZ
      invFun := fun z =>
        if 0 ≤ z then Quotient.mk _ (z.toNat, 0) else Quotient.mk _ (0, (-z).toNat)
      left_inv := fun x => by
        obtain ⟨⟨a, b⟩, rfl⟩ := Quotient.exists_rep x
        change (if 0 ≤ (a : ℤ) - (b : ℤ) then
            Quotient.mk _ (((a : ℤ) - (b : ℤ)).toNat, 0)
          else
            Quotient.mk _ (0, (-((a : ℤ) - (b : ℤ))).toNat)) =
          Quotient.mk (cobordSetoid diagSub swapRev diagBordismSystem) (a, b)
        by_cases h : 0 ≤ (a : ℤ) - (b : ℤ)
        · rw [if_pos h]
          apply Quotient.sound
          change ((a : ℤ) - (b : ℤ)).toNat + b = 0 + a
          omega
        · rw [if_neg h]
          apply Quotient.sound
          change 0 + b = (-((a : ℤ) - (b : ℤ))).toNat + a
          omega
      right_inv := fun z => by
        by_cases h : 0 ≤ z
        · simp only [h]
          change ((z.toNat : ℤ) - (0 : ℕ)) = z
          omega
        · simp only [h]
          change ((0 : ℕ) : ℤ) - ((-z).toNat : ℤ) = z
          omega
      map_add' := fun x y => by
        obtain ⟨⟨a, b⟩, rfl⟩ := Quotient.exists_rep x
        obtain ⟨⟨c, d⟩, rfl⟩ := Quotient.exists_rep y
        change ((a + c : ℕ) : ℤ) - ((b + d : ℕ) : ℤ) =
          ((a : ℤ) - (b : ℤ)) + ((c : ℤ) - (d : ℤ))
        push_cast; ring }⟩