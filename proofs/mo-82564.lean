import OMAStatements.S_mo_82564
import Mathlib

private def isSup (r : ℕ) (p q : ℤ) : Bool :=
  (r == 2) && (((p == 1) && (q == 1)) || ((p == 3) && (q == 0)))

private def E82564 : ℕ → ℤ → ℤ → Type
  | r, p, q => if isSup r p q = true then ZMod 2 else PUnit

private def G82564 : ∀ (b : Bool), AddCommGroup (if b = true then ZMod 2 else PUnit)
  | true => inferInstanceAs (AddCommGroup (ZMod 2))
  | false => inferInstanceAs (AddCommGroup PUnit)

theorem OMA.solution : type_of% @OMA.S_mo_82564.main := by
  constructor
  · intro n E _ hstep hbase r p q hr hpq
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases h2 : 2 ≤ r
      · exact hstep r p q h2 (ih h2)
      · have hr2 : r + 1 = 2 := by omega
        rw [hr2]
        exact hbase p q hpq
  · let inst : ∀ r p q, AddCommGroup (E82564 r p q) := fun r p q ↦ G82564 (isSup r p q)
    have h11 : isSup 2 1 1 = true := by decide
    have h30 : isSup 2 3 0 = true := by decide
    have heq11 : (⟨E82564 2 1 1, inst 2 1 1⟩ : Σ T : Type, AddCommGroup T) = ⟨ZMod 2, inferInstanceAs (AddCommGroup (ZMod 2))⟩ := by
      change (⟨if isSup 2 1 1 = true then ZMod 2 else PUnit, G82564 (isSup 2 1 1)⟩ : Σ T : Type, AddCommGroup T) = _
      rw [h11]; rfl
    have heq30 : (⟨E82564 2 3 0, inst 2 3 0⟩ : Σ T : Type, AddCommGroup T) = ⟨ZMod 2, inferInstanceAs (AddCommGroup (ZMod 2))⟩ := by
      change (⟨if isSup 2 3 0 = true then ZMod 2 else PUnit, G82564 (isSup 2 3 0)⟩ : Σ T : Type, AddCommGroup T) = _
      rw [h30]; rfl
    have haux : ∀ (p q : Σ T : Type, AddCommGroup T),
        p = ⟨ZMod 2, inferInstanceAs (AddCommGroup (ZMod 2))⟩ →
        q = ⟨ZMod 2, inferInstanceAs (AddCommGroup (ZMod 2))⟩ →
        ∃ (f : @AddMonoidHom p.1 q.1 p.2.toAddZero q.2.toAddZero), Function.Bijective f ∧ Nontrivial p.1 := by
      rintro p q hp hq
      rw [hp, hq]
      exact ⟨AddMonoidHom.id (ZMod 2), Function.bijective_id, inferInstanceAs (Nontrivial (ZMod 2))⟩
    obtain ⟨d2, hbij, hnt⟩ := haux ⟨E82564 2 1 1, inst 2 1 1⟩ ⟨E82564 2 3 0, inst 2 3 0⟩ heq11 heq30
    refine ⟨E82564, inst, d2, hbij, hnt, ?_⟩
    intro r p q hr
    have hfalse : isSup r p q = false := by
      unfold isSup
      have hne : r ≠ 2 := by omega
      simp [hne]
    change Subsingleton (if isSup r p q = true then ZMod 2 else PUnit)
    rw [hfalse]
    exact inferInstanceAs (Subsingleton PUnit)
