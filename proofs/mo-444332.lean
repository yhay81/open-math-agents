import OMAStatements.S_mo_444332
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Submodule.Lattice

theorem OMA.solution : type_of% @OMA.S_mo_444332.main := by
  constructor
  · intro k _ E _ _ d hsub hiso
    have hsub_ge : ∀ r : ℕ, 2 ≤ r → ∀ p q : ℤ,
        Subsingleton (E 2 p q) → Subsingleton (E r p q) := by
      intro r hr p q h2
      induction r with
      | zero => omega
      | succ r ih =>
        by_cases h2r : r = 1
        · subst h2r; exact h2
        · exact hsub r p q (ih (by omega))
    have hstab : (∀ r : ℕ, 2 ≤ r → ∀ p q : ℤ, d r p q = 0) →
        ∀ r : ℕ, 2 ≤ r → ∀ p q : ℤ, Nonempty (E r p q ≃ₗ[k] E 2 p q) := by
      intro hd0 r hr p q
      induction r with
      | zero => omega
      | succ r ih =>
        by_cases h2r : r = 1
        · subst h2r
          exact ⟨LinearEquiv.refl k (E 2 p q)⟩
        · have hr2 : 2 ≤ r := by omega
          obtain ⟨e1⟩ := hiso r p q (hd0 r hr2 p q) (fun x => by rw [hd0 r hr2]; rfl)
          obtain ⟨e2⟩ := ih hr2
          exact ⟨e1.trans e2⟩
    constructor
    · rintro ⟨q₀, hq₀⟩
      have hd0 : ∀ r : ℕ, 2 ≤ r → ∀ p q : ℤ, d r p q = 0 := by
        intro r hr p q
        by_cases hq : q = q₀
        · have hne : q - (r : ℤ) + 1 ≠ q₀ := by omega
          have : Subsingleton (E r (p + r) (q - r + 1)) := hsub_ge r hr _ _ (hq₀ _ _ hne)
          ext x
          exact Subsingleton.elim _ _
        · have : Subsingleton (E r p q) := hsub_ge r hr _ _ (hq₀ _ _ hq)
          ext x
          have hx : x = 0 := Subsingleton.elim x 0
          rw [hx, map_zero, LinearMap.zero_apply]
      exact ⟨hd0, hstab hd0⟩
    · rintro ⟨p₀, hp₀⟩
      have hd0 : ∀ r : ℕ, 2 ≤ r → ∀ p q : ℤ, d r p q = 0 := by
        intro r hr p q
        by_cases hp : p = p₀ ∨ p = p₀ + 1
        · have hne1 : p + (r : ℤ) ≠ p₀ := by omega
          have hne2 : p + (r : ℤ) ≠ p₀ + 1 := by omega
          have : Subsingleton (E r (p + r) (q - r + 1)) := hsub_ge r hr _ _ (hp₀ _ _ hne1 hne2)
          ext x
          exact Subsingleton.elim _ _
        · push Not at hp
          have : Subsingleton (E r p q) := hsub_ge r hr _ _ (hp₀ _ _ hp.1 hp.2)
          ext x
          have hx : x = 0 := Subsingleton.elim x 0
          rw [hx, map_zero, LinearMap.zero_apply]
      exact ⟨hd0, hstab hd0⟩
  · intro k _
    let P : ℕ → ℤ → ℤ → Prop := fun r p q =>
      r = 2 ∧ ((p = 0 ∧ q = 1) ∨ (p = 2 ∧ q = 0))
    let S : ℕ → ℤ → ℤ → Submodule k k := fun r p q =>
      if P r p q then ⊤ else ⊥
    let E : ℕ → ℤ → ℤ → Type := fun r p q => ↥(S r p q)
    let d : ∀ r p q, E r p q →ₗ[k] E r (p + r) (q - r + 1) := fun r p q =>
      if h : r = 2 ∧ p = 0 ∧ q = 1 then
        match r, p, q, h with
        | _, _, _, ⟨rfl, rfl, rfl⟩ =>
          { toFun := fun x => ⟨x.1, by simp [S, P]⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
      else 0
    refine ⟨E, fun r p q => inferInstance, fun r p q => inferInstance, d, ?_, ?_⟩
    · intro r p q hbound
      have hnot : ¬ P r p q := by dsimp only [P]; omega
      have hS : S r p q = ⊥ := if_neg hnot
      refine ⟨fun x y => Subtype.ext ?_⟩
      have hx : x.1 ∈ (⊥ : Submodule k k) := hS ▸ x.2
      have hy : y.1 ∈ (⊥ : Submodule k k) := hS ▸ y.2
      rw [Submodule.mem_bot] at hx hy
      exact hx.trans hy.symm
    · intro hzero
      let x₀ : E 2 0 1 := ⟨1, by simp [S, P]⟩
      have h1 : (d 2 0 1 x₀).1 = 0 := by
        rw [hzero]
        rfl
      have h2 : (d 2 0 1 x₀).1 = 1 := by
        dsimp only [d]
        rw [dif_pos ⟨rfl, rfl, rfl⟩]
        rfl
      exact one_ne_zero (h2.symm.trans h1)
