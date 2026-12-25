import OMAStatements.S_mo_327057
import Mathlib

open OMA.S_mo_327057

theorem OMA.solution : type_of% @OMA.S_mo_327057.main := by
  intro N
  have hind : ∀ P : Fin (N + 1) → Prop, P 0 →
      (∀ k : Fin N, P k.castSucc → P k.succ) → ∀ x : Fin (N + 1), P x := by
    intro P h0 hstep x
    exact Fin.induction h0 hstep x
  refine ⟨?_, hind, ?_, ?_, ?_⟩
  · intro x
    refine ⟨Fin.zero_le x, Fin.le_last x, fun hne => ?_⟩
    have hlt : x.val < N := by
      have hle : x.val ≤ N := Nat.le_of_lt_succ x.isLt
      have hne' : x.val ≠ N := fun h => hne (Fin.ext h)
      omega
    refine ⟨⟨x.val + 1, by omega⟩, ?_, ?_⟩
    · show x.val < x.val + 1; omega
    · intro z hxz
      show x.val + 1 ≤ z.val
      have : x.val < z.val := hxz
      omega
  · intro P hex
    by_contra hno
    push Not at hno
    have hQ : ∀ x : Fin (N + 1), ∀ y : Fin (N + 1), y ≤ x → ¬ P y := by
      refine hind (fun x => ∀ y : Fin (N + 1), y ≤ x → ¬ P y) ?_ ?_
      · intro y hy hp
        have heq : y = 0 := le_antisymm hy (Fin.zero_le y)
        subst heq
        obtain ⟨z, hz, hlt⟩ := hno 0 hp
        exact not_le_of_gt hlt (Fin.zero_le z)
      · intro k ih y hy hp
        by_cases hyl : y = k.succ
        · subst hyl
          obtain ⟨z, hz, hlt⟩ := hno k.succ hp
          have hzk : z ≤ k.castSucc := by
            show z.val ≤ k.val
            have : z.val < k.val + 1 := hlt
            omega
          exact ih z hzk hz
        · have hyk : y ≤ k.castSucc := by
            show y.val ≤ k.val
            have hle : y.val ≤ k.val + 1 := hy
            have hne : y.val ≠ k.val + 1 := fun h => hyl (Fin.ext h)
            omega
          exact ih y hyk hp
    obtain ⟨x, hx⟩ := hex
    exact hQ x x le_rfl hx
  · intro x y y₁ y₂ z z₁ z₂
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h1 h2; unfold addRel at h1 h2; exact Fin.ext (by omega)
    · unfold addRel; omega
    · intro h1 h2; unfold addRel at h1 h2; exact Fin.ext (by omega)
    · unfold addRel; simp
  · intro hN ⟨z, hz⟩
    unfold addRel at hz
    simp only [Fin.val_last] at hz
    omega
