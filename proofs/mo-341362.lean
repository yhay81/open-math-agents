import OMAStatements.S_mo_341362
import Mathlib

open OMA.S_mo_341362

theorem OMA.solution : type_of% @OMA.S_mo_341362.main := by
  intro K _ g b x lo₁ hi₁ lo₂ hi₂ c₁ c₂ hg hg0 hb hb1
  have hprime_of_g1 : ∀ y : K, g y = 1 → IsPrimeKnot y := by
    intro y hy
    refine ⟨?_, ?_⟩
    · intro h1
      have : g y = 0 := (hg0 y).mpr h1
      omega
    · intro u v huv
      have hsum : g u + g v = 1 := by
        rw [← hg u v, ← huv, hy]
      rcases (show g u = 0 ∨ g v = 0 by omega) with hu | hv
      · left; exact (hg0 u).mp hu
      · right; exact (hg0 v).mp hv
  have hprime_of_b2 : ∀ y : K, b y = 2 → IsPrimeKnot y := by
    intro y hy
    refine ⟨?_, ?_⟩
    · intro h1
      have : b y = 1 := (hb1 y).2.mpr h1
      omega
    · intro u v huv
      have hu1 : 1 ≤ b u := (hb1 u).1
      have hv1 : 1 ≤ b v := (hb1 v).1
      have hsum : b u + b v - 1 = 2 := by
        rw [← hb u v, ← huv, hy]
      rcases (show b u = 1 ∨ b v = 1 by omega) with hu | hv
      · left; exact (hb1 u).2.mp hu
      · right; exact (hb1 v).2.mp hv
  have hfactor : ∀ n : ℕ, ∀ y : K, g y = n → y ≠ 1 →
      ∃ ps : List K, ps ≠ [] ∧ (∀ p ∈ ps, IsPrimeKnot p) ∧ ps.prod = y := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro y hy hy1
      by_cases hp : IsPrimeKnot y
      · exact ⟨[y], List.cons_ne_nil _ _, by simp [hp], by simp⟩
      · have hnot : ¬ ∀ u v : K, y = u * v → u = 1 ∨ v = 1 := fun hall => hp ⟨hy1, hall⟩
        push_neg at hnot
        rcases hnot with ⟨u, v, huv, hu1, hv1⟩
        have hgu_pos : 0 < g u := Nat.pos_of_ne_zero fun h => hu1 ((hg0 u).mp h)
        have hgv_pos : 0 < g v := Nat.pos_of_ne_zero fun h => hv1 ((hg0 v).mp h)
        have hsum : g u + g v = n := by
          rw [← hg u v, ← huv, hy]
        have hgu_lt : g u < n := by omega
        have hgv_lt : g v < n := by omega
        rcases ih (g u) hgu_lt u rfl hu1 with ⟨ps₁, hne₁, hp₁, hprod₁⟩
        rcases ih (g v) hgv_lt v rfl hv1 with ⟨ps₂, _, hp₂, hprod₂⟩
        refine ⟨ps₁ ++ ps₂, ?_, ?_, ?_⟩
        · intro hnil
          exact hne₁ (List.append_eq_nil_iff.mp hnil).1
        · intro p hp_mem
          rcases List.mem_append.mp hp_mem with hm₁ | hm₂
          · exact hp₁ p hm₁
          · exact hp₂ p hm₂
        · rw [List.prod_append, hprod₁, hprod₂, huv]
  refine ⟨hprime_of_g1 x, hprime_of_b2 x, hfactor (g x) x rfl, ?_, ?_, ?_⟩
  · intro _ _
    simp only [laurentSpan]
    ring
  · refine ⟨by simp [laurentSpan], by simp [laurentSpan], ?_⟩
    intro hc₁ hc₂
    simp only [laurentSpan] at hc₁ hc₂ ⊢
    omega
  · norm_num
