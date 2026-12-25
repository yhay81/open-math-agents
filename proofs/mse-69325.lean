import OMAStatements.S_mse_69325
import Mathlib

open OMA.S_mse_69325

theorem OMA.solution : type_of% @OMA.S_mse_69325.main := by
  constructor
  · let g : Option (ZMod 5) → Golfer → ZMod 5
      | none, p => p.1
      | some m, p => p.2 - m * p.1
    refine ⟨g, ?_, ?_⟩
    · intro d b
      cases d with
      | none =>
        have h : (Finset.univ.filter fun p : Golfer => p.1 = b) =
            (Finset.univ : Finset (ZMod 5)).image (fun y => (b, y)) := by
          ext ⟨x, y⟩; simp [eq_comm]
        rw [h, Finset.card_image_of_injective _ (fun _ _ heq => (Prod.mk.inj heq).2)]
        simp
      | some m =>
        have h : (Finset.univ.filter fun p : Golfer => p.2 - m * p.1 = b) =
            (Finset.univ : Finset (ZMod 5)).image (fun x => (x, b + m * x)) := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
          constructor
          · intro hy; exact ⟨x, rfl, by linear_combination -hy⟩
          · rintro ⟨x', rfl, rfl⟩; ring
        rw [h, Finset.card_image_of_injective _ (fun _ _ heq => (Prod.mk.inj heq).1)]
        simp
    · intro d e hde ⟨x1, y1⟩ ⟨x2, y2⟩ hd he
      cases d with
      | none =>
        cases e with
        | none => exact absurd rfl hde
        | some m =>
          have hx : x1 = x2 := hd
          subst hx
          have hy : y1 = y2 := by
            change y1 - m * x1 = y2 - m * x1 at he
            linear_combination he
          exact Prod.ext rfl hy
      | some m1 =>
        cases e with
        | none =>
          have hx : x1 = x2 := he
          subst hx
          have hy : y1 = y2 := by
            change y1 - m1 * x1 = y2 - m1 * x1 at hd
            linear_combination hd
          exact Prod.ext rfl hy
        | some m2 =>
          have hm : m1 - m2 ≠ 0 := sub_ne_zero.mpr (fun h => hde (congrArg some h))
          change y1 - m1 * x1 = y2 - m1 * x2 at hd
          change y1 - m2 * x1 = y2 - m2 * x2 at he
          have hmul : (m1 - m2) * (x1 - x2) = 0 := by linear_combination he - hd
          haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
          have hx : x1 = x2 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hm)
          subst hx
          have hy : y1 = y2 := by linear_combination hd
          exact Prod.ext rfl hy
  · intro D _ g ⟨hcard, huniq⟩
    let p0 : Golfer := (0, 0)
    let S : D → Finset Golfer := fun d => (Finset.univ.filter fun p => g d p = g d p0).erase p0
    have hScard : ∀ d : D, (S d).card = 4 := by
      intro d
      have hp0 : p0 ∈ Finset.univ.filter fun p => g d p = g d p0 := by simp
      rw [show (S d).card = (Finset.univ.filter fun p => g d p = g d p0).card - 1 from
        Finset.card_erase_of_mem hp0, hcard d (g d p0)]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset D) S := by
      intro d _ e _ hde
      change Disjoint (S d) (S e)
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact hp1.1 (huniq d e hde p p0 hp1.2 hp2.2)
    have hsub : (Finset.univ.biUnion S) ⊆ Finset.univ.erase p0 := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨d, _, hd⟩
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hd).1, Finset.mem_univ p⟩
    have hsum : ∑ d : D, (S d).card = (Finset.univ.biUnion S).card :=
      (Finset.card_biUnion hdisj).symm
    have hle : (Finset.univ.biUnion S).card ≤ (Finset.univ.erase p0).card :=
      Finset.card_le_card hsub
    have hecard : (Finset.univ.erase p0).card = 24 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ p0), Finset.card_univ]
      decide
    rw [show ∑ d : D, (S d).card = 4 * Fintype.card D by
      simp [hScard, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]] at hsum
    omega
