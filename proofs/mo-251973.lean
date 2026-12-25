import OMAStatements.S_mo_251973
import Mathlib

open OMA.S_mo_251973

private lemma card_free_even {X : Type _} [Fintype X] (τ : X → X)
    (hτ : Function.Involutive τ) (hfree : ∀ x : X, τ x ≠ x) :
    2 * Nat.card (Quotient (invSetoid τ hτ)) = Fintype.card X := by
  classical
  let s := invSetoid τ hτ
  let Q := Quotient s
  have hQfin : Fintype Q := Fintype.ofSurjective (Quotient.mk s) Quotient.mk_surjective
  rw [Nat.card_eq_fintype_card]
  have hsum : Fintype.card X = ∑ q : Q, (Finset.univ.filter fun x : X => Quotient.mk s x = q).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (f := Quotient.mk s) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
  have hfib : ∀ q : Q, (Finset.univ.filter fun x : X => Quotient.mk s x = q).card = 2 := by
    intro q
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
    have hset : (Finset.univ.filter fun y : X => Quotient.mk s y = Quotient.mk s x) = {x, τ x} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro heq
        exact Quotient.exact heq
      · intro hor
        exact Quotient.sound hor
    rw [hset, Finset.card_pair (hfree x).symm]
  rw [hsum, Finset.sum_congr rfl fun q _ => hfib q, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_251973.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X τ hτ
    refine ⟨?_, ?_, ?_⟩
    · ext x; simp
    · ext x; simp [em (τ x = x)]
    · intro x hx heq
      rw [hτ x] at heq
      exact hx heq.symm
  · intro X
    refine ⟨{
      toFun := fun ⟨τ, hτ⟩ =>
        { smul := fun g x => if Multiplicative.toAdd g = 0 then x else τ x
          one_smul := fun x => by
            change (if (0 : ZMod 2) = 0 then x else τ x) = x
            simp
          mul_smul := fun g1 g2 x => by
            change (if Multiplicative.toAdd (g1 * g2) = 0 then x else τ x) =
              if Multiplicative.toAdd g1 = 0 then (if Multiplicative.toAdd g2 = 0 then x else τ x)
              else τ (if Multiplicative.toAdd g2 = 0 then x else τ x)
            rw [toAdd_mul]
            have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
            rcases hcases (Multiplicative.toAdd g1) with h1 | h1 <;>
              rcases hcases (Multiplicative.toAdd g2) with h2 | h2
            · simp [h1, h2]
            · simp [h1, h2]
            · simp [h1, h2]
            · simp [h1, h2, show (1 : ZMod 2) + 1 = 0 by decide, hτ x] }
      invFun := fun act =>
        letI := act
        ⟨fun x => Multiplicative.ofAdd (1 : ZMod 2) • x, fun x => by
          dsimp only
          rw [← mul_smul]
          have h11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
            rw [← ofAdd_add, show (1 : ZMod 2) + 1 = 0 by decide, ofAdd_zero]
          rw [h11, one_smul]⟩
      left_inv := fun ⟨τ, hτ⟩ => by
        apply Subtype.ext; funext x
        change (if (1 : ZMod 2) = 0 then x else τ x) = τ x
        simp [show (1 : ZMod 2) ≠ 0 by decide]
      right_inv := fun act => by
        apply MulAction.ext
        funext g x
        letI := act
        change (if Multiplicative.toAdd g = 0 then x else Multiplicative.ofAdd (1 : ZMod 2) • x) =
          g • x
        have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
        rcases hcases (Multiplicative.toAdd g) with hg | hg
        · have hg1 : g = 1 := by
            calc g = Multiplicative.ofAdd (Multiplicative.toAdd g) := rfl
              _ = Multiplicative.ofAdd 0 := by rw [hg]
              _ = 1 := ofAdd_zero
          simp [hg1, one_smul]
        · have hg1 : g = Multiplicative.ofAdd (1 : ZMod 2) := by
            calc g = Multiplicative.ofAdd (Multiplicative.toAdd g) := rfl
              _ = Multiplicative.ofAdd 1 := by rw [hg]
          simp [hg1, show (1 : ZMod 2) ≠ 0 by decide]
    }⟩
  · intro X _ τ hτ hfree
    have hmul := card_free_even τ hτ hfree
    exact ⟨⟨Nat.card (Quotient (invSetoid τ hτ)), hmul.symm⟩, hmul⟩
  · intro X _ τ hτ
    classical
    let F := {x : X // τ x = x}
    let G := {x : X // τ x ≠ x}
    let τG : G → G := fun ⟨x, hx⟩ => ⟨τ x, fun heq => by rw [hτ x] at heq; exact hx heq.symm⟩
    have hτG : Function.Involutive τG := fun ⟨x, _⟩ => Subtype.ext (hτ x)
    have hfreeG : ∀ g : G, τG g ≠ g := fun ⟨x, hx⟩ heq => hx (congrArg Subtype.val heq)
    have hGeven : 2 * Nat.card (Quotient (invSetoid τG hτG)) = Fintype.card G :=
      card_free_even τG hτG hfreeG
    have hsplit : Fintype.card X = Fintype.card F + Fintype.card G := by
      have he : X ≃ F ⊕ G :=
        { toFun := fun x => if hx : τ x = x then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, hx⟩
          invFun := fun s => match s with | Sum.inl ⟨x, _⟩ => x | Sum.inr ⟨x, _⟩ => x
          left_inv := fun x => by by_cases hx : τ x = x <;> simp [hx]
          right_inv := fun s => by
            cases s with
            | inl x => dsimp only; rw [dif_pos x.2]
            | inr x => dsimp only; rw [dif_neg x.2] }
      rw [Fintype.card_congr he, Fintype.card_sum]
    have hF : Nat.card {x : X // τ x = x} = Fintype.card F := Nat.card_eq_fintype_card
    rw [hF, hsplit]
    omega
