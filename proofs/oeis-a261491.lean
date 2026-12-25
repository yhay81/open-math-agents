import OMAStatements.S_oeis_a261491
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a261491.main) := by
  intro h
  obtain ⟨S, _, _, hperim, _⟩ := h 3 (by omega)
  have hceil : Nat.ceil (2 + Real.sqrt (8 * (3 : Real) - 4)) = 7 := by
    rw [Nat.ceil_eq_iff (by norm_num : 7 ≠ 0)]
    have hval : (8 : Real) * (3 : Real) - 4 = 20 := by norm_num
    rw [hval]
    have hlo : (4 : Real) < Real.sqrt 20 :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hhi : Real.sqrt 20 < (5 : Real) :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    constructor <;> push_cast <;> linarith
  push_cast at hperim
  rw [hceil] at hperim
  classical
  have hE_eq :
      let E := (S.product S).filter (fun e : (Int × Int) × (Int × Int) =>
        OMA.S_oeis_a261491.Adjacent e.1 e.2)
      let p : (Int × Int) × (Int × Int) → Prop :=
        fun e => e.1.1 < e.2.1 ∨ (e.1.1 = e.2.1 ∧ e.1.2 < e.2.2)
      E.card = 2 * (E.filter p).card := by
    intro E p
    have hsplit := (Finset.card_filter_add_card_filter_not (s := E) (p := p)).symm
    have hbij : (E.filter (fun e => ¬ p e)).card = (E.filter p).card := by
      refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, E, Finset.product_eq_sprod, Finset.mem_product] at he ⊢
        obtain ⟨⟨⟨h1, h2⟩, hadj⟩, hnp⟩ := he
        refine ⟨⟨⟨h2, h1⟩, ?_⟩, ?_⟩
        · unfold OMA.S_oeis_a261491.Adjacent at hadj ⊢
          rcases hadj with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · left; exact ⟨ha.symm, hb.symm⟩
          · right; exact ⟨ha.symm, hb.symm⟩
        · dsimp only [p] at hnp ⊢
          unfold OMA.S_oeis_a261491.Adjacent at hadj
          omega
      · intro a _ b _ hab
        exact Prod.ext (congr_arg Prod.snd hab) (congr_arg Prod.fst hab)
      · intro b hb
        refine ⟨(b.2, b.1), ?_, by rfl⟩
        simp only [Finset.mem_filter, E, Finset.product_eq_sprod, Finset.mem_product] at hb ⊢
        obtain ⟨⟨⟨h1, h2⟩, hadj⟩, hp⟩ := hb
        refine ⟨⟨⟨h2, h1⟩, ?_⟩, ?_⟩
        · unfold OMA.S_oeis_a261491.Adjacent at hadj ⊢
          rcases hadj with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
          · left; exact ⟨ha.symm, hb'.symm⟩
          · right; exact ⟨ha.symm, hb'.symm⟩
        · dsimp only [p] at hp ⊢
          omega
    omega
  have hperim_eq : OMA.S_oeis_a261491.perimeter S =
      4 * S.card - ((S.product S).filter (fun e : (Int × Int) × (Int × Int) =>
        OMA.S_oeis_a261491.Adjacent e.1 e.2)).card := by
    unfold OMA.S_oeis_a261491.perimeter
    congr 1
  rw [hperim_eq] at hperim
  omega
