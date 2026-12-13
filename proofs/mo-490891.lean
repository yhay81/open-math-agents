import OMAStatements.S_mo_490891

namespace MO490891Proof

open OMA.S_mo_490891

private lemma eval_subst {H : Type*} [HeytingAlgebra H]
    (v : ℕ → H) (σ : ℕ → Formula) (φ : Formula) :
    eval v (subst σ φ) = eval (fun n => eval v (σ n)) φ := by
  induction φ with
  | var n => rfl
  | top => rfl
  | bot => rfl
  | and φ ψ ihφ ihψ => simp only [subst, eval, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp only [subst, eval, ihφ, ihψ]
  | imp φ ψ ihφ ihψ => simp only [subst, eval, ihφ, ihψ]

private lemma sound {Λ : Set Formula} {H : Type*} [HeytingAlgebra H]
    (hΛ : ∀ ψ ∈ Λ, ValidIn H ψ) {φ : Formula} (hp : Provable Λ φ) :
    ValidIn H φ := by
  induction hp with
  | ax_extra h σ =>
    intro v
    rw [eval_subst]
    exact hΛ _ h _
  | ax_top =>
    intro v
    rfl
  | ax_k φ ψ =>
    intro v
    simp only [eval, himp_eq_top_iff, le_himp_iff]
    exact inf_le_left
  | ax_s φ ψ χ =>
    intro v
    simp only [eval, himp_eq_top_iff, le_himp_iff]
    have h1 : (eval v φ ⇨ eval v ψ ⇨ eval v χ) ⊓ (eval v φ ⇨ eval v ψ) ⊓ eval v φ ≤
        eval v ψ ⇨ eval v χ :=
      (inf_le_inf_right (eval v φ) inf_le_left).trans (le_himp_iff.mp le_rfl)
    have h2 : (eval v φ ⇨ eval v ψ ⇨ eval v χ) ⊓ (eval v φ ⇨ eval v ψ) ⊓ eval v φ ≤
        eval v ψ :=
      (inf_le_inf_right (eval v φ) inf_le_right).trans (le_himp_iff.mp le_rfl)
    exact (le_inf h1 h2).trans (le_himp_iff.mp le_rfl)
  | ax_and_left φ ψ =>
    intro v
    simp only [eval, himp_eq_top_iff]
    exact inf_le_left
  | ax_and_right φ ψ =>
    intro v
    simp only [eval, himp_eq_top_iff]
    exact inf_le_right
  | ax_and_intro φ ψ =>
    intro v
    simp only [eval, himp_eq_top_iff, le_himp_iff]
    exact le_rfl
  | ax_or_left φ ψ =>
    intro v
    simp only [eval, himp_eq_top_iff]
    exact le_sup_left
  | ax_or_right φ ψ =>
    intro v
    simp only [eval, himp_eq_top_iff]
    exact le_sup_right
  | ax_or_elim φ ψ χ =>
    intro v
    simp only [eval, himp_eq_top_iff, le_himp_iff]
    rw [inf_comm, ← le_himp_iff]
    apply sup_le
    · rw [le_himp_iff, inf_comm]
      exact (inf_le_inf_right (eval v φ) inf_le_left).trans (le_himp_iff.mp le_rfl)
    · rw [le_himp_iff, inf_comm]
      exact (inf_le_inf_right (eval v ψ) inf_le_right).trans (le_himp_iff.mp le_rfl)
  | ax_bot φ =>
    intro v
    simp only [eval, himp_eq_top_iff]
    exact bot_le
  | mp _ _ ih1 ih2 =>
    intro v
    have h1 := ih1 v
    have h2 := ih2 v
    simp only [eval, himp_eq_top_iff] at h1
    rw [h2, top_le_iff] at h1
    exact h1

private lemma imp_refl {Λ : Set Formula} (φ : Formula) :
    Provable Λ (.imp φ φ) :=
  .mp (.mp (.ax_s φ (.imp φ φ) φ) (.ax_k φ (.imp φ φ))) (.ax_k φ φ)

private lemma imp_trans {Λ : Set Formula} {φ ψ χ : Formula}
    (h1 : Provable Λ (.imp φ ψ)) (h2 : Provable Λ (.imp ψ χ)) :
    Provable Λ (.imp φ χ) :=
  .mp (.mp (.ax_s φ ψ χ) (.mp (.ax_k (.imp ψ χ) φ) h2)) h1

private lemma imp_postcomp {Λ : Set Formula} {φ ψ χ : Formula}
    (h : Provable Λ (.imp ψ χ)) :
    Provable Λ (.imp (.imp φ ψ) (.imp φ χ)) :=
  .mp (.ax_s φ ψ χ) (.mp (.ax_k (.imp ψ χ) φ) h)

private lemma and_intro_imp {Λ : Set Formula} {χ φ ψ : Formula}
    (h1 : Provable Λ (.imp χ φ)) (h2 : Provable Λ (.imp χ ψ)) :
    Provable Λ (.imp χ (.and φ ψ)) :=
  .mp (.mp (.ax_s χ ψ (.and φ ψ)) (imp_trans h1 (.ax_and_intro φ ψ))) h2

private lemma or_elim_imp {Λ : Set Formula} {φ ψ χ : Formula}
    (h1 : Provable Λ (.imp φ χ)) (h2 : Provable Λ (.imp ψ χ)) :
    Provable Λ (.imp (.or φ ψ) χ) :=
  .mp (.mp (.ax_or_elim φ ψ χ) h1) h2

private lemma imp_import {Λ : Set Formula} {φ ψ χ : Formula}
    (h : Provable Λ (.imp φ (.imp ψ χ))) :
    Provable Λ (.imp (.and φ ψ) χ) :=
  .mp (.mp (.ax_s (.and φ ψ) ψ χ) (imp_trans (.ax_and_left φ ψ) h)) (.ax_and_right φ ψ)

private lemma imp_export {Λ : Set Formula} {φ ψ χ : Formula}
    (h : Provable Λ (.imp (.and φ ψ) χ)) :
    Provable Λ (.imp φ (.imp ψ χ)) :=
  imp_trans (.ax_and_intro φ ψ) (imp_postcomp h)

private lemma and_mono {Λ : Set Formula} {φ₁ φ₂ ψ₁ ψ₂ : Formula}
    (h1 : Provable Λ (.imp φ₁ φ₂)) (h2 : Provable Λ (.imp ψ₁ ψ₂)) :
    Provable Λ (.imp (.and φ₁ ψ₁) (.and φ₂ ψ₂)) :=
  and_intro_imp (imp_trans (.ax_and_left φ₁ ψ₁) h1) (imp_trans (.ax_and_right φ₁ ψ₁) h2)

private lemma or_mono {Λ : Set Formula} {φ₁ φ₂ ψ₁ ψ₂ : Formula}
    (h1 : Provable Λ (.imp φ₁ φ₂)) (h2 : Provable Λ (.imp ψ₁ ψ₂)) :
    Provable Λ (.imp (.or φ₁ ψ₁) (.or φ₂ ψ₂)) :=
  or_elim_imp (imp_trans h1 (.ax_or_left φ₂ ψ₂)) (imp_trans h2 (.ax_or_right φ₂ ψ₂))

private lemma imp_mono {Λ : Set Formula} {φ₁ φ₂ ψ₁ ψ₂ : Formula}
    (h1 : Provable Λ (.imp φ₂ φ₁)) (h2 : Provable Λ (.imp ψ₁ ψ₂)) :
    Provable Λ (.imp (.imp φ₁ ψ₁) (.imp φ₂ ψ₂)) :=
  imp_export (imp_trans (and_mono (imp_refl (.imp φ₁ ψ₁)) h1)
    (imp_trans (imp_import (imp_refl (.imp φ₁ ψ₁))) h2))

private def lindenbaumSetoid (Λ : Set Formula) : Setoid Formula where
  r φ ψ := Provable Λ (.imp φ ψ) ∧ Provable Λ (.imp ψ φ)
  iseqv :=
    { refl := fun φ => ⟨imp_refl φ, imp_refl φ⟩
      symm := fun h => ⟨h.2, h.1⟩
      trans := fun h1 h2 => ⟨imp_trans h1.1 h2.1, imp_trans h2.2 h1.2⟩ }

private def Lindenbaum (Λ : Set Formula) : Type :=
  Quotient (lindenbaumSetoid Λ)

private def mkL (Λ : Set Formula) (φ : Formula) : Lindenbaum Λ :=
  Quotient.mk (lindenbaumSetoid Λ) φ

private def leL {Λ : Set Formula} : Lindenbaum Λ → Lindenbaum Λ → Prop :=
  Quotient.lift₂ (fun φ ψ => Provable Λ (.imp φ ψ)) (fun _ _ _ _ h1 h2 =>
    propext ⟨fun h => imp_trans h1.2 (imp_trans h h2.1),
             fun h => imp_trans h1.1 (imp_trans h h2.2)⟩)

private def infL {Λ : Set Formula} : Lindenbaum Λ → Lindenbaum Λ → Lindenbaum Λ :=
  Quotient.lift₂ (fun φ ψ => mkL Λ (.and φ ψ)) (fun _ _ _ _ h1 h2 =>
    Quotient.sound ⟨and_mono h1.1 h2.1, and_mono h1.2 h2.2⟩)

private def supL {Λ : Set Formula} : Lindenbaum Λ → Lindenbaum Λ → Lindenbaum Λ :=
  Quotient.lift₂ (fun φ ψ => mkL Λ (.or φ ψ)) (fun _ _ _ _ h1 h2 =>
    Quotient.sound ⟨or_mono h1.1 h2.1, or_mono h1.2 h2.2⟩)

private def himpL {Λ : Set Formula} : Lindenbaum Λ → Lindenbaum Λ → Lindenbaum Λ :=
  Quotient.lift₂ (fun φ ψ => mkL Λ (.imp φ ψ)) (fun _ _ _ _ h1 h2 =>
    Quotient.sound ⟨imp_mono h1.2 h2.1, imp_mono h1.1 h2.2⟩)

private instance lindenbaumHeytingAlgebra (Λ : Set Formula) :
    HeytingAlgebra (Lindenbaum Λ) where
  le := leL
  le_refl := Quotient.ind (fun φ => imp_refl φ)
  le_trans := Quotient.ind (fun _ => Quotient.ind (fun _ => Quotient.ind (fun _ h1 h2 =>
    imp_trans h1 h2)))
  le_antisymm := Quotient.ind (fun _ => Quotient.ind (fun _ h1 h2 =>
    Quotient.sound ⟨h1, h2⟩))
  inf := infL
  inf_le_left := Quotient.ind (fun φ => Quotient.ind (fun ψ => .ax_and_left φ ψ))
  inf_le_right := Quotient.ind (fun φ => Quotient.ind (fun ψ => .ax_and_right φ ψ))
  le_inf := Quotient.ind (fun _ => Quotient.ind (fun _ => Quotient.ind (fun _ h1 h2 =>
    and_intro_imp h1 h2)))
  sup := supL
  le_sup_left := Quotient.ind (fun φ => Quotient.ind (fun ψ => .ax_or_left φ ψ))
  le_sup_right := Quotient.ind (fun φ => Quotient.ind (fun ψ => .ax_or_right φ ψ))
  sup_le := Quotient.ind (fun _ => Quotient.ind (fun _ => Quotient.ind (fun _ h1 h2 =>
    or_elim_imp h1 h2)))
  top := mkL Λ .top
  le_top := Quotient.ind (fun φ => .mp (.ax_k .top φ) .ax_top)
  bot := mkL Λ .bot
  bot_le := Quotient.ind (fun φ => .ax_bot φ)
  himp := himpL
  le_himp_iff := Quotient.ind (fun _ => Quotient.ind (fun _ => Quotient.ind (fun _ =>
    ⟨imp_import, imp_export⟩)))
  compl := fun a => himpL a (mkL Λ .bot)
  himp_bot := fun _ => rfl

private lemma eval_lindenbaum (Λ : Set Formula) (σ : ℕ → Formula) (φ : Formula) :
    eval (H := Lindenbaum Λ) (fun n => mkL Λ (σ n)) φ = mkL Λ (subst σ φ) := by
  induction φ with
  | var n => rfl
  | top => rfl
  | bot => rfl
  | and φ ψ ihφ ihψ =>
    change infL (eval (H := Lindenbaum Λ) _ φ) (eval (H := Lindenbaum Λ) _ ψ) = _
    rw [ihφ, ihψ]
    rfl
  | or φ ψ ihφ ihψ =>
    change supL (eval (H := Lindenbaum Λ) _ φ) (eval (H := Lindenbaum Λ) _ ψ) = _
    rw [ihφ, ihψ]
    rfl
  | imp φ ψ ihφ ihψ =>
    change himpL (eval (H := Lindenbaum Λ) _ φ) (eval (H := Lindenbaum Λ) _ ψ) = _
    rw [ihφ, ihψ]
    rfl

private lemma lindenbaum_valid (Λ : Set Formula) {ψ : Formula} (hψ : ψ ∈ Λ) :
    ValidIn (Lindenbaum Λ) ψ := by
  intro v
  let σ : ℕ → Formula := fun n => Quotient.out (v n)
  have hv : v = fun n => mkL Λ (σ n) := by
    funext n
    exact (Quotient.out_eq (v n)).symm
  rw [hv, eval_lindenbaum]
  change mkL Λ (subst σ ψ) = mkL Λ .top
  exact Quotient.sound
    ⟨.mp (.ax_k .top (subst σ ψ)) .ax_top,
     .mp (.ax_k (subst σ ψ) .top) (.ax_extra hψ σ)⟩

private lemma subst_var (φ : Formula) : subst Formula.var φ = φ := by
  induction φ with
  | var _ => rfl
  | top => rfl
  | bot => rfl
  | and _ _ ih1 ih2 => simp only [subst, ih1, ih2]
  | or _ _ ih1 ih2 => simp only [subst, ih1, ih2]
  | imp _ _ ih1 ih2 => simp only [subst, ih1, ih2]

private theorem main_proof (Λ : Set Formula) (φ : Formula) :
    Provable Λ φ ↔
      ∀ (H : Type) [HeytingAlgebra H], (∀ ψ ∈ Λ, ValidIn H ψ) → ValidIn H φ := by
  constructor
  · intro hp H _ hΛ
    exact sound hΛ hp
  · intro h
    have hval := h (Lindenbaum Λ) (fun ψ hψ => lindenbaum_valid Λ hψ) (fun n => mkL Λ (.var n))
    rw [eval_lindenbaum, subst_var] at hval
    have heq : Provable Λ (.imp φ .top) ∧ Provable Λ (.imp .top φ) :=
      Quotient.exact hval
    exact .mp heq.2 .ax_top

end MO490891Proof

theorem OMA.solution : type_of% @OMA.S_mo_490891.main := MO490891Proof.main_proof
