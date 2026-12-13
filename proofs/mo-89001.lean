import OMAStatements.S_mo_89001
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Abel

open OMA.S_mo_89001

private lemma smul_sum_aux {α M N : Type} [Monoid M] [AddCommMonoid N] [DistribMulAction M N]
    (s : Finset α) (m : M) (f : α → N) :
    m • ∑ a ∈ s, f a = ∑ a ∈ s, m • f a :=
  map_sum (DistribMulAction.toAddMonoidHom N m) f s

private lemma sum_smul_aux {α k W : Type} [DecidableEq α] [Semiring k] [AddCommMonoid W] [Module k W]
    (s : Finset α) (f : α → k) (w : W) :
    (∑ a ∈ s, f a) • w = ∑ a ∈ s, f a • w := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, add_smul, ih]

private lemma card_perm_fin3 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  rfl

private lemma sum_sign_fin3 {k : Type} [Field k] (h6 : (6 : k) ≠ 0) :
    ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : k) = 0 := by
  set S : k := ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : k)
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hτ : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)
  have hneg : S = -S := by
    calc S = ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign (τ * σ) : ℤ) : k) := by
            exact (Equiv.sum_comp (Equiv.mulLeft τ) _).symm
      _ = ∑ σ : Equiv.Perm (Fin 3), -((Equiv.Perm.sign σ : ℤ) : k) := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [map_mul, hτ, Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul,
              Int.cast_neg]
      _ = -S := Finset.sum_neg_distrib _
  have h2 : (2 : k) ≠ 0 := by
    intro h2z
    apply h6
    have : (6 : k) = 2 * 3 := by norm_num
    rw [this, h2z, zero_mul]
  have h2S : (2 : k) * S = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp hneg
  exact (mul_eq_zero.mp h2S).resolve_left h2

theorem OMA.solution : type_of% @OMA.S_mo_89001.main := by
  intro k W _ _ _ _ _ h6
  have hsmul_sym : ∀ (τ : Equiv.Perm (Fin 3)) (w : W), τ • symProj k W w = symProj k W w := by
    intro τ w
    unfold symProj
    rw [← smul_comm, smul_sum_aux]
    congr 1
    calc ∑ σ : Equiv.Perm (Fin 3), τ • (σ • w)
        = ∑ σ : Equiv.Perm (Fin 3), (τ * σ) • w := by
            refine Finset.sum_congr rfl fun σ _ => (mul_smul τ σ w).symm
      _ = ∑ σ : Equiv.Perm (Fin 3), σ • w :=
            Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ => rfl
  have hsmul_alt : ∀ (τ : Equiv.Perm (Fin 3)) (w : W),
      τ • altProj k W w = ((Equiv.Perm.sign τ : ℤ) : k) • altProj k W w := by
    intro τ w
    unfold altProj
    rw [← smul_comm, smul_comm ((Equiv.Perm.sign τ : ℤ) : k) (6 : k)⁻¹]
    congr 1
    rw [smul_sum_aux, smul_sum_aux]
    calc ∑ σ : Equiv.Perm (Fin 3), τ • (((Equiv.Perm.sign σ : ℤ) : k) • (σ • w))
        = ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : k) • ((τ * σ) • w) := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [← smul_comm, mul_smul]
      _ = ∑ σ : Equiv.Perm (Fin 3),
            ((Equiv.Perm.sign (τ⁻¹ * σ) : ℤ) : k) • (σ • w) := by
            refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
            simp
      _ = ∑ σ : Equiv.Perm (Fin 3),
            ((Equiv.Perm.sign τ : ℤ) : k) • (((Equiv.Perm.sign σ : ℤ) : k) • (σ • w)) := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [smul_smul, map_mul, map_inv, Int.units_inv_eq_self, Units.val_mul, Int.cast_mul]
  have hsym_smul : ∀ (τ : Equiv.Perm (Fin 3)) (w : W), symProj k W (τ • w) = symProj k W w := by
    intro τ w
    unfold symProj
    congr 1
    calc ∑ σ : Equiv.Perm (Fin 3), σ • (τ • w)
        = ∑ σ : Equiv.Perm (Fin 3), (σ * τ) • w := by
            refine Finset.sum_congr rfl fun σ _ => (mul_smul σ τ w).symm
      _ = ∑ σ : Equiv.Perm (Fin 3), σ • w :=
            Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun _ => rfl
  have halt_smul : ∀ (τ : Equiv.Perm (Fin 3)) (w : W),
      altProj k W (τ • w) = ((Equiv.Perm.sign τ : ℤ) : k) • altProj k W w := by
    intro τ w
    unfold altProj
    rw [smul_comm ((Equiv.Perm.sign τ : ℤ) : k) (6 : k)⁻¹]
    congr 1
    rw [smul_sum_aux]
    calc ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : k) • (σ • (τ • w))
        = ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : k) • ((σ * τ) • w) := by
            refine Finset.sum_congr rfl fun σ _ => by rw [mul_smul]
      _ = ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign (σ * τ⁻¹) : ℤ) : k) • (σ • w) := by
            refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
            simp
      _ = ∑ σ : Equiv.Perm (Fin 3),
            ((Equiv.Perm.sign τ : ℤ) : k) • (((Equiv.Perm.sign σ : ℤ) : k) • (σ • w)) := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [smul_smul, map_mul, map_inv, Int.units_inv_eq_self, Units.val_mul, Int.cast_mul,
              mul_comm]
  have hsym_add : ∀ u v : W, symProj k W (u + v) = symProj k W u + symProj k W v := by
    intro u v; unfold symProj; simp [Finset.sum_add_distrib, smul_add]
  have hsym_sub : ∀ u v : W, symProj k W (u - v) = symProj k W u - symProj k W v := by
    intro u v; unfold symProj; simp [Finset.sum_sub_distrib, smul_sub]
  have halt_sub : ∀ u v : W, altProj k W (u - v) = altProj k W u - altProj k W v := by
    intro u v; unfold altProj; simp [Finset.sum_sub_distrib, smul_sub]
  have hsym_idem : ∀ w : W, symProj k W (symProj k W w) = symProj k W w := by
    intro w
    change (6 : k)⁻¹ • ∑ σ : Equiv.Perm (Fin 3), σ • symProj k W w = symProj k W w
    simp_rw [hsmul_sym]
    rw [Finset.sum_const, Finset.card_univ, card_perm_fin3, ← Nat.cast_smul_eq_nsmul k,
      smul_smul, Nat.cast_ofNat, inv_mul_cancel₀ h6, one_smul]
  have halt_idem : ∀ w : W, altProj k W (altProj k W w) = altProj k W w := by
    intro w
    change (6 : k)⁻¹ • ∑ σ : Equiv.Perm (Fin 3),
      ((Equiv.Perm.sign σ : ℤ) : k) • (σ • altProj k W w) = altProj k W w
    simp_rw [hsmul_alt, smul_smul]
    have hsq : ∀ σ : Equiv.Perm (Fin 3),
        ((Equiv.Perm.sign σ : ℤ) : k) * ((Equiv.Perm.sign σ : ℤ) : k) = 1 := by
      intro σ
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    simp_rw [hsq, one_smul]
    rw [Finset.sum_const, Finset.card_univ, card_perm_fin3, ← Nat.cast_smul_eq_nsmul k,
      smul_smul, Nat.cast_ofNat, inv_mul_cancel₀ h6, one_smul]
  have hsym_alt : ∀ w : W, symProj k W (altProj k W w) = 0 := by
    intro w
    change (6 : k)⁻¹ • ∑ σ : Equiv.Perm (Fin 3), σ • altProj k W w = 0
    simp_rw [hsmul_alt]
    rw [← sum_smul_aux, sum_sign_fin3 h6, zero_smul, smul_zero]
  have halt_sym : ∀ w : W, altProj k W (symProj k W w) = 0 := by
    intro w
    change (6 : k)⁻¹ • ∑ σ : Equiv.Perm (Fin 3),
      ((Equiv.Perm.sign σ : ℤ) : k) • (σ • symProj k W w) = 0
    simp_rw [hsmul_sym]
    rw [← sum_smul_aux, sum_sign_fin3 h6, zero_smul, smul_zero]
  refine ⟨?_, hsym_idem, halt_idem, ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    unfold compProj
    abel
  · intro w
    unfold compProj
    rw [hsym_sub, hsym_sub, hsym_idem, hsym_alt, halt_sub, halt_sub, halt_sym, halt_idem]
    abel
  · intro w
    exact ⟨hsym_alt w, halt_sym w⟩
  · intro w
    refine ⟨?_, ?_⟩
    · unfold compProj
      rw [hsym_sub, hsym_sub, hsym_idem, hsym_alt, sub_self, sub_zero]
    · unfold compProj
      rw [hsym_idem, halt_sym, sub_self, sub_zero]
  · intro w
    refine ⟨?_, ?_⟩
    · unfold compProj
      rw [halt_sub, halt_sub, halt_sym, halt_idem, sub_zero, sub_self]
    · unfold compProj
      rw [hsym_alt, halt_idem, sub_zero, sub_self]
  · intro σ w
    refine ⟨hsmul_sym σ w, hsmul_alt σ w, ?_⟩
    unfold compProj
    rw [smul_sub, smul_sub, hsmul_sym, hsmul_alt, hsym_smul, halt_smul]
