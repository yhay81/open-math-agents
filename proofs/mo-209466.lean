import OMAStatements.S_mo_209466
import Mathlib

namespace OMA.P_mo_209466

open OMA.S_mo_209466

lemma vassilievExt_eq_sum_flip {s : ℕ} (v : (Fin (s + 1) → Bool) → ℤ) :
    vassilievExt v =
      vassilievExt (fun τ : Fin s → Bool => v (Fin.cons true τ)) -
      vassilievExt (fun τ : Fin s → Bool => v (Fin.cons false τ)) := by
  unfold vassilievExt
  let heq : (Fin (s + 1) → Bool) ≃ Bool × (Fin s → Bool) :=
    { toFun := fun ε => (ε 0, fun i => ε i.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun ε => funext fun i => by cases i using Fin.cases <;> rfl
      right_inv := fun p => Prod.ext rfl rfl }
  calc ∑ ε : Fin (s + 1) → Bool, resSign ε * v ε
      = ∑ p : Bool × (Fin s → Bool), resSign (Fin.cons p.1 p.2) * v (Fin.cons p.1 p.2) :=
        Fintype.sum_equiv heq _ _ fun ε => by
          have hinv : Fin.cons (α := fun _ => Bool) (ε 0) (fun i => ε i.succ) = ε :=
            funext fun i => by cases i using Fin.cases <;> rfl
          change resSign ε * v ε =
            resSign (Fin.cons (α := fun _ => Bool) (ε 0) (fun i => ε i.succ)) *
              v (Fin.cons (α := fun _ => Bool) (ε 0) (fun i => ε i.succ))
          rw [hinv]
    _ = ∑ b : Bool, ∑ τ : Fin s → Bool, resSign (Fin.cons b τ) * v (Fin.cons b τ) :=
        Fintype.sum_prod_type _
    _ = ∑ τ : Fin s → Bool, resSign (Fin.cons true τ) * v (Fin.cons true τ) +
        ∑ τ : Fin s → Bool, resSign (Fin.cons false τ) * v (Fin.cons false τ) := by
        simp
    _ = ∑ τ : Fin s → Bool, resSign τ * v (Fin.cons true τ) -
        ∑ τ : Fin s → Bool, resSign τ * v (Fin.cons false τ) := by
        have ht : ∀ τ : Fin s → Bool, resSign (Fin.cons true τ) = resSign τ := fun τ => by
          unfold resSign; rw [Fin.prod_univ_succ]; simp
        have hf : ∀ τ : Fin s → Bool, resSign (Fin.cons false τ) = -resSign τ := fun τ => by
          unfold resSign; rw [Fin.prod_univ_succ]; simp
        simp_rw [ht, hf, neg_mul, Finset.sum_neg_distrib]
        ring

lemma vassilievExt_const {s : ℕ} (hs : 1 ≤ s) (c₀ : ℤ) :
    vassilievExt (fun _ : Fin s → Bool => c₀) = 0 := by
  cases s with
  | zero => omega
  | succ k => rw [vassilievExt_eq_sum_flip]; ring

lemma vassilievExt_affine {s : ℕ} (hs : 2 ≤ s) (c₀ : ℤ) (c : Fin s → ℤ) :
    vassilievExt (fun ε : Fin s → Bool => c₀ + ∑ k : Fin s, if ε k then c k else 0) = 0 := by
  cases s with
  | zero => omega
  | succ s =>
    rw [vassilievExt_eq_sum_flip]
    have hdiff : ∀ τ : Fin s → Bool,
        resSign τ * (c₀ + ∑ k : Fin (s + 1), if Fin.cons (α := fun _ => Bool) true τ k then c k else 0) =
        resSign τ * (c₀ + ∑ k : Fin (s + 1), if Fin.cons (α := fun _ => Bool) false τ k then c k else 0) +
        resSign τ * c 0 := fun τ => by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; simp; ring
    have hsub : vassilievExt (fun τ : Fin s → Bool => c₀ + ∑ k : Fin (s + 1), if Fin.cons (α := fun _ => Bool) true τ k then c k else 0) -
        vassilievExt (fun τ : Fin s → Bool => c₀ + ∑ k : Fin (s + 1), if Fin.cons (α := fun _ => Bool) false τ k then c k else 0) =
        vassilievExt (fun _ : Fin s → Bool => c 0) := by
      unfold vassilievExt
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun τ _ => by linarith [hdiff τ]
    rw [hsub]
    exact vassilievExt_const (by omega) (c 0)

end OMA.P_mo_209466

open OMA.P_mo_209466 OMA.S_mo_209466 in
theorem OMA.solution : type_of% @OMA.S_mo_209466.main := by
  intro s d v v₁ v₂ c₀ c σ f g i j
  refine ⟨?_, ?_, fun hs => vassilievExt_const hs c₀, fun hs => vassilievExt_affine hs c₀ c, ?_, ?_, ?_⟩
  · rw [vassilievExt_eq_sum_flip]
    have h0 : ∀ v' : (Fin 0 → Bool) → ℤ, vassilievExt v' = v' (fun x => x.elim0) := fun v' => by
      unfold vassilievExt
      rw [Finset.sum_eq_single (fun x : Fin 0 => x.elim0)]
      · simp [resSign]
      · intro ε _ hne; exact absurd (funext fun x => x.elim0) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h0, h0]
    have et : Fin.cons (α := fun _ => Bool) true (fun x : Fin 0 => x.elim0) = fun _ => true :=
      funext fun k => by fin_cases k; rfl
    have ef : Fin.cons (α := fun _ => Bool) false (fun x : Fin 0 => x.elim0) = fun _ => false :=
      funext fun k => by fin_cases k; rfl
    rw [et, ef]
  · rw [vassilievExt_eq_sum_flip, vassilievExt_eq_sum_flip, vassilievExt_eq_sum_flip]
    have h0 : ∀ v' : (Fin 0 → Bool) → ℤ, vassilievExt v' = v' (fun x => x.elim0) := fun v' => by
      unfold vassilievExt
      rw [Finset.sum_eq_single (fun x : Fin 0 => x.elim0)]
      · simp [resSign]
      · intro ε _ hne; exact absurd (funext fun x => x.elim0) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h0, h0, h0, h0]
    have e1 : Fin.cons (α := fun _ => Bool) true (Fin.cons (α := fun _ => Bool) true (fun x : Fin 0 => x.elim0)) = ![true, true] := by
      funext k; fin_cases k <;> rfl
    have e2 : Fin.cons (α := fun _ => Bool) true (Fin.cons (α := fun _ => Bool) false (fun x : Fin 0 => x.elim0)) = ![true, false] := by
      funext k; fin_cases k <;> rfl
    have e3 : Fin.cons (α := fun _ => Bool) false (Fin.cons (α := fun _ => Bool) true (fun x : Fin 0 => x.elim0)) = ![false, true] := by
      funext k; fin_cases k <;> rfl
    have e4 : Fin.cons (α := fun _ => Bool) false (Fin.cons (α := fun _ => Bool) false (fun x : Fin 0 => x.elim0)) = ![false, false] := by
      funext k; fin_cases k <;> rfl
    rw [e1, e2, e3, e4]; ring
  · unfold vassilievExt
    let eσ : (Fin s → Bool) ≃ (Fin s → Bool) :=
      { toFun := fun ε => ε ∘ σ
        invFun := fun ε => ε ∘ σ.symm
        left_inv := fun ε => funext fun k => by simp
        right_inv := fun ε => funext fun k => by simp }
    refine Fintype.sum_equiv eσ _ _ fun ε => ?_
    have hsg : resSign (ε ∘ σ) = resSign ε := by
      unfold resSign
      exact Fintype.prod_equiv σ _ _ fun _ => rfl
    simp [eσ, hsg]
  · unfold slideTwist
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  · intro hsum hd k
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    by_cases hk : k = ⟨0, hd⟩
    · subst hk
      simp only [ite_true]
      have h0 : ∑ j : Fin d, (f j - g j) = 0 := by rw [Finset.sum_sub_distrib, hsum, sub_self]
      have he := Finset.add_sum_erase Finset.univ (fun j : Fin d => f j - g j) (Finset.mem_univ (⟨0, hd⟩ : Fin d))
      rw [h0] at he
      have : ∑ j ∈ Finset.univ, (if (⟨0, hd⟩ : Fin d) = j then f j - g j else 0) = f ⟨0, hd⟩ - g ⟨0, hd⟩ := by
        simp [Finset.sum_ite_eq]
      rw [Finset.sum_ite_eq] at *
      have : ∑ x : Fin d, (f x - g x) = 0 := h0
      rw [this, sub_zero]
    · simp only [hk, ite_false, Finset.sum_const_zero, sub_zero]
