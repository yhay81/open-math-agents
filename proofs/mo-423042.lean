import OMAStatements.S_mo_423042
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin

open OMA.S_mo_423042

private lemma perm_mul_swap {α : Type} [DecidableEq α] (σ : Equiv.Perm α) (x y : α) :
    σ * Equiv.swap x y = Equiv.swap (σ x) (σ y) * σ := by
  ext z
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases h1 : z = x
  · subst h1; simp
  · by_cases h2 : z = y
    · subst h2; simp
    · simp [Equiv.swap_apply_of_ne_of_ne, h1, h2, σ.injective.ne h1, σ.injective.ne h2]

private lemma swap_mul_swap_comm {α : Type} [DecidableEq α] {x a b : α}
    (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b) :
    Equiv.swap a b * Equiv.swap x b = Equiv.swap x a * Equiv.swap a b := by
  ext z
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

private lemma comm_jmX2_of_fix_last {R : Type} [CommRing R] {m : ℕ}
    (τ : Equiv.Perm (Fin (m + 2))) (hτ : τ (Fin.last (m + 1)) = Fin.last (m + 1)) :
    MonoidAlgebra.single τ (1 : R) * jmX2 R m = jmX2 R m * MonoidAlgebra.single τ (1 : R) := by
  have hlt : ∀ k : Fin (m + 1), (τ k.castSucc).val < m + 1 := by
    intro k
    have hne : τ k.castSucc ≠ Fin.last (m + 1) := by
      intro h
      have := τ.injective (h.trans hτ.symm)
      have h1 : k.castSucc.val = m + 1 := congrArg Fin.val this
      have h2 := k.isLt
      simp only [Fin.val_castSucc] at h1
      omega
    have hlt2 := (τ k.castSucc).isLt
    have hne_val : (τ k.castSucc).val ≠ m + 1 := fun h => hne (Fin.ext h)
    omega
  have hlt_inv : ∀ k : Fin (m + 1), (τ.symm k.castSucc).val < m + 1 := by
    intro k
    have hτ' : τ.symm (Fin.last (m + 1)) = Fin.last (m + 1) := (Equiv.symm_apply_eq τ).mpr hτ.symm
    have hne : τ.symm k.castSucc ≠ Fin.last (m + 1) := by
      intro h
      have := τ.symm.injective (h.trans hτ'.symm)
      have h1 : k.castSucc.val = m + 1 := congrArg Fin.val this
      have h2 := k.isLt
      simp only [Fin.val_castSucc] at h1
      omega
    have hlt2 := (τ.symm k.castSucc).isLt
    have hne_val : (τ.symm k.castSucc).val ≠ m + 1 := fun h => hne (Fin.ext h)
    omega
  let e : Equiv.Perm (Fin (m + 1)) :=
    { toFun := fun k => ⟨(τ k.castSucc).val, hlt k⟩
      invFun := fun k => ⟨(τ.symm k.castSucc).val, hlt_inv k⟩
      left_inv := fun k => by
        apply Fin.ext
        have h1 : (⟨(τ k.castSucc).val, hlt k⟩ : Fin (m + 1)).castSucc = τ k.castSucc :=
          Fin.ext rfl
        simp [h1]
      right_inv := fun k => by
        apply Fin.ext
        have h1 : (⟨(τ.symm k.castSucc).val, hlt_inv k⟩ : Fin (m + 1)).castSucc =
            τ.symm k.castSucc := Fin.ext rfl
        simp [h1] }
  unfold jmX2
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_equiv e (by simp) ?_
  intro k _
  have hek : (e k).castSucc = τ k.castSucc := Fin.ext rfl
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
    one_mul, hek, perm_mul_swap, hτ]

theorem OMA.solution : type_of% @OMA.S_mo_423042.main := by
  intro R _ m
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ hσa hσb
    refine ⟨?_, comm_jmX2_of_fix_last σ hσb, ?_⟩
    · have hlt : ∀ j : Fin m, (σ j.castSucc.castSucc).val < m := by
        intro j
        have hnea : σ j.castSucc.castSucc ≠ Fin.castSucc (Fin.last m) := by
          intro h
          have := σ.injective (h.trans hσa.symm)
          have h1 : j.val = m := by simpa using congrArg Fin.val this
          omega
        have hneb : σ j.castSucc.castSucc ≠ Fin.last (m + 1) := by
          intro h
          have := σ.injective (h.trans hσb.symm)
          have h1 : j.val = m + 1 := by simpa using congrArg Fin.val this
          omega
        have hlt2 := (σ j.castSucc.castSucc).isLt
        have hnea_v : (σ j.castSucc.castSucc).val ≠ m := fun h => hnea (Fin.ext h)
        have hneb_v : (σ j.castSucc.castSucc).val ≠ m + 1 := fun h => hneb (Fin.ext h)
        omega
      have hlt_inv : ∀ j : Fin m, (σ.symm j.castSucc.castSucc).val < m := by
        intro j
        have hσa' : σ.symm (Fin.castSucc (Fin.last m)) = Fin.castSucc (Fin.last m) :=
          (Equiv.symm_apply_eq σ).mpr hσa.symm
        have hσb' : σ.symm (Fin.last (m + 1)) = Fin.last (m + 1) :=
          (Equiv.symm_apply_eq σ).mpr hσb.symm
        have hnea : σ.symm j.castSucc.castSucc ≠ Fin.castSucc (Fin.last m) := by
          intro h
          have := σ.symm.injective (h.trans hσa'.symm)
          have h1 : j.val = m := by simpa using congrArg Fin.val this
          omega
        have hneb : σ.symm j.castSucc.castSucc ≠ Fin.last (m + 1) := by
          intro h
          have := σ.symm.injective (h.trans hσb'.symm)
          have h1 : j.val = m + 1 := by simpa using congrArg Fin.val this
          omega
        have hlt2 := (σ.symm j.castSucc.castSucc).isLt
        have hnea_v : (σ.symm j.castSucc.castSucc).val ≠ m := fun h => hnea (Fin.ext h)
        have hneb_v : (σ.symm j.castSucc.castSucc).val ≠ m + 1 := fun h => hneb (Fin.ext h)
        omega
      let e : Equiv.Perm (Fin m) :=
        { toFun := fun j => ⟨(σ j.castSucc.castSucc).val, hlt j⟩
          invFun := fun j => ⟨(σ.symm j.castSucc.castSucc).val, hlt_inv j⟩
          left_inv := fun j => by
            apply Fin.ext
            have h1 : (⟨(σ j.castSucc.castSucc).val, hlt j⟩ : Fin m).castSucc.castSucc =
                σ j.castSucc.castSucc := Fin.ext rfl
            simp [h1]
          right_inv := fun j => by
            apply Fin.ext
            have h1 : (⟨(σ.symm j.castSucc.castSucc).val, hlt_inv j⟩ : Fin m).castSucc.castSucc =
                σ.symm j.castSucc.castSucc := Fin.ext rfl
            simp [h1] }
      unfold jmX1
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_equiv e (by simp) ?_
      intro j _
      have hej : (e j).castSucc.castSucc = σ j.castSucc.castSucc := Fin.ext rfl
      rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        one_mul, hej, perm_mul_swap, hσa]
    · unfold jmS
      rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        one_mul, perm_mul_swap, hσa, hσb]
  · unfold jmS
    rw [MonoidAlgebra.single_mul_single, one_mul, Equiv.swap_mul_self]
    rfl
  · have hX2 : jmX2 R m =
        (∑ j : Fin m, MonoidAlgebra.single
          (Equiv.swap j.castSucc.castSucc (Fin.last (m + 1))) (1 : R)) + jmS R m := by
      unfold jmX2 jmS
      rw [Fin.sum_univ_castSucc]
    have hmul : jmS R m * jmX2 R m = jmX1 R m * jmS R m + 1 := by
      rw [hX2, mul_add, Finset.mul_sum]
      have hss : jmS R m * jmS R m = 1 := by
        unfold jmS
        rw [MonoidAlgebra.single_mul_single, one_mul, Equiv.swap_mul_self]
        rfl
      rw [hss]
      congr 1
      unfold jmX1 jmS
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul]
      have hja : j.castSucc.castSucc ≠ Fin.castSucc (Fin.last m) := by
        intro h
        have h1 : j.val = m := by simpa using congrArg Fin.val h
        omega
      have hjb : j.castSucc.castSucc ≠ Fin.last (m + 1) := by
        intro h
        have h1 : j.val = m + 1 := by simpa using congrArg Fin.val h
        omega
      have hab : Fin.castSucc (Fin.last m) ≠ Fin.last (m + 1) := by
        intro h
        have h1 : m = m + 1 := by simpa using congrArg Fin.val h
        omega
      rw [swap_mul_swap_comm hja hjb hab]
    rw [hmul, add_sub_cancel_left]
  · unfold jmX1
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply comm_jmX2_of_fix_last
    have hjb : j.castSucc.castSucc ≠ Fin.last (m + 1) := by
      intro h
      have h1 : j.val = m + 1 := by simpa using congrArg Fin.val h
      omega
    have hab : Fin.castSucc (Fin.last m) ≠ Fin.last (m + 1) := by
      intro h
      have h1 : m = m + 1 := by simpa using congrArg Fin.val h
      omega
    exact Equiv.swap_apply_of_ne_of_ne hjb.symm hab.symm
