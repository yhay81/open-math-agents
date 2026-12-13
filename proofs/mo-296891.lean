import OMAStatements.S_mo_296891
import Mathlib.LinearAlgebra.Span.Basic

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_296891.main) := by
  rintro ⟨k, instk, U, hcompl, hinv⟩
  let := instk
  have hmem_top : ((0 : k), (1 : k)) ∈ OMA.S_mo_296891.weightSubspace k ⊔ U := by
    rw [hcompl.sup_eq_top]
    trivial
  rw [Submodule.mem_sup] at hmem_top
  rcases hmem_top with ⟨w, hw, u, hu, hsum⟩
  have hw2 : w.2 = 0 := hw
  have hu2 : u.2 = 1 := by
    have h2 : w.2 + u.2 = 1 := congrArg Prod.snd hsum
    rw [hw2, zero_add] at h2
    exact h2
  have hact : OMA.S_mo_296891.unipotentAct k 1 u ∈ U := hinv 1 u hu
  have hdiff : OMA.S_mo_296891.unipotentAct k 1 u - u ∈ U := U.sub_mem hact hu
  have h10_eq : OMA.S_mo_296891.unipotentAct k 1 u - u = ((1 : k), (0 : k)) := by
    apply Prod.ext
    · change u.1 + ((1 : ℤ) : k) * u.2 - u.1 = 1
      rw [Int.cast_one, one_mul, hu2, add_sub_cancel_left]
    · change u.2 - u.2 = 0
      exact sub_self u.2
  rw [h10_eq] at hdiff
  have h10_W : ((1 : k), (0 : k)) ∈ OMA.S_mo_296891.weightSubspace k := rfl
  have h10_inf : ((1 : k), (0 : k)) ∈ OMA.S_mo_296891.weightSubspace k ⊓ U := ⟨h10_W, hdiff⟩
  rw [hcompl.inf_eq_bot, Submodule.mem_bot] at h10_inf
  have h10 : (1 : k) = 0 := congrArg Prod.fst h10_inf
  exact one_ne_zero h10
