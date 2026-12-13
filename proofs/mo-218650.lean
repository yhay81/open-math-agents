import OMAStatements.S_mo_218650
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace OMA.P_mo_218650

open OMA.S_mo_218650

private lemma finite_bounded_word (r m : ℕ) : Finite {w : Word r // w.length ≤ m} := by
  let emb : {w : Word r // w.length ≤ m} → (Fin m → Option (Sym r)) :=
    fun w i => w.1[i.val]?
  have hinj : Function.Injective emb := by
    intro w₁ w₂ h
    apply Subtype.ext
    apply List.ext_getElem?
    intro i
    by_cases hi : i < m
    · exact congrFun h ⟨i, hi⟩
    · have h1 : w₁.1.length ≤ i := le_trans w₁.2 (not_lt.mp hi)
      have h2 : w₂.1.length ≤ i := le_trans w₂.2 (not_lt.mp hi)
      rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]
  exact Finite.of_injective emb hinj

private lemma finite_dehnPres (r m : ℕ) : Finite (DehnPres r m) := by
  have _ : Finite {w : Word r // w.length ≤ m} := finite_bounded_word r m
  let _ : Fintype {w : Word r // w.length ≤ m} := Fintype.ofFinite _
  let emb : DehnPres r m → ({w : Word r // w.length ≤ m} × {w : Word r // w.length ≤ m} → Bool) :=
    fun P q => decide ((q.1.1, q.2.1) ∈ P.rules)
  have hinj : Function.Injective emb := by
    intro P₁ P₂ h
    cases P₁ with
    | mk r₁ v₁ =>
      cases P₂ with
      | mk r₂ v₂ =>
        congr 1
        ext ⟨u, v⟩
        constructor
        · intro hmem
          have hlen := v₁ (u, v) hmem
          dsimp only at hlen
          have hu : u.length ≤ m := by omega
          have hv : v.length ≤ m := by omega
          have hq := congrFun h (⟨u, hu⟩, ⟨v, hv⟩)
          simp only [emb, decide_eq_decide] at hq
          exact hq.mp hmem
        · intro hmem
          have hlen := v₂ (u, v) hmem
          dsimp only at hlen
          have hu : u.length ≤ m := by omega
          have hv : v.length ≤ m := by omega
          have hq := congrFun h (⟨u, hu⟩, ⟨v, hv⟩)
          simp only [emb, decide_eq_decide] at hq
          exact hq.mpr hmem
  exact Finite.of_injective emb hinj

private lemma uniform_bound (r m : ℕ) (δ : DehnPres r m → ℝ) :
    ∃ B : ℝ, ∀ P : DehnPres r m, δ P ≤ B := by
  have _ : Finite (DehnPres r m) := finite_dehnPres r m
  let _ : Fintype (DehnPres r m) := Fintype.ofFinite (DehnPres r m)
  refine ⟨∑ Q : DehnPres r m, |δ Q|, fun P => ?_⟩
  calc
    δ P ≤ |δ P| := le_abs_self (δ P)
    _ ≤ ∑ Q : DehnPres r m, |δ Q| :=
      Finset.single_le_sum (fun Q _ => abs_nonneg (δ Q)) (Finset.mem_univ P)

private lemma dehnSteps_linear (r m : ℕ) (P : DehnPres r m) (k : ℕ) (w₁ w₂ : Word r)
    (h : DehnSteps P k w₁ w₂) : k + w₂.length ≤ w₁.length := by
  induction h with
  | refl w => omega
  | step hstep _ ih =>
    rcases hstep with ⟨pre, suf, rule, hmem, rfl, rfl⟩
    have hlt : rule.2.length < rule.1.length := (P.valid rule hmem).1
    simp only [List.length_append] at ih ⊢
    omega

end OMA.P_mo_218650

theorem OMA.solution : type_of% @OMA.S_mo_218650.main := by
  exact ⟨fun r m => ⟨OMA.P_mo_218650.finite_dehnPres r m, OMA.P_mo_218650.uniform_bound r m⟩,
    OMA.P_mo_218650.dehnSteps_linear⟩
