import OMAStatements.S_mo_361465
import Mathlib

open OMA.S_mo_361465

namespace OMA_Helpers

private def natToModel {M : Type} (A : FullPA M) : ℕ → M
  | 0 => A.zero
  | n + 1 => A.succ (natToModel A n)

private lemma natToModel_injective {M : Type} (A : FullPA M) :
    Function.Injective (natToModel A) := by
  intro m
  induction m with
  | zero =>
    intro n h
    cases n with
    | zero => rfl
    | succ k => exact absurd h.symm (A.succ_ne_zero _)
  | succ m ih =>
    intro n h
    cases n with
    | zero => exact absurd h (A.succ_ne_zero _)
    | succ k => exact congrArg Nat.succ (ih (A.succ_injective h))

private lemma natToModel_surjective {M : Type} (A : FullPA M) :
    Function.Surjective (natToModel A) := by
  intro x
  have hmem : x ∈ Set.range (natToModel A) := by
    refine A.induction (Set.range (natToModel A)) ⟨0, rfl⟩ ?_ x
    rintro y ⟨n, rfl⟩
    exact ⟨n + 1, rfl⟩
  exact hmem

private lemma natToModel_add {M : Type} (A : FullPA M) (m n : ℕ) :
    natToModel A (m + n) = A.add (natToModel A m) (natToModel A n) := by
  induction n with
  | zero => simp [natToModel, A.add_zero]
  | succ k ih => simp [natToModel, A.add_succ, ih]

private lemma natToModel_mul {M : Type} (A : FullPA M) (m n : ℕ) :
    natToModel A (m * n) = A.mul (natToModel A m) (natToModel A n) := by
  induction n with
  | zero => simp [natToModel, A.mul_zero]
  | succ k ih => simp [Nat.mul_succ, natToModel, A.mul_succ, natToModel_add, ih]

private noncomputable def natEquiv {M : Type} (A : FullPA M) : ℕ ≃ M :=
  Equiv.ofBijective (natToModel A) ⟨natToModel_injective A, natToModel_surjective A⟩

private noncomputable def buildIso {M₁ M₂ : Type} (A : FullPA M₁) (B : FullPA M₂) :
    FullPAIso A B := by
  let e₁ := natEquiv A
  let e₂ := natEquiv B
  let e : M₁ ≃ M₂ := e₁.symm.trans e₂
  have he : ∀ n : ℕ, e (natToModel A n) = natToModel B n := by
    intro n
    change e₂ (e₁.symm (e₁ n)) = e₂ n
    simp
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · exact he 0
  · intro x
    obtain ⟨n, rfl⟩ := natToModel_surjective A x
    rw [he n]
    exact he (n + 1)
  · intro x y
    obtain ⟨m, rfl⟩ := natToModel_surjective A x
    obtain ⟨n, rfl⟩ := natToModel_surjective A y
    rw [← natToModel_add A m n, he (m + n), he m, he n, natToModel_add B m n]
  · intro x y
    obtain ⟨m, rfl⟩ := natToModel_surjective A x
    obtain ⟨n, rfl⟩ := natToModel_surjective A y
    rw [← natToModel_mul A m n, he (m * n), he m, he n, natToModel_mul B m n]

private lemma iso_unique {M₁ M₂ : Type} (A : FullPA M₁) (B : FullPA M₂)
    (f g : FullPAIso A B) (x : M₁) : f.toEquiv x = g.toEquiv x := by
  refine A.induction {x : M₁ | f.toEquiv x = g.toEquiv x} ?_ ?_ x
  · exact f.map_zero.trans g.map_zero.symm
  · intro y hy
    change f.toEquiv (A.succ y) = g.toEquiv (A.succ y)
    rw [f.map_succ, g.map_succ, hy]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_361465.main := by
  intro M₁ M₂ A B
  exact ⟨⟨OMA_Helpers.buildIso A B⟩, OMA_Helpers.iso_unique A B⟩
