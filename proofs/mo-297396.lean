import OMAStatements.S_mo_297396
import Mathlib

open OMA.S_mo_297396

theorem OMA.solution : type_of% @OMA.S_mo_297396.main := by
  intro k _ n C _ _ _ d hdd htop
  dsimp only
  have him_le : ∀ i : ℕ, Module.finrank k (LinearMap.range (d i)) ≤
      Module.finrank k (LinearMap.ker (d (i + 1))) := fun i => by
    have hsub : LinearMap.range (d i) ≤ LinearMap.ker (d (i + 1)) := by
      rintro _ ⟨x, rfl⟩
      change (d (i + 1)).comp (d i) x = 0
      rw [hdd i]; rfl
    exact Submodule.finrank_mono hsub
  have hrn : ∀ i : ℕ, (Module.finrank k (LinearMap.range (d i)) : ℤ) +
      (Module.finrank k (LinearMap.ker (d i)) : ℤ) = (Module.finrank k (C i) : ℤ) := fun i => by
    exact_mod_cast LinearMap.finrank_range_add_finrank_ker (d i)
  have hb_top : Module.finrank k (LinearMap.range (d n)) = 0 := by
    have hsub : Subsingleton (LinearMap.range (d n)) :=
      ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
    exact Module.finrank_zero_of_subsingleton
  have heuler : ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i *
      ((if i = 0 then Module.finrank k (LinearMap.ker (d 0))
        else Module.finrank k (LinearMap.ker (d i)) - Module.finrank k (LinearMap.range (d (i - 1))) : ℕ) : ℤ) =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (Module.finrank k (C i) : ℤ) := by
    have htel : ∀ m : ℕ,
        ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i *
          ((if i = 0 then Module.finrank k (LinearMap.ker (d 0))
            else Module.finrank k (LinearMap.ker (d i)) - Module.finrank k (LinearMap.range (d (i - 1))) : ℕ) : ℤ) =
        (∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i * (Module.finrank k (C i) : ℤ)) -
          (-1 : ℤ) ^ m * (Module.finrank k (LinearMap.range (d m)) : ℤ) := by
      intro m
      induction m with
      | zero =>
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, ↓reduceIte, pow_zero, one_mul]
        linarith [hrn 0]
      | succ m ih =>
        rw [Finset.sum_range_succ (n := m + 1), Finset.sum_range_succ (n := m + 1), ih]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        have hms : m + 1 - 1 = m := Nat.add_sub_cancel m 1
        have hle : Module.finrank k (LinearMap.range (d m)) ≤
            Module.finrank k (LinearMap.ker (d (m + 1))) := him_le m
        have hsub : ((Module.finrank k (LinearMap.ker (d (m + 1))) -
            Module.finrank k (LinearMap.range (d m)) : ℕ) : ℤ) =
            (Module.finrank k (LinearMap.ker (d (m + 1))) : ℤ) -
            (Module.finrank k (LinearMap.range (d m)) : ℤ) := Int.ofNat_sub hle
        rw [hms, hsub, pow_succ, ← hrn (m + 1)]
        ring
    rw [htel n, hb_top]
    simp
  refine ⟨him_le, heuler, ?_⟩
  rw [heuler]
  calc |∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (Module.finrank k (C i) : ℤ)|
      ≤ ∑ i ∈ Finset.range (n + 1), |(-1 : ℤ) ^ i * (Module.finrank k (C i) : ℤ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range (n + 1), (Module.finrank k (C i) : ℤ) := by
        apply Finset.sum_congr rfl; intro i _
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Int.natCast_nonneg _)]
