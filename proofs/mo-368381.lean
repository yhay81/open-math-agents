import OMAStatements.S_mo_368381
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Cofinite
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_368381.main := by
  intro U hU
  let embed : ℝ →+* Filter.Germ (U : Filter ℕ) ℝ :=
    { toFun := Filter.Germ.const
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hmono : StrictMono embed := by
    intro a b hab
    change Filter.Germ.const a < Filter.Germ.const b
    exact Filter.Germ.const_lt hab
  have htail : ∀ N : ℕ, ∀ᶠ n : ℕ in (U : Filter ℕ), N ≤ n := by
    intro N
    apply hU
    rw [Filter.mem_cofinite]
    have hcomp : {n : ℕ | N ≤ n}ᶜ = {n : ℕ | n < N} := by
      ext n
      simp
    rw [hcomp]
    exact Set.finite_lt_nat N
  let ε : Filter.Germ (U : Filter ℕ) ℝ :=
    (↑(fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) : Filter.Germ (U : Filter ℕ) ℝ)
  have hε_pos : 0 < ε := by
    change (↑(fun _ : ℕ => (0 : ℝ)) : Filter.Germ (U : Filter ℕ) ℝ) < ε
    rw [Filter.Germ.coe_lt]
    exact Filter.Eventually.of_forall fun n => by positivity
  have hε_inf : ∀ r : ℝ, 0 < r → ε < embed r := by
    intro r hr
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
    change ε < (↑(fun _ : ℕ => r) : Filter.Germ (U : Filter ℕ) ℝ)
    rw [Filter.Germ.coe_lt]
    filter_upwards [htail N] with n hn
    have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hpos]
    have h1 : 1 / r < (n : ℝ) + 1 := by linarith
    have h2 : 1 < r * ((n : ℝ) + 1) := by
      rwa [div_lt_iff₀ hr, mul_comm] at h1
    linarith
  let ω : Filter.Germ (U : Filter ℕ) ℝ :=
    (↑(fun n : ℕ => (n : ℝ)) : Filter.Germ (U : Filter ℕ) ℝ)
  have hω : ∀ r : ℝ, embed r < ω := by
    intro r
    obtain ⟨N, hN⟩ := exists_nat_gt r
    change (↑(fun _ : ℕ => r) : Filter.Germ (U : Filter ℕ) ℝ) < ω
    rw [Filter.Germ.coe_lt]
    filter_upwards [htail N] with n hn
    have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hnsurj : ¬ Function.Surjective embed := by
    intro hsurj
    obtain ⟨r, hr⟩ := hsurj ω
    have hlt := hω r
    rw [hr] at hlt
    exact lt_irrefl ω hlt
  exact ⟨embed, hmono, hnsurj, ⟨ε, hε_pos, hε_inf⟩, ⟨ω, hω⟩⟩
