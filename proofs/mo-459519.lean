import OMAStatements.S_mo_459519
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.Module.Submodule.Ker

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_459519.main := by
  intro R _ hS n
  set S := {p : ℕ | p.Prime ∧ ∃ x : R, x ≠ 0 ∧ ∃ k : ℕ, (p : R) ^ k * x = 0}
  let e := hS.natEmbedding
  let p : Fin n → ℕ := fun i => (e i.val).1
  have hpS : ∀ i, p i ∈ S := fun i => (e i.val).2
  have hpinj : Function.Injective p := by
    intro i j h
    exact Fin.ext (e.injective (Subtype.ext h))
  choose hprime x hx0 k hk using hpS
  refine ⟨fun i => Ideal.span {x i}, ?_, ?_⟩
  · intro i h
    apply hx0 i
    rw [← Ideal.mem_bot, ← h]
    exact Ideal.subset_span rfl
  · intro i
    let M : ℕ := ∏ j ∈ univ.erase i, p j ^ k j
    let K : Ideal R := LinearMap.ker (LinearMap.mulLeft R (M : R))
    have hK : ∀ j, j ≠ i → Ideal.span {x j} ≤ K := by
      intro j hj
      rw [Ideal.span_singleton_le_iff_mem]
      show (M : R) * x j = 0
      have hd : p j ^ k j ∣ M := Finset.dvd_prod_of_mem _ (mem_erase.mpr ⟨hj, mem_univ _⟩)
      obtain ⟨c, hc⟩ := hd
      rw [hc]
      push_cast
      rw [mul_comm ((p j : R) ^ k j) _, mul_assoc, hk j, mul_zero]
    have hcop : Nat.Coprime (p i ^ k i) M := by
      apply Nat.coprime_prod_right_iff.mpr
      intro j hj
      have hji : j ≠ i := (mem_erase.mp hj).1
      exact Nat.coprime_pow_primes _ _ (hprime i) (hprime j) (fun h => hji (hpinj h).symm)
    have hic : IsCoprime ((p i ^ k i : ℕ) : ℤ) (M : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    obtain ⟨a, b, hab⟩ := hic.map (Int.castRingHom R)
    rw [Submodule.disjoint_def]
    intro y hy1 hy2
    have h2 : (M : R) * y = 0 := by
      have : (⨆ j, ⨆ (_ : j ≠ i), Ideal.span {x j}) ≤ K := iSup₂_le hK
      exact this hy2
    have h1 : ((p i : R) ^ k i) * y = 0 := by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy1
      rw [mul_left_comm, hk i, mul_zero]
    have : y = (a * ((p i ^ k i : ℕ) : R) + b * (M : R)) * y := by
      simp only [map_natCast] at hab
      rw [hab, one_mul]
    rw [this, add_mul, mul_assoc, mul_assoc, h2]
    push_cast
    rw [h1]
    simp
