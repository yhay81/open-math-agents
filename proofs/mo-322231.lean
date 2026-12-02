import OMAStatements.S_mo_322231
import Mathlib

/-!
Proof of mo-322231. Both solution sets are bounded, hence finite. Modulo 5,
`x² + 25y² ≡ x²` and squares are `0, 1, 4`, so `R25 n = ∅` when `n ≡ 2, 3`; if `5 ∣ n` then
`5 ∣ x`, so `25 ∣ n` unless `R25 n = ∅`. If `25 ∣ n`, `(x, y) ↦ (x/5, y)` is a bijection
`R25 n → R2 (n/25)`. If `n ≡ ±1 (mod 5)`, every solution of `x² + y² = n` has exactly one
coordinate divisible by 5, so `R2 n` is the disjoint union of the images of `R25 n` under
`(x, y) ↦ (x, 5y)` and `(x, y) ↦ (5y, x)`.
-/

open OMA.S_mo_322231

namespace OMA.P_mo_322231

theorem zmod5 (x : ℤ) : 5 ∣ x ↔ (x : ZMod 5) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd x 5).symm

theorem cast_eq (n : ℕ) (x y : ℤ) (h : x ^ 2 + y ^ 2 = n) :
    (x : ZMod 5) ^ 2 + (y : ZMod 5) ^ 2 = ((n % 5 : ℕ) : ZMod 5) := by
  rw [ZMod.natCast_mod]
  have := congrArg (fun z : ℤ => (z : ZMod 5)) h
  push_cast at this
  exact this

theorem fin_of_bound (n : ℕ) (S : Set (ℤ × ℤ)) (hS : ∀ p ∈ S, p.1 ^ 2 ≤ n ∧ p.2 ^ 2 ≤ n) :
    S.Finite := by
  apply (Set.Finite.prod (Set.finite_Icc (-(n : ℤ)) n) (Set.finite_Icc (-(n : ℤ)) n)).subset
  intro p hp
  obtain ⟨h1, h2⟩ := hS p hp
  have b : ∀ z : ℤ, z ^ 2 ≤ n → -(n : ℤ) ≤ z ∧ z ≤ n := by
    intro z hz
    constructor <;> nlinarith [sq_nonneg (z - 1), sq_nonneg (z + 1)]
  exact ⟨b _ h1, b _ h2⟩

theorem R25_fin (n : ℕ) : (R25 n).Finite :=
  fin_of_bound n _ fun p hp => by
    simp only [R25, Set.mem_setOf_eq] at hp
    constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]

theorem R2_fin (n : ℕ) : (R2 n).Finite :=
  fin_of_bound n _ fun p hp => by
    simp only [R2, Set.mem_setOf_eq] at hp
    constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]

end OMA.P_mo_322231

open OMA.P_mo_322231 in
theorem OMA.solution : type_of% @OMA.S_mo_322231.main := by
  intro n
  refine ⟨R25_fin n, R2_fin n, ?_, ?_, ?_, ?_⟩
  · intro hn
    -- every solution of x² + y² = n has exactly one coordinate divisible by 5
    have key : ∀ x y : ℤ, x ^ 2 + y ^ 2 = n → ((5 ∣ x ∧ ¬ 5 ∣ y) ∨ (¬ 5 ∣ x ∧ 5 ∣ y)) := by
      intro x y hxy
      have hc := cast_eq n x y hxy
      simp only [zmod5]
      have hk : ((n % 5 : ℕ) : ZMod 5) = 1 ∨ ((n % 5 : ℕ) : ZMod 5) = 4 := by
        rcases hn with h | h <;> rw [h] <;> simp
      generalize (x : ZMod 5) = a at hc ⊢
      generalize (y : ZMod 5) = b at hc ⊢
      rcases hk with hk | hk <;> rw [hk] at hc <;> revert a b <;> decide
    let f : ℤ × ℤ → ℤ × ℤ := fun p => (p.1, 5 * p.2)
    let g : ℤ × ℤ → ℤ × ℤ := fun p => (5 * p.2, p.1)
    have hf : Function.Injective f := by
      rintro ⟨a, b⟩ ⟨c, d⟩ h
      simp only [f, Prod.mk.injEq] at h
      ext <;> simp <;> omega
    have hg : Function.Injective g := by
      rintro ⟨a, b⟩ ⟨c, d⟩ h
      simp only [g, Prod.mk.injEq] at h
      ext <;> simp <;> omega
    have hunion : R2 n = f '' R25 n ∪ g '' R25 n := by
      ext ⟨x, y⟩
      simp only [R2, R25, Set.mem_setOf_eq, Set.mem_union, Set.mem_image, Prod.exists, f, g,
        Prod.mk.injEq]
      constructor
      · intro hxy
        rcases key x y hxy with ⟨⟨q, hq⟩, -⟩ | ⟨-, ⟨q, hq⟩⟩
        · right
          exact ⟨y, q, by subst hq; linear_combination hxy, by omega, rfl⟩
        · left
          exact ⟨x, q, by subst hq; linear_combination hxy, rfl, by omega⟩
      · rintro (⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩)
        · linear_combination hab
        · linear_combination hab
    have hdisj : Disjoint (f '' R25 n) (g '' R25 n) := by
      rw [Set.disjoint_left]
      rintro ⟨x, y⟩ ⟨⟨a, b⟩, hab, h1⟩ ⟨⟨c, d⟩, hcd, h2⟩
      simp only [f, g, Prod.mk.injEq, R25, Set.mem_setOf_eq] at h1 h2 hab hcd
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨h3, h4⟩ := h2
      have := key a (5 * b) (by linear_combination hab)
      rcases this with ⟨h5, -⟩ | ⟨h5, -⟩
      · -- 5 ∣ a = d, but then 5 ∣ y = 5b fine; contradiction from c, d roles
        have := key (5 * d) c (by subst h3; linear_combination hcd)
        omega
      · exact h5 ⟨d, by omega⟩
    rw [hunion, Set.ncard_union_eq hdisj ((R25_fin n).image f) ((R25_fin n).image g),
      Set.ncard_image_of_injective _ hf, Set.ncard_image_of_injective _ hg]
    ring
  · intro hn
    ext ⟨x, y⟩
    simp only [R25, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro hxy
    have hc := cast_eq n x (5 * y) (by linear_combination hxy)
    have h5 : ((5 * y : ℤ) : ZMod 5) = 0 := by push_cast; rw [show (5 : ZMod 5) = 0 from rfl]; ring
    rw [h5] at hc
    generalize (x : ZMod 5) = a at hc
    rcases hn with h | h <;> rw [h] at hc <;> revert a <;> decide
  · intro h5 h25
    ext ⟨x, y⟩
    simp only [R25, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro hxy
    have hx : 5 ∣ x := by
      have hc := cast_eq n x (5 * y) (by linear_combination hxy)
      have h0 : n % 5 = 0 := Nat.mod_eq_zero_of_dvd h5
      rw [h0] at hc
      have h5y : ((5 * y : ℤ) : ZMod 5) = 0 := by
        push_cast; rw [show (5 : ZMod 5) = 0 from rfl]; ring
      rw [h5y] at hc
      rw [zmod5]
      generalize (x : ZMod 5) = a at hc ⊢
      revert a; decide
    obtain ⟨q, rfl⟩ := hx
    apply h25
    refine ⟨Int.toNat (q ^ 2 + y ^ 2), ?_⟩
    have hnn : 0 ≤ q ^ 2 + y ^ 2 := by positivity
    have : ((n : ℕ) : ℤ) = 25 * ((Int.toNat (q ^ 2 + y ^ 2) : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hnn]; linear_combination -hxy
    exact_mod_cast this
  · intro h25
    obtain ⟨m, rfl⟩ := h25
    rw [Nat.mul_div_cancel_left m (by norm_num)]
    have : R25 (25 * m) = (fun p : ℤ × ℤ => (5 * p.1, p.2)) '' R2 m := by
      ext ⟨x, y⟩
      simp only [R25, R2, Set.mem_setOf_eq, Set.mem_image, Prod.exists, Prod.mk.injEq]
      constructor
      · intro hxy
        have hx : 5 ∣ x := by
          have hc := cast_eq (25 * m) x (5 * y) (by linear_combination hxy)
          have h0 : 25 * m % 5 = 0 := by omega
          rw [h0] at hc
          have h5y : ((5 * y : ℤ) : ZMod 5) = 0 := by
            push_cast; rw [show (5 : ZMod 5) = 0 from rfl]; ring
          rw [h5y] at hc
          rw [zmod5]
          generalize (x : ZMod 5) = a at hc ⊢
          revert a; decide
        obtain ⟨q, rfl⟩ := hx
        refine ⟨q, y, ?_, rfl, rfl⟩
        push_cast at hxy
        linarith
      · rintro ⟨a, b, hab, rfl, rfl⟩
        push_cast
        linear_combination 25 * hab
    rw [this, Set.ncard_image_of_injective]
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h
    ext <;> simp <;> omega
