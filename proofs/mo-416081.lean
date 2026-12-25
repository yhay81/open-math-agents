import OMAStatements.S_mo_416081
import Mathlib

open OMA.S_mo_416081

theorem OMA.solution : type_of% @OMA.S_mo_416081.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp R _ _ x y
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply Subtype.ext; funext n; exact x.2 n
    · apply Subtype.ext; funext n; exact x.2 n
    · apply Subtype.ext; funext n
      change (x.1 n + y.1 n) ^ p = (x.1 n) ^ p + (y.1 n) ^ p
      exact add_pow_char _ _ _
    · apply Subtype.ext; funext n
      exact mul_pow _ _ _
  · intro p hp K _ _ x
    constructor
    · intro hx
      classical
      let f : Polynomial K := Polynomial.X ^ p - Polynomial.X
      have hp2 : 2 ≤ p := hp.out.two_le
      have hf_ne : f ≠ 0 := by
        intro h0
        have hev := congrArg (fun q : Polynomial K => q.coeff p) h0
        simp [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
          show (1 : ℕ) ≠ p by omega] at hev
      have hdeg : f.natDegree ≤ p := by
        calc f.natDegree ≤ max (Polynomial.X ^ p : Polynomial K).natDegree (Polynomial.X : Polynomial K).natDegree :=
              Polynomial.natDegree_sub_le _ _
          _ ≤ max p 1 := max_le_max (Polynomial.natDegree_X_pow_le p) Polynomial.natDegree_X_le
          _ = p := max_eq_left (by omega)
      have hcard_roots : f.roots.card ≤ p := le_trans (Polynomial.card_roots' f) hdeg
      let S : Finset K := Finset.univ.image (fun a : ZMod p => (a.val : K))
      have hinj : Function.Injective (fun a : ZMod p => (a.val : K)) := by
        intro a b hab
        have hlt1 : a.val < p := ZMod.val_lt a
        have hlt2 : b.val < p := ZMod.val_lt b
        have hsub : ((a.val : K) - (b.val : K)) = 0 := sub_eq_zero.mpr hab
        have hmod : a.val = b.val := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hcast : ((b.val - a.val : ℕ) : K) = 0 := by
              rw [Nat.cast_sub (le_of_lt hlt)]
              exact sub_eq_zero.mpr hab.symm
            have hdvd : p ∣ b.val - a.val := (CharP.cast_eq_zero_iff K p _).mp hcast
            have hle : p ≤ b.val - a.val := Nat.le_of_dvd (by omega) hdvd
            omega
          · have hcast : ((a.val - b.val : ℕ) : K) = 0 := by
              rw [Nat.cast_sub (le_of_lt hgt)]
              exact sub_eq_zero.mpr hab
            have hdvd : p ∣ a.val - b.val := (CharP.cast_eq_zero_iff K p _).mp hcast
            have hle : p ≤ a.val - b.val := Nat.le_of_dvd (by omega) hdvd
            omega
        exact ZMod.val_injective p hmod
      have hScard : S.card = p := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
      have hsub : S.val ≤ f.roots := by
        rw [Multiset.le_iff_subset S.nodup]
        intro y hy
        rw [Finset.mem_val, Finset.mem_image] at hy
        obtain ⟨a, _, rfl⟩ := hy
        rw [Polynomial.mem_roots hf_ne]
        change f.eval (a.val : K) = 0
        simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
        have hdvd : p ∣ a.val ^ p - a.val := by
          have h1 : (a.val ^ p : ZMod p) = (a.val : ZMod p) := by
            simpa [ZMod.natCast_zmod_val] using ZMod.pow_card a
          have h0 : ((a.val ^ p - a.val : ℕ) : ZMod p) = 0 := by
            rw [Nat.cast_sub (Nat.le_self_pow hp.out.ne_zero a.val), Nat.cast_pow, h1, sub_self]
          exact (ZMod.natCast_eq_zero_iff _ p).mp h0
        have h0K : ((a.val ^ p - a.val : ℕ) : K) = 0 := (CharP.cast_eq_zero_iff K p _).mpr hdvd
        rw [Nat.cast_sub (Nat.le_self_pow hp.out.ne_zero a.val), Nat.cast_pow] at h0K
        exact h0K
      have hEq : S.val = f.roots :=
        Multiset.eq_of_le_of_card_le hsub (by rw [← Finset.card_def, hScard]; exact hcard_roots)
      have hx_root : x ∈ f.roots := by
        rw [Polynomial.mem_roots hf_ne]
        change f.eval x = 0
        simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hx, sub_self]
      rw [← hEq, Finset.mem_val, Finset.mem_image] at hx_root
      obtain ⟨a, _, ha⟩ := hx_root
      exact ⟨a, ha⟩
    · rintro ⟨a, rfl⟩
      have hdvd : p ∣ a.val ^ p - a.val := by
        have h1 : (a.val ^ p : ZMod p) = (a.val : ZMod p) := by
          simp [ZMod.pow_card]
        have h0 : ((a.val ^ p - a.val : ℕ) : ZMod p) = 0 := by
          rw [Nat.cast_sub (Nat.le_self_pow hp.out.ne_zero a.val), Nat.cast_pow, h1, sub_self]
        exact (ZMod.natCast_eq_zero_iff _ p).mp h0
      have h0K : ((a.val ^ p - a.val : ℕ) : K) = 0 := (CharP.cast_eq_zero_iff K p _).mpr hdvd
      rw [Nat.cast_sub (Nat.le_self_pow hp.out.ne_zero a.val), Nat.cast_pow] at h0K
      exact sub_eq_zero.mp h0K
  · intro p _ x
    rw [ZMod.pow_card, sub_self]
