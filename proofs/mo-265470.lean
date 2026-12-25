import OMAStatements.S_mo_265470
import Mathlib

open OMA.S_mo_265470

theorem OMA.solution : type_of% @OMA.S_mo_265470.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp R _ _ x y
    refine ⟨?_, add_pow_char x y p, mul_pow x y p, one_pow p⟩
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_factorial hp.out.pos (le_refl p)
  · intro k A _ _ _ ε a
    refine ⟨(ε a, a - algebraMap k A (ε a)), ⟨?_, ?_⟩, ?_⟩
    · change ε (a - algebraMap k A (ε a)) = 0
      rw [map_sub, AlgHom.commutes]; simp
    · simp
    · rintro ⟨c, n⟩ ⟨hn, ha⟩
      have hc : c = ε a := by
        have h := congrArg ε ha
        rw [map_add, AlgHom.commutes, show ε n = 0 from hn, add_zero] at h
        exact h.symm
      subst hc
      ext
      · rfl
      · change n = a - algebraMap k A (ε a)
        exact eq_sub_of_add_eq' ha.symm
  · intro p hp A _ I hsq x hx
    have hp2 : 2 ≤ p := hp.out.two_le
    obtain ⟨m, hm⟩ : ∃ m : ℕ, p = m + 2 := ⟨p - 2, by omega⟩
    rw [hm, pow_add, pow_two, hsq x hx x hx, mul_zero]
  · intro k A _ _ _ I hsq d hd
    have hmul : ∀ a b : A, (a + d a) * (b + d b) = a * b + a * d b + d a * b := fun a b => by
      have h0 : d a * d b = 0 := hsq (d a) (hd a) (d b) (hd b)
      linear_combination h0
    constructor
    · rintro ⟨h1, hleib⟩
      refine ⟨by rw [h1, add_zero], fun a b => ?_⟩
      rw [hmul a b, hleib a b, add_assoc]
    · rintro ⟨h1, hprod⟩
      refine ⟨by simpa using h1, fun a b => ?_⟩
      have hp := hprod a b
      rw [hmul a b] at hp
      linear_combination -hp
  · intro k A _ _ _ d₁ d₂ d₃
    refine ⟨?_, ?_, ?_⟩
    · ext a; simp [commBracket]
    · ext a; simp [commBracket]
    · ext a
      simp only [commBracket, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        map_sub, LinearMap.zero_apply]
      abel
