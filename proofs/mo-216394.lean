import OMAStatements.S_mo_216394
import Mathlib

private lemma zmod2_pow_eq {U : Type} [CommGroup U] (a b : ZMod 2)
    (h : a = b) (s : U) : s ^ a.val = s ^ b.val := by rw [h]

private lemma zmod2_pow_add {U : Type} [CommGroup U] {s : U} (hs : s * s = 1) (a b : ZMod 2) :
    s ^ (a + b).val = s ^ a.val * s ^ b.val := by
  have h1 : ∀ x y : ZMod 2, (x + y).val = x.val + y.val ∨ (x + y).val + 2 = x.val + y.val := by
    decide
  rcases h1 a b with h | h
  · rw [h, pow_add]
  · rw [← pow_add, ← h, pow_add, show s ^ 2 = 1 by rwa [sq], mul_one]

private lemma zmod2_pow_inv {U : Type} [CommGroup U] {s : U} (hs : s * s = 1) (a : ZMod 2) :
    (s ^ a.val)⁻¹ = s ^ a.val := by
  have h2 : s ^ a.val * s ^ a.val = 1 := by
    rw [← zmod2_pow_add hs a a, show a + a = 0 by
      have : ∀ x : ZMod 2, x + x = 0 := by decide
      exact this a]
    simp
  exact inv_eq_of_mul_eq_one_left h2

theorem OMA.solution : type_of% @OMA.S_mo_216394.main := by
  constructor
  · intro G U _ _ s hs n hn d3 f
    have hcoc_eq : ∀ g h k : G, n h k + n (g * h) k + n g (h * k) + n g h = 0 := hn
    have hz2_add : ∀ x : ZMod 2, x + x = 0 := by decide
    have hz2_neg : ∀ x : ZMod 2, -x = x := by decide
    have hpow_sum : ∀ {ι : Type} (l : List ι) (g : ι → ZMod 2),
        (l.map fun i => s ^ (g i).val).prod = s ^ (l.map g).sum.val := by
      intro ι l g
      induction l with
      | nil => simp
      | cons a t ih => simp [zmod2_pow_add hs, ih]
    refine ⟨?_, ?_, ?_⟩
    · intro g h k l m
      simp only [f, zmod2_pow_inv hs]
      rw [← zmod2_pow_add hs, ← zmod2_pow_add hs, ← zmod2_pow_add hs,
        ← zmod2_pow_add hs, ← zmod2_pow_add hs]
      have h1 := hn g h k
      have h2 := hn k l m
      have hzero : n h k * n l m + n (g * h) k * n l m + n g (h * k) * n l m +
          n g h * n (k * l) m + n g h * n k (l * m) + n g h * n k l = 0 := by
        have hA : (n h k + n (g * h) k + n g (h * k)) * n l m = n g h * n l m := by
          have := congrArg (fun x => x + n g h) h1
          simp only [zero_add, add_assoc, hz2_add, add_zero] at this
          rw [add_assoc, this]
        have hB : n g h * (n (k * l) m + n k (l * m) + n k l) = n g h * n l m := by
          have : n l m + (n (k * l) m + n k (l * m) + n k l) = 0 := by
            calc _ = n l m + n (k * l) m + n k (l * m) + n k l := by ring
              _ = 0 := h2
          have := congrArg (fun x => n l m + x) this
          simp only [add_zero, ← add_assoc, hz2_add, zero_add] at this
          rw [this]
        calc _ = (n h k + n (g * h) k + n g (h * k)) * n l m +
              n g h * (n (k * l) m + n k (l * m) + n k l) := by ring
          _ = n g h * n l m + n g h * n l m := by rw [hA, hB]
          _ = 0 := hz2_add _
      rw [hzero]; simp
    · intro ν ω hν
      have hd3_mul : ∀ g h k l,
          d3 (fun a b c => ν a b c * ω a b c) g h k l = d3 ν g h k l * d3 ω g h k l := by
        intro g h k l; simp only [d3, mul_inv_rev]; ac_rfl
      constructor
      · intro h g h' k l
        have := h g h' k l
        rw [hd3_mul, hν g h' k l] at this
        exact mul_left_cancel (a := f g h' k l) (by rwa [mul_one])
      · intro h g h' k l
        rw [hd3_mul, hν g h' k l, h g h' k l, mul_one]
    · intro b hb g h k l
      simp only [d3, f, zmod2_pow_inv hs]
      rw [← zmod2_pow_add hs, ← zmod2_pow_add hs, ← zmod2_pow_add hs, ← zmod2_pow_add hs]
      have h1 := hn h k l
      have h1' : b (g * h) + b h = b g + n g h := by
        have := hb g h
        have hsum := congrArg (fun x => x + (b (g * h) + b h)) this
        have h2 : b (g * h) + b h + n g h = b g := by
          calc _ = b (g * h) + b h + (b g + b (g * h) + b h) := by rw [this]
            _ = b g + (b (g * h) + b (g * h)) + (b h + b h) := by ring
            _ = b g := by rw [hz2_add, hz2_add, add_zero, add_zero]
        calc b (g * h) + b h
            = b (g * h) + b h + (n g h + n g h) := by rw [hz2_add, add_zero]
          _ = (b (g * h) + b h + n g h) + n g h := by ring
          _ = b g + n g h := by rw [h2]
      congr 2
      calc b h * n k l + b (g * h) * n k l + b g * n (h * k) l +
            b g * n h (k * l) + b g * n h k
          = (b (g * h) + b h) * n k l + b g * (n (h * k) l + n h (k * l) + n h k) := by ring
        _ = (b g + n g h) * n k l + b g * n k l := by
            rw [h1']
            congr 2
            calc n (h * k) l + n h (k * l) + n h k
                = (n k l + n k l) + (n (h * k) l + n h (k * l) + n h k) := by rw [hz2_add, zero_add]
              _ = n k l + (n k l + n (h * k) l + n h (k * l) + n h k) := by ring
              _ = n k l := by rw [h1, add_zero]
        _ = (b g * n k l + b g * n k l) + n g h * n k l := by ring
        _ = n g h * n k l := by rw [hz2_add, zero_add]
  · intro g h k l
    have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have hv0 : (0 : ZMod 2).val = 0 := rfl
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, Complex.I_sq]; ring
    rcases hcases g with rfl | rfl <;> rcases hcases h with rfl | rfl <;>
      rcases hcases k with rfl | rfl <;> rcases hcases l with rfl | rfl <;>
      simp only [show (1 : ZMod 2) + 1 = 0 by decide, show (1 : ZMod 2) + 0 = 1 by decide,
        show (0 : ZMod 2) + 1 = 1 by decide, show (0 : ZMod 2) + 0 = 0 by decide,
        show (1 : ZMod 2) * 1 = 1 by decide, show (1 : ZMod 2) * 0 = 0 by decide,
        show (0 : ZMod 2) * 1 = 0 by decide, show (0 : ZMod 2) * 0 = 0 by decide,
        hv0, hv1, mul_zero, zero_mul, mul_one, one_mul, pow_zero, pow_one] <;>
      try norm_num [Complex.I_sq, hI3]
    all_goals ring_nf
    all_goals simp [Complex.I_sq]
