import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3
import Mathlib

/-!
# Joining two progression-free intervals

The interval construction is credited to @Deldor14 (RothGrowth.md).
Interval extremizers, monotonicity and subadditivity come from @mucoucah's
Erdős 142 lower reduction R3. A 54-point grid and 26 integral coefficients
give 137*r k (2*n) ≥ 160*r k n for every k ≥ 3 and n ≥ 0.
-/

namespace Erdos142Doubling

open Erdos142 Finset OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- Two blocks of lengths `a ≥ b`, separated by `a - 1` empty sites. -/
theorem two_block {k a b : ℕ} (hk : 3 ≤ k) (hba : b ≤ a) :
    r k a + r k b ≤ r k (2 * a + b - 1) := by
  classical
  have hk' : 1 < k := by omega
  obtain ⟨A, hA, hfA, hcA⟩ := exists_maximizer hk' a
  obtain ⟨B, hB, hfB, hcB⟩ := exists_maximizer hk' b
  let t := 2 * a - 1
  let T := B.image (fun y : ℕ => t + y)
  have right_bounds {w : ℕ} (hw : w ∈ T) : t < w ∧ w ≤ t + b := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hw
    have hb := mem_Icc.mp (hB hy)
    omega
  have dis : Disjoint A T := by
    apply Finset.disjoint_left.mpr
    intro w hw ht
    have ha := mem_Icc.mp (hA hw)
    have hb := right_bounds ht
    dsimp [t] at hb
    omega
  have cardT : T.card = B.card := Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
  rw [hcA, hcB, ← cardT, ← Finset.card_union_of_disjoint dis]
  apply card_le_r
  · intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · have ha := mem_Icc.mp (hA hw)
      apply mem_Icc.mpr
      omega
    · have hb := right_bounds hw
      dsimp [t] at hb
      apply mem_Icc.mpr
      omega
  · rw [apFree_iff hk']
    rintro ⟨x, d, hd, h⟩
    have member (i : ℕ) (hi : i < k) : x + i * d ∈ A ∨ x + i * d ∈ T :=
      Finset.mem_union.mp (h i hi)
    have span (i : ℕ) (hi : i < k) :
        (1 ≤ x + i * d ∧ x + i * d ≤ a) ∨ (t < x + i * d ∧ x + i * d ≤ t + b) :=
      (member i hi).imp (fun hs => mem_Icc.mp (hA hs)) (fun hs => right_bounds hs)
    have dsmall : d < a := by
      have h0 := span 0 (by omega)
      have h1 := span 1 (by omega)
      have h2 := span 2 (by omega)
      simp only [zero_mul, add_zero, one_mul, two_mul] at h0 h1 h2
      dsimp [t] at h0 h1 h2
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
    by_cases hx : x ≤ a
    · have stays (i : ℕ) : i < k → x + i * d ≤ a := by
        induction i with
        | zero => simp [hx]
        | succ i ih =>
          intro hi
          have hp := ih (by omega)
          rcases span (i+1) hi with hl | hr
          · exact hl.2
          · rw [Nat.succ_mul] at hr
            dsimp [t] at hr
            omega
      apply (apFree_iff hk').mp hfA
      refine ⟨x, d, hd, fun i hi => ?_⟩
      rcases member i hi with hiA | hiT
      · exact hiA
      · have hs := stays i hi
        have hb := right_bounds hiT
        dsimp [t] at hb
        omega
    · apply (apFree_iff hk').mp hfB
      have all_right (i : ℕ) (hi : i < k) : x + i * d ∈ T := by
        rcases member i hi with hl | hr
        · have hb := mem_Icc.mp (hA hl)
          omega
        · exact hr
      have hxR : x ∈ T := by simpa using all_right 0 (by omega)
      have hpos := (right_bounds hxR).1
      refine ⟨x - t, d, hd, fun i hi => ?_⟩
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp (all_right i hi)
      change t + y = x + i * d at he
      have eq : x - t + i * d = y := by omega
      rw [eq]
      exact hy

/-- A two-block construction fits in any larger ambient interval. -/
theorem two_block_le {k a b N : ℕ} (hk : 3 ≤ k) (hba : b ≤ a) (hfit : 2 * a + b - 1 ≤ N) :
    r k a + r k b ≤ r k N :=
  (two_block hk hba).trans (r_mono (by omega) hfit)


private theorem rounded_certificate (u : ℕ → ℕ) (hu : Monotone u)
    (hs : ∀ a b, u (a+b) ≤ u a + u b)
    (hp : ∀ a b, b ≤ a → u a + u b ≤ u (2*a+b-1)) (n : ℕ) :
    160 * u n ≤ 137 * u (2*n) := by
  let q (i : ℕ) := (i*n+27)/54
  let f (i : ℕ) := u (q i)
  have sub (a b : ℕ) (h : q 54 ≤ q a+q b) : f 54 ≤ f a+f b :=
    le_trans (hu h) (hs _ _)
  have pack (a b c : ℕ) (h₁ : q b ≤ q a) (h₂ : 2*q a+q b-1 ≤ q c) : f a+f b ≤ f c :=
    le_trans (hp _ _ h₁) (hu h₂)
  have h1 : f 54 ≤ f 45 + f 9 := sub 45 9 (by dsimp [q]; omega)
  have h2 : f 54 ≤ f 44 + f 10 := sub 44 10 (by dsimp [q]; omega)
  have h3 : f 54 ≤ f 43 + f 11 := sub 43 11 (by dsimp [q]; omega)
  have h4 : f 54 ≤ f 42 + f 12 := sub 42 12 (by dsimp [q]; omega)
  have h5 : f 54 ≤ f 41 + f 13 := sub 41 13 (by dsimp [q]; omega)
  have h6 : f 54 ≤ f 40 + f 14 := sub 40 14 (by dsimp [q]; omega)
  have h7 : f 54 ≤ f 36 + f 18 := sub 36 18 (by dsimp [q]; omega)
  have h8 : f 54 ≤ f 34 + f 20 := sub 34 20 (by dsimp [q]; omega)
  have h9 : f 54 ≤ f 32 + f 22 := sub 32 22 (by dsimp [q]; omega)
  have h10 : f 54 ≤ f 30 + f 24 := sub 30 24 (by dsimp [q]; omega)
  have h11 : f 54 ≤ f 28 + f 26 := sub 28 26 (by dsimp [q]; omega)
  have h12 : f 12 + f 12 ≤ f 36 := pack 12 12 36 (by dsimp [q]; omega) (by dsimp [q]; omega)
  have h13 : f 13 + f 13 ≤ f 39 := pack 13 13 39 (by dsimp [q]; omega) (by dsimp [q]; omega)
  have h14 : f 14 + f 9 ≤ f 37 := pack 14 9 37 (by dsimp [q]; omega) (by dsimp [q]; omega)
  have h15 : f 14 + f 10 ≤ f 38 := pack 14 10 38 (by dsimp [q]; omega) (by dsimp [q]; omega)
  have h16 : f 14 + f 11 ≤ f 39 := pack 14 11 39 (by dsimp [q]; omega) (by dsimp [q]; omega)
  have h17 : f 36 + f 36 ≤ f 108 := pack 36 36 108 (by dsimp [q]; omega) (by dsimp [q]; omega)
  have h18 : f 37 + f 34 ≤ f 108 := pack 37 34 108 (by dsimp [q]; omega) (by dsimp [q]; omega)
  have h19 : f 38 + f 32 ≤ f 108 := pack 38 32 108 (by dsimp [q]; omega) (by dsimp [q]; omega)
  have h20 : f 39 + f 30 ≤ f 108 := pack 39 30 108 (by dsimp [q]; omega) (by dsimp [q]; omega)
  have h21 : f 40 + f 28 ≤ f 108 := pack 40 28 108 (by dsimp [q]; omega) (by dsimp [q]; omega)
  have h22 : f 41 + f 26 ≤ f 108 := pack 41 26 108 (by dsimp [q]; omega) (by dsimp [q]; omega)
  have h23 : f 42 + f 24 ≤ f 108 := pack 42 24 108 (by dsimp [q]; omega) (by dsimp [q]; omega)
  have h24 : f 43 + f 22 ≤ f 108 := pack 43 22 108 (by dsimp [q]; omega) (by dsimp [q]; omega)
  have h25 : f 44 + f 20 ≤ f 108 := pack 44 20 108 (by dsimp [q]; omega) (by dsimp [q]; omega)
  have h26 : f 45 + f 18 ≤ f 108 := pack 45 18 108 (by dsimp [q]; omega) (by dsimp [q]; omega)
  have combined :=
    (add_le_add
      (add_le_add
        (add_le_add
          (add_le_add
            (Nat.mul_le_mul_left 8 h1)
            (add_le_add (Nat.mul_le_mul_left 8 h2) (Nat.mul_le_mul_left 8 h3)))
          (add_le_add
            (Nat.mul_le_mul_left 20 h4)
            (add_le_add (Nat.mul_le_mul_left 24 h5) (Nat.mul_le_mul_left 24 h6))))
        (add_le_add
          (add_le_add
            (Nat.mul_le_mul_left 8 h7)
            (add_le_add (Nat.mul_le_mul_left 8 h8) (Nat.mul_le_mul_left 8 h9)))
          (add_le_add
            (add_le_add (Nat.mul_le_mul_left 20 h10) (Nat.mul_le_mul_left 24 h11))
            (add_le_add (Nat.mul_le_mul_left 10 h12) (Nat.mul_le_mul_left 12 h13)))))
      (add_le_add
        (add_le_add
          (add_le_add
            (Nat.mul_le_mul_left 8 h14)
            (add_le_add (Nat.mul_le_mul_left 8 h15) (Nat.mul_le_mul_left 8 h16)))
          (add_le_add
            (Nat.mul_le_mul_left 9 h17)
            (add_le_add (Nat.mul_le_mul_left 8 h18) (Nat.mul_le_mul_left 8 h19))))
        (add_le_add
          (add_le_add
            (Nat.mul_le_mul_left 20 h20)
            (add_le_add (Nat.mul_le_mul_left 24 h21) (Nat.mul_le_mul_left 24 h22)))
          (add_le_add
            (add_le_add (Nat.mul_le_mul_left 20 h23) (Nat.mul_le_mul_left 8 h24))
            (add_le_add (Nat.mul_le_mul_left 8 h25) (Nat.mul_le_mul_left 8 h26))))))
  have target : 160 * f 54 ≤ 137 * f 108 := by omega
  have h₁ : q 54 = n := by dsimp [q]; omega
  have h₂ : q 108 = 2*n := by dsimp [q]; omega
  simpa only [f,h₁,h₂] using target


/-- The interval doubling bound holds at every integer scale, including zero. -/
theorem doubling_growth {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    160 * r k n ≤ 137 * r k (2*n) :=
  rounded_certificate (r k) (r_mono (by omega)) (r_add_le (by omega))
    (fun _ _ h => two_block hk h) n

end Erdos142Doubling
