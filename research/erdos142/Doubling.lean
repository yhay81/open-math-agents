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
namespace Erdos142Doubling

open Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- A positive linear combination of exact interval inequalities at 39 pairs of grid sites. -/
theorem thirteen_eighths_certificate (f : ℕ → ℕ) (hm : Monotone f)
    (hs : ∀ a b, f (a + b) ≤ f a + f b)
    (hp : ∀ a b, b ≤ a → f a + f b ≤ f (2 * a + b)) :
    8595 * f 786432 ≤ 8594 * f 1277952 := by
  have h1 : f 187572 ≤ f 188496 := hm (by decide : 187572 ≤ 188496)
  have h2 : f 33495 ≤ f 17864 + f 15631 := hs 17864 15631
  have h3 : f 107184 ≤ f 53592 + f 53592 := hs 53592 53592
  have h4 : f 107184 ≤ f 62524 + f 44660 := hs 62524 44660
  have h5 : f 107184 ≤ f 66990 + f 40194 := hs 66990 40194
  have h6 : f 107184 ≤ f 71456 + f 35728 := hs 71456 35728
  have h7 : f 107184 ≤ f 73689 + f 33495 := hs 73689 33495
  have h8 : f 107184 ≤ f 75922 + f 31262 := hs 75922 31262
  have h9 : f 107184 ≤ f 78155 + f 29029 := hs 78155 29029
  have h10 : f 295680 ≤ f 147840 + f 147840 := hs 147840 147840
  have h11 : f 295680 ≤ f 171072 + f 124608 := hs 171072 124608
  have h12 : f 295680 ≤ f 182688 + f 112992 := hs 182688 112992
  have h13 : f 295680 ≤ f 188496 + f 107184 := hs 188496 107184
  have h14 : f 786432 ≤ f 393216 + f 393216 := hs 393216 393216
  have h15 : f 786432 ≤ f 442368 + f 344064 := hs 442368 344064
  have h16 : f 786432 ≤ f 466944 + f 319488 := hs 466944 319488
  have h17 : f 786432 ≤ f 479232 + f 307200 := hs 479232 307200
  have h18 : f 786432 ≤ f 485376 + f 301056 := hs 485376 301056
  have h19 : f 786432 ≤ f 488448 + f 297984 := hs 488448 297984
  have h20 : f 786432 ≤ f 489984 + f 296448 := hs 489984 296448
  have h21 : f 786432 ≤ f 490752 + f 295680 := hs 490752 295680
  have h22 : f 29029 + f 15631 ≤ f 73689 := hp 29029 15631 (by decide)
  have h23 : f 29029 + f 17864 ≤ f 75922 := hp 29029 17864 (by decide)
  have h24 : f 62524 + f 62524 ≤ f 187572 := hp 62524 62524 (by decide)
  have h25 : f 66990 + f 53592 ≤ f 187572 := hp 66990 53592 (by decide)
  have h26 : f 71456 + f 44660 ≤ f 187572 := hp 71456 44660 (by decide)
  have h27 : f 73689 + f 40194 ≤ f 187572 := hp 73689 40194 (by decide)
  have h28 : f 75922 + f 35728 ≤ f 187572 := hp 75922 35728 (by decide)
  have h29 : f 78155 + f 31262 ≤ f 187572 := hp 78155 31262 (by decide)
  have h30 : f 171072 + f 147840 ≤ f 489984 := hp 171072 147840 (by decide)
  have h31 : f 182688 + f 124608 ≤ f 489984 := hp 182688 124608 (by decide)
  have h32 : f 188496 + f 112992 ≤ f 489984 := hp 188496 112992 (by decide)
  have h33 : f 442368 + f 393216 ≤ f 1277952 := hp 442368 393216 (by decide)
  have h34 : f 466944 + f 344064 ≤ f 1277952 := hp 466944 344064 (by decide)
  have h35 : f 479232 + f 319488 ≤ f 1277952 := hp 479232 319488 (by decide)
  have h36 : f 485376 + f 307200 ≤ f 1277952 := hp 485376 307200 (by decide)
  have h37 : f 488448 + f 301056 ≤ f 1277952 := hp 488448 301056 (by decide)
  have h38 : f 489984 + f 297984 ≤ f 1277952 := hp 489984 297984 (by decide)
  have h39 : f 490752 + f 296448 ≤ f 1277952 := hp 490752 296448 (by decide)
  have block1 := (add_le_add (add_le_add (Nat.mul_le_mul_left 108 h1) (add_le_add (Nat.mul_le_mul_left 8 h2) (Nat.mul_le_mul_left 8 h3))) (add_le_add (Nat.mul_le_mul_left 24 h4) (add_le_add (Nat.mul_le_mul_left 16 h5) (Nat.mul_le_mul_left 24 h6))))
  have block2 := (add_le_add (add_le_add (Nat.mul_le_mul_left 8 h7) (add_le_add (Nat.mul_le_mul_left 16 h8) (Nat.mul_le_mul_left 16 h9))) (add_le_add (Nat.mul_le_mul_left 110 h10) (add_le_add (Nat.mul_le_mul_left 220 h11) (Nat.mul_le_mul_left 220 h12))))
  have block3 := (add_le_add (add_le_add (Nat.mul_le_mul_left 112 h13) (add_le_add (Nat.mul_le_mul_left 661 h14) (Nat.mul_le_mul_left 1322 h15))) (add_le_add (Nat.mul_le_mul_left 1322 h16) (add_le_add (Nat.mul_le_mul_left 1322 h17) (Nat.mul_le_mul_left 1322 h18))))
  have block4 := (add_le_add (add_le_add (Nat.mul_le_mul_left 1322 h19) (add_le_add (Nat.mul_le_mul_left 662 h20) (Nat.mul_le_mul_left 662 h21))) (add_le_add (Nat.mul_le_mul_left 8 h22) (add_le_add (Nat.mul_le_mul_left 8 h23) (Nat.mul_le_mul_left 12 h24))))
  have block5 := (add_le_add (add_le_add (Nat.mul_le_mul_left 16 h25) (add_le_add (Nat.mul_le_mul_left 24 h26) (Nat.mul_le_mul_left 16 h27))) (add_le_add (Nat.mul_le_mul_left 24 h28) (add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.mul_le_mul_left 220 h30))))
  have block6 := (add_le_add (add_le_add (Nat.mul_le_mul_left 220 h31) (add_le_add (Nat.mul_le_mul_left 220 h32) (Nat.mul_le_mul_left 1322 h33))) (add_le_add (Nat.mul_le_mul_left 1322 h34) (add_le_add (Nat.mul_le_mul_left 1322 h35) (Nat.mul_le_mul_left 1322 h36))))
  have block7 := (add_le_add (Nat.mul_le_mul_left 1322 h37) (add_le_add (Nat.mul_le_mul_left 1322 h38) (Nat.mul_le_mul_left 662 h39)))
  have combined := (add_le_add (add_le_add block1 (add_le_add block2 block3)) (add_le_add (add_le_add block4 block5) (add_le_add block6 block7)))
  clear * - combined
  omega

/-- Growth at dilation 13/8 on multiples of 786432 for every progression length at least three. -/
theorem thirteen_eighths_multiple {k : ℕ} (hk : 3 ≤ k) (m : ℕ) :
    8595 * r k (786432 * m) ≤ 8594 * r k (1277952 * m) := by
  apply thirteen_eighths_certificate (fun i => r k (i * m))
  · intro a b h
    exact r_mono (by omega) (Nat.mul_le_mul_right m h)
  · intro a b
    simpa only [Nat.add_mul] using r_add_le (k := k) (by omega) (a*m) (b*m)
  · intro a b h
    apply two_block_le hk (Nat.mul_le_mul_right m h)
    rw [Nat.add_mul, Nat.mul_assoc]
    omega

/-- A bounded remainder gives an explicit estimate on every integer argument. -/
theorem thirteen_eighths_remainder {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    8595 * r k n ≤ 8594 * r k (13 * n / 8) + 8595 * r k 786431 := by
  let m := n / 786432
  have near : n ≤ 786432 * m + 786431 := by dsimp [m]; omega
  have fits : 1277952 * m ≤ 13 * n / 8 := by dsimp [m]; omega
  have cut := (r_mono (k := k) (by omega) near).trans
    (r_add_le (k := k) (by omega) (786432*m) 786431)
  have extended := r_mono (k := k) (by omega) fits
  have gain := thirteen_eighths_multiple hk m
  omega

end Erdos142Doubling
namespace Erdos142Doubling
open Erdos142 Finset OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- Rounding the lower half of the grid up and the upper half down preserves
the high-weight constraints at the two main scales. The small allowance below
accounts for the intermediate packing rows that can lose one or two sites. -/
private theorem hinge_rows (u : ℕ → ℕ) (hu : Monotone u)
    (hs : ∀ a b, u (a+b) ≤ u a + u b)
    (hp : ∀ a b, b ≤ a → u a + u b ≤ u (2*a+b-1))
    (hshift : ∀ x t, u (x+t) ≤ u x + t) (n : ℕ) (hn : 32 ≤ n)
    (q : ℕ → ℕ)
    (lo : ∀ i, 786432*q i ≤ i*n + (if i ≤ 393216 then 786431 else 0))
    (hi : ∀ i, i*n + (if i ≤ 393216 then 786431 else 0) < 786432*(q i+1)) :
    8595 * u (q 786432) ≤ 8594 * u (q 1277952) + 1444 := by
  let f (i : ℕ) := u (q i)
  have mono (a b : ℕ) (h : q a ≤ q b) : f a ≤ f b := hu h
  have sub (a b c : ℕ) (h : q c ≤ q a+q b) : f c ≤ f a+f b :=
    le_trans (hu h) (hs _ _)
  have pack (a b c v : ℕ) (h₁ : q b ≤ q a) (h₂ : 2*q a+q b-1 ≤ q c+v) :
      f a+f b ≤ f c+v := le_trans (hp _ _ h₁) ((hu h₂).trans (hshift _ _))
  have h1 : f 187572 ≤ f 188496 := mono 187572 188496 (by
      have lo187572 : 786432 * q 187572 ≤ 187572 * n + 786431 := lo 187572
      have hi188496 : 188496 * n + 786431 < 786432 * (q 188496 + 1) := hi 188496
      clear * - lo187572 hi188496 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega)
  have h2 : f 33495 ≤ f 17864 + f 15631 := sub 17864 15631 33495 (by
      have hi15631 : 15631 * n + 786431 < 786432 * (q 15631 + 1) := hi 15631
      have lo33495 : 786432 * q 33495 ≤ 33495 * n + 786431 := lo 33495
      have hi17864 : 17864 * n + 786431 < 786432 * (q 17864 + 1) := hi 17864
      clear * - hi15631 lo33495 hi17864 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega)
  have h3 : f 107184 ≤ f 53592 + f 53592 := sub 53592 53592 107184 (by
      have lo107184 : 786432 * q 107184 ≤ 107184 * n + 786431 := lo 107184
      have hi53592 : 53592 * n + 786431 < 786432 * (q 53592 + 1) := hi 53592
      clear * - lo107184 hi53592 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega)
  have h4 : f 107184 ≤ f 62524 + f 44660 := sub 62524 44660 107184 (by
      have hi62524 : 62524 * n + 786431 < 786432 * (q 62524 + 1) := hi 62524
      have lo107184 : 786432 * q 107184 ≤ 107184 * n + 786431 := lo 107184
      have hi44660 : 44660 * n + 786431 < 786432 * (q 44660 + 1) := hi 44660
      clear * - hi62524 lo107184 hi44660 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega)
  have h5 : f 107184 ≤ f 66990 + f 40194 := sub 66990 40194 107184 (by
      have lo107184 : 786432 * q 107184 ≤ 107184 * n + 786431 := lo 107184
      have hi40194 : 40194 * n + 786431 < 786432 * (q 40194 + 1) := hi 40194
      have hi66990 : 66990 * n + 786431 < 786432 * (q 66990 + 1) := hi 66990
      clear * - lo107184 hi40194 hi66990 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega)
  have h6 : f 107184 ≤ f 71456 + f 35728 := sub 71456 35728 107184 (by
      have hi71456 : 71456 * n + 786431 < 786432 * (q 71456 + 1) := hi 71456
      have lo107184 : 786432 * q 107184 ≤ 107184 * n + 786431 := lo 107184
      have hi35728 : 35728 * n + 786431 < 786432 * (q 35728 + 1) := hi 35728
      clear * - hi71456 lo107184 hi35728 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega)
  have h7 : f 107184 ≤ f 73689 + f 33495 := sub 73689 33495 107184 (by
      have hi33495 : 33495 * n + 786431 < 786432 * (q 33495 + 1) := hi 33495
      have lo107184 : 786432 * q 107184 ≤ 107184 * n + 786431 := lo 107184
      have hi73689 : 73689 * n + 786431 < 786432 * (q 73689 + 1) := hi 73689
      clear * - hi33495 lo107184 hi73689 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega)
  have h8 : f 107184 ≤ f 75922 + f 31262 := sub 75922 31262 107184 (by
      have hi75922 : 75922 * n + 786431 < 786432 * (q 75922 + 1) := hi 75922
      have lo107184 : 786432 * q 107184 ≤ 107184 * n + 786431 := lo 107184
      have hi31262 : 31262 * n + 786431 < 786432 * (q 31262 + 1) := hi 31262
      clear * - hi75922 lo107184 hi31262 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega)
  have h9 : f 107184 ≤ f 78155 + f 29029 := sub 78155 29029 107184 (by
      have hi29029 : 29029 * n + 786431 < 786432 * (q 29029 + 1) := hi 29029
      have lo107184 : 786432 * q 107184 ≤ 107184 * n + 786431 := lo 107184
      have hi78155 : 78155 * n + 786431 < 786432 * (q 78155 + 1) := hi 78155
      clear * - hi29029 lo107184 hi78155 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega)
  have h10 : f 295680 ≤ f 147840 + f 147840 := sub 147840 147840 295680 (by
      have hi147840 : 147840 * n + 786431 < 786432 * (q 147840 + 1) := hi 147840
      have lo295680 : 786432 * q 295680 ≤ 295680 * n + 786431 := lo 295680
      clear * - hi147840 lo295680 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega)
  have h11 : f 295680 ≤ f 171072 + f 124608 := sub 171072 124608 295680 (by
      have hi171072 : 171072 * n + 786431 < 786432 * (q 171072 + 1) := hi 171072
      have lo295680 : 786432 * q 295680 ≤ 295680 * n + 786431 := lo 295680
      have hi124608 : 124608 * n + 786431 < 786432 * (q 124608 + 1) := hi 124608
      clear * - hi171072 lo295680 hi124608 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega)
  have h12 : f 295680 ≤ f 182688 + f 112992 := sub 182688 112992 295680 (by
      have lo295680 : 786432 * q 295680 ≤ 295680 * n + 786431 := lo 295680
      have hi182688 : 182688 * n + 786431 < 786432 * (q 182688 + 1) := hi 182688
      have hi112992 : 112992 * n + 786431 < 786432 * (q 112992 + 1) := hi 112992
      clear * - lo295680 hi182688 hi112992 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega)
  have h13 : f 295680 ≤ f 188496 + f 107184 := sub 188496 107184 295680 (by
      have hi107184 : 107184 * n + 786431 < 786432 * (q 107184 + 1) := hi 107184
      have hi188496 : 188496 * n + 786431 < 786432 * (q 188496 + 1) := hi 188496
      have lo295680 : 786432 * q 295680 ≤ 295680 * n + 786431 := lo 295680
      clear * - hi107184 hi188496 lo295680 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega)
  have h14 : f 786432 ≤ f 393216 + f 393216 := sub 393216 393216 786432 (by
      have lo786432 : 786432 * q 786432 ≤ 786432 * n + 0 := lo 786432
      have hi393216 : 393216 * n + 786431 < 786432 * (q 393216 + 1) := hi 393216
      clear * - lo786432 hi393216 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega)
  have h15 : f 786432 ≤ f 442368 + f 344064 := sub 442368 344064 786432 (by
      have lo786432 : 786432 * q 786432 ≤ 786432 * n + 0 := lo 786432
      have hi344064 : 344064 * n + 786431 < 786432 * (q 344064 + 1) := hi 344064
      have hi442368 : 442368 * n + 0 < 786432 * (q 442368 + 1) := hi 442368
      clear * - lo786432 hi344064 hi442368 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega)
  have h16 : f 786432 ≤ f 466944 + f 319488 := sub 466944 319488 786432 (by
      have lo786432 : 786432 * q 786432 ≤ 786432 * n + 0 := lo 786432
      have hi319488 : 319488 * n + 786431 < 786432 * (q 319488 + 1) := hi 319488
      have hi466944 : 466944 * n + 0 < 786432 * (q 466944 + 1) := hi 466944
      clear * - lo786432 hi319488 hi466944 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega)
  have h17 : f 786432 ≤ f 479232 + f 307200 := sub 479232 307200 786432 (by
      have lo786432 : 786432 * q 786432 ≤ 786432 * n + 0 := lo 786432
      have hi479232 : 479232 * n + 0 < 786432 * (q 479232 + 1) := hi 479232
      have hi307200 : 307200 * n + 786431 < 786432 * (q 307200 + 1) := hi 307200
      clear * - lo786432 hi479232 hi307200 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega)
  have h18 : f 786432 ≤ f 485376 + f 301056 := sub 485376 301056 786432 (by
      have lo786432 : 786432 * q 786432 ≤ 786432 * n + 0 := lo 786432
      have hi301056 : 301056 * n + 786431 < 786432 * (q 301056 + 1) := hi 301056
      have hi485376 : 485376 * n + 0 < 786432 * (q 485376 + 1) := hi 485376
      clear * - lo786432 hi301056 hi485376 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega)
  have h19 : f 786432 ≤ f 488448 + f 297984 := sub 488448 297984 786432 (by
      have lo786432 : 786432 * q 786432 ≤ 786432 * n + 0 := lo 786432
      have hi488448 : 488448 * n + 0 < 786432 * (q 488448 + 1) := hi 488448
      have hi297984 : 297984 * n + 786431 < 786432 * (q 297984 + 1) := hi 297984
      clear * - lo786432 hi488448 hi297984 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega)
  have h20 : f 786432 ≤ f 489984 + f 296448 := sub 489984 296448 786432 (by
      have hi489984 : 489984 * n + 0 < 786432 * (q 489984 + 1) := hi 489984
      have lo786432 : 786432 * q 786432 ≤ 786432 * n + 0 := lo 786432
      have hi296448 : 296448 * n + 786431 < 786432 * (q 296448 + 1) := hi 296448
      clear * - hi489984 lo786432 hi296448 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega)
  have h21 : f 786432 ≤ f 490752 + f 295680 := sub 490752 295680 786432 (by
      have hi490752 : 490752 * n + 0 < 786432 * (q 490752 + 1) := hi 490752
      have lo786432 : 786432 * q 786432 ≤ 786432 * n + 0 := lo 786432
      have hi295680 : 295680 * n + 786431 < 786432 * (q 295680 + 1) := hi 295680
      clear * - hi490752 lo786432 hi295680 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega)
  have h22 : f 29029 + f 15631 ≤ f 73689 + 1 := pack 29029 15631 73689 1 (by
      have lo15631 : 786432 * q 15631 ≤ 15631 * n + 786431 := lo 15631
      have hi29029 : 29029 * n + 786431 < 786432 * (q 29029 + 1) := hi 29029
      clear * - lo15631 hi29029 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega) (by
      have lo29029 : 786432 * q 29029 ≤ 29029 * n + 786431 := lo 29029
      have hi73689 : 73689 * n + 786431 < 786432 * (q 73689 + 1) := hi 73689
      have lo15631 : 786432 * q 15631 ≤ 15631 * n + 786431 := lo 15631
      clear * - lo29029 hi73689 lo15631 hn
      by_contra! h
      have hh : q 73689 + 1 + 2 ≤ 2 * q 29029 + q 15631 := by omega
      have hb := Nat.mul_le_mul_left 786432 hh
      omega)
  have h23 : f 29029 + f 17864 ≤ f 75922 + 1 := pack 29029 17864 75922 1 (by
      have hi29029 : 29029 * n + 786431 < 786432 * (q 29029 + 1) := hi 29029
      have lo17864 : 786432 * q 17864 ≤ 17864 * n + 786431 := lo 17864
      clear * - hi29029 lo17864 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega) (by
      have lo29029 : 786432 * q 29029 ≤ 29029 * n + 786431 := lo 29029
      have lo17864 : 786432 * q 17864 ≤ 17864 * n + 786431 := lo 17864
      have hi75922 : 75922 * n + 786431 < 786432 * (q 75922 + 1) := hi 75922
      clear * - lo29029 lo17864 hi75922 hn
      by_contra! h
      have hh : q 75922 + 1 + 2 ≤ 2 * q 29029 + q 17864 := by omega
      have hb := Nat.mul_le_mul_left 786432 hh
      omega)
  have h24 : f 62524 + f 62524 ≤ f 187572 + 1 := pack 62524 62524 187572 1 (by omega) (by
      have lo62524 : 786432 * q 62524 ≤ 62524 * n + 786431 := lo 62524
      have hi187572 : 187572 * n + 786431 < 786432 * (q 187572 + 1) := hi 187572
      clear * - lo62524 hi187572 hn
      by_contra! h
      have hh : q 187572 + 1 + 2 ≤ 2 * q 62524 + q 62524 := by omega
      have hb := Nat.mul_le_mul_left 786432 hh
      omega)
  have h25 : f 66990 + f 53592 ≤ f 187572 + 1 := pack 66990 53592 187572 1 (by
      have lo53592 : 786432 * q 53592 ≤ 53592 * n + 786431 := lo 53592
      have hi66990 : 66990 * n + 786431 < 786432 * (q 66990 + 1) := hi 66990
      clear * - lo53592 hi66990 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega) (by
      have hi187572 : 187572 * n + 786431 < 786432 * (q 187572 + 1) := hi 187572
      have lo53592 : 786432 * q 53592 ≤ 53592 * n + 786431 := lo 53592
      have lo66990 : 786432 * q 66990 ≤ 66990 * n + 786431 := lo 66990
      clear * - hi187572 lo53592 lo66990 hn
      by_contra! h
      have hh : q 187572 + 1 + 2 ≤ 2 * q 66990 + q 53592 := by omega
      have hb := Nat.mul_le_mul_left 786432 hh
      omega)
  have h26 : f 71456 + f 44660 ≤ f 187572 + 1 := pack 71456 44660 187572 1 (by
      have hi71456 : 71456 * n + 786431 < 786432 * (q 71456 + 1) := hi 71456
      have lo44660 : 786432 * q 44660 ≤ 44660 * n + 786431 := lo 44660
      clear * - hi71456 lo44660 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega) (by
      have lo71456 : 786432 * q 71456 ≤ 71456 * n + 786431 := lo 71456
      have hi187572 : 187572 * n + 786431 < 786432 * (q 187572 + 1) := hi 187572
      have lo44660 : 786432 * q 44660 ≤ 44660 * n + 786431 := lo 44660
      clear * - lo71456 hi187572 lo44660 hn
      by_contra! h
      have hh : q 187572 + 1 + 2 ≤ 2 * q 71456 + q 44660 := by omega
      have hb := Nat.mul_le_mul_left 786432 hh
      omega)
  have h27 : f 73689 + f 40194 ≤ f 187572 + 1 := pack 73689 40194 187572 1 (by
      have hi73689 : 73689 * n + 786431 < 786432 * (q 73689 + 1) := hi 73689
      have lo40194 : 786432 * q 40194 ≤ 40194 * n + 786431 := lo 40194
      clear * - hi73689 lo40194 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega) (by
      have hi187572 : 187572 * n + 786431 < 786432 * (q 187572 + 1) := hi 187572
      have lo73689 : 786432 * q 73689 ≤ 73689 * n + 786431 := lo 73689
      have lo40194 : 786432 * q 40194 ≤ 40194 * n + 786431 := lo 40194
      clear * - hi187572 lo73689 lo40194 hn
      by_contra! h
      have hh : q 187572 + 1 + 2 ≤ 2 * q 73689 + q 40194 := by omega
      have hb := Nat.mul_le_mul_left 786432 hh
      omega)
  have h28 : f 75922 + f 35728 ≤ f 187572 + 1 := pack 75922 35728 187572 1 (by
      have hi75922 : 75922 * n + 786431 < 786432 * (q 75922 + 1) := hi 75922
      have lo35728 : 786432 * q 35728 ≤ 35728 * n + 786431 := lo 35728
      clear * - hi75922 lo35728 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega) (by
      have lo75922 : 786432 * q 75922 ≤ 75922 * n + 786431 := lo 75922
      have hi187572 : 187572 * n + 786431 < 786432 * (q 187572 + 1) := hi 187572
      have lo35728 : 786432 * q 35728 ≤ 35728 * n + 786431 := lo 35728
      clear * - lo75922 hi187572 lo35728 hn
      by_contra! h
      have hh : q 187572 + 1 + 2 ≤ 2 * q 75922 + q 35728 := by omega
      have hb := Nat.mul_le_mul_left 786432 hh
      omega)
  have h29 : f 78155 + f 31262 ≤ f 187572 + 1 := pack 78155 31262 187572 1 (by
      have hi78155 : 78155 * n + 786431 < 786432 * (q 78155 + 1) := hi 78155
      have lo31262 : 786432 * q 31262 ≤ 31262 * n + 786431 := lo 31262
      clear * - hi78155 lo31262 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega) (by
      have hi187572 : 187572 * n + 786431 < 786432 * (q 187572 + 1) := hi 187572
      have lo78155 : 786432 * q 78155 ≤ 78155 * n + 786431 := lo 78155
      have lo31262 : 786432 * q 31262 ≤ 31262 * n + 786431 := lo 31262
      clear * - hi187572 lo78155 lo31262 hn
      by_contra! h
      have hh : q 187572 + 1 + 2 ≤ 2 * q 78155 + q 31262 := by omega
      have hb := Nat.mul_le_mul_left 786432 hh
      omega)
  have h30 : f 171072 + f 147840 ≤ f 489984 + 2 := pack 171072 147840 489984 2 (by
      have lo147840 : 786432 * q 147840 ≤ 147840 * n + 786431 := lo 147840
      have hi171072 : 171072 * n + 786431 < 786432 * (q 171072 + 1) := hi 171072
      clear * - lo147840 hi171072 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega) (by
      have lo147840 : 786432 * q 147840 ≤ 147840 * n + 786431 := lo 147840
      have hi489984 : 489984 * n + 0 < 786432 * (q 489984 + 1) := hi 489984
      have lo171072 : 786432 * q 171072 ≤ 171072 * n + 786431 := lo 171072
      clear * - lo147840 hi489984 lo171072 hn
      by_contra! h
      have hh : q 489984 + 2 + 2 ≤ 2 * q 171072 + q 147840 := by omega
      have hb := Nat.mul_le_mul_left 786432 hh
      omega)
  have h31 : f 182688 + f 124608 ≤ f 489984 + 2 := pack 182688 124608 489984 2 (by
      have hi182688 : 182688 * n + 786431 < 786432 * (q 182688 + 1) := hi 182688
      have lo124608 : 786432 * q 124608 ≤ 124608 * n + 786431 := lo 124608
      clear * - hi182688 lo124608 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega) (by
      have lo182688 : 786432 * q 182688 ≤ 182688 * n + 786431 := lo 182688
      have lo124608 : 786432 * q 124608 ≤ 124608 * n + 786431 := lo 124608
      have hi489984 : 489984 * n + 0 < 786432 * (q 489984 + 1) := hi 489984
      clear * - lo182688 lo124608 hi489984 hn
      by_contra! h
      have hh : q 489984 + 2 + 2 ≤ 2 * q 182688 + q 124608 := by omega
      have hb := Nat.mul_le_mul_left 786432 hh
      omega)
  have h32 : f 188496 + f 112992 ≤ f 489984 + 2 := pack 188496 112992 489984 2 (by
      have hi188496 : 188496 * n + 786431 < 786432 * (q 188496 + 1) := hi 188496
      have lo112992 : 786432 * q 112992 ≤ 112992 * n + 786431 := lo 112992
      clear * - hi188496 lo112992 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega) (by
      have hi489984 : 489984 * n + 0 < 786432 * (q 489984 + 1) := hi 489984
      have lo188496 : 786432 * q 188496 ≤ 188496 * n + 786431 := lo 188496
      have lo112992 : 786432 * q 112992 ≤ 112992 * n + 786431 := lo 112992
      clear * - hi489984 lo188496 lo112992 hn
      by_contra! h
      have hh : q 489984 + 2 + 2 ≤ 2 * q 188496 + q 112992 := by omega
      have hb := Nat.mul_le_mul_left 786432 hh
      omega)
  have h33 : f 442368 + f 393216 ≤ f 1277952 := pack 442368 393216 1277952 0 (by
      have hi442368 : 442368 * n + 0 < 786432 * (q 442368 + 1) := hi 442368
      have lo393216 : 786432 * q 393216 ≤ 393216 * n + 786431 := lo 393216
      clear * - hi442368 lo393216 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega) (by
      have hi1277952 : 1277952 * n + 0 < 786432 * (q 1277952 + 1) := hi 1277952
      have lo393216 : 786432 * q 393216 ≤ 393216 * n + 786431 := lo 393216
      have lo442368 : 786432 * q 442368 ≤ 442368 * n + 0 := lo 442368
      clear * - hi1277952 lo393216 lo442368 hn
      by_contra! h
      have hh : q 1277952 + 0 + 2 ≤ 2 * q 442368 + q 393216 := by omega
      have hb := Nat.mul_le_mul_left 786432 hh
      omega)
  have h34 : f 466944 + f 344064 ≤ f 1277952 := pack 466944 344064 1277952 0 (by
      have hi466944 : 466944 * n + 0 < 786432 * (q 466944 + 1) := hi 466944
      have lo344064 : 786432 * q 344064 ≤ 344064 * n + 786431 := lo 344064
      clear * - hi466944 lo344064 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega) (by
      have lo466944 : 786432 * q 466944 ≤ 466944 * n + 0 := lo 466944
      have lo344064 : 786432 * q 344064 ≤ 344064 * n + 786431 := lo 344064
      have hi1277952 : 1277952 * n + 0 < 786432 * (q 1277952 + 1) := hi 1277952
      clear * - lo466944 lo344064 hi1277952 hn
      by_contra! h
      have hh : q 1277952 + 0 + 2 ≤ 2 * q 466944 + q 344064 := by omega
      have hb := Nat.mul_le_mul_left 786432 hh
      omega)
  have h35 : f 479232 + f 319488 ≤ f 1277952 := pack 479232 319488 1277952 0 (by
      have lo319488 : 786432 * q 319488 ≤ 319488 * n + 786431 := lo 319488
      have hi479232 : 479232 * n + 0 < 786432 * (q 479232 + 1) := hi 479232
      clear * - lo319488 hi479232 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega) (by
      have lo319488 : 786432 * q 319488 ≤ 319488 * n + 786431 := lo 319488
      have lo479232 : 786432 * q 479232 ≤ 479232 * n + 0 := lo 479232
      have hi1277952 : 1277952 * n + 0 < 786432 * (q 1277952 + 1) := hi 1277952
      clear * - lo319488 lo479232 hi1277952 hn
      by_contra! h
      have hh : q 1277952 + 0 + 2 ≤ 2 * q 479232 + q 319488 := by omega
      have hb := Nat.mul_le_mul_left 786432 hh
      omega)
  have h36 : f 485376 + f 307200 ≤ f 1277952 := pack 485376 307200 1277952 0 (by
      have hi485376 : 485376 * n + 0 < 786432 * (q 485376 + 1) := hi 485376
      have lo307200 : 786432 * q 307200 ≤ 307200 * n + 786431 := lo 307200
      clear * - hi485376 lo307200 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega) (by
      have hi1277952 : 1277952 * n + 0 < 786432 * (q 1277952 + 1) := hi 1277952
      have lo485376 : 786432 * q 485376 ≤ 485376 * n + 0 := lo 485376
      have lo307200 : 786432 * q 307200 ≤ 307200 * n + 786431 := lo 307200
      clear * - hi1277952 lo485376 lo307200 hn
      by_contra! h
      have hh : q 1277952 + 0 + 2 ≤ 2 * q 485376 + q 307200 := by omega
      have hb := Nat.mul_le_mul_left 786432 hh
      omega)
  have h37 : f 488448 + f 301056 ≤ f 1277952 := pack 488448 301056 1277952 0 (by
      have hi488448 : 488448 * n + 0 < 786432 * (q 488448 + 1) := hi 488448
      have lo301056 : 786432 * q 301056 ≤ 301056 * n + 786431 := lo 301056
      clear * - hi488448 lo301056 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega) (by
      have lo488448 : 786432 * q 488448 ≤ 488448 * n + 0 := lo 488448
      have lo301056 : 786432 * q 301056 ≤ 301056 * n + 786431 := lo 301056
      have hi1277952 : 1277952 * n + 0 < 786432 * (q 1277952 + 1) := hi 1277952
      clear * - lo488448 lo301056 hi1277952 hn
      by_contra! h
      have hh : q 1277952 + 0 + 2 ≤ 2 * q 488448 + q 301056 := by omega
      have hb := Nat.mul_le_mul_left 786432 hh
      omega)
  have h38 : f 489984 + f 297984 ≤ f 1277952 := pack 489984 297984 1277952 0 (by
      have hi489984 : 489984 * n + 0 < 786432 * (q 489984 + 1) := hi 489984
      have lo297984 : 786432 * q 297984 ≤ 297984 * n + 786431 := lo 297984
      clear * - hi489984 lo297984 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega) (by
      have lo489984 : 786432 * q 489984 ≤ 489984 * n + 0 := lo 489984
      have lo297984 : 786432 * q 297984 ≤ 297984 * n + 786431 := lo 297984
      have hi1277952 : 1277952 * n + 0 < 786432 * (q 1277952 + 1) := hi 1277952
      clear * - lo489984 lo297984 hi1277952 hn
      by_contra! h
      have hh : q 1277952 + 0 + 2 ≤ 2 * q 489984 + q 297984 := by omega
      have hb := Nat.mul_le_mul_left 786432 hh
      omega)
  have h39 : f 490752 + f 296448 ≤ f 1277952 := pack 490752 296448 1277952 0 (by
      have hi490752 : 490752 * n + 0 < 786432 * (q 490752 + 1) := hi 490752
      have lo296448 : 786432 * q 296448 ≤ 296448 * n + 786431 := lo 296448
      clear * - hi490752 lo296448 hn
      by_contra! h
      have hb := Nat.mul_le_mul_left 786432 (Nat.succ_le_of_lt h)
      omega) (by
      have lo490752 : 786432 * q 490752 ≤ 490752 * n + 0 := lo 490752
      have lo296448 : 786432 * q 296448 ≤ 296448 * n + 786431 := lo 296448
      have hi1277952 : 1277952 * n + 0 < 786432 * (q 1277952 + 1) := hi 1277952
      clear * - lo490752 lo296448 hi1277952 hn
      by_contra! h
      have hh : q 1277952 + 0 + 2 ≤ 2 * q 490752 + q 296448 := by omega
      have hb := Nat.mul_le_mul_left 786432 hh
      omega)
  have combined :=
    (add_le_add
      (add_le_add
        (add_le_add
          (add_le_add
            (add_le_add (Nat.mul_le_mul_left 108 h1) (Nat.mul_le_mul_left 8 h2))
            (add_le_add (Nat.mul_le_mul_left 8 h3) (Nat.mul_le_mul_left 24 h4)))
          (add_le_add
            (add_le_add (Nat.mul_le_mul_left 16 h5) (Nat.mul_le_mul_left 24 h6))
            (add_le_add
              (Nat.mul_le_mul_left 8 h7)
              (add_le_add (Nat.mul_le_mul_left 16 h8) (Nat.mul_le_mul_left 16 h9)))))
        (add_le_add
          (add_le_add
            (add_le_add (Nat.mul_le_mul_left 110 h10) (Nat.mul_le_mul_left 220 h11))
            (add_le_add
              (Nat.mul_le_mul_left 220 h12)
              (add_le_add (Nat.mul_le_mul_left 112 h13) (Nat.mul_le_mul_left 661 h14))))
          (add_le_add
            (add_le_add (Nat.mul_le_mul_left 1322 h15) (Nat.mul_le_mul_left 1322 h16))
            (add_le_add
              (Nat.mul_le_mul_left 1322 h17)
              (add_le_add (Nat.mul_le_mul_left 1322 h18) (Nat.mul_le_mul_left 1322 h19))))))
      (add_le_add
        (add_le_add
          (add_le_add
            (add_le_add (Nat.mul_le_mul_left 662 h20) (Nat.mul_le_mul_left 662 h21))
            (add_le_add
              (Nat.mul_le_mul_left 8 h22)
              (add_le_add (Nat.mul_le_mul_left 8 h23) (Nat.mul_le_mul_left 12 h24))))
          (add_le_add
            (add_le_add (Nat.mul_le_mul_left 16 h25) (Nat.mul_le_mul_left 24 h26))
            (add_le_add
              (Nat.mul_le_mul_left 16 h27)
              (add_le_add (Nat.mul_le_mul_left 24 h28) (Nat.mul_le_mul_left 16 h29)))))
        (add_le_add
          (add_le_add
            (add_le_add (Nat.mul_le_mul_left 220 h30) (Nat.mul_le_mul_left 220 h31))
            (add_le_add
              (Nat.mul_le_mul_left 220 h32)
              (add_le_add (Nat.mul_le_mul_left 1322 h33) (Nat.mul_le_mul_left 1322 h34))))
          (add_le_add
            (add_le_add (Nat.mul_le_mul_left 1322 h35) (Nat.mul_le_mul_left 1322 h36))
            (add_le_add
              (Nat.mul_le_mul_left 1322 h37)
              (add_le_add (Nat.mul_le_mul_left 1322 h38) (Nat.mul_le_mul_left 662 h39)))))))

  change 8595 * f 786432 ≤ 8594 * f 1277952 + 1444
  clear * - combined
  omega


/-- Rounding the lower half of the grid up and the upper half down preserves
the high-weight constraints at the two main scales. The small allowance below
accounts for the intermediate packing rows that can lose one or two sites. -/
private theorem hinge_rounded (u : ℕ → ℕ) (hu : Monotone u)
    (hs : ∀ a b, u (a+b) ≤ u a + u b)
    (hp : ∀ a b, b ≤ a → u a + u b ≤ u (2*a+b-1))
    (hshift : ∀ x t, u (x+t) ≤ u x + t) (hcard : ∀ n, u n ≤ n) (n : ℕ) :
    8595 * u n ≤ 8594 * u (13*n/8) + 1444 := by
  by_cases hn : n < 32
  · have hm := hu (show n ≤ 13*n/8 by omega)
    have hv := hcard n
    omega
  let offset (i : ℕ) := if i ≤ 393216 then 786431 else 0
  let q (i : ℕ) := (i*n + offset i)/786432
  have lower (i : ℕ) : 786432 * q i ≤ i*n+offset i := Nat.mul_div_le _ _
  have upper (i : ℕ) : i*n+offset i < 786432*(q i+1) := Nat.lt_mul_div_succ _ (by decide)
  have h := hinge_rows u hu hs hp hshift n (by omega) q lower upper
  have e1 : q 786432 = n := by
    change 786432*n/786432 = n
    exact Nat.mul_div_cancel_left _ (by decide)
  have e2 : q 1277952 = 13*n/8 := by
    change 1277952*n/786432 = 13*n/8
    have same : 1277952*n = 98304*(13*n) := by omega
    rw [same]
    exact Nat.mul_div_mul_left (13*n) 8 (by decide : 0 < 98304)
  rwa [e1,e2] at h

/-- Uniform quantitative growth for the shorter dilation 13/8, at every integer. -/
theorem thirteen_eighths_uniform {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    8595 * r k n ≤ 8594 * r k (13*n/8) + 1444 := by
  have hk' : 1 < k := by omega
  have hc (m : ℕ) : r k m ≤ m := by
    obtain ⟨s,hs,-,he⟩ := exists_maximizer hk' m
    simpa [he] using card_le_card hs
  exact hinge_rounded (r k) (r_mono hk') (r_add_le hk') (fun _ _ h => two_block hk h)
    (fun x t => (r_add_le hk' x t).trans (Nat.add_le_add_left (hc t) _)) hc n

end Erdos142Doubling
