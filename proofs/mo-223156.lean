import OMAStatements.S_mo_223156
import Mathlib

open OMA.S_mo_223156 in
theorem OMA.solution : type_of% @OMA.S_mo_223156.main := by
  have havoid : ∀ (k M : ℕ) [NeZero M] (bad : List ℤ) (R : Finset (ZMod M)),
      (∀ x : ZMod M, x ^ k ∈ R ∧ -(x ^ k) ∈ R) →
      (∀ r₁ ∈ R, ∀ r₂ ∈ R, ∀ r₃ ∈ R, ((r₁ + r₂ + r₃).val : ℤ) ∉ bad) →
      Avoids k M bad := by
    intro k M _ bad R hR hcheck n ⟨x, y, z, a, b, c, ha, hb, hc, hn⟩
    rw [hn]
    have hmem : ∀ (s t : ℤ), (s = 1 ∨ s = -1) → ((s * t ^ k : ℤ) : ZMod M) ∈ R := by
      intro s t hs
      rcases hs with rfl | rfl
      · simpa using (hR (t : ZMod M)).1
      · simpa using (hR (t : ZMod M)).2
    have hsum : ((a * x ^ k + b * y ^ k + c * z ^ k : ℤ) : ZMod M) ∈
        (R.product R |>.product R).image (fun p => p.1.1 + p.1.2 + p.2) := by
      push_cast
      exact Finset.mem_image.mpr ⟨((((a * x ^ k : ℤ) : ZMod M), ((b * y ^ k : ℤ) : ZMod M)), ((c * z ^ k : ℤ) : ZMod M)),
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hmem a x ha, hmem b y hb⟩, hmem c z hc⟩, by push_cast; rfl⟩
    rcases Finset.mem_image.mp hsum with ⟨⟨⟨r₁, r₂⟩, r₃⟩, hp, heq⟩
    have hp11 : r₁ ∈ R := (Finset.mem_product.mp (Finset.mem_product.mp hp).1).1
    have hp12 : r₂ ∈ R := (Finset.mem_product.mp (Finset.mem_product.mp hp).1).2
    have hp2 : r₃ ∈ R := (Finset.mem_product.mp hp).2
    have hmod : (a * x ^ k + b * y ^ k + c * z ^ k) % (M : ℤ) =
        (((a * x ^ k + b * y ^ k + c * z ^ k : ℤ) : ZMod M).val : ℤ) := by
      rw [ZMod.val_intCast]
    rw [hmod, ← heq]
    exact hcheck r₁ hp11 r₂ hp12 r₃ hp2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext n
    simp only [Set.mem_univ, iff_true, S, Set.mem_ofPred_eq]
    rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m + 1, m, 1, 1, -1, -1, Or.inl rfl, Or.inr rfl, Or.inr rfl, by ring⟩
    · exact ⟨m + 3, m + 2, 2, 1, -1, -1, Or.inl rfl, Or.inr rfl, Or.inr rfl, by ring⟩
  · exact havoid 3 9 [4, 5] {0, 1, 8} (by decide) (by decide)
  · exact havoid 4 8 [4] {0, 1, 7} (by decide) (by decide)
  · exact havoid 5 11 [4, 5, 6, 7] {0, 1, 10} (by decide) (by decide)
  · exact havoid 6 9 [4, 5] {0, 1, 8} (by decide) (by decide)
  · exact havoid 6 13 [4, 5, 6, 7, 8, 9] {0, 1, 12} (by decide) (by decide)
  · exact havoid 7 29 [8, 9, 20, 21] {0, 1, 12, 17, 28} (by decide) (by decide)
  · exact havoid 7 43 [10, 16, 17, 26, 27, 33] {0, 1, 6, 7, 36, 37, 42} (by decide)
      (by
        let L : List (ZMod 43) := [0, 1, 6, 7, 36, 37, 42]
        have hL : ∀ r ∈ ({0, 1, 6, 7, 36, 37, 42} : Finset (ZMod 43)), r ∈ L := by
          intro r hr; simp [L] at hr ⊢; exact hr
        have hok : L.all (fun r₁ => L.all (fun r₂ => L.all (fun r₃ =>
            decide (((r₁ + r₂ + r₃).val : ℤ) ∉ [10, 16, 17, 26, 27, 33])))) = true := by decide
        intro r₁ h1 r₂ h2 r₃ h3
        have h := (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hok r₁ (hL r₁ h1)) r₂ (hL r₂ h2)) r₃ (hL r₃ h3))
        exact of_decide_eq_true h)
  · exact havoid 7 49 [4, 9, 15, 22, 23, 24, 25, 26, 27, 34, 40, 45] {0, 1, 18, 19, 30, 31, 48} (by decide)
      (by
        let L : List (ZMod 49) := [0, 1, 18, 19, 30, 31, 48]
        have hL : ∀ r ∈ ({0, 1, 18, 19, 30, 31, 48} : Finset (ZMod 49)), r ∈ L := by
          intro r hr; simp [L] at hr ⊢; exact hr
        have hok : L.all (fun r₁ => L.all (fun r₂ => L.all (fun r₃ =>
            decide (((r₁ + r₂ + r₃).val : ℤ) ∉ [4, 9, 15, 22, 23, 24, 25, 26, 27, 34, 40, 45])))) = true := by decide
        intro r₁ h1 r₂ h2 r₃ h3
        have h := (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hok r₁ (hL r₁ h1)) r₂ (hL r₂ h2)) r₃ (hL r₃ h3))
        exact of_decide_eq_true h)
