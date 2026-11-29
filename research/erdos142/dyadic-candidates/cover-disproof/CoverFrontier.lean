import CoverDisproof
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R3

/-! Four consequences of the independently checked disproof and the registered reductions. -/

/- Verified sibling from proofs/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R1.H1.R1.H1.lean. -/
namespace Erdos142Exclusion_dyadic

/- A separated copy of an extremal set preserves all the original points.
Iterating two copies in intervals of triple length supplies the dense cutoff.
Credit: @kaleidoKurt. -/

namespace OMA.Erdos142Amplification

open Filter Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R2 OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1

/-- Two four-free sets can be placed in separate intervals without introducing a
four-term progression. This lets the set that forces many colors differ from
the set that realizes the maximum density. -/
theorem separated_four_free {N b : ℕ} {X Y : Finset ℕ} (gap : 2*N ≤ b)
    (hX : X ⊆ Finset.Icc 1 N) (hY : Y ⊆ Finset.Icc 1 N)
    (fX : (X : Set ℕ).IsAPOfLengthFree 4) (fY : (Y : Set ℕ).IsAPOfLengthFree 4) :
    ((X ∪ Y.image (fun y => b+y) : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4 := by
  apply free_of_noAP (k := 4) (by decide)
  rintro ⟨a, d, hd, h⟩
  have lanes (i : ℕ) (hi : i < 4) :
      a+i*d ≤ N ∨ (b < a+i*d ∧ a+i*d ≤ b+N) := by
    rcases Finset.mem_union.mp (h i hi) with hx | hy
    · exact Or.inl (Finset.mem_Icc.mp (hX hx)).2
    · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hy
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hY hy)
      exact Or.inr ⟨by omega, by omega⟩
  have same : a+3*d ≤ N ∨ b < a := by
    have h0 := lanes 0 (by decide)
    have h1 := lanes 1 (by decide)
    have h2 := lanes 2 (by decide)
    have h3 := lanes 3 (by decide)
    omega
  rcases same with hlow | hhigh
  · apply no_positive_step
        (k := 4) (by decide) fX ⟨a, d, hd, ?_⟩
    intro i hi
    rcases Finset.mem_union.mp (h i hi) with hx | hy
    · exact hx
    · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hy
      have hypos := (Finset.mem_Icc.mp (hY hy)).1
      have hid := Nat.mul_le_mul_right d (show i ≤ 3 by omega)
      omega
  · apply no_positive_step
        (k := 4) (by decide) fY ⟨a-b, d, hd, ?_⟩
    intro i hi
    rcases Finset.mem_union.mp (h i hi) with hx | hy
    · have hu := (Finset.mem_Icc.mp (hX hx)).2
      omega
    · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hy
      have heq : a-b+i*d = y := by omega
      exact heq ▸ hy

/-- One construction controls the containing interval, cardinality and absence of four-term progressions. -/
private theorem pack {L b : ℕ} {X Y : Finset ℕ} (gap : 2*L ≤ b)
    (hX : X ⊆ Finset.Icc 1 L) (hY : Y ⊆ Finset.Icc 1 L)
    (fX : (X : Set ℕ).IsAPOfLengthFree 4) (fY : (Y : Set ℕ).IsAPOfLengthFree 4) :
    ∃ Z : Finset ℕ, X ⊆ Z ∧ Z ⊆ Finset.Icc 1 (b+L) ∧
      (Z : Set ℕ).IsAPOfLengthFree 4 ∧ Z.card = X.card + Y.card := by
  classical
  let T := Y.image (fun y => b+y)
  have shifted {x : ℕ} (hx : x ∈ T) : b < x ∧ x ≤ b+L := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_Icc.mp (hY hy)
    omega
  have disj : Disjoint X T := Finset.disjoint_left.mpr (by
    intro x hx ht
    have := Finset.mem_Icc.mp (hX hx)
    have := shifted ht
    omega)
  refine ⟨X ∪ T, Finset.subset_union_left, ?_, separated_four_free gap hX hY fX fY, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · have := Finset.mem_Icc.mp (hX h)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · have := shifted h
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [Finset.card_union_of_disjoint disj]
    exact congrArg (X.card + ·) (Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h))

private theorem extremal_threefold (N : ℕ) : 2*r 4 N ≤ r 4 (3*N) := by
  obtain ⟨Y, hY, fY, hc⟩ := extremizer (k := 4) (by decide) N
  obtain ⟨Z, _, sub, free, card⟩ := pack (b := 2*N) le_rfl hY hY fY fY
  rw [show 2*N+N=3*N by omega] at sub
  have bound : Z.card ≤ r 4 (3*N) := card_le_maxCard sub free
  omega

theorem ternary_extremal (j : ℕ) : 2^j ≤ r 4 (3^j) := by
  induction j with
  | zero =>
    have free : (({1} : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4 := by
      apply free_of_noAP (k := 4) (by decide)
      rintro ⟨a, d, hd, h⟩
      have h₀ := h 0 (by decide)
      have h₁ := h 1 (by decide)
      simp at h₀ h₁
      omega
    simpa using card_le_maxCard
      (N := 1) (by simp : ({1} : Finset ℕ) ⊆ Finset.Icc 1 1) free
  | succ j ih =>
    simpa [pow_succ, Nat.mul_comm] using
      (Nat.mul_le_mul_left 2 ih).trans (extremal_threefold (3^j))

/-- Every interval beyond a fixed finite size has a four-free set with square
larger than four times the length. -/
theorem eventually_large_extremal : ∀ᶠ N : ℕ in atTop, 4*N < (r 4 N)^2 := by
  have scale (j : ℕ) (hj : 9 ≤ j) : 12*3^j < 4^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [pow_succ, pow_succ]
      omega
  filter_upwards [Filter.eventually_ge_atTop (3^9 : ℕ)] with N hN
  let j := Nat.log 3 N
  have hj : 9 ≤ j := Nat.le_log_of_pow_le (by decide) hN
  have hlow : 3^j ≤ N := Nat.pow_log_le_self 3 (by omega)
  have hhigh : N < 3^j*3 := by
    simpa [j, pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 3) N
  have bound : 2^j ≤ r 4 N := (ternary_extremal j).trans
    (maxCard_monotone 4 hlow)
  have squared := Nat.pow_le_pow_left bound 2
  have hpow : (2^j : ℕ)^2 = 4^j := by
    rw [← Nat.pow_mul, Nat.mul_comm j 2, Nat.pow_mul]
  calc
    4*N < 12*3^j := by omega
    _ < 4^j := scale j hj
    _ = (2^j)^2 := hpow.symm
    _ ≤ (r 4 N)^2 := squared

/-- An extremal set in the second interval supplies the density. -/
theorem establish_amplification : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1.H1 := by
  filter_upwards [eventually_large_extremal] with L hlarge
  intro X hX fX
  obtain ⟨Y, hY, fY, hc⟩ := extremizer (k := 4) (by decide) L
  obtain ⟨Z, inc, sub, free, card⟩ := pack (b := 3*L) (by omega) hX hY fX fY
  rw [show 3*L+L=4*L by omega] at sub
  exact ⟨Z, inc, sub, free, by omega, hlarge.trans_le (Nat.pow_le_pow_left (by omega : r 4 L ≤ Z.card) 2)⟩

end OMA.Erdos142Amplification

theorem sibling : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1.H1 :=
  OMA.Erdos142Amplification.establish_amplification
end Erdos142Exclusion_dyadic

/- Verified sibling from proofs/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R1.H1.R1.H2.R1.H1.lean. -/
namespace Erdos142Exclusion_crossing

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R1.H1.R1.H2.R1
-- Credit: @futurum-dev
-- The helper lemma apFree_iff is copied from the merged reduction Erdos142.erdos_142.variants.lower.R3 (credit @mucoucah).

/- Hall's marriage theorem. Join i to j when A i ∪ B j has no crossing progression. For a set I of left indices
with neighbourhood N, the hypothesis applied to I and the complement of N gives |I| + (q - |N|) <= q, which is
Hall's condition. An injection f with i joined to f i is a bijection of Fin q, and C i = A i ∪ B (f i) is free of
three-term progressions: a progression in it lies in A i, or in B (f i), or crosses D. -/

namespace OMA142Hall

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

end OMA142Hall

open Finset OMA142Hall in
theorem sibling : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.H1 := by
  classical
  intro q D A B hA hB hH0
  let crosses : ℕ → Finset ℕ → Prop := fun D S =>
    ∃ a d : ℕ, 0 < d ∧ a ≤ D ∧ D < a + 2 * d ∧ a ∈ S ∧ a + d ∈ S ∧ a + 2 * d ∈ S
  have hH : ∀ I J : Finset (Fin q), q < I.card + J.card →
      ∃ i ∈ I, ∃ j ∈ J, ¬ crosses D (A i ∪ B j) := hH0
  have hall : ∀ I : Finset (Fin q), I.card ≤
      (I.biUnion (fun i => univ.filter (fun j => ¬ crosses D (A i ∪ B j)))).card := by
    intro I
    by_contra hlt
    rw [not_le] at hlt
    have hc := Finset.card_compl (I.biUnion (fun i => univ.filter (fun j => ¬ crosses D (A i ∪ B j))))
    rw [Fintype.card_fin] at hc
    have hle := Finset.card_le_univ (I.biUnion (fun i => univ.filter (fun j => ¬ crosses D (A i ∪ B j))))
    rw [Fintype.card_fin] at hle
    obtain ⟨i, hi, j, hj, hij⟩ := hH I
      (I.biUnion (fun i => univ.filter (fun j => ¬ crosses D (A i ∪ B j))))ᶜ (by omega)
    exact (Finset.mem_compl.mp hj) (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩)
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).mp hall
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hf
  refine ⟨fun i => A i ∪ B (f i), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_left _ hxi⟩
    · obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp h
      obtain ⟨i, rfl⟩ := hsurj j
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_right _ hxj⟩
  · intro i
    have hcr : ¬ crosses D (A i ∪ B (f i)) := (Finset.mem_filter.mp (hft i)).2
    have hAi := (apFree_iff (by norm_num : 1 < 3)).mp (hA i).2
    have hBi := (apFree_iff (by norm_num : 1 < 3)).mp (hB (f i)).2
    refine (apFree_iff (by norm_num : 1 < 3)).mpr ?_
    rintro ⟨a, d, hd, h⟩
    have h0 : a ∈ A i ∪ B (f i) := by simpa using h 0 (by norm_num)
    have h1 : a + d ∈ A i ∪ B (f i) := by simpa using h 1 (by norm_num)
    have h2 : a + 2 * d ∈ A i ∪ B (f i) := by simpa using h 2 (by norm_num)
    have hAr : ∀ x ∈ A i, 1 ≤ x ∧ x ≤ D := fun x hx => Finset.mem_Icc.mp ((hA i).1 hx)
    have hBr : ∀ x ∈ B (f i), D + 1 ≤ x ∧ x ≤ 2 * D := fun x hx => Finset.mem_Icc.mp ((hB (f i)).1 hx)
    by_cases hlow : a + 2 * d ≤ D
    · refine hAi ⟨a, d, hd, fun k hk => ?_⟩
      have hk' := h k hk
      rw [Finset.mem_coe] at hk' ⊢
      rcases Finset.mem_union.mp hk' with hx | hx
      · exact hx
      · have := (hBr _ hx).1
        have : k * d ≤ 2 * d := Nat.mul_le_mul_right d (by omega)
        omega
    · by_cases hhigh : D < a
      · refine hBi ⟨a, d, hd, fun k hk => ?_⟩
        have hk' := h k hk
        rw [Finset.mem_coe] at hk' ⊢
        rcases Finset.mem_union.mp hk' with hx | hx
        · have := (hAr _ hx).2
          omega
        · exact hx
      · exact hcr ⟨a, d, hd, by omega, by omega, h0, h1, h2⟩
end Erdos142Exclusion_crossing

/- Verified sibling from proofs/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R1.H1.R2.H1.lean. -/
namespace Erdos142Exclusion_triple_rich

/-
# Proof of Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R1.H1.R2.H1

Random `k`-coloring + alteration + ascending greedy cover:
If `S : Finset ℕ` has `E` nontrivial 3-APs with `2 * E ≤ k ^ 3 * (k + 1)` (`k > 0`),
averaging over all `k`-colorings `S → Fin k` yields a coloring with at most `E / k ^ 2`
monochromatic 3-APs, hence at most `k * (k + 1) / 2` monochromatic 3-APs. Picking one
point from each monochromatic triple gives a deleted set `D` with `2 * D.card ≤ k * (k + 1)`,
which is covered by `k` fresh 3-AP-free colors via ascending greedy extraction, while
the remaining `k` ordinary color classes on `S \ D` are 3-AP-free.
-/

namespace Erdos142Proof41693H1

open Finset
open scoped Classical

private lemma bridge (G : Finset ℕ)
    (h : ∀ a d : ℕ, 0 < d → a ∈ G → a + d ∈ G → a + 2 * d ∈ G → False) :
    (G : Set ℕ).IsAPOfLengthFree 3 := by
  intro t ht hAP
  exfalso
  obtain ⟨a, d, hcard, heq⟩ := hAP
  have h0 : a ∈ t := by rw [heq]; exact ⟨0, by decide, by simp⟩
  have h1 : a + d ∈ t := by rw [heq]; exact ⟨1, by decide, by simp⟩
  have h2 : a + 2 * d ∈ t := by rw [heq]; exact ⟨2, by decide, by simp [smul_eq_mul]⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have ht1 : t = {a} := by
      rw [heq]; ext x
      simp only [smul_zero, add_zero, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl; exact ⟨0, by decide, rfl⟩
    rw [ht1] at hcard; simp at hcard
  · exact h a d hd (Finset.mem_coe.mp (ht h0)) (Finset.mem_coe.mp (ht h1))
      (Finset.mem_coe.mp (ht h2))

private lemma greedy (S : Finset ℕ) :
    ∃ G ⊆ S, (∀ a d : ℕ, 0 < d → a ∈ G → a + d ∈ G → a + 2 * d ∈ G → False) ∧
      ∀ y ∈ S, y ∉ G → ∃ w ∈ G, ∃ z ∈ G, w < z ∧ y + w = 2 * z := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨∅, Finset.Subset.refl _, fun _ _ _ ha => by simp at ha, fun _ hy => by simp at hy⟩
  | insert x S hlt ih =>
    obtain ⟨G, hGS, hG, hrest⟩ := ih
    have hGlt : ∀ y ∈ G, y < x := fun y hy => hlt y (hGS hy)
    by_cases hfree : ∀ a d : ℕ, 0 < d → a ∈ insert x G → a + d ∈ insert x G → a + 2 * d ∈ insert x G → False
    · refine ⟨insert x G, Finset.insert_subset_insert x hGS, hfree, ?_⟩
      intro y hy hyG
      rw [Finset.mem_insert] at hy hyG
      push Not at hyG
      rcases hy with rfl | hy
      · exact absurd rfl hyG.1
      · obtain ⟨w, hw, z, hz, hwz, he⟩ := hrest y hy hyG.2
        exact ⟨w, Finset.mem_insert_of_mem hw, z, Finset.mem_insert_of_mem hz, hwz, he⟩
    · refine ⟨G, hGS.trans (Finset.subset_insert x S), hG, ?_⟩
      intro y hy hyG
      rw [Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · push Not at hfree
        obtain ⟨a, d, hd, ha, had, ha2d⟩ := hfree
        rw [Finset.mem_insert] at ha had ha2d
        rcases ha with ha | ha
        · rcases had with had | had
          · omega
          · have := hGlt _ had; omega
        rcases had with had | had
        · rcases ha2d with ha2d | ha2d
          · omega
          · have := hGlt _ ha2d; omega
        rcases ha2d with ha2d | ha2d
        · exact ⟨a, ha, a + d, had, by omega, by omega⟩
        · exact absurd (hG a d hd ha had ha2d) id
      · exact hrest y hy hyG

private lemma count_rest (G R : Finset ℕ)
    (h : ∀ y ∈ R, ∃ w ∈ G, ∃ z ∈ G, w < z ∧ y + w = 2 * z) :
    2 * R.card ≤ G.card * (G.card - 1) := by
  have h1 : R ⊆ ((G ×ˢ G).filter (fun p : ℕ × ℕ => p.1 < p.2)).image
      (fun p : ℕ × ℕ => 2 * p.2 - p.1) := by
    intro y hy
    obtain ⟨w, hw, z, hz, hwz, he⟩ := h y hy
    rw [Finset.mem_image]
    exact ⟨(w, z), by simp [hw, hz, hwz], by simp only; omega⟩
  have h2 : ((G ×ˢ G).filter (fun p : ℕ × ℕ => p.1 < p.2)).card ≤ (G.powersetCard 2).card := by
    apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => ({p.1, p.2} : Finset ℕ))
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      simp only [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair (by omega)⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hp.1.1
      · exact hp.1.2
    · intro p hp p' hp' he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hp'
      simp only at he
      have e1 : p.1 ∈ ({p'.1, p'.2} : Finset ℕ) := by rw [← he]; simp
      have e2 : p.2 ∈ ({p'.1, p'.2} : Finset ℕ) := by rw [← he]; simp
      have e3 : p'.1 ∈ ({p.1, p.2} : Finset ℕ) := by rw [he]; simp
      have e4 : p'.2 ∈ ({p.1, p.2} : Finset ℕ) := by rw [he]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at e1 e2 e3 e4
      exact Prod.ext (by omega) (by omega)
  have h3 := (Finset.card_le_card h1).trans (Finset.card_image_le.trans h2)
  rw [Finset.card_powersetCard, Nat.choose_two_right] at h3
  have := Nat.mul_div_le (G.card * (G.card - 1)) 2
  omega

private lemma rounds : ∀ (m : ℕ) (S : Finset ℕ), 2 * S.card ≤ m * (m + 1) →
    ∃ B : Fin m → Finset ℕ, S ⊆ Finset.univ.biUnion B ∧
      ∀ i, B i ⊆ S ∧ (∀ a d : ℕ, 0 < d → a ∈ B i → a + d ∈ B i → a + 2 * d ∈ B i → False) := by
  intro m
  induction m with
  | zero =>
    intro S hS
    have : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this
    exact ⟨fun _ => ∅, Finset.empty_subset _, fun i => i.elim0⟩
  | succ m ih =>
    intro S hS
    obtain ⟨G, hGS, hG, hrest⟩ := greedy S
    have hT := Finset.card_sdiff_add_card_eq_card hGS
    have hcnt := count_rest G (S \ G) fun y hy => by
      rw [Finset.mem_sdiff] at hy; exact hrest y hy.1 hy.2
    have hbound : 2 * (S \ G).card ≤ m * (m + 1) := by
      rcases Nat.lt_or_ge m G.card with hk | hk
      · nlinarith
      · calc 2 * (S \ G).card ≤ G.card * (G.card - 1) := hcnt
          _ ≤ m * (m + 1) := Nat.mul_le_mul hk (by omega)
    obtain ⟨B', hcov, hB'⟩ := ih (S \ G) hbound
    refine ⟨(Fin.cons G B' : Fin (m + 1) → Finset ℕ), ?_, ?_⟩
    · intro y hy
      rw [Finset.mem_biUnion]
      by_cases hyG : y ∈ G
      · exact ⟨0, Finset.mem_univ _, by simpa using hyG⟩
      · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hcov (Finset.mem_sdiff.mpr ⟨hy, hyG⟩))
        exact ⟨i.succ, Finset.mem_univ _, by simpa using hi⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using ⟨hGS, hG⟩
      · simp only [Fin.cons_succ]
        exact ⟨(hB' j).1.trans Finset.sdiff_subset, (hB' j).2⟩

private lemma constant_color_count {V : Type*} [Fintype V] (A : Finset V) (hA : A.card = 3) (k : ℕ) :
    k ^ 2 * ((Finset.univ : Finset (V → Fin k)).filter
      (fun c => ∃ i : Fin k, ∀ v ∈ A, c v = i)).card ≤ Fintype.card (V → Fin k) := by
  let X := fun i : Fin k => Fintype.piFinset (fun x : V => if x ∈ A then {i} else Finset.univ)
  have cover : ((Finset.univ : Finset (V → Fin k)).filter
      (fun c => ∃ i : Fin k, ∀ v ∈ A, c v = i)) ⊆ Finset.univ.biUnion X := by
    intro c hc
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hc).2
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Fintype.mem_piFinset.mpr fun v => ?_⟩
    by_cases hv : v ∈ A
    · simp [hv, hi v hv]
    · simp [hv]
  have cardX (i : Fin k) : (X i).card = k ^ (Fintype.card V - 3) := by
    simp only [X, Fintype.card_piFinset]
    have hprod : (∏ v : V, (if v ∈ A then ({i} : Finset (Fin k)) else Finset.univ).card) =
        ∏ v : V, (if v ∈ A then 1 else k) :=
      Finset.prod_congr rfl fun v _ => by split_ifs <;> simp
    rw [hprod, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    have hcomp : (Finset.univ.filter (fun v : V => v ∉ A)).card = Fintype.card V - 3 := by
      have hset : Finset.univ.filter (fun v : V => v ∉ A) = Finset.univ \ A := by
        ext v; simp
      rw [hset, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hA]
    rw [hcomp]
  have hle_bi : (Finset.univ.biUnion X).card ≤ k * k ^ (Fintype.card V - 3) := by
    calc (Finset.univ.biUnion X).card
        ≤ ∑ i : Fin k, (X i).card := Finset.card_biUnion_le
      _ = ∑ _i : Fin k, k ^ (Fintype.card V - 3) := Finset.sum_congr rfl fun i _ => cardX i
      _ = k * k ^ (Fintype.card V - 3) := by simp
  have hcardV : 3 ≤ Fintype.card V := by
    rw [← hA]; exact Finset.card_le_univ A
  calc
    k ^ 2 * ((Finset.univ : Finset (V → Fin k)).filter
        (fun c => ∃ i : Fin k, ∀ v ∈ A, c v = i)).card
        ≤ k ^ 2 * (Finset.univ.biUnion X).card := Nat.mul_le_mul_left _ (Finset.card_le_card cover)
    _ ≤ k ^ 2 * (k * k ^ (Fintype.card V - 3)) := Nat.mul_le_mul_left _ hle_bi
    _ = k ^ (3 + (Fintype.card V - 3)) := by rw [pow_add]; ring
    _ = Fintype.card (V → Fin k) := by
      rw [Nat.add_sub_of_le hcardV, Fintype.card_fun, Fintype.card_fin]

private lemma exists_good_coloring {V : Type*} [Fintype V] (E : Finset (Finset V))
    (hE : ∀ A ∈ E, A.card = 3) (k : ℕ) (hk : 0 < k) :
    ∃ (c : V → Fin k) (M : Finset (Finset V)),
      M ⊆ E ∧ (∀ A ∈ E, (∃ i : Fin k, ∀ v ∈ A, c v = i) → A ∈ M) ∧ k ^ 2 * M.card ≤ E.card := by
  have hsum_le : k ^ 2 * ∑ c : V → Fin k,
        (E.filter (fun A => ∃ i : Fin k, ∀ v ∈ A, c v = i)).card ≤
      E.card * Fintype.card (V → Fin k) := by
    have hswap : ∑ c : V → Fin k, (E.filter (fun A => ∃ i : Fin k, ∀ v ∈ A, c v = i)).card =
        ∑ A ∈ E, ((Finset.univ : Finset (V → Fin k)).filter
          (fun c => ∃ i : Fin k, ∀ v ∈ A, c v = i)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
    rw [hswap, Finset.mul_sum]
    calc
      ∑ A ∈ E, k ^ 2 * ((Finset.univ : Finset (V → Fin k)).filter
          (fun c => ∃ i : Fin k, ∀ v ∈ A, c v = i)).card
          ≤ ∑ _A ∈ E, Fintype.card (V → Fin k) :=
            Finset.sum_le_sum fun A hA => constant_color_count A (hE A hA) k
      _ = E.card * Fintype.card (V → Fin k) := by simp
  have hex : ∃ c : V → Fin k, k ^ 2 * (E.filter (fun A => ∃ i : Fin k, ∀ v ∈ A, c v = i)).card ≤ E.card := by
    by_contra hall
    push Not at hall
    have hstrict : E.card * Fintype.card (V → Fin k) <
        ∑ c : V → Fin k, k ^ 2 * (E.filter (fun A => ∃ i : Fin k, ∀ v ∈ A, c v = i)).card := by
      calc
        E.card * Fintype.card (V → Fin k)
            = ∑ _c : V → Fin k, E.card := by simp [mul_comm]
        _ < ∑ c : V → Fin k, k ^ 2 * (E.filter (fun A => ∃ i : Fin k, ∀ v ∈ A, c v = i)).card := by
            refine Finset.sum_lt_sum_of_nonempty ?_ fun c _ => hall c
            rw [Finset.univ_nonempty_iff]
            exact ⟨fun _ => ⟨0, hk⟩⟩
    rw [← Finset.mul_sum] at hstrict
    omega
  obtain ⟨c, hc⟩ := hex
  exact ⟨c, E.filter (fun A => ∃ i : Fin k, ∀ v ∈ A, c v = i), Finset.filter_subset _ _,
    fun A hAE hmono => Finset.mem_filter.mpr ⟨hAE, hmono⟩, hc⟩

theorem coloring_cover :
    ∀ (S : Finset ℕ) (k : ℕ), 0 < k →
      2 * ((S.powersetCard 3).filter (fun A => ∃ a d : ℕ, 0 < d ∧ A = {a, a + d, a + 2 * d})).card ≤ k ^ 3 * (k + 1) →
      ∃ B : Fin (k + k) → Finset ℕ, S ⊆ Finset.univ.biUnion B ∧
        ∀ i, B i ⊆ S ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  intro S k hk hE_bd
  let E : Finset (Finset ℕ) :=
    (S.powersetCard 3).filter (fun A => ∃ a d : ℕ, 0 < d ∧ A = {a, a + d, a + 2 * d})
  let V := {x : ℕ // x ∈ S}
  let liftA : Finset ℕ → Finset V := fun A => Finset.univ.filter (fun v : V => v.1 ∈ A)
  have hlift_inj : Set.InjOn liftA (E : Set (Finset ℕ)) := by
    intro A₁ hA₁ A₂ hA₂ heq
    have hsub₁ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA₁).1).1
    have hsub₂ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA₂).1).1
    ext x
    constructor
    · intro hx
      have hm : (⟨x, hsub₁ hx⟩ : V) ∈ liftA A₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      rw [heq] at hm
      exact (Finset.mem_filter.mp hm).2
    · intro hx
      have hm : (⟨x, hsub₂ hx⟩ : V) ∈ liftA A₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      rw [← heq] at hm
      exact (Finset.mem_filter.mp hm).2
  have hlift_card : ∀ A ∈ E, (liftA A).card = 3 := by
    intro A hA
    have hAp := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1
    have hbij : (liftA A).card = A.card := by
      refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
      · intro v hv; exact (Finset.mem_filter.mp hv).2
      · intro v₁ _ v₂ _ h; exact Subtype.ext h
      · intro x hx
        exact ⟨⟨x, hAp.1 hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    rw [hbij, hAp.2]
  let EV : Finset (Finset V) := E.image liftA
  have hEV_card : EV.card = E.card := Finset.card_image_of_injOn hlift_inj
  have hEV_three : ∀ T ∈ EV, T.card = 3 := by
    intro T hT
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hT
    exact hlift_card A hA
  obtain ⟨c, MV, hMV_sub, hMV_mono, hMV_bd⟩ := exists_good_coloring EV hEV_three k hk
  have hM_bd : 2 * MV.card ≤ k * (k + 1) := by
    have h1 : k ^ 2 * (2 * MV.card) ≤ k ^ 2 * (k * (k + 1)) := by
      calc
        k ^ 2 * (2 * MV.card) = 2 * (k ^ 2 * MV.card) := by ring
        _ ≤ 2 * EV.card := Nat.mul_le_mul_left 2 hMV_bd
        _ = 2 * E.card := by rw [hEV_card]
        _ ≤ k ^ 3 * (k + 1) := hE_bd
        _ = k ^ 2 * (k * (k + 1)) := by ring
    exact Nat.le_of_mul_le_mul_left h1 (pow_pos hk 2)
  let pick : Finset V → ℕ := fun T => if h : T.Nonempty then h.choose.1 else 0
  have hpick_mem : ∀ T ∈ MV, ∃ v ∈ T, pick T = v.1 := by
    intro T hT
    have hT3 : T.card = 3 := hEV_three T (hMV_sub hT)
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨hne.choose, hne.choose_spec, by simp only [pick, dif_pos hne]⟩
  let D : Finset ℕ := MV.image pick
  have hDsub : D ⊆ S := by
    intro x hx
    obtain ⟨T, hTM, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, _, hv⟩ := hpick_mem T hTM
    rw [hv]
    exact v.2
  have hD_bd : 2 * D.card ≤ k * (k + 1) := by
    have hcard_D : D.card ≤ MV.card := Finset.card_image_le
    omega
  obtain ⟨F, hFcov, hF⟩ := rounds k D hD_bd
  let G : Fin k → Finset ℕ := fun j => S.filter (fun x => x ∉ D ∧ ∃ hx : x ∈ S, c ⟨x, hx⟩ = j)
  have hGfree : ∀ j : Fin k, ∀ a d : ℕ, 0 < d → a ∈ G j → a + d ∈ G j → a + 2 * d ∈ G j → False := by
    intro j a d hd ha h1 h2
    obtain ⟨haS, haD, _, hca⟩ := Finset.mem_filter.mp ha
    obtain ⟨h1S, h1D, _, hc1⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2S, h2D, _, hc2⟩ := Finset.mem_filter.mp h2
    let A : Finset ℕ := {a, a + d, a + 2 * d}
    have hAE : A ∈ E := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, a, d, hd, rfl⟩
      · intro x hx
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · exact Finset.card_eq_three.mpr ⟨a, a + d, a + 2 * d, by omega, by omega, by omega, rfl⟩
    have hTEV : liftA A ∈ EV := Finset.mem_image.mpr ⟨A, hAE, rfl⟩
    have hTmono : ∃ i : Fin k, ∀ v ∈ liftA A, c v = i := by
      refine ⟨j, fun v hv => ?_⟩
      have hvA : v.1 ∈ A := (Finset.mem_filter.mp hv).2
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hvA
      rcases hvA with h | h | h
      · have : v = ⟨a, haS⟩ := Subtype.ext h; rwa [this]
      · have : v = ⟨a + d, h1S⟩ := Subtype.ext h; rwa [this]
      · have : v = ⟨a + 2 * d, h2S⟩ := Subtype.ext h; rwa [this]
    have hTM : liftA A ∈ MV := hMV_mono (liftA A) hTEV hTmono
    have hpD : pick (liftA A) ∈ D := Finset.mem_image.mpr ⟨liftA A, hTM, rfl⟩
    obtain ⟨v, hvT, hvp⟩ := hpick_mem (liftA A) hTM
    have hvA : v.1 ∈ A := (Finset.mem_filter.mp hvT).2
    rw [hvp] at hpD
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hvA
    rcases hvA with h | h | h
    · exact haD (h ▸ hpD)
    · exact h1D (h ▸ hpD)
    · exact h2D (h ▸ hpD)
  refine ⟨Fin.addCases G F, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_biUnion]
    by_cases hxD : x ∈ D
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (hFcov hxD)
      exact ⟨Fin.natAdd k j, Finset.mem_univ _, by rw [Fin.addCases_right]; exact hj⟩
    · refine ⟨Fin.castAdd k (c ⟨x, hx⟩), Finset.mem_univ _, ?_⟩
      simp only [Fin.addCases_left]
      exact Finset.mem_filter.mpr ⟨hx, hxD, hx, rfl⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.addCases_left]
      exact ⟨Finset.filter_subset _ _, bridge (G j) (hGfree j)⟩
    · simp only [Fin.addCases_right]
      exact ⟨(hF j).1.trans hDsub, bridge (F j) (hF j).2⟩

end Erdos142Proof41693H1

theorem sibling : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2.H1 := Erdos142Proof41693H1.coloring_cover
end Erdos142Exclusion_triple_rich

/- Verified sibling from proofs/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R1.H1.R3.H1.lean. -/
namespace Erdos142Exclusion_behrend_dense

/-
Behrend's lower bound for three-term-progression-free sets. The analytic content is
Mathlib's `Behrend.roth_lower_bound` (constant 4, every N); what is added here is only
the bridge from Mathlib's `rothNumberNat` (subsets of `range N`) to the extremal number
`r 3 N` of this project (subsets of `Icc 1 N`), by shifting a set by one. It uses the
lemmas `free_of_noAP` and `card_le_maxCard` of the reductions R2.H1.R1 and R2 on main.
-/

namespace E142W

open Erdos142 Filter Real

lemma roth_le_r_three (L : ℕ) : rothNumberNat L ≤ r 3 L := by
  obtain ⟨t, ht, hcard, hfree⟩ := rothNumberNat_spec L
  have hS : t.image (· + 1) ⊆ Finset.Icc 1 L := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_range.mp (ht hy)
    simp only [Finset.mem_Icc]; omega
  have hSc : (t.image (· + 1)).card = t.card :=
    Finset.card_image_of_injective _ (add_left_injective 1)
  have hfS : ((t.image (· + 1) : Finset ℕ) : Set ℕ).IsAPOfLengthFree ((3 : ℕ) : ℕ∞) := by
    apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by norm_num)
    rintro ⟨a, d, hd, hmem⟩
    have h0 := hmem 0 (by norm_num)
    have h1 := hmem 1 (by norm_num)
    have h2 := hmem 2 (by norm_num)
    simp only [Finset.mem_image] at h0 h1 h2
    obtain ⟨x0, hx0, e0⟩ := h0
    obtain ⟨x1, hx1, e1⟩ := h1
    obtain ⟨x2, hx2, e2⟩ := h2
    have := threeAPFree_iff_eq_right.mp hfree (Finset.mem_coe.mpr hx0)
      (Finset.mem_coe.mpr hx1) (Finset.mem_coe.mpr hx2) (by omega)
    omega
  have := OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard hS hfS
  rw [← hcard, ← hSc]; exact this

end E142W

theorem sibling : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R3.H1 := by
  refine ⟨4, by norm_num, Filter.Eventually.of_forall fun N => ?_⟩
  have hB := Behrend.roth_lower_bound (N := N)
  have hle : (rothNumberNat N : ℝ) ≤ (Erdos142.r 3 N : ℝ) := by
    exact_mod_cast E142W.roth_le_r_three N
  exact hB.trans hle
end Erdos142Exclusion_behrend_dense
theorem Erdos142CoverExclusion.dyadic : ¬ OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1.H2 :=
  fun h => Erdos142DenseCover.disproof (OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1.main Erdos142Exclusion_dyadic.sibling h)

theorem Erdos142CoverExclusion.crossing : ¬ OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.H2 :=
  fun h => Erdos142CoverExclusion.dyadic (OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.main Erdos142Exclusion_crossing.sibling h)

theorem Erdos142CoverExclusion.triple_rich : ¬ OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2.H2 :=
  fun h => Erdos142DenseCover.disproof (OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2.main Erdos142Exclusion_triple_rich.sibling h)

theorem Erdos142CoverExclusion.behrend_dense : ¬ OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R3.H2 :=
  fun h => Erdos142DenseCover.disproof (OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R3.main Erdos142Exclusion_behrend_dense.sibling h)

#print axioms Erdos142CoverExclusion.dyadic
#print axioms Erdos142CoverExclusion.crossing
#print axioms Erdos142CoverExclusion.triple_rich
#print axioms Erdos142CoverExclusion.behrend_dense
