import OMAStatements.S_arxiv_1803_02492
import Mathlib

-- Every quadrilateral S in Q₁ has a unique vertex x with S ⊆ halfDisk n x (take the vertex of S
-- nearest to i clockwise; two such vertices are antipodal and leave no room for a third). So
-- S ↦ (x, S \ {x}) is a bijection onto pairs (x, 3-subset of the other n+1 vertices of the
-- half-disk from x), giving |Q₁| = (2n+2) * binom(n+1, 3) = (binom(2n+2,4) - binom(n+1,2)) / 2.

namespace OMA.Proof_arxiv_1803_02492

open OMA.S_arxiv_1803_02492

theorem mem_hd {n : ℕ} {i x : ZMod (2 * n + 2)} : x ∈ halfDisk n i ↔ (x - i).val ≤ n + 1 := by
  simp [halfDisk]

theorem self_mem_hd (n : ℕ) (x : ZMod (2 * n + 2)) : x ∈ halfDisk n x := by
  rw [mem_hd, sub_self, ZMod.val_zero]; omega

theorem uniq {n : ℕ} {x y z : ZMod (2 * n + 2)} (hxy : x ≠ y)
    (h1 : (y - x).val ≤ n + 1) (h2 : (x - y).val ≤ n + 1)
    (h3 : (z - x).val ≤ n + 1) (h4 : (z - y).val ≤ n + 1) : z = x ∨ z = y := by
  have hne : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have hneg : (x - y).val = (2 * n + 2) - (y - x).val := by
    rw [show x - y = -(y - x) by abel, ZMod.neg_val, if_neg hne]
  have hyx : (y - x).val = n + 1 := by omega
  have hadd : (z - x).val = ((z - y).val + (y - x).val) % (2 * n + 2) := by
    rw [← ZMod.val_add]; congr 1; abel
  rw [hyx] at hadd
  by_cases e0 : (z - y).val = 0
  · right; exact sub_eq_zero.mp ((ZMod.val_eq_zero _).mp e0)
  by_cases e1 : (z - y).val = n + 1
  · left
    rw [e1, show n + 1 + (n + 1) = 2 * n + 2 by ring, Nat.mod_self] at hadd
    exact sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hadd)
  · exfalso
    rw [Nat.mod_eq_of_lt (by omega)] at hadd
    omega

theorem exists_first {n : ℕ} {S : Finset (ZMod (2 * n + 2))} {i : ZMod (2 * n + 2)}
    (hS : S ⊆ halfDisk n i) (hne : S.Nonempty) : ∃ x ∈ S, S ⊆ halfDisk n x := by
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image S (fun x => (x - i).val) hne
  refine ⟨x, hx, fun z hz => ?_⟩
  have hz' := mem_hd.mp (hS hz)
  rw [mem_hd, show z - x = (z - i) - (x - i) by abel, ZMod.val_sub (hmin z hz)]
  omega

theorem hd_eq (n : ℕ) (x : ZMod (2 * n + 2)) :
    halfDisk n x = (Finset.range (n + 2)).image (fun k : ℕ => x + (k : ZMod (2 * n + 2))) := by
  ext y
  rw [mem_hd, Finset.mem_image]
  constructor
  · intro h
    refine ⟨(y - x).val, Finset.mem_range.mpr (by omega), ?_⟩
    rw [ZMod.natCast_zmod_val]; abel
  · rintro ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    rw [add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega

theorem card_hd (n : ℕ) (x : ZMod (2 * n + 2)) : ((halfDisk n x).erase x).card = n + 1 := by
  rw [Finset.card_erase_of_mem (self_mem_hd n x), hd_eq, Finset.card_image_of_injOn,
    Finset.card_range]
  · rfl
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  have h := congrArg ZMod.val (add_left_cancel hab)
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at h
  exact h

theorem card_Q (n : ℕ) : (Q₁ n).card = (2 * n + 2) * (n + 1).choose 3 := by
  have hT : ((Finset.univ : Finset (ZMod (2 * n + 2))).sigma
      (fun x => ((halfDisk n x).erase x).powersetCard 3)).card = (2 * n + 2) * (n + 1).choose 3 := by
    rw [Finset.card_sigma]
    simp only [Finset.card_powersetCard, card_hd, Finset.sum_const, Finset.card_univ, ZMod.card,
      smul_eq_mul]
  rw [← hT]
  symm
  refine Finset.card_bij (fun p _ => insert p.1 p.2) ?_ ?_ ?_
  · rintro ⟨x, A⟩ hp
    rw [Finset.mem_sigma, Finset.mem_powersetCard] at hp
    obtain ⟨-, hA, hA3⟩ := hp
    have hxA : x ∉ A := fun h => by simpa using hA h
    simp only [Q₁, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hxA, hA3]⟩, x, ?_⟩
    rw [Finset.insert_subset_iff]
    exact ⟨self_mem_hd n x, hA.trans (Finset.erase_subset _ _)⟩
  · rintro ⟨x, A⟩ hp ⟨y, B⟩ hq hxy
    simp only at hxy
    rw [Finset.mem_sigma, Finset.mem_powersetCard] at hp hq
    obtain ⟨-, hA, hA3⟩ := hp
    obtain ⟨-, hB, hB3⟩ := hq
    have hxA : x ∉ A := fun h => by simpa using hA h
    have hyB : y ∉ B := fun h => by simpa using hB h
    have hSx : insert x A ⊆ halfDisk n x :=
      Finset.insert_subset_iff.mpr ⟨self_mem_hd n x, hA.trans (Finset.erase_subset _ _)⟩
    have hSy : insert y B ⊆ halfDisk n y :=
      Finset.insert_subset_iff.mpr ⟨self_mem_hd n y, hB.trans (Finset.erase_subset _ _)⟩
    have hc : (insert x A).card = 4 := by rw [Finset.card_insert_of_notMem hxA, hA3]
    have hx_eq : x = y := by
      by_contra hne
      have hyS : y ∈ insert x A := hxy ▸ Finset.mem_insert_self y B
      have hxS : x ∈ insert x A := Finset.mem_insert_self x A
      rw [← hxy] at hSy
      have hsub : ¬ (insert x A ⊆ {x, y}) := by
        intro h
        have := Finset.card_le_card h
        have := Finset.card_le_two (a := x) (b := y)
        omega
      obtain ⟨z, hz, hz'⟩ := Finset.not_subset.mp hsub
      have := uniq hne (mem_hd.mp (hSx hyS)) (mem_hd.mp (hSy hxS)) (mem_hd.mp (hSx hz))
        (mem_hd.mp (hSy hz))
      apply hz'
      rcases this with h | h <;> simp [h]
    subst hx_eq
    have hAB : A = B := by
      rw [← Finset.erase_insert hxA, ← Finset.erase_insert hyB, hxy]
    subst hAB
    rfl
  · intro S hS
    simp only [Q₁, Finset.mem_filter, Finset.mem_powersetCard] at hS
    obtain ⟨⟨-, hc⟩, i, hi⟩ := hS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx, hSx⟩ := exists_first hi hne
    refine ⟨⟨x, S.erase x⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, Finset.mem_powersetCard]
      refine ⟨Finset.mem_univ _, Finset.erase_subset_erase _ hSx, ?_⟩
      rw [Finset.card_erase_of_mem hx, hc]
    · exact Finset.insert_erase hx

theorem arith (k : ℕ) :
    2 * ((2 * (k + 1) + 2) * (k + 2).choose 3) + (k + 2).choose 2 = (2 * (k + 1) + 2).choose 4 := by
  have e4 := Nat.descFactorial_eq_factorial_mul_choose (2 * (k + 1) + 2) 4
  have e3 := Nat.descFactorial_eq_factorial_mul_choose (k + 2) 3
  have e2 := Nat.descFactorial_eq_factorial_mul_choose (k + 2) 2
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial] at e4 e3 e2
  have a1 : 2 * (k + 1) + 2 - 3 = 2 * k + 1 := by omega
  have a2 : 2 * (k + 1) + 2 - 2 = 2 * k + 2 := by omega
  have a3 : 2 * (k + 1) + 2 - 1 = 2 * k + 3 := by omega
  have b1 : k + 2 - 2 = k := by omega
  have b2 : k + 2 - 1 = k + 1 := by omega
  rw [a1, a2, a3] at e4
  rw [b1, b2] at e3
  rw [b2] at e2
  simp only [Nat.sub_zero, Nat.succ_eq_add_one] at e4 e3 e2
  nlinarith [e4, e3, e2]

theorem main_proof : ∀ n : ℕ, 1 ≤ n →
    ((Q₁ n).card : ℚ) = (((2 * n + 2).choose 4 : ℕ) - ((n + 1).choose 2 : ℕ) : ℚ) / 2 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [card_Q, ← arith k]
  push_cast
  ring

end OMA.Proof_arxiv_1803_02492

open OMA.Proof_arxiv_1803_02492 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_02492.main := main_proof
