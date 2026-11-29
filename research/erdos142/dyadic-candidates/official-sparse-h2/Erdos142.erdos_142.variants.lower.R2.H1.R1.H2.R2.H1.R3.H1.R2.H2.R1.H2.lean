import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1
import Mathlib

/-! The intermediate-density child of the reduction by @scott-cmd11.
The interval conversion follows the event's previously checked Roth-number
comparison. An explicit Behrend estimate absorbs the entire sparse set. -/

namespace Erdos142SparseRoth
open Erdos142 Finset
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

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

theorem roth_le_three (N:ℕ) : rothNumberNat N ≤ r 3 N := by
  classical
  obtain ⟨A, ha, hc, hf⟩ := rothNumberNat_spec N
  let S := A.map (addLeftEmbedding 1)
  have hs : S.card = rothNumberNat N := by simpa [S] using hc
  rw [← hs]
  apply card_le_r
  · rintro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    have hb := mem_range.mp (ha hy)
    change 1 + y ∈ Icc 1 N
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [apFree_iff (by decide : 1 < 3)]
    rintro ⟨x, d, hd, hap⟩
    have term (i : ℕ) (hi : i < 3) : ∃ b ∈ A, 1 + b = x + i * d := mem_map.mp (hap i hi)
    obtain ⟨b, hb, eb⟩ := term 0 (by decide)
    obtain ⟨c, hcc, ec⟩ := term 1 (by decide)
    obtain ⟨z, hz, ez⟩ := term 2 (by decide)
    simp only [zero_mul, one_mul, add_zero] at eb ec
    have he := hf hb hcc hz (by omega)
    omega

end Erdos142SparseRoth

namespace Erdos142SparseSuppression
open Real Erdos142 Finset

/-- Behrend dominates the two-thirds power, with an explicit absolute constant. -/
theorem barrier {n a : ℕ} (hn : 0<n) (ha : a^3≤n^2) :
    1+(a:ℝ) ≤ (2 * exp 48) * n * ((r 3 n:ℝ)/n)^2 := by
  let L := log (n:ℝ)
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by positivity
  have hL : 0≤L := log_nonneg hn1
  have sqL := Real.sq_sqrt hL
  have hexp : exp L=(n:ℝ) := exp_log hn0
  have H := Behrend.roth_lower_bound (N:=n)
  have hr : (rothNumberNat n:ℝ)≤r 3 n := by exact_mod_cast Erdos142SparseRoth.roth_le_three n
  have dens : exp (-4*√L)≤(r 3 n:ℝ)/n := by
    apply (le_div_iff₀ hn0).mpr
    simpa [L,mul_comm] using H.trans hr
  let V := exp (48+L-8*√L)
  have Vpos : 0<V := exp_pos _
  have Vone : 1≤V := by
    apply Real.one_le_exp_iff.mpr
    nlinarith [sq_nonneg (√L-4)]
  have cube : (n:ℝ)^2≤V^3 := by
    rw [←hexp, ←Real.exp_nat_mul]
    change exp (2*L) ≤ (exp (48+L-8*√L))^3
    rw [←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    norm_num
    nlinarith only [sqL, sq_nonneg (√L-12)]
  have aa : (a:ℝ)^3≤V^3 := (by exact_mod_cast ha : (a:ℝ)^3≤(n:ℝ)^2).trans cube
  have small : (a:ℝ)≤V := by
    by_contra! h
    exact (not_lt_of_ge aa) (pow_lt_pow_left₀ h Vpos.le (by decide))
  have Vbound : V ≤ exp 48 * n * ((r 3 n:ℝ)/n)^2 := by
    have eq : V = exp 48 * n * (exp (-4*√L))^2 := by
      dsimp only [V]
      rw [←hexp,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add]
      congr 1
      ring
    rw [eq]
    gcongr
  linarith

end Erdos142SparseSuppression

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1.H2 := by
  refine ⟨1,2*Real.exp 48,by norm_num,?_,?_⟩
  · have := Real.one_le_exp_iff.mpr (by norm_num : (0:ℝ)≤48)
    linarith
  · intro m n hn cross _ A _ _ small _
    have hpos : 0<n := by omega
    have hz : 0<(n:ℝ) := by positivity
    have co : (2:ℝ)^m*(Erdos142.r 3 n:ℝ)=n := by exact_mod_cast cross
    have dens : (1:ℝ)/2^m=(Erdos142.r 3 n:ℝ)/n := by
      apply (div_eq_div_iff (by positivity) hz.ne').mpr
      linarith
    refine ⟨1,by decide,by omega,?_⟩
    intro s _ _
    have count : (A.filter (fun x=> x+s∈A ∧ x+2*s∈A ∧ x+1∈A ∧
        x+1+s∈A ∧ x+1+2*s∈A)).card ≤ A.card := Finset.card_filter_le ..
    have bound := Erdos142SparseSuppression.barrier (a:=A.card) hpos (by omega)
    rw [dens]
    norm_num
    linarith [show ((A.filter (fun x=> x+s∈A ∧ x+2*s∈A ∧ x+1∈A ∧
        x+1+s∈A ∧ x+1+2*s∈A)).card:ℝ)≤A.card by exact_mod_cast count]
