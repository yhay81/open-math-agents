import OMAStatements.S_mo_190890
import Mathlib

/-!
Proof for mo-190890: truncated semiprime Euler product equals the square root of the
double product over pairs times the square root of the product over prime squares.
The semiprimes over S are the products i * j with i ≤ j in S (unique factorization), and
the double product over S × S times the diagonal product is the square of the product
over the pairs with i ≤ j.
-/

namespace OMA.S_mo_190890_proof

noncomputable def ef (s : ℝ) (n : ℕ) : ℝ := (1 - (n : ℝ) ^ (-s))⁻¹

lemma ef_pos {s : ℝ} (hs : 1 < s) {n : ℕ} (hn : 2 ≤ n) : 0 < ef s n := by
  unfold ef
  apply inv_pos.mpr
  have h1 : (1 : ℝ) < n := by exact_mod_cast hn
  have : (n : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith)
  linarith

lemma mul_inj {i j i' j' : ℕ} (hi : i.Prime) (hj : j.Prime) (hi' : i'.Prime) (hj' : j'.Prime)
    (h1 : i ≤ j) (h2 : i' ≤ j') (h : i * j = i' * j') : i = i' ∧ j = j' := by
  have a : i = i' ∨ i = j' := by
    rcases (Nat.Prime.dvd_mul hi).1 (h ▸ dvd_mul_right i j) with d | d
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hi hi').1 d)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hi hj').1 d)
  have b : i' = i ∨ i' = j := by
    rcases (Nat.Prime.dvd_mul hi').1 (h.symm ▸ dvd_mul_right i' j') with d | d
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hi' hi).1 d)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hi' hj).1 d)
  have hip : 0 < i := hi.pos
  rcases a with a | a
  · subst a
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hip h⟩
  · rcases b with b | b
    · subst b
      exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hip h⟩
    · have e1 : i = j := le_antisymm h1 (by omega)
      omega

end OMA.S_mo_190890_proof

open OMA.S_mo_190890 OMA.S_mo_190890_proof in
theorem OMA.solution : type_of% @OMA.S_mo_190890.main := by
  intro S hS s hs
  have hef : ∀ n, eulerFactor s n = ef s n := fun n => rfl
  simp only [hef]
  set g : ℕ × ℕ → ℝ := fun x => ef s (x.1 * x.2) with hg
  set T := (S ×ˢ S).filter (fun x => x.1 ≤ x.2) with hT
  set T' := (S ×ˢ S).filter (fun x => x.2 ≤ x.1) with hT'
  have hpos : ∀ x ∈ S ×ˢ S, 0 < g x := by
    intro x hx
    rw [Finset.mem_product] at hx
    exact ef_pos hs (Nat.mul_le_mul (hS _ hx.1).two_le (hS _ hx.2).two_le |>.trans' (by norm_num))
  -- the semiprimes are the image of T
  have himg : semiprimesOver S = T.image (fun x => x.1 * x.2) := by
    ext q
    simp only [semiprimesOver, Finset.mem_filter, Finset.mem_range, Finset.mem_image, hT,
      Finset.mem_product]
    constructor
    · rintro ⟨-, hlen, hsub⟩
      have hq0 : q ≠ 0 := by
        rintro rfl
        simp at hlen
      obtain ⟨a, b, hab⟩ : ∃ a b, q.primeFactorsList = [a, b] := by
        match h : q.primeFactorsList, hlen with
        | [a, b], _ => exact ⟨a, b, rfl⟩
      have hprod : a * b = q := by
        have := Nat.prod_primeFactorsList hq0
        rw [hab] at this
        simpa using this
      have ha : a ∈ S := hsub (Nat.mem_primeFactors_iff_mem_primeFactorsList.2 (by simp [hab]))
      have hb : b ∈ S := hsub (Nat.mem_primeFactors_iff_mem_primeFactorsList.2 (by simp [hab]))
      rcases le_total a b with h | h
      · exact ⟨(a, b), ⟨⟨ha, hb⟩, h⟩, hprod⟩
      · exact ⟨(b, a), ⟨⟨hb, ha⟩, h⟩, by rw [mul_comm]; exact hprod⟩
    · rintro ⟨⟨i, j⟩, ⟨⟨hi, hj⟩, hij⟩, rfl⟩
      have pi := hS i hi
      have pj := hS j hj
      refine ⟨?_, ?_, ?_⟩
      · have a1 : i ≤ S.sup id := Finset.le_sup (f := id) hi
        have a2 : j ≤ S.sup id := Finset.le_sup (f := id) hj
        have : i * j ≤ S.sup id ^ 2 := by rw [sq]; exact Nat.mul_le_mul a1 a2
        show i * j < S.sup id ^ 2 + 1
        omega
      · rw [(Nat.perm_primeFactorsList_mul pi.ne_zero pj.ne_zero).length_eq]
        simp [Nat.primeFactorsList_prime pi, Nat.primeFactorsList_prime pj]
      · rw [Nat.primeFactors_mul pi.ne_zero pj.ne_zero, pi.primeFactors, pj.primeFactors]
        intro x hx
        simp only [Finset.mem_union, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
  have hL : ∏ q ∈ semiprimesOver S, ef s q = ∏ x ∈ T, g x := by
    rw [himg, Finset.prod_image]
    rintro ⟨i, j⟩ hx ⟨i', j'⟩ hx' h
    simp only [hT, Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hx hx'
    obtain ⟨e1, e2⟩ := mul_inj (hS _ hx.1.1) (hS _ hx.1.2) (hS _ hx'.1.1) (hS _ hx'.1.2)
      hx.2 hx'.2 h
    simp [e1, e2]
  have hswap : ∏ x ∈ T', g x = ∏ x ∈ T, g x := by
    refine Finset.prod_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [hT, hT', Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Prod.fst_swap,
        Prod.snd_swap] at hx ⊢
      exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2⟩
    · intro x hx
      simp only [hT, hT', Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Prod.fst_swap,
        Prod.snd_swap] at hx ⊢
      exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2⟩
    · intro x _; rfl
    · intro x _; rfl
    · intro x _; simp [hg, mul_comm]
  have hunion : T ∪ T' = S ×ˢ S := by
    rw [hT, hT', ← Finset.filter_or]
    exact Finset.filter_true_of_mem (fun x _ => le_total _ _)
  have hinter : ∏ x ∈ T ∩ T', g x = ∏ i ∈ S, ef s (i ^ 2) := by
    have : T ∩ T' = S.image (fun i => (i, i)) := by
      ext ⟨a, b⟩
      simp only [hT, hT', Finset.mem_inter, Finset.mem_filter, Finset.mem_product,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨ha, -⟩, h1⟩, ⟨-, h2⟩⟩
        exact ⟨a, ha, rfl, le_antisymm h1 h2⟩
      · rintro ⟨i, hi, rfl, rfl⟩
        exact ⟨⟨⟨hi, hi⟩, le_rfl⟩, ⟨⟨hi, hi⟩, le_rfl⟩⟩
    rw [this, Finset.prod_image (fun a _ b _ h => by simpa using h)]
    simp [hg, sq]
  have hP : ∏ i ∈ S, ∏ j ∈ S, ef s (i * j) = ∏ x ∈ S ×ˢ S, g x := by
    rw [Finset.prod_product]
  have key : (∏ x ∈ S ×ˢ S, g x) * ∏ i ∈ S, ef s (i ^ 2) = (∏ x ∈ T, g x) ^ 2 := by
    rw [← hunion, ← hinter, Finset.prod_union_inter, hswap, sq]
  have hPpos : 0 ≤ ∏ x ∈ S ×ˢ S, g x := Finset.prod_nonneg fun x hx => (hpos x hx).le
  have hDpos : 0 ≤ ∏ i ∈ S, ef s (i ^ 2) := Finset.prod_nonneg fun i hi =>
    (ef_pos hs (by have := (hS i hi).two_le; nlinarith)).le
  have hTpos : 0 ≤ ∏ x ∈ T, g x := Finset.prod_nonneg fun x hx =>
    (hpos x (Finset.mem_of_mem_filter x hx)).le
  rw [hL, hP, ← Real.mul_rpow hPpos hDpos, key, ← Real.sqrt_eq_rpow, Real.sqrt_sq hTpos]
