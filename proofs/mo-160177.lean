import OMAStatements.S_mo_160177
import Mathlib

open OMA.S_mo_160177

private def padV {n : ℕ} (v : Fin n → ℤ) (k : ℕ) : ℤ :=
  if h : 1 ≤ k ∧ k ≤ n then v ⟨k - 1, by omega⟩ else 0

private def diffV {n : ℕ} (v : Fin n → ℤ) (k : Fin (n + 1)) : ℤ :=
  padV v (k.val + 1) - padV v k.val

private theorem sum_diffV {n : ℕ} (v : Fin n → ℤ) : ∑ k : Fin (n + 1), diffV v k = 0 := by
  have htel : ∀ m : ℕ, ∑ k ∈ Finset.range m, (padV v (k + 1) - padV v k) = padV v m - padV v 0 := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  change ∑ k : Fin (n + 1), (padV v (k.val + 1) - padV v k.val) = 0
  rw [Fin.sum_univ_eq_sum_range (fun k => padV v (k + 1) - padV v k), htel]
  have h0 : padV v 0 = 0 := by simp [padV]
  have hn : padV v (n + 1) = 0 := by simp [padV]
  rw [h0, hn, sub_self]

private theorem inter_eq_neg_sum_sq {n : ℕ} (v : Fin n → ℤ) :
    inter v v = -(∑ k : Fin (n + 1), (diffV v k) ^ 2) := by
  have hinter : inter v v =
      -2 * (∑ i : Fin n, (v i) ^ 2) +
        2 * (∑ k ∈ Finset.range (n - 1), padV v (k + 1) * padV v (k + 2)) := by
    rw [inter]
    have hrow (i : Fin n) :
        ∑ j : Fin n, v i * v j *
            (if i = j then -2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0) =
        -2 * (v i) ^ 2 +
          (if h : i.val + 1 < n then v i * v ⟨i.val + 1, h⟩ else 0) +
          (if h : 1 ≤ i.val then v i * v ⟨i.val - 1, by omega⟩ else 0) := by
      have hsplit : ∑ j : Fin n, v i * v j *
          (if i = j then -2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0) =
        (∑ j : Fin n, if i = j then -2 * (v i) ^ 2 else 0) +
        (∑ j : Fin n, if i.val + 1 = j.val then v i * v j else 0) +
        (∑ j : Fin n, if j.val + 1 = i.val then v i * v j else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h1 : i = j
        · subst h1; simp [sq]; ring
        · by_cases h2 : i.val + 1 = j.val
          · have h3 : ¬ (j.val + 1 = i.val) := by omega
            simp [h1, h2, h3]
          · by_cases h3 : j.val + 1 = i.val
            · simp [h1, h2, h3]
            · simp [h1, h2, h3]
      rw [hsplit]
      have s1 : (∑ j : Fin n, if i = j then -2 * (v i) ^ 2 else 0) = -2 * (v i) ^ 2 := by
        simp
      have s2 : (∑ j : Fin n, if i.val + 1 = j.val then v i * v j else 0) =
          if h : i.val + 1 < n then v i * v ⟨i.val + 1, h⟩ else 0 := by
        split_ifs with h
        · rw [Finset.sum_eq_single ⟨i.val + 1, h⟩]
          · simp
          · intro j _ hne; simp; intro heq; exact absurd (Fin.ext heq.symm) hne
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · refine Finset.sum_eq_zero fun j _ => ?_
          simp only [ite_eq_right_iff]; intro heq; omega
      have s3 : (∑ j : Fin n, if j.val + 1 = i.val then v i * v j else 0) =
          if h : 1 ≤ i.val then v i * v ⟨i.val - 1, by omega⟩ else 0 := by
        split_ifs with h
        · rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
          · simp; omega
          · intro j _ hne; simp only [ite_eq_right_iff]; intro heq
            exact absurd (Fin.ext (by dsimp; omega)) hne
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · refine Finset.sum_eq_zero fun j _ => ?_
          simp only [ite_eq_right_iff]; intro heq; omega
      rw [s1, s2, s3]
    simp_rw [hrow]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs_up : ∑ i : Fin n, (if h : i.val + 1 < n then v i * v ⟨i.val + 1, h⟩ else 0) =
        ∑ k ∈ Finset.range (n - 1), padV v (k + 1) * padV v (k + 2) := by
      rw [show ∑ i : Fin n, (if h : i.val + 1 < n then v i * v ⟨i.val + 1, h⟩ else 0) =
          ∑ i : Fin n, (if i.val + 1 < n then padV v (i.val + 1) * padV v (i.val + 2) else 0) from
        Finset.sum_congr rfl fun i _ => by
          split_ifs with h
          · simp [padV, h.le, show i.val + 1 ≤ n by omega, show i.val + 2 ≤ n by omega]
          · rfl]
      rw [Fin.sum_univ_eq_sum_range (fun k =>
        if k + 1 < n then padV v (k + 1) * padV v (k + 2) else 0)]
      cases n with
      | zero => simp
      | succ m =>
        rw [show m + 1 - 1 = m from rfl, Finset.sum_range_succ]
        simp only [lt_self_iff_false, if_false, add_zero]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [if_pos (by omega)]
    have hs_dn : ∑ i : Fin n, (if h : 1 ≤ i.val then v i * v ⟨i.val - 1, by omega⟩ else 0) =
        ∑ k ∈ Finset.range (n - 1), padV v (k + 1) * padV v (k + 2) := by
      cases n with
      | zero => simp
      | succ m =>
        rw [show m + 1 - 1 = m from rfl, Fin.sum_univ_succ, dif_neg (by simp), zero_add]
        rw [show (∑ k ∈ Finset.range m, padV v (k + 1) * padV v (k + 2)) =
            ∑ k : Fin m, padV v (k.val + 1) * padV v (k.val + 2) from
          (Fin.sum_univ_eq_sum_range (fun k : ℕ => padV v (k + 1) * padV v (k + 2)) m).symm]
        apply Finset.sum_congr rfl
        intro k _
        have hval : (if h : 1 ≤ k.succ.val then v k.succ * v ⟨k.succ.val - 1, by omega⟩ else 0) =
            padV v (k.val + 1) * padV v (k.val + 2) := by
          rw [dif_pos (by simp [Fin.val_succ])]
          have hidx : (⟨k.succ.val - 1, by omega⟩ : Fin (m + 1)) = k.castSucc := by
            ext; simp [Fin.val_succ]
          rw [hidx]
          simp only [padV, show 1 ≤ k.val + 1 ∧ k.val + 1 ≤ m + 1 by omega,
            show 1 ≤ k.val + 2 ∧ k.val + 2 ≤ m + 1 by omega, and_self, dite_true,
            Nat.add_sub_cancel, show k.val + 2 - 1 = k.val + 1 by omega]
          exact mul_comm _ _
        exact hval
    rw [hs_up, hs_dn]; ring
  have hsq : ∑ k : Fin (n + 1), (diffV v k) ^ 2 =
      2 * (∑ i : Fin n, (v i) ^ 2) -
        2 * (∑ k ∈ Finset.range (n - 1), padV v (k + 1) * padV v (k + 2)) := by
    have hexp : ∑ k : Fin (n + 1), (diffV v k) ^ 2 =
        (∑ k : Fin (n + 1), (padV v (k.val + 1)) ^ 2) +
        (∑ k : Fin (n + 1), (padV v k.val) ^ 2) -
        2 * (∑ k : Fin (n + 1), padV v k.val * padV v (k.val + 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_; dsimp only [diffV]; ring
    rw [hexp]
    have hp1 : ∑ k : Fin (n + 1), (padV v (k.val + 1)) ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      have hlast : padV v (n + 1) = 0 := by simp [padV]
      simp only [Fin.val_last, hlast, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [padV, i.isLt.le, show 1 ≤ i.val + 1 by omega]
    have hp0 : ∑ k : Fin (n + 1), (padV v k.val) ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
      rw [Fin.sum_univ_succ]
      have h0 : padV v 0 = 0 := by simp [padV]
      simp only [Fin.val_zero, h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [padV, i.isLt.le, show 1 ≤ i.val + 1 by omega]
    have hpc : ∑ k : Fin (n + 1), padV v k.val * padV v (k.val + 1) =
        ∑ k ∈ Finset.range (n - 1), padV v (k + 1) * padV v (k + 2) := by
      cases n with
      | zero => simp [padV]
      | succ m =>
        rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
        have h0 : padV v 0 = 0 := by simp [padV]
        have hl : padV v (m + 2) = 0 := by simp [padV]
        simp only [Fin.val_zero, h0, zero_mul, zero_add, Fin.val_succ, Fin.val_last, hl,
          mul_zero, add_zero, show m + 1 - 1 = m from rfl]
        rw [← Fin.sum_univ_eq_sum_range (fun k => padV v (k + 1) * padV v (k + 2))]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [Fin.val_castSucc, add_assoc]
    rw [hp1, hp0, hpc]; ring
  rw [hinter, hsq]; ring

private theorem diffV_chain {n : ℕ} (i j : Fin (n + 1)) (k : Fin (n + 1)) :
    diffV (chain i j) k = (if k = i then 1 else 0) - (if k = j then 1 else 0) := by
  have hpad : ∀ m : ℕ, m ≤ n + 1 →
      padV (chain i j) m =
        (if i.val < m then (1 : ℤ) else 0) - (if j.val < m then 1 else 0) := by
    intro m hm
    dsimp only [padV, chain]
    by_cases h1 : 1 ≤ m ∧ m ≤ n
    · rw [dif_pos h1]
      have hA : i.val ≤ m - 1 ∧ m - 1 < j.val ↔ i.val < m ∧ m ≤ j.val := by omega
      have hB : j.val ≤ m - 1 ∧ m - 1 < i.val ↔ j.val < m ∧ m ≤ i.val := by omega
      simp only [hA, hB]
      by_cases p1 : i.val < m <;> by_cases p2 : m ≤ j.val <;>
        by_cases p3 : j.val < m <;> by_cases p4 : m ≤ i.val <;>
        simp [p1, p2, p3, p4] <;> omega
    · rw [dif_neg h1]
      rcases (show m = 0 ∨ m = n + 1 by omega) with rfl | rfl
      · simp
      · have hi : i.val < n + 1 := i.isLt
        have hj : j.val < n + 1 := j.isLt
        simp [hi, hj]
  rw [diffV, hpad (k.val + 1) (by omega), hpad k.val (by omega)]
  have hi : (if i.val < k.val + 1 then (1 : ℤ) else 0) - (if i.val < k.val then 1 else 0) =
      if k = i then 1 else 0 := by
    by_cases h : k = i
    · subst h; simp
    have hne : k.val ≠ i.val := fun he => h (Fin.ext he)
    simp only [h, if_false]
    by_cases h1 : i.val < k.val + 1 <;> by_cases h2 : i.val < k.val <;> simp [h1, h2] <;> omega
  have hj : (if j.val < k.val + 1 then (1 : ℤ) else 0) - (if j.val < k.val then 1 else 0) =
      if k = j then 1 else 0 := by
    by_cases h : k = j
    · subst h; simp
    · have hne : k.val ≠ j.val := fun he => h (Fin.ext he)
      simp only [h, if_false]
      by_cases h1 : j.val < k.val + 1 <;> by_cases h2 : j.val < k.val <;> simp [h1, h2] <;> omega
  linarith

private theorem chain_eq_sum_diffV {n : ℕ} (v : Fin n → ℤ) (k : Fin n) :
    v k = ∑ r ∈ Finset.range (k.val + 1), (if hr : r < n + 1 then diffV v ⟨r, hr⟩ else 0) := by
  have htel : ∀ m : ℕ, (hm : m ≤ n + 1) →
      ∑ r ∈ Finset.range m, (if hr : r < n + 1 then diffV v ⟨r, hr⟩ else 0) =
        padV v m - padV v 0 := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (by omega), dif_pos (by omega)]
      dsimp only [diffV]; ring
  rw [htel (k.val + 1) (by omega)]
  have h0 : padV v 0 = 0 := by simp [padV]
  have hk : padV v (k.val + 1) = v k := by
    simp [padV, k.isLt.le, show 1 ≤ k.val + 1 by omega]
  rw [h0, hk, sub_zero]

theorem OMA.solution : type_of% @OMA.S_mo_160177.main := by
  intro n
  have hroot : ∀ v : Fin n → ℤ, inter v v = -2 ↔ ∃ i j : Fin (n + 1), i ≠ j ∧ v = chain i j := by
    intro v
    constructor
    · intro h
      rw [inter_eq_neg_sum_sq] at h
      have hsq : ∑ k : Fin (n + 1), (diffV v k) ^ 2 = 2 := by linarith
      have hsm : ∑ k : Fin (n + 1), diffV v k = 0 := sum_diffV v
      have hle : ∀ k : Fin (n + 1), diffV v k = -1 ∨ diffV v k = 0 ∨ diffV v k = 1 := by
        intro k
        have hk : (diffV v k) ^ 2 ≤ 2 := by
          rw [← hsq]
          exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
        have h1 : -1 ≤ diffV v k := by nlinarith
        have h2 : diffV v k ≤ 1 := by nlinarith
        omega
      let S := Finset.univ.filter fun k : Fin (n + 1) => diffV v k ≠ 0
      have hS_sq : ∀ k ∈ S, (diffV v k) ^ 2 = 1 := fun k hk => by
        have hne := (Finset.mem_filter.mp hk).2
        rcases hle k with h | h | h <;> simp_all
      have hS_card : S.card = 2 := by
        have hsum_eq : ∑ k : Fin (n + 1), (diffV v k) ^ 2 = (S.card : ℤ) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => diffV v k ≠ 0)]
          have hz : ∑ k ∈ Finset.univ.filter (fun k => ¬ diffV v k ≠ 0), (diffV v k) ^ 2 = 0 :=
            Finset.sum_eq_zero fun k hk => by simp [not_not.mp (Finset.mem_filter.mp hk).2]
          rw [hz, add_zero, Finset.sum_congr rfl hS_sq, Finset.sum_const, nsmul_eq_mul, mul_one]
        omega
      obtain ⟨p, q, hpq, hSpq⟩ := Finset.card_eq_two.mp hS_card
      have hsum_pq : diffV v p + diffV v q = 0 := by
        rw [← Finset.sum_pair hpq, ← hSpq]
        have := hsm
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => diffV v k ≠ 0)] at this
        have hz : ∑ k ∈ Finset.univ.filter (fun k => ¬ diffV v k ≠ 0), diffV v k = 0 :=
          Finset.sum_eq_zero fun k hk => not_not.mp (Finset.mem_filter.mp hk).2
        rwa [hz, add_zero] at this
      have hp_ne : diffV v p ≠ 0 := by
        have hm : p ∈ S := by rw [hSpq]; exact Finset.mem_insert_self p {q}
        exact (Finset.mem_filter.mp hm).2
      have hq_ne : diffV v q ≠ 0 := by
        have hm : q ∈ S := by rw [hSpq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
        exact (Finset.mem_filter.mp hm).2
      have hex_ij : ∃ i j : Fin (n + 1), i ≠ j ∧ ∀ k : Fin (n + 1),
          diffV v k = (if k = i then 1 else 0) - (if k = j then 1 else 0) := by
        rcases hle p with hp | hp | hp
        · have hq : diffV v q = 1 := by omega
          refine ⟨q, p, hpq.symm, fun k => ?_⟩
          by_cases hk1 : k = q
          · subst hk1; simp [hq, hpq.symm]
          · by_cases hk2 : k = p
            · subst hk2; simp [hp, hpq]
            · have hnot : k ∉ S := by rw [hSpq]; simp [hk1, hk2]
              have hk0 : diffV v k = 0 := not_not.mp (fun hne => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
              simp [hk1, hk2, hk0]
        · exact absurd hp hp_ne
        · have hq : diffV v q = -1 := by omega
          refine ⟨p, q, hpq, fun k => ?_⟩
          by_cases hk1 : k = p
          · subst hk1; simp [hp, hpq]
          · by_cases hk2 : k = q
            · subst hk2; simp [hq, hpq.symm]
            · have hnot : k ∉ S := by rw [hSpq]; simp [hk1, hk2]
              have hk0 : diffV v k = 0 := not_not.mp (fun hne => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
              simp [hk1, hk2, hk0]
      obtain ⟨i, j, hij, hd⟩ := hex_ij
      refine ⟨i, j, hij, funext fun k => ?_⟩
      rw [chain_eq_sum_diffV v k, chain_eq_sum_diffV (chain i j) k]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs with hr
      · rw [hd ⟨r, hr⟩, diffV_chain]
      · rfl
    · rintro ⟨i, j, hij, rfl⟩
      rw [inter_eq_neg_sum_sq]
      simp_rw [diffV_chain]
      have hsq : ∑ k : Fin (n + 1), ((if k = i then (1 : ℤ) else 0) - (if k = j then 1 else 0)) ^ 2 = 2 := by
        have h : ∀ k : Fin (n + 1),
            ((if k = i then (1 : ℤ) else 0) - (if k = j then 1 else 0)) ^ 2 =
            (if k = i then 1 else 0) + (if k = j then 1 else 0) := fun k => by
          by_cases h1 : k = i
          · subst h1; simp [hij]
          · by_cases h2 : k = j
            · subst h2; simp [h1]
            · simp [h1, h2]
        simp_rw [h]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp
      linarith
  have hncard : {v : Fin n → ℤ | inter v v = -2}.ncard = n * (n + 1) := by
    let P := {p : Fin (n + 1) × Fin (n + 1) // p.1 ≠ p.2}
    have hbij : Set.ncard {v : Fin n → ℤ | inter v v = -2} = Nat.card P := by
      let f : P → {v : Fin n → ℤ | inter v v = -2} :=
        fun ⟨⟨i, j⟩, hij⟩ => ⟨chain i j, (hroot (chain i j)).mpr ⟨i, j, hij, rfl⟩⟩
      have hf_surj : Function.Surjective f := by
        rintro ⟨v, hv⟩
        obtain ⟨i, j, hij, rfl⟩ := (hroot v).mp hv
        exact ⟨⟨(i, j), hij⟩, rfl⟩
      have hf_inj : Function.Injective f := by
        rintro ⟨⟨i₁, j₁⟩, h₁⟩ ⟨⟨i₂, j₂⟩, h₂⟩ heq
        have hc : chain i₁ j₁ = chain i₂ j₂ := congrArg Subtype.val heq
        have hd : ∀ k : Fin (n + 1), diffV (chain i₁ j₁) k = diffV (chain i₂ j₂) k :=
          fun k => by rw [hc]
        have hi₁ := hd i₁
        simp only [diffV_chain, if_true, h₁, if_false, sub_zero] at hi₁
        have hi : i₁ = i₂ := by
          by_contra hne; rw [if_neg hne, zero_sub] at hi₁
          by_cases h' : i₁ = j₂ <;> simp [h'] at hi₁
        subst hi
        have hj₁ := hd j₁
        simp only [diffV_chain, if_true, h₁.symm, if_false, zero_sub] at hj₁
        have hj : j₁ = j₂ := by
          by_contra hne; rw [if_neg hne] at hj₁
          by_cases h' : j₁ = i₁ <;> simp [h'] at hj₁
        subst hj; rfl
      rw [← Nat.card_coe_set_eq]
      exact Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩).symm
    rw [hbij]
    have hcardP : Nat.card P = Fintype.card P := Nat.card_eq_fintype_card
    rw [hcardP]
    have : Fintype.card P = (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => p.1 ≠ p.2).card := by
      rw [Fintype.card_subtype]
    rw [this]
    have htot : (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => p.1 ≠ p.2).card +
        (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => p.1 = p.2).card = (n + 1) * (n + 1) := by
      simpa [Fintype.card_prod, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))))
          (fun p => p.1 ≠ p.2)
    have hdiag : (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => p.1 = p.2).card = n + 1 := by
      rw [show (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => p.1 = p.2) =
        Finset.univ.image (fun i : Fin (n + 1) => (i, i)) by
          ext ⟨a, b⟩; simp [eq_comm]]
      rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), Finset.card_fin]
    rw [hdiag] at htot
    zify at htot ⊢; nlinarith
  have harea : ∀ (a : Fin (n + 1) → ℝ) (i j : Fin (n + 1)), area a (chain i j) = a i - a j := by
    intro a i j
    have htel : ∀ p q : ℕ, (hpq : p ≤ q) → (hq : q ≤ n) →
        ∑ k ∈ Finset.Ico p q, (if hk : k < n then a ⟨k, by omega⟩ - a ⟨k + 1, by omega⟩ else 0) =
        a ⟨p, by omega⟩ - a ⟨q, by omega⟩ := by
      intro p q hpq
      induction q with
      | zero =>
        intro _; have : p = 0 := by omega
        subst this; simp
      | succ q ih =>
        intro hq
        rcases eq_or_lt_of_le hpq with rfl | hlt
        · simp
        · rw [Finset.sum_Ico_succ_top (by omega), ih (by omega) (by omega), dif_pos (by omega)]; ring
    rw [area]
    rcases lt_trichotomy i j with hij | rfl | hji
    · have : ∑ k : Fin n, (chain i j k : ℝ) * (a k.castSucc - a k.succ) =
          ∑ k ∈ Finset.Ico i.val j.val,
            (if hk : k < n then a ⟨k, by omega⟩ - a ⟨k + 1, by omega⟩ else 0) := by
        calc ∑ k : Fin n, (chain i j k : ℝ) * (a k.castSucc - a k.succ)
            = ∑ k : Fin n, (if i.val ≤ k.val ∧ k.val < j.val then
                (if hk : k.val < n then a ⟨k.val, by omega⟩ - a ⟨k.val + 1, by omega⟩ else 0) else 0) :=
              Finset.sum_congr rfl fun k _ => by
                simp only [chain, k.isLt, dite_true]
                by_cases h1 : i.val ≤ k.val ∧ k.val < j.val
                · simp [h1]; rfl
                · have h2 : ¬ (j.val ≤ k.val ∧ k.val < i.val) := by omega
                  simp [h1, h2]
          _ = ∑ k ∈ Finset.range n, (if i.val ≤ k ∧ k < j.val then
                (if hk : k < n then a ⟨k, by omega⟩ - a ⟨k + 1, by omega⟩ else 0) else 0) :=
              Fin.sum_univ_eq_sum_range (fun k : ℕ => if i.val ≤ k ∧ k < j.val then
                (if hk : k < n then a ⟨k, by omega⟩ - a ⟨k + 1, by omega⟩ else 0) else 0) n
          _ = ∑ k ∈ (Finset.range n).filter (fun k => i.val ≤ k ∧ k < j.val),
                (if hk : k < n then a ⟨k, by omega⟩ - a ⟨k + 1, by omega⟩ else 0) :=
              (Finset.sum_filter _ _).symm
          _ = ∑ k ∈ Finset.Ico i.val j.val,
                (if hk : k < n then a ⟨k, by omega⟩ - a ⟨k + 1, by omega⟩ else 0) := by
              congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [this, htel i.val j.val hij.le (by omega)]
    · rw [sub_self]
      refine Finset.sum_eq_zero fun k _ => ?_
      simp only [chain]
      rw [if_neg (by omega), if_neg (by omega)]
      simp
    · have : ∑ k : Fin n, (chain i j k : ℝ) * (a k.castSucc - a k.succ) =
          -(∑ k ∈ Finset.Ico j.val i.val,
            (if hk : k < n then a ⟨k, by omega⟩ - a ⟨k + 1, by omega⟩ else 0)) := by
        calc ∑ k : Fin n, (chain i j k : ℝ) * (a k.castSucc - a k.succ)
            = -(∑ k : Fin n, (if j.val ≤ k.val ∧ k.val < i.val then
                (if hk : k.val < n then a ⟨k.val, by omega⟩ - a ⟨k.val + 1, by omega⟩ else 0) else 0)) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [chain, k.isLt, dite_true]
              by_cases h1 : j.val ≤ k.val ∧ k.val < i.val
              · have h2 : ¬ (i.val ≤ k.val ∧ k.val < j.val) := by omega
                simp [h1, h2]; rfl
              · have h2 : ¬ (i.val ≤ k.val ∧ k.val < j.val) := by omega
                simp [h1, h2]
          _ = -(∑ k ∈ Finset.range n, (if j.val ≤ k ∧ k < i.val then
                (if hk : k < n then a ⟨k, by omega⟩ - a ⟨k + 1, by omega⟩ else 0) else 0)) := by
              congr 1
              exact Fin.sum_univ_eq_sum_range (fun k : ℕ => if j.val ≤ k ∧ k < i.val then
                (if hk : k < n then a ⟨k, by omega⟩ - a ⟨k + 1, by omega⟩ else 0) else 0) n
          _ = -(∑ k ∈ (Finset.range n).filter (fun k => j.val ≤ k ∧ k < i.val),
                (if hk : k < n then a ⟨k, by omega⟩ - a ⟨k + 1, by omega⟩ else 0)) := by
              rw [Finset.sum_filter]
          _ = -(∑ k ∈ Finset.Ico j.val i.val,
                (if hk : k < n then a ⟨k, by omega⟩ - a ⟨k + 1, by omega⟩ else 0)) := by
              congr 2; ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [this, htel j.val i.val hji.le (by omega)]; ring
  refine ⟨?_, hroot, hncard, ?_, harea, ?_⟩
  · intro v hv
    refine ⟨?_, ?_⟩
    · rw [inter_eq_neg_sum_sq]
      by_contra hnn; push Not at hnn
      have hsum0 : ∑ k : Fin (n + 1), (diffV v k) ^ 2 = 0 := by
        have : 0 ≤ ∑ k : Fin (n + 1), (diffV v k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
      have hdiff0 : ∀ k : Fin (n + 1), diffV v k = 0 := fun k => by
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0 k (Finset.mem_univ k)
        exact sq_eq_zero_iff.mp this
      exact hv (funext fun k => by
        rw [chain_eq_sum_diffV v k]
        refine Finset.sum_eq_zero fun r _ => ?_
        split_ifs with hr
        · exact hdiff0 ⟨r, hr⟩
        · rfl)
    · rw [inter_eq_neg_sum_sq, even_neg]
      have hparity : ∀ x : ℤ, Even (x ^ 2 - x) := fun x => by
        rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨2 * k ^ 2 - k, by ring⟩
        · exact ⟨2 * k ^ 2 + k, by ring⟩
      have hev : Even (∑ k : Fin (n + 1), ((diffV v k) ^ 2 - diffV v k)) :=
        Finset.sum_induction _ Even (fun _ _ => Even.add) Even.zero fun k _ => hparity (diffV v k)
      rwa [Finset.sum_sub_distrib, sum_diffV v, sub_zero] at hev
  · rw [hncard]
    have hsl : Module.finrank ℂ (LieAlgebra.SpecialLinear.sl (Fin (n + 1)) ℂ) + 1 = (n + 1) ^ 2 := by
      let tr := Matrix.traceLinearMap (Fin (n + 1)) ℂ ℂ
      have hrk := LinearMap.finrank_range_add_finrank_ker tr
      have hsurj : LinearMap.range tr = ⊤ := LinearMap.range_eq_top.mpr fun c =>
        ⟨Matrix.single 0 0 c, by simp [tr, Matrix.traceLinearMap, Matrix.trace, Matrix.diag, Matrix.single_apply]⟩
      have hker : Module.finrank ℂ (LinearMap.ker tr) =
          Module.finrank ℂ (LieAlgebra.SpecialLinear.sl (Fin (n + 1)) ℂ) := rfl
      rw [hsurj, finrank_top, Module.finrank_self, hker, Module.finrank_matrix,
        Fintype.card_fin, Module.finrank_self] at hrk
      nlinarith
    nlinarith
  · intro a ha v hv
    obtain ⟨i, j, hij, rfl⟩ := (hroot v).mp hv
    rw [harea]
    have hanti : StrictAnti a := fun p q hpq => by
      have : ∀ m : ℕ, (hm : m ≤ n) → p.val < m → a ⟨m, by omega⟩ < a p := by
        intro m; induction m with
        | zero => intro _ h; omega
        | succ m ih =>
          intro hm hlt
          have hstep : a ⟨m + 1, by omega⟩ < a ⟨m, by omega⟩ :=
            sub_pos.mp (ha ⟨m, by omega⟩)
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with heq | hlt'
          · have hp_eq : (⟨m, by omega⟩ : Fin (n + 1)) = p := Fin.ext heq.symm
            rwa [hp_eq] at hstep
          · exact lt_trans hstep (ih (by omega) hlt')
      exact this q.val (by omega) hpq
    exact sub_ne_zero.mpr (hanti.injective.ne hij)
