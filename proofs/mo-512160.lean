import OMAStatements.S_mo_512160
import Mathlib.Data.Finsupp.Order
import Mathlib.LinearAlgebra.TensorProduct.Tower

open OMA.S_mo_512160 TensorProduct

private lemma sum_skew_eq_zero {A : Type} [AddCommGroup A] {n : ℕ}
    (T : Fin n → Fin n → A)
    (hdiag : ∀ i, T i i = 0)
    (hskew : ∀ i j, i < j → T i j + T j i = 0) :
    ∑ i : Fin n, ∑ j : Fin n, T i j = 0 := by
  have h1 : ∑ i : Fin n, ∑ j : Fin n, T i j =
      ∑ p ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)), T p.1 p.2 := by
    rw [Finset.sum_product]
  rw [h1, ← Finset.sum_filter_add_sum_filter_not _ (fun p : Fin n × Fin n => p.1 < p.2)]
  rw [← Finset.sum_filter_add_sum_filter_not
    ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => ¬ p.1 < p.2))
    (fun p : Fin n × Fin n => p.1 = p.2)]
  have hzero : ∑ p ∈ ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => ¬ p.1 < p.2)).filter
      (fun p : Fin n × Fin n => p.1 = p.2), T p.1 p.2 = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have heq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
    rw [heq, hdiag]
  rw [hzero, zero_add]
  have hswap :
      ∑ p ∈ ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => ¬ p.1 < p.2)).filter
        (fun p : Fin n × Fin n => p.1 ≠ p.2), T p.1 p.2 =
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 < p.2),
        T p.2 p.1 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
      exact lt_of_le_of_ne (not_lt.mp hp.1) (Ne.symm hp.2)
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨not_lt.mpr (le_of_lt hq), ne_of_gt hq⟩
    · intro p _; rfl
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
  exact hskew p.1 p.2 hp

private lemma koszulDiff_comp {A : Type} [CommRing A] {n : ℕ} (f : Fin n → A) (p : ℕ)
    (x : KoszulMod A n (p + 2)) :
    koszulDiff A n f p (koszulDiff A n f (p + 1) x) = 0 := by
  ext J
  simp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  have hexp :
      ∑ i : Fin n,
        (if hi : i ∉ J.1 then
          (-1 : A) ^ (J.1.filter (· < i)).card * f i *
            ∑ j : Fin n,
              (if hj : j ∉ insert i J.1 then
                (-1 : A) ^ ((insert i J.1).filter (· < j)).card * f j *
                  x ⟨insert j (insert i J.1), by
                    rw [Finset.card_insert_of_notMem hj, Finset.card_insert_of_notMem hi, J.2]⟩
              else 0)
        else 0) =
      ∑ i : Fin n, ∑ j : Fin n,
        (if hi : i ∉ J.1 then
          if hj : j ∉ insert i J.1 then
            (-1 : A) ^ ((J.1.filter (· < i)).card + ((insert i J.1).filter (· < j)).card) *
              (f i * f j) *
              x ⟨insert j (insert i J.1), by
                rw [Finset.card_insert_of_notMem hj, Finset.card_insert_of_notMem hi, J.2]⟩
          else 0
        else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∉ J.1
    · rw [dif_pos hi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dif_pos hi]
      by_cases hj : j ∉ insert i J.1
      · rw [dif_pos hj, dif_pos hj, pow_add]; ring
      · rw [dif_neg hj, dif_neg hj, mul_zero]
    · rw [dif_neg hi]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [dif_neg hi]
  rw [hexp]
  refine sum_skew_eq_zero _ ?_ ?_
  · intro i
    by_cases hi : i ∉ J.1
    · rw [dif_pos hi, dif_neg (not_not.mpr (Finset.mem_insert_self i J.1))]
    · rw [dif_neg hi]
  · intro i j hij
    by_cases hi : i ∉ J.1
    · by_cases hj : j ∉ J.1
      · have hj' : j ∉ insert i J.1 := by simp [hj, ne_of_gt hij]
        have hi' : i ∉ insert j J.1 := by simp [hi, ne_of_lt hij]
        rw [dif_pos hi, dif_pos hj', dif_pos hj, dif_pos hi']
        have hset : insert j (insert i J.1) = insert i (insert j J.1) :=
          Finset.insert_comm j i J.1
        have hcard1 : ((insert i J.1).filter (· < j)).card = (J.1.filter (· < j)).card + 1 := by
          rw [Finset.filter_insert, if_pos hij, Finset.card_insert_of_notMem]
          simp [hi]
        have hcard2 : ((insert j J.1).filter (· < i)).card = (J.1.filter (· < i)).card := by
          rw [Finset.filter_insert, if_neg (not_lt.mpr (le_of_lt hij))]
        have hx :
            x ⟨insert j (insert i J.1), by
              rw [Finset.card_insert_of_notMem hj', Finset.card_insert_of_notMem hi, J.2]⟩ =
            x ⟨insert i (insert j J.1), by
              rw [Finset.card_insert_of_notMem hi', Finset.card_insert_of_notMem hj, J.2]⟩ := by
          congr 1; exact Subtype.ext hset
        rw [hx, hcard1, hcard2]
        have hpow :
            (-1 : A) ^ ((J.1.filter (· < i)).card + ((J.1.filter (· < j)).card + 1)) =
            -((-1 : A) ^ ((J.1.filter (· < j)).card + (J.1.filter (· < i)).card)) := by
          rw [← add_assoc, pow_succ, add_comm (J.1.filter (· < i)).card]; ring
        rw [hpow]
        ring
      · have hj' : j ∈ insert i J.1 := Finset.mem_insert_of_mem (not_not.mp hj)
        rw [dif_pos hi, dif_neg (not_not.mpr hj'), dif_neg hj, add_zero]
    · have hi' : i ∈ insert j J.1 := Finset.mem_insert_of_mem (not_not.mp hi)
      rw [dif_neg hi]
      by_cases hj : j ∉ J.1
      · rw [dif_pos hj, dif_neg (not_not.mpr hi'), add_zero]
      · rw [dif_neg hj, add_zero]

/-- Contracting homotopy `s_p : K_p(R; X) → K_{p+1}(R; X)` for `R = ℤ[X_1, ..., X_n]`. -/
private noncomputable def koszulHomotopy (n p : ℕ)
    (x : KoszulMod (MvPolynomial (Fin n) ℤ) n p) :
    KoszulMod (MvPolynomial (Fin n) ℤ) n (p + 1) :=
  fun K =>
    let k : Fin n := K.1.min' (Finset.card_pos.mp (by omega))
    let K' : { I : Finset (Fin n) // I.card = p } :=
      ⟨K.1.erase k, by rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), K.2]; omega⟩
    ∑ m' ∈ (x K').support.image (fun m => m - Finsupp.single k 1),
      MvPolynomial.monomial m'
        (if ∀ a ∈ m'.support, k ≤ a then (x K').coeff (m' + Finsupp.single k 1) else 0)

private lemma coeff_koszulHomotopy (n p : ℕ)
    (x : KoszulMod (MvPolynomial (Fin n) ℤ) n p)
    (K : { K : Finset (Fin n) // K.card = p + 1 }) (m' : Fin n →₀ ℕ) :
    let k : Fin n := K.1.min' (Finset.card_pos.mp (by omega))
    (koszulHomotopy n p x K).coeff m' =
      if ∀ a ∈ m'.support, k ≤ a then
        (x ⟨K.1.erase k, by rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), K.2]; omega⟩).coeff
          (m' + Finsupp.single k 1)
      else 0 := by
  intro k
  simp only [koszulHomotopy, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  set K' : { I : Finset (Fin n) // I.card = p } :=
    ⟨K.1.erase k, by rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), K.2]; omega⟩
  rw [Finset.sum_ite_eq']
  by_cases hm' : m' ∈ (x K').support.image (fun m => m - Finsupp.single k 1)
  · rw [if_pos hm']
  · rw [if_neg hm']
    symm
    split_ifs with hle
    · by_contra hne
      apply hm'
      refine Finset.mem_image.mpr ⟨m' + Finsupp.single k 1, ?_, ?_⟩
      · exact MvPolynomial.mem_support_iff.mpr hne
      · ext a
        simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
        split_ifs <;> omega
    · rfl

private lemma coeff_koszulDiff_X (n p : ℕ)
    (x : KoszulMod (MvPolynomial (Fin n) ℤ) n (p + 1))
    (J : { I : Finset (Fin n) // I.card = p }) (m : Fin n →₀ ℕ) :
    (koszulDiff (MvPolynomial (Fin n) ℤ) n MvPolynomial.X p x J).coeff m =
      ∑ i : Fin n,
        if hi : i ∉ J.1 then
          if i ∈ m.support then
            (-1 : ℤ) ^ (J.1.filter (· < i)).card *
              (x ⟨insert i J.1, by rw [Finset.card_insert_of_notMem hi, J.2]⟩).coeff
                (m - Finsupp.single i 1)
          else 0
        else 0 := by
  simp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∉ J.1
  · rw [dif_pos hi, dif_pos hi]
    have hpow : ((-1 : MvPolynomial (Fin n) ℤ) ^ (J.1.filter (· < i)).card) =
        MvPolynomial.C ((-1 : ℤ) ^ (J.1.filter (· < i)).card) := by
      rw [map_pow, map_neg, map_one]
    rw [hpow, mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_mul']
    by_cases him : i ∈ m.support
    · rw [if_pos him, if_pos him]
    · rw [if_neg him, if_neg him, mul_zero]
  · rw [dif_neg hi, dif_neg hi, MvPolynomial.coeff_zero]

private lemma sub_single_add_single {n : ℕ} {m : Fin n →₀ ℕ} {i : Fin n} (hi : i ∈ m.support) :
    m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
  ext a
  have hmi : 1 ≤ m i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  split_ifs with h
  · subst h; omega
  · omega

private lemma add_single_sub_single {n : ℕ} {m : Fin n →₀ ℕ} {i j : Fin n} (hi : i ∈ m.support) :
    m + Finsupp.single j 1 - Finsupp.single i 1 = m - Finsupp.single i 1 + Finsupp.single j 1 := by
  ext a
  have hmi : 1 ≤ m i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  by_cases hai : i = a <;> by_cases haj : j = a
  · subst hai; subst haj; simp; omega
  · subst hai; simp [haj]
  · subst haj; simp [hai]
  · simp [hai, haj]

private lemma homotopy_pos (n p : ℕ) (x : KoszulMod (MvPolynomial (Fin n) ℤ) n (p + 1)) :
    koszulDiff (MvPolynomial (Fin n) ℤ) n MvPolynomial.X (p + 1) (koszulHomotopy n (p + 1) x) +
      koszulHomotopy n p (koszulDiff (MvPolynomial (Fin n) ℤ) n MvPolynomial.X p x) = x := by
  ext J m
  simp only [Pi.add_apply, MvPolynomial.coeff_add]
  rw [coeff_koszulDiff_X, coeff_koszulHomotopy]
  set k : Fin n := J.1.min' (Finset.card_pos.mp (by omega))
  have hkJ : k ∈ J.1 := Finset.min'_mem J.1 _
  have hkle : ∀ a ∈ J.1, k ≤ a := fun a ha => Finset.min'_le J.1 a ha
  by_cases hkm : ∀ a ∈ m.support, k ≤ a
  · rw [if_pos hkm, coeff_koszulDiff_X]
    have hk_not_erase : k ∉ J.1.erase k := Finset.notMem_erase k J.1
    have hk_supp : k ∈ (m + Finsupp.single k 1).support := by
      simp [Finsupp.mem_support_iff]
    conv_lhs =>
      rhs
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hterm_k :
        (if hi : k ∉ J.1.erase k then
          if k ∈ (m + Finsupp.single k 1).support then
            (-1 : ℤ) ^ ((J.1.erase k).filter (· < k)).card *
              (x ⟨insert k (J.1.erase k), by
                rw [Finset.card_insert_of_notMem hi, Finset.card_erase_of_mem hkJ, J.2]; omega⟩).coeff
                (m + Finsupp.single k 1 - Finsupp.single k 1)
          else 0
        else 0) = (x J).coeff m := by
      rw [dif_pos hk_not_erase, if_pos hk_supp]
      have hfilt : (J.1.erase k).filter (· < k) = ∅ := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
        intro h
        exact not_lt.mpr (hkle a h.2)
      have hins : (⟨insert k (J.1.erase k), by
          rw [Finset.card_insert_of_notMem hk_not_erase, Finset.card_erase_of_mem hkJ, J.2]; omega⟩ :
          { I : Finset (Fin n) // I.card = p + 1 }) = J :=
        Subtype.ext (Finset.insert_erase hkJ)
      have hsub : m + Finsupp.single k 1 - Finsupp.single k 1 = m := by
        ext a
        simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
        split_ifs <;> omega
      rw [hfilt, Finset.card_empty, pow_zero, one_mul, hsub, hins]
    rw [hterm_k]
    have hcancel :
        (∑ i : Fin n,
          if hi : i ∉ J.1 then
            if i ∈ m.support then
              (-1 : ℤ) ^ (J.1.filter (· < i)).card *
                (koszulHomotopy n (p + 1) x
                  ⟨insert i J.1, by rw [Finset.card_insert_of_notMem hi, J.2]⟩).coeff
                  (m - Finsupp.single i 1)
            else 0
          else 0) +
        (∑ i ∈ Finset.univ.erase k,
          if hi : i ∉ J.1.erase k then
            if i ∈ (m + Finsupp.single k 1).support then
              (-1 : ℤ) ^ ((J.1.erase k).filter (· < i)).card *
                (x ⟨insert i (J.1.erase k), by
                  rw [Finset.card_insert_of_notMem hi, Finset.card_erase_of_mem hkJ, J.2]; omega⟩).coeff
                  (m + Finsupp.single k 1 - Finsupp.single i 1)
            else 0
          else 0) = 0 := by
      have hfirst :
          ∑ i : Fin n,
            (if hi : i ∉ J.1 then
              if i ∈ m.support then
                (-1 : ℤ) ^ (J.1.filter (· < i)).card *
                  (koszulHomotopy n (p + 1) x
                    ⟨insert i J.1, by rw [Finset.card_insert_of_notMem hi, J.2]⟩).coeff
                    (m - Finsupp.single i 1)
              else 0
            else 0) =
          ∑ i ∈ Finset.univ.erase k,
            (if hi : i ∉ J.1 then
              if i ∈ m.support then
                (-1 : ℤ) ^ (J.1.filter (· < i)).card *
                  (koszulHomotopy n (p + 1) x
                    ⟨insert i J.1, by rw [Finset.card_insert_of_notMem hi, J.2]⟩).coeff
                    (m - Finsupp.single i 1)
              else 0
            else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), dif_neg (not_not.mpr hkJ), zero_add]
      rw [hfirst, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i hi_er => ?_
      have hik : i ≠ k := (Finset.mem_erase.mp hi_er).1
      have hnotJ_iff : i ∉ J.1.erase k ↔ i ∉ J.1 := by
        simp [Finset.mem_erase, hik]
      have hsupp_iff : i ∈ (m + Finsupp.single k 1).support ↔ i ∈ m.support := by
        simp [Finsupp.mem_support_iff, Ne.symm hik]
      by_cases hiJ : i ∉ J.1
      · by_cases him : i ∈ m.support
        · have hiJ' : i ∉ J.1.erase k := hnotJ_iff.mpr hiJ
          have him' : i ∈ (m + Finsupp.single k 1).support := hsupp_iff.mpr him
          rw [dif_pos hiJ, if_pos him, dif_pos hiJ', if_pos him', coeff_koszulHomotopy]
          have hki : k < i := lt_of_le_of_ne (hkm i him) (Ne.symm hik)
          have hmin : (insert i J.1).min'
              (Finset.card_pos.mp (by rw [Finset.card_insert_of_notMem hiJ, J.2]; omega)) = k := by
            apply le_antisymm
            · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem hkJ)
            · refine Finset.le_min' _ _ _ fun a ha => ?_
              rcases Finset.mem_insert.mp ha with rfl | haJ
              · exact le_of_lt hki
              · exact hkle a haJ
          have hkm' : ∀ a ∈ (m - Finsupp.single i 1).support,
              (insert i J.1).min'
                (Finset.card_pos.mp (by rw [Finset.card_insert_of_notMem hiJ, J.2]; omega)) ≤ a := by
            rw [hmin]
            intro a ha
            apply hkm a
            rw [Finsupp.mem_support_iff] at ha ⊢
            intro h0
            apply ha
            simp [Finsupp.tsub_apply, h0]
          rw [if_pos hkm']
          have hset : (insert i J.1).erase
              ((insert i J.1).min'
                (Finset.card_pos.mp (by rw [Finset.card_insert_of_notMem hiJ, J.2]; omega))) =
              insert i (J.1.erase k) := by
            rw [hmin, Finset.erase_insert_of_ne hik]
          have hmon : m - Finsupp.single i 1 + Finsupp.single
              ((insert i J.1).min'
                (Finset.card_pos.mp (by rw [Finset.card_insert_of_notMem hiJ, J.2]; omega))) 1 =
              m + Finsupp.single k 1 - Finsupp.single i 1 := by
            rw [hmin, add_single_sub_single him]
          have hx :
              (x ⟨(insert i J.1).erase
                ((insert i J.1).min'
                  (Finset.card_pos.mp (by rw [Finset.card_insert_of_notMem hiJ, J.2]; omega))),
                by rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), Finset.card_insert_of_notMem hiJ, J.2]; omega⟩).coeff
                (m - Finsupp.single i 1 + Finsupp.single
                  ((insert i J.1).min'
                    (Finset.card_pos.mp (by rw [Finset.card_insert_of_notMem hiJ, J.2]; omega))) 1) =
              (x ⟨insert i (J.1.erase k), by
                rw [Finset.card_insert_of_notMem hiJ', Finset.card_erase_of_mem hkJ, J.2]; omega⟩).coeff
                (m + Finsupp.single k 1 - Finsupp.single i 1) := by
            rw [hmon]; congr 2; exact Subtype.ext hset
          rw [hx]
          have hfilt : (J.1.filter (· < i)).card = ((J.1.erase k).filter (· < i)).card + 1 := by
            have hk_in : k ∈ J.1.filter (· < i) := Finset.mem_filter.mpr ⟨hkJ, hki⟩
            have her : (J.1.filter (· < i)).erase k = (J.1.erase k).filter (· < i) := by
              ext a; simp [Finset.mem_erase, Finset.mem_filter]; tauto
            rw [← her, Finset.card_erase_add_one hk_in]
          rw [hfilt, pow_succ]
          ring
        · rw [dif_pos hiJ, if_neg him, dif_pos (hnotJ_iff.mpr hiJ), if_neg (mt hsupp_iff.mp him), add_zero]
      · rw [dif_neg hiJ, dif_neg (mt hnotJ_iff.mp hiJ), add_zero]
    rw [add_left_comm, hcancel, add_zero]
  · rw [if_neg hkm, add_zero]
    push Not at hkm
    rcases hkm with ⟨a₀, ha₀, ha₀k⟩
    have hms_ne : m.support.Nonempty := ⟨a₀, ha₀⟩
    set i₀ : Fin n := m.support.min' hms_ne
    have hi₀_supp : i₀ ∈ m.support := Finset.min'_mem m.support hms_ne
    have hi₀_le : ∀ a ∈ m.support, i₀ ≤ a := fun a ha => Finset.min'_le m.support a ha
    have hi₀_lt_k : i₀ < k := lt_of_le_of_lt (hi₀_le a₀ ha₀) ha₀k
    have hi₀_notJ : i₀ ∉ J.1 := fun h => not_lt.mpr (hkle i₀ h) hi₀_lt_k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hrest :
        ∑ i ∈ Finset.univ.erase i₀,
          (if hi : i ∉ J.1 then
            if i ∈ m.support then
              (-1 : ℤ) ^ (J.1.filter (· < i)).card *
                (koszulHomotopy n (p + 1) x
                  ⟨insert i J.1, by rw [Finset.card_insert_of_notMem hi, J.2]⟩).coeff
                  (m - Finsupp.single i 1)
            else 0
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi_er => ?_
      have hii₀ : i ≠ i₀ := (Finset.mem_erase.mp hi_er).1
      by_cases hiJ : i ∉ J.1
      · rw [dif_pos hiJ]
        by_cases him : i ∈ m.support
        · rw [if_pos him, coeff_koszulHomotopy]
          have hnotle : ¬ ∀ a ∈ (m - Finsupp.single i 1).support,
              (insert i J.1).min'
                (Finset.card_pos.mp (by rw [Finset.card_insert_of_notMem hiJ, J.2]; omega)) ≤ a := by
            intro hall
            have hi₀_in : i₀ ∈ (m - Finsupp.single i 1).support := by
              rw [Finsupp.mem_support_iff] at hi₀_supp ⊢
              simpa [Finsupp.tsub_apply, Finsupp.single_apply, Ne.symm hii₀] using hi₀_supp
            have hle1 := hall i₀ hi₀_in
            have hlt2 : i₀ < (insert i J.1).min'
                (Finset.card_pos.mp (by rw [Finset.card_insert_of_notMem hiJ, J.2]; omega)) := by
              refine (Finset.lt_min'_iff _ _).mpr fun a ha => ?_
              rcases Finset.mem_insert.mp ha with rfl | haJ
              · exact lt_of_le_of_ne (hi₀_le a him) (Ne.symm hii₀)
              · exact lt_of_lt_of_le hi₀_lt_k (hkle a haJ)
            exact not_lt.mpr hle1 hlt2
          rw [if_neg hnotle, mul_zero]
        · rw [if_neg him]
      · rw [dif_neg hiJ]
    rw [hrest, add_zero, dif_pos hi₀_notJ, if_pos hi₀_supp, coeff_koszulHomotopy]
    have hmin : (insert i₀ J.1).min'
        (Finset.card_pos.mp (by rw [Finset.card_insert_of_notMem hi₀_notJ, J.2]; omega)) = i₀ := by
      apply le_antisymm
      · exact Finset.min'_le _ _ (Finset.mem_insert_self i₀ J.1)
      · refine Finset.le_min' _ _ _ fun a ha => ?_
        rcases Finset.mem_insert.mp ha with rfl | haJ
        · exact le_rfl
        · exact le_of_lt (lt_of_lt_of_le hi₀_lt_k (hkle a haJ))
    have hle_all : ∀ a ∈ (m - Finsupp.single i₀ 1).support,
        (insert i₀ J.1).min'
          (Finset.card_pos.mp (by rw [Finset.card_insert_of_notMem hi₀_notJ, J.2]; omega)) ≤ a := by
      rw [hmin]
      intro a ha
      apply hi₀_le a
      rw [Finsupp.mem_support_iff] at ha ⊢
      intro h0; apply ha; simp [Finsupp.tsub_apply, h0]
    rw [if_pos hle_all]
    have hfilt : J.1.filter (· < i₀) = ∅ := by
      ext a
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro haJ
      exact not_lt.mpr (le_of_lt (lt_of_lt_of_le hi₀_lt_k (hkle a haJ)))
    have hset : (⟨(insert i₀ J.1).erase
        ((insert i₀ J.1).min'
          (Finset.card_pos.mp (by rw [Finset.card_insert_of_notMem hi₀_notJ, J.2]; omega))),
        by rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), Finset.card_insert_of_notMem hi₀_notJ, J.2]; omega⟩ :
        { I : Finset (Fin n) // I.card = p + 1 }) = J := by
      apply Subtype.ext
      dsimp only
      rw [hmin, Finset.erase_insert hi₀_notJ]
    have hmon : m - Finsupp.single i₀ 1 + Finsupp.single
        ((insert i₀ J.1).min'
          (Finset.card_pos.mp (by rw [Finset.card_insert_of_notMem hi₀_notJ, J.2]; omega))) 1 = m := by
      rw [hmin, sub_single_add_single hi₀_supp]
    rw [hfilt, Finset.card_empty, pow_zero, one_mul, hmon, hset]

private lemma homotopy_zero (n : ℕ) (x : KoszulMod (MvPolynomial (Fin n) ℤ) n 0)
    (h0 : MvPolynomial.eval (0 : Fin n → ℤ) (x ⟨∅, Finset.card_empty⟩) = 0) :
    koszulDiff (MvPolynomial (Fin n) ℤ) n MvPolynomial.X 0 (koszulHomotopy n 0 x) = x := by
  ext J m
  have hJ : J = ⟨∅, Finset.card_empty⟩ := Subtype.ext (Finset.card_eq_zero.mp J.2)
  subst hJ
  rw [coeff_koszulDiff_X]
  by_cases hm : m = 0
  · subst hm
    have hsum : (∑ i : Fin n,
        if hi : i ∉ (∅ : Finset (Fin n)) then
          if i ∈ (0 : Fin n →₀ ℕ).support then
            (-1 : ℤ) ^ ((∅ : Finset (Fin n)).filter (· < i)).card *
              (koszulHomotopy n 0 x ⟨insert i ∅, by simp⟩).coeff (0 - Finsupp.single i 1)
          else 0
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp
    rw [hsum]
    have hcoeff0 : (x ⟨∅, Finset.card_empty⟩).coeff 0 =
        MvPolynomial.eval (0 : Fin n → ℤ) (x ⟨∅, Finset.card_empty⟩) := by
      rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
    rw [hcoeff0, h0]
  · have hms_ne : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr hm
    set i₀ : Fin n := m.support.min' hms_ne
    have hi₀_supp : i₀ ∈ m.support := Finset.min'_mem m.support hms_ne
    have hi₀_le : ∀ a ∈ m.support, i₀ ≤ a := fun a ha => Finset.min'_le m.support a ha
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hrest :
        ∑ i ∈ Finset.univ.erase i₀,
          (if hi : i ∉ (∅ : Finset (Fin n)) then
            if i ∈ m.support then
              (-1 : ℤ) ^ ((∅ : Finset (Fin n)).filter (· < i)).card *
                (koszulHomotopy n 0 x ⟨insert i ∅, by simp⟩).coeff (m - Finsupp.single i 1)
            else 0
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi_er => ?_
      have hii₀ : i ≠ i₀ := (Finset.mem_erase.mp hi_er).1
      rw [dif_pos (Finset.notMem_empty i)]
      by_cases him : i ∈ m.support
      · rw [if_pos him, coeff_koszulHomotopy]
        have hnotle : ¬ ∀ a ∈ (m - Finsupp.single i 1).support,
            (insert i (∅ : Finset (Fin n))).min' (Finset.card_pos.mp (by simp)) ≤ a := by
          intro hall
          have hi₀_in : i₀ ∈ (m - Finsupp.single i 1).support := by
            rw [Finsupp.mem_support_iff] at hi₀_supp ⊢
            simpa [Finsupp.tsub_apply, Finsupp.single_apply, Ne.symm hii₀] using hi₀_supp
          have hle1 := hall i₀ hi₀_in
          have hmin : (insert i (∅ : Finset (Fin n))).min' (Finset.card_pos.mp (by simp)) = i := by
            simp
          rw [hmin] at hle1
          exact not_lt.mpr hle1 (lt_of_le_of_ne (hi₀_le i him) (Ne.symm hii₀))
        rw [if_neg hnotle, mul_zero]
      · rw [if_neg him]
    rw [hrest, add_zero, dif_pos (Finset.notMem_empty i₀), if_pos hi₀_supp, coeff_koszulHomotopy]
    have hmin : (insert i₀ (∅ : Finset (Fin n))).min' (Finset.card_pos.mp (by simp)) = i₀ := by
      simp
    have hle_all : ∀ a ∈ (m - Finsupp.single i₀ 1).support,
        (insert i₀ (∅ : Finset (Fin n))).min' (Finset.card_pos.mp (by simp)) ≤ a := by
      rw [hmin]
      intro a ha
      apply hi₀_le a
      rw [Finsupp.mem_support_iff] at ha ⊢
      intro h0'; apply ha; simp [Finsupp.tsub_apply, h0']
    rw [if_pos hle_all]
    have hset : (⟨(insert i₀ (∅ : Finset (Fin n))).erase
        ((insert i₀ (∅ : Finset (Fin n))).min' (Finset.card_pos.mp (by simp))),
        by rw [Finset.card_erase_of_mem (Finset.min'_mem _ _)]; simp⟩ :
        { I : Finset (Fin n) // I.card = 0 }) = ⟨∅, Finset.card_empty⟩ := by
      apply Subtype.ext
      dsimp only
      rw [hmin]; simp
    have hmon : m - Finsupp.single i₀ 1 + Finsupp.single
        ((insert i₀ (∅ : Finset (Fin n))).min' (Finset.card_pos.mp (by simp))) 1 = m := by
      rw [hmin, sub_single_add_single hi₀_supp]
    simp only [Finset.filter_empty, Finset.card_empty, pow_zero, one_mul]
    rw [hmon, hset]

private noncomputable def koszulBaseChangeEquiv (n : ℕ) (A : Type) [CommRing A]
    [Algebra (MvPolynomial (Fin n) ℤ) A] (p : ℕ) :
    (A ⊗[MvPolynomial (Fin n) ℤ] KoszulMod (MvPolynomial (Fin n) ℤ) n p) ≃ₗ[A]
      KoszulMod A n p := by
  let R := MvPolynomial (Fin n) ℤ
  let toFunLin : (A ⊗[R] KoszulMod R n p) →ₗ[A] KoszulMod A n p :=
    AlgebraTensorModule.lift
      { toFun := fun a =>
          { toFun := fun x I => a * algebraMap R A (x I)
            map_add' := fun x y => by ext I; simp [mul_add]
            map_smul' := fun r x => by
              ext I
              simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def]
              ring }
        map_add' := fun a b => by ext x I; simp [add_mul]
        map_smul' := fun a b => by
          ext x I
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
            smul_eq_mul, RingHom.id_apply]
          ring }
  let invFunLin : KoszulMod A n p →ₗ[A] (A ⊗[R] KoszulMod R n p) :=
    { toFun := fun y => ∑ I : { I : Finset (Fin n) // I.card = p }, y I ⊗ₜ[R] Pi.single I (1 : R)
      map_add' := fun y₁ y₂ => by
        simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun a y => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
          TensorProduct.smul_tmul', smul_eq_mul] }
  refine LinearEquiv.ofLinearMap toFunLin invFunLin ?_ ?_
  · ext y J
    simp only [LinearMap.comp_apply, LinearMap.id_apply, invFunLin, LinearMap.coe_mk,
      AddHom.coe_mk, map_sum, toFunLin, AlgebraTensorModule.lift_tmul, Finset.sum_apply]
    rw [Finset.sum_eq_single J]
    · simp
    · intro I _ hIJ
      rw [Pi.single_eq_of_ne (Ne.symm hIJ), map_zero, mul_zero]
    · intro hJ; exact absurd (Finset.mem_univ J) hJ
  · apply LinearMap.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp [map_add, hu, hv]
    | tmul a x =>
      change invFunLin (toFunLin (a ⊗ₜ[R] x)) = a ⊗ₜ[R] x
      have hto : toFunLin (a ⊗ₜ[R] x) = fun I => a * algebraMap R A (x I) :=
        AlgebraTensorModule.lift_tmul _ a x
      rw [hto]
      change ∑ I : { I : Finset (Fin n) // I.card = p },
          (a * algebraMap R A (x I)) ⊗ₜ[R] Pi.single I (1 : R) = a ⊗ₜ[R] x
      have h1 :
          ∑ I : { I : Finset (Fin n) // I.card = p },
            (a * algebraMap R A (x I)) ⊗ₜ[R] Pi.single I (1 : R) =
          ∑ I : { I : Finset (Fin n) // I.card = p },
            a ⊗ₜ[R] (x I • Pi.single I (1 : R)) := by
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
      rw [h1, ← TensorProduct.tmul_sum]
      congr 1
      ext J
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single J]
      · simp
      · intro I _ hIJ
        rw [Pi.single_eq_of_ne (Ne.symm hIJ), mul_zero]
      · intro hJ; exact absurd (Finset.mem_univ J) hJ

theorem OMA.solution : type_of% @OMA.S_mo_512160.main := by
  refine ⟨fun A _ n f p x => koszulDiff_comp f p x, ?_, ?_⟩
  · intro n
    refine ⟨?_, ?_⟩
    · intro p x hx
      refine ⟨koszulHomotopy n (p + 1) x, ?_⟩
      have h := homotopy_pos n p x
      rw [hx] at h
      have hzero : koszulHomotopy n p 0 = 0 := by
        ext K m
        rw [coeff_koszulHomotopy]
        simp
      rw [hzero, add_zero] at h
      exact h
    · intro x
      constructor
      · intro h0
        exact ⟨koszulHomotopy n 0 x, homotopy_zero n x h0⟩
      · rintro ⟨y, rfl⟩
        simp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [dif_pos (Finset.notMem_empty i)]
        simp
  · intro n A _ _ f hf
    refine ⟨fun p => koszulBaseChangeEquiv n A p, ?_⟩
    intro p z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp [map_add, hu, hv]
    | tmul a x =>
      ext J
      simp only [LinearMap.lTensor_tmul, koszulBaseChangeEquiv, LinearEquiv.coe_ofLinearMap,
        AlgebraTensorModule.lift_tmul, LinearMap.coe_mk, AddHom.coe_mk, koszulDiff,
        map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∉ J.1
      · rw [dif_pos hi, dif_pos hi]
        simp only [map_mul, map_pow, map_neg, map_one, hf i]
        ring
      · rw [dif_neg hi, dif_neg hi, map_zero, mul_zero]
