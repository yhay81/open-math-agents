import OMAStatements.S_mo_194023
import Mathlib

open BigOperators OMA.S_mo_194023

private theorem invCount_comm {n : ℕ} {I J : Finset (Fin n)} (hdisj : Disjoint I J) :
    invCount I J + invCount J I = I.card * J.card := by
  unfold invCount
  have hbij : ((J ×ˢ I).filter fun p => p.2 < p.1).card = ((I ×ˢ J).filter fun p => p.1 < p.2).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hmem, hlt⟩
      rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hmem, hlt⟩
      rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
      exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩, rfl⟩
  rw [hbij]
  have hdisjF : Disjoint ((I ×ˢ J).filter fun p => p.2 < p.1) ((I ×ˢ J).filter fun p => p.1 < p.2) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [← Finset.card_union_of_disjoint hdisjF]
  have hunion : ((I ×ˢ J).filter fun p => p.2 < p.1) ∪ ((I ×ˢ J).filter fun p => p.1 < p.2) = I ×ˢ J := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter]; constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases Finset.mem_product.mp h with ⟨h1, h2⟩
      have hne : p.1 ≠ p.2 := fun heq => Finset.disjoint_left.mp hdisj h1 (heq ▸ h2)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · right; exact ⟨h, hlt⟩
      · left; exact ⟨h, hgt⟩
  rw [hunion, Finset.card_product]

private theorem invCount_union_right {n : ℕ} {I J K : Finset (Fin n)} (hdisj : Disjoint J K) :
    invCount I (J ∪ K) = invCount I J + invCount I K := by
  unfold invCount
  have hu : (I ×ˢ (J ∪ K)).filter (fun p => p.2 < p.1) =
      ((I ×ˢ J).filter fun p => p.2 < p.1) ∪ ((I ×ˢ K).filter fun p => p.2 < p.1) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union]; tauto
  have hd : Disjoint ((I ×ˢ J).filter fun p => p.2 < p.1) ((I ×ˢ K).filter fun p => p.2 < p.1) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
      (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2
  rw [hu, Finset.card_union_of_disjoint hd]

private theorem invCount_union_left {n : ℕ} {I J K : Finset (Fin n)} (hdisj : Disjoint I J) :
    invCount (I ∪ J) K = invCount I K + invCount J K := by
  unfold invCount
  have hu : ((I ∪ J) ×ˢ K).filter (fun p => p.2 < p.1) =
      ((I ×ˢ K).filter fun p => p.2 < p.1) ∪ ((J ×ˢ K).filter fun p => p.2 < p.1) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union]; tauto
  have hd : Disjoint ((I ×ˢ K).filter fun p => p.2 < p.1) ((J ×ˢ K).filter fun p => p.2 < p.1) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
      (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
  rw [hu, Finset.card_union_of_disjoint hd]

private theorem invCount_cocycle {n : ℕ} {I J K : Finset (Fin n)}
    (hIJ : Disjoint I J) (hJK : Disjoint J K) (hIK : Disjoint I K) :
    invCount I J + invCount (I ∪ J) K = invCount J K + invCount I (J ∪ K) := by
  rw [invCount_union_left hIJ, invCount_union_right hJK]; omega

private theorem neg_one_pow_parity {R : Type*} [CommRing R] {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : R) ^ a = (-1 : R) ^ b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h, pow_add, pow_add, pow_mul, pow_mul]
  norm_num

private theorem neg_one_pow_natAbs_eq {R : Type*} [CommRing R] (a b : ℤ) (h : (a - b) % 2 = 0) :
    (-1 : R) ^ a.natAbs = (-1 : R) ^ b.natAbs := by
  apply neg_one_pow_parity; omega

private theorem neg_one_pow_natAbs_eq_of_two_mul {R : Type*} [CommRing R] {a b : ℤ} (k : ℤ)
    (h : a - b = 2 * k) : (-1 : R) ^ a.natAbs = (-1 : R) ^ b.natAbs :=
  neg_one_pow_natAbs_eq a b (by omega)

private theorem neg_one_pow_natAbs_mul_eq {R : Type*} [CommRing R] (a b : ℤ) :
    (-1 : R) ^ a.natAbs * (-1 : R) ^ b.natAbs = (-1 : R) ^ (a + b).natAbs := by
  rw [← pow_add]; apply neg_one_pow_parity; omega

private theorem neg_one_pow_natAbs_cast {R : Type*} [CommRing R] (a : ℤ) :
    (-1 : R) ^ (a.natAbs : ℕ) = (-1 : R) ^ a.natAbs := rfl

private theorem neg_one_pow_self_mul {R : Type*} [CommRing R] (a : ℕ) :
    (-1 : R) ^ a * (-1 : R) ^ a = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

private theorem koszul_comm {R : Type*} [CommRing R] {n : ℕ} {I J : Finset (Fin n)} (hdisj : Disjoint I J) :
    koszul (R := R) I J = (-1 : R) ^ (I.card * J.card) * koszul (R := R) J I := by
  unfold koszul
  have h := invCount_comm hdisj
  have h2 : (-1 : R) ^ invCount I J * (-1 : R) ^ invCount J I = (-1 : R) ^ (I.card * J.card) := by
    rw [← pow_add, h]
  calc (-1 : R) ^ invCount I J
      = (-1 : R) ^ invCount I J * ((-1 : R) ^ invCount J I * (-1 : R) ^ invCount J I) := by
        rw [neg_one_pow_self_mul, mul_one]
    _ = ((-1 : R) ^ invCount I J * (-1 : R) ^ invCount J I) * (-1 : R) ^ invCount J I := by ring
    _ = (-1 : R) ^ (I.card * J.card) * (-1 : R) ^ invCount J I := by rw [h2]

private theorem koszul_cocycle {R : Type*} [CommRing R] {n : ℕ} {I J K : Finset (Fin n)}
    (hIJ : Disjoint I J) (hJK : Disjoint J K) (hIK : Disjoint I K) :
    koszul (R := R) I J * koszul (R := R) (I ∪ J) K =
      koszul (R := R) J K * koszul (R := R) I (J ∪ K) := by
  unfold koszul; rw [← pow_add, ← pow_add, invCount_cocycle hIJ hJK hIK]

private theorem invCount_singleton_left {n : ℕ} (i : Fin n) (I : Finset (Fin n)) :
    invCount {i} I = (I.filter fun a => a < i).card := by
  unfold invCount
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hmem, hlt⟩
    rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr ⟨h2, Finset.mem_singleton.mp h1 ▸ hlt⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1
    have h2 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1
    exact Prod.ext (h1.trans h2.symm) heq
  · intro a ha
    rcases Finset.mem_filter.mp ha with ⟨haI, hlt⟩
    exact ⟨(i, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self i, haI⟩, hlt⟩, rfl⟩

private theorem invCount_singleton_self {n : ℕ} (i : Fin n) : invCount {i} {i} = 0 := by
  simp [invCount]

private theorem leftSign_eq_koszul {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) (I : Finset (Fin n)) :
    leftSign (R := R) i I = koszul (R := R) {i} I := by
  unfold leftSign koszul; rw [invCount_singleton_left]

private theorem leftSign_union {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) {I J : Finset (Fin n)}
    (hdisj : Disjoint I J) :
    leftSign (R := R) i (I ∪ J) = leftSign (R := R) i I * leftSign (R := R) i J := by
  simp_rw [leftSign_eq_koszul]; unfold koszul
  rw [invCount_union_right hdisj, pow_add]

private theorem wedge_mono {R : Type*} [CommRing R] {n : ℕ}
    (f g : MvPolynomial (Fin n) R) (I J : Finset (Fin n)) :
    wedge (monoPV f I) (monoPV g J) =
      if Disjoint I J then monoPV (koszul (R := R) I J • (f * g)) (I ∪ J) else 0 := by
  funext K
  by_cases hd : Disjoint I J
  · rw [if_pos hd]; dsimp only [wedge, monoPV]
    by_cases hK : K = I ∪ J
    · subst hK
      rw [Finset.sum_eq_single I]
      · simp [Finset.union_sdiff_cancel_left hd]
      · intro A _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_powerset.mpr Finset.subset_union_left) hnot
    · rw [if_neg hK]
      refine Finset.sum_eq_zero fun A hA => ?_
      by_cases hAI : A = I
      · subst hAI
        have hneJ : K \ A ≠ J := fun hEq => hK (by rw [← Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hA), hEq])
        simp [hneJ]
      · simp [hAI]
  · rw [if_neg hd]; dsimp only [wedge, monoPV]
    refine Finset.sum_eq_zero fun A _ => ?_
    by_cases hAI : A = I
    · subst hAI
      have hneJ : K \ A ≠ J := fun hEq => hd (hEq ▸ disjoint_sdiff_self_right)
      simp [hneJ]
    · simp [hAI]

private theorem pv_expand {R : Type*} [CommRing R] {n : ℕ} (P : PolyVec R n) :
    P = ∑ I : Finset (Fin n), monoPV (P I) I := by
  funext K; rw [Finset.sum_apply, Finset.sum_eq_single K]
  · simp [monoPV]
  · intro I _ hne; simp [monoPV, Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ K) h

private theorem pv_hom_expand {R : Type*} [CommRing R] {n : ℕ} {p : ℕ} {P : PolyVec R n}
    (hP : IsHomPV p P) :
    P = ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => I.card = p), monoPV (P I) I := by
  funext K; rw [Finset.sum_apply]
  by_cases hK : K.card = p
  · rw [Finset.sum_eq_single K]
    · simp [monoPV]
    · intro I _ hne; simp [monoPV, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ K, hK⟩) h
  · rw [hP K hK]; symm
    refine Finset.sum_eq_zero fun I hI => ?_
    simp [monoPV, show K ≠ I from fun heq => hK (heq ▸ (Finset.mem_filter.mp hI).2)]

private theorem wedge_add_left {R : Type*} [CommRing R] {n : ℕ} (P₁ P₂ Q : PolyVec R n) :
    wedge (P₁ + P₂) Q = wedge P₁ Q + wedge P₂ Q := by
  funext K; simp [wedge, add_mul, smul_add, Finset.sum_add_distrib]

private theorem wedge_add_right {R : Type*} [CommRing R] {n : ℕ} (P Q₁ Q₂ : PolyVec R n) :
    wedge P (Q₁ + Q₂) = wedge P Q₁ + wedge P Q₂ := by
  funext K; simp [wedge, mul_add, smul_add, Finset.sum_add_distrib]

private theorem wedge_zero_left {R : Type*} [CommRing R] {n : ℕ} (Q : PolyVec R n) :
    wedge 0 Q = 0 := by funext K; simp [wedge]

private theorem wedge_zero_right {R : Type*} [CommRing R] {n : ℕ} (P : PolyVec R n) :
    wedge P 0 = 0 := by funext K; simp [wedge]

private theorem wedge_smul_left {R : Type*} [CommRing R] {n : ℕ} (r : R) (P Q : PolyVec R n) :
    wedge (r • P) Q = r • wedge P Q := by
  funext K; simp only [wedge, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [smul_mul_assoc, smul_comm]

private theorem wedge_smul_right {R : Type*} [CommRing R] {n : ℕ} (r : R) (P Q : PolyVec R n) :
    wedge P (r • Q) = r • wedge P Q := by
  funext K; simp only [wedge, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_smul_comm, smul_comm]

private theorem wedge_neg_left {R : Type*} [CommRing R] {n : ℕ} (P Q : PolyVec R n) :
    wedge (-P) Q = -wedge P Q := by
  rw [show -P = (-1 : R) • P by simp, wedge_smul_left]; simp

private theorem wedge_neg_right {R : Type*} [CommRing R] {n : ℕ} (P Q : PolyVec R n) :
    wedge P (-Q) = -wedge P Q := by
  rw [show -Q = (-1 : R) • Q by simp, wedge_smul_right]; simp

private theorem wedge_sum_left {R : Type*} [CommRing R] {n : ℕ} {α : Type*}
    (s : Finset α) (F : α → PolyVec R n) (Q : PolyVec R n) :
    wedge (∑ a ∈ s, F a) Q = ∑ a ∈ s, wedge (F a) Q := by
  induction s using Finset.cons_induction with
  | empty => simp [wedge_zero_left]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, wedge_add_left, ih]

private theorem wedge_sum_right {R : Type*} [CommRing R] {n : ℕ} {α : Type*}
    (P : PolyVec R n) (s : Finset α) (F : α → PolyVec R n) :
    wedge P (∑ a ∈ s, F a) = ∑ a ∈ s, wedge P (F a) := by
  induction s using Finset.cons_induction with
  | empty => simp [wedge_zero_right]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, wedge_add_right, ih]

private theorem wedge_assoc {R : Type*} [CommRing R] {n : ℕ} (P Q S : PolyVec R n) :
    wedge (wedge P Q) S = wedge P (wedge Q S) := by
  rw [pv_expand P, pv_expand Q, pv_expand S]
  simp only [wedge_sum_left, wedge_sum_right]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun K _ => ?_
  rw [wedge_mono, wedge_mono]
  by_cases hKJ : Disjoint K J <;> by_cases hJI : Disjoint J I <;> by_cases hKI : Disjoint K I
  · rw [if_pos hKJ, if_pos hJI, wedge_mono, wedge_mono,
      if_pos (Finset.disjoint_union_left.mpr ⟨hKI, hJI⟩),
      if_pos (Finset.disjoint_union_right.mpr ⟨hKJ, hKI⟩), Finset.union_assoc]
    funext L; dsimp only [monoPV]; split_ifs
    · rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, mul_assoc,
        mul_comm (koszul (R := R) (K ∪ J) I) _, mul_comm (koszul (R := R) K (J ∪ I)) _,
        koszul_cocycle hKJ hJI hKI]
    · rfl
  · rw [if_pos hKJ, if_pos hJI, wedge_mono, wedge_mono,
      if_neg (fun h => hKI (Finset.disjoint_union_left.mp h).1),
      if_neg (fun h => hKI (Finset.disjoint_union_right.mp h).2)]
  · rw [if_pos hKJ, if_neg hJI, wedge_mono,
      if_neg (fun h => hJI (Finset.disjoint_union_left.mp h).2), wedge_zero_right]
  · rw [if_pos hKJ, if_neg hJI, wedge_mono,
      if_neg (fun h => hJI (Finset.disjoint_union_left.mp h).2), wedge_zero_right]
  · rw [if_neg hKJ, if_pos hJI, wedge_zero_left, wedge_mono,
      if_neg (fun h => hKJ (Finset.disjoint_union_right.mp h).1)]
  · rw [if_neg hKJ, if_pos hJI, wedge_zero_left, wedge_mono,
      if_neg (fun h => hKJ (Finset.disjoint_union_right.mp h).1)]
  · rw [if_neg hKJ, if_neg hJI, wedge_zero_left, wedge_zero_right]
  · rw [if_neg hKJ, if_neg hJI, wedge_zero_left, wedge_zero_right]

private theorem wedge_comm {R : Type*} [CommRing R] {n : ℕ} {p q : ℕ} {P Q : PolyVec R n}
    (hP : IsHomPV p P) (hQ : IsHomPV q Q) :
    wedge P Q = ((-1 : R) ^ (p * q)) • wedge Q P := by
  rw [pv_hom_expand hP, pv_hom_expand hQ]
  simp only [wedge_sum_left, wedge_sum_right, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J hJ => Finset.sum_congr rfl fun I hI => ?_
  have hcI := (Finset.mem_filter.mp hI).2
  have hcJ := (Finset.mem_filter.mp hJ).2
  rw [wedge_mono, wedge_mono]
  by_cases hd : Disjoint I J
  · rw [if_pos hd, if_pos hd.symm, Finset.union_comm J I]
    funext K; dsimp only [monoPV, Pi.smul_apply]; split_ifs
    · rw [smul_smul, mul_comm (P J) (Q I), ← hcI, ← hcJ, koszul_comm hd.symm]
    · simp
  · rw [if_neg hd, if_neg (fun h => hd h.symm), smul_zero]

private theorem isHom_wedge {R : Type*} [CommRing R] {n : ℕ} {p q : ℕ} {P Q : PolyVec R n}
    (hP : IsHomPV p P) (hQ : IsHomPV q Q) : IsHomPV (p + q) (wedge P Q) := by
  intro K hK
  dsimp only [wedge]
  refine Finset.sum_eq_zero fun I hI => ?_
  by_cases hcI : I.card = p
  · have hsub : I ⊆ K := Finset.mem_powerset.mp hI
    have hcJ : (K \ I).card ≠ q := by
      have := Finset.card_sdiff_add_card_eq_card hsub; omega
    rw [hQ (K \ I) hcJ, mul_zero, smul_zero]
  · rw [hP I hcI, zero_mul, smul_zero]

private theorem dx_mono {R : Type*} [CommRing R] {n : ℕ} (i : Fin n)
    (f : MvPolynomial (Fin n) R) (I : Finset (Fin n)) :
    dx i (monoPV f I) = monoPV (MvPolynomial.pderiv i f) I := by
  funext K; dsimp only [dx, monoPV]; split_ifs <;> simp

private theorem dxi_mono {R : Type*} [CommRing R] {n : ℕ} (i : Fin n)
    (f : MvPolynomial (Fin n) R) (I : Finset (Fin n)) :
    dxi i (monoPV f I) =
      if i ∈ I then monoPV (leftSign (R := R) i (I.erase i) • f) (I.erase i) else 0 := by
  funext K; dsimp only [dxi, monoPV]
  by_cases hi : i ∈ I
  · rw [if_pos hi]
    by_cases hK : K = I.erase i
    · subst hK; rw [if_neg (Finset.notMem_erase i I), Finset.insert_erase hi, if_pos rfl]; dsimp only [monoPV]; rw [if_pos rfl]
    · by_cases hiK : i ∈ K
      · rw [if_pos hiK]; dsimp only [monoPV]; rw [if_neg hK]
      · rw [if_neg hiK, if_neg (fun h => hK (by rw [← h, Finset.erase_insert hiK])), smul_zero]; dsimp only [monoPV]; rw [if_neg hK]
  · rw [if_neg hi]
    by_cases hiK : i ∈ K
    · rw [if_pos hiK]; rfl
    · rw [if_neg hiK, if_neg (fun h : insert i K = I => hi (h ▸ Finset.mem_insert_self i K)), smul_zero]; rfl

private theorem dx_zero {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) : dx i (0 : PolyVec R n) = 0 := by
  funext K; simp [dx]

private theorem dxi_zero {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) : dxi i (0 : PolyVec R n) = 0 := by
  funext K; dsimp [dxi]; split_ifs <;> simp

private theorem dx_add {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) (P Q : PolyVec R n) :
    dx i (P + Q) = dx i P + dx i Q := by funext K; exact map_add _ _ _

private theorem dx_smul {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) (r : R) (P : PolyVec R n) :
    dx i (r • P) = r • dx i P := by funext K; exact (MvPolynomial.pderiv i).map_smul r (P K)

private theorem dxi_add {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) (P Q : PolyVec R n) :
    dxi i (P + Q) = dxi i P + dxi i Q := by funext K; dsimp [dxi]; split_ifs <;> simp [smul_add]

private theorem dxi_smul {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) (r : R) (P : PolyVec R n) :
    dxi i (r • P) = r • dxi i P := by
  funext K; dsimp [dxi]
  by_cases hi : i ∈ K
  · simp [hi]
  · simp only [hi, ↓reduceIte, Pi.smul_apply]; exact smul_comm _ _ _

private theorem dx_sum {R : Type*} [CommRing R] {n : ℕ} {α : Type*} (i : Fin n)
    (s : Finset α) (F : α → PolyVec R n) : dx i (∑ a ∈ s, F a) = ∑ a ∈ s, dx i (F a) := by
  funext K; simp [dx, Finset.sum_apply, map_sum]

private theorem dxi_sum {R : Type*} [CommRing R] {n : ℕ} {α : Type*} (i : Fin n)
    (s : Finset α) (F : α → PolyVec R n) : dxi i (∑ a ∈ s, F a) = ∑ a ∈ s, dxi i (F a) := by
  funext K; simp [dxi, Finset.sum_apply]; split_ifs <;> simp [Finset.smul_sum]

private theorem isHom_dx {R : Type*} [CommRing R] {n : ℕ} {p : ℕ} (i : Fin n) {P : PolyVec R n}
    (hP : IsHomPV p P) : IsHomPV p (dx i P) := by
  intro K hK; simp [dx, hP K hK]

private theorem isHom_dxi {R : Type*} [CommRing R] {n : ℕ} {p : ℕ} (i : Fin n) {P : PolyVec R n}
    (hP : IsHomPV p P) : IsHomPV (p - 1) (dxi i P) := by
  intro K hK; dsimp only [dxi]
  by_cases hi : i ∈ K
  · rw [if_pos hi]
  · rw [if_neg hi]
    have hne : (insert i K).card ≠ p := by rw [Finset.card_insert_of_notMem hi]; omega
    rw [hP (insert i K) hne, smul_zero]

private theorem dxi_eq_zero_of_hom_zero {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) {P : PolyVec R n}
    (hP : IsHomPV 0 P) : dxi i P = 0 := by
  funext K; dsimp only [dxi]
  by_cases hi : i ∈ K
  · rw [if_pos hi]; rfl
  · rw [if_neg hi, hP (insert i K) (by simp), smul_zero]; rfl

private theorem mv_pderiv_comm {σ R : Type*} [CommRing R] [DecidableEq σ] (i j : σ)
    (p : MvPolynomial σ R) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j p) = MvPolynomial.pderiv j (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f k ih =>
    simp only [Derivation.leibniz, map_add, MvPolynomial.pderiv_X, smul_eq_mul, ih]
    have hc : ∀ (a b : σ), MvPolynomial.pderiv a ((Pi.single b (1 : MvPolynomial σ R) : σ → MvPolynomial σ R) a) = 0 := by
      intro a b; by_cases hab : a = b <;> simp [hab, Derivation.map_one_eq_zero]
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, hc] <;> ring

private theorem dx_comm {R : Type*} [CommRing R] {n : ℕ} (i j : Fin n) (P : PolyVec R n) :
    dx i (dx j P) = dx j (dx i P) := by
  funext K; exact mv_pderiv_comm i j (P K)

private theorem dx_dxi_comm {R : Type*} [CommRing R] {n : ℕ} (i j : Fin n) (P : PolyVec R n) :
    dx i (dxi j P) = dxi j (dx i P) := by
  funext K; dsimp only [dx, dxi]; split_ifs <;> simp [map_smul]

private theorem dxi_dxi_anticomm {R : Type*} [CommRing R] {n : ℕ} (i j : Fin n) (P : PolyVec R n) :
    dxi i (dxi j P) = -(dxi j (dxi i P)) := by
  funext K; dsimp only [dxi, Pi.neg_apply]
  by_cases hi : i ∈ K
  · rw [if_pos hi]
    by_cases hj : j ∈ K
    · rw [if_pos hj, neg_zero]
    · rw [if_neg hj, if_pos (Finset.mem_insert_of_mem hi), smul_zero, neg_zero]
  · rw [if_neg hi]
    by_cases hj : j ∈ K
    · rw [if_pos hj, if_pos (Finset.mem_insert_of_mem hj), smul_zero, neg_zero]
    · rw [if_neg hj]
      by_cases hij : i = j
      · subst hij; rw [if_pos (Finset.mem_insert_self i K), smul_zero, neg_zero]
      · have hj' : j ∉ insert i K := fun h => (Finset.mem_insert.mp h).elim (Ne.symm hij) hj
        have hi' : i ∉ insert j K := fun h => (Finset.mem_insert.mp h).elim hij hi
        rw [if_neg hj', if_neg hi', Finset.insert_comm j i K, smul_smul, smul_smul, ← neg_smul]
        congr 1
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have h1 : ((insert i K).filter fun a => a < j).card = (K.filter fun a => a < j).card + 1 := by
            rw [Finset.filter_insert, if_pos hlt, Finset.card_insert_of_notMem (fun h => hi (Finset.mem_filter.mp h).1)]
          have h2 : ((insert j K).filter fun a => a < i).card = (K.filter fun a => a < i).card := by
            rw [Finset.filter_insert, if_neg (not_lt.mpr hlt.le)]
          unfold leftSign; rw [h1, h2, pow_succ]; ring
        · have h1 : ((insert i K).filter fun a => a < j).card = (K.filter fun a => a < j).card := by
            rw [Finset.filter_insert, if_neg (not_lt.mpr hgt.le)]
          have h2 : ((insert j K).filter fun a => a < i).card = (K.filter fun a => a < i).card + 1 := by
            rw [Finset.filter_insert, if_pos hgt, Finset.card_insert_of_notMem (fun h => hj (Finset.mem_filter.mp h).1)]
          unfold leftSign; rw [h1, h2, pow_succ]; ring

private theorem dx_wedge {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) (P Q : PolyVec R n) :
    dx i (wedge P Q) = wedge (dx i P) Q + wedge P (dx i Q) := by
  funext K
  simp only [dx, wedge, Pi.add_apply, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [(MvPolynomial.pderiv i).map_smul, Derivation.leibniz, smul_add]
  simp only [smul_eq_mul]
  rw [mul_comm (Q (K \ I)) ((MvPolynomial.pderiv i) (P I)), add_comm]

private theorem dxi_wedge {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) {p : ℕ} (P Q : PolyVec R n)
    (hP : IsHomPV p P) :
    dxi i (wedge P Q) = wedge (dxi i P) Q + ((-1 : R) ^ p) • wedge P (dxi i Q) := by
  rw [pv_hom_expand hP, pv_expand Q]
  simp only [wedge_sum_left, wedge_sum_right, dxi_sum, Finset.smul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hcI : I.card = p := (Finset.mem_filter.mp hI).2
  rw [wedge_mono, dxi_mono, dxi_mono]
  by_cases hd : Disjoint I J
  · rw [if_pos hd, dxi_mono]
    by_cases hiI : i ∈ I
    · have hiJ : i ∉ J := fun h => Finset.disjoint_left.mp hd hiI h
      rw [if_pos hiI, if_neg hiJ, wedge_zero_right, smul_zero, add_zero, if_pos (Finset.mem_union_left J hiI)]
      have hd' : Disjoint (I.erase i) J := hd.mono_left (Finset.erase_subset i I)
      rw [wedge_mono, if_pos hd']
      have her : (I ∪ J).erase i = I.erase i ∪ J := by
        ext x; simp only [Finset.mem_erase, Finset.mem_union]
        exact ⟨fun ⟨hx, h⟩ => h.elim (fun h1 => Or.inl ⟨hx, h1⟩) Or.inr,
          fun h => h.elim (fun ⟨hx, h1⟩ => ⟨hx, Or.inl h1⟩) (fun h2 => ⟨fun hx => hiJ (hx ▸ h2), Or.inr h2⟩)⟩
      rw [her]; funext K; dsimp only [monoPV]; split_ifs
      · rw [smul_smul, smul_mul_assoc, smul_smul]; congr 1
        rw [leftSign_eq_koszul, leftSign_eq_koszul]
        have h1 : koszul (R := R) {i} (I.erase i ∪ J) = koszul (R := R) {i} (I.erase i) * koszul (R := R) {i} J := by
          unfold koszul; rw [← pow_add, ← invCount_union_right hd']
        have h2 : koszul (R := R) I J = koszul (R := R) {i} J * koszul (R := R) (I.erase i) J := by
          unfold koszul; rw [← pow_add, ← invCount_union_left (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i I))]
          congr 2; rw [show ({i} ∪ I.erase i) = insert i (I.erase i) from rfl, Finset.insert_erase hiI]
        rw [h1, h2]
        calc koszul (R := R) {i} (I.erase i) * koszul (R := R) {i} J * (koszul (R := R) {i} J * koszul (R := R) (I.erase i) J)
            = koszul (R := R) (I.erase i) J * koszul (R := R) {i} (I.erase i) * (koszul (R := R) {i} J * koszul (R := R) {i} J) := by ring
          _ = koszul (R := R) (I.erase i) J * koszul (R := R) {i} (I.erase i) := by unfold koszul; rw [neg_one_pow_self_mul, mul_one]
      · rfl
    · rw [if_neg hiI, wedge_zero_left, zero_add]
      by_cases hiJ : i ∈ J
      · rw [if_pos hiJ, if_pos (Finset.mem_union_right I hiJ)]
        have hd' : Disjoint I (J.erase i) := hd.mono_right (Finset.erase_subset i J)
        rw [wedge_mono, if_pos hd']
        have her : (I ∪ J).erase i = I ∪ J.erase i := by
          ext x; simp only [Finset.mem_erase, Finset.mem_union]
          exact ⟨fun ⟨hx, h⟩ => h.elim Or.inl (fun h2 => Or.inr ⟨hx, h2⟩),
            fun h => h.elim (fun h1 => ⟨fun hx => hiI (hx ▸ h1), Or.inl h1⟩) (fun ⟨hx, h2⟩ => ⟨hx, Or.inr h2⟩)⟩
        rw [her]; funext K; dsimp only [monoPV, Pi.smul_apply]; split_ifs
        · rw [smul_smul, mul_smul_comm, smul_smul, smul_smul]; congr 1
          have h1 := leftSign_union (R := R) i hd'
          have h2 : koszul (R := R) I J = koszul (R := R) I {i} * koszul (R := R) I (J.erase i) := by
            unfold koszul; rw [← pow_add, ← invCount_union_right (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i J))]
            congr 2; rw [show ({i} ∪ J.erase i) = insert i (J.erase i) from rfl, Finset.insert_erase hiJ]
          have h3 : koszul (R := R) I {i} = (-1 : R) ^ p * leftSign (R := R) i I := by
            rw [koszul_comm (Finset.disjoint_singleton_right.mpr hiI), ← leftSign_eq_koszul, hcI, Finset.card_singleton, mul_one]
          have hsq : leftSign (R := R) i I * leftSign (R := R) i I = 1 := by
            unfold leftSign; exact neg_one_pow_self_mul _
          rw [h1, h2, h3]
          calc leftSign (R := R) i I * leftSign (R := R) i (J.erase i) * ((-1 : R) ^ p * leftSign (R := R) i I * koszul (R := R) I (J.erase i))
              = (leftSign (R := R) i I * leftSign (R := R) i I) * (leftSign (R := R) i (J.erase i) * koszul (R := R) I (J.erase i) * (-1 : R) ^ p) := by ring
            _ = leftSign (R := R) i (J.erase i) * koszul (R := R) I (J.erase i) * (-1 : R) ^ p := by rw [hsq, one_mul]
            _ = (-1 : R) ^ p * koszul (R := R) I (J.erase i) * leftSign (R := R) i (J.erase i) := by ring
        · simp
      · rw [if_neg hiJ, if_neg (by simp [hiI, hiJ]), wedge_zero_right, smul_zero]
  · rw [if_neg hd, dxi_zero]; symm
    by_cases hiI : i ∈ I
    · by_cases hiJ : i ∈ J
      · rw [if_pos hiI, if_pos hiJ, wedge_mono, wedge_mono]
        by_cases hd1 : Disjoint (I.erase i) J
        · have hd2 : Disjoint I (J.erase i) := by
            rw [Finset.disjoint_left] at hd1 ⊢; intro x hxI hxJ
            by_cases hxi : x = i
            · exact (Finset.mem_erase.mp hxJ).1 hxi
            · exact hd1 (Finset.mem_erase.mpr ⟨hxi, hxI⟩) (Finset.mem_erase.mp hxJ).2
          rw [if_pos hd1, if_pos hd2]
          have heqU : I.erase i ∪ J = I ∪ J.erase i := by
            ext x; simp only [Finset.mem_union, Finset.mem_erase]
            by_cases hxi : x = i
            · subst hxi; simp [hiI, hiJ]
            · simp [hxi]
          rw [heqU]
          funext K; dsimp only [monoPV, Pi.add_apply, Pi.smul_apply]; split_ifs
          · rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, smul_smul, ← add_smul]
            have hz : koszul (R := R) (I.erase i) J * leftSign (R := R) i (I.erase i) +
                (-1 : R) ^ p * (koszul (R := R) I (J.erase i) * leftSign (R := R) i (J.erase i)) = 0 := by
              have hA : koszul (R := R) (I.erase i) J = koszul (R := R) (I.erase i) {i} * koszul (R := R) (I.erase i) (J.erase i) := by
                unfold koszul; rw [← pow_add, ← invCount_union_right (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i J))]
                congr 2; rw [show ({i} ∪ J.erase i) = insert i (J.erase i) from rfl, Finset.insert_erase hiJ]
              have hB : koszul (R := R) I (J.erase i) = koszul (R := R) {i} (J.erase i) * koszul (R := R) (I.erase i) (J.erase i) := by
                unfold koszul; rw [← pow_add, ← invCount_union_left (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i I))]
                congr 2; rw [show ({i} ∪ I.erase i) = insert i (I.erase i) from rfl, Finset.insert_erase hiI]
              have hC : leftSign (R := R) i (I.erase i) = (-1 : R) ^ (I.erase i).card * koszul (R := R) (I.erase i) {i} := by
                rw [leftSign_eq_koszul, koszul_comm (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i I)), Finset.card_singleton, one_mul]
              have hcEr : (I.erase i).card + 1 = p := by
                rw [Finset.card_erase_of_mem hiI, hcI]; have := Finset.card_pos.mpr ⟨i, hiI⟩; omega
              rw [hA, hB, hC, leftSign_eq_koszul (i := i) (I := J.erase i)]
              have hsq1 : koszul (R := R) (I.erase i) {i} * koszul (R := R) (I.erase i) {i} = 1 := neg_one_pow_self_mul _
              have hsq2 : koszul (R := R) {i} (J.erase i) * koszul (R := R) {i} (J.erase i) = 1 := neg_one_pow_self_mul _
              have hneg1 : (-1 : R) ^ p = -((-1 : R) ^ (I.erase i).card) := by
                rw [← hcEr, pow_succ]; ring
              rw [hneg1]
              calc koszul (R := R) (I.erase i) {i} * koszul (R := R) (I.erase i) (J.erase i) * ((-1 : R) ^ (I.erase i).card * koszul (R := R) (I.erase i) {i}) +
                  -(-1 : R) ^ (I.erase i).card * (koszul (R := R) {i} (J.erase i) * koszul (R := R) (I.erase i) (J.erase i) * koszul (R := R) {i} (J.erase i))
                  = (-1 : R) ^ (I.erase i).card * koszul (R := R) (I.erase i) (J.erase i) * (koszul (R := R) (I.erase i) {i} * koszul (R := R) (I.erase i) {i} - koszul (R := R) {i} (J.erase i) * koszul (R := R) {i} (J.erase i)) := by ring
                _ = 0 := by rw [hsq1, hsq2, sub_self, mul_zero]
            rw [show koszul (R := R) (I.erase i) J * leftSign (R := R) i (I.erase i) +
                (-1 : R) ^ p * koszul (R := R) I (J.erase i) * leftSign (R := R) i (J.erase i) = 0 by rw [mul_assoc]; exact hz, zero_smul]
            rfl
          · simp
        · have hd2 : ¬ Disjoint I (J.erase i) := by
            intro h; apply hd1; rw [Finset.disjoint_left] at h ⊢
            intro x hxI hxJ
            by_cases hxi : x = i
            · exact (Finset.mem_erase.mp hxI).1 hxi
            · exact h (Finset.mem_erase.mp hxI).2 (Finset.mem_erase.mpr ⟨hxi, hxJ⟩)
          rw [if_neg hd1, if_neg hd2, smul_zero, add_zero]
      · have hnd : ¬ Disjoint (I.erase i) J := by
          intro h; apply hd; rw [Finset.disjoint_left] at h ⊢
          intro x hxI hxJ
          by_cases hxi : x = i
          · exact hiJ (hxi ▸ hxJ)
          · exact h (Finset.mem_erase.mpr ⟨hxi, hxI⟩) hxJ
        rw [if_pos hiI, if_neg hiJ, wedge_mono, if_neg hnd, wedge_zero_right, smul_zero, add_zero]
    · by_cases hiJ : i ∈ J
      · have hnd : ¬ Disjoint I (J.erase i) := by
          intro h; apply hd; rw [Finset.disjoint_left] at h ⊢
          intro x hxI hxJ
          by_cases hxi : x = i
          · exact hiI (hxi ▸ hxI)
          · exact h hxI (Finset.mem_erase.mpr ⟨hxi, hxJ⟩)
        rw [if_neg hiI, if_pos hiJ, wedge_zero_left, zero_add, wedge_mono, if_neg hnd, smul_zero]
      · rw [if_neg hiI, if_neg hiJ, wedge_zero_left, wedge_zero_right, smul_zero, add_zero]

private theorem schoutenH_eq {R : Type*} [CommRing R] {n : ℕ} (p : ℕ) (P Q : PolyVec R n) :
    schoutenH p P Q = ∑ i : Fin n, (wedge (dx i P) (dxi i Q) + (-1 : R) ^ p • wedge (dxi i P) (dx i Q)) := by
  funext K; simp [schoutenH, Finset.sum_apply]

private theorem isHom_schoutenH {R : Type*} [CommRing R] {n : ℕ} {p q : ℕ} {P Q : PolyVec R n}
    (hP : IsHomPV p P) (hQ : IsHomPV q Q) : IsHomPV (p + q - 1) (schoutenH p P Q) := by
  intro K hK
  dsimp only [schoutenH]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : wedge (dx i P) (dxi i Q) K = 0 := by
    by_cases hq : q = 0
    · subst hq; rw [dxi_eq_zero_of_hom_zero i hQ, wedge_zero_right]; rfl
    · exact isHom_wedge (isHom_dx i hP) (isHom_dxi i hQ) K (by omega)
  have h2 : wedge (dxi i P) (dx i Q) K = 0 := by
    by_cases hp : p = 0
    · subst hp; rw [dxi_eq_zero_of_hom_zero i hP, wedge_zero_left]; rfl
    · exact isHom_wedge (isHom_dxi i hP) (isHom_dx i hQ) K (by omega)
  rw [h1, h2, smul_zero, add_zero]

private theorem schoutenH_skew {R : Type*} [CommRing R] {n : ℕ} {p q : ℕ} {P Q : PolyVec R n}
    (hP : IsHomPV p P) (hQ : IsHomPV q Q) :
    schoutenH q Q P = (-((-1 : R) ^ (((p : ℤ) - 1) * ((q : ℤ) - 1)).natAbs)) • schoutenH p P Q := by
  rw [schoutenH_eq, schoutenH_eq, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [wedge_comm (isHom_dx i hQ) (isHom_dxi i hP), wedge_comm (isHom_dxi i hQ) (isHom_dx i hP),
    smul_smul, smul_add, smul_smul, add_comm]
  by_cases hq : q = 0
  · subst hq
    rw [dxi_eq_zero_of_hom_zero i hQ, wedge_zero_right, smul_zero, smul_zero, zero_add]
    by_cases hp : p = 0
    · subst hp; rw [dxi_eq_zero_of_hom_zero i hP, wedge_zero_left, smul_zero, smul_zero, add_zero]
    · have hc2 : (-1 : R) ^ (0 * (p - 1)) = -((-1 : R) ^ (((p : ℤ) - 1) * (((0 : ℕ) : ℤ) - 1)).natAbs) * (-1 : R) ^ p := by
        rw [show (-1 : R) ^ (0 * (p - 1)) = (-1 : R) ^ (0 : ℤ).natAbs by simp,
          show -((-1 : R) ^ (((p : ℤ) - 1) * (((0 : ℕ) : ℤ) - 1)).natAbs) * (-1 : R) ^ p =
            (-1 : R) ^ (1 : ℤ).natAbs * (-1 : R) ^ (((p : ℤ) - 1) * (((0 : ℕ) : ℤ) - 1)).natAbs * (-1 : R) ^ (p : ℤ).natAbs by simp,
          neg_one_pow_natAbs_mul_eq, neg_one_pow_natAbs_mul_eq]
        exact neg_one_pow_natAbs_eq_of_two_mul (-1 : ℤ) (by push_cast; ring)
      rw [hc2, zero_add]
  · by_cases hp : p = 0
    · subst hp
      rw [dxi_eq_zero_of_hom_zero i hP, wedge_zero_left, smul_zero, smul_zero, add_zero]
      have hc1 : (-1 : R) ^ q * (-1 : R) ^ ((q - 1) * 0) = -((-1 : R) ^ ((((0 : ℕ) : ℤ) - 1) * ((q : ℤ) - 1)).natAbs) := by
        rw [show (-1 : R) ^ q * (-1 : R) ^ ((q - 1) * 0) = (-1 : R) ^ (q : ℤ).natAbs by simp,
          show -((-1 : R) ^ ((((0 : ℕ) : ℤ) - 1) * ((q : ℤ) - 1)).natAbs) =
            (-1 : R) ^ (1 : ℤ).natAbs * (-1 : R) ^ ((((0 : ℕ) : ℤ) - 1) * ((q : ℤ) - 1)).natAbs by simp,
          neg_one_pow_natAbs_mul_eq]
        exact neg_one_pow_natAbs_eq_of_two_mul ((q : ℤ) - 1) (by push_cast; ring)
      rw [hc1, add_zero]
    · have hc1 : (-1 : R) ^ q * (-1 : R) ^ ((q - 1) * p) = -((-1 : R) ^ (((p : ℤ) - 1) * ((q : ℤ) - 1)).natAbs) := by
        rw [← pow_add,
          show (-1 : R) ^ (q + (q - 1) * p) = (-1 : R) ^ ((q + (q - 1) * p : ℕ) : ℤ).natAbs from rfl,
          show -((-1 : R) ^ (((p : ℤ) - 1) * ((q : ℤ) - 1)).natAbs) =
            (-1 : R) ^ (1 : ℤ).natAbs * (-1 : R) ^ (((p : ℤ) - 1) * ((q : ℤ) - 1)).natAbs by simp,
          neg_one_pow_natAbs_mul_eq]
        exact neg_one_pow_natAbs_eq_of_two_mul ((q : ℤ) - 1) (by
          push_cast [Nat.cast_sub (Nat.pos_of_ne_zero hq)]; ring)
      have hc2 : (-1 : R) ^ (q * (p - 1)) = -((-1 : R) ^ (((p : ℤ) - 1) * ((q : ℤ) - 1)).natAbs) * (-1 : R) ^ p := by
        rw [show (-1 : R) ^ (q * (p - 1)) = (-1 : R) ^ ((q * (p - 1) : ℕ) : ℤ).natAbs from rfl,
          show -((-1 : R) ^ (((p : ℤ) - 1) * ((q : ℤ) - 1)).natAbs) * (-1 : R) ^ p =
            (-1 : R) ^ (1 : ℤ).natAbs * (-1 : R) ^ (((p : ℤ) - 1) * ((q : ℤ) - 1)).natAbs * (-1 : R) ^ (p : ℤ).natAbs by simp,
          neg_one_pow_natAbs_mul_eq, neg_one_pow_natAbs_mul_eq]
        exact neg_one_pow_natAbs_eq_of_two_mul (-1 : ℤ) (by
          push_cast [Nat.cast_sub (Nat.pos_of_ne_zero hp)]; ring)
      rw [hc1, hc2]

private theorem schoutenH_leibniz {R : Type*} [CommRing R] {n : ℕ} {p q : ℕ} {P Q S : PolyVec R n}
    (hP : IsHomPV p P) (hQ : IsHomPV q Q) :
    schoutenH p P (wedge Q S) =
      wedge (schoutenH p P Q) S +
        ((-1 : R) ^ (((p : ℤ) - 1) * (q : ℤ)).natAbs) • wedge Q (schoutenH p P S) := by
  rw [schoutenH_eq, schoutenH_eq, schoutenH_eq, wedge_sum_left, wedge_sum_right, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dxi_wedge i Q S hQ, dx_wedge i Q S, wedge_add_right, wedge_add_right,
    wedge_smul_right, smul_add,
    wedge_add_left, wedge_smul_left,
    wedge_add_right, wedge_smul_right, smul_add,
    ← wedge_assoc, ← wedge_assoc, ← wedge_assoc, ← wedge_assoc,
    ← wedge_assoc, ← wedge_assoc]
  have h1 : wedge (dx i P) Q = ((-1 : R) ^ (p * q)) • wedge Q (dx i P) := wedge_comm (isHom_dx i hP) hQ
  have h2 : wedge (dxi i P) Q = ((-1 : R) ^ ((p - 1) * q)) • wedge Q (dxi i P) := wedge_comm (isHom_dxi i hP) hQ
  rw [h1, h2, wedge_smul_left, wedge_smul_left, smul_smul, smul_smul, smul_smul]
  have hs1 : (-1 : R) ^ q * (-1 : R) ^ (p * q) = (-1 : R) ^ (((p : ℤ) - 1) * (q : ℤ)).natAbs := by
    rw [← pow_add]
    exact neg_one_pow_natAbs_eq_of_two_mul (a := ((q + p * q : ℕ) : ℤ)) (b := ((p : ℤ) - 1) * (q : ℤ)) (q : ℤ) (by push_cast; ring)
  rw [hs1]
  by_cases hp : p = 0
  · subst hp
    rw [dxi_eq_zero_of_hom_zero i hP]
    simp [wedge_zero_left, wedge_zero_right]
  · have hs2 : (-1 : R) ^ p * (-1 : R) ^ ((p - 1) * q) = (-1 : R) ^ (((p : ℤ) - 1) * (q : ℤ)).natAbs * (-1 : R) ^ p := by
      rw [← pow_add, show (-1 : R) ^ (((p : ℤ) - 1) * (q : ℤ)).natAbs * (-1 : R) ^ p =
            (-1 : R) ^ (((p : ℤ) - 1) * (q : ℤ)).natAbs * (-1 : R) ^ (p : ℤ).natAbs from rfl,
          neg_one_pow_natAbs_mul_eq]
      exact neg_one_pow_natAbs_eq_of_two_mul
        (a := ((p + (p - 1) * q : ℕ) : ℤ)) (b := ((p : ℤ) - 1) * (q : ℤ) + (p : ℤ)) 0
        (by push_cast [Nat.cast_sub (Nat.pos_of_ne_zero hp)]; ring)
    rw [hs2]
    abel

private theorem schoutenH_add_left {R : Type*} [CommRing R] {n : ℕ} (p : ℕ) (P₁ P₂ Q : PolyVec R n) :
    schoutenH p (P₁ + P₂) Q = schoutenH p P₁ Q + schoutenH p P₂ Q := by
  simp only [schoutenH_eq, dx_add, dxi_add, wedge_add_left, smul_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by abel

private theorem schoutenH_add_right {R : Type*} [CommRing R] {n : ℕ} (p : ℕ) (P Q₁ Q₂ : PolyVec R n) :
    schoutenH p P (Q₁ + Q₂) = schoutenH p P Q₁ + schoutenH p P Q₂ := by
  simp only [schoutenH_eq, dx_add, dxi_add, wedge_add_right, smul_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by abel

private theorem schoutenH_smul_left {R : Type*} [CommRing R] {n : ℕ} (p : ℕ) (r : R) (P Q : PolyVec R n) :
    schoutenH p (r • P) Q = r • schoutenH p P Q := by
  simp only [schoutenH_eq, dx_smul, dxi_smul, wedge_smul_left, smul_add, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => by rw [smul_comm]

private theorem schoutenH_smul_right {R : Type*} [CommRing R] {n : ℕ} (p : ℕ) (r : R) (P Q : PolyVec R n) :
    schoutenH p P (r • Q) = r • schoutenH p P Q := by
  simp only [schoutenH_eq, dx_smul, dxi_smul, wedge_smul_right, smul_add, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => by rw [smul_comm]

private theorem schoutenH_sum_left {R : Type*} [CommRing R] {n : ℕ} {α : Type*} (p : ℕ)
    (s : Finset α) (F : α → PolyVec R n) (Q : PolyVec R n) :
    schoutenH p (∑ a ∈ s, F a) Q = ∑ a ∈ s, schoutenH p (F a) Q := by
  induction s using Finset.cons_induction with
  | empty => simp [schoutenH_eq, dx_zero, dxi_zero, wedge_zero_left]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, schoutenH_add_left, ih]

private theorem schoutenH_sum_right {R : Type*} [CommRing R] {n : ℕ} {α : Type*} (p : ℕ)
    (P : PolyVec R n) (s : Finset α) (F : α → PolyVec R n) :
    schoutenH p P (∑ a ∈ s, F a) = ∑ a ∈ s, schoutenH p P (F a) := by
  induction s using Finset.cons_induction with
  | empty => simp [schoutenH_eq, dx_zero, dxi_zero, wedge_zero_right]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, schoutenH_add_right, ih]

private theorem dx_schoutenH {R : Type*} [CommRing R] {n : ℕ} (j : Fin n) (p : ℕ) (P Q : PolyVec R n) :
    dx j (schoutenH p P Q) = schoutenH p (dx j P) Q + schoutenH p P (dx j Q) := by
  simp only [schoutenH_eq, dx_sum, dx_add, dx_smul, dx_wedge, dx_comm, dx_dxi_comm, smul_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by abel

private theorem dxi_schoutenH {R : Type*} [CommRing R] {n : ℕ} (j : Fin n) {p : ℕ} (P Q : PolyVec R n)
    (hP : IsHomPV p P) :
    dxi j (schoutenH p P Q) =
      schoutenH (p - 1) (dxi j P) Q +
        ((-1 : R) ^ ((p : ℤ) - 1).natAbs) • schoutenH p P (dxi j Q) := by
  simp only [schoutenH_eq, dxi_sum, dxi_add, dxi_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dxi_wedge j (dx i P) (dxi i Q) (isHom_dx i hP),
    dxi_wedge j (dxi i P) (dx i Q) (isHom_dxi i hP),
    dx_dxi_comm i j P, dxi_dxi_anticomm j i Q, dxi_dxi_anticomm j i P, dx_dxi_comm i j Q,
    wedge_neg_right, wedge_neg_left, smul_add, smul_neg, smul_smul, smul_add, smul_smul]
  by_cases hp : p = 0
  · subst hp
    rw [dxi_eq_zero_of_hom_zero i hP, dxi_eq_zero_of_hom_zero j hP, dxi_zero]
    simp [wedge_zero_left]
  · have hs1 : (-1 : R) ^ p = -((-1 : R) ^ (p - 1)) := by
      have := pow_succ (-1 : R) (p - 1); rw [Nat.sub_add_cancel (by omega)] at this; rw [this]; ring
    have hs2 : (-1 : R) ^ ((p : ℤ) - 1).natAbs = (-1 : R) ^ (p - 1) := by
      congr 1; omega
    rw [hs2, hs1]; simp only [neg_smul, smul_neg, neg_neg, mul_neg, mul_comm ((-1 : R) ^ (p - 1)) _]
    abel

private theorem wedge_sub_left {R : Type*} [CommRing R] {n : ℕ} (P₁ P₂ Q : PolyVec R n) :
    wedge (P₁ - P₂) Q = wedge P₁ Q - wedge P₂ Q := by
  rw [sub_eq_add_neg, wedge_add_left, wedge_neg_left, ← sub_eq_add_neg]

private theorem wedge_sub_right {R : Type*} [CommRing R] {n : ℕ} (P Q₁ Q₂ : PolyVec R n) :
    wedge P (Q₁ - Q₂) = wedge P Q₁ - wedge P Q₂ := by
  rw [sub_eq_add_neg, wedge_add_right, wedge_neg_right, ← sub_eq_add_neg]

private theorem wedge_pvOne_left {R : Type*} [CommRing R] {n : ℕ} (P : PolyVec R n) :
    wedge (pvOne R n) P = P := by
  rw [pv_expand P]; simp only [pvOne, wedge_sum_right]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [wedge_mono, if_pos (Finset.disjoint_empty_left I), Finset.empty_union]
  funext K; simp [monoPV, koszul, invCount]

private theorem wedge_pvOne_right {R : Type*} [CommRing R] {n : ℕ} (P : PolyVec R n) :
    wedge P (pvOne R n) = P := by
  rw [pv_expand P]; simp only [pvOne, wedge_sum_left]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [wedge_mono, if_pos (Finset.disjoint_empty_right I), Finset.union_empty]
  funext K; simp [monoPV, koszul, invCount]

private theorem schoutenH_pvX {R : Type*} [CommRing R] {n : ℕ} (p : ℕ) (P : PolyVec R n) (a : Fin n) :
    schoutenH p P (pvX a) = ((-1 : R) ^ p) • dxi a P := by
  rw [schoutenH_eq, Finset.sum_eq_single a]
  · simp only [pvX, dx_mono, dxi_mono, MvPolynomial.pderiv_X_self, Finset.notMem_empty, ↓reduceIte,
      wedge_zero_right, zero_add]
    rw [show monoPV (1 : MvPolynomial (Fin n) R) ∅ = pvOne R n from rfl, wedge_pvOne_right]
  · intro i _ hia
    simp [pvX, dx_mono, dxi_mono, MvPolynomial.pderiv_X_of_ne (Ne.symm hia), wedge_zero_right,
      show monoPV (0 : MvPolynomial (Fin n) R) ∅ = 0 by funext K; simp [monoPV]]
  · intro h; exact absurd (Finset.mem_univ a) h

private theorem schoutenH_pvXi {R : Type*} [CommRing R] {n : ℕ} (p : ℕ) (P : PolyVec R n) (a : Fin n) :
    schoutenH p P (pvXi a) = dx a P := by
  rw [schoutenH_eq, Finset.sum_eq_single a]
  · have h0 : MvPolynomial.pderiv a (1 : MvPolynomial (Fin n) R) = 0 := Derivation.map_one_eq_zero _
    simp only [pvXi, dx_mono, dxi_mono, h0, if_pos (Finset.mem_singleton_self a), Finset.erase_singleton]
    rw [show monoPV (0 : MvPolynomial (Fin n) R) {a} = 0 by funext K; simp [monoPV],
      wedge_zero_right, smul_zero, add_zero]
    rw [show monoPV (leftSign (R := R) a ∅ • (1 : MvPolynomial (Fin n) R)) ∅ = pvOne R n by
      simp [leftSign, pvOne], wedge_pvOne_right]
  · intro i _ hia
    have h0 : MvPolynomial.pderiv i (1 : MvPolynomial (Fin n) R) = 0 := Derivation.map_one_eq_zero _
    simp only [pvXi, dx_mono, dxi_mono, h0, if_neg (by simp [hia] : i ∉ ({a} : Finset (Fin n))),
      wedge_zero_right, zero_add]
    rw [show monoPV (0 : MvPolynomial (Fin n) R) {a} = 0 by funext K; simp [monoPV],
      wedge_zero_right, smul_zero]
  · intro h; exact absurd (Finset.mem_univ a) h

private theorem isGradedDer_eq_on_gens {R : Type*} [CommRing R] {n : ℕ} {d : ℤ}
    {D₁ D₂ : PolyVec R n → PolyVec R n}
    (hadd₁ : ∀ P Q, D₁ (P + Q) = D₁ P + D₁ Q)
    (hadd₂ : ∀ P Q, D₂ (P + Q) = D₂ P + D₂ Q)
    (hsmul₁ : ∀ (r : R) P, D₁ (r • P) = r • D₁ P)
    (hsmul₂ : ∀ (r : R) P, D₂ (r • P) = r • D₂ P)
    (hw₁ : ∀ q P Q, IsHomPV q P → D₁ (wedge P Q) = wedge (D₁ P) Q + ((-1 : R) ^ (d * (q : ℤ)).natAbs) • wedge P (D₁ Q))
    (hw₂ : ∀ q P Q, IsHomPV q P → D₂ (wedge P Q) = wedge (D₂ P) Q + ((-1 : R) ^ (d * (q : ℤ)).natAbs) • wedge P (D₂ Q))
    (hX : ∀ a : Fin n, D₁ (pvX a) = D₂ (pvX a))
    (hXi : ∀ a : Fin n, D₁ (pvXi a) = D₂ (pvXi a)) :
    ∀ P : PolyVec R n, D₁ P = D₂ P := by
  have h1_zero : ∀ (D : PolyVec R n → PolyVec R n),
      (∀ q P Q, IsHomPV q P → D (wedge P Q) = wedge (D P) Q + ((-1 : R) ^ (d * (q : ℤ)).natAbs) • wedge P (D Q)) →
      D (pvOne R n) = 0 := by
    intro D hw
    have hhom1 : IsHomPV 0 (pvOne R n) := fun I hI => by
      dsimp [pvOne, monoPV]; rw [if_neg (fun h => hI (by subst h; simp))]
    have h := hw 0 (pvOne R n) (pvOne R n) hhom1
    rw [wedge_pvOne_left, wedge_pvOne_right, wedge_pvOne_left] at h
    have h0 : ((-1 : R) ^ (d * (0 : ℤ)).natAbs) = 1 := by simp
    change D (pvOne R n) = D (pvOne R n) + (-1 : R) ^ (d * (0 : ℤ)).natAbs • D (pvOne R n) at h
    rw [h0, one_smul] at h
    funext K
    have hK := congrArg (fun F => F K) h
    dsimp only [Pi.add_apply] at hK
    have := congrArg (fun x => x - D (pvOne R n) K) hK
    simpa [add_sub_cancel_left] using this.symm
  have hsum : ∀ (D : PolyVec R n → PolyVec R n),
      (∀ P Q, D (P + Q) = D P + D Q) →
      (∀ (r : R) P, D (r • P) = r • D P) →
      ∀ (s : Finset (Finset (Fin n))) (F : Finset (Fin n) → PolyVec R n),
      D (∑ I ∈ s, F I) = ∑ I ∈ s, D (F I) := by
    intro D ha hs s F
    induction s using Finset.cons_induction with
    | empty => simpa using hs 0 0
    | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, ha, ih]
  have hhom_mono : ∀ (q : ℕ) (f : MvPolynomial (Fin n) R) (I : Finset (Fin n)), I.card = q → IsHomPV q (monoPV f I) := by
    intro q f I hI K hK; dsimp [monoPV]; rw [if_neg (fun h : K = I => hK (h ▸ hI))]
  have hbase : ∀ f : MvPolynomial (Fin n) R, D₁ (monoPV f ∅) = D₂ (monoPV f ∅) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C r =>
      have heq : monoPV (MvPolynomial.C r) (∅ : Finset (Fin n)) = r • pvOne R n := by
        funext K; dsimp [monoPV, pvOne]; split_ifs <;> simp [Algebra.smul_def]
      rw [heq, hsmul₁, hsmul₂, h1_zero D₁ hw₁, h1_zero D₂ hw₂]
    | add f g hf hg =>
      have heq : monoPV (f + g) (∅ : Finset (Fin n)) = monoPV f ∅ + monoPV g ∅ := by
        funext K; dsimp [monoPV]; split_ifs <;> simp
      rw [heq, hadd₁, hadd₂, hf, hg]
    | mul_X f a ih =>
      have heq : monoPV (f * MvPolynomial.X a) (∅ : Finset (Fin n)) = wedge (monoPV f ∅) (pvX a) := by
        dsimp [pvX]; rw [wedge_mono, if_pos (Finset.disjoint_empty_left ∅), Finset.empty_union]
        simp [koszul, invCount]
      rw [heq, hw₁ 0 _ _ (hhom_mono 0 f ∅ rfl), hw₂ 0 _ _ (hhom_mono 0 f ∅ rfl), ih, hX a]
  have hodd : ∀ I : Finset (Fin n), D₁ (monoPV 1 I) = D₂ (monoPV 1 I) := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      rw [show monoPV (1 : MvPolynomial (Fin n) R) ∅ = pvOne R n from rfl, h1_zero D₁ hw₁, h1_zero D₂ hw₂]
    | @insert a s has ih =>
      have heq : monoPV (1 : MvPolynomial (Fin n) R) (insert a s) =
          koszul (R := R) {a} s • wedge (pvXi a) (monoPV 1 s) := by
        dsimp [pvXi]
        rw [wedge_mono, if_pos (Finset.disjoint_singleton_left.mpr has)]
        funext K; dsimp [monoPV, Pi.smul_apply]
        have hun : ({a} ∪ s : Finset (Fin n)) = insert a s := by ext x; simp
        by_cases hK : K = insert a s
        · rw [if_pos hK, if_pos hK, mul_one, smul_smul,
            show koszul (R := R) {a} s * koszul (R := R) {a} s = 1 from neg_one_pow_self_mul _, one_smul]
        · rw [if_neg hK, if_neg hK, smul_zero]
      rw [heq, hsmul₁, hsmul₂]
      change koszul (R := R) {a} s • D₁ (wedge (monoPV 1 {a}) (monoPV 1 s)) =
        koszul (R := R) {a} s • D₂ (wedge (monoPV 1 {a}) (monoPV 1 s))
      rw [hw₁ 1 _ _ (hhom_mono 1 1 {a} (by simp)), hw₂ 1 _ _ (hhom_mono 1 1 {a} (by simp))]
      change koszul (R := R) {a} s • (wedge (D₁ (pvXi a)) _ + _) =
        koszul (R := R) {a} s • (wedge (D₂ (pvXi a)) _ + _)
      rw [hXi a, ih]
  intro P
  rw [pv_expand P, hsum D₁ hadd₁ hsmul₁, hsum D₂ hadd₂ hsmul₂]
  refine Finset.sum_congr rfl fun I _ => ?_
  have heq : monoPV (P I) I = wedge (monoPV (P I) ∅) (monoPV 1 I) := by
    rw [wedge_mono, if_pos (Finset.disjoint_empty_left I), Finset.empty_union]
    simp [koszul, invCount, mul_one]
  rw [heq, hw₁ 0 _ _ (hhom_mono 0 (P I) ∅ rfl), hw₂ 0 _ _ (hhom_mono 0 (P I) ∅ rfl), hbase, hodd]

private theorem schoutenH_jacobi {R : Type*} [CommRing R] {n : ℕ} {p q r : ℕ} {P Q S : PolyVec R n}
    (hP : IsHomPV p P) (hQ : IsHomPV q Q) (_hS : IsHomPV r S) :
    schoutenH p P (schoutenH q Q S) =
      schoutenH (p + q - 1) (schoutenH p P Q) S +
        ((-1 : R) ^ (((p : ℤ) - 1) * ((q : ℤ) - 1)).natAbs) • schoutenH q Q (schoutenH p P S) := by
  let d₁ : ℤ := (p : ℤ) - 1
  let d₂ : ℤ := (q : ℤ) - 1
  let sgnPQ : R := (-1 : R) ^ (d₁ * d₂).natAbs
  let D₁ : PolyVec R n → PolyVec R n := fun X => schoutenH p P (schoutenH q Q X) - sgnPQ • schoutenH q Q (schoutenH p P X)
  let D₂ : PolyVec R n → PolyVec R n := fun X => schoutenH (p + q - 1) (schoutenH p P Q) X
  have hsub_eq : D₁ S = D₂ S := by
    refine isGradedDer_eq_on_gens (d := d₁ + d₂)
      (fun X Y => by dsimp [D₁]; simp only [schoutenH_add_right, smul_add]; abel)
      (fun X Y => schoutenH_add_right _ _ X Y)
      (fun c X => by dsimp [D₁]; simp only [schoutenH_smul_right, smul_comm c sgnPQ, smul_sub])
      (fun c X => schoutenH_smul_right _ c _ X)
      (fun t X Y hX => by
        dsimp [D₁]
        have hhomQX : IsHomPV (q + t - 1) (schoutenH q Q X) := isHom_schoutenH hQ hX
        have hhomPX : IsHomPV (p + t - 1) (schoutenH p P X) := isHom_schoutenH hP hX
        rw [schoutenH_leibniz hQ hX, schoutenH_add_right, schoutenH_smul_right,
          schoutenH_leibniz hP hhomQX, schoutenH_leibniz hP hX,
          schoutenH_leibniz hP hX, schoutenH_add_right, schoutenH_smul_right,
          schoutenH_leibniz hQ hhomPX, schoutenH_leibniz hQ hX]
        simp only [smul_add, smul_smul, wedge_sub_left, wedge_sub_right, wedge_smul_left, wedge_smul_right]
        have h_lead : (-1 : R) ^ (d₂ * (t : ℤ)).natAbs * (-1 : R) ^ (d₁ * (t : ℤ)).natAbs =
            (-1 : R) ^ ((d₁ + d₂) * (t : ℤ)).natAbs := by
          rw [neg_one_pow_natAbs_mul_eq]; exact neg_one_pow_natAbs_eq_of_two_mul 0 (by ring)
        have h_lead2 : (-1 : R) ^ (d₁ * (t : ℤ)).natAbs * (-1 : R) ^ (d₂ * (t : ℤ)).natAbs =
            (-1 : R) ^ ((d₁ + d₂) * (t : ℤ)).natAbs := by
          rw [mul_comm]; exact h_lead
        by_cases hqt : q + t = 0
        · have hq0 : q = 0 := by omega
          have ht0 : t = 0 := by omega
          subst hq0; subst ht0
          have hQX0 : schoutenH 0 Q X = 0 := by
            rw [schoutenH_eq]; refine Finset.sum_eq_zero fun i _ => ?_
            simp [dxi_eq_zero_of_hom_zero i hQ, dxi_eq_zero_of_hom_zero i hX, wedge_zero_left, wedge_zero_right]
          have hP_QX0 : schoutenH p P (schoutenH 0 Q X) = 0 := by
            rw [hQX0, schoutenH_eq]; simp [dx_zero, dxi_zero, wedge_zero_right]
          rw [hP_QX0, hQX0]
          simp only [d₁, d₂, Nat.cast_zero, mul_zero, Int.natAbs_zero, pow_zero, one_smul, wedge_zero_left, smul_zero, zero_add, add_zero]
          by_cases hp0 : p = 0
          · subst hp0
            have hPX0 : schoutenH 0 P X = 0 := by
              rw [schoutenH_eq]; refine Finset.sum_eq_zero fun i _ => ?_
              simp [dxi_eq_zero_of_hom_zero i hP, dxi_eq_zero_of_hom_zero i hX, wedge_zero_left, wedge_zero_right]
            simp [hPX0, schoutenH_eq, dx_zero, dxi_zero, wedge_zero_left, wedge_zero_right]
          · have h_cross2 : sgnPQ * (-1 : R) ^ ((0 - 1 : ℤ) * ((p - 1 : ℕ) : ℤ)).natAbs = 1 := by
              dsimp [sgnPQ, d₁, d₂]
              rw [neg_one_pow_natAbs_mul_eq]
              have h := neg_one_pow_natAbs_eq_of_two_mul (R := R) (1 - (p : ℤ))
                (a := ((p : ℤ) - 1) * ((0 : ℤ) - 1) + (0 - 1) * ((p - 1 : ℕ) : ℤ)) (b := 0) (by
                  push_cast [Nat.cast_sub (Nat.pos_of_ne_zero hp0)]; ring)
              simpa using h
            rw [h_cross2, mul_one, mul_one, one_smul, one_smul]
            abel
        · by_cases hpt : p + t = 0
          · have hp0 : p = 0 := by omega
            have ht0 : t = 0 := by omega
            subst hp0; subst ht0
            have hPX0 : schoutenH 0 P X = 0 := by
              rw [schoutenH_eq]; refine Finset.sum_eq_zero fun i _ => ?_
              simp [dxi_eq_zero_of_hom_zero i hP, dxi_eq_zero_of_hom_zero i hX, wedge_zero_left, wedge_zero_right]
            have hQ_PX0 : schoutenH q Q (schoutenH 0 P X) = 0 := by
              rw [hPX0, schoutenH_eq]; simp [dx_zero, dxi_zero, wedge_zero_right]
            rw [hQ_PX0, hPX0]
            simp only [d₁, d₂, Nat.cast_zero, mul_zero, Int.natAbs_zero, pow_zero, one_smul, wedge_zero_left, smul_zero, add_zero, zero_add]
            have h_cross1 : (-1 : R) ^ ((0 - 1 : ℤ) * ((q - 1 : ℕ) : ℤ)).natAbs = sgnPQ := by
              dsimp [sgnPQ, d₁, d₂]
              exact neg_one_pow_natAbs_eq_of_two_mul 0 (by
                push_cast [Nat.cast_sub (by omega : 1 ≤ q)]; ring)
            rw [h_cross1, mul_one, mul_one, one_smul]
            abel
          · have h_cross1 : (-1 : R) ^ (d₁ * ((q + t - 1 : ℕ) : ℤ)).natAbs =
                sgnPQ * (-1 : R) ^ (d₁ * (t : ℤ)).natAbs := by
              dsimp [sgnPQ, d₁, d₂]; rw [neg_one_pow_natAbs_mul_eq]
              exact neg_one_pow_natAbs_eq_of_two_mul 0 (by
                push_cast [Nat.cast_sub (Nat.pos_of_ne_zero hqt)]; ring)
            have h_cross2 : sgnPQ * (-1 : R) ^ (d₂ * ((p + t - 1 : ℕ) : ℤ)).natAbs =
                (-1 : R) ^ (d₂ * (t : ℤ)).natAbs := by
              dsimp [sgnPQ, d₁, d₂]; rw [neg_one_pow_natAbs_mul_eq]
              exact neg_one_pow_natAbs_eq_of_two_mul (((p : ℤ) - 1) * ((q : ℤ) - 1)) (by
                push_cast [Nat.cast_sub (Nat.pos_of_ne_zero hpt)]; ring)
            rw [h_cross1, h_cross2, h_lead, h_lead2]
            change wedge (schoutenH p P (schoutenH q Q X)) Y +
                (sgnPQ * (-1 : R) ^ (d₁ * (t : ℤ)).natAbs) • wedge (schoutenH q Q X) (schoutenH p P Y) +
                ((-1 : R) ^ (d₂ * (t : ℤ)).natAbs • wedge (schoutenH p P X) (schoutenH q Q Y) +
                  (-1 : R) ^ ((d₁ + d₂) * (t : ℤ)).natAbs • wedge X (schoutenH p P (schoutenH q Q Y))) -
              (sgnPQ • wedge (schoutenH q Q (schoutenH p P X)) Y +
                  (-1 : R) ^ (d₂ * (t : ℤ)).natAbs • wedge (schoutenH p P X) (schoutenH q Q Y) +
                ((sgnPQ * (-1 : R) ^ (d₁ * (t : ℤ)).natAbs) • wedge (schoutenH q Q X) (schoutenH p P Y) +
                  (sgnPQ * (-1 : R) ^ ((d₁ + d₂) * (t : ℤ)).natAbs) • wedge X (schoutenH q Q (schoutenH p P Y)))) =
              wedge (schoutenH p P (schoutenH q Q X)) Y - sgnPQ • wedge (schoutenH q Q (schoutenH p P X)) Y +
                (-1 : R) ^ ((d₁ + d₂) * (t : ℤ)).natAbs •
                  (wedge X (schoutenH p P (schoutenH q Q Y)) - sgnPQ • wedge X (schoutenH q Q (schoutenH p P Y)))
            rw [smul_sub, smul_smul, mul_comm ((-1 : R) ^ ((d₁ + d₂) * (t : ℤ)).natAbs) sgnPQ]; abel)
      (fun t X Y hX => by
        change schoutenH (p + q - 1) (schoutenH p P Q) (wedge X Y) =
          wedge (schoutenH (p + q - 1) (schoutenH p P Q) X) Y +
          (-1 : R) ^ ((d₁ + d₂) * (t : ℤ)).natAbs • wedge X (schoutenH (p + q - 1) (schoutenH p P Q) Y)
        rw [schoutenH_leibniz (isHom_schoutenH hP hQ) hX]
        by_cases hpq : p + q = 0
        · have hp0 : p = 0 := by omega
          have hq0 : q = 0 := by omega
          subst hp0; subst hq0
          have hz : schoutenH 0 P Q = 0 := by
            rw [schoutenH_eq]; refine Finset.sum_eq_zero fun i _ => ?_
            simp [dxi_eq_zero_of_hom_zero i hP, dxi_eq_zero_of_hom_zero i hQ, wedge_zero_left, wedge_zero_right]
          simp [hz, schoutenH_eq, dx_zero, dxi_zero, wedge_zero_left, wedge_zero_right]
        · congr 2
          exact neg_one_pow_natAbs_eq_of_two_mul 0 (by
            dsimp [d₁, d₂]; push_cast [Nat.cast_sub (Nat.pos_of_ne_zero hpq)]; ring))
      (fun a => by
        dsimp [D₁, D₂]
        rw [schoutenH_pvX, schoutenH_pvX, schoutenH_pvX, schoutenH_smul_right, schoutenH_smul_right,
          dxi_schoutenH a P Q hP, smul_add, smul_smul]
        by_cases hp : p = 0
        · subst hp
          rw [dxi_eq_zero_of_hom_zero a hP]
          have hz : schoutenH (0 - 1) 0 Q = 0 := by
            rw [schoutenH_eq]; simp [dx_zero, dxi_zero, wedge_zero_left]
          have hz2 : schoutenH q Q 0 = 0 := by
            rw [schoutenH_eq]; simp [dx_zero, dxi_zero, wedge_zero_right]
          rw [hz, hz2, smul_zero, smul_zero, sub_zero, zero_add]
          by_cases hq : q = 0
          · subst hq; rw [dxi_eq_zero_of_hom_zero a hQ]
            simp [schoutenH_eq, dx_zero, dxi_zero, wedge_zero_right]
          · rw [smul_smul]; congr 1
            simp only [zero_add, show (((0 : ℕ) : ℤ) - 1).natAbs = 1 by decide, pow_one, mul_neg, mul_one]
            have hs := pow_succ (-1 : R) (q - 1); rw [Nat.sub_add_cancel (by omega)] at hs; rw [hs]; ring
        · rw [schoutenH_skew (isHom_dxi a hP) hQ, smul_smul, smul_smul]
          have h1 : (-1 : R) ^ (p + q - 1) * (-1 : R) ^ ((p : ℤ) - 1).natAbs = (-1 : R) ^ q := by
            rw [show (-1 : R) ^ (p + q - 1) = (-1 : R) ^ ((p + q - 1 : ℕ) : ℤ).natAbs from rfl,
              show (-1 : R) ^ q = (-1 : R) ^ (q : ℤ).natAbs from rfl,
              neg_one_pow_natAbs_mul_eq]
            exact neg_one_pow_natAbs_eq_of_two_mul ((p : ℤ) - 1) (by
              push_cast [Nat.cast_sub (by omega : 1 ≤ p + q)]; ring)
          have h2 : sgnPQ * (-1 : R) ^ p * (-((-1 : R) ^ (((q : ℤ) - 1) * (((p - 1 : ℕ) : ℤ) - 1)).natAbs)) =
              -((-1 : R) ^ (p + q - 1)) := by
            dsimp [sgnPQ, d₁, d₂]
            rw [mul_neg,
              show (-1 : R) ^ (((p : ℤ) - 1) * ((q : ℤ) - 1)).natAbs * (-1 : R) ^ p =
                (-1 : R) ^ (((p : ℤ) - 1) * ((q : ℤ) - 1)).natAbs * (-1 : R) ^ (p : ℤ).natAbs from rfl,
              neg_one_pow_natAbs_mul_eq, neg_one_pow_natAbs_mul_eq,
              show (-1 : R) ^ (p + q - 1) = (-1 : R) ^ ((p + q - 1 : ℕ) : ℤ).natAbs from rfl]; congr 1
            exact neg_one_pow_natAbs_eq_of_two_mul (((p : ℤ) - 2) * ((q : ℤ) - 1)) (by
              push_cast [Nat.cast_sub (Nat.pos_of_ne_zero hp), Nat.cast_sub (by omega : 1 ≤ p + q)]; ring)
          rw [mul_comm (((p - 1 : ℕ) : ℤ) - 1) ((q : ℤ) - 1)]
          rw [h1, h2, neg_smul, sub_neg_eq_add, add_comm])
      (fun a => by
        dsimp [D₁, D₂]
        rw [schoutenH_pvXi, schoutenH_pvXi, schoutenH_pvXi, dx_schoutenH a p P Q,
          schoutenH_skew (isHom_dx a hP) hQ, smul_smul]
        have hs : sgnPQ * (-((-1 : R) ^ (((p : ℤ) - 1) * ((q : ℤ) - 1)).natAbs)) = -1 := by
          dsimp [sgnPQ, d₁, d₂]; rw [mul_neg, ← pow_add]; congr 1
          rw [← two_mul, pow_mul]; norm_num
        rw [hs, neg_one_smul, sub_neg_eq_add, add_comm])
      S
  dsimp [D₁, D₂] at hsub_eq
  rw [← hsub_eq]; abel

theorem OMA.solution : type_of% @OMA.S_mo_194023.main := by
  intro R _ n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P Q S
    refine ⟨wedge_assoc P Q S, ?_, ?_⟩
    · rw [pv_expand P]; simp only [pvOne, wedge_sum_right]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [wedge_mono, if_pos (Finset.disjoint_empty_left I), Finset.empty_union]
      funext K; simp [monoPV, koszul, invCount]
    · rw [pv_expand P]; simp only [pvOne, wedge_sum_left]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [wedge_mono, if_pos (Finset.disjoint_empty_right I), Finset.union_empty]
      funext K; simp [monoPV, koszul, invCount]
  · intro p q P Q hP hQ
    exact wedge_comm hP hQ
  · intro p q P Q hP hQ
    exact ⟨isHom_schoutenH hP hQ, fun _ => schoutenH_skew hP hQ⟩
  · intro p q r P Q S hP hQ hS
    exact ⟨schoutenH_leibniz hP hQ, schoutenH_jacobi hP hQ hS⟩
  · intro i j
    rw [schoutenH_eq]
    rw [Finset.sum_eq_single i]
    · simp only [pvX, pvXi, pvOne, dx_mono, dxi_mono, MvPolynomial.pderiv_X_self,
        Finset.notMem_empty, ↓reduceIte, wedge_zero_left, smul_zero, add_zero]
      by_cases hij : i = j
      · subst hij
        rw [if_pos (Finset.mem_singleton_self i), Finset.erase_singleton, wedge_mono,
          if_pos (Finset.disjoint_empty_left ∅), Finset.empty_union]
        simp [koszul, invCount, leftSign, mul_one, monoPV]
      · rw [if_neg hij, if_neg (by simp [hij]), wedge_zero_right]
    · intro k _ hki
      simp only [pvX, pvXi, dx_mono, dxi_mono, MvPolynomial.pderiv_X_of_ne (Ne.symm hki),
        Finset.notMem_empty, ↓reduceIte, wedge_zero_left, smul_zero, add_zero]
      funext K; dsimp only [wedge, monoPV]; refine Finset.sum_eq_zero fun I _ => by simp
    · intro h; exact absurd (Finset.mem_univ i) h
  · intro f g h
    refine ⟨?_, ?_, ?_⟩
    · simp only [evenPoisson, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    · simp only [evenPoisson, Derivation.leibniz, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    · have hleib : ∀ f g h : MvPolynomial (Fin n ⊕ Fin n) R,
          evenPoisson f (g * h) = evenPoisson f g * h + g * evenPoisson f h := by
        intro f g h
        simp only [evenPoisson, Derivation.leibniz, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hadd : ∀ f g h : MvPolynomial (Fin n ⊕ Fin n) R,
          evenPoisson f (g + h) = evenPoisson f g + evenPoisson f h := by
        intro f g h
        simp only [evenPoisson, map_add, mul_add, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hC : ∀ (f : MvPolynomial (Fin n ⊕ Fin n) R) (r : R),
          evenPoisson f (MvPolynomial.C r) = 0 := by
        intro f r; simp [evenPoisson]
      have hp_even : ∀ (f : MvPolynomial (Fin n ⊕ Fin n) R) (a : Fin n ⊕ Fin n),
          evenPoisson f (MvPolynomial.X a) =
            match a with
            | Sum.inl i => -MvPolynomial.pderiv (Sum.inr i) f
            | Sum.inr i => MvPolynomial.pderiv (Sum.inl i) f := by
        intro f a; cases a with
        | inl i =>
          simp only [evenPoisson]
          rw [Finset.sum_eq_single i]
          · simp [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne]
          · intro k _ hki; simp [MvPolynomial.pderiv_X_of_ne, hki, Ne.symm hki]
          · intro hk; exact absurd (Finset.mem_univ i) hk
        | inr i =>
          simp only [evenPoisson]
          rw [Finset.sum_eq_single i]
          · simp [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne]
          · intro k _ hki; simp [MvPolynomial.pderiv_X_of_ne, hki, Ne.symm hki]
          · intro hk; exact absurd (Finset.mem_univ i) hk
      have hder_eq : ∀ (f g h : MvPolynomial (Fin n ⊕ Fin n) R),
          evenPoisson f (evenPoisson g h) - evenPoisson g (evenPoisson f h) =
            evenPoisson (evenPoisson f g) h := by
        intro f g h
        induction h using MvPolynomial.induction_on with
        | C r => simp [hC, evenPoisson]
        | add a b ha hb =>
          simp only [hadd]
          rw [← ha, ← hb]; ring
        | mul_X a x ih =>
          rw [hleib g a (MvPolynomial.X x), hadd f, hleib f, hleib f, hleib f a (MvPolynomial.X x), hadd g, hleib g, hleib g, hleib]
          have hx : evenPoisson f (evenPoisson g (MvPolynomial.X x)) - evenPoisson g (evenPoisson f (MvPolynomial.X x)) =
              evenPoisson (evenPoisson f g) (MvPolynomial.X x) := by
            cases x with
            | inl i =>
              rw [hp_even g, hp_even f, hp_even (evenPoisson f g)]
              simp only [evenPoisson, map_neg, map_sum, map_sub, Derivation.leibniz]
              rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [mv_pderiv_comm (Sum.inr i)]
              ring
            | inr i =>
              rw [hp_even g, hp_even f, hp_even (evenPoisson f g)]
              simp only [evenPoisson, map_sum, map_sub, Derivation.leibniz]
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [mv_pderiv_comm (Sum.inl i)]
              ring
          calc _ = (evenPoisson f (evenPoisson g a) - evenPoisson g (evenPoisson f a)) * MvPolynomial.X x +
                   a * (evenPoisson f (evenPoisson g (MvPolynomial.X x)) - evenPoisson g (evenPoisson f (MvPolynomial.X x))) := by ring
            _ = _ := by rw [ih, hx]
      exact eq_add_of_sub_eq (hder_eq f g h)
  · intro i j
    simp only [evenPoisson]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne]
      · simp [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne, hij, Ne.symm hij]
    · intro k _ hki
      simp [MvPolynomial.pderiv_X_of_ne, hki, Ne.symm hki]
    · intro h; exact absurd (Finset.mem_univ i) h
