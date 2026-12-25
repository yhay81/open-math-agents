import OMAStatements.S_mo_408537
import Mathlib

open OMA.S_mo_408537

private lemma barFace_single_lt {G M : Type} [Monoid G] [AddCommGroup M] [DistribMulAction G M]
    (n : ℕ) (i : Fin (n + 2)) (hi : i.val < n + 1) (g : Fin (n + 2) → G) (m : M) :
    barFace n i (Finsupp.single g m) = Finsupp.single (mulAdj ⟨i.val, hi⟩ g) m := by
  simp [barFace, hi]

private lemma barFace_single_last {G M : Type} [Monoid G] [AddCommGroup M] [DistribMulAction G M]
    (n : ℕ) (g : Fin (n + 2) → G) (m : M) :
    barFace n (Fin.last (n + 1)) (Finsupp.single g m) =
      Finsupp.single (fun k => g k.castSucc) (g (Fin.last (n + 1)) • m) := by
  simp [barFace]

private lemma mulAdj_zero_cons {G : Type} [Monoid G] {n : ℕ} (g : Fin (n + 1) → G) :
    mulAdj (0 : Fin (n + 1)) (Fin.cons (1 : G) g) = g := by
  funext k
  refine Fin.cases ?_ ?_ k
  · simp [mulAdj]
  · intro j
    simp [mulAdj]

private lemma mulAdj_succ_cons {G : Type} [Monoid G] {n : ℕ} (j : Fin (n + 1))
    (g : Fin (n + 2) → G) :
    mulAdj j.succ (Fin.cons (1 : G) g) = Fin.cons (1 : G) (mulAdj j g) := by
  funext k
  refine Fin.cases ?_ ?_ k
  · simp [mulAdj]
  · intro r
    simp only [mulAdj, Fin.val_succ, Fin.cons_succ]
    have hlt : r.val + 1 < j.val + 1 ↔ r.val < j.val := by omega
    have heq : r.val + 1 = j.val + 1 ↔ r.val = j.val := by omega
    simp only [hlt, heq]
    split_ifs <;> rfl

private lemma mulAdj_update_zero {G : Type} [Monoid G] {n : ℕ} (i : Fin (n + 1))
    (h : G) (g : Fin (n + 2) → G) :
    mulAdj i (Function.update g 0 (h * g 0)) =
      Function.update (mulAdj i g) 0 (h * (mulAdj i g) 0) := by
  funext k
  refine Fin.cases ?_ ?_ k
  · simp only [Function.update_self]
    by_cases hi : i.val = 0
    · have hi' : i = 0 := Fin.ext hi
      subst hi'
      simp [mulAdj, mul_assoc]
    · have hpos : 0 < i.val := Nat.pos_of_ne_zero hi
      simp [mulAdj, hpos]
  · intro r
    have hrne : r.succ ≠ 0 := Fin.succ_ne_zero r
    have hrcne : r.succ.castSucc ≠ 0 := by
      intro hc; exact Fin.succ_ne_zero r (by ext; simpa using congrArg Fin.val hc)
    have hrsne : r.succ.succ ≠ 0 := Fin.succ_ne_zero _
    simp only [Function.update_of_ne hrne, mulAdj, Function.update_of_ne hrcne,
      Function.update_of_ne hrsne]

private lemma barFace_extra_succ {G M : Type} [Monoid G] [AddCommGroup M] [DistribMulAction G M]
    (n : ℕ) (j : Fin (n + 2)) (g : Fin (n + 2) → G) (m : M) :
    barFace (n + 1) j.succ (Finsupp.single (Fin.cons (1 : G) g) m) =
      barExtra n (barFace n j (Finsupp.single g m)) := by
  by_cases hj : j.val < n + 1
  · have hjs : j.succ.val < n + 2 := by simp; omega
    rw [barFace_single_lt (n + 1) j.succ hjs, barFace_single_lt n j hj]
    simp only [barExtra, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    congr 1
    exact mulAdj_succ_cons ⟨j.val, hj⟩ g
  · have hj_eq : j = Fin.last (n + 1) := by ext; simp [Fin.last]; omega
    subst hj_eq
    have hjs_eq : (Fin.last (n + 1)).succ = Fin.last (n + 2) := Fin.succ_last _
    rw [hjs_eq, barFace_single_last (n + 1), barFace_single_last n]
    simp only [barExtra, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    congr 1
    · funext k
      refine Fin.cases ?_ ?_ k
      · simp
      · intro r; simp

private lemma barFace_barAct {G M : Type} [Monoid G] [AddCommGroup M] [DistribMulAction G M]
    (n : ℕ) (i : Fin (n + 2)) (h : G) (x : barObj G M (n + 1)) :
    barFace n i (barAct h x) = barAct h (barFace n i x) := by
  refine Finsupp.induction_linear x ?_ ?_ ?_
  · simp
  · intro a b ha hb; simp [ha, hb]
  · intro g m
    simp only [barAct, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    by_cases hi : i.val < n + 1
    · rw [barFace_single_lt n i hi, barFace_single_lt n i hi]
      simp only [Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      congr 1
      exact mulAdj_update_zero ⟨i.val, hi⟩ h g
    · have hi_eq : i = Fin.last (n + 1) := by ext; simp [Fin.last]; omega
      subst hi_eq
      rw [barFace_single_last n, barFace_single_last n]
      simp only [Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have hlast_ne : Fin.last (n + 1) ≠ (0 : Fin (n + 2)) := by
        intro hc; have := congrArg Fin.val hc; simp at this
      rw [Function.update_of_ne hlast_ne]
      congr 1
      funext k
      refine Fin.cases ?_ ?_ k
      · simp
      · intro r
        simp [Fin.succ_ne_zero r]

private lemma barDiff_zero_apply {G M : Type} [Monoid G] [AddCommGroup M] [DistribMulAction G M]
    (x : barObj G M 1) : barDiff 0 x = barFace 0 0 x - barFace 0 1 x := by
  rw [barDiff, AddMonoidHom.finsetSum_apply]
  change ∑ i : Fin 2, ((-1 : ℤ) ^ i.val • barFace 0 i) x = _
  rw [Fin.sum_univ_two]
  simp [sub_eq_add_neg]

theorem OMA.solution : type_of% @OMA.S_mo_408537.main := by
  intro G M _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    simp [barAug, barSec]
  · intro x
    refine Finsupp.induction_linear x (by simp) (fun a b ha hb => by simp [ha, hb]) ?_
    intro g m
    rw [barDiff_zero_apply, barFace_single_lt 0 0 (by decide),
      show (1 : Fin 2) = Fin.last 1 by rfl, barFace_single_last 0, map_sub]
    simp [barAug, mulAdj, mul_smul]
  · intro x
    refine Finsupp.induction_linear x (by simp)
      (fun a b ha hb => by
        rw [map_add, map_add, map_add, map_add,
          show (barDiff 0 (barExtra 0 a) + barDiff 0 (barExtra 0 b)) +
            (barSec (barAug a) + barSec (barAug b)) =
            (barDiff 0 (barExtra 0 a) + barSec (barAug a)) +
            (barDiff 0 (barExtra 0 b) + barSec (barAug b)) by abel, ha, hb]) ?_
    intro g m
    simp only [barExtra, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [barDiff_zero_apply, barFace_single_lt 0 0 (by decide),
      show (1 : Fin 2) = Fin.last 1 by rfl, barFace_single_last 0]
    have h0 : mulAdj (⟨(0 : Fin 2).val, by decide⟩ : Fin 1) (Fin.cons (α := fun _ => G) (1 : G) g) = g :=
      mulAdj_zero_cons g
    have h1 : (fun k : Fin 1 => (Fin.cons (α := fun _ => G) (1 : G) g) k.castSucc) =
        (fun _ : Fin 1 => (1 : G)) :=
      funext fun k => by have hk : k = 0 := Fin.eq_zero k; subst hk; rfl
    have h2 : (Fin.cons (α := fun _ => G) (1 : G) g) (Fin.last (0 + 1)) = g 0 := rfl
    rw [h0, h1, h2]
    simp only [barAug, barSec, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    abel
  · intro n x
    refine Finsupp.induction_linear x (by simp)
      (fun a b ha hb => by
        rw [map_add, map_add, map_add, map_add,
          show (barDiff (n + 1) (barExtra (n + 1) a) + barDiff (n + 1) (barExtra (n + 1) b)) +
            (barExtra n (barDiff n a) + barExtra n (barDiff n b)) =
            (barDiff (n + 1) (barExtra (n + 1) a) + barExtra n (barDiff n a)) +
            (barDiff (n + 1) (barExtra (n + 1) b) + barExtra n (barDiff n b)) by abel, ha, hb]) ?_
    intro g m
    rw [show barExtra (n + 1) (Finsupp.single g m) = Finsupp.single (Fin.cons (1 : G) g) m by
      simp [barExtra]]
    simp only [barDiff, AddMonoidHom.finsetSum_apply, AddMonoidHom.zsmul_apply, map_sum, map_zsmul]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_zsmul]
    rw [barFace_single_lt (n + 1) 0 (by simp)]
    have hz : mulAdj (⟨(0 : Fin (n + 1 + 2)).val, by simp⟩ : Fin (n + 2)) (Fin.cons (1 : G) g) = g :=
      mulAdj_zero_cons g
    rw [hz]
    have htail : ∑ j : Fin (n + 2),
        -((-1 : ℤ) ^ j.val • barFace (n + 1) j.succ (Finsupp.single (Fin.cons (1 : G) g) m)) =
        -(∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val •
          barExtra n (barFace n j (Finsupp.single g m))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 2
      exact barFace_extra_succ n j g m
    rw [htail]
    abel
  · intro h x
    refine Finsupp.induction_linear x (by simp) (fun a b ha hb => by simp [ha, hb, smul_add]) ?_
    intro g m
    simp [barAug, barAct, mul_smul]
  · intro n h x
    simp only [barDiff, AddMonoidHom.finsetSum_apply, AddMonoidHom.zsmul_apply,
      map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact barFace_barAct n i h x
