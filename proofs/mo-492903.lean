import OMAStatements.S_mo_492903
import Mathlib

namespace OMA.S_mo_492903.Proof

open ONote Ordinal

private def sgVal : ONote → ℕ → ℕ
  | 0, _ => 0
  | oadd a m b, n => (n + 1) ^ sgVal a n * m + sgVal b n

private lemma slowGrowing_def {o : ONote} {x} (e : fundamentalSequence o = x) :
    slowGrowing o =
      match (motive := (x : Option ONote ⊕ (ℕ → ONote)) → FundamentalSequenceProp o x → ℕ → ℕ)
        x, e ▸ fundamentalSequence_has_prop o with
      | Sum.inl none, _ => fun _ => 0
      | Sum.inl (some a), h =>
        have : a < o := by rw [lt_def, h.1]; apply Order.lt_succ
        fun i => slowGrowing a i + 1
      | Sum.inr f, h => fun i =>
        have : f i < o := (h.2.1 i).2.1
        slowGrowing (f i) i := by
  subst x
  rw [slowGrowing]
  rfl

private lemma slowGrowing_zero' (o : ONote) (h : fundamentalSequence o = Sum.inl none) :
    slowGrowing o = fun _ => 0 := by rw [slowGrowing_def h]

private lemma slowGrowing_succ' (o : ONote) {a} (h : fundamentalSequence o = Sum.inl (some a)) :
    slowGrowing o = fun i => slowGrowing a i + 1 := by rw [slowGrowing_def h]

private lemma slowGrowing_limit' (o : ONote) {f} (h : fundamentalSequence o = Sum.inr f) :
    slowGrowing o = fun i => slowGrowing (f i) i := by rw [slowGrowing_def h]

private lemma add_lt_omega0_opow_add {u v : Ordinal.{0}} (hu : u < ω ^ u) (hv : v < ω ^ v) :
    u + v < ω ^ (u + v) := by
  by_cases hv0 : v = 0
  · simpa [hv0] using hu
  · have hv1 : 1 ≤ v := Order.one_le_iff_ne_zero.2 hv0
    have h2 : (2 : Ordinal.{0}) ≤ ω ^ v := by
      calc (2 : Ordinal.{0}) ≤ ω := le_of_lt (Ordinal.natCast_lt_omega0 2)
        _ = ω ^ (1 : Ordinal.{0}) := (Ordinal.opow_one ω).symm
        _ ≤ ω ^ v := Ordinal.opow_le_opow_right Ordinal.omega0_pos hv1
    rcases lt_or_ge u v with hlt | hge
    · calc u + v < ω ^ v := Ordinal.isPrincipal_add_omega0_opow v (hlt.trans hv) hv
        _ = 1 * ω ^ v := (one_mul _).symm
        _ ≤ ω ^ u * ω ^ v := mul_le_mul_left (by simpa using Ordinal.opow_le_opow_right Ordinal.omega0_pos (bot_le : 0 ≤ u)) _
        _ = ω ^ (u + v) := (Ordinal.opow_add _ _ _).symm
    · have hle : ω ^ v ≤ ω ^ u := Ordinal.opow_le_opow_right Ordinal.omega0_pos hge
      calc u + v < u + ω ^ v := (add_lt_add_iff_left u).2 hv
        _ ≤ ω ^ u + ω ^ v := add_le_add_left hu.le _
        _ ≤ ω ^ u + ω ^ u := add_le_add_right hle _
        _ = ω ^ u * 2 := by rw [show (2 : Ordinal.{0}) = 1 + 1 by norm_num, mul_add, mul_one]
        _ ≤ ω ^ u * ω ^ v := mul_le_mul_right h2 _
        _ = ω ^ (u + v) := (Ordinal.opow_add _ _ _).symm

private lemma repr_lt_omega0_opow : ∀ o : ONote, o.repr < ω ^ o.repr
  | 0 => by simp
  | oadd a m b => by
    have ha := repr_lt_omega0_opow a
    have hb := repr_lt_omega0_opow b
    have hterm : ω ^ a.repr * (m : Ordinal.{0}) < ω ^ (ω ^ a.repr * (m : Ordinal.{0})) := by
      have hm1 : 1 ≤ (m : ℕ) := m.pos
      by_cases ha0 : a.repr = 0
      · rw [ha0, Ordinal.opow_zero, one_mul]
        calc (m : Ordinal.{0}) < ω := Ordinal.natCast_lt_omega0 _
          _ = ω ^ (1 : Ordinal.{0}) := (Ordinal.opow_one ω).symm
          _ ≤ ω ^ (m : Ordinal.{0}) := Ordinal.opow_le_opow_right Ordinal.omega0_pos (by exact_mod_cast hm1)
      · have ha_succ : a.repr + 1 ≤ ω ^ a.repr := by
          rw [← Order.succ_eq_add_one]
          exact Order.succ_le_of_lt ha
        have hstep1 : ω ^ a.repr * (m : Ordinal.{0}) < ω ^ (a.repr + 1) := by
          rw [Ordinal.opow_add, Ordinal.opow_one]
          exact mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 _) (Ordinal.opow_pos _ Ordinal.omega0_pos)
        calc ω ^ a.repr * (m : Ordinal.{0})
            < ω ^ (a.repr + 1) := hstep1
          _ ≤ ω ^ (ω ^ a.repr) := Ordinal.opow_le_opow_right Ordinal.omega0_pos ha_succ
          _ ≤ ω ^ (ω ^ a.repr * (m : Ordinal.{0})) :=
              Ordinal.opow_le_opow_right Ordinal.omega0_pos (by
                calc ω ^ a.repr = ω ^ a.repr * 1 := (mul_one _).symm
                  _ ≤ ω ^ a.repr * (m : Ordinal.{0}) := mul_le_mul_right (by exact_mod_cast hm1) _)
    simp only [ONote.repr]
    exact add_lt_omega0_opow_add hterm hb

private lemma slowGrowing_eq_sgVal (o : ONote) : o.NF → ∀ n, slowGrowing o n = sgVal o n := by
  induction o using (InvImage.wf ONote.repr Ordinal.lt_wf).induction with
  | h o ih =>
    intro ho n
    cases o with
    | zero =>
      simp [sgVal, slowGrowing_zero' 0 rfl]
    | oadd a m b =>
      have ha_nf : a.NF := ho.fst
      have hb_nf : b.NF := ho.snd
      have hpa : FundamentalSequenceProp a (fundamentalSequence a) := fundamentalSequence_has_prop a
      have hpb : FundamentalSequenceProp b (fundamentalSequence b) := fundamentalSequence_has_prop b
      have hb_lt' : b < oadd a m b := by
        rw [lt_def]
        exact ho.snd'.repr_lt.trans_le (omega0_le_oadd a m b)
      have ha_lt' : a < oadd a m b := by
        rw [lt_def]
        exact (repr_lt_omega0_opow a).trans_le (omega0_le_oadd a m b)
      cases eb : fundamentalSequence b with
      | inr fb =>
        rw [eb] at hpb
        have hfs : fundamentalSequence (oadd a m b) = Sum.inr (fun i => oadd a m (fb i)) := by
          simp [fundamentalSequence, eb]
        have hstep_nf : (oadd a m (fb n)).NF := by
          have h := fundamentalSequence_has_prop (oadd a m b)
          rw [hfs] at h; exact (h.2.1 n).2.2 ho
        have hstep_lt : oadd a m (fb n) < oadd a m b := oadd_lt_oadd_3 (hpb.2.1 n).2.1
        have h1 : slowGrowing (oadd a m (fb n)) n = sgVal (oadd a m (fb n)) n := ih _ hstep_lt hstep_nf n
        have h2 : slowGrowing b n = sgVal b n := ih _ hb_lt' hb_nf n
        have h3 : slowGrowing b n = slowGrowing (fb n) n := congrFun (slowGrowing_limit' b eb) n
        have hfb_eq : sgVal (fb n) n = sgVal b n := by
          rw [← ih _ (lt_trans (hpb.2.1 n).2.1 hb_lt') ((hpb.2.1 n).2.2 hb_nf) n, ← h3, h2]
        rw [slowGrowing_limit' _ hfs]
        simpa [sgVal, hfb_eq] using h1
      | inl ob =>
        cases ob with
        | some b' =>
          rw [eb] at hpb
          have hb'_lt : b' < b := by rw [lt_def, hpb.1]; apply Order.lt_succ
          have hstep_lt : oadd a m b' < oadd a m b := oadd_lt_oadd_3 hb'_lt
          have hfs : fundamentalSequence (oadd a m b) = Sum.inl (some (oadd a m b')) := by
            simp [fundamentalSequence, eb]
          have hstep_nf : (oadd a m b').NF := by
            have h := fundamentalSequence_has_prop (oadd a m b)
            rw [hfs] at h; exact h.2 ho
          have h1 : slowGrowing (oadd a m b') n = sgVal (oadd a m b') n := ih _ hstep_lt hstep_nf n
          have h2 : slowGrowing b n = sgVal b n := ih _ hb_lt' hb_nf n
          have h3 : slowGrowing b n = slowGrowing b' n + 1 := congrFun (slowGrowing_succ' b eb) n
          have hb'_eq : sgVal b' n + 1 = sgVal b n := by
            rw [← ih _ (lt_trans hb'_lt hb_lt') (hpb.2 hb_nf) n, ← h3, h2]
          rw [slowGrowing_succ' _ hfs]
          simp [sgVal, h1, ← hb'_eq, add_assoc]
        | none =>
          rw [eb] at hpb
          subst hpb
          cases ea : fundamentalSequence a with
          | inl oa =>
            cases oa with
            | none =>
              rw [ea] at hpa; subst hpa
              cases em : m.natPred with
              | zero =>
                have hm : m = 1 := by
                  have := PNat.natPred_add_one m; rw [em] at this; exact PNat.coe_inj.1 this.symm
                have hfs : fundamentalSequence (oadd 0 m 0) = Sum.inl (some 0) := by
                  simp [fundamentalSequence, em]
                rw [slowGrowing_succ' _ hfs]
                simp [sgVal, slowGrowing_zero' 0 rfl, hm]
              | succ m' =>
                have hm : m = (m' + 1).succPNat := by
                  rw [← em, ← PNat.coe_inj, Nat.succPNat_coe, ← Nat.add_one, PNat.natPred_add_one]
                have hfs : fundamentalSequence (oadd 0 m 0) =
                    Sum.inl (some (oadd 0 m'.succPNat 0)) := by
                  simp [fundamentalSequence, em]
                have hlt : oadd 0 m'.succPNat 0 < oadd 0 m 0 := by
                  rw [lt_def, hm]; simp [ONote.repr, Nat.succPNat_coe]
                have h1 := ih _ hlt (@NF.oadd_zero 0 m'.succPNat NF.zero) n
                rw [slowGrowing_succ' _ hfs]
                simp [sgVal, h1, hm, Nat.succPNat_coe]
            | some a' =>
              rw [ea] at hpa
              have ha'_lt : a' < a := by rw [lt_def, hpa.1]; apply Order.lt_succ
              have ha_eq : sgVal a' n + 1 = sgVal a n := by
                have h2 := ih _ ha_lt' ha_nf n
                have h3 : slowGrowing a n = slowGrowing a' n + 1 := congrFun (slowGrowing_succ' a ea) n
                rw [← ih _ (lt_trans ha'_lt ha_lt') (hpa.2 ha_nf) n, ← h3, h2]
              cases em : m.natPred with
              | zero =>
                have hm : m = 1 := by
                  have := PNat.natPred_add_one m; rw [em] at this; exact PNat.coe_inj.1 this.symm
                have hfs : fundamentalSequence (oadd a m 0) =
                    Sum.inr (fun i => oadd a' i.succPNat 0) := by
                  simp [fundamentalSequence, ea, em]
                have hlt : oadd a' n.succPNat 0 < oadd a m 0 := by
                  simp only [lt_def, hm, ONote.repr, add_zero, PNat.one_coe,
                    Nat.cast_one, mul_one, hpa.1, Ordinal.opow_succ]
                  exact mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 _) (Ordinal.opow_pos _ Ordinal.omega0_pos)
                have h1 := ih _ hlt (@NF.oadd_zero a' n.succPNat (hpa.2 ha_nf)) n
                rw [slowGrowing_limit' _ hfs]
                simp [sgVal, h1, Nat.succPNat_coe, ← pow_succ, ha_eq, hm]
              | succ m' =>
                have hm : m = (m' + 1).succPNat := by
                  rw [← em, ← PNat.coe_inj, Nat.succPNat_coe, ← Nat.add_one, PNat.natPred_add_one]
                have hfs : fundamentalSequence (oadd a m 0) =
                    Sum.inr (fun i => oadd a m'.succPNat (oadd a' i.succPNat 0)) := by
                  simp [fundamentalSequence, ea, em]
                have hstep_nf : (oadd a m'.succPNat (oadd a' n.succPNat 0)).NF := by
                  have h := fundamentalSequence_has_prop (oadd a m 0)
                  rw [hfs] at h; exact (h.2.1 n).2.2 ho
                have hlt : oadd a m'.succPNat (oadd a' n.succPNat 0) < oadd a m 0 := by
                  simp only [lt_def, hm, ONote.repr, add_zero, Nat.succPNat_coe,
                    Nat.cast_succ, mul_add_one, add_lt_add_iff_left, hpa.1, Ordinal.opow_succ]
                  rw [← mul_add_one, ← Nat.cast_add_one]
                  exact mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 _) (Ordinal.opow_pos _ Ordinal.omega0_pos)
                have h1 := ih _ hlt hstep_nf n
                rw [slowGrowing_limit' _ hfs]
                simp [sgVal, h1, Nat.succPNat_coe, ← pow_succ, ha_eq, hm]
                ring
          | inr fa =>
            rw [ea] at hpa
            have hfa_lt : fa n < a := (hpa.2.1 n).2.1
            have ha_eq : sgVal (fa n) n = sgVal a n := by
              have h2 := ih _ ha_lt' ha_nf n
              have h3 : slowGrowing a n = slowGrowing (fa n) n := congrFun (slowGrowing_limit' a ea) n
              rw [← ih _ (lt_trans hfa_lt ha_lt') ((hpa.2.1 n).2.2 ha_nf) n, ← h3, h2]
            cases em : m.natPred with
            | zero =>
              have hm : m = 1 := by
                have := PNat.natPred_add_one m; rw [em] at this; exact PNat.coe_inj.1 this.symm
              have hfs : fundamentalSequence (oadd a m 0) =
                  Sum.inr (fun i => oadd (fa i) 1 0) := by
                simp [fundamentalSequence, ea, em]
              have hlt : oadd (fa n) 1 0 < oadd a m 0 := by
                simp only [lt_def, hm, ONote.repr, add_zero, PNat.one_coe,
                  Nat.cast_one, mul_one]
                exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hfa_lt
              have h1 := ih _ hlt (@NF.oadd_zero (fa n) 1 ((hpa.2.1 n).2.2 ha_nf)) n
              rw [slowGrowing_limit' _ hfs]
              simp [sgVal, h1, ha_eq, hm]
            | succ m' =>
              have hm : m = (m' + 1).succPNat := by
                rw [← em, ← PNat.coe_inj, Nat.succPNat_coe, ← Nat.add_one, PNat.natPred_add_one]
              have hfs : fundamentalSequence (oadd a m 0) =
                  Sum.inr (fun i => oadd a m'.succPNat (oadd (fa i) 1 0)) := by
                simp [fundamentalSequence, ea, em]
              have hstep_nf : (oadd a m'.succPNat (oadd (fa n) 1 0)).NF := by
                have h := fundamentalSequence_has_prop (oadd a m 0)
                rw [hfs] at h; exact (h.2.1 n).2.2 ho
              have hlt : oadd a m'.succPNat (oadd (fa n) 1 0) < oadd a m 0 := by
                simp [lt_def, hm, ONote.repr, Nat.succPNat_coe, Nat.cast_succ, mul_add_one]
                exact hfa_lt
              have h1 := ih _ hlt hstep_nf n
              rw [slowGrowing_limit' _ hfs]
              simp [sgVal, h1, ha_eq, hm]
              ring

private lemma add_one_le_two_pow : ∀ z : ℕ, z + 1 ≤ 2 ^ z
  | 0 => by norm_num
  | k + 1 => by
    have := add_one_le_two_pow k
    have : 2 * (k + 1) ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 this
    calc k + 1 + 1 ≤ 2 * (k + 1) := by omega
      _ ≤ 2 * 2 ^ k := this
      _ = 2 ^ (k + 1) := by ring

private lemma add_one_lt_two_pow : ∀ z : ℕ, 2 ≤ z → z + 1 < 2 ^ z
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by norm_num
  | k + 3, _ => by
    have ih := add_one_lt_two_pow (k + 2) (by omega)
    calc k + 3 + 1 < 2 * (k + 2 + 1) := by omega
      _ ≤ 2 * 2 ^ (k + 2) := Nat.mul_le_mul_left 2 ih.le
      _ = 2 ^ (k + 3) := by ring

private lemma two_mul_lt_two_pow : ∀ z : ℕ, 3 ≤ z → 2 * z < 2 ^ z
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by norm_num
  | k + 4, _ => by
    have ih := two_mul_lt_two_pow (k + 3) (by omega)
    calc 2 * (k + 4) < 2 * (2 * (k + 3)) := by omega
      _ ≤ 2 * 2 ^ (k + 3) := Nat.mul_le_mul_left 2 ih.le
      _ = 2 ^ (k + 4) := by ring

private lemma two_mul_le_two_pow : ∀ z : ℕ, 1 ≤ z → 2 * z ≤ 2 ^ z
  | 0, h => by omega
  | 1, _ => by norm_num
  | 2, _ => by norm_num
  | k + 3, _ => (two_mul_lt_two_pow (k + 3) (by omega)).le

private lemma sq_add_le_two_pow : ∀ z : ℕ, 5 ≤ z → z * z + z ≤ 2 ^ z
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, _ => by norm_num
  | k + 6, _ => by
    have ih := sq_add_le_two_pow (k + 5) (by omega)
    have haux : 2 * (k + 5) + 2 ≤ (k + 5) * (k + 5) + (k + 5) := by nlinarith
    calc (k + 6) * (k + 6) + (k + 6)
        = ((k + 5) * (k + 5) + (k + 5)) + (2 * (k + 5) + 2) := by ring
      _ ≤ 2 * ((k + 5) * (k + 5) + (k + 5)) := by omega
      _ ≤ 2 * 2 ^ (k + 5) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 6) := by ring

private lemma pow2_mono : Monotone (fun m : ℕ => 2 ^ m) :=
  fun _ _ h => Nat.pow_le_pow_right (by omega) h

private lemma le_pow2 (m : ℕ) : m ≤ 2 ^ m := Nat.lt_two_pow_self.le

private lemma iter_pow2_le_of_le {a b : ℕ} (hab : a ≤ b) (k : ℕ) :
    (fun m => 2 ^ m)^[k] a ≤ (fun m => 2 ^ m)^[k] b := by
  induction k with
  | zero => exact hab
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact pow2_mono ih

private lemma le_iter_pow2 (k n : ℕ) : n ≤ (fun m => 2 ^ m)^[k] n := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact ih.trans (le_pow2 _)

private lemma iter_pow2_mono_k {i j : ℕ} (hij : i ≤ j) (n : ℕ) :
    (fun m => 2 ^ m)^[i] n ≤ (fun m => 2 ^ m)^[j] n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact le_iter_pow2 d _

private lemma iter_pow2_two_ge_four (n : ℕ) (hn : 1 ≤ n) : 4 ≤ (fun m => 2 ^ m)^[2] n := by
  change 4 ≤ 2 ^ (2 ^ n)
  have h1 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by omega) h1

private lemma iter_pow2_three_ge_five (n : ℕ) (hn : 1 ≤ n) : 5 ≤ (fun m => 2 ^ m)^[3] n := by
  have h := iter_pow2_two_ge_four n hn
  change 5 ≤ 2 ^ ((fun m => 2 ^ m)^[2] n)
  calc 5 ≤ 2 ^ 4 := by norm_num
    _ ≤ 2 ^ ((fun m => 2 ^ m)^[2] n) := Nat.pow_le_pow_right (by omega) h

private lemma self_le_iter_pow2_zero : ∀ M : ℕ, M ≤ (fun x => 2 ^ x)^[M] 0
  | 0 => le_rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact lt_of_le_of_lt (self_le_iter_pow2_zero k) Nat.lt_two_pow_self

private lemma sgVal_le_iter_pow2 (o : ONote) :
    ∃ k : ℕ, ∀ n : ℕ, 1 ≤ n → sgVal o n ≤ (fun m => 2 ^ m)^[k] n := by
  induction o with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | oadd a m b iha ihb =>
    obtain ⟨ka, hka⟩ := iha
    obtain ⟨kb, hkb⟩ := ihb
    set M := max (max ka kb) (max 3 (m : ℕ))
    refine ⟨M + 2, fun n hn => ?_⟩
    set z := (fun x => 2 ^ x)^[M] n
    have hza : sgVal a n ≤ z :=
      (hka n hn).trans (iter_pow2_mono_k (le_trans (le_max_left _ _) (le_max_left _ _)) n)
    have hzb : sgVal b n ≤ z :=
      (hkb n hn).trans (iter_pow2_mono_k (le_trans (le_max_right _ _) (le_max_left _ _)) n)
    have hz_ge_n : n ≤ z := le_iter_pow2 M n
    have hz_ge_m : (m : ℕ) ≤ z :=
      (le_trans (le_max_right _ _) (le_max_right _ _)).trans <|
        (self_le_iter_pow2_zero M).trans (iter_pow2_le_of_le (Nat.zero_le n) M)
    have hz5 : 5 ≤ z :=
      (iter_pow2_three_ge_five n hn).trans
        (iter_pow2_mono_k (le_trans (le_max_left _ _) (le_max_right _ _)) n)
    have hn1 : n + 1 ≤ 2 ^ z := (Nat.add_le_add_right hz_ge_n 1).trans (add_one_le_two_pow z)
    have hsq_add : z * z + z ≤ 2 ^ z := sq_add_le_two_pow z hz5
    have hstep1 : (n + 1) ^ sgVal a n ≤ 2 ^ (z * z) := by
      calc (n + 1) ^ sgVal a n ≤ (2 ^ z) ^ sgVal a n := Nat.pow_le_pow_left hn1 _
        _ ≤ (2 ^ z) ^ z := Nat.pow_le_pow_right (by omega) hza
        _ = 2 ^ (z * z) := (pow_mul 2 z z).symm
    have hpow_ge_one : 1 ≤ 2 ^ (z * z) := Nat.one_le_pow _ _ (by omega)
    have hzb' : sgVal b n ≤ 2 ^ (z * z) :=
      hzb.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by omega) (by nlinarith)))
    have hstep2 : sgVal (oadd a m b) n ≤ 2 ^ (z * z + z) := by
      calc (n + 1) ^ sgVal a n * (m : ℕ) + sgVal b n
          ≤ 2 ^ (z * z) * z + 2 ^ (z * z) * 1 := by
            rw [mul_one]
            exact Nat.add_le_add (Nat.mul_le_mul hstep1 hz_ge_m) hzb'
        _ = 2 ^ (z * z) * (z + 1) := by ring
        _ ≤ 2 ^ (z * z) * 2 ^ z := Nat.mul_le_mul_left _ (add_one_le_two_pow z)
        _ = 2 ^ (z * z + z) := (pow_add 2 _ _).symm
    have hfinal : 2 ^ (z * z + z) ≤ 2 ^ (2 ^ z) := Nat.pow_le_pow_right (by omega) hsq_add
    have hrhs : (fun x => 2 ^ x)^[M + 2] n = 2 ^ (2 ^ z) := by
      rw [show M + 2 = 2 + M by omega, Function.iterate_add_apply]
      rfl
    rw [hrhs]
    exact hstep2.trans hfinal

private def tower : ℕ → ONote
  | 0 => 0
  | k + 1 => oadd (tower k) 1 0

private lemma tower_nf : ∀ k, (tower k).NF
  | 0 => NF.zero
  | k + 1 => @NF.oadd_zero (tower k) 1 (tower_nf k)

private lemma sgVal_tower (k n : ℕ) : sgVal (tower k) n = (fun m => (n + 1) ^ m)^[k] 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [tower, sgVal, ih, Function.iterate_succ_apply']

private lemma tower_eq_iter (k : ℕ) : (fun a => a.oadd 1 0)^[k] 0 = tower k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [Function.iterate_succ_apply', ih, tower]

private lemma iter_pow2_le_iter_succ_pow (k n : ℕ) (hn : 1 ≤ n) :
    (fun m => 2 ^ m)^[k] n ≤ (fun m => (n + 1) ^ m)^[k + 2] 0 := by
  induction k with
  | zero =>
    simp [Function.iterate_succ_apply']
  | succ k ih =>
    rw [Function.iterate_succ_apply' (fun m => 2 ^ m) k n,
        show k + 1 + 2 = (k + 2) + 1 by omega,
        Function.iterate_succ_apply' (fun m => (n + 1) ^ m) (k + 2) 0]
    calc 2 ^ (fun m => 2 ^ m)^[k] n
        ≤ (n + 1) ^ (fun m => 2 ^ m)^[k] n := Nat.pow_le_pow_left (by omega) _
      _ ≤ (n + 1) ^ (fun m => (n + 1) ^ m)^[k + 2] 0 := Nat.pow_le_pow_right (by omega) ih

private lemma le_iter_succ_pow (n : ℕ) (hn : 1 ≤ n) : ∀ d x : ℕ, x ≤ (fun m => (n + 1) ^ m)^[d] x
  | 0, _ => le_rfl
  | d + 1, x => by
    rw [Function.iterate_succ_apply']
    refine (le_iter_succ_pow n hn d x).trans ?_
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)

private lemma iter_succ_pow_mono_k {i j : ℕ} (hij : i ≤ j) (n : ℕ) (hn : 1 ≤ n) :
    (fun m => (n + 1) ^ m)^[i] 0 ≤ (fun m => (n + 1) ^ m)^[j] 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  have hmono : ∀ k {a b : ℕ}, a ≤ b → (fun m => (n + 1) ^ m)^[k] a ≤ (fun m => (n + 1) ^ m)^[k] b := by
    intro k
    induction k with
    | zero => exact fun h => h
    | succ k ih =>
      intro a b hab
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact Nat.pow_le_pow_right (by omega) (ih hab)
  exact hmono i (le_iter_succ_pow n hn d 0)

private lemma elem_le_slowGrowing_tower (k : ℕ) :
    ∀ᶠ n in Filter.atTop, (fun m => 2 ^ m)^[k] n ≤ slowGrowing (tower (k + 2)) n := by
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [slowGrowing_eq_sgVal _ (tower_nf (k + 2)), sgVal_tower]
  exact iter_pow2_le_iter_succ_pow k n hn

private lemma elem_pow2 : Elementary (fun n => 2 ^ n) :=
  ⟨1, Filter.Eventually.of_forall fun _ => le_rfl⟩

private lemma elem_pow2_pow2 : Elementary (fun n => 2 ^ (2 ^ n)) :=
  ⟨2, Filter.Eventually.of_forall fun _ => le_rfl⟩

private lemma fg2_apply (x : ℕ) : fastGrowing 2 x = 2 ^ x * x :=
  congrFun fastGrowing_two x

private lemma le_iter_fg2 : ∀ d x : ℕ, 1 ≤ x → x ≤ (fastGrowing 2)^[d] x
  | 0, _, _ => le_rfl
  | d + 1, x, hx => by
    rw [Function.iterate_succ_apply', fg2_apply]
    refine (le_iter_fg2 d x hx).trans ?_
    calc (fastGrowing 2)^[d] x = 1 * (fastGrowing 2)^[d] x := by ring
      _ ≤ 2 ^ (fastGrowing 2)^[d] x * (fastGrowing 2)^[d] x :=
          Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by omega))

private lemma iter_fg2_pos : ∀ i n : ℕ, 1 ≤ n → 1 ≤ (fastGrowing 2)^[i] n
  | i, n, hn => hn.trans (le_iter_fg2 i n hn)

private lemma iter_pow2_le_fastGrowing_two_iter {a b : ℕ} (hab : a ≤ b) (hb : 1 ≤ b) (k : ℕ) :
    (fun m => 2 ^ m)^[k] a ≤ (fastGrowing 2)^[k] b := by
  induction k with
  | zero => exact hab
  | succ k ih =>
    rw [Function.iterate_succ_apply' (fun m => 2 ^ m) k a,
        Function.iterate_succ_apply' (fastGrowing 2) k b, fg2_apply]
    have hpos : 1 ≤ (fastGrowing 2)^[k] b := iter_fg2_pos k b hb
    calc 2 ^ (fun m => 2 ^ m)^[k] a
        ≤ 2 ^ (fastGrowing 2)^[k] b := Nat.pow_le_pow_right (by omega) ih
      _ = 2 ^ (fastGrowing 2)^[k] b * 1 := by ring
      _ ≤ 2 ^ (fastGrowing 2)^[k] b * (fastGrowing 2)^[k] b := Nat.mul_le_mul_left _ hpos

private lemma fastGrowing_two_mono_k {i j : ℕ} (hij : i ≤ j) (n : ℕ) (hn : 1 ≤ n) :
    (fastGrowing 2)^[i] n ≤ (fastGrowing 2)^[j] n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  have hmono : ∀ k {a b : ℕ}, a ≤ b → (fastGrowing 2)^[k] a ≤ (fastGrowing 2)^[k] b := by
    intro k
    induction k with
    | zero => exact fun h => h
    | succ k ih =>
      intro a b hab
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fg2_apply, fg2_apply]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (ih hab)) (ih hab)
  exact hmono i (le_iter_fg2 d n hn)

private lemma fastGrowing_three_eq : fastGrowing 3 = fun n => (fastGrowing 2)^[n] n :=
  fastGrowing_succ 3 rfl

theorem solution :
    (∀ f : ℕ → ℕ, Elementary f ↔ ∃ o : ONote, o.NF ∧ ∀ᶠ n in Filter.atTop, f n ≤ slowGrowing o n) ∧
    (¬ Dominates (fastGrowing 0) ∧ ¬ Dominates (fastGrowing 1) ∧ ¬ Dominates (fastGrowing 2) ∧
      Dominates (fastGrowing 3)) ∧
    ((∀ o : ONote, o.NF → ¬ Dominates (slowGrowing o)) ∧ Dominates slowGrowingEps) := by
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro f
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨tower (k + 2), tower_nf (k + 2), ?_⟩
      filter_upwards [hk, elem_le_slowGrowing_tower k] with n h1 h2
      exact h1.trans h2
    · rintro ⟨o, ho_nf, ho⟩
      obtain ⟨k, hk⟩ := sgVal_le_iter_pow2 o
      refine ⟨k, ?_⟩
      filter_upwards [ho, Filter.eventually_ge_atTop 1] with n h1 hn
      rw [slowGrowing_eq_sgVal o ho_nf] at h1
      exact h1.trans (hk n hn)
  · intro h
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h _ elem_pow2)
    set n := max N 2
    have h1 := hN n (le_max_left _ _)
    rw [fastGrowing_zero] at h1
    have h2 : n + 1 < 2 ^ n := add_one_lt_two_pow n (le_max_right _ _)
    dsimp [Nat.succ] at h1
    omega
  · intro h
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h _ elem_pow2)
    set n := max N 3
    have h1 := hN n (le_max_left _ _)
    rw [fastGrowing_one] at h1
    have h2 : 2 * n < 2 ^ n := two_mul_lt_two_pow n (le_max_right _ _)
    dsimp only at h1
    omega
  · intro h
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h _ elem_pow2_pow2)
    set n := max N 4
    have h1 := hN n (le_max_left _ _)
    rw [fastGrowing_two] at h1
    dsimp only at h1
    have h2 : 2 * n ≤ 2 ^ n := two_mul_le_two_pow n (le_trans (by omega) (le_max_right _ _))
    have hlt : 2 ^ n * n < 2 ^ (2 ^ n) := by
      calc 2 ^ n * n
          < 2 ^ n * 2 ^ n := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by omega))
        _ = 2 ^ (n + n) := (pow_add 2 n n).symm
        _ ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · rintro f ⟨k, hk⟩
    filter_upwards [hk, Filter.eventually_ge_atTop (max k 1)] with n h1 hn
    rw [fastGrowing_three_eq]
    refine h1.trans ?_
    exact (iter_pow2_le_fastGrowing_two_iter le_rfl (le_trans (le_max_right _ _) hn) k).trans
      (fastGrowing_two_mono_k (le_trans (le_max_left _ _) hn) n (le_trans (le_max_right _ _) hn))
  · intro o ho_nf hdom
    obtain ⟨k, hk⟩ := sgVal_le_iter_pow2 o
    have helem : Elementary (fun n => (fun m => 2 ^ m)^[k + 1] n) :=
      ⟨k + 1, Filter.Eventually.of_forall fun _ => le_rfl⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hdom _ helem)
    set n := max N 1
    have h1 := hN n (le_max_left _ _)
    rw [slowGrowing_eq_sgVal o ho_nf] at h1
    have h2 := hk n (le_max_right _ _)
    have h3 : (fun m => 2 ^ m)^[k] n < (fun m => 2 ^ m)^[k + 1] n := by
      rw [Function.iterate_succ_apply']
      exact Nat.lt_two_pow_self
    omega
  · rintro f ⟨k, hk⟩
    filter_upwards [hk, Filter.eventually_ge_atTop (k + 2)] with n h1 hn
    have hn1 : 1 ≤ n := by omega
    refine h1.trans ?_
    calc (fun m => 2 ^ m)^[k] n
        ≤ (fun m => (n + 1) ^ m)^[k + 2] 0 := iter_pow2_le_iter_succ_pow k n hn1
      _ ≤ (fun m => (n + 1) ^ m)^[n] 0 := iter_succ_pow_mono_k hn n hn1
      _ = sgVal (tower n) n := (sgVal_tower n n).symm
      _ = slowGrowing (tower n) n := (slowGrowing_eq_sgVal _ (tower_nf n) _).symm
      _ = slowGrowingEps n := by rw [slowGrowingEps, tower_eq_iter]

end OMA.S_mo_492903.Proof

theorem OMA.solution : type_of% @OMA.S_mo_492903.main :=
  OMA.S_mo_492903.Proof.solution
