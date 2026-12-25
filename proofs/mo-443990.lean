import OMAStatements.S_mo_443990
import Mathlib

namespace MO443990

open OMA.S_mo_443990

private lemma pair_inj {M : Type} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M]
    (h0 : ∀ a : M, 0 ≤ a) (hdisc : ∀ a b : M, a < b → a + 1 ≤ b)
    {a b c d : M} (h : pair a b = pair c d) : a = c ∧ b = d := by
  have hsum : a + b = c + d := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : a + b + 1 ≤ c + d := hdisc _ _ hlt
      have hsq : (a + b + 1) * (a + b + 1) ≤ (c + d) * (c + d) :=
        mul_le_mul hle hle (add_nonneg (add_nonneg (h0 a) (h0 b)) zero_le_one) (add_nonneg (h0 c) (h0 d))
      have hexp : (a + b + 1) * (a + b + 1) = (a + b) * (a + b) + (a + b) + (a + b) + 1 := by ring
      have hbound : pair a b < pair c d := by
        dsimp [pair]
        have hb0 := h0 b
        have hc0 := h0 c
        have hsum0 := add_nonneg (h0 a) (h0 b)
        calc (a + b) * (a + b) + a
            ≤ (a + b) * (a + b) + (a + b) := add_le_add_right (le_add_of_nonneg_right hb0) _
          _ < (a + b) * (a + b) + (a + b) + (a + b) + 1 := by
              have h1 : (a + b) * (a + b) + (a + b) ≤ (a + b) * (a + b) + (a + b) + (a + b) :=
                le_add_of_nonneg_right hsum0
              exact lt_of_le_of_lt h1 (lt_add_of_pos_right _ zero_lt_one)
          _ = (a + b + 1) * (a + b + 1) := hexp.symm
          _ ≤ (c + d) * (c + d) := hsq
          _ ≤ (c + d) * (c + d) + c := le_add_of_nonneg_right hc0
      exact not_lt_of_ge h.symm.le hbound
    · have hle : c + d + 1 ≤ a + b := hdisc _ _ hgt
      have hsq : (c + d + 1) * (c + d + 1) ≤ (a + b) * (a + b) :=
        mul_le_mul hle hle (add_nonneg (add_nonneg (h0 c) (h0 d)) zero_le_one) (add_nonneg (h0 a) (h0 b))
      have hexp : (c + d + 1) * (c + d + 1) = (c + d) * (c + d) + (c + d) + (c + d) + 1 := by ring
      have hbound : pair c d < pair a b := by
        dsimp [pair]
        have hd0 := h0 d
        have ha0 := h0 a
        have hsum0 := add_nonneg (h0 c) (h0 d)
        calc (c + d) * (c + d) + c
            ≤ (c + d) * (c + d) + (c + d) := add_le_add_right (le_add_of_nonneg_right hd0) _
          _ < (c + d) * (c + d) + (c + d) + (c + d) + 1 := by
              have h1 : (c + d) * (c + d) + (c + d) ≤ (c + d) * (c + d) + (c + d) + (c + d) :=
                le_add_of_nonneg_right hsum0
              exact lt_of_le_of_lt h1 (lt_add_of_pos_right _ zero_lt_one)
          _ = (c + d + 1) * (c + d + 1) := hexp.symm
          _ ≤ (a + b) * (a + b) := hsq
          _ ≤ (a + b) * (a + b) + a := le_add_of_nonneg_right ha0
      exact not_lt_of_ge h.le hbound
  have ha : a = c := by
    dsimp [pair] at h
    rw [hsum] at h
    exact add_left_cancel h
  refine ⟨ha, ?_⟩
  rw [ha] at hsum
  exact add_left_cancel hsum

private def pairTm (s t : Tm) : Tm := .add (.mul (.add s t) (.add s t)) s

private lemma pairTm_val {M : Type} [CommSemiring M] [LinearOrder M] (e : ℕ → M) (s t : Tm) :
    (pairTm s t).val e = pair (s.val e) (t.val e) := rfl

private def renTm (f : ℕ → ℕ) : Tm → Tm
  | .var i => .var (f i)
  | .zero => .zero
  | .one => .one
  | .add s t => .add (renTm f s) (renTm f t)
  | .mul s t => .mul (renTm f s) (renTm f t)

private lemma val_renTm {M : Type} [CommSemiring M] [LinearOrder M]
    (f : ℕ → ℕ) (e : ℕ → M) (t : Tm) : (renTm f t).val e = t.val (e ∘ f) := by
  induction t with
  | var i => rfl
  | zero => rfl
  | one => rfl
  | add s t ihs iht => simp [renTm, Tm.val, ihs, iht]
  | mul s t ihs iht => simp [renTm, Tm.val, ihs, iht]

private def renFm (fn fs : ℕ → ℕ) : Fm → Fm
  | .eq s t => .eq (renTm fn s) (renTm fn t)
  | .lt s t => .lt (renTm fn s) (renTm fn t)
  | .mem t X => .mem (renTm fn t) (fs X)
  | .not φ => .not (renFm fn fs φ)
  | .and φ ψ => .and (renFm fn fs φ) (renFm fn fs ψ)
  | .imp φ ψ => .imp (renFm fn fs φ) (renFm fn fs ψ)
  | .allN i φ => .allN (fn i) (renFm fn fs φ)
  | .exN i φ => .exN (fn i) (renFm fn fs φ)
  | .allS i φ => .allS (fs i) (renFm fn fs φ)
  | .exS i φ => .exS (fs i) (renFm fn fs φ)

private lemma sat_ren {M : Type} [CommSemiring M] [LinearOrder M] (S : Set (Set M))
    {fn fs : ℕ → ℕ} (hfn : Function.Injective fn) (hfs : Function.Injective fs)
    (φ : Fm) (e : ℕ → M) (s : ℕ → Set M) :
    Sat S (renFm fn fs φ) e s ↔ Sat S φ (e ∘ fn) (s ∘ fs) := by
  induction φ generalizing e s with
  | eq a b => simp [renFm, Sat, val_renTm]
  | lt a b => simp [renFm, Sat, val_renTm]
  | mem a X => simp [renFm, Sat, val_renTm]
  | not φ ih => simp [renFm, Sat, ih]
  | and φ ψ ih1 ih2 => simp [renFm, Sat, ih1, ih2]
  | imp φ ψ ih1 ih2 => simp [renFm, Sat, ih1, ih2]
  | allN i φ ih =>
    simp only [renFm, Sat, ih]
    refine forall_congr' fun a => ?_
    have heq : Function.update e (fn i) a ∘ fn = Function.update (e ∘ fn) i a := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, hfn.ne hj]
    rw [heq]
  | exN i φ ih =>
    simp only [renFm, Sat, ih]
    refine exists_congr fun a => ?_
    have heq : Function.update e (fn i) a ∘ fn = Function.update (e ∘ fn) i a := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, hfn.ne hj]
    rw [heq]
  | allS i φ ih =>
    simp only [renFm, Sat, ih]
    refine forall_congr' fun X => imp_congr_right fun _ => ?_
    have heq : Function.update s (fs i) X ∘ fs = Function.update (s ∘ fs) i X := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, hfs.ne hj]
    rw [heq]
  | exS i φ ih =>
    simp only [renFm, Sat, ih]
    refine exists_congr fun X => and_congr_right fun _ => ?_
    have heq : Function.update s (fs i) X ∘ fs = Function.update (s ∘ fs) i X := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, hfs.ne hj]
    rw [heq]

-- Substitute set variable `target` with `sec Z kVar` (assuming `kVar` is not bound in `φ`)
private def substSecFm (target zVar kVar : ℕ) : Fm → Fm
  | .eq s t => .eq s t
  | .lt s t => .lt s t
  | .mem t X => if X = target then .mem (pairTm (.var kVar) t) zVar else .mem t X
  | .not φ => .not (substSecFm target zVar kVar φ)
  | .and φ ψ => .and (substSecFm target zVar kVar φ) (substSecFm target zVar kVar ψ)
  | .imp φ ψ => .imp (substSecFm target zVar kVar φ) (substSecFm target zVar kVar ψ)
  | .allN i φ => .allN i (substSecFm target zVar kVar φ)
  | .exN i φ => .exN i (substSecFm target zVar kVar φ)
  | .allS i φ => .allS i (if i = target then φ else substSecFm target zVar kVar φ)
  | .exS i φ => .exS i (if i = target then φ else substSecFm target zVar kVar φ)

private lemma model_least {M : Type} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M]
    {S : Set (Set M)} (hM : IsModel S) (φ : Fm) (e : ℕ → M) (s : ℕ → Set M)
    (hs : ∀ i, s i ∈ S) (hex : ∃ m : M, Sat S φ (Function.update e 0 m) s) :
    ∃ m : M, Sat S φ (Function.update e 0 m) s ∧
      ∀ k : M, k < m → ¬ Sat S φ (Function.update e 0 k) s := by
  obtain ⟨h0, hdisc, hind, hcomp⟩ := hM
  by_contra hno
  push Not at hno
  let fnφ : ℕ → ℕ := fun i => if i = 0 then 1 else i + 2
  have hfnφ : Function.Injective fnφ := fun i j h => by
    dsimp [fnφ] at h
    split_ifs at h with hi hj <;> omega
  let e' : ℕ → M := fun i => match i with | 0 => 0 | 1 => 0 | i + 2 => e i
  let θ : Fm := .allN 1 (.imp (.lt (.var 1) (.var 0)) (.not (renFm fnφ id φ)))
  have hA_mem : {m | Sat S θ (Function.update e' 0 m) s} ∈ S := hcomp θ e' s hs
  have hsat_θ : ∀ m : M, Sat S θ (Function.update e' 0 m) s ↔
      ∀ k : M, k < m → ¬ Sat S φ (Function.update e 0 k) s := by
    intro m
    simp only [θ, Sat, Tm.val, Function.update_self]
    refine forall_congr' fun k => imp_congr_right fun _ => not_congr ?_
    rw [sat_ren S hfnφ Function.injective_id]
    have hcomp_eq : (Function.update (Function.update e' 0 m) 1 k) ∘ fnφ = Function.update e 0 k := by
      funext i
      cases i with
      | zero => simp [fnφ]
      | succ i => simp [fnφ, e']
    rw [hcomp_eq]; rfl
  have hall : ∀ m : M, ∀ k : M, k < m → ¬ Sat S φ (Function.update e 0 k) s := by
    intro m
    have := hind {m | Sat S θ (Function.update e' 0 m) s} hA_mem
      ((hsat_θ 0).mpr fun k hk => absurd hk (not_lt_of_ge (h0 k)))
      (fun n hn => (hsat_θ (n + 1)).mpr fun k hk => by
        have hkn : k < n ∨ k = n := by
          rcases lt_or_eq_of_le (show k ≤ n by
            by_contra hgt; exact not_lt_of_ge (hdisc n k (lt_of_not_ge hgt)) hk) with hlt | hkeq
          · exact Or.inl hlt
          · exact Or.inr hkeq
        rcases hkn with hlt | hkeq
        · exact (hsat_θ n).mp hn k hlt
        · subst hkeq
          intro hφn
          obtain ⟨k', hk', hφk'⟩ := hno k hφn
          exact (hsat_θ k).mp hn k' hk' hφk')
      m
    exact (hsat_θ m).mp this
  obtain ⟨m, hm⟩ := hex
  exact hall (m + 1) m (lt_add_of_pos_right m zero_lt_one) hm

private lemma numberChoice_of_model {M : Type} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M]
    {S : Set (Set M)} (hM : IsModel S) : NumberChoice S := by
  have ⟨h0, hdisc, _, hcomp⟩ := hM
  have hpinj : ∀ {a b c d : M}, pair a b = pair c d → a = c ∧ b = d := pair_inj h0 hdisc
  intro φ e s hs hex
  let fn1 : ℕ → ℕ := fun i => match i with | 0 => 1 | 1 => 2 | i + 2 => i + 4
  let fn2 : ℕ → ℕ := fun i => match i with | 0 => 1 | 1 => 3 | i + 2 => i + 4
  let sw01 : ℕ → ℕ := fun i => match i with | 0 => 1 | 1 => 0 | i + 2 => i + 2
  have hfn1 : Function.Injective fn1 := fun i j h => by
    cases i with
    | zero => cases j with | zero => rfl | succ j => cases j <;> simp [fn1] at h
    | succ i => cases i with
      | zero => cases j with | zero => simp [fn1] at h | succ j => cases j <;> simp [fn1] at h ⊢
      | succ i => cases j with | zero => simp [fn1] at h | succ j => cases j <;> simp [fn1] at h; omega
  have hfn2 : Function.Injective fn2 := fun i j h => by
    cases i with
    | zero => cases j with | zero => rfl | succ j => cases j <;> simp [fn2] at h
    | succ i => cases i with
      | zero => cases j with | zero => simp [fn2] at h | succ j => cases j <;> simp [fn2] at h ⊢
      | succ i => cases j with | zero => simp [fn2] at h | succ j => cases j <;> simp [fn2] at h; omega
  have hsw01 : Function.Injective sw01 := fun i j h => by
    cases i with
    | zero => cases j with | zero => rfl | succ j => cases j <;> simp [sw01] at h
    | succ i => cases i with
      | zero => cases j with | zero => simp [sw01] at h | succ j => cases j <;> simp [sw01] at h ⊢
      | succ i => cases j with | zero => simp [sw01] at h | succ j => cases j <;> simp [sw01] at h; omega
  let e' : ℕ → M := fun i => match i with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | i + 4 => e (i + 2)
  let ψ : Fm := .exN 1 (.exN 2 (.and (.eq (.var 0) (pairTm (.var 1) (.var 2)))
    (.and (renFm fn1 id φ) (.allN 3 (.imp (.lt (.var 3) (.var 2)) (.not (renFm fn2 id φ)))))))
  let F : Set M := {p | Sat S ψ (Function.update e' 0 p) s}
  have hF_mem : F ∈ S := hcomp ψ e' s hs
  have hF_iff : ∀ p : M, p ∈ F ↔ ∃ n m : M, p = pair n m ∧
      Sat S φ (Function.update (Function.update e 0 n) 1 m) s ∧
      ∀ k : M, k < m → ¬ Sat S φ (Function.update (Function.update e 0 n) 1 k) s := by
    intro p
    change Sat S ψ (Function.update e' 0 p) s ↔ _
    simp only [ψ, Sat, Tm.val, pairTm_val, Function.update_self,
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 2),
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 3)]
    refine exists_congr fun n => exists_congr fun m => and_congr_right fun _ => and_congr ?_ ?_
    · rw [sat_ren S hfn1 Function.injective_id]
      have heq : Function.update (Function.update (Function.update e' 0 p) 1 n) 2 m ∘ fn1 =
          Function.update (Function.update e 0 n) 1 m := by
        funext i; cases i with
        | zero => simp [fn1]
        | succ i => cases i with
          | zero => simp [fn1]
          | succ i => simp [fn1, e']
      rw [heq]; rfl
    · refine forall_congr' fun k => imp_congr_right fun _ => not_congr ?_
      rw [sat_ren S hfn2 Function.injective_id]
      have heq : Function.update (Function.update (Function.update (Function.update e' 0 p) 1 n) 2 m) 3 k ∘ fn2 =
          Function.update (Function.update e 0 n) 1 k := by
        funext i; cases i with
        | zero => simp [fn2]
        | succ i => cases i with
          | zero => simp [fn2]
          | succ i => simp [fn2, e']
      rw [heq]; rfl
  refine ⟨F, hF_mem, fun n => ?_, fun n m hnm => ?_⟩
  · have hsw_sat : ∀ m : M,
        Sat S (renFm sw01 id φ) (Function.update (Function.update e 1 n) 0 m) s ↔
          Sat S φ (Function.update (Function.update e 0 n) 1 m) s := by
      intro m
      rw [sat_ren S hsw01 Function.injective_id]
      have heq : Function.update (Function.update e 1 n) 0 m ∘ sw01 =
          Function.update (Function.update e 0 n) 1 m := by
        funext i; cases i with
        | zero => simp [sw01]
        | succ i => cases i with
          | zero => simp [sw01]
          | succ i => simp [sw01]
      rw [heq]; rfl
    obtain ⟨m, hm, hmin⟩ := model_least hM (renFm sw01 id φ) (Function.update e 1 n) s hs (by
      obtain ⟨m, hm⟩ := hex n; exact ⟨m, (hsw_sat m).mpr hm⟩)
    have hmem : pair n m ∈ F := (hF_iff (pair n m)).mpr ⟨n, m, rfl, (hsw_sat m).mp hm,
      fun k hk hφk => hmin k hk ((hsw_sat k).mpr hφk)⟩
    refine ⟨m, hmem, fun m' hm' => ?_⟩
    obtain ⟨n', m'', heq, hφ', hmin'⟩ := (hF_iff (pair n m')).mp hm'
    obtain ⟨rfl, rfl⟩ := hpinj heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmin m' hlt ((hsw_sat m').mpr hφ')
    · exact hmin' m hgt ((hsw_sat m).mp hm)
  · obtain ⟨n', m', heq, hφ', _⟩ := (hF_iff (pair n m)).mp hnm
    obtain ⟨rfl, rfl⟩ := hpinj heq
    exact hφ'

private lemma main_proof :
    IsModel (Set.univ : Set (Set ℕ)) ∧
    ∀ (M : Type) [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M] (S : Set (Set M)), IsModel S →
      NumberChoice S ∧ (SetChoice S ↔ SetCollection S) ∧ (DefinablyWellOrdered S → SetChoice S) := by
  constructor
  · refine ⟨Nat.zero_le, fun a b h => Nat.succ_le_of_lt h, fun X _ h0 hs n => ?_, fun _ _ _ _ => Set.mem_univ _⟩
    induction n with
    | zero => exact h0
    | succ n ih => exact hs n ih
  · intro M _ _ _ S hM
    have hNC : NumberChoice S := numberChoice_of_model hM
    obtain ⟨h0, hdisc, _, hcomp⟩ := hM
    have hpinj : ∀ {a b c d : M}, pair a b = pair c d → a = c ∧ b = d := pair_inj h0 hdisc
    refine ⟨hNC, ?_, ?_⟩
    · constructor
      · intro hSC φ e s hs hex
        obtain ⟨Y, hY, hsat⟩ := hSC φ e s hs hex
        exact ⟨Y, hY, fun n => ⟨n, hsat n⟩⟩
      · intro hColl φ e s hs hex
        obtain ⟨Z, hZ, hZsat⟩ := hColl φ e s hs hex
        let eθ : ℕ → M := fun i => match i with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | i + 4 => e i
        let sθ : ℕ → Set M := fun i => match i with | 0 => Z | 1 => Z | 2 => Z | 3 => Z | i + 4 => s i
        have hsθ : ∀ i, sθ i ∈ S := fun i => by
          cases i with | zero => exact hZ | succ i => cases i with
            | zero => exact hZ | succ i => cases i with
              | zero => exact hZ | succ i => cases i with
                | zero => exact hZ | succ i => exact hs i
        let fnφ : ℕ → ℕ := fun i => if i = 0 then 0 else i + 4
        have hfnφ : Function.Injective fnφ := fun i j h => by
          dsimp [fnφ] at h; split_ifs at h <;> omega
        let θ' : Fm := substSecFm 4 0 1 (renFm fnφ (· + 4) φ)
        have hsat_θ' : ∀ n k : M,
            Sat S θ' (Function.update (Function.update eθ 0 n) 1 k) sθ ↔
              Sat S φ (Function.update e 0 n) (Function.update s 0 (sec Z k)) := by
          intro n k
          have hsub : ∀ (ψ : Fm) (ee : ℕ → M) (ss : ℕ → Set M),
              Sat S (substSecFm 4 0 1 (renFm fnφ (· + 4) ψ)) ee ss ↔
              Sat S (renFm fnφ (· + 4) ψ) ee (Function.update ss 4 (sec (ss 0) (ee 1))) := by
            intro ψ; induction ψ with
            | eq a b => intro _ _; simp [renFm, substSecFm, Sat]
            | lt a b => intro _ _; simp [renFm, substSecFm, Sat]
            | mem a X =>
              intro _ _; simp only [renFm, substSecFm]
              by_cases hX : X = 0
              · subst hX; simp [Sat, pairTm_val, sec, Tm.val]
              · simp [hX, Sat]
            | not ψ ih => intro ee ss; simp [renFm, substSecFm, Sat, ih]
            | and ψ1 ψ2 ih1 ih2 => intro ee ss; simp [renFm, substSecFm, Sat, ih1, ih2]
            | imp ψ1 ψ2 ih1 ih2 => intro ee ss; simp [renFm, substSecFm, Sat, ih1, ih2]
            | allN i ψ ih =>
              intro ee ss; simp only [renFm, substSecFm, Sat]
              refine forall_congr' fun a => ?_
              rw [ih]
              have hne : (1 : ℕ) ≠ fnφ i := by
                change (1 : ℕ) ≠ if i = 0 then 0 else i + 4
                split_ifs <;> omega
              simp [Function.update_of_ne hne]
            | exN i ψ ih =>
              intro ee ss; simp only [renFm, substSecFm, Sat]
              refine exists_congr fun a => ?_
              rw [ih]
              have hne : (1 : ℕ) ≠ fnφ i := by
                change (1 : ℕ) ≠ if i = 0 then 0 else i + 4
                split_ifs <;> omega
              simp [Function.update_of_ne hne]
            | allS i ψ ih =>
              intro ee ss; simp only [renFm, substSecFm, Sat]
              refine forall_congr' fun X => imp_congr_right fun _ => ?_
              by_cases hi : i = 0
              · subst hi; simp [Function.update_idem]
              · simp only [show ¬ (i + 4 = 4) by omega, ↓reduceIte]
                rw [ih, Function.update_of_ne (by omega : (0 : ℕ) ≠ i + 4),
                  Function.update_comm (by omega : i + 4 ≠ 4)]
            | exS i ψ ih =>
              intro ee ss; simp only [renFm, substSecFm, Sat]
              refine exists_congr fun X => and_congr_right fun _ => ?_
              by_cases hi : i = 0
              · subst hi; simp [Function.update_idem]
              · simp only [show ¬ (i + 4 = 4) by omega, ↓reduceIte]
                rw [ih, Function.update_of_ne (by omega : (0 : ℕ) ≠ i + 4),
                  Function.update_comm (by omega : i + 4 ≠ 4)]
          rw [hsub, sat_ren S hfnφ (fun i j h => by omega)]
          have heqE : (Function.update (Function.update eθ 0 n) 1 k) ∘ fnφ = Function.update e 0 n := by
            funext i; cases i with
            | zero => simp [fnφ]
            | succ i => simp [fnφ, eθ]
          have heqS : Function.update sθ 4 (sec (sθ 0) (Function.update (Function.update eθ 0 n) 1 k 1)) ∘ (· + 4) =
              Function.update s 0 (sec Z k) := by
            funext i; cases i with
            | zero => simp [sθ]
            | succ i => simp [sθ]
          rw [heqE, heqS]
        obtain ⟨F, hF, hFuniq, hFsat⟩ := hNC θ' eθ sθ hsθ fun n => by
          obtain ⟨k, hk⟩ := hZsat n
          exact ⟨k, (hsat_θ' n k).mpr hk⟩
        let eY : ℕ → M := fun _ => 0
        let sY : ℕ → Set M := fun i => match i with | 0 => F | 1 => Z | _ => F
        have hsY : ∀ i, sY i ∈ S := fun i => by cases i with | zero => exact hF | succ i => cases i with | zero => exact hZ | succ i => exact hF
        let ψY : Fm := .exN 1 (.exN 2 (.and (.eq (.var 0) (pairTm (.var 1) (.var 2)))
          (.exN 3 (.and (.mem (pairTm (.var 1) (.var 3)) 0) (.mem (pairTm (.var 3) (.var 2)) 1)))))
        let Y : Set M := {p | Sat S ψY (Function.update eY 0 p) sY}
        have hY_mem : Y ∈ S := hcomp ψY eY sY hsY
        refine ⟨Y, hY_mem, fun n => ?_⟩
        obtain ⟨k, hkF, hkU⟩ := hFuniq n
        have hsec_eq : sec Y n = sec Z k := by
          ext x
          change Sat S ψY (Function.update eY 0 (pair n x)) sY ↔ pair k x ∈ Z
          simp only [ψY, Sat, Tm.val, pairTm_val, sY, Function.update_self,
            Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
            Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
            Function.update_of_ne (by decide : (1 : ℕ) ≠ 2),
            Function.update_of_ne (by decide : (1 : ℕ) ≠ 3),
            Function.update_of_ne (by decide : (2 : ℕ) ≠ 3)]
          constructor
          · rintro ⟨n', x', heq, k', hk'F, hk'Z⟩
            obtain ⟨rfl, rfl⟩ := hpinj heq
            have hk'eq : k' = k := hkU k' hk'F
            rwa [← hk'eq]
          · intro hkx
            exact ⟨n, x, rfl, k, hkF, hkx⟩
        rw [hsec_eq]
        exact (hsat_θ' n k).mp (hFsat n k hkF)
    · rintro ⟨ω, e₀, s₀, hs₀, hwo⟩ φ e s hs hex
      let fnφ : ℕ → ℕ := fun i => if i = 0 then 1 else 2 * i + 4
      let fnω : ℕ → ℕ := fun i => 2 * i + 5
      let fsφ : ℕ → ℕ := fun i => if i = 0 then 0 else 2 * i + 2
      let fsφ' : ℕ → ℕ := fun i => if i = 0 then 1 else 2 * i + 2
      let fsω : ℕ → ℕ := fun i => if i = 0 then 0 else if i = 1 then 1 else 2 * i + 1
      have hfnφ : Function.Injective fnφ := fun i j h => by dsimp [fnφ] at h; split_ifs at h <;> omega
      have hfnω : Function.Injective fnω := fun i j h => by dsimp [fnω] at h; omega
      have hfsφ : Function.Injective fsφ := fun i j h => by dsimp [fsφ] at h; split_ifs at h <;> omega
      have hfsφ' : Function.Injective fsφ' := fun i j h => by dsimp [fsφ'] at h; split_ifs at h <;> omega
      have hfsω : Function.Injective fsω := fun i j h => by dsimp [fsω] at h; split_ifs at h <;> omega
      let eP : ℕ → M := fun i =>
        if i < 4 then 0
        else if i % 2 = 0 then e ((i - 4) / 2)
        else e₀ ((i - 5) / 2)
      -- Ensure sP' i ∈ S for all i by picking an existing element of S
      obtain ⟨X0, hX0, _⟩ := hex 0
      let sP' : ℕ → Set M := fun i =>
        if i < 4 then X0
        else if i % 2 = 0 then s ((i - 2) / 2)
        else s₀ ((i - 1) / 2)
      have hsP' : ∀ i, sP' i ∈ S := fun i => by
        dsimp [sP']; split_ifs
        · exact hX0
        · exact hs _
        · exact hs₀ _
      let ψ : Fm := .exN 1 (.exN 2 (.and (.eq (.var 0) (pairTm (.var 1) (.var 2)))
        (.exS 0 (.and (.and (renFm fnφ fsφ φ) (.allS 1 (.imp (renFm fnφ fsφ' φ) (renFm fnω fsω ω)))) (.mem (.var 2) 0)))))
      let Y : Set M := {p | Sat S ψ (Function.update eP 0 p) sP'}
      have hY_mem : Y ∈ S := hcomp ψ eP sP' hsP'
      refine ⟨Y, hY_mem, fun n => ?_⟩
      obtain ⟨Xn, ⟨hXnS, hXnφ, hXnmin⟩, hXnU⟩ := hwo φ (Function.update e 0 n) s hs (hex n)
      have hsec_eq : sec Y n = Xn := by
        ext x
        change Sat S ψ (Function.update eP 0 (pair n x)) sP' ↔ x ∈ Xn
        simp only [ψ, Sat, Tm.val, pairTm_val, Function.update_self,
          Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
          Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)]
        have heq_φ : ∀ p X Y',
            Function.update (Function.update (Function.update eP 0 p) 1 n) 2 x ∘ fnφ = Function.update e 0 n ∧
            Function.update (Function.update sP' 0 X) 1 Y' ∘ fsφ' = Function.update s 0 Y' ∧
            Function.update sP' 0 X ∘ fsφ = Function.update s 0 X ∧
            Function.update (Function.update sP' 0 X) 1 Y' ∘ fsω = Function.update (Function.update s₀ 0 X) 1 Y' ∧
            Function.update (Function.update (Function.update eP 0 p) 1 n) 2 x ∘ fnω = e₀ := by
          intro p X Y'
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · funext i; cases i with
            | zero => simp [fnφ]
            | succ i =>
              dsimp [Function.comp_apply, fnφ]
              have h1 : 2 * (i + 1) + 4 ≠ 2 := by omega
              have h2 : 2 * (i + 1) + 4 ≠ 1 := by omega
              have h3 : 2 * (i + 1) + 4 ≠ 0 := by omega
              rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
              simp [eP, show ¬ (2 * (i + 1) + 4 < 4) by omega, show (2 * (i + 1) + 4) % 2 = 0 by omega]
          · funext i; cases i with
            | zero => simp [fsφ']
            | succ i =>
              dsimp [Function.comp_apply, fsφ']
              rw [Function.update_of_ne (by omega : 2 * (i + 1) + 2 ≠ 1),
                Function.update_of_ne (by omega : 2 * (i + 1) + 2 ≠ 0)]
              simp [sP', show ¬ (2 * (i + 1) + 2 < 4) by omega, show (2 * (i + 1) + 2) % 2 = 0 by omega]
          · funext i; cases i with
            | zero => simp [fsφ]
            | succ i =>
              dsimp [Function.comp_apply, fsφ]
              rw [Function.update_of_ne (by omega : 2 * (i + 1) + 2 ≠ 0)]
              simp [sP', show ¬ (2 * (i + 1) + 2 < 4) by omega, show (2 * (i + 1) + 2) % 2 = 0 by omega]
          · funext i; cases i with
            | zero => simp [fsω]
            | succ i => cases i with
              | zero => simp [fsω]
              | succ i =>
                dsimp [Function.comp_apply, fsω]
                rw [Function.update_of_ne (by omega : 2 * (i + 2) + 1 ≠ 1),
                  Function.update_of_ne (by omega : 2 * (i + 2) + 1 ≠ 0)]
                simp [sP', show ¬ (2 * (i + 2) + 1 < 4) by omega]
          · funext i
            dsimp [Function.comp_apply, fnω]
            rw [Function.update_of_ne (by omega : 2 * i + 5 ≠ 2),
              Function.update_of_ne (by omega : 2 * i + 5 ≠ 1),
              Function.update_of_ne (by omega : 2 * i + 5 ≠ 0)]
            simp [eP, show ¬ (2 * i + 5 < 4) by omega]
        constructor
        · rintro ⟨n', x', heq, X, hXS, ⟨hXφ, hXmin⟩, hxX⟩
          obtain ⟨rfl, rfl⟩ := hpinj heq
          rw [sat_ren S hfnφ hfsφ, (heq_φ (pair n x) X X).1, (heq_φ (pair n x) X X).2.2.1] at hXφ
          have hX_eq : X = Xn := hXnU X ⟨hXS, hXφ, fun X' hX'S hX'φ => by
            have := hXmin X' hX'S (by
              rw [sat_ren S hfnφ hfsφ', (heq_φ (pair n x) X X').1, (heq_φ (pair n x) X X').2.1]
              exact hX'φ)
            rw [sat_ren S hfnω hfsω, (heq_φ (pair n x) X X').2.2.2.2, (heq_φ (pair n x) X X').2.2.2.1] at this
            exact this⟩
          rwa [← hX_eq]
        · intro hxXn
          refine ⟨n, x, rfl, Xn, hXnS, ⟨?_, ?_⟩, hxXn⟩
          · rw [sat_ren S hfnφ hfsφ, (heq_φ (pair n x) Xn Xn).1, (heq_φ (pair n x) Xn Xn).2.2.1]
            exact hXnφ
          · intro X' hX'S hX'φ
            rw [sat_ren S hfnφ hfsφ', (heq_φ (pair n x) Xn X').1, (heq_φ (pair n x) Xn X').2.1] at hX'φ
            rw [sat_ren S hfnω hfsω, (heq_φ (pair n x) Xn X').2.2.2.2, (heq_φ (pair n x) Xn X').2.2.2.1]
            exact hXnmin X' hX'S hX'φ
      rw [hsec_eq]
      exact hXnφ

end MO443990

theorem OMA.solution : type_of% @OMA.S_mo_443990.main := MO443990.main_proof
