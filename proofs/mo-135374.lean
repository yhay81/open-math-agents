import OMAStatements.S_mo_135374
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace OMA.P_mo_135374

private lemma sum_map_flatMap {α β : Type*} (l : List α) (g : α → List β) (h : β → ℤ) :
    ((l.flatMap g).map h).sum = (l.map fun a => ((g a).map h).sum).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma list_sum_finRange {n : ℕ} (f : Fin n → ℤ) :
    ((List.finRange n).map f).sum = ∑ k : Fin n, f k := by
  have h1 : (Finset.univ : Finset (Fin n)).val = (List.finRange n : Multiset (Fin n)) := by
    rw [Fin.univ_def]
  change ((List.finRange n : Multiset (Fin n)).map f).sum = (Finset.univ.val.map f).sum
  rw [h1]

end OMA.P_mo_135374

theorem OMA.solution : type_of% @OMA.S_mo_135374.main := by
  constructor
  · intro g
    have hzero : OMA.S_mo_135374.boundaryMap (OMA.S_mo_135374.orientableWord g) = 0 := by
      ext f
      change ((OMA.S_mo_135374.orientableWord g).map
        (fun p => if p.2 then f p.1 else -f p.1)).sum = 0
      unfold OMA.S_mo_135374.orientableWord
      rw [OMA.P_mo_135374.sum_map_flatMap]
      have hchunk : ∀ k : Fin g,
          (([(⟨2 * k.1, by omega⟩, true), (⟨2 * k.1 + 1, by omega⟩, true),
             (⟨2 * k.1, by omega⟩, false), (⟨2 * k.1 + 1, by omega⟩, false)] :
              List (Fin (2 * g) × Bool)).map
            (fun p => if p.2 then f p.1 else -f p.1)).sum = 0 := by
        intro k
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte,
          Bool.false_eq_true]
        omega
      have hmap : ((List.finRange g).map fun k : Fin g =>
          (([(⟨2 * k.1, by omega⟩, true), (⟨2 * k.1 + 1, by omega⟩, true),
             (⟨2 * k.1, by omega⟩, false), (⟨2 * k.1 + 1, by omega⟩, false)] :
              List (Fin (2 * g) × Bool)).map
            (fun p => if p.2 then f p.1 else -f p.1)).sum) =
          (List.finRange g).map fun _ => (0 : ℤ) :=
        List.map_congr_left fun k _ => hchunk k
      rw [hmap]
      simp
    refine ⟨hzero, ?_, ?_⟩
    · refine ⟨{
        toFun := fun x => x.1
        invFun := fun f => ⟨f, by simp [hzero]⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }⟩
    · have hrange : (OMA.S_mo_135374.boundaryMap (OMA.S_mo_135374.orientableWord g)).range = ⊥ := by
        rw [hzero]; simp
      let φ : (ℤ ⧸ (OMA.S_mo_135374.boundaryMap (OMA.S_mo_135374.orientableWord g)).range) →+ ℤ :=
        QuotientAddGroup.lift _ (AddMonoidHom.id ℤ) fun x hx => by
          rw [hrange] at hx
          exact hx
      refine ⟨AddEquiv.ofBijective φ ⟨?_, ?_⟩⟩
      · intro a b hab
        induction a using QuotientAddGroup.induction_on with
        | H x =>
          induction b using QuotientAddGroup.induction_on with
          | H y =>
            have hxy : x = y := hab
            rw [hxy]
      · intro y
        exact ⟨QuotientAddGroup.mk y, rfl⟩
  · intro m
    have hform : ∀ f : Fin (m + 1) → ℤ,
        OMA.S_mo_135374.boundaryMap (OMA.S_mo_135374.nonOrientableWord m) f =
          2 * ∑ k : Fin (m + 1), f k := by
      intro f
      change ((OMA.S_mo_135374.nonOrientableWord m).map
        (fun p => if p.2 then f p.1 else -f p.1)).sum = 2 * ∑ k : Fin (m + 1), f k
      unfold OMA.S_mo_135374.nonOrientableWord
      rw [OMA.P_mo_135374.sum_map_flatMap]
      have hchunk : ∀ k : Fin (m + 1),
          (([(k, true), (k, true)] : List (Fin (m + 1) × Bool)).map
            (fun p => if p.2 then f p.1 else -f p.1)).sum = 2 * f k := by
        intro k
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte]
        omega
      have hmap : ((List.finRange (m + 1)).map fun k : Fin (m + 1) =>
          (([(k, true), (k, true)] : List (Fin (m + 1) × Bool)).map
            (fun p => if p.2 then f p.1 else -f p.1)).sum) =
          (List.finRange (m + 1)).map fun k => 2 * f k :=
        List.map_congr_left fun k _ => hchunk k
      rw [hmap, OMA.P_mo_135374.list_sum_finRange, Finset.mul_sum]
    refine ⟨hform, ?_, ?_⟩
    · refine ⟨{
        toFun := fun x => Fin.tail x.1
        invFun := fun g => ⟨Fin.cons (-∑ i : Fin m, g i) g, by
          change OMA.S_mo_135374.boundaryMap (OMA.S_mo_135374.nonOrientableWord m)
            (Fin.cons (-∑ i : Fin m, g i) g) = 0
          rw [hform, Fin.sum_univ_succ]
          simp⟩
        left_inv := fun ⟨f, hf⟩ => by
          apply Subtype.ext
          have hsum0 : ∑ k : Fin (m + 1), f k = 0 := by
            have h2 : 2 * ∑ k : Fin (m + 1), f k = 0 := by
              rw [← hform f]; exact hf
            omega
          rw [Fin.sum_univ_succ] at hsum0
          have hf0 : f 0 = -∑ i : Fin m, f i.succ := by omega
          ext k
          refine Fin.cases ?_ (fun i => by simp [Fin.tail]) k
          simpa [Fin.tail] using hf0.symm
        right_inv := fun g => by
          ext i
          simp [Fin.tail]
        map_add' := fun _ _ => rfl }⟩
    · have hrange_iff : ∀ n : ℤ,
          n ∈ (OMA.S_mo_135374.boundaryMap (OMA.S_mo_135374.nonOrientableWord m)).range ↔
            ∃ k : ℤ, 2 * k = n := by
        intro n
        constructor
        · rintro ⟨f, rfl⟩
          exact ⟨∑ k : Fin (m + 1), f k, (hform f).symm⟩
        · rintro ⟨k, rfl⟩
          refine ⟨Fin.cons k 0, ?_⟩
          rw [hform, Fin.sum_univ_succ]
          simp
      let φ : (ℤ ⧸ (OMA.S_mo_135374.boundaryMap (OMA.S_mo_135374.nonOrientableWord m)).range) →+
          ZMod 2 :=
        QuotientAddGroup.lift _ (Int.castAddHom (ZMod 2)) fun x hx => by
          rcases (hrange_iff x).mp hx with ⟨k, rfl⟩
          change ((2 * k : ℤ) : ZMod 2) = 0
          push_cast
          have h2 : (2 : ZMod 2) = 0 := rfl
          rw [h2, zero_mul]
      refine ⟨AddEquiv.ofBijective φ ⟨?_, ?_⟩⟩
      · intro a b hab
        induction a using QuotientAddGroup.induction_on with
        | H x =>
          induction b using QuotientAddGroup.induction_on with
          | H y =>
            rw [QuotientAddGroup.eq]
            rw [hrange_iff]
            have hcast : ((y - x : ℤ) : ZMod 2) = 0 := by
              have hxy : (x : ZMod 2) = (y : ZMod 2) := hab
              push_cast
              rw [hxy, sub_self]
            have hdvd : (2 : ℤ) ∣ (y - x) := (ZMod.intCast_zmod_eq_zero_iff_dvd (y - x) 2).mp hcast
            rcases hdvd with ⟨k, hk⟩
            refine ⟨k, ?_⟩
            omega
      · intro z
        fin_cases z
        · exact ⟨QuotientAddGroup.mk 0, rfl⟩
        · exact ⟨QuotientAddGroup.mk 1, rfl⟩
