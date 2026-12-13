import OMAStatements.S_mo_245071
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace MO245071Proof

open OMA.S_mo_245071

private lemma pairExt_ext {K : Type} {z w : PairExt K} (h1 : z.re = w.re) (h2 : z.im = w.im) :
    z = w := by
  cases z; cases w; cases h1; cases h2; rfl

private lemma sq_add_sq_ne_zero {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b : K} (h : a ≠ 0 ∨ b ≠ 0) : a * a + b * b ≠ 0 := by
  have ha : 0 ≤ a * a := mul_self_nonneg a
  have hb : 0 ≤ b * b := mul_self_nonneg b
  rcases h with ha0 | hb0
  · have : 0 < a * a := mul_self_pos.mpr ha0
    linarith
  · have : 0 < b * b := mul_self_pos.mpr hb0
    linarith

section FieldBuild

private local instance instZeroPairExt (K : Type) [Zero K] : Zero (PairExt K) := ⟨⟨0, 0⟩⟩
private local instance instOnePairExt (K : Type) [Zero K] [One K] : One (PairExt K) := ⟨⟨1, 0⟩⟩
private local instance instAddPairExt (K : Type) [Add K] : Add (PairExt K) :=
  ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
private local instance instNegPairExt (K : Type) [Neg K] : Neg (PairExt K) :=
  ⟨fun z => ⟨-z.re, -z.im⟩⟩
private local instance instSubPairExt (K : Type) [Sub K] : Sub (PairExt K) :=
  ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩
private local instance instMulPairExt (K : Type) [Ring K] : Mul (PairExt K) :=
  ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩⟩
private local instance instInvPairExt (K : Type) [Field K] : Inv (PairExt K) :=
  ⟨fun z =>
    let d := z.re * z.re + z.im * z.im
    ⟨z.re / d, -z.im / d⟩⟩

private noncomputable def buildField (K : Type) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : Field (PairExt K) where
  add_assoc a b c := pairExt_ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := pairExt_ext (zero_add _) (zero_add _)
  add_zero a := pairExt_ext (add_zero _) (add_zero _)
  add_comm a b := pairExt_ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel a := pairExt_ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := pairExt_ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := pairExt_ext
    (by change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
        a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re); ring)
    (by change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
        a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im); ring)
  one_mul a := pairExt_ext
    (by change (1 : K) * a.re - 0 * a.im = a.re; ring)
    (by change (1 : K) * a.im + 0 * a.re = a.im; ring)
  mul_one a := pairExt_ext
    (by change a.re * 1 - a.im * 0 = a.re; ring)
    (by change a.re * 0 + a.im * 1 = a.im; ring)
  mul_comm a b := pairExt_ext
    (by change a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im; ring)
    (by change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re; ring)
  left_distrib a b c := pairExt_ext
    (by change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
        (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im); ring)
    (by change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
        (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re); ring)
  right_distrib a b c := pairExt_ext
    (by change (a.re + b.re) * c.re - (a.im + b.im) * c.im =
        (a.re * c.re - a.im * c.im) + (b.re * c.re - b.im * c.im); ring)
    (by change (a.re + b.re) * c.im + (a.im + b.im) * c.re =
        (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re); ring)
  zero_mul a := pairExt_ext
    (by change (0 : K) * a.re - 0 * a.im = 0; ring)
    (by change (0 : K) * a.im + 0 * a.re = 0; ring)
  mul_zero a := pairExt_ext
    (by change a.re * 0 - a.im * 0 = 0; ring)
    (by change a.re * 0 + a.im * 0 = 0; ring)
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg PairExt.re h)⟩
  inv_zero := pairExt_ext (by change (0 : K) / (0 * 0 + 0 * 0) = 0; simp)
    (by change -(0 : K) / (0 * 0 + 0 * 0) = 0; simp)
  mul_inv_cancel z hz := by
    have hne : z.re ≠ 0 ∨ z.im ≠ 0 := by
      by_contra h
      push Not at h
      exact hz (pairExt_ext h.1 h.2)
    have hd : z.re * z.re + z.im * z.im ≠ 0 := sq_add_sq_ne_zero hne
    apply pairExt_ext
    · change z.re * (z.re / (z.re * z.re + z.im * z.im)) -
        z.im * (-z.im / (z.re * z.re + z.im * z.im)) = 1
      rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, mul_neg, sub_neg_eq_add, div_self hd]
    · change z.re * (-z.im / (z.re * z.re + z.im * z.im)) +
        z.im * (z.re / (z.re * z.re + z.im * z.im)) = 0
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
      have h0 : z.re * -z.im + z.im * z.re = 0 := by ring
      rw [h0, zero_div]
  nnqsmul := _
  qsmul := _

end FieldBuild

private theorem main_proof :
    ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      ∃ (_ : Field (PairExt K)),
        (∀ z w : PairExt K,
          z + w = ⟨z.re + w.re, z.im + w.im⟩ ∧
          z * w = ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩) ∧
        (⟨0, 1⟩ : PairExt K) * ⟨0, 1⟩ = -1 ∧
        ((∀ t : K, 0 ≤ t → ∃ s : K, s * s = t) →
          ∀ z : PairExt K, ∃ w : PairExt K, w * w = z) := by
  intro K _ _ _
  refine ⟨buildField K, fun z w => ⟨rfl, rfl⟩, ?_, ?_⟩
  · apply pairExt_ext
    · change (0 : K) * 0 - 1 * 1 = -(1 : K)
      ring
    · change (0 : K) * 1 + 1 * 0 = -(0 : K)
      ring
  · intro hsqrt z
    have hnonneg_norm : 0 ≤ z.re * z.re + z.im * z.im :=
      add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    obtain ⟨r₀, hr₀⟩ := hsqrt (z.re * z.re + z.im * z.im) hnonneg_norm
    let r : K := if 0 ≤ r₀ then r₀ else -r₀
    have hr_nonneg : 0 ≤ r := by
      dsimp [r]
      split_ifs with h
      · exact h
      · linarith
    have hr_sq : r * r = z.re * z.re + z.im * z.im := by
      dsimp [r]
      split_ifs
      · exact hr₀
      · rw [neg_mul_neg]; exact hr₀
    have hle_abs : z.re ≤ r ∧ -z.re ≤ r := by
      have h1 : z.re * z.re ≤ r * r := by
        rw [hr_sq]
        linarith [mul_self_nonneg z.im]
      constructor
      · by_contra hgt
        push Not at hgt
        have : r * r < z.re * z.re := by nlinarith
        linarith
      · by_contra hgt
        push Not at hgt
        have : r * r < (-z.re) * (-z.re) := by nlinarith
        linarith
    have h2pos : (0 : K) < 2 := by norm_num
    have hplus : 0 ≤ (r + z.re) / 2 := div_nonneg (by linarith) h2pos.le
    have hminus : 0 ≤ (r - z.re) / 2 := div_nonneg (by linarith) h2pos.le
    obtain ⟨u₀, hu₀⟩ := hsqrt ((r + z.re) / 2) hplus
    obtain ⟨v₀, hv₀⟩ := hsqrt ((r - z.re) / 2) hminus
    let u : K := if 0 ≤ u₀ then u₀ else -u₀
    let v : K := if 0 ≤ v₀ then v₀ else -v₀
    have hu_nonneg : 0 ≤ u := by dsimp [u]; split_ifs with h <;> linarith
    have hv_nonneg : 0 ≤ v := by dsimp [v]; split_ifs with h <;> linarith
    have hu_sq : u * u = (r + z.re) / 2 := by
      dsimp [u]; split_ifs
      · exact hu₀
      · rw [neg_mul_neg]; exact hu₀
    have hv_sq : v * v = (r - z.re) / 2 := by
      dsimp [v]; split_ifs
      · exact hv₀
      · rw [neg_mul_neg]; exact hv₀
    have hre : u * u - v * v = z.re := by
      rw [hu_sq, hv_sq]
      ring
    have h2uv_sq : (2 * u * v) * (2 * u * v) = z.im * z.im := by
      calc (2 * u * v) * (2 * u * v)
          = 4 * (u * u) * (v * v) := by ring
        _ = 4 * ((r + z.re) / 2) * ((r - z.re) / 2) := by rw [hu_sq, hv_sq]
        _ = r * r - z.re * z.re := by ring
        _ = z.im * z.im := by rw [hr_sq]; ring
    have h2uv_nonneg : 0 ≤ 2 * u * v := by nlinarith
    by_cases him : 0 ≤ z.im
    · have him_eq : 2 * u * v = z.im := by
        have hfact : (2 * u * v - z.im) * (2 * u * v + z.im) = 0 := by linarith
        rcases mul_eq_zero.mp hfact with h1 | h2
        · linarith
        · linarith
      refine ⟨⟨u, v⟩, pairExt_ext ?_ ?_⟩
      · exact hre
      · change u * v + v * u = z.im
        linarith
    · have him_eq : 2 * u * v = -z.im := by
        have hfact : (2 * u * v + z.im) * (2 * u * v - z.im) = 0 := by linarith
        rcases mul_eq_zero.mp hfact with h1 | h2
        · linarith
        · linarith
      refine ⟨⟨u, -v⟩, pairExt_ext ?_ ?_⟩
      · change u * u - (-v) * (-v) = z.re
        rw [neg_mul_neg]
        exact hre
      · change u * (-v) + (-v) * u = z.im
        linarith

end MO245071Proof

theorem OMA.solution : type_of% @OMA.S_mo_245071.main := MO245071Proof.main_proof
