import OMAStatements.S_mo_336155
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Basic

namespace MO336155Proof

open OMA.S_mo_336155

section UltraField

private def mkU (U : Ultrafilter Primes) (f : ∀ p : Primes, ZMod p.1) : UltraFp U :=
  Quotient.mk (ultraSetoid U) f

private local instance instZeroUltra (U : Ultrafilter Primes) : Zero (UltraFp U) :=
  ⟨mkU U (fun _ => 0)⟩

private local instance instOneUltra (U : Ultrafilter Primes) : One (UltraFp U) :=
  ⟨mkU U (fun _ => 1)⟩

private local instance instAddUltra (U : Ultrafilter Primes) : Add (UltraFp U) :=
  ⟨Quotient.lift₂ (fun f g => mkU U (fun p => f p + g p)) (fun _ _ _ _ h1 h2 =>
    Quotient.sound (Filter.mem_of_superset (Filter.inter_mem h1 h2)
      (fun p ⟨hp1, hp2⟩ => by dsimp at hp1 hp2 ⊢; rw [hp1, hp2])))⟩

private local instance instNegUltra (U : Ultrafilter Primes) : Neg (UltraFp U) :=
  ⟨Quotient.lift (fun f => mkU U (fun p => -f p)) (fun _ _ h =>
    Quotient.sound (Filter.mem_of_superset h (fun p hp => by dsimp at hp ⊢; rw [hp])))⟩

private local instance instSubUltra (U : Ultrafilter Primes) : Sub (UltraFp U) :=
  ⟨Quotient.lift₂ (fun f g => mkU U (fun p => f p - g p)) (fun _ _ _ _ h1 h2 =>
    Quotient.sound (Filter.mem_of_superset (Filter.inter_mem h1 h2)
      (fun p ⟨hp1, hp2⟩ => by dsimp at hp1 hp2 ⊢; rw [hp1, hp2])))⟩

private local instance instMulUltra (U : Ultrafilter Primes) : Mul (UltraFp U) :=
  ⟨Quotient.lift₂ (fun f g => mkU U (fun p => f p * g p)) (fun _ _ _ _ h1 h2 =>
    Quotient.sound (Filter.mem_of_superset (Filter.inter_mem h1 h2)
      (fun p ⟨hp1, hp2⟩ => by dsimp at hp1 hp2 ⊢; rw [hp1, hp2])))⟩

private noncomputable local instance instInvUltra (U : Ultrafilter Primes) : Inv (UltraFp U) :=
  ⟨Quotient.lift (fun f => mkU U (fun p => (f p)⁻¹)) (fun _ _ h =>
    Quotient.sound (Filter.mem_of_superset h (fun p hp => by dsimp at hp ⊢; rw [hp])))⟩

private noncomputable def buildField (U : Ultrafilter Primes) : Field (UltraFp U) where
  add_assoc := Quotient.ind (fun _ => Quotient.ind (fun _ => Quotient.ind (fun _ =>
    Quotient.sound (by simp [add_assoc]))))
  zero_add := Quotient.ind (fun _ => Quotient.sound (by simp))
  add_zero := Quotient.ind (fun _ => Quotient.sound (by simp))
  add_comm := Quotient.ind (fun _ => Quotient.ind (fun _ =>
    Quotient.sound (by simp [add_comm])))
  neg_add_cancel := Quotient.ind (fun _ => Quotient.sound (by simp))
  sub_eq_add_neg := Quotient.ind (fun _ => Quotient.ind (fun _ =>
    Quotient.sound (by simp [sub_eq_add_neg])))
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc := Quotient.ind (fun _ => Quotient.ind (fun _ => Quotient.ind (fun _ =>
    Quotient.sound (by simp [mul_assoc]))))
  one_mul := Quotient.ind (fun _ => Quotient.sound (by simp))
  mul_one := Quotient.ind (fun _ => Quotient.sound (by simp))
  mul_comm := Quotient.ind (fun _ => Quotient.ind (fun _ =>
    Quotient.sound (by simp [mul_comm])))
  left_distrib := Quotient.ind (fun _ => Quotient.ind (fun _ => Quotient.ind (fun _ =>
    Quotient.sound (by simp [mul_add]))))
  right_distrib := Quotient.ind (fun _ => Quotient.ind (fun _ => Quotient.ind (fun _ =>
    Quotient.sound (by simp [add_mul]))))
  zero_mul := Quotient.ind (fun _ => Quotient.sound (by simp))
  mul_zero := Quotient.ind (fun _ => Quotient.sound (by simp))
  exists_pair_ne := ⟨0, 1, by
    intro h
    have hmem : {p : Primes | (0 : ZMod p.1) = 1} ∈ (U : Filter Primes) := Quotient.exact h
    have hempty : {p : Primes | (0 : ZMod p.1) = 1} = ∅ := by
      ext p
      have : Fact p.1.Prime := ⟨p.2⟩
      simp [zero_ne_one]
    rw [hempty] at hmem
    exact Ultrafilter.empty_notMem hmem⟩
  inv_zero := Quotient.sound (by
    filter_upwards with p
    have : Fact p.1.Prime := ⟨p.2⟩
    simp)
  mul_inv_cancel := Quotient.ind (fun f hf => by
    have hnot : {p : Primes | f p = 0} ∉ (U : Filter Primes) := fun hmem =>
      hf (Quotient.sound hmem)
    have hne : {p : Primes | f p ≠ 0} ∈ (U : Filter Primes) :=
      (Ultrafilter.compl_mem_iff_notMem.mpr hnot)
    exact Quotient.sound (Filter.mem_of_superset hne (fun p hp => by
      have : Fact p.1.Prime := ⟨p.2⟩
      exact mul_inv_cancel₀ hp)))
  nnqsmul := _
  qsmul := _

end UltraField

private lemma natCast_ultra (U : Ultrafilter Primes) (n : ℕ) :
    @Nat.cast (UltraFp U) (buildField U).toNatCast n =
      Quotient.mk (ultraSetoid U) (fun p => (n : ZMod p.1)) := by
  let _ : Field (UltraFp U) := buildField U
  induction n with
  | zero =>
    rw [Nat.cast_zero]
    exact Quotient.sound (by simp)
  | succ k ih =>
    rw [Nat.cast_succ, ih]
    apply Quotient.sound
    filter_upwards with p
    rw [Nat.cast_succ]

private theorem main_proof :
    ∀ U : Ultrafilter Primes,
      ∃ (_ : Field (UltraFp U)),
        (∀ f g : ∀ p : Primes, ZMod p.1,
          mkUltra U f + mkUltra U g = mkUltra U (fun p => f p + g p) ∧
          mkUltra U f * mkUltra U g = mkUltra U (fun p => f p * g p)) ∧
        (CharZero (UltraFp U) ↔ ∀ p : Primes, ({p} : Set Primes) ∉ (U : Filter Primes)) := by
  intro U
  refine ⟨buildField U, fun _ _ => ⟨rfl, rfl⟩, ?_⟩
  let _ : Field (UltraFp U) := buildField U
  constructor
  · intro hchar p hp
    have h0 : ((p.1 : ℕ) : UltraFp U) = 0 := by
      rw [natCast_ultra]
      exact Quotient.sound (Filter.mem_of_superset hp (fun q hq => by
        rw [Set.mem_singleton_iff.mp hq]
        exact ZMod.natCast_self p.1))
    have hp0 : p.1 = 0 := Nat.cast_eq_zero.mp h0
    exact p.2.ne_zero hp0
  · intro hnonprinc
    have hfin_not : ∀ S : Set Primes, S.Finite → S ∉ (U : Filter Primes) := by
      intro S hS
      refine Set.Finite.induction_on S hS ?_ ?_
      · exact Ultrafilter.empty_notMem
      · intro a s _ _ ih hmem
        rcases (Ultrafilter.union_mem_iff.mp (show ({a} ∪ s) ∈ (U : Filter Primes) from hmem)) with ha | hs
        · exact hnonprinc a ha
        · exact ih hs
    refine charZero_of_inj_zero (fun n hn => ?_)
    by_contra hn0
    rw [natCast_ultra] at hn
    have hmem : {p : Primes | (n : ZMod p.1) = 0} ∈ (U : Filter Primes) := Quotient.exact hn
    have hfin : {p : Primes | (n : ZMod p.1) = 0}.Finite := by
      have hsub : {p : Primes | (n : ZMod p.1) = 0} ⊆
          Subtype.val ⁻¹' {m : ℕ | m ≤ n} := by
        intro p hp
        have hdvd : p.1 ∣ n := (ZMod.natCast_eq_zero_iff n p.1).mp hp
        exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
      exact ((Set.finite_le_nat n).preimage (Subtype.val_injective.injOn)).subset hsub
    exact hfin_not _ hfin hmem

end MO336155Proof

theorem OMA.solution : type_of% @OMA.S_mo_336155.main := MO336155Proof.main_proof
