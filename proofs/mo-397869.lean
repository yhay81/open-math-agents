import OMAStatements.S_mo_397869
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Ideal.Prod
import Mathlib.GroupTheory.Index

/-!
Disproof of `mo-397869` using the counterexample `A = B × ℚ`, where
`B = 𝔽₂[x, y] / (x², xy, y²)` is an 8-element commutative ring.
-/

open OMA.S_mo_397869

namespace OMA_Helpers

/-- The 8-element commutative ring `𝔽₂[x, y] / (x², xy, y²)`. -/
structure B where
  c0 : ZMod 2
  c1 : ZMod 2
  c2 : ZMod 2
  deriving DecidableEq

theorem B.ext {x y : B} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) : x = y := by
  cases x; cases y; simp_all

instance : Zero B := ⟨⟨0, 0, 0⟩⟩
instance : One B := ⟨⟨1, 0, 0⟩⟩
instance : Add B := ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩⟩
instance : Neg B := ⟨fun x => ⟨-x.c0, -x.c1, -x.c2⟩⟩
instance : Sub B := ⟨fun x y => ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2⟩⟩
instance : Mul B := ⟨fun x y => ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0, x.c0 * y.c2 + x.c2 * y.c0⟩⟩

@[simp] theorem B.zero_c0 : (0 : B).c0 = 0 := rfl
@[simp] theorem B.zero_c1 : (0 : B).c1 = 0 := rfl
@[simp] theorem B.zero_c2 : (0 : B).c2 = 0 := rfl
@[simp] theorem B.one_c0 : (1 : B).c0 = 1 := rfl
@[simp] theorem B.one_c1 : (1 : B).c1 = 0 := rfl
@[simp] theorem B.one_c2 : (1 : B).c2 = 0 := rfl
@[simp] theorem B.add_c0 (x y : B) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] theorem B.add_c1 (x y : B) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] theorem B.add_c2 (x y : B) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] theorem B.neg_c0 (x : B) : (-x).c0 = -x.c0 := rfl
@[simp] theorem B.neg_c1 (x : B) : (-x).c1 = -x.c1 := rfl
@[simp] theorem B.neg_c2 (x : B) : (-x).c2 = -x.c2 := rfl
@[simp] theorem B.sub_c0 (x y : B) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] theorem B.sub_c1 (x y : B) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] theorem B.sub_c2 (x y : B) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] theorem B.mul_c0 (x y : B) : (x * y).c0 = x.c0 * y.c0 := rfl
@[simp] theorem B.mul_c1 (x y : B) : (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 := rfl
@[simp] theorem B.mul_c2 (x y : B) : (x * y).c2 = x.c0 * y.c2 + x.c2 * y.c0 := rfl

instance : CommRing B where
  add_assoc a b c := B.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := B.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero a := B.ext (add_zero _) (add_zero _) (add_zero _)
  add_comm a b := B.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  neg_add_cancel a := B.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := B.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := B.ext (by simp; ring) (by simp; ring) (by simp; ring)
  one_mul a := B.ext (by simp) (by simp) (by simp)
  mul_one a := B.ext (by simp) (by simp) (by simp)
  left_distrib a b c := B.ext (by simp; ring) (by simp; ring) (by simp; ring)
  right_distrib a b c := B.ext (by simp; ring) (by simp; ring) (by simp; ring)
  zero_mul a := B.ext (by simp) (by simp) (by simp)
  mul_zero a := B.ext (by simp) (by simp) (by simp)
  mul_comm a b := B.ext (by simp; ring) (by simp; ring) (by simp; ring)

def equivB : (ZMod 2 × ZMod 2 × ZMod 2) ≃ B where
  toFun p := ⟨p.1, p.2.1, p.2.2⟩
  invFun b := (b.c0, b.c1, b.c2)
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype B := Fintype.ofEquiv _ equivB

abbrev A := B × ℚ

instance : IsArtinianRing A := by
  rw [isArtinianRing_iff, isArtinian_iff]
  have hB : WellFoundedLT (Ideal B) := inferInstance
  have hQ : WellFoundedLT (Ideal ℚ) := inferInstance
  have hprod : WellFoundedLT (Ideal B × Ideal ℚ) := inferInstance
  exact (Ideal.idealProdEquiv (R := B) (S := ℚ)).toOrderEmbedding.wellFoundedLT.wf

instance : Infinite A :=
  Infinite.of_injective (fun q : ℚ => ((0 : B), q)) (fun _ _ h => congrArg Prod.snd h)

/-- First inclusion `𝔽₂^(n+1) → 𝔽₂^(n+2)` sending `v` to `(v, 0)`. -/
def iota1 (n : ℕ) (v : Fin (n + 1) → ZMod 2) (i : Fin (n + 2)) : ZMod 2 :=
  if h : i.val < n + 1 then v ⟨i.val, h⟩ else 0

/-- Second inclusion `𝔽₂^(n+1) → 𝔽₂^(n+2)` sending `v` to `(0, v)`. -/
def iota2 (n : ℕ) (v : Fin (n + 1) → ZMod 2) (i : Fin (n + 2)) : ZMod 2 :=
  if h : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0

theorem iota1_zero (n : ℕ) : iota1 n 0 = 0 := by
  ext i; simp [iota1]

theorem iota2_zero (n : ℕ) : iota2 n 0 = 0 := by
  ext i; simp [iota2]

theorem iota1_add (n : ℕ) (u v : Fin (n + 1) → ZMod 2) :
    iota1 n (u + v) = iota1 n u + iota1 n v := by
  ext i; simp only [iota1, Pi.add_apply]; split_ifs <;> simp

theorem iota2_add (n : ℕ) (u v : Fin (n + 1) → ZMod 2) :
    iota2 n (u + v) = iota2 n u + iota2 n v := by
  ext i; simp only [iota2, Pi.add_apply]; split_ifs <;> simp

theorem iota1_smul (n : ℕ) (c : ZMod 2) (v : Fin (n + 1) → ZMod 2) :
    iota1 n (c • v) = c • iota1 n v := by
  ext i; simp only [iota1, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

theorem iota2_smul (n : ℕ) (c : ZMod 2) (v : Fin (n + 1) → ZMod 2) :
    iota2 n (c • v) = c • iota2 n v := by
  ext i; simp only [iota2, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- The Kronecker preprojective module `KMod n` of dimension `2n + 3` over `𝔽₂`. -/
structure KMod (n : ℕ) where
  fst : Fin (n + 1) → ZMod 2
  snd : Fin (n + 2) → ZMod 2

theorem KMod.ext {n : ℕ} {x y : KMod n} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; simp_all

instance (n : ℕ) : Zero (KMod n) := ⟨⟨0, 0⟩⟩
instance (n : ℕ) : Add (KMod n) := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance (n : ℕ) : Neg (KMod n) := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
instance (n : ℕ) : Sub (KMod n) := ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

@[simp] theorem KMod.zero_fst (n : ℕ) : (0 : KMod n).fst = 0 := rfl
@[simp] theorem KMod.zero_snd (n : ℕ) : (0 : KMod n).snd = 0 := rfl
@[simp] theorem KMod.add_fst {n : ℕ} (x y : KMod n) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem KMod.add_snd {n : ℕ} (x y : KMod n) : (x + y).snd = x.snd + y.snd := rfl

instance (n : ℕ) : AddCommGroup (KMod n) where
  add_assoc a b c := KMod.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := KMod.ext (zero_add _) (zero_add _)
  add_zero a := KMod.ext (add_zero _) (add_zero _)
  add_comm a b := KMod.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel a := KMod.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := KMod.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

def equivKMod (n : ℕ) : ((Fin (n + 1) → ZMod 2) × (Fin (n + 2) → ZMod 2)) ≃ KMod n where
  toFun p := ⟨p.1, p.2⟩
  invFun m := (m.fst, m.snd)
  left_inv _ := rfl
  right_inv _ := rfl

instance (n : ℕ) : Fintype (KMod n) := Fintype.ofEquiv _ (equivKMod n)

instance (n : ℕ) : SMul A (KMod n) where
  smul a m := ⟨a.1.c0 • m.fst, a.1.c0 • m.snd + a.1.c1 • iota1 n m.fst + a.1.c2 • iota2 n m.fst⟩

@[simp] theorem KMod.smul_fst {n : ℕ} (a : A) (m : KMod n) :
    (a • m).fst = a.1.c0 • m.fst := rfl

@[simp] theorem KMod.smul_snd {n : ℕ} (a : A) (m : KMod n) :
    (a • m).snd = a.1.c0 • m.snd + a.1.c1 • iota1 n m.fst + a.1.c2 • iota2 n m.fst := rfl

instance (n : ℕ) : Module A (KMod n) where
  one_smul m := KMod.ext (by simp) (by simp)
  mul_smul a b m := by
    apply KMod.ext
    · simp [mul_smul]
    · simp only [KMod.smul_snd, KMod.smul_fst, Prod.fst_mul, B.mul_c0, B.mul_c1, B.mul_c2,
        iota1_smul, iota2_smul]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  smul_zero a := KMod.ext (by simp) (by simp [iota1_zero, iota2_zero])
  smul_add a m₁ m₂ := by
    apply KMod.ext
    · simp [smul_add]
    · simp only [KMod.smul_snd, KMod.add_snd, KMod.add_fst, iota1_add, iota2_add]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  add_smul a b m := by
    apply KMod.ext
    · simp [add_smul]
    · simp only [KMod.smul_snd, KMod.add_snd, Prod.fst_add, B.add_c0, B.add_c1, B.add_c2]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  zero_smul m := KMod.ext (by simp) (by simp)

instance (n : ℕ) : Module.Finite A (KMod n) := Module.Finite.of_finite

def xA : A := (⟨0, 1, 0⟩, 0)
def yA : A := (⟨0, 0, 1⟩, 0)

theorem xA_smul (n : ℕ) (m : KMod n) : xA • m = ⟨0, iota1 n m.fst⟩ :=
  KMod.ext (by simp [xA]) (by simp [xA])

theorem yA_smul (n : ℕ) (m : KMod n) : yA • m = ⟨0, iota2 n m.fst⟩ :=
  KMod.ext (by simp [yA]) (by simp [yA])

theorem KMod.fst_sum {n : ℕ} {ι : Type} (s : Finset ι) (f : ι → KMod n) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem KMod.snd_sum {n : ℕ} {ι : Type} (s : Finset ι) (f : ι → KMod n) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Every idempotent `A`-endomorphism of `KMod n` is either `0` or `id`. -/
theorem idempotent_eq_zero_or_id (n : ℕ) (e : KMod n →ₗ[A] KMod n)
    (he : ∀ m, e (e m) = e m) : (∀ m, e m = 0) ∨ (∀ m, e m = m) := by
  have hx : ∀ v, e ⟨0, iota1 n v⟩ = ⟨0, iota1 n (e ⟨v, 0⟩).fst⟩ := by
    intro v
    calc e ⟨0, iota1 n v⟩ = e (xA • (⟨v, 0⟩ : KMod n)) := by rw [xA_smul]
      _ = xA • e ⟨v, 0⟩ := e.map_smul xA ⟨v, 0⟩
      _ = ⟨0, iota1 n (e ⟨v, 0⟩).fst⟩ := xA_smul n _
  have hy : ∀ v, e ⟨0, iota2 n v⟩ = ⟨0, iota2 n (e ⟨v, 0⟩).fst⟩ := by
    intro v
    calc e ⟨0, iota2 n v⟩ = e (yA • (⟨v, 0⟩ : KMod n)) := by rw [yA_smul]
      _ = yA • e ⟨v, 0⟩ := e.map_smul yA ⟨v, 0⟩
      _ = ⟨0, iota2 n (e ⟨v, 0⟩).fst⟩ := yA_smul n _
  let std1 : Fin (n + 1) → (Fin (n + 1) → ZMod 2) := fun j i => if i = j then 1 else 0
  let std2 : Fin (n + 2) → (Fin (n + 2) → ZMod 2) := fun j i => if i = j then 1 else 0
  have hiota1_std : ∀ j : Fin (n + 1), iota1 n (std1 j) = std2 ⟨j.val, by omega⟩ := by
    intro j; ext i
    simp only [iota1, std1, std2]
    by_cases h : i.val < n + 1
    · rw [dif_pos h]
      by_cases hij : i.val = j.val
      · have h1 : (⟨i.val, h⟩ : Fin (n + 1)) = j := Fin.ext hij
        have h2 : i = ⟨j.val, by omega⟩ := Fin.ext hij
        simp [h2]
      · have h1 : (⟨i.val, h⟩ : Fin (n + 1)) ≠ j := fun h' => hij (congrArg Fin.val h')
        have h2 : i ≠ ⟨j.val, by omega⟩ := fun h' => hij (congrArg Fin.val h')
        simp [h1, h2]
    · rw [dif_neg h]
      have hj : j.val < n + 1 := j.isLt
      have h2 : i ≠ ⟨j.val, by omega⟩ := by intro h'; have := congrArg Fin.val h'; dsimp at this; omega
      simp [h2]
  have hiota2_std : ∀ j : Fin (n + 1), iota2 n (std1 j) = std2 ⟨j.val + 1, by omega⟩ := by
    intro j; ext i
    simp only [iota2, std1, std2]
    by_cases h : 0 < i.val
    · rw [dif_pos h]
      by_cases hij : i.val = j.val + 1
      · have h1 : (⟨i.val - 1, by omega⟩ : Fin (n + 1)) = j := Fin.ext (by dsimp; omega)
        have h2 : i = ⟨j.val + 1, by omega⟩ := Fin.ext hij
        simp [h2]
      · have h1 : (⟨i.val - 1, by omega⟩ : Fin (n + 1)) ≠ j := by
          intro h'; have := congrArg Fin.val h'; dsimp at this; omega
        have h2 : i ≠ ⟨j.val + 1, by omega⟩ := fun h' => hij (congrArg Fin.val h')
        simp [h1, h2]
    · rw [dif_neg h]
      have h2 : i ≠ ⟨j.val + 1, by omega⟩ := by intro h'; have := congrArg Fin.val h'; dsimp at this; omega
      simp [h2]
  let C : Fin (n + 2) → Fin (n + 2) → ZMod 2 := fun i j => (e ⟨0, std2 j⟩).snd i
  let A_m : Fin (n + 1) → Fin (n + 1) → ZMod 2 := fun i j => (e ⟨std1 j, 0⟩).fst i
  have hC_bot : ∀ j : Fin (n + 1), C ⟨n + 1, by omega⟩ ⟨j.val, by omega⟩ = 0 := by
    intro j
    dsimp [C]
    rw [← hiota1_std j, hx (std1 j)]
    simp [iota1]
  have hC_top : ∀ j : Fin (n + 1), C ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩ = 0 := by
    intro j
    dsimp [C]
    rw [← hiota2_std j, hy (std1 j)]
    simp [iota2]
  have hC_A1 : ∀ (i j : Fin (n + 1)), C ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = A_m i j := by
    intro i j
    dsimp [C, A_m]
    rw [← hiota1_std j, hx (std1 j)]
    simp [iota1, i.isLt]
  have hC_A2 : ∀ (i j : Fin (n + 1)), C ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = A_m i j := by
    intro i j
    dsimp [C, A_m]
    rw [← hiota2_std j, hy (std1 j)]
    simp [iota2]
  have hC_shift : ∀ (i j : Fin (n + 1)),
      C ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = C ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ := by
    intro i j; rw [hC_A1, hC_A2]
  let c : ZMod 2 := C ⟨0, by omega⟩ ⟨0, by omega⟩
  have hC_diag : ∀ k : ℕ, (hk : k < n + 2) → C ⟨k, hk⟩ ⟨k, hk⟩ = c := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [← hC_shift ⟨k, by omega⟩ ⟨k, by omega⟩]
      exact ih (by omega)
  have hC_upper : ∀ a b : ℕ, (ha : a < n + 2) → (hb : b < n + 2) → a < b → C ⟨a, ha⟩ ⟨b, hb⟩ = 0 := by
    intro a
    induction a with
    | zero =>
      intro b ha hb hab
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
      exact hC_top ⟨j, by omega⟩
    | succ a ih =>
      intro b ha hb hab
      obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
      rw [← hC_shift ⟨a, by omega⟩ ⟨b', by omega⟩]
      exact ih b' (by omega) (by omega) (by omega)
  have hC_lower : ∀ d a : ℕ, (ha : a < n + 2) → (hd : a + d + 1 < n + 2) →
      C ⟨a + d + 1, hd⟩ ⟨a, ha⟩ = 0 := by
    intro d a
    have hstep : ∀ m : ℕ, (hm : m ≤ n + 1 - (d + 1)) →
        C ⟨n + 1 - m, by omega⟩ ⟨n + 1 - (d + 1) - m, by omega⟩ = 0 := by
      intro m
      induction m with
      | zero =>
        intro hm
        have := hC_bot ⟨n + 1 - (d + 1), by omega⟩
        simpa using this
      | succ m ih =>
        intro hm
        have hs := hC_shift ⟨n + 1 - (m + 1), by omega⟩ ⟨n + 1 - (d + 1) - (m + 1), by omega⟩
        rw [hs]
        have heq : C ⟨n + 1 - (m + 1) + 1, by omega⟩ ⟨n + 1 - (d + 1) - (m + 1) + 1, by omega⟩ =
            C ⟨n + 1 - m, by omega⟩ ⟨n + 1 - (d + 1) - m, by omega⟩ := by
          congr 1 <;> exact Fin.ext (by dsimp; omega)
        rw [heq]
        exact ih (by omega)
    intro ha hd
    have hres := hstep (n + 1 - (a + d + 1)) (by omega)
    have heq : C ⟨a + d + 1, hd⟩ ⟨a, ha⟩ =
        C ⟨n + 1 - (n + 1 - (a + d + 1)), by omega⟩ ⟨n + 1 - (d + 1) - (n + 1 - (a + d + 1)), by omega⟩ := by
      congr 1 <;> exact Fin.ext (by dsimp; omega)
    rw [heq]
    exact hres
  have hC_eq : ∀ i j : Fin (n + 2), C i j = if i = j then c else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [hC_diag i.val i.isLt]
    · simp only [hij, ↓reduceIte]
      rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
      · exact hC_upper i.val j.val i.isLt j.isLt hlt
      · have hd : j.val + (i.val - j.val - 1) + 1 = i.val := by omega
        have := hC_lower (i.val - j.val - 1) j.val j.isLt (by omega)
        convert this using 2
        exact Fin.ext hd.symm
  have hA_eq : ∀ i j : Fin (n + 1), A_m i j = if i = j then c else 0 := by
    intro i j
    rw [← hC_A1 i j, hC_eq]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨i.val, by omega⟩ : Fin (n + 2)) ≠ ⟨j.val, by omega⟩ := by
        intro h; exact hij (Fin.ext (congrArg (Fin.val : Fin (n + 2) → ℕ) h))
      simp [hij, hne]
  have h_e_0_std2 : ∀ j : Fin (n + 2), e ⟨0, std2 j⟩ = ⟨0, c • std2 j⟩ := by
    intro j
    apply KMod.ext
    · by_cases hj : j.val < n + 1
      · have hstd : std2 j = iota1 n (std1 ⟨j.val, hj⟩) := by
          rw [hiota1_std]
        rw [hstd, hx]
      · have hj1 : 0 < j.val := by omega
        have hstd : std2 j = iota2 n (std1 ⟨j.val - 1, by omega⟩) := by
          rw [hiota2_std]; congr 1; exact Fin.ext (by dsimp; omega)
        rw [hstd, hy]
    · ext i
      change C i j = c * std2 j i
      rw [hC_eq i j]
      simp [std2]
  have h_e_v_fst : ∀ v : Fin (n + 1) → ZMod 2, (e ⟨v, 0⟩).fst = c • v := by
    intro v
    have hv : v = ∑ j : Fin (n + 1), v j • std1 j := by
      ext i; simp [std1]
    have hmap : (⟨v, 0⟩ : KMod n) = ∑ j : Fin (n + 1), ((⟨v j, 0, 0⟩ : B), (0 : ℚ)) • (⟨std1 j, 0⟩ : KMod n) := by
      apply KMod.ext
      · rw [KMod.fst_sum]
        conv_lhs => rw [hv]
        congr 1
      · rw [KMod.snd_sum]
        symm; apply Finset.sum_eq_zero; intro j _
        simp
    rw [hmap, map_sum, KMod.fst_sum]
    ext i
    rw [Finset.sum_apply]
    have hterm : ∀ j : Fin (n + 1),
        (e (((⟨v j, 0, 0⟩ : B), (0 : ℚ)) • (⟨std1 j, 0⟩ : KMod n))).fst i = v j * A_m i j := by
      intro j
      rw [e.map_smul]
      rfl
    simp_rw [hterm, hA_eq]
    simp [mul_comm]
  have h_e_0_w : ∀ w : Fin (n + 2) → ZMod 2, e ⟨0, w⟩ = ⟨0, c • w⟩ := by
    intro w
    have hw : w = ∑ j : Fin (n + 2), w j • std2 j := by
      ext i; simp [std2]
    have hmap : (⟨0, w⟩ : KMod n) =
        ∑ j : Fin (n + 2), ((⟨w j, 0, 0⟩ : B), (0 : ℚ)) • (⟨0, std2 j⟩ : KMod n) := by
      apply KMod.ext
      · rw [KMod.fst_sum]; symm; apply Finset.sum_eq_zero; intro j _; simp
      · rw [KMod.snd_sum]
        conv_lhs => rw [hw]
        congr 1; ext j
        simp [iota1_zero, iota2_zero]
    rw [hmap, map_sum]
    have hterm : ∀ j : Fin (n + 2),
        e (((⟨w j, 0, 0⟩ : B), (0 : ℚ)) • (⟨0, std2 j⟩ : KMod n)) = (⟨0, (w j * c) • std2 j⟩ : KMod n) := by
      intro j
      rw [e.map_smul, h_e_0_std2 j]
      apply KMod.ext
      · simp
      · simp [iota1_zero, iota2_zero, smul_smul]
    simp_rw [hterm]
    apply KMod.ext
    · rw [KMod.fst_sum]; simp
    · rw [KMod.snd_sum]; ext i
      rw [Finset.sum_apply]
      simp [std2, mul_comm]
  have h_e_v_snd : ∀ v : Fin (n + 1) → ZMod 2, (e ⟨v, 0⟩).snd = 0 := by
    intro v
    have h1 := he ⟨v, 0⟩
    have hsplit : e ⟨v, 0⟩ = (⟨c • v, 0⟩ : KMod n) + (⟨0, (e ⟨v, 0⟩).snd⟩ : KMod n) := by
      apply KMod.ext <;> simp [h_e_v_fst]
    rw [hsplit, map_add, h_e_0_w] at h1
    have hcv : (⟨c • v, 0⟩ : KMod n) = ((⟨c, 0, 0⟩ : B), (0 : ℚ)) • (⟨v, 0⟩ : KMod n) := by
      apply KMod.ext <;> simp
    rw [hcv, e.map_smul] at h1
    have hsnd := congrArg KMod.snd h1
    simp only [KMod.add_snd, KMod.smul_snd, zero_smul, add_zero] at hsnd
    have h2 : c • (e ⟨v, 0⟩).snd + c • (e ⟨v, 0⟩).snd = 0 := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      generalize c * (e ⟨v, 0⟩).snd i = z
      revert z; decide
    rw [h2] at hsnd
    simp [smul_zero] at hsnd
    exact hsnd.symm
  have h_all : ∀ m : KMod n, e m = ⟨c • m.fst, c • m.snd⟩ := by
    intro ⟨v, w⟩
    have hsplit : (⟨v, w⟩ : KMod n) = (⟨v, 0⟩ : KMod n) + (⟨0, w⟩ : KMod n) := by
      apply KMod.ext <;> simp
    rw [hsplit, map_add, h_e_0_w]
    apply KMod.ext
    · simp [h_e_v_fst]
    · simp [h_e_v_snd]
  have hc : c = 0 ∨ c = 1 := by
    generalize c = z; revert z; decide
  rcases hc with hc0 | hc1
  · left; intro m; rw [h_all m, hc0]; apply KMod.ext <;> simp
  · right; intro m; rw [h_all m, hc1]; apply KMod.ext <;> simp

theorem kmod_indecomposable (n : ℕ) : IsIndecomposable A (KMod n) := by
  refine ⟨⟨⟨0, ⟨fun _ => 1, 0⟩, by intro h; have := congrArg (fun m : KMod n => m.fst ⟨0, by omega⟩) h; simp at this⟩⟩, ?_⟩
  intro P Q hPQ
  let e : KMod n →ₗ[A] KMod n := P.subtype.comp (Submodule.projectionOnto P Q hPQ)
  have he : ∀ m, e (e m) = e m := by
    intro m
    dsimp [e]
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hPQ _)
  rcases idempotent_eq_zero_or_id n e he with h0 | h1
  · left
    rw [eq_bot_iff]
    intro x hx
    have : e x = x := congrArg Subtype.val (Submodule.projectionOnto_apply_left hPQ ⟨x, hx⟩)
    rw [h0 x] at this
    exact this.symm
  · right
    rw [eq_bot_iff]
    intro x hx
    have : e x = 0 := congrArg Subtype.val (Submodule.projectionOnto_apply_right hPQ ⟨x, hx⟩)
    rw [h1 x] at this
    exact this

theorem hasInfinitelyManyIndecomposables_A : HasInfinitelyManyIndecomposables A := by
  refine ⟨KMod, inferInstance, inferInstance, inferInstance, kmod_indecomposable, ?_⟩
  intro i j hij
  refine ⟨fun e => ?_⟩
  have hcard := Fintype.card_congr e.toEquiv
  have hc : ∀ k, Fintype.card (KMod k) = 2 ^ (2 * k + 3) := by
    intro k
    rw [Fintype.card_congr (equivKMod k).symm]
    simp [Fintype.card_prod, ZMod.card]
    rw [← pow_add]
    congr 1; omega
  rw [hc i, hc j] at hcard
  have hinj := Nat.pow_right_injective (by norm_num : 1 < 2) hcard
  omega

/-- The `A`-module `ℚ` where `B` acts as `0` and `ℚ` acts by multiplication. -/
structure QMod where
  val : ℚ

theorem QMod.ext {x y : QMod} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp_all

instance : Zero QMod := ⟨⟨0⟩⟩
instance : Add QMod := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg QMod := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub QMod := ⟨fun x y => ⟨x.val - y.val⟩⟩

instance : AddCommGroup QMod where
  add_assoc a b c := QMod.ext (add_assoc _ _ _)
  zero_add a := QMod.ext (zero_add _)
  add_zero a := QMod.ext (add_zero _)
  add_comm a b := QMod.ext (add_comm _ _)
  neg_add_cancel a := QMod.ext (neg_add_cancel _)
  sub_eq_add_neg a b := QMod.ext (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module A QMod where
  smul a q := ⟨a.2 * q.val⟩
  one_smul q := QMod.ext (one_mul q.val)
  mul_smul a b q := QMod.ext (mul_assoc a.2 b.2 q.val)
  smul_zero a := QMod.ext (mul_zero a.2)
  smul_add a q₁ q₂ := QMod.ext (mul_add a.2 q₁.val q₂.val)
  add_smul a b q := QMod.ext (add_mul a.2 b.2 q.val)
  zero_smul q := QMod.ext (zero_mul q.val)

/-- Cardinality bound for finite-length modules over a finite ring `R`. -/
theorem finite_and_card_le_of_length_le {R : Type} [Ring R] [Fintype R] :
    ∀ (k : ℕ) (M : Type) [AddCommGroup M] [Module R M],
      Module.length R M ≤ k → Finite M ∧ Nat.card M ≤ (Fintype.card R) ^ k := by
  intro k
  induction k with
  | zero =>
    intro M _ _ hlen
    have h0 : Module.length R M = 0 := le_antisymm hlen bot_le
    have hsub : Subsingleton M := Module.length_eq_zero_iff.mp h0
    refine ⟨Finite.of_subsingleton, ?_⟩
    simp
  | succ k ih =>
    intro M _ _ hlen
    by_cases hsub : Subsingleton M
    · refine ⟨Finite.of_subsingleton, ?_⟩
      have hcard1 : Nat.card M = 1 := Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨0⟩⟩
      rw [hcard1]
      exact Nat.one_le_pow _ _ Fintype.card_pos
    · rw [not_subsingleton_iff_nontrivial] at hsub
      have hne_top : Module.length R M ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hlen
      have hfinlen : IsFiniteLength R M := Module.length_ne_top_iff.mp hne_top
      have hArt : IsArtinian R M := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfinlen).2
      have hwf : WellFounded (· < · : Submodule R M → Submodule R M → Prop) := wellFounded_lt
      have hne : ({N : Submodule R M | N ≠ ⊥}).Nonempty := ⟨⊤, top_ne_bot⟩
      obtain ⟨S, hS_ne, hS_min⟩ := hwf.has_min {N : Submodule R M | N ≠ ⊥} hne
      have hS_nt : Nontrivial S := by
        rw [← not_subsingleton_iff_nontrivial]
        intro h; exact hS_ne (Submodule.subsingleton_iff_eq_bot.mp h)
      have hS_sub_nt : Nontrivial (Submodule R S) := ⟨⟨⊥, ⊤, bot_ne_top⟩⟩
      have hS_simple : IsSimpleModule R S := by
        rw [isSimpleModule_iff]
        refine ⟨fun T => ?_⟩
        by_cases hT : T = ⊥
        · left; exact hT
        · right
          have hmap_ne : T.map S.subtype ≠ ⊥ := by
            intro h; apply hT
            rw [eq_bot_iff]; intro x hx
            have : (x : M) ∈ T.map S.subtype := ⟨x, hx, rfl⟩
            rw [h] at this; exact Subtype.ext this
          have hle : T.map S.subtype ≤ S := by
            rintro _ ⟨x, _, rfl⟩; exact x.2
          have heq : T.map S.subtype = S := by
            by_contra hneq
            exact hS_min (T.map S.subtype) hmap_ne (lt_of_le_of_ne hle hneq)
          rw [eq_top_iff]
          intro x _
          have hx : (x : M) ∈ T.map S.subtype := heq.symm ▸ x.2
          obtain ⟨y, hy, hyx⟩ := hx
          have : y = x := Subtype.ext hyx
          exact this ▸ hy
      obtain ⟨s, hs⟩ : ∃ s : S, s ≠ 0 := exists_ne 0
      let f : R →ₗ[R] S := LinearMap.toSpanSingleton R S s
      have hf_surj : Function.Surjective f := by
        have hrange_ne : LinearMap.range f ≠ ⊥ := by
          intro h
          have : s ∈ LinearMap.range f := ⟨1, by simp [f]⟩
          rw [h] at this; exact hs this
        have hrange_top : LinearMap.range f = ⊤ :=
          (IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range f)).resolve_left hrange_ne
        exact LinearMap.range_eq_top.mp hrange_top
      have hS_fin : Finite S := Finite.of_surjective f hf_surj
      have hS_card : Nat.card S ≤ Fintype.card R := by
        rw [← Nat.card_eq_fintype_card]
        exact Nat.card_le_card_of_surjective f hf_surj
      have hadd := Module.length_eq_add_of_exact S.subtype S.mkQ (Submodule.subtype_injective S)
        (Submodule.mkQ_surjective S) (LinearMap.exact_subtype_mkQ S)
      rw [Module.length_eq_one R S] at hadd
      have hQ_len : Module.length R (M ⧸ S) ≤ k := by
        have h1 : (1 : ℕ∞) + Module.length R (M ⧸ S) ≤ (1 : ℕ∞) + (k : ℕ∞) := by
          rw [← hadd, add_comm (1 : ℕ∞) (k : ℕ∞)]
          exact_mod_cast hlen
        exact WithTop.le_of_add_le_add_left (ENat.natCast_ne_top 1) h1
      obtain ⟨hQ_fin, hQ_card⟩ := ih (M ⧸ S) hQ_len
      -- Explicit bijection M ≃ (M ⧸ S) × S via a section of S.mkQ
      let sec : (M ⧸ S) → M := Function.surjInv (Submodule.mkQ_surjective S)
      have hsec : ∀ q : M ⧸ S, S.mkQ (sec q) = q := Function.surjInv_eq (Submodule.mkQ_surjective S)
      let eSplit : M ≃ (M ⧸ S) × S := {
        toFun := fun m => (S.mkQ m, ⟨m - sec (S.mkQ m), by
          rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
          exact sub_eq_zero.mpr (hsec (S.mkQ m)).symm⟩)
        invFun := fun p => sec p.1 + p.2.val
        left_inv := fun m => by dsimp; abel
        right_inv := fun ⟨q, s⟩ => by
          have hq : Submodule.Quotient.mk (p := S) (sec q) + Submodule.Quotient.mk (p := S) s.val = q := by
            have hs0 : Submodule.Quotient.mk (p := S) s.val = 0 := (Submodule.Quotient.mk_eq_zero S).mpr s.2
            have hsec' : Submodule.Quotient.mk (p := S) (sec q) = q := hsec q
            rw [hsec', hs0, add_zero]
          apply Prod.ext
          · exact hq
          · apply Subtype.ext
            dsimp
            rw [hq]; abel
      }
      have hM_fin : Finite M := Finite.of_equiv ((M ⧸ S) × S) eSplit.symm
      have hM_card : Nat.card M = Nat.card (M ⧸ S) * Nat.card S := by
        rw [Nat.card_congr eSplit, Nat.card_prod]
      refine ⟨hM_fin, ?_⟩
      rw [hM_card, pow_succ]
      exact Nat.mul_le_mul hQ_card hS_card

theorem not_hasInfinitelyManyIndecomposablesOfLength (n : ℕ) :
    ¬ HasInfinitelyManyIndecomposablesOfLength A n := by
  rintro ⟨M_seq, hACG, hMod, hlen, hind, hne⟩
  let e1 : A := (1, 0)
  let e2 : A := (0, 1)
  have he12 : e1 + e2 = 1 := Prod.ext (add_zero 1) (zero_add 1)
  have he1e2 : e1 * e2 = 0 := Prod.ext (mul_zero 1) (zero_mul 1)
  have he2e1 : e2 * e1 = 0 := Prod.ext (zero_mul 1) (mul_zero 1)
  have hsplit : ∀ i : ℕ, (∀ m : M_seq i, e1 • m = 0) ∨ (∀ m : M_seq i, e2 • m = 0) := by
    intro i
    let P : Submodule A (M_seq i) := {
      carrier := {m | e2 • m = 0}
      zero_mem' := smul_zero e2
      add_mem' := fun {x y} hx hy => by
        show e2 • (x + y) = 0
        rw [smul_add, hx, hy, add_zero]
      smul_mem' := fun a {x} hx => by
        show e2 • (a • x) = 0
        rw [← mul_smul, mul_comm e2 a, mul_smul, hx, smul_zero]
    }
    let Q : Submodule A (M_seq i) := {
      carrier := {m | e1 • m = 0}
      zero_mem' := smul_zero e1
      add_mem' := fun {x y} hx hy => by
        show e1 • (x + y) = 0
        rw [smul_add, hx, hy, add_zero]
      smul_mem' := fun a {x} hx => by
        show e1 • (a • x) = 0
        rw [← mul_smul, mul_comm e1 a, mul_smul, hx, smul_zero]
    }
    have hPQ : IsCompl P Q := by
      rw [isCompl_iff]
      constructor
      · rw [disjoint_iff, eq_bot_iff]
        intro m ⟨hmP, hmQ⟩
        have h1 : (e1 + e2) • m = m := by rw [he12, one_smul]
        rw [add_smul, hmQ, hmP, add_zero] at h1
        exact h1.symm
      · rw [codisjoint_iff, eq_top_iff]
        intro m _
        have h1 : m = e1 • m + e2 • m := by rw [← add_smul, he12, one_smul]
        rw [h1]
        refine Submodule.add_mem_sup ?_ ?_
        · show e2 • (e1 • m) = 0; rw [← mul_smul, he2e1, zero_smul]
        · show e1 • (e2 • m) = 0; rw [← mul_smul, he1e2, zero_smul]
    rcases (hind i).2 P Q hPQ with hP | hQ
    · left
      intro m
      have hm : e1 • m ∈ P := by
        show e2 • (e1 • m) = 0; rw [← mul_smul, he2e1, zero_smul]
      rw [hP] at hm
      exact hm
    · right
      intro m
      have hm : e2 • m ∈ Q := by
        show e1 • (e2 • m) = 0; rw [← mul_smul, he1e2, zero_smul]
      rw [hQ] at hm
      exact hm
  have hQ_iso : ∀ i : ℕ, (∀ m : M_seq i, e1 • m = 0) → Nonempty (QMod ≃ₗ[A] M_seq i) := by
    intro i he1_zero
    have ha_eq : ∀ (a : A) (m : M_seq i), a • m = ((0 : B), a.2) • m := by
      intro a m
      have hdecomp : a = a * e1 + a * e2 := by rw [← mul_add, he12, mul_one]
      have h1 : (a * e1) • m = 0 := by rw [mul_smul, he1_zero m, smul_zero]
      have h2 : a * e2 = ((0 : B), a.2) := Prod.ext (mul_zero a.1) (mul_one a.2)
      calc a • m = (a * e1 + a * e2) • m := by rw [← hdecomp]
        _ = (a * e1) • m + (a * e2) • m := add_smul _ _ _
        _ = ((0 : B), a.2) • m := by rw [h1, zero_add, h2]
    let instModQ : Module ℚ (M_seq i) := {
      smul := fun q m => ((0 : B), q) • m
      one_smul := fun m => by
        show ((0 : B), (1 : ℚ)) • m = m
        have h1 := ha_eq 1 m
        simp only [one_smul, Prod.snd_one] at h1
        exact h1.symm
      mul_smul := fun q₁ q₂ m => by
        show ((0 : B), q₁ * q₂) • m = ((0 : B), q₁) • (((0 : B), q₂) • m)
        rw [← mul_smul]; congr 1
      smul_zero := fun q => smul_zero ((0 : B), q)
      smul_add := fun q x y => smul_add ((0 : B), q) x y
      add_smul := fun q₁ q₂ m => by
        show ((0 : B), q₁ + q₂) • m = ((0 : B), q₁) • m + ((0 : B), q₂) • m
        rw [← add_smul]; congr 1
      zero_smul := fun m => zero_smul A m
    }
    have hnt : Nontrivial (M_seq i) := (hind i).1
    obtain ⟨v, hv⟩ : ∃ v : M_seq i, v ≠ 0 := exists_ne 0
    let L : Submodule ℚ (M_seq i) := Submodule.span ℚ {v}
    obtain ⟨L', hLL'⟩ := Submodule.exists_isCompl L
    let toA : Submodule ℚ (M_seq i) → Submodule A (M_seq i) := fun U => {
      carrier := U.carrier
      zero_mem' := U.zero_mem
      add_mem' := U.add_mem
      smul_mem' := fun a {x} hx => by rw [ha_eq a x]; exact U.smul_mem a.2 hx
    }
    have hcomplA : IsCompl (toA L) (toA L') := by
      rw [isCompl_iff]
      constructor
      · rw [disjoint_iff, eq_bot_iff]
        intro x ⟨hx1, hx2⟩
        have hdis := hLL'.disjoint
        rw [disjoint_iff, eq_bot_iff] at hdis
        exact hdis ⟨hx1, hx2⟩
      · rw [codisjoint_iff, eq_top_iff]
        intro x _
        have hcod := hLL'.codisjoint
        rw [codisjoint_iff, eq_top_iff] at hcod
        have hx : x ∈ L ⊔ L' := hcod trivial
        rw [Submodule.mem_sup] at hx
        obtain ⟨y, hy, z, hz, rfl⟩ := hx
        exact Submodule.add_mem_sup hy hz
    have hL_ne : toA L ≠ ⊥ := by
      intro h
      have : v ∈ toA L := Submodule.subset_span (Set.mem_singleton v)
      rw [h] at this; exact hv this
    have hL'_bot : toA L' = ⊥ := ((hind i).2 (toA L) (toA L') hcomplA).resolve_left hL_ne
    have hL_top : L = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hcod := hLL'.codisjoint
      rw [codisjoint_iff, eq_top_iff] at hcod
      have hx : x ∈ L ⊔ L' := hcod trivial
      rw [Submodule.mem_sup] at hx
      obtain ⟨y, hy, z, hz, rfl⟩ := hx
      have hz0 : z = 0 := by
        have : z ∈ toA L' := hz
        rw [hL'_bot] at this; exact this
      simpa [hz0] using hy
    let linMap : QMod →ₗ[A] M_seq i := {
      toFun := fun q => ((0 : B), q.val) • v
      map_add' := fun q₁ q₂ => by
        show ((0 : B), q₁.val + q₂.val) • v = ((0 : B), q₁.val) • v + ((0 : B), q₂.val) • v
        rw [← add_smul]; congr 1
      map_smul' := fun a q => by
        show ((0 : B), a.2 * q.val) • v = a • (((0 : B), q.val) • v)
        rw [ha_eq a, ← mul_smul]; congr 1
    }
    refine ⟨LinearEquiv.ofBijective linMap ⟨?_, ?_⟩⟩
    · intro q₁ q₂ hq
      have hsub : ((0 : B), q₁.val - q₂.val) • v = 0 := by
        have : ((0 : B), q₁.val) • v - ((0 : B), q₂.val) • v = 0 := sub_eq_zero.mpr hq
        rw [← sub_smul] at this
        convert this using 2; exact Prod.ext (sub_zero 0).symm rfl
      by_contra hne_q
      have hne0 : q₁.val - q₂.val ≠ 0 := sub_ne_zero.mpr (fun h => hne_q (QMod.ext h))
      have hv0 : v = 0 := by
        have h1 := ha_eq 1 v
        simp only [one_smul, Prod.snd_one] at h1
        calc v = ((0 : B), (1 : ℚ)) • v := h1
          _ = ((0 : B), (q₁.val - q₂.val)⁻¹ * (q₁.val - q₂.val)) • v := by rw [inv_mul_cancel₀ hne0]
          _ = ((0 : B), (q₁.val - q₂.val)⁻¹) • (((0 : B), q₁.val - q₂.val) • v) := by
                rw [← mul_smul]; congr 1
          _ = 0 := by rw [hsub, smul_zero]
      exact hv hv0
    · intro m
      have hm : m ∈ L := hL_top ▸ trivial
      rw [Submodule.mem_span_singleton] at hm
      obtain ⟨q, rfl⟩ := hm
      exact ⟨⟨q⟩, rfl⟩
  let S_B := {i : ℕ // ∀ m : M_seq i, e2 • m = 0}
  have hSB_inf : Infinite S_B := by
    by_cases hex : ∃ i₀ : ℕ, ∀ m : M_seq i₀, e1 • m = 0
    · obtain ⟨i₀, hi₀⟩ := hex
      have hother : ∀ i : ℕ, i ≠ i₀ → ∀ m : M_seq i, e2 • m = 0 := by
        intro i hij
        rcases hsplit i with h1 | h2
        · exfalso
          obtain ⟨e_i⟩ := hQ_iso i h1
          obtain ⟨e_i0⟩ := hQ_iso i₀ hi₀
          exact (hne i i₀ hij).false (e_i.symm.trans e_i0)
        · exact h2
      refine Infinite.of_injective (fun k : ℕ => ⟨i₀ + 1 + k, hother (i₀ + 1 + k) (by omega)⟩) ?_
      intro a b hab
      have := congrArg Subtype.val hab
      dsimp at this
      omega
    · push Not at hex
      have hall : ∀ i : ℕ, ∀ m : M_seq i, e2 • m = 0 := by
        intro i
        rcases hsplit i with h1 | h2
        · exfalso; obtain ⟨m, hm⟩ := hex i; exact hm (h1 m)
        · exact h2
      refine Infinite.of_injective (fun k : ℕ => ⟨k, hall k⟩) ?_
      intro a b hab; exact congrArg Subtype.val hab
  have hB_bound : ∀ i : S_B, Finite (M_seq i.val) ∧ Nat.card (M_seq i.val) ≤ (Fintype.card B) ^ n := by
    intro ⟨i, he2_zero⟩
    have ha_eq : ∀ (a : A) (m : M_seq i), a • m = (a.1, (0 : ℚ)) • m := by
      intro a m
      have hdecomp : a = a * e1 + a * e2 := by rw [← mul_add, he12, mul_one]
      have h2 : (a * e2) • m = 0 := by rw [mul_smul, he2_zero m, smul_zero]
      have h1 : a * e1 = (a.1, (0 : ℚ)) := Prod.ext (mul_one a.1) (mul_zero a.2)
      calc a • m = (a * e1 + a * e2) • m := by rw [← hdecomp]
        _ = (a * e1) • m + (a * e2) • m := add_smul _ _ _
        _ = (a.1, (0 : ℚ)) • m := by rw [h2, add_zero, h1]
    let instModB : Module B (M_seq i) := {
      smul := fun b m => (b, (0 : ℚ)) • m
      one_smul := fun m => by
        show ((1 : B), (0 : ℚ)) • m = m
        have h1 := ha_eq 1 m
        simp only [one_smul, Prod.fst_one] at h1
        exact h1.symm
      mul_smul := fun b₁ b₂ m => by
        show (b₁ * b₂, (0 : ℚ)) • m = (b₁, (0 : ℚ)) • ((b₂, (0 : ℚ)) • m)
        rw [← mul_smul]; congr 1; exact Prod.ext rfl (mul_zero 0).symm
      smul_zero := fun b => smul_zero (b, (0 : ℚ))
      smul_add := fun b x y => smul_add (b, (0 : ℚ)) x y
      add_smul := fun b₁ b₂ m => by
        show (b₁ + b₂, (0 : ℚ)) • m = (b₁, (0 : ℚ)) • m + (b₂, (0 : ℚ)) • m
        rw [← add_smul]; congr 1; exact Prod.ext rfl (add_zero 0).symm
      zero_smul := fun m => zero_smul A m
    }
    let isoSub : Submodule B (M_seq i) ≃o Submodule A (M_seq i) := {
      toFun := fun U => {
        carrier := U.carrier
        zero_mem' := U.zero_mem
        add_mem' := U.add_mem
        smul_mem' := fun a {x} hx => by rw [ha_eq a x]; exact U.smul_mem a.1 hx
      }
      invFun := fun U => {
        carrier := U.carrier
        zero_mem' := U.zero_mem
        add_mem' := U.add_mem
        smul_mem' := fun b {x} hx => U.smul_mem (b, (0 : ℚ)) hx
      }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl
    }
    have hlenB : Module.length B (M_seq i) = n := by
      have hkd : Order.krullDim (Submodule B (M_seq i)) = Order.krullDim (Submodule A (M_seq i)) :=
        Order.krullDim_eq_of_orderIso isoSub
      rw [← WithBot.coe_inj, Module.coe_length, hkd, ← Module.coe_length, hlen i]
    exact finite_and_card_le_of_length_le n (M_seq i) (by rw [hlenB])
  let N := (Fintype.card B) ^ n
  let Code := Σ k : Fin (N + 1), (Fin k.val → Fin k.val → Fin k.val) × (B → Fin k.val → Fin k.val)
  have hCodeFin : Finite Code := inferInstance
  have hex_equiv : ∀ i : S_B, ∃ (k : Fin (N + 1)), Nonempty (M_seq i.val ≃ Fin k.val) := by
    intro i
    obtain ⟨hfin, hcard⟩ := hB_bound i
    have := hfin
    refine ⟨⟨Nat.card (M_seq i.val), Nat.lt_succ_of_le hcard⟩, ?_⟩
    exact ⟨Finite.equivFin (M_seq i.val)⟩
  let kOf : S_B → Fin (N + 1) := fun i => (hex_equiv i).choose
  let eOf : ∀ i : S_B, M_seq i.val ≃ Fin (kOf i).val := fun i => (hex_equiv i).choose_spec.some
  let encode : S_B → Code := fun i =>
    ⟨kOf i,
      (fun x y => eOf i ((eOf i).symm x + (eOf i).symm y),
       fun b x => eOf i ((b, (0 : ℚ)) • (eOf i).symm x))⟩
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite encode
  have hk : kOf i = kOf j := congrArg Sigma.fst heq
  have hne_val : i.val ≠ j.val := fun h => hij (Subtype.ext h)
  have hcast : ∀ {k₁ k₂ : Fin (N + 1)}
      {f₁ : Fin k₁.val → Fin k₁.val → Fin k₁.val} {g₁ : B → Fin k₁.val → Fin k₁.val}
      {f₂ : Fin k₂.val → Fin k₂.val → Fin k₂.val} {g₂ : B → Fin k₂.val → Fin k₂.val}
      (h : (⟨k₁, (f₁, g₁)⟩ : Code) = ⟨k₂, (f₂, g₂)⟩) (hk' : k₁ = k₂),
      (∀ p q, cast (congrArg (fun k : Fin (N + 1) => Fin k.val) hk') (f₁ p q) =
        f₂ (cast (congrArg (fun k : Fin (N + 1) => Fin k.val) hk') p)
           (cast (congrArg (fun k : Fin (N + 1) => Fin k.val) hk') q)) ∧
      (∀ b p, cast (congrArg (fun k : Fin (N + 1) => Fin k.val) hk') (g₁ b p) =
        g₂ b (cast (congrArg (fun k : Fin (N + 1) => Fin k.val) hk') p)) := by
    intro k₁ k₂ f₁ g₁ f₂ g₂ h hk'
    subst hk'; cases h; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨hcast_add, hcast_smul⟩ := hcast heq hk
  let φ : M_seq i.val ≃ M_seq j.val :=
    (eOf i).trans ((Equiv.cast (congrArg (fun k : Fin (N + 1) => Fin k.val) hk)).trans (eOf j).symm)
  have hadd_eq : ∀ x y : M_seq i.val, φ (x + y) = φ x + φ y := by
    intro x y
    dsimp [φ]
    have h1 : (eOf i) (x + y) = (encode i).2.1 (eOf i x) (eOf i y) := by simp [encode]
    rw [h1, hcast_add]
    simp
  have hsmul_B : ∀ (b : B) (x : M_seq i.val), φ ((b, (0 : ℚ)) • x) = (b, (0 : ℚ)) • φ x := by
    intro b x
    dsimp [φ]
    have h1 : (eOf i) ((b, (0 : ℚ)) • x) = (encode i).2.2 b (eOf i x) := by simp [encode]
    rw [h1, hcast_smul]
    simp
  have hsmul_A : ∀ (a : A) (x : M_seq i.val), φ (a • x) = a • φ x := by
    intro a x
    have ha_i : a • x = (a.1, (0 : ℚ)) • x := by
      have hdecomp : a = a * e1 + a * e2 := by rw [← mul_add, he12, mul_one]
      have h2 : (a * e2) • x = 0 := by rw [mul_smul, i.2 x, smul_zero]
      have h1 : a * e1 = (a.1, (0 : ℚ)) := Prod.ext (mul_one a.1) (mul_zero a.2)
      calc a • x = (a * e1 + a * e2) • x := by rw [← hdecomp]
        _ = (a * e1) • x + (a * e2) • x := add_smul _ _ _
        _ = (a.1, (0 : ℚ)) • x := by rw [h2, add_zero, h1]
    have ha_j : a • φ x = (a.1, (0 : ℚ)) • φ x := by
      have hdecomp : a = a * e1 + a * e2 := by rw [← mul_add, he12, mul_one]
      have h2 : (a * e2) • φ x = 0 := by rw [mul_smul, j.2 (φ x), smul_zero]
      have h1 : a * e1 = (a.1, (0 : ℚ)) := Prod.ext (mul_one a.1) (mul_zero a.2)
      calc a • φ x = (a * e1 + a * e2) • φ x := by rw [← hdecomp]
        _ = (a * e1) • φ x + (a * e2) • φ x := add_smul _ _ _
        _ = (a.1, (0 : ℚ)) • φ x := by rw [h2, add_zero, h1]
    rw [ha_i, ha_j, hsmul_B]
  let linIso : M_seq i.val ≃ₗ[A] M_seq j.val :=
    { φ with
      map_add' := hadd_eq
      map_smul' := hsmul_A }
  exact (hne i.val j.val hne_val).false linIso

end OMA_Helpers

open OMA_Helpers in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_397869.main) := by
  intro h
  have hinf := h A A hasInfinitelyManyIndecomposables_A
  obtain ⟨n, hn⟩ := hinf.nonempty
  exact not_hasInfinitelyManyIndecomposablesOfLength n hn
