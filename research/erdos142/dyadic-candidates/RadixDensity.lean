import PrimeFiber
import CyclicFiberPowers

/-! A uniform prime-radix lower bound with a progression length that may vary. -/
namespace Erdos142RadixDensity
open Erdos142 Erdos142FiberCRT Erdos142DigitPower Finset
open OMA.R_Erdos142_erdos_142_variants_lower_R3
open scoped Classical

theorem digit_free {p k : ℕ} [Fact p.Prime] (hp : p≤k) :
    free k ((univ : Finset (ZMod p)).erase 0) := by
  intro a d hall
  by_contra hd
  let u := -a/d
  have hu := hall u.val (u.val_lt.trans_le hp)
  have zero : a+u*d=0 := by dsimp [u]; field_simp; ring
  rw [ZMod.natCast_zmod_val,zero] at hu
  exact (Finset.notMem_erase 0 _) hu

theorem uniform_translate {H : ℕ} [NeZero H] (X : Finset ℕ) (T : Finset (ZMod H)) :
    ∃ a : ZMod H, X.card*T.card ≤ H*(X.filter fun x : ℕ => (x:ZMod H)+a∈T).card := by
  classical
  let S (a : ZMod H) := X.filter fun x : ℕ => (x:ZMod H)+a∈T
  have single (x:ℕ) : (∑ a : ZMod H, if (x:ZMod H)+a∈T then 1 else 0)=T.card := by
    calc
      _ = ∑ a : ZMod H, if a∈T then 1 else 0 :=
        Equiv.sum_comp (Equiv.addLeft (x:ZMod H)) (fun a => if a∈T then 1 else 0)
      _ = _ := by simp
  have tot : ∑ a, (S a).card=X.card*T.card := by
    simp only [S,Finset.card_filter]
    rw [Finset.sum_comm]
    simp only [single,Finset.sum_const,Nat.nsmul_eq_mul]
  have cmp : (∑ _ : ZMod H, X.card*T.card) ≤ ∑ a, H*(S a).card := by
    calc
      _ = H*(X.card*T.card) := by simp [ZMod.card]
      _ = H*∑ a, (S a).card := by rw [tot]
      _ ≤ _ := le_of_eq (Finset.mul_sum ..)
  obtain ⟨a,_,ha⟩ := Finset.exists_le_of_sum_le (s:=univ) Finset.univ_nonempty cmp
  exact ⟨a,ha⟩

/-- Against the true interval extremal function, pay for only the digits
that a positive common difference can actually reach. -/
theorem bound {p k N : ℕ} [Fact p.Prime] (hpk : p≤k) (t : ℕ)
    (hn : N≤(k-1)*p^t) : N*(p-1)^t ≤ p^t*r k N := by
  classical
  let D := (univ : Finset (ZMod p)).erase 0
  let T := powerAlphabet D t
  have freeT : free k T := power_free (digit_free hpk) t
  have cD : D.card=p-1 := by simp [D,ZMod.card]
  have cT : T.card=(p-1)^t := by rw [power_card,cD]
  obtain ⟨q,large⟩ := uniform_translate (Icc 1 N) T
  let A := (Icc 1 N).filter fun x : ℕ => (x:ZMod (p^t))+q∈T
  have hk : 1<k := (Fact.out : p.Prime).one_lt.trans_le hpk
  have hi : ∀ x∈A, x∈Icc 1 N := fun x hx => (mem_filter.mp hx).1
  have freeA : (A:Set ℕ).IsAPOfLengthFree k := by
    rw [apFree_iff hk]
    rintro ⟨a,d,hd,all⟩
    have endpt := (mem_Icc.mp (hi _ (all (k-1) (by omega)))).2
    have start := (mem_Icc.mp (hi _ (all 0 (by omega)))).1
    simp only [zero_mul,add_zero] at start
    have hzero := freeT ((a:ZMod (p^t))+q) (d:ZMod (p^t)) (fun i hi => by
      simpa only [Nat.cast_add,Nat.cast_mul,add_right_comm] using (mem_filter.mp (all i hi)).2)
    have dv := (ZMod.natCast_eq_zero_iff d (p^t)).mp hzero
    have lim := Nat.mul_le_mul_left (k-1) (Nat.le_of_dvd hd dv)
    omega
  have car := card_le_r (S:=A) (N:=N) (k:=k) hi freeA
  apply le_trans _ (Nat.mul_le_mul_left (p^t) car)
  simpa only [cT,Nat.card_Icc,Nat.add_sub_cancel,A] using large

end Erdos142RadixDensity
#print axioms Erdos142RadixDensity.bound
