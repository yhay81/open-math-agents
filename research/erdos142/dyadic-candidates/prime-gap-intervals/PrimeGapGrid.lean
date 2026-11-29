import Mathlib

/-! The finite equally spaced transversal, adapted from the dyadic saturation proof. -/
namespace Erdos142PrimeGap

theorem finite_grid_hits {a d k q N t : ℕ}
    (hk : 1 < k) (hq : 2 ≤ q) (_ht : 0 < t) (htk : t ≤ k)
    (hd : 0 < d) (hdq : d ≤ q) (hc : d.Coprime t)
    (ha : 0 < a) (hlen : a+(k-1)*d ≤ N)
    (hend : N < k+(q-1)*t+k) :
    ∃ i < q, ∃ j < k, k+i*t = a+j*d := by
  let r (z : Fin d) : Fin d := ⟨(k+z.val*t)%d,Nat.mod_lt _ hd⟩
  have hinj : Function.Injective r := by
    intro x y he
    have hm : k+x.val*t ≡ k+y.val*t [MOD d] := congrArg Fin.val he
    have hc' := Nat.ModEq.cancel_right_of_coprime hc (Nat.ModEq.add_left_cancel' k hm)
    apply Fin.ext
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] using hc'
  obtain ⟨v,hv⟩ := Finite.surjective_of_injective hinj ⟨a%d,Nat.mod_lt _ hd⟩
  have hcon : k+v.val*t ≡ a [MOD d] := congrArg Fin.val hv
  have hvl := v.isLt
  let L := (q-1-v.val)/d
  let z (n : ℕ) := k+(v.val+n*d)*t
  have hz (n : ℕ) : z n ≡ a [MOD d] := by
    change (k+(v.val+n*d)*t)%d=a%d
    rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm d t,← Nat.mul_assoc,← Nat.add_assoc,Nat.add_mul_mod_self_right]
    exact hcon
  have reflen : (k-1)*d+d=k*d := by rw [← Nat.succ_mul]; congr 1; omega
  have last : v.val+L*d < q ∧ q ≤ v.val+L*d+d := by
    have hb := Nat.mod_add_div (q-1-v.val) d
    have hm := Nat.mod_lt (q-1-v.val) hd
    dsimp [L]
    rw [Nat.mul_comm d] at hb
    omega
  have near : N < z L+d*k := by
    have h1 := Nat.mul_le_mul_right t (show q-1 ≤ v.val+L*d+(d-1) by omega)
    have h2 := Nat.mul_le_mul_left (d-1) htk
    have h3 : (d-1)*k+k=d*k := by rw [← Nat.succ_mul]; congr 1; omega
    rw [Nat.add_mul] at h1
    dsimp [z]; omega
  have hla : a ≤ z L := by
    by_contra! hl
    obtain ⟨m,hm⟩ := (Nat.modEq_iff_dvd' hl.le).mp (hz L)
    have hm0 : 0 < m := by
      by_contra! hn
      have hmz : m=0 := by omega
      rw [hmz,Nat.mul_zero] at hm
      omega
    have hm1 := Nat.mul_le_mul_left d hm0
    simp only [Nat.mul_one] at hm1
    rw [Nat.mul_comm d k] at near
    omega
  let ex : ∃ j : ℕ, a ≤ z j := ⟨L,hla⟩
  let n := Nat.find ex
  have hn : a ≤ z n := Nat.find_spec ex
  have hnL : n ≤ L := Nat.find_min' ex hla
  have ni : v.val+n*d < q := by have := Nat.mul_le_mul_right d hnL; omega
  have upper : z n < a+k*d := by
    rcases Nat.eq_zero_or_pos n with he | hp
    · rw [he]
      have h1 := Nat.mul_le_mul_right t (show v.val ≤ d-1 by omega)
      have h2 := Nat.mul_le_mul_left (d-1) htk
      have h3 : (d-1)*k+k=d*k := by rw [← Nat.succ_mul]; congr 1; omega
      simp only [z,Nat.zero_mul,Nat.add_zero]
      rw [Nat.mul_comm d k] at h3
      omega
    · have hm : ¬a ≤ z (n-1) := Nat.find_min (p := fun j => a ≤ z j) ⟨L,hla⟩ (show n-1 < n by omega)
      have he : z n=z (n-1)+d*t := by
        calc
          z n = z ((n-1)+1) := congrArg z (by omega)
          _ = z (n-1)+d*t := by dsimp [z]; ring
      have hh := Nat.mul_le_mul_left d htk
      rw [Nat.mul_comm d k] at hh
      omega
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hn).mp (hz n).symm
  have hmem : j < k := by
    by_contra! he
    have hm := Nat.mul_le_mul_left d he
    rw [Nat.mul_comm d k] at hm
    omega
  exact ⟨_,ni,j,hmem,by change z n=a+j*d; rw [Nat.mul_comm j d]; omega⟩

end Erdos142PrimeGap
