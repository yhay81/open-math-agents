import Mathlib

/-! Sliding windows in a sequence that meets every progression of a fixed length. -/
namespace Erdos142PrimeGap

def penalty (G i : ℕ) : ℕ := if i ≤ G then i else 2

theorem penalty_le {G : ℕ} (hG : 2 ≤ G) (i : ℕ) : penalty G i ≤ G := by
  unfold penalty
  split <;> omega

/-- Pick a window covering two neighboring interior indices. Its left and right
penalties jointly pay for the chosen common difference. -/
theorem choose_window {G H j d : ℕ} (hG : 3 ≤ G) (hH : G < H)
    (hj : 1 ≤ j) (hjH : j+1 < H) (hd : 2 ≤ d) (hdG : d ≤ G) :
    ∃ u v : ℕ, u+d+1+v = H ∧ u < j ∧ j+1 ≤ u+d ∧
      d+penalty G u+penalty G v ≤ 2*G+2 := by
  have pen := penalty_le (G := G) (by omega)
  have zero : penalty G 0 = 0 := by simp [penalty]
  by_cases hl : j+1 ≤ d
  · refine ⟨0,H-d-1,by omega,by omega,by omega,?_⟩
    rw [zero]
    have := pen (H-d-1)
    omega
  by_cases hr : H-d-1 < j
  · refine ⟨H-d-1,0,by omega,by omega,by omega,?_⟩
    rw [zero]
    have := pen (H-d-1)
    omega
  by_cases hright : G < j-1
  · refine ⟨j-1,H-j-d,by omega,by omega,by omega,?_⟩
    rw [penalty,if_neg (by omega : ¬ j-1 ≤ G)]
    have := pen (H-j-d)
    omega
  refine ⟨j+1-d,H-j-2,by omega,by omega,by omega,?_⟩
  by_cases hleft : G < H-j-2
  · have eq : penalty G (H-j-2)=2 := if_neg (by omega)
    rw [eq]
    have := pen (j+1-d)
    omega
  simp only [penalty,if_pos (show j+1-d ≤ G by omega),if_pos (show H-j-2 ≤ G by omega)]
  omega

structure HittingSequence (k : ℕ) where
  x : ℕ → ℕ
  strict : StrictMono x
  hit : ∀ a d : ℕ, 0 < d → ∃ i j : ℕ, j < k ∧ x i = a+j*d

namespace HittingSequence
variable {k : ℕ} (X : HittingSequence k)

theorem next_le (s : ℕ) : X.x (s+1) ≤ X.x s+k := by
  obtain ⟨i,j,hj,hi⟩ := X.hit (X.x s+1) 1 (by omega)
  rw [Nat.mul_one] at hi
  have hs : s < i := X.strict.lt_iff_lt.mp (by omega)
  have := X.strict.monotone (show s+1 ≤ i by omega)
  omega

theorem span (s n : ℕ) : X.x (s+n) ≤ X.x s + n*k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := X.next_le (s+n)
    rw [Nat.succ_mul,← Nat.add_assoc]
    omega

/-- In a long enough open block containing just d holes, their residues
modulo d are all distinct. Index u denotes the hole immediately before the block. -/
theorem local_injective {u d : ℕ} (hd : 0 < d) (_hk : 0 < k)
    (hl : X.x u + d*k < X.x (u+d+1)) :
    Function.Injective (fun t : Fin d => (X.x (u+1+t.val) - (X.x u+1)) % d) := by
  let b := X.x u+1
  let f (t : Fin d) : Fin d := ⟨(X.x (u+1+t.val)-b)%d,Nat.mod_lt _ hd⟩
  have surj : Function.Surjective f := by
    intro r
    obtain ⟨i,j,hj,hx⟩ := X.hit (b+r.val) d hd
    have hr := r.isLt
    have hmul := Nat.mul_le_mul_right d (show j+1 ≤ k by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm k d] at hmul
    have hlo : u < i := X.strict.lt_iff_lt.mp (by dsimp [b] at hx; omega)
    have hhi : i < u+d+1 := X.strict.lt_iff_lt.mp (by dsimp [b] at hx; omega)
    refine ⟨⟨i-(u+1),by omega⟩,Fin.ext ?_⟩
    change (X.x (u+1+(i-(u+1)))-b)%d=r.val
    rw [show u+1+(i-(u+1))=i by omega,hx,show b+r.val+j*d-b=r.val+j*d by omega]
    simp [Nat.mod_eq_of_lt hr]
  have inj : Function.Injective f := Finite.injective_iff_surjective.mpr surj
  intro i j e
  exact inj (Fin.ext e)

theorem local_avoids {u j d : ℕ} (hd : 2 ≤ d) (hk : 0 < k)
    (hleft : u < j) (hright : j+1 ≤ u+d) (hl : X.x u + d*k < X.x (u+d+1)) :
    ¬d ∣ X.x (j+1)-X.x j := by
  let a : Fin d := ⟨j-(u+1), by omega⟩
  let b : Fin d := ⟨j+1-(u+1), by omega⟩
  have ha : u+1+a.val=j := by dsimp [a]; omega
  have hb : u+1+b.val=j+1 := by dsimp [b]; omega
  intro h
  have hj := X.strict (show j < j+1 by omega)
  have hm := (Nat.modEq_iff_dvd' hj.le).mpr h
  have hbase : X.x u+1 ≤ X.x j := X.strict hleft
  have eq : (X.x j-(X.x u+1)) ≡ (X.x (j+1)-(X.x u+1)) [MOD d] := by
    apply Nat.ModEq.add_left_cancel' (X.x u+1)
    simpa only [Nat.add_sub_of_le hbase,Nat.add_sub_of_le (hbase.trans hj.le)] using hm
  have hi := X.local_injective (by omega : 0 < d) hk hl
  have same : a=b := hi (by simpa only [ha,hb,Nat.ModEq] using eq)
  have val := congrArg Fin.val same
  dsimp [a,b] at val
  omega

end HittingSequence
end Erdos142PrimeGap
