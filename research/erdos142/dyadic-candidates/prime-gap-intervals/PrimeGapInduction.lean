import PrimeGapWindow

/-! A strong induction bounding the length spanned by any prescribed number of gaps. -/
namespace Erdos142PrimeGap.HittingSequence

variable {k : ℕ} (X : HittingSequence k)

theorem threshold_span (p g G : ℕ) (hG : 3 ≤ G) (hk : k=p+g) (hp : 2*G*g ≤ p)
    (hpos : 0 < k) (rough : ∀ z, p < z → z ≤ k → ∃ d, 2 ≤ d ∧ d ≤ G ∧ d ∣ z) :
    ∀ H : ℕ, G < H → ∀ s, X.x (s+H) ≤ X.x s+H*p+2*g := by
  intro H
  induction H using Nat.strong_induction_on with
  | h H ih =>
    intro hH s
    by_contra! hbad
    have shorter (i a : ℕ) (hi : i < H) :
        X.x (a+i) ≤ X.x a+i*p+penalty G i*g := by
      by_cases h : i ≤ G
      · rw [penalty,if_pos h]
        have big := X.span a i
        have eq : i*k=i*p+i*g := by rw [hk]; ring
        omega
      · rw [penalty,if_neg h]
        exact ih i hi (by omega) a
    have gap (j : ℕ) (hj : 1 ≤ j) (hjH : j+1 < H) : X.x (s+j+1) ≤ X.x (s+j)+p := by
      by_contra! hgt
      have hb := X.next_le (s+j)
      obtain ⟨d,hd,hdG,hdiv⟩ := rough (X.x (s+j+1)-X.x (s+j)) (by omega) (by omega)
      obtain ⟨u,v,hsum,hleft,hright,hpen⟩ := choose_window hG hH hj hjH hd hdG
      have left := shorter u s (by omega)
      have right := shorter v (s+u+d+1) (by omega)
      rw [show s+u+d+1+v=s+H by omega] at right
      have hpH : H*p=u*p+d*p+p+v*p := by rw [← hsum]; ring
      have ctl := Nat.mul_le_mul_right g hpen
      have long : X.x (s+u)+d*k < X.x (s+u+d+1) := by
        have dk : d*k=d*p+d*g := by rw [hk]; ring
        nlinarith only [left,right,hbad,hpH,ctl,hp,dk]
      exact X.local_avoids hd hpos (show s+u < s+j by omega)
        (show s+j+1 ≤ s+u+d by omega) long hdiv
    have middle (n : ℕ) (hn : 1+n < H) : X.x (s+1+n) ≤ X.x (s+1)+n*p := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep := gap (1+n) (by omega) (by omega)
        rw [← Nat.add_assoc] at hstep
        have prev := ih (by omega)
        rw [Nat.succ_mul,← Nat.add_assoc]
        omega
    have hfirst := X.next_le s
    have hlast := X.next_le (s+1+(H-2))
    have hmid := middle (H-2) (by omega)
    rw [show s+1+(H-2)+1=s+H by omega] at hlast
    have hj : (H-2)*p+2*p=H*p := by rw [← Nat.add_mul]; congr 1; omega
    omega

end Erdos142PrimeGap.HittingSequence
#print axioms Erdos142PrimeGap.HittingSequence.threshold_span
