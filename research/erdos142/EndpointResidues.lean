import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3
import Mathlib

/-!
# An endpoint in the omitted residue class

For a prime `p` smaller than the progression length, put extremizers in the
nonzero residue classes and retain the right endpoint in the zero class.
This strengthens the four-fiber construction for length six in @Finnders2207's
event note 67720. The extremizer and progression lemmas come from
@mucoucah's reduction R3 (lefttosolve2/open-math-agents, PR 7180).
-/

namespace Erdos142Endpoint

open Finset Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R3

private theorem residue_hit {p a d : ℕ} (hp : p.Prime) (hd : ¬p ∣ d) :
    ∃ i < p, p ∣ a + i * d := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hnz : (d : ZMod p) ≠ 0 := fun h => hd ((ZMod.natCast_eq_zero_iff d p).mp h)
  let z : ZMod p := -(a : ZMod p) / d
  refine ⟨z.val, z.val_lt, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  dsimp [z]
  field_simp
  ring

/-- Each nonzero residue class carries a copy of an extremizer. The last
point of the interval can then be added to the previously empty zero class. -/
private theorem endpoint_construction {k p n : ℕ} (hp : p.Prime) (hpk : p < k) (hn : 0 < n) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 (p*n) ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = (p-1) * r k n + 1 ∧ ∀ z ∈ S, p ∣ z → z = p*n := by
  classical
  have hk : 1 < k := lt_trans hp.one_lt hpk
  obtain ⟨A, hA, hf, hcard⟩ := exists_maximizer hk n
  let D := Ico 1 p
  let pack (v : ℕ × ℕ) := p * (v.1 - 1) + v.2
  let B := (A ×ˢ D).image pack
  let S := insert (p * n) B
  have bounds {v : ℕ × ℕ} (hv : v ∈ A ×ˢ D) :
      (1 ≤ v.1 ∧ v.1 ≤ n) ∧ 1 ≤ v.2 ∧ v.2 < p :=
    ⟨mem_Icc.mp (hA (mem_product.mp hv).1), mem_Ico.mp (mem_product.mp hv).2⟩
  have low {v : ℕ × ℕ} (hv : v ∈ A ×ˢ D) : pack v % p = v.2 := by
    dsimp [pack]
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (bounds hv).2.2]
  have high {v : ℕ × ℕ} (hv : v ∈ A ×ˢ D) : pack v / p = v.1 - 1 := by
    dsimp [pack]
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (bounds hv).2.2, Nat.zero_add]
  have nodiv {z : ℕ} (hz : z ∈ B) : ¬p ∣ z := by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
    intro h
    have hh := (Nat.dvd_iff_mod_eq_zero.mp h)
    rw [low hv] at hh
    exact (bounds hv).2.1.not_gt (by omega)
  have hupper {v : ℕ × ℕ} (hv : v ∈ A ×ˢ D) : pack v < p * n := by
    have h := bounds hv
    have hm := Nat.mul_le_mul_left p (show v.1 - 1 + 1 ≤ n by omega)
    rw [Nat.mul_add_one] at hm
    dsimp [pack]
    omega
  have sub : S ⊆ Icc 1 (p * n) := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hb
    · exact mem_Icc.mpr ⟨Nat.mul_pos hp.pos hn, le_rfl⟩
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
      have hu := hupper hv
      have hl := (bounds hv).2.1
      exact mem_Icc.mpr ⟨by dsimp [pack]; omega, hu.le⟩
  have cardB : B.card = (p-1) * r k n := by
    have hi : Set.InjOn pack (A ×ˢ D : Finset _) := by
      intro v hv w hw he
      have hx := congrArg (fun x => x / p) he
      have hy := congrArg (fun x => x % p) he
      change pack v / p = pack w / p at hx
      change pack v % p = pack w % p at hy
      rw [high hv, high hw] at hx
      rw [low hv, low hw] at hy
      have hv' := (bounds hv).1.1
      have hw' := (bounds hw).1.1
      exact Prod.ext (by omega) hy
    dsimp [B,D] at *
    rw [card_image_of_injOn hi, card_product, Nat.card_Ico, hcard, Nat.mul_comm]
  have nB : p*n ∉ B := fun h => nodiv h (dvd_mul_right p n)
  have cardS : S.card = (p-1) * r k n + 1 := by
    simp [S, card_insert_of_notMem nB, cardB]
  have onlyEnd {z : ℕ} (hz : z ∈ S) (hdiv : p ∣ z) : z = p*n := by
    rcases mem_insert.mp hz with he | hb
    · exact he
    · exact (nodiv hb hdiv).elim
  refine ⟨S, sub, ?_, cardS, fun z hz hdiv ↦ onlyEnd hz hdiv⟩
  rw [apFree_iff hk]
  rintro ⟨a, d, hd, hall⟩
  have hterms (i : ℕ) (hi : i < k) : a + i*d ∈ S := hall i hi
  by_cases hdvd : p ∣ d
  · obtain ⟨e, rfl⟩ := hdvd
    have he : 0 < e := Nat.pos_of_mul_pos_left hd
    have h0 : a ∈ S := by simpa using hterms 0 (by omega)
    have ha : ¬p ∣ a := by
      intro ha
      have h1 := hterms 1 (by omega)
      simp only [Nat.one_mul] at h1
      have he0 := onlyEnd h0 ha
      have he1 := onlyEnd h1 (dvd_add ha (dvd_mul_right p e))
      omega
    apply (apFree_iff hk).mp hf
    refine ⟨a / p + 1, e, he, fun i hi => ?_⟩
    have hshift : a + i * (p * e) = a + p * (i * e) := by ring
    have hB : a + i * (p * e) ∈ B := by
      rcases mem_insert.mp (hterms i hi) with h | h
      · rw [hshift] at h
        have hz : p ∣ a + p * (i * e) := h ▸ dvd_mul_right p n
        exact (ha ((Nat.dvd_add_left (dvd_mul_right p (i*e))).mp hz)).elim
      · exact h
    obtain ⟨v, hv, hval⟩ := mem_image.mp hB
    have hx := congrArg (fun x => x / p) hval
    change pack v / p = (a + i * (p * e)) / p at hx
    rw [high hv, hshift, Nat.add_mul_div_left _ _ hp.pos] at hx
    have hv' := (bounds hv).1.1
    rw [show a / p + 1 + i * e = v.1 by omega]
    exact (mem_product.mp hv).1
  · obtain ⟨i, hi, hdiv⟩ := residue_hit hp hdvd
    have hend := onlyEnd (hterms i (by omega)) hdiv
    have hnext := (mem_Icc.mp (sub (hterms (i+1) (by omega)))).2
    rw [Nat.add_mul, Nat.one_mul] at hnext
    omega

/-- Adding one endpoint to the nonzero fibers of a prime modulus. -/
theorem prime_endpoint {k p n : ℕ} (hp : p.Prime) (hpk : p < k) (hn : 0 < n) :
    (p - 1) * r k n + 1 ≤ r k (p * n) := by
  obtain ⟨S, hs, hf, hc, -⟩ := endpoint_construction hp hpk hn
  simpa only [hc] using card_le_r hs hf

/-- Both endpoints may be added when their difference is divisible by the square of the modulus. -/
theorem prime_square_endpoints {k p m : ℕ} (hp : p.Prime) (hpk : p < k) (hm : 0 < m) :
    (p - 1) * r k (p*m) + 2 ≤ r k (p^2*m+1) := by
  classical
  have hk : 1 < k := lt_trans hp.one_lt hpk
  let n := p*m
  have hn : 0 < n := Nat.mul_pos hp.pos hm
  obtain ⟨S, hS, hf, hc, hzero⟩ := endpoint_construction hp hpk hn
  let T := insert 0 S
  have h0 : 0 ∉ S := by
    intro h
    exact Nat.not_succ_le_zero _ (mem_Icc.mp (hS h)).1
  have hT : (T : Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff hk).mpr
    rintro ⟨a, d, hd, hall⟩
    have hpos (i : ℕ) (hi : i < k) (h : 0 < a+i*d) : a+i*d ∈ S := by
      rcases mem_insert.mp (hall i hi) with hz | hin
      · omega
      · exact hin
    by_cases ha : a = 0
    · subst a
      have hpdpos : 0 < p*d := Nat.mul_pos hp.pos hd
      have hterm : p*d ∈ S := by simpa using hpos p hpk (by omega)
      have hpdeq := hzero _ hterm (dvd_mul_right p d)
      have hdn : d = n := Nat.eq_of_mul_eq_mul_left hp.pos hpdeq
      have hdterm : d ∈ S := by simpa using hpos 1 (by omega) (by simpa)
      have dvdn : p ∣ n := dvd_mul_right p m
      have hdeq := hzero _ hdterm (hdn.symm ▸ dvdn)
      have hlt : n < p*n := by
        calc n = 1*n := (one_mul _).symm
             _ < p*n := Nat.mul_lt_mul_of_pos_right hp.one_lt hn
      omega
    · exact (apFree_iff hk).mp hf ⟨a, d, hd, fun i hi => hpos i hi (by omega)⟩
  let U := T.image (fun x => x+1)
  have hu : U ⊆ Icc 1 (p^2*m+1) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have hh : x ≤ p*n := by
      rcases mem_insert.mp hx with rfl | h
      · exact Nat.zero_le _
      · exact (mem_Icc.mp (hS h)).2
    have he : p^2*m = p*n := by dsimp [n]; ring
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hfree : (U : Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff hk).mpr
    rintro ⟨a,d,hd,hall⟩
    have ha : 1 ≤ a := by
      have hh : a ∈ U := by simpa using hall 0 (by omega)
      exact (mem_Icc.mp (hu hh)).1
    apply (apFree_iff hk).mp hT
    refine ⟨a-1,d,hd,fun i hi ↦ ?_⟩
    obtain ⟨v,hv,he⟩ := mem_image.mp (hall i hi)
    change v+1 = a+i*d at he
    rw [show a-1+i*d = v by omega]
    exact hv
  have hinj : Function.Injective (fun x : ℕ ↦ x+1) := fun _ _ h => Nat.add_right_cancel h
  have hcard : U.card = (p-1)*r k n+2 := by
    rw [show U.card = T.card from card_image_of_injective _ hinj,
      show T.card = S.card + 1 from card_insert_of_notMem h0, hc]
  simpa only [hcard] using card_le_r hu hfree


/-- If the progression has time to make `q` visits to the zero residue,
that fiber may carry an entire `q`-progression-free extremizer. -/
theorem mixed_prime_fibers {k p q n : ℕ} (hp : p.Prime) (hq : 1 < q)
    (hfit : p * q ≤ k) (hn : 0 < n) :
    (p - 1) * r k n + r q n ≤ r k (p * n) := by
  classical
  have hpq : p < p*q := by simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq hp.pos
  have hpk : p < k := lt_of_lt_of_le hpq hfit
  have hk : 1 < k := lt_trans hp.one_lt hpk
  have hqk : q ≤ k := by
    have h := Nat.mul_le_mul_right q hp.one_le
    simp only [one_mul] at h
    exact le_trans h hfit
  obtain ⟨S, hs, hf, hc, hend⟩ := endpoint_construction hp hpk hn
  obtain ⟨A, ha, hfree, hcard⟩ := exists_maximizer hq n
  let B := S.erase (p*n)
  let C := A.image (fun x => p*x)
  let T := B ∪ C
  have nonzero {z : ℕ} (hz : z ∈ B) : ¬p ∣ z := by
    exact fun hzdiv => (mem_erase.mp hz).1 (hend z (mem_erase.mp hz).2 hzdiv)
  have divisible {z : ℕ} (hz : z ∈ C) : p ∣ z := by
    obtain ⟨v, -, rfl⟩ := mem_image.mp hz
    exact dvd_mul_right p v
  have div_fiber {z : ℕ} (hz : z ∈ T) (hdiv : p ∣ z) : z / p ∈ A := by
    rcases mem_union.mp hz with hb | hC
    · exact (nonzero hb hdiv).elim
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hC
    simpa [Nat.mul_div_cancel_left _ hp.pos] using hv
  have bounds : T ⊆ Icc 1 (p*n) := by
    intro z hz
    rcases mem_union.mp hz with hb | hC
    · exact hs (mem_erase.mp hb).2
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hC
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp (ha hv)
    exact mem_Icc.mpr ⟨Nat.mul_pos hp.pos hlo, Nat.mul_le_mul_left p hhi⟩
  have good : (T : Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff hk).mpr
    rintro ⟨a,d,hd,hall⟩
    by_cases hdiv : p ∣ d
    · obtain ⟨e,rfl⟩ := hdiv
      by_cases hstart : p ∣ a
      · obtain ⟨b,rfl⟩ := hstart
        apply (apFree_iff hq).mp hfree
        refine ⟨b,e,Nat.pos_of_mul_pos_left hd,fun i hi => ?_⟩
        have hz : p*(b+i*e) ∈ T := by
          rw [show p*(b+i*e) = p*b + i*(p*e) by ring]
          exact hall i (lt_of_lt_of_le hi hqk)
        simpa only [Finset.mem_coe, Nat.mul_div_cancel_left _ hp.pos] using div_fiber hz (dvd_mul_right p _)
      · apply (apFree_iff hk).mp hf
        refine ⟨a,p*e,hd,fun i hi => ?_⟩
        rcases mem_union.mp (hall i hi) with hb | hC
        · exact (mem_erase.mp hb).2
        have hz := divisible hC
        have hlast : p ∣ i*(p*e) := by use i*e; ring
        exact (hstart ((Nat.dvd_add_left hlast).mp hz)).elim
    · obtain ⟨i, hi, hz⟩ := residue_hit hp hdiv (a := a)
      obtain ⟨b, hb⟩ := hz
      apply (apFree_iff hq).mp hfree
      refine ⟨b,d,hd,fun t ht => ?_⟩
      have htbound := Nat.mul_le_mul_right p (Nat.succ_le_of_lt ht)
      have hindex : i + t*p < k := by
        rw [Nat.succ_mul] at htbound
        rw [Nat.mul_comm p q] at hfit
        omega
      have he : a+(i+t*p)*d = p*(b+t*d) := by
        calc
          a+(i+t*p)*d = (a+i*d)+p*(t*d) := by ring
          _ = p*(b+t*d) := by rw [hb]; ring
      have hm := hall (i+t*p) hindex
      rw [he] at hm
      simpa only [Finset.mem_coe, Nat.mul_div_cancel_left _ hp.pos] using div_fiber hm (dvd_mul_right p _)
  have cardC : C.card = r q n := by
    have hinj : Function.Injective (fun x : ℕ ↦ p*x) :=
      fun _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
    rw [show C.card = A.card from card_image_of_injective _ hinj, ← hcard]
  have disjoint : Disjoint B C := disjoint_left.mpr fun _ hb hC => nonzero hb (divisible hC)
  have hB : S.card ≤ B.card + 1 := by
    by_cases h : p*n ∈ S
    · rw [show B.card + 1 = S.card from card_erase_add_one h]
    · simp [B, erase_eq_of_notMem h]
  have hT : T.card = B.card + C.card := card_union_of_disjoint disjoint
  have hbound := card_le_r bounds good
  omega

end Erdos142Endpoint
