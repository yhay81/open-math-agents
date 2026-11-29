import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5

/-! Affine projections of an ordinary progression in a digit box with a separating digit. -/
namespace Erdos142LayerProduct

theorem split_digits {k n a d : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (u v : ℕ → ℕ) (lo : ∀ i < k, 1 ≤ u i ∧ u i ≤ n)
    (rep : ∀ i < k, (a:ℤ)+(i:ℤ)*d+(2*n:ℤ)=(u i:ℤ)+(2*n:ℤ)*v i) :
    ∃ x y : ℤ, (d:ℤ)=x+2*n*y ∧
      ∀ i < k, (u i:ℤ)=(u 0:ℤ)+i*x ∧ (v i:ℤ)=(v 0:ℤ)+i*y := by
  let x : ℤ := (u 1:ℤ)-u 0
  let y : ℤ := (v 1:ℤ)-v 0
  have start := rep 0 (by omega)
  have one := rep 1 (by omega)
  norm_num only [Nat.cast_zero,Nat.cast_one,zero_mul,one_mul,add_zero] at start one
  have base : (d:ℤ)=x+2*n*y := by dsimp [x,y]; linarith only [start,one]
  have step (i : ℕ) (hi : i+1 < k) :
      (u (i+1):ℤ)-u i=x ∧ (v (i+1):ℤ)-v i=y := by
    have l0 := lo 0 (by omega)
    have l1 := lo 1 (by omega)
    have li := lo i (by omega)
    have ls := lo (i+1) hi
    have pi := rep i (by omega)
    have ps := rep (i+1) hi
    push_cast at ps
    have diff : (d:ℤ)=(u (i+1):ℤ)-u i+2*n*((v (i+1):ℤ)-v i) := by linarith only [pi,ps]
    have range₁ : -(n:ℤ)<x ∧ x<(n:ℤ) := by dsimp [x]; omega
    have range₂ : -(n:ℤ)<(u (i+1):ℤ)-u i ∧ (u (i+1):ℤ)-u i<(n:ℤ) := by omega
    have nonneg : 0 ≤ (2*n:ℤ) := by positivity
    have high : (v (i+1):ℤ)-v i=y := by
      by_contra h
      rcases lt_or_gt_of_ne h with neg | pos
      · have le : (v (i+1):ℤ)-v i+1 ≤ y := by omega
        have mul := mul_le_mul_of_nonneg_left le nonneg
        linarith
      · have le : y+1 ≤ (v (i+1):ℤ)-v i := by omega
        have mul := mul_le_mul_of_nonneg_left le nonneg
        linarith
    rw [high] at diff
    exact ⟨by linarith only [diff,base],high⟩
  refine ⟨x,y,base,?_⟩
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨low,high⟩ := step i hi
    obtain ⟨p,q⟩ := ih (by omega)
    push_cast
    constructor <;> linarith

theorem slope_zero {k : ℕ} (hk : 2 ≤ k) (S : Finset ℕ) (u : ℕ → ℕ)
    (free : ¬∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d ∈ S)
    (mem : ∀ i < k, u i∈S) {v : ℤ} (aff : ∀ i < k, (u i:ℤ)=(u 0:ℤ)+i*v) :
    v=0 := by
  by_contra h
  apply free
  rcases lt_or_gt_of_ne h with neg | pos
  · refine ⟨u (k-1),(-v).toNat,by omega,?_⟩
    intro i hi
    have hai := aff (k-1-i) (by omega)
    have hak := aff (k-1) (by omega)
    have sub : ((k-1-i : ℕ):ℤ)=(k-1:ℕ)- (i:ℤ) := by omega
    have cast : (((-v).toNat:ℕ):ℤ) = -v := Int.toNat_of_nonneg (by omega)
    have eq : u (k-1)+i*(-v).toNat=u (k-1-i) := by
      zify
      rw [cast]
      rw [sub] at hai
      linarith only [hai,hak]
    rw [eq]
    exact mem _ (by omega)
  · refine ⟨u 0,v.toNat,by omega,?_⟩
    intro i hi
    have eq : u 0+i*v.toNat=u i := by
      zify
      rw [Int.toNat_of_nonneg pos.le]
      exact (aff i hi).symm
    rw [eq]
    exact mem i hi

end Erdos142LayerProduct

/- Finite separated digit boxes. The extremizer and progression interface are due to @mucoucah (lower.R3). -/
namespace Erdos142LayerProduct
open Erdos142 Finset

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

theorem pair_box {k n M : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {S T : Finset ℕ} (sin : S ⊆ Icc 1 n) (tin : T ⊆ Icc 1 M)
    (sf : (S : Set ℕ).IsAPOfLengthFree k) (tf : (T : Set ℕ).IsAPOfLengthFree k) :
    ∃ U : Finset ℕ, U ⊆ Icc 1 (2*n*M) ∧ (U : Set ℕ).IsAPOfLengthFree k ∧
      U.card=S.card*T.card := by
  classical
  let code (z : ℕ × ℕ) := z.1+2*n*(z.2-1)
  let U := (S ×ˢ T).image code
  have injective : Set.InjOn code (↑(S ×ˢ T) : Set (ℕ × ℕ)) := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd eq
    obtain ⟨sa,tb⟩ := mem_product.mp hab
    obtain ⟨sc,td⟩ := mem_product.mp hcd
    obtain ⟨ha,han⟩ := mem_Icc.mp (sin sa)
    obtain ⟨hc,hcn⟩ := mem_Icc.mp (sin sc)
    have hb := (mem_Icc.mp (tin tb)).1
    have hd := (mem_Icc.mp (tin td)).1
    change a+2*n*(b-1)=c+2*n*(d-1) at eq
    have beq : b=d := by
      by_contra h
      rcases lt_or_gt_of_ne h with hlt | hgt
      · have y := Nat.mul_le_mul_left (2*n) (show b-1+1 ≤ d-1 by omega)
        rw [Nat.mul_add,Nat.mul_one] at y
        omega
      · have y := Nat.mul_le_mul_left (2*n) (show d-1+1 ≤ b-1 by omega)
        rw [Nat.mul_add,Nat.mul_one] at y
        omega
    subst d
    exact Prod.ext (by dsimp; omega) rfl
  refine ⟨U,?_,?_,?_⟩
  · intro z hz
    obtain ⟨⟨a,b⟩,hm,rfl⟩ := mem_image.mp hz
    obtain ⟨sa,tb⟩ := mem_product.mp hm
    have ha := mem_Icc.mp (sin sa)
    have hb := mem_Icc.mp (tin tb)
    have m := Nat.mul_le_mul_left (2*n) (show (b-1)+1 ≤ M by omega)
    rw [Nat.mul_add,Nat.mul_one] at m
    apply mem_Icc.mpr
    dsimp [code]
    omega
  · apply (apFree_iff hk).mpr
    rintro ⟨a,d,hd,hits⟩
    have ex : ∀ i, i<k → ∃ b∈S, ∃ c∈T, a+i*d=b+2*n*(c-1) := by
      intro i hi
      obtain ⟨⟨b,c⟩,mem,eq⟩ := mem_image.mp (hits i hi : a+i*d∈U)
      obtain ⟨sb,tc⟩ := mem_product.mp mem
      exact ⟨b,sb,c,tc,eq.symm⟩
    choose! u su v tv eq using ex
    have lo (i : ℕ) (hi : i<k) := mem_Icc.mp (sin (su i hi))
    have rep (i : ℕ) (hi : i<k) :
        (a:ℤ)+(i:ℤ)*d+(2*n:ℤ)=(u i:ℤ)+(2*n:ℤ)*v i := by
      have pos := (mem_Icc.mp (tin (tv i hi))).1
      have val := eq i hi
      zify at val
      rw [Nat.cast_sub pos] at val
      push_cast at val
      linarith only [val]
    obtain ⟨x,y,dx,ux⟩ := split_digits hk hn u v lo rep
    have hx := slope_zero hk S u ((apFree_iff hk).mp sf) su (fun i hi => (ux i hi).1)
    have hy := slope_zero hk T v ((apFree_iff hk).mp tf) tv (fun i hi => (ux i hi).2)
    rw [hx,hy] at dx
    simp at dx
    omega
  · change ((S ×ˢ T).image code).card=S.card*T.card
    rw [card_image_of_injOn injective,card_product]

theorem powers_box {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ∀ t : ℕ, ∃ U : Finset ℕ, U ⊆ Icc 1 ((2*n)^t) ∧ (U : Set ℕ).IsAPOfLengthFree k ∧
      U.card=(r k n)^t := by
  obtain ⟨S,sub,free,card⟩ := exists_maximizer hk n
  intro t
  induction t with
  | zero =>
    refine ⟨{1},by simp,?_,by simp⟩
    apply (apFree_iff hk).mpr
    rintro ⟨a,d,hd,hits⟩
    have h0 := hits 0 (by omega)
    have h1 := hits 1 (by omega)
    simp at h0 h1
    omega
  | succ t ih =>
    obtain ⟨T,subT,freeT,size⟩ := ih
    obtain ⟨U,subU,freeU,prod⟩ := pair_box hk hn sub subT free freeT
    refine ⟨U,?_,freeU,?_⟩
    · simpa only [pow_succ',Nat.mul_assoc] using subU
    · rw [prod,size,← card,pow_succ']

end Erdos142LayerProduct

/- Every subset of the full digit product contributes to the prescribed free layer. -/
namespace Erdos142LayerProduct
open Erdos142 Finset
open scoped Classical

theorem sparse_product :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5.H1 := by
  classical
  intro k n hk hn
  let m := (2*n)^(k-1)
  let big := Icc 1 ((2*n)^k)
  obtain ⟨U,sub,free,card⟩ := powers_box (by omega : 2 ≤ k) (by omega : 1 ≤ n) k
  have fam : U.powersetCard m ⊆
      (big.powersetCard m).filter (fun S => (S : Set ℕ).IsAPOfLengthFree k) := by
    intro S hs
    obtain ⟨inc,size⟩ := mem_powersetCard.mp hs
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨inc.trans sub,size⟩,?_⟩
    apply (apFree_iff (by omega : 1<k)).mpr
    rintro ⟨a,d,hd,terms⟩
    exact (apFree_iff (by omega : 1<k)).mp free ⟨a,d,hd,fun i hi => inc (terms i hi)⟩
  have bound := card_le_card fam
  rw [card_powersetCard,card] at bound
  apply bound.trans
  apply card_le_card_of_injOn (fun S : Finset ℕ => (S : Set ℕ)) _ Finset.coe_injective.injOn
  intro S hS
  obtain ⟨layerS,freeS⟩ := mem_filter.mp hS
  apply mem_filter.mpr
  refine ⟨?_,freeS⟩
  change (S : Set ℕ) ∈ Finset.sup (big.powersetCard m) (fun T => ({(T : Set ℕ)} : Finset (Set ℕ)))
  exact Finset.mem_sup.mpr ⟨S,layerS,Finset.mem_singleton_self _⟩

end Erdos142LayerProduct

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5.H1 :=
  Erdos142LayerProduct.sparse_product
