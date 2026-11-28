import CyclicFiberPowers
import QuadraticColor
import Mathlib.Tactic

/-! Four independent affine maps select a progression-free set with uniformly popular differences. -/

/- Exact mean and upper variance for affine pairs tested on any fixed set of starting sites. -/
namespace Erdos142ColorOverlap
open Finset Erdos142AffineSampling
open scoped BigOperators Classical

noncomputable def permutations (F : Type*) [Field F] [Fintype F] : Finset (F×F) :=
  univ.filter fun u => u.1≠0

abbrev Auto (F : Type*) [Field F] [Fintype F] := ↥(permutations F)

variable {F : Type*} [Field F] [Fintype F]

instance : Nonempty (Auto F) := ⟨⟨(1,0),by simp [permutations]⟩⟩

theorem slope (a : Auto F) : a.val.1≠0 := (mem_filter.mp a.property).2

private theorem auto_card : (Fintype.card (Auto F):ℝ) = ((Fintype.card F:ℝ)-1)*(Fintype.card F:ℝ) := by
  classical
  have eq : permutations F=(univ.erase (0:F)) ×ˢ (univ : Finset F) := by ext x; simp [permutations]
  have cp : 1≤ Fintype.card F := Fintype.card_pos
  simp [Fintype.card_coe,eq,Nat.cast_sub cp]

private theorem extend_zero (f : F×F→ℝ) (hz : ∀u : F×F, u.1=0 → f u=0) :
    (∑ a : Auto F,f a.val) = ∑ a : F×F,f a := by
  classical
  rw [(permutations F).sum_coe_sort]
  simp only [permutations,sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases ha : a.1=0 <;> simp [ha,hz]

noncomputable def density (S : Finset F) : ℝ := (S.card:ℝ)/(Fintype.card F:ℝ)

noncomputable def bit (S : Finset F) (u : Auto F) (x : F) := active S u.val x

theorem bit_eq (S : Finset F) (a : Auto F) (x : F) :
    bit S a x = if ev a.val x∈S then (1:ℝ) else 0 := by
  simp [bit,active,slope a,indicator]

private theorem bitmean (S : Finset F) (x : F) : (𝔼 a : Auto F, bit S a x) = density S := by
  have p1 : (1:ℝ)< Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α:=F)
  rw [Fintype.expect_eq_sum_div_card,auto_card]
  simp only [bit]
  rw [extend_zero (fun u => active S u x) (fun u hu => by simp [active,hu]),sum_active,density]
  field_simp [sub_ne_zero.mpr p1.ne']

private theorem bitpair (S : Finset F) {x y : F} (xy : x≠y) :
    (𝔼 a : Auto F, bit S a x * bit S a y) ≤ (density S)^2 := by
  rw [Fintype.expect_eq_sum_div_card,auto_card]
  simp only [bit]
  rw [extend_zero (fun u => active S u x * active S u y) (fun u hu => by simp [active,hu]),
    sum_active_two S xy,density,div_pow]
  let p : ℝ := Fintype.card F
  let s : ℝ := S.card
  have p1 : 1 < p := by dsimp [p]; exact_mod_cast Fintype.one_lt_card (α:=F)
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have le : s ≤ p := by dsimp [s,p]; exact_mod_cast card_le_univ S
  change (s^2-s)/((p-1)*p) ≤ s^2/p^2
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_nonneg (mul_nonneg hs (by linarith : 0≤ p)) (sub_nonneg.mpr le)]

theorem pair_expect {U V : Type*} [Fintype U] [Fintype V] (f : U→ℝ) (g : V→ℝ) :
    (𝔼 a : U×V,f a.1*g a.2)=(𝔼 a : U,f a)*(𝔼 b : V,g b) := by
  rw [←univ_product_univ,expect_product]
  exact (Fintype.expect_mul_expect f g).symm

noncomputable def point (S : Finset F) (h x : F) (q : Auto F × Auto F) : ℝ :=
  bit S q.1 x * bit S q.2 (x+h)

theorem pointmean (S : Finset F) (h x : F) : (𝔼 q,point S h x q)=density S^2 := by
  simpa only [point,bitmean,pow_two] using
    pair_expect (fun a : Auto F => bit S a x) (fun a : Auto F => bit S a (x+h))

private theorem pointpair (S : Finset F) (h : F) {x y : F} (xy : x≠y) :
    (𝔼 q,point S h x q*point S h y q)≤(density S^2)^2 := by
  have nn (t v : F) : 0≤(𝔼 a : Auto F, bit S a t*bit S a v) := by
    apply expect_nonneg
    intro a _
    rw [bit_eq,bit_eq]
    split_ifs <;> norm_num
  calc
    _ = 𝔼 q : Auto F × Auto F, (bit S q.1 x*bit S q.1 y)*(bit S q.2 (x+h)*bit S q.2 (y+h)) := by
      apply expect_congr rfl
      intro q _
      dsimp [point]
      ring
    _ = (𝔼 a : Auto F,bit S a x*bit S a y)*(𝔼 a : Auto F,bit S a (x+h)*bit S a (y+h)) :=
      pair_expect (fun a : Auto F => bit S a x*bit S a y) (fun a : Auto F => bit S a (x+h)*bit S a (y+h))
    _ ≤ (density S^2)*(density S^2) :=
      mul_le_mul (bitpair S xy) (bitpair S (by simpa using xy : x+h≠y+h)) (nn (x+h) (y+h)) (sq_nonneg _)
    _ = _ := (pow_two _).symm

noncomputable def allowed (S E : Finset F) (h : F) (q : Auto F × Auto F) : Finset F :=
  E.filter fun x => ev q.1.val x∈S ∧ ev q.2.val (x+h)∈S

theorem allowed_mem (S E : Finset F) (h : F) (q : Auto F × Auto F) (x : F) :
    x∈allowed S E h q ↔ x∈E ∧ ev q.1.val x∈S ∧ ev q.2.val (x+h)∈S := by
  simp [allowed]

theorem sum_points (S E : Finset F) (h : F) (q : Auto F × Auto F) :
    ∑ x ∈ E, point S h x q = ((allowed S E h q).card:ℝ) := by
  rw [allowed,←sum_boole]
  apply sum_congr rfl
  intro x _
  simp only [point,bit_eq]
  split_ifs <;> simp_all

/-- The exact mean of the number of selected starts in E. -/
theorem mean (S E : Finset F) (h : F) :
    (𝔼 q : Auto F × Auto F, ((allowed S E h q).card:ℝ)) = E.card*density S^2 := by
  simp only [←sum_points,expect_sum_comm,pointmean,sum_const,nsmul_eq_mul]

/-- Pairwise nonpositive correlations give the claimed variance bound for every h, including zero. -/
theorem variance (S E : Finset F) (h : F) :
    (𝔼 q : Auto F × Auto F, (((allowed S E h q).card:ℝ)-E.card*density S^2)^2) ≤
      E.card*density S^2 := by
  classical
  let r := density S^2
  let Y (q : Auto F × Auto F) (x : F) := point S h x q - r
  have product (x y : F) :
      (𝔼 q, Y q x*Y q y) = (𝔼 q,point S h x q*point S h y q)-r^2 := by
    simp only [Y,sub_mul,mul_sub,expect_sub_distrib,←mul_expect,←expect_mul,Fintype.expect_const,pointmean]
    dsimp [r]
    ring
  have second (x : F) : (𝔼 q,point S h x q*point S h x q)=r := by
    rw [show r=(𝔼 q,point S h x q) from (pointmean S h x).symm]
    apply expect_congr rfl
    intro q _
    simp only [point,bit_eq]
    split_ifs <;> norm_num
  have pair (x y : F) : (𝔼 q,Y q x*Y q y) ≤ if x=y then r else 0 := by
    rw [product]
    by_cases he : x=y
    · subst y
      simpa only [ite_true,second] using (sub_le_self r (sq_nonneg r))
    · simp only [if_neg he,sub_nonpos]
      exact pointpair S h he
  have sumY (q : Auto F × Auto F) : ∑ x∈E,Y q x=((allowed S E h q).card:ℝ)-E.card*r := by
    simp [Y,sum_sub_distrib,sum_points]
  calc
    _ = 𝔼 q : Auto F × Auto F, ∑ x∈E, ∑ y∈E,Y q x*Y q y := by
      apply expect_congr rfl
      intro q _
      change (((allowed S E h q).card:ℝ)-E.card*r)^2=_
      rw [←sumY,pow_two,sum_mul]
      simp only [mul_sum]
    _ = ∑ x∈E, ∑ y∈E, 𝔼 q,Y q x*Y q y := by simp_rw [expect_sum_comm]
    _ ≤ ∑ x∈E, ∑ y∈E, if x=y then r else 0 := sum_le_sum (fun x _ => sum_le_sum (fun y _ => pair x y))
    _ = _ := by simp [r]

end Erdos142ColorOverlap

namespace Erdos142ColorOverlap
open Finset
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F]

/-- Chebyshev's inequality for a relative threshold below the true mean. -/
theorem weak (S E : Finset F) (h : F) {L : ℝ} (hp : 0 < L)
    (bound : L ≤ E.card*density S^2) :
    (𝔼 q : Auto F × Auto F, if ((allowed S E h q).card:ℝ)< L/2 then (1:ℝ) else 0) ≤ 4/L := by
  let μ := (E.card:ℝ)*density S^2
  have pos : 0<μ := hp.trans_le bound
  let B (q : Auto F × Auto F) : ℝ := if ((allowed S E h q).card:ℝ)< L/2 then 1 else 0
  have each (q : Auto F × Auto F) : B q*(μ/2)^2 ≤ (((allowed S E h q).card:ℝ)-μ)^2 := by
    by_cases low : ((allowed S E h q).card:ℝ)< L/2
    · rw [show B q=1 from if_pos low,one_mul]
      have hi : μ/2 ≤ μ-((allowed S E h q).card:ℝ) := by change L≤μ at bound; linarith
      nlinarith only [pow_le_pow_left₀ (show 0≤μ/2 by positivity) hi 2]
    · simpa only [B,if_neg low,zero_mul] using sq_nonneg (((allowed S E h q).card:ℝ)-μ)
  have second : (𝔼 q, B q)*(μ/2)^2 ≤ μ := by
    rw [Finset.expect_mul]
    exact (expect_le_expect (fun q _ => each q)).trans (variance S E h)
  calc
    _ ≤ 4/μ := by
      change (𝔼 q, B q)≤4/μ
      apply (le_div_iff₀ pos).mpr
      apply (mul_le_mul_iff_left₀ pos).mp
      nlinarith only [second]
    _ ≤ _ := by gcongr

/-- The four affine maps are fixed once. Each nonzero offset has many working
starts from its first or its second prescribed class of admissible sites. -/
theorem all_offsets (S : Finset F) (E₀ E₁ : F→Finset F) {L : ℝ} (pos : 0< L)
    (lo₀ : ∀ h : F, h≠0 → L≤(E₀ h).card*density S^2)
    (lo₁ : ∀ h : F, h≠0 → L≤(E₁ h).card*density S^2)
    (budget : ((Fintype.card F:ℝ)-1)*(4/L)^2<1) :
    ∃ u : Fin 4 → Auto F, ∀ h : F, h≠0 →
      L/2≤((allowed S (E₀ h) h (u 0,u 1)).card:ℝ) ∨
      L/2≤((allowed S (E₁ h) h (u 2,u 3)).card:ℝ) := by
  classical
  let H := (univ : Finset F).erase 0
  let Q := Auto F × Auto F
  let B (E : F→Finset F) (h : F) (q : Q) : ℝ :=
    if ((allowed S (E h) h q).card:ℝ)< L/2 then 1 else 0
  let W (q : Q×Q) (h : F) := B E₀ h q.1 * B E₁ h q.2
  have nn (E : F→Finset F) (h : F) (q : Q) : 0≤ B E h q := by dsimp only [B]; split <;> norm_num
  have single (h : F) (hh : h∈H) : (𝔼 q : Q×Q,W q h) ≤ (4/L)^2 := by
    have nz : h≠0 := (mem_erase.mp hh).1
    rw [show (𝔼 q : Q×Q,W q h)=(𝔼 q : Q,B E₀ h q)*(𝔼 q : Q,B E₁ h q) from pair_expect (B E₀ h) (B E₁ h),pow_two]
    exact mul_le_mul (weak S _ h pos (lo₀ h nz)) (weak S _ h pos (lo₁ h nz))
      (expect_nonneg (fun q _ => nn E₁ h q)) (by positivity)
  have part : (H.card:ℝ) = Fintype.card F-1 := by
    have hp : 1≤ Fintype.card F := Fintype.card_pos
    simp [H,Nat.cast_sub hp]
  have total : (𝔼 q : Q×Q, ∑ h∈H,W q h)<1 := by
    rw [expect_sum_comm]
    exact (sum_le_sum (fun h hh => single h hh)).trans_lt (by simpa only [sum_const,nsmul_eq_mul,part] using budget)
  obtain ⟨q,_,low⟩ := exists_lt_of_expect_lt univ_nonempty total
  refine ⟨![q.1.1,q.1.2,q.2.1,q.2.2],fun h nz => ?_⟩
  change L/2≤((allowed S (E₀ h) h q.1).card:ℝ) ∨ L/2≤((allowed S (E₁ h) h q.2).card:ℝ)
  by_contra! hh
  have point := (single_le_sum (fun h _ => mul_nonneg (nn E₀ h q.1) (nn E₁ h q.2))
    (mem_erase.mpr ⟨nz,mem_univ h⟩ : h∈H)).trans_lt low
  simp only [B,if_pos hh.1,if_pos hh.2,one_mul,lt_self_iff_false] at point

end Erdos142ColorOverlap

namespace Erdos142QuadraticAnchor
open Finset Erdos142QuadraticColor Erdos142ColorOverlap Erdos142AffineSampling Erdos142FiberCRT
open scoped Classical

noncomputable def sites {p : ℕ} [NeZero p] (A B C h : ZMod p) (j l : Fin 4) : Finset (ZMod p) :=
  univ.filter fun x => near (quadratic A B C x) j ∧ near (quadratic A B C (x+h)) l

/-- Inject the accepted starts of a designated color pair into the complete set
of starts in the colored sample. -/
theorem included {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) (A B C h : ZMod p)
    (u : Fin 4 → Auto (ZMod p)) (j l : Fin 4) :
    let V := sample A B C (fun _ => S) (fun c => (u c).val.1) (fun c => (u c).val.2)
    allowed S (sites A B C h j l) h (u j,u l) ⊆ starts V V h := by
  classical
  intro V x hx
  obtain ⟨colors,hxS,hyS⟩ := (allowed_mem ..).mp hx
  obtain ⟨hxj,hyl⟩ := (mem_filter.mp colors).2
  apply (starts_mem ..).mpr
  constructor
  · exact mem_filter.mpr ⟨mem_univ _,j,hxj,slope _,hxS⟩
  · exact mem_filter.mpr ⟨mem_univ _,l,hyl,slope _,hyS⟩

/-- A deterministic lower bound on the number of admissible starts per color
pair is the only input from equidistribution. All other steps are finite. -/
theorem anchor {p k : ℕ} [Fact p.Prime] (hk : 5≤ k)
    (A B C : ZMod p) (S : Finset (ZMod p)) (hf : free k S) {L : ℝ} (pos : 0< L)
    (lo₀ : ∀ h : ZMod p, h≠0 → L≤(sites A B C h 0 1).card*density S^2)
    (lo₁ : ∀ h : ZMod p, h≠0 → L≤(sites A B C h 2 3).card*density S^2)
    (budget : ((p:ℝ)-1)*(4/L)^2<1) :
    ∃ V : Finset (ZMod p), free k V ∧ ∀h, L/2 ≤ ((starts V V h).card:ℝ) := by
  classical
  obtain ⟨u,all⟩ := all_offsets S (fun h => sites A B C h 0 1) (fun h => sites A B C h 2 3)
    pos lo₀ lo₁ (by simpa only [ZMod.card] using budget)
  let V := sample A B C (fun _ => S) (fun c => (u c).val.1) (fun c => (u c).val.2)
  have nonzero (h : ZMod p) (hh : h≠0) : L/2 ≤ ((starts V V h).card:ℝ) := by
    rcases all h hh with lhs|rhs
    · exact lhs.trans (Nat.cast_le.mpr (card_le_card (included S A B C h u 0 1)))
    · exact rhs.trans (Nat.cast_le.mpr (card_le_card (included S A B C h u 2 3)))
  refine ⟨V,sample_free hk A B C _ _ _ (fun _ => hf),fun h => ?_⟩
  by_cases h0 : h=0
  · subst h
    have z : starts V V 0=V := by ext x; simp [starts]
    rw [z]
    exact (nonzero 1 one_ne_zero).trans (Nat.cast_le.mpr (starts_card_le V V 1))
  · exact nonzero h h0

end Erdos142QuadraticAnchor
