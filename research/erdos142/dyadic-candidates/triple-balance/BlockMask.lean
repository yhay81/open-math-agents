import AffineThinning

/-! Short thickened copies of a three-free integer set inside a prime field. -/
namespace Erdos142AffineThinning

open Finset

def blockMask (p K h : ℕ) (B : Finset ℕ) : Finset (ZMod p) :=
  (B ×ˢ range h).image (fun u => ((K*u.1+u.2:ℕ):ZMod p))

theorem head_unique {K a b i j : ℕ} (hi : i < K) (hj : j < K)
    (h : K*a+i = K*b+j) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab|hba
  · have hm := Nat.mul_le_mul_left K (Nat.succ_le_of_lt hab)
    rw [Nat.mul_succ] at hm
    omega
  · have hm := Nat.mul_le_mul_left K (Nat.succ_le_of_lt hba)
    rw [Nat.mul_succ] at hm
    omega

private theorem digit_lt {K R a i : ℕ} (ha : a < R) (hi : i < K) :
    K*a+i < K*R := by
  have hm := Nat.mul_le_mul_left K (Nat.succ_le_of_lt ha)
  rw [Nat.mul_succ] at hm
  omega

theorem mask_card {p K h R : ℕ} [Fact p.Prime] (B : Finset ℕ)
    (small : B ⊆ range R) (hk : h ≤ K) (fit : K*R ≤ p) :
    (blockMask p K h B).card = B.card*h := by
  classical
  unfold blockMask
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
  intro u hu v hv heq
  obtain ⟨hua, hui⟩ := Finset.mem_product.mp hu
  obtain ⟨hva, hvi⟩ := Finset.mem_product.mp hv
  have iu : u.2 < K := (Finset.mem_range.mp hui).trans_le hk
  have iv : v.2 < K := (Finset.mem_range.mp hvi).trans_le hk
  have lu := (digit_lt (Finset.mem_range.mp (small hua)) iu).trans_le fit
  have lv := (digit_lt (Finset.mem_range.mp (small hva)) iv).trans_le fit
  have values := congrArg ZMod.val heq
  change (((K*u.1+u.2:ℕ):ZMod p)).val = (((K*v.1+v.2:ℕ):ZMod p)).val at values
  rw [ZMod.val_natCast_of_lt lu, ZMod.val_natCast_of_lt lv] at values
  have heads := head_unique iu iv values
  exact Prod.ext heads (by rw [heads] at values; omega)

/-- Bound directed triples, including constant progressions. Each surviving
pair of initial sites uses one common label and two independently chosen offsets. -/
theorem mask_triples {p K h R : ℕ} [Fact p.Prime] (B : Finset ℕ)
    (small : B ⊆ range R) (hk : 2*h ≤ K) (fit : 2*(K*R) ≤ p)
    (free : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a+c=b+b → a=b) :
    cyclicTriples (blockMask p K h B) ≤ B.card*h*h := by
  classical
  let domain := B ×ˢ (range h ×ˢ range h)
  let encode := fun (u : ℕ × ℕ × ℕ) =>
    (((K*u.1+u.2.1:ℕ):ZMod p), ((K*u.1+u.2.2:ℕ):ZMod p))
  have hsub : ((univ : Finset (ZMod p × ZMod p)).filter fun q =>
      q.1 ∈ blockMask p K h B ∧ q.2 ∈ blockMask p K h B ∧
      2*q.2-q.1 ∈ blockMask p K h B) ⊆ domain.image encode := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy,hz⟩ := (Finset.mem_filter.mp hxy).2
    obtain ⟨⟨a,i⟩,hai,hx⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨b,j⟩,hbj,hy⟩ := Finset.mem_image.mp hy
    obtain ⟨⟨c,l⟩,hcl,hz⟩ := Finset.mem_image.mp hz
    obtain ⟨ha,hi⟩ := Finset.mem_product.mp hai
    obtain ⟨hb,hj⟩ := Finset.mem_product.mp hbj
    obtain ⟨hc,hl⟩ := Finset.mem_product.mp hcl
    change ((K*a+i:ℕ):ZMod p) = x at hx
    change ((K*b+j:ℕ):ZMod p) = y at hy
    change ((K*c+l:ℕ):ZMod p) = 2*y-x at hz
    have ii := Finset.mem_range.mp hi
    have jj := Finset.mem_range.mp hj
    have ll := Finset.mem_range.mp hl
    have la := digit_lt (Finset.mem_range.mp (small ha)) (show i<K by omega)
    have lb := digit_lt (Finset.mem_range.mp (small hb)) (show j<K by omega)
    have lc := digit_lt (Finset.mem_range.mp (small hc)) (show l<K by omega)
    change K*a+i < K*R at la
    change K*b+j < K*R at lb
    change K*c+l < K*R at lc
    have congr : (((K*a+i)+(K*c+l):ℕ):ZMod p) = ((2*(K*b+j):ℕ):ZMod p) := by
      push_cast at hx hy hz ⊢
      rw [hx,hz,hy]; ring
    have eq := congrArg ZMod.val congr
    rw [ZMod.val_natCast_of_lt (by omega : K*a+i+(K*c+l)<p),
        ZMod.val_natCast_of_lt (by omega : 2*(K*b+j)<p)] at eq
    have digitEq : K*(a+c)+(i+l) = K*(b+b)+(j+j) := by nlinarith only [eq]
    have ab := free a ha b hb c hc (head_unique (by omega) (by omega) digitEq)
    exact Finset.mem_image.mpr ⟨(a,i,j),
      Finset.mem_product.mpr ⟨ha,Finset.mem_product.mpr ⟨hi,hj⟩⟩,
      Prod.ext hx (by change ((K*a+j:ℕ):ZMod p) = y; rwa [ab])⟩
  calc
    _ ≤ (domain.image encode).card := Finset.card_le_card hsub
    _ ≤ domain.card := Finset.card_image_le
    _ = _ := by simp [domain,Nat.mul_assoc]

end Erdos142AffineThinning
#print axioms Erdos142AffineThinning.mask_card
#print axioms Erdos142AffineThinning.mask_triples
