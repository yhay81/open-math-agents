import OMAStatements.S_mo_385520
import Mathlib

open scoped TensorProduct DirectSum
open OMA.S_mo_385520

private theorem zsign_zero {k : Type*} [CommRing k] : zsign k 0 = 1 := by
  simp [zsign]

private theorem zsign_sq {k : Type*} [CommRing k] (a : ℤ) : zsign k a * zsign k a = 1 := by
  unfold zsign; rw [← pow_add, ← two_mul, pow_mul]; norm_num

private theorem zsign_add {k : Type*} [CommRing k] (a b : ℤ) :
    zsign k (a + b) = zsign k a * zsign k b := by
  unfold zsign
  rw [← pow_add]
  have hmod : (a + b).natAbs % 2 = (a.natAbs + b.natAbs) % 2 := by omega
  rw [← Nat.div_add_mod (a + b).natAbs 2, ← Nat.div_add_mod (a.natAbs + b.natAbs) 2, hmod,
    pow_add, pow_add, pow_mul, pow_mul]
  norm_num

private theorem zsign_congr {k : Type*} [CommRing k] {a b : ℤ} (h : (a - b) % 2 = 0) :
    zsign k a = zsign k b := by
  unfold zsign
  have hmod : a.natAbs % 2 = b.natAbs % 2 := by omega
  rw [← Nat.div_add_mod a.natAbs 2, ← Nat.div_add_mod b.natAbs 2, hmod,
    pow_add, pow_add, pow_mul, pow_mul]
  norm_num

private theorem zsign_neg_one {k : Type*} [CommRing k] (a : ℤ) :
    zsign k (a - 1) = -zsign k a := by
  have h := zsign_add (k := k) (a - 1) 1
  rw [show a - 1 + 1 = a by omega] at h
  have h1 : zsign k 1 = -1 := by simp [zsign]
  rw [h1] at h; rw [h]; ring

private theorem castH_castH {k : Type*} [CommRing k] (C : DGCat k) {X Y : C.Obj}
    {a b c : ℤ} (h1 : a = b) (h2 : b = c) (f : C.hom X Y a) :
    castH C h2 (castH C h1 f) = castH C (h1.trans h2) f := by
  subst h1; subst h2; rfl

private theorem castH_eq_cast {k : Type*} [CommRing k] (C : DGCat k) {X Y : C.Obj}
    {a b : ℤ} (h : a = b) (f : C.hom X Y a) :
    castH C h f = cast (congrArg (fun m => (C.hom X Y m : Type _)) h) f := by
  subst h; rfl

private theorem castH_d {k : Type*} [CommRing k] (C : DGCat k) {X Y : C.Obj}
    {a b : ℤ} (h : a = b) (f : C.hom X Y a) :
    C.d X Y b (castH C h f) = castH C (by omega) (C.d X Y a f) := by
  subst h; rfl

private theorem castH_comp_left {k : Type*} [CommRing k] (C : DGCat k) {X Y Z : C.Obj}
    {a b c : ℤ} (h : a = b) (f : C.hom Y Z a) (g : C.hom X Y c) :
    C.comp X Y Z b c (castH C h f) g = castH C (by omega) (C.comp X Y Z a c f g) := by
  subst h; rfl

private theorem castH_comp_right {k : Type*} [CommRing k] (C : DGCat k) {X Y Z : C.Obj}
    {a b c : ℤ} (h : b = c) (f : C.hom Y Z a) (g : C.hom X Y b) :
    C.comp X Y Z a c f (castH C h g) = castH C (by omega) (C.comp X Y Z a b f g) := by
  subst h; rfl

private theorem cast_tenOf {k : Type*} [CommRing k] (C D : DGCat k)
    {X X' : C.Obj} {Y Y' : D.Obj} {n n' p p' : ℤ} (hn : n = n') (hp : p = p')
    (f : C.hom X X' p) (g : D.hom Y Y' (n - p)) :
    cast (congrArg (TenHom C D X X' Y Y') hn) (tenOf C D n p f g) =
      tenOf C D n' p' (castH C hp f) (castH D (by omega) g) := by
  subst hn; subst hp; rfl

private theorem tenD_tenOf {k : Type*} [CommRing k] (C D : DGCat k)
    {X X' : C.Obj} {Y Y' : D.Obj} (n p : ℤ) (f : C.hom X X' p) (g : D.hom Y Y' (n - p)) :
    tenD C D X X' Y Y' n (tenOf C D n p f g) =
      tenOf C D (n - 1) (p - 1) (C.d X X' p f) (castH D (by omega) g) +
      zsign k p • tenOf C D (n - 1) p f (castH D (by omega) (D.d Y Y' (n - p) g)) := by
  simp [tenD, tenOf, DirectSum.toModule_lof, TensorProduct.lift.tmul]

private theorem tenComp_tenOf {k : Type*} [CommRing k] (C D : DGCat k)
    {X X' X'' : C.Obj} {Y Y' Y'' : D.Obj} (n m p q : ℤ)
    (f' : C.hom X' X'' p) (g' : D.hom Y' Y'' (n - p))
    (f : C.hom X X' q) (g : D.hom Y Y' (m - q)) :
    tenComp C D X X' X'' Y Y' Y'' n m (tenOf C D n p f' g') (tenOf C D m q f g) =
      zsign k ((n - p) * q) •
        tenOf C D (n + m) (p + q) (C.comp X X' X'' p q f' f)
          (castH D (by omega) (D.comp Y Y' Y'' (n - p) (m - q) g' g)) := by
  simp [tenComp, tenOf, DirectSum.toModule_lof, TensorProduct.lift.tmul]

private theorem tenSwap_tenOf {k : Type*} [CommRing k] (C D : DGCat k)
    {X X' : C.Obj} {Y Y' : D.Obj} (n p : ℤ) (f : C.hom X X' p) (g : D.hom Y Y' (n - p)) :
    tenSwap C D X X' Y Y' n (tenOf C D n p f g) =
      zsign k (p * (n - p)) • tenOf D C n (n - p) g (castH C (by omega) f) := by
  simp [tenSwap, tenOf, DirectSum.toModule_lof, TensorProduct.lift.tmul]

private theorem ten_ind {k : Type*} [CommRing k] (C D : DGCat k)
    {X X' : C.Obj} {Y Y' : D.Obj} {n : ℤ}
    {P : TenHom C D X X' Y Y' n → Prop}
    (u : TenHom C D X X' Y Y' n)
    (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (ht : ∀ (p : ℤ) (f : C.hom X X' p) (g : D.hom Y Y' (n - p)), P (tenOf C D n p f g)) : P u := by
  induction u using DirectSum.induction_on with
  | zero => exact h0
  | of p t =>
    induction t using TensorProduct.induction_on with
    | zero => simpa using h0
    | tmul f g => exact ht p f g
    | add a b ha hb => simpa [map_add] using hadd _ _ ha hb
  | add a b ha hb => exact hadd _ _ ha hb

private theorem cast_ten_zero {k : Type*} [CommRing k] (C D : DGCat k)
    {X X' : C.Obj} {Y Y' : D.Obj} {r s : ℤ} (h : r = s) :
    cast (congrArg (TenHom C D X X' Y Y') h) 0 = 0 := by subst h; rfl

private theorem cast_ten_add {k : Type*} [CommRing k] (C D : DGCat k)
    {X X' : C.Obj} {Y Y' : D.Obj} {r s : ℤ} (h : r = s) (x y : TenHom C D X X' Y Y' r) :
    cast (congrArg (TenHom C D X X' Y Y') h) (x + y) =
      cast (congrArg (TenHom C D X X' Y Y') h) x + cast (congrArg (TenHom C D X X' Y Y') h) y := by
  subst h; rfl

private theorem cast_ten_smul {k : Type*} [CommRing k] (C D : DGCat k)
    {X X' : C.Obj} {Y Y' : D.Obj} {r s : ℤ} (h : r = s) (c : k) (x : TenHom C D X X' Y Y' r) :
    cast (congrArg (TenHom C D X X' Y Y') h) (c • x) =
      c • cast (congrArg (TenHom C D X X' Y Y') h) x := by
  subst h; rfl

private theorem tenOf_congr {k : Type*} [CommRing k] (C D : DGCat k)
    {X X' : C.Obj} {Y Y' : D.Obj} {n p p' : ℤ} (hp : p = p')
    (f : C.hom X X' p) (g : D.hom Y Y' (n - p)) :
    tenOf C D n p f g = tenOf C D n p' (castH C hp f) (castH D (by omega) g) := by
  subst hp; rfl

theorem OMA.solution : type_of% @OMA.S_mo_385520.main := by
  intro k _ C D
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X X' Y Y' n u
    apply ten_ind C D u
    · simp [map_zero]
    · intro a b ha hb; simp [map_add, ha, hb]
    intro p f g
    rw [tenD_tenOf, map_add, map_smul, tenD_tenOf, tenD_tenOf, C.d_sq, castH_d, castH_d, D.d_sq]
    simp only [tenOf, TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, zero_add, smul_zero, add_zero, castH_castH]
    rw [zsign_neg_one, ← neg_one_mul (zsign k p), mul_smul, neg_one_smul, neg_add_cancel]
  · intro X Y
    dsimp only [tenId]
    rw [tenD_tenOf, C.d_id]
    have hDid : D.d Y Y (0 - 0) (D.idHom Y) = 0 := D.d_id Y
    rw [hDid]
    simp [tenOf]
  · intro X X' Y Y' n u
    constructor
    · apply ten_ind C D u
      · rw [map_zero, cast_ten_zero C D (zero_add n).symm]
      · intro a b ha hb
        rw [map_add, ha, hb, ← cast_ten_add C D (zero_add n).symm]
      intro p f g
      dsimp only [tenId]
      rw [tenComp_tenOf, show (0 - 0 : ℤ) * p = 0 by ring, zsign_zero, one_smul, C.id_comp]
      have hDid : D.comp Y Y' Y' (0 - 0) (n - p) (D.idHom Y') g = castH D (by omega) g :=
        (D.id_comp Y Y' (n - p) g).trans (castH_eq_cast D _ g).symm
      rw [hDid, cast_tenOf C D (zero_add n).symm (zero_add p).symm, castH_castH]
      exact congrArg₂ (fun a b => tenOf C D (0 + n) (0 + p) a b) (castH_eq_cast C _ f).symm rfl
    · apply ten_ind C D u
      · rw [map_zero, LinearMap.zero_apply, cast_ten_zero C D (add_zero n).symm]
      · intro a b ha hb
        rw [map_add, LinearMap.add_apply, ha, hb, ← cast_ten_add C D (add_zero n).symm]
      intro p f g
      dsimp only [tenId]
      rw [tenComp_tenOf, mul_zero, zsign_zero, one_smul, C.comp_id]
      have hDid : D.comp Y Y Y' (n - p) (0 - 0) g (D.idHom Y) = castH D (by omega) g :=
        (D.comp_id Y Y' (n - p) g).trans (castH_eq_cast D _ g).symm
      rw [hDid, cast_tenOf C D (add_zero n).symm (add_zero p).symm, castH_castH]
      exact congrArg₂ (fun a b => tenOf C D (n + 0) (p + 0) a b) (castH_eq_cast C _ f).symm rfl
  · intro X X' X'' Y Y' Y'' n m u v
    apply ten_ind C D u
    · simp only [map_zero, LinearMap.zero_apply, cast_ten_zero C D (by omega : n - 1 + m = n + m - 1),
          cast_ten_zero C D (by omega : n + (m - 1) = n + m - 1), smul_zero, add_zero]
    · intro a b ha hb
      rw [map_add, LinearMap.add_apply, map_add, ha, hb, map_add, map_add, LinearMap.add_apply,
          map_add, LinearMap.add_apply, cast_ten_add C D (by omega), cast_ten_add C D (by omega), smul_add]
      abel
    intro p f' g'
    apply ten_ind C D v
    · rw [map_zero, map_zero, map_zero, map_zero, map_zero,
          cast_ten_zero C D (by omega), cast_ten_zero C D (by omega), smul_zero, add_zero]
    · intro a b ha hb
      rw [map_add, map_add, ha, hb, map_add, map_add, map_add,
          cast_ten_add C D (by omega), cast_ten_add C D (by omega), smul_add]
      abel
    intro q f g
    rw [tenComp_tenOf, map_smul, tenD_tenOf, C.leibniz, castH_d, D.leibniz,
      tenD_tenOf, tenD_tenOf]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      tenComp_tenOf, castH_comp_left, castH_comp_right, castH_castH,
      smul_add, smul_smul]
    rw [cast_ten_add C D (by omega), cast_ten_add C D (by omega),
        cast_ten_smul C D (by omega), cast_ten_smul C D (by omega),
        cast_ten_smul C D (by omega), cast_ten_smul C D (by omega),
        cast_tenOf C D (by omega : n - 1 + m = n + m - 1) (by omega : p - 1 + q = p + q - 1),
        cast_tenOf C D (by omega : n - 1 + m = n + m - 1) (rfl : p + q = p + q),
        cast_tenOf C D (by omega : n + (m - 1) = n + m - 1) (by omega : p + (q - 1) = p + q - 1),
        cast_tenOf C D (by omega : n + (m - 1) = n + m - 1) (rfl : p + q = p + q)]
    simp only [smul_add, smul_smul, castH_castH]
    have hs1 : zsign k ((n - p) * q) = zsign k ((n - 1 - (p - 1)) * q) := zsign_congr (by ring_nf; omega)
    have hs2 : zsign k ((n - p) * q) * zsign k p = zsign k n * zsign k ((n - p) * (q - 1)) := by
      rw [← zsign_add, ← zsign_add]; exact zsign_congr (by ring_nf; omega)
    have hs3 : zsign k ((n - p) * q) * zsign k (p + q) = zsign k p * zsign k ((n - 1 - p) * q) := by
      rw [← zsign_add, ← zsign_add]; exact zsign_congr (by ring_nf; omega)
    have hs4 : zsign k ((n - p) * q) * zsign k (p + q) * zsign k (n - p) =
        zsign k n * (zsign k q * zsign k ((n - p) * q)) := by
      simp only [← zsign_add]; exact zsign_congr (by ring_nf; omega)
    simp only [tenOf, TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_smul,
      map_add, map_smul, smul_add, smul_smul]
    simp only [← TensorProduct.smul_tmul', map_smul, smul_smul]
    rw [hs4, hs3, hs2, hs1]
    simp only [castH_eq_cast C, castH_eq_cast D, cast_cast]
    abel
  · intro W X Y Z W' X' Y' Z' n m r u v w
    apply ten_ind C D u
    · simp only [map_zero, LinearMap.zero_apply, cast_ten_zero C D (by omega : n + (m + r) = (n + m) + r)]
    · intro a b ha hb
      simp only [map_add, LinearMap.add_apply, cast_ten_add C D (by omega : n + (m + r) = (n + m) + r)]
      rw [ha, hb]
    intro p f g
    apply ten_ind C D v
    · simp only [map_zero, LinearMap.zero_apply, cast_ten_zero C D (by omega : n + (m + r) = (n + m) + r)]
    · intro a b ha hb
      simp only [map_add, LinearMap.add_apply, cast_ten_add C D (by omega : n + (m + r) = (n + m) + r)]
      rw [ha, hb]
    intro q f' g'
    apply ten_ind C D w
    · simp only [map_zero, cast_ten_zero C D (by omega : n + (m + r) = (n + m) + r)]
    · intro a b ha hb
      simp only [map_add, cast_ten_add C D (by omega : n + (m + r) = (n + m) + r)]
      rw [ha, hb]
    intro s f'' g''
    simp only [tenComp_tenOf, map_smul, LinearMap.smul_apply, smul_smul,
      castH_comp_left, castH_comp_right, castH_castH, C.assoc, D.assoc]
    rw [cast_ten_smul C D (by omega : n + (m + r) = (n + m) + r),
        cast_tenOf C D (by omega : n + (m + r) = (n + m) + r) (by omega : p + (q + s) = (p + q) + s),
        castH_castH]
    have hsign : zsign k ((n - p) * q) * zsign k ((n + m - (p + q)) * s) =
        zsign k ((m - q) * s) * zsign k ((n - p) * (q + s)) := by
      rw [← zsign_add, ← zsign_add]; exact zsign_congr (by ring_nf; omega)
    rw [hsign]
    have heq_f : cast (congrArg (fun x => (C.hom W Z x : Type _)) (by omega : p + (q + s) = p + q + s))
        (C.comp W Y Z p (q + s) f (C.comp W X Y q s f' f'')) =
        castH C (by omega) (C.comp W Y Z p (q + s) f (C.comp W X Y q s f' f'')) := (castH_eq_cast C _ _).symm
    rw [heq_f]
    refine congrArg ((zsign k ((m - q) * s) * zsign k ((n - p) * (q + s))) • ·) ?_
    refine congrArg (tenOf C D (n + m + r) (p + q + s) _) ?_
    rw [← castH_eq_cast D (by omega : n - p + (m - q + (r - s)) = n - p + (m - q) + (r - s)), castH_castH]
  · refine ⟨?_, ?_, ?_⟩
    · intro X Y; dsimp only [tenId]; rw [tenSwap_tenOf]; simp [zsign_zero, castH]
    · intro X X' Y Y' n u
      refine ⟨?_, ?_⟩
      · apply ten_ind C D u
        · simp [map_zero]
        · intro a b ha hb; simp [map_add, ha, hb]
        intro p f g
        rw [tenD_tenOf, map_add, map_smul, tenSwap_tenOf, tenSwap_tenOf, tenSwap_tenOf, map_smul, tenD_tenOf]
        simp only [smul_add, smul_smul, castH_d, castH_castH]
        have hs1 : zsign k ((p - 1) * (n - 1 - (p - 1))) = zsign k (p * (n - p)) * zsign k (n - p) := by
          rw [← zsign_add]; exact zsign_congr (by ring_nf; omega)
        have hs2 : zsign k p * zsign k (p * (n - 1 - p)) = zsign k (p * (n - p)) := by
          rw [← zsign_add]; exact zsign_congr (by ring_nf; omega)
        rw [hs1, hs2, add_comm,
          tenOf_congr D C (by omega : n - 1 - p = n - p - 1),
          tenOf_congr D C (by omega : n - 1 - (p - 1) = n - p)]
        simp only [castH_castH]
        rfl
      · apply ten_ind C D u
        · simp [map_zero]
        · intro a b ha hb; simp [map_add, ha, hb]
        intro p f g
        rw [tenSwap_tenOf, map_smul, tenSwap_tenOf, smul_smul]
        have hs : zsign k (p * (n - p)) * zsign k ((n - p) * (n - (n - p))) = 1 := by
          rw [show n - (n - p) = p by omega, mul_comm (n - p) p, zsign_sq]
        rw [hs, one_smul, tenOf_congr C D (by omega : n - (n - p) = p)]
        simp only [castH_castH]
        rfl
    · intro X X' X'' Y Y' Y'' n m u v
      apply ten_ind C D u
      · simp [map_zero]
      · intro a b ha hb; simp [map_add, ha, hb]
      intro p f' g'
      apply ten_ind C D v
      · simp [map_zero]
      · intro a b ha hb; simp [map_add, ha, hb]
      intro q f g
      rw [tenComp_tenOf, map_smul, tenSwap_tenOf, tenSwap_tenOf, tenSwap_tenOf]
      conv_rhs => rw [map_smul, map_smul, LinearMap.smul_apply, tenComp_tenOf]
      simp only [smul_smul, castH_comp_left, castH_comp_right, castH_castH]
      have hs : zsign k ((n - p) * q) * zsign k ((p + q) * (n + m - (p + q))) =
          zsign k (p * (n - p)) * (zsign k (q * (m - q)) * zsign k ((n - (n - p)) * (m - q))) := by
        simp only [← zsign_add]; exact zsign_congr (by ring_nf; omega)
      rw [hs, tenOf_congr D C (by omega : n + m - (p + q) = n - p + (m - q))]
      simp only [castH_castH]
      rw [mul_left_comm (zsign k (p * (n - p)))]
      rfl
  · intro X X' n
    let fwd : TenHom (unitDGCat k) C PUnit.unit PUnit.unit X X' n →ₗ[k] C.hom X X' n :=
      DirectSum.toModule k ℤ (C.hom X X' n) fun p =>
        TensorProduct.lift
          { toFun := fun a =>
              { toFun := fun g =>
                  if hp : p = 0 then
                    (a ⟨hp⟩) • castH C (by omega) g
                  else 0
                map_add' := fun g₁ g₂ => by split_ifs <;> simp [map_add, smul_add]
                map_smul' := fun r g => by split_ifs <;> simp [map_smul, smul_comm _ r] }
            map_add' := fun a₁ a₂ => by
              ext g; split_ifs with hp
              · exact add_smul (a₁ ⟨hp⟩) (a₂ ⟨hp⟩) _
              · simp
            map_smul' := fun r a => by
              ext g; split_ifs with hp
              · exact mul_smul r (a ⟨hp⟩) _
              · simp }
    let inv : C.hom X X' n →ₗ[k] TenHom (unitDGCat k) C PUnit.unit PUnit.unit X X' n :=
      { toFun := fun f => tenOf (unitDGCat k) C n 0 (fun _ => (1 : k)) (castH C (by omega) f)
        map_add' := fun f₁ f₂ => by
          dsimp only [tenOf]; rw [map_add]
          have h := TensorProduct.tmul_add (R := k) (M := ((unitDGCat k).hom PUnit.unit PUnit.unit 0 : Type _))
            (N := (C.hom X X' (n - 0) : Type _)) (fun _ => (1 : k)) (castH C (by omega) f₁) (castH C (by omega) f₂)
          exact (congrArg _ h).trans (map_add _ _ _)
        map_smul' := fun r f => by
          dsimp only [tenOf]; rw [map_smul]
          have h := TensorProduct.tmul_smul (R := k) (M := ((unitDGCat k).hom PUnit.unit PUnit.unit 0 : Type _))
            (N := (C.hom X X' (n - 0) : Type _)) r (fun _ => (1 : k)) (castH C (by omega) f)
          exact (congrArg _ h).trans (map_smul _ _ _) }
    have hfwd_of : ∀ (a : (unitDGCat k).hom PUnit.unit PUnit.unit 0) (g : C.hom X X' (n - 0)),
        fwd (tenOf (unitDGCat k) C n 0 a g) = a ⟨rfl⟩ • castH C (by omega) g := fun a g => by
      simp only [fwd, tenOf, DirectSum.toModule_lof]
      rw [TensorProduct.lift.tmul]; simp
    refine ⟨{
      toFun := fwd
      invFun := inv
      map_add' := fwd.map_add'
      map_smul' := fwd.map_smul'
      left_inv := fun u => by
        apply ten_ind (unitDGCat k) C u
        · simp [map_zero]
        · intro a b ha hb; simp [map_add, ha, hb]
        intro p a g
        by_cases hp : p = 0
        · subst hp
          rw [hfwd_of]
          change tenOf (unitDGCat k) C n 0 (fun _ => (1 : k)) (castH C (by omega) (a ⟨rfl⟩ • castH C (by omega) g)) =
            tenOf (unitDGCat k) C n 0 a g
          rw [map_smul, castH_castH]
          have htmul : (fun (_ : PLift ((0 : ℤ) = 0)) => (1 : k)) ⊗ₜ[k] (a ⟨rfl⟩ • g) = a ⊗ₜ[k] g := by
            rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
            have hsc : a ⟨rfl⟩ • (fun (_ : PLift ((0 : ℤ) = 0)) => (1 : k)) = a := by
              funext h; simp [congrArg a (Subsingleton.elim ⟨rfl⟩ h)]
            rw [hsc]; rfl
          exact congrArg (DirectSum.lof k ℤ (fun r => ((unitDGCat k).hom PUnit.unit PUnit.unit r : Type _) ⊗[k] C.hom X X' (n - r)) 0) htmul
        · have ha0 : a = 0 := by funext h; exact absurd h.down hp
          subst ha0; simp [tenOf, map_zero]
      right_inv := fun f => (hfwd_of (fun _ => (1 : k)) (castH C (by omega) f)).trans (by rw [one_smul]; exact castH_castH C _ _ f) }, ?_⟩
    intro f
    exact (hfwd_of (fun _ => (1 : k)) (castH C (by omega) f)).trans (by rw [one_smul]; exact castH_castH C _ _ f)
