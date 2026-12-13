import OMAStatements.S_mo_415269
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_mo_415269

theorem OMA.solution : type_of% @OMA.S_mo_415269.main := by
  intro G _ H _ k _ χ hquad
  classical
  let : Setoid G := rightCosetSetoid G H
  let Q := Quotient (rightCosetSetoid G H)
  have hprod_wd : ∀ (f₁ f₂ : IndRep G H k χ) (x y : G),
      (rightCosetSetoid G H).r x y → f₁.1 x * f₂.1 x = f₁.1 y * f₂.1 y := by
    rintro f₁ f₂ x y ⟨h, rfl⟩
    rw [f₁.2 h x, f₂.2 h x]
    calc
      f₁.1 x * f₂.1 x = 1 * (f₁.1 x * f₂.1 x) := (one_mul _).symm
      _ = (χ h * χ h) * (f₁.1 x * f₂.1 x) := by rw [hquad h]
      _ = χ h * f₁.1 x * (χ h * f₂.1 x) := by ring
  let pairVal (f₁ f₂ : IndRep G H k χ) : Q → k :=
    Quotient.lift (fun x => f₁.1 x * f₂.1 x) (fun x y hxy => hprod_wd f₁ f₂ x y hxy)
  let B (f₁ f₂ : IndRep G H k χ) : k := ∑ q : Q, pairVal f₁ f₂ q
  let Φ : IndRep G H k χ →ₗ[k] (IndRep G H k χ →ₗ[k] k) :=
    { toFun := fun f₁ =>
        { toFun := fun f₂ => B f₁ f₂
          map_add' := fun f₂ f₃ => by
            dsimp only [B]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun q _ => ?_
            induction q using Quotient.inductionOn with
            | h x =>
              change f₁.1 x * (f₂.1 x + f₃.1 x) = f₁.1 x * f₂.1 x + f₁.1 x * f₃.1 x
              ring
          map_smul' := fun c f₂ => by
            dsimp only [B, RingHom.id_apply, smul_eq_mul]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            induction q using Quotient.inductionOn with
            | h x =>
              change f₁.1 x * (c * f₂.1 x) = c * (f₁.1 x * f₂.1 x)
              ring }
      map_add' := fun f₁ f₂ => by
        ext f₃
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, B]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        induction q using Quotient.inductionOn with
        | h x =>
          change (f₁.1 x + f₂.1 x) * f₃.1 x = f₁.1 x * f₃.1 x + f₂.1 x * f₃.1 x
          ring
      map_smul' := fun c f₁ => by
        ext f₃
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, B]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        induction q using Quotient.inductionOn with
        | h x =>
          change (c * f₁.1 x) * f₃.1 x = c * (f₁.1 x * f₃.1 x)
          ring }
  have hχ_inv : ∀ h : H, χ h⁻¹ = χ h := by
    intro h
    have h1 : χ h⁻¹ * χ h = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have h2 : χ h * χ h = 1 := hquad h
    calc
      χ h⁻¹ = χ h⁻¹ * 1 := (mul_one _).symm
      _ = χ h⁻¹ * (χ h * χ h) := by rw [h2]
      _ = (χ h⁻¹ * χ h) * χ h := by rw [mul_assoc]
      _ = 1 * χ h := by rw [h1]
      _ = χ h := one_mul _
  let δ (g : G) : IndRep G H k χ :=
    ⟨fun x => if hmem : x * g⁻¹ ∈ H then χ ⟨x * g⁻¹, hmem⟩ else 0, fun h x => by
      by_cases hmem : x * g⁻¹ ∈ H
      · have hmem' : (h : G) * x * g⁻¹ ∈ H := by
          rw [mul_assoc]
          exact H.mul_mem h.2 hmem
        simp only [hmem, hmem', ↓reduceDIte]
        have heq : (⟨(h : G) * x * g⁻¹, hmem'⟩ : H) = h * ⟨x * g⁻¹, hmem⟩ := by
          apply Subtype.ext
          simp [mul_assoc]
        rw [heq, map_mul]
      · have hmem' : (h : G) * x * g⁻¹ ∉ H := by
          intro h'
          apply hmem
          have : (h⁻¹ : H).1 * ((h : G) * x * g⁻¹) ∈ H := H.mul_mem h⁻¹.2 h'
          simpa [mul_assoc] using this
        simp only [hmem, hmem', ↓reduceDIte, mul_zero]⟩
  have hδ_mul : ∀ (h : H) (g : G), δ ((h : G) * g) = χ h • δ g := by
    intro h g
    apply Subtype.ext
    funext x
    change (if hmem : x * ((h : G) * g)⁻¹ ∈ H then χ ⟨x * ((h : G) * g)⁻¹, hmem⟩ else 0) =
      χ h * (if hmem : x * g⁻¹ ∈ H then χ ⟨x * g⁻¹, hmem⟩ else 0)
    by_cases hmem : x * g⁻¹ ∈ H
    · have hmem' : x * ((h : G) * g)⁻¹ ∈ H := by
        rw [mul_inv_rev, ← mul_assoc]
        exact H.mul_mem hmem h⁻¹.2
      simp only [hmem, hmem', ↓reduceDIte]
      have heq : (⟨x * ((h : G) * g)⁻¹, hmem'⟩ : H) = ⟨x * g⁻¹, hmem⟩ * h⁻¹ := by
        apply Subtype.ext
        simp [mul_inv_rev, mul_assoc]
      rw [heq, map_mul, hχ_inv, mul_comm]
    · have hmem' : x * ((h : G) * g)⁻¹ ∉ H := by
        intro h'
        apply hmem
        have : (x * ((h : G) * g)⁻¹) * (h : G) ∈ H := H.mul_mem h' h.2
        simpa [mul_inv_rev, mul_assoc] using this
      simp only [hmem, hmem', ↓reduceDIte, mul_zero]
  let Ψ : (IndRep G H k χ →ₗ[k] k) → IndRep G H k χ := fun ℓ =>
    ⟨fun g => ℓ (δ g), fun h g => by
      dsimp only
      rw [hδ_mul h g, map_smul, smul_eq_mul]⟩
  have hleft : ∀ f : IndRep G H k χ, Ψ (Φ f) = f := by
    intro f
    apply Subtype.ext
    funext g
    change ∑ q : Q, pairVal f (δ g) q = f.1 g
    rw [Finset.sum_eq_single (Quotient.mk (rightCosetSetoid G H) g)]
    · change f.1 g * (δ g).1 g = f.1 g
      have h1 : g * g⁻¹ ∈ H := by rw [mul_inv_cancel]; exact H.one_mem
      have hδg : (δ g).1 g = 1 := by
        change (if hmem : g * g⁻¹ ∈ H then χ ⟨g * g⁻¹, hmem⟩ else 0) = 1
        rw [dif_pos h1]
        have : (⟨g * g⁻¹, h1⟩ : H) = 1 := by apply Subtype.ext; simp
        rw [this, map_one]
      rw [hδg, mul_one]
    · intro q _ hq
      induction q using Quotient.inductionOn with
      | h x =>
        change f.1 x * (δ g).1 x = 0
        have hnot : x * g⁻¹ ∉ H := by
          intro hmem
          apply hq
          apply Quotient.sound
          refine ⟨⟨x * g⁻¹, hmem⟩⁻¹, ?_⟩
          simp [mul_assoc]
        have hδx : (δ g).1 x = 0 := by
          change (if hmem : x * g⁻¹ ∈ H then χ ⟨x * g⁻¹, hmem⟩ else 0) = 0
          rw [dif_neg hnot]
        rw [hδx, mul_zero]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  have hdecomp : ∀ f : IndRep G H k χ,
      f = ∑ q : Q, f.1 (Quotient.out q) • δ (Quotient.out q) := by
    intro f
    apply Subtype.ext
    funext x
    have hsum : (∑ q : Q, f.1 (Quotient.out q) • δ (Quotient.out q)).1 x =
        ∑ q : Q, f.1 (Quotient.out q) * (δ (Quotient.out q)).1 x := by
      have hval : ∀ s : Finset Q,
          (∑ q ∈ s, f.1 (Quotient.out q) • δ (Quotient.out q)).1 x =
          ∑ q ∈ s, f.1 (Quotient.out q) * (δ (Quotient.out q)).1 x := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          change (f.1 (Quotient.out a) • δ (Quotient.out a)).1 x +
            (∑ q ∈ s, f.1 (Quotient.out q) • δ (Quotient.out q)).1 x = _
          rw [ih]
          rfl
      exact hval Finset.univ
    rw [hsum]
    rw [Finset.sum_eq_single (Quotient.mk (rightCosetSetoid G H) x)]
    · set y := Quotient.out (Quotient.mk (rightCosetSetoid G H) x)
      have hrel : (rightCosetSetoid G H).r y x :=
        Quotient.exact (Quotient.out_eq (Quotient.mk (rightCosetSetoid G H) x))
      obtain ⟨h, hh⟩ := hrel
      have hmem : x * y⁻¹ ∈ H := by
        rw [← hh, mul_assoc, mul_inv_cancel, mul_one]
        exact h.2
      have hδy : (δ y).1 x = χ h := by
        change (if hmem' : x * y⁻¹ ∈ H then χ ⟨x * y⁻¹, hmem'⟩ else 0) = χ h
        rw [dif_pos hmem]
        congr 1
        apply Subtype.ext
        change x * y⁻¹ = (h : G)
        rw [← hh, mul_assoc, mul_inv_cancel, mul_one]
      rw [hδy, ← hh, f.2 h y, mul_comm]
    · intro q _ hq
      have hnot : x * (Quotient.out q)⁻¹ ∉ H := by
        intro hmem
        apply hq
        rw [← Quotient.out_eq q]
        apply Quotient.sound
        refine ⟨⟨x * (Quotient.out q)⁻¹, hmem⟩, ?_⟩
        simp [mul_assoc]
      have hδq : (δ (Quotient.out q)).1 x = 0 := by
        change (if hmem' : x * (Quotient.out q)⁻¹ ∈ H then χ ⟨x * (Quotient.out q)⁻¹, hmem'⟩ else 0) = 0
        rw [dif_neg hnot]
      rw [hδq, mul_zero]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  have hright : ∀ ℓ : IndRep G H k χ →ₗ[k] k, Φ (Ψ ℓ) = ℓ := by
    intro ℓ
    ext f
    conv_rhs => rw [hdecomp f]
    rw [map_sum]
    change ∑ q : Q, pairVal (Ψ ℓ) f q = ∑ q : Q, ℓ (f.1 (Quotient.out q) • δ (Quotient.out q))
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, smul_eq_mul]
    conv_lhs => rw [← Quotient.out_eq q]
    change ℓ (δ (Quotient.out q)) * f.1 (Quotient.out q) = f.1 (Quotient.out q) * ℓ (δ (Quotient.out q))
    rw [mul_comm]
  let e : IndRep G H k χ ≃ₗ[k] (IndRep G H k χ →ₗ[k] k) :=
    { toFun := Φ
      invFun := Ψ
      left_inv := hleft
      right_inv := hright
      map_add' := Φ.map_add
      map_smul' := Φ.map_smul }
  refine ⟨e, fun g f₁ f₂ => ?_⟩
  change ∑ q : Q, pairVal (rightAct g f₁) f₂ q = ∑ q : Q, pairVal f₁ (rightAct g⁻¹ f₂) q
  let rShift : Q ≃ Q :=
    { toFun := Quotient.map' (fun x => x * g) (fun x y ⟨h, hh⟩ => ⟨h, by rw [← hh, mul_assoc]⟩)
      invFun := Quotient.map' (fun x => x * g⁻¹) (fun x y ⟨h, hh⟩ => ⟨h, by rw [← hh, mul_assoc]⟩)
      left_inv := fun q => by
        induction q using Quotient.inductionOn with
        | h x =>
          change Quotient.mk (rightCosetSetoid G H) (x * g * g⁻¹) = Quotient.mk (rightCosetSetoid G H) x
          simp
      right_inv := fun q => by
        induction q using Quotient.inductionOn with
        | h x =>
          change Quotient.mk (rightCosetSetoid G H) (x * g⁻¹ * g) = Quotient.mk (rightCosetSetoid G H) x
          simp }
  refine Fintype.sum_equiv rShift _ _ fun q => ?_
  induction q using Quotient.inductionOn with
  | h x =>
    change f₁.1 (x * g) * f₂.1 x = f₁.1 (x * g) * f₂.1 (x * g * g⁻¹)
    simp
