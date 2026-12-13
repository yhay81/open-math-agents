import OMAStatements.S_mo_365429
import Mathlib.Data.Finsupp.Basic

namespace MO365429Proof

open OMA.S_mo_365429

private lemma free_isWhitehead (I : Type) : IsWhitehead (I →₀ ℤ) := by
  intro E _ i p _ hsurj _
  let liftGen : I → E := fun j => Classical.choose (hsurj (Finsupp.single j (1 : ℤ)))
  have hliftGen : ∀ j : I, p (liftGen j) = Finsupp.single j (1 : ℤ) :=
    fun j => Classical.choose_spec (hsurj (Finsupp.single j (1 : ℤ)))
  let s : (I →₀ ℤ) →+ E :=
    Finsupp.liftAddHom (fun j => zmultiplesHom E (liftGen j))
  refine ⟨s, ?_⟩
  apply Finsupp.addHom_ext'
  intro j
  apply AddMonoidHom.ext_int
  change p (s (Finsupp.single j (1 : ℤ))) = Finsupp.single j (1 : ℤ)
  simp only [s, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul, hliftGen]

private lemma whitehead_lift_zmod {A : Type} [AddCommGroup A] (hW : IsWhitehead A)
    {n : ℕ} (hn : 0 < n) (f : A →+ ZMod n) :
    ∃ g : A →+ ℤ, ∀ a : A, (g a : ZMod n) = f a := by
  have : NeZero n := ⟨hn.ne'⟩
  let E : AddSubgroup (ℤ × A) :=
    { carrier := {x : ℤ × A | (x.1 : ZMod n) = f x.2}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        show ((x.1 + y.1 : ℤ) : ZMod n) = f (x.2 + y.2)
        rw [Int.cast_add, map_add, hx, hy]
      neg_mem' := by
        intro x hx
        show ((-x.1 : ℤ) : ZMod n) = f (-x.2)
        rw [Int.cast_neg, map_neg, hx] }
  let i : ℤ →+ E :=
    { toFun := fun m => ⟨((n : ℤ) * m, 0), by
        show (((n : ℤ) * m : ℤ) : ZMod n) = f 0
        rw [map_zero, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]⟩
      map_zero' := by
        apply Subtype.ext
        simp
      map_add' := fun m₁ m₂ => by
        apply Subtype.ext
        simp [mul_add] }
  let p : E →+ A :=
    { toFun := fun x => x.1.2
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hi_inj : Function.Injective i := by
    intro m₁ m₂ h
    have h1 : (n : ℤ) * m₁ = (n : ℤ) * m₂ := congrArg (fun x => x.1.1) h
    have hnZ : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn.ne'
    exact mul_left_cancel₀ hnZ h1
  have hp_surj : Function.Surjective p := by
    intro a
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (f a)
    exact ⟨⟨(k, a), hk⟩, rfl⟩
  have hexact : i.range = p.ker := by
    ext ⟨⟨k, a⟩, hka⟩
    simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨m, hm⟩
      have ha : a = 0 := (congrArg (fun x => x.1.2) hm).symm
      exact ha
    · intro ha
      change a = 0 at ha
      have hk0 : (k : ZMod n) = 0 := by
        change (k : ZMod n) = f a at hka
        rw [hka, ha, map_zero]
      have hdvd : (n : ℤ) ∣ k := (ZMod.intCast_zmod_eq_zero_iff_dvd k n).mp hk0
      obtain ⟨m, hm⟩ := hdvd
      refine ⟨m, ?_⟩
      apply Subtype.ext
      ext
      · exact hm.symm
      · exact ha.symm
  obtain ⟨s, hs⟩ := hW E i p hi_inj hp_surj hexact
  let g : A →+ ℤ :=
    { toFun := fun a => (s a).1.1
      map_zero' := by
        change (s 0).1.1 = 0
        rw [map_zero]
        rfl
      map_add' := fun a₁ a₂ => by
        change (s (a₁ + a₂)).1.1 = (s a₁).1.1 + (s a₂).1.1
        rw [map_add]
        rfl }
  refine ⟨g, fun a => ?_⟩
  have hmem : ((s a).1.1 : ZMod n) = f (s a).1.2 := (s a).2
  have hpa : (s a).1.2 = a := DFunLike.congr_fun hs a
  rw [hpa] at hmem
  exact hmem

private theorem main_proof :
    (∀ (I : Type), IsWhitehead (I →₀ ℤ)) ∧
    (∀ (A : Type) [AddCommGroup A], IsWhitehead A →
      ∀ (n : ℕ), 0 < n → ∀ (f : A →+ ZMod n),
        ∃ g : A →+ ℤ, ∀ a : A, (g a : ZMod n) = f a) ∧
    (∀ (n : ℕ), 0 < n → (IsWhitehead (ZMod n) ↔ n = 1)) := by
  refine ⟨free_isWhitehead, fun _ _ hW _ hn f => whitehead_lift_zmod hW hn f, ?_⟩
  intro n hn
  constructor
  · intro hW
    obtain ⟨g, hg⟩ := whitehead_lift_zmod hW hn (AddMonoidHom.id (ZMod n))
    have hns : (n : ℤ) * g 1 = 0 := by
      have h1 : g (n • (1 : ZMod n)) = n • g 1 := map_nsmul g n 1
      have hz : n • (1 : ZMod n) = 0 := by
        simp [nsmul_eq_mul]
      rw [hz, map_zero] at h1
      simpa [nsmul_eq_mul] using h1.symm
    have hg1 : g 1 = 0 := by
      have hnZ : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn.ne'
      exact (mul_eq_zero.mp hns).resolve_left hnZ
    have h10 : (1 : ZMod n) = 0 := by
      have := hg 1
      rw [hg1, Int.cast_zero] at this
      exact this.symm
    have : NeZero n := ⟨hn.ne'⟩
    have hsub : Subsingleton (ZMod n) := subsingleton_of_zero_eq_one h10.symm
    have hle : n ≤ 1 := by
      have hcard : Fintype.card (ZMod n) ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
      rwa [ZMod.card n] at hcard
    omega
  · rintro rfl
    intro E _ i p _ _ _
    refine ⟨0, ?_⟩
    ext x
    exact Subsingleton.elim _ _

end MO365429Proof

theorem OMA.solution : type_of% @OMA.S_mo_365429.main := MO365429Proof.main_proof
