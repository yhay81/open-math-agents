import OMAStatements.S_mo_508687
import Mathlib

namespace OMA.P_mo_508687

open OMA.S_mo_508687

private lemma part_collapse (R : Type u) [CommRing R]
    (E : ℕ → ℤ → ℤ → Type v) [∀ r p q, AddCommGroup (E r p q)] [∀ r p q, Module R (E r p q)]
    (d : ∀ (r : ℕ) (p q p' q' : ℤ), p' = p - (r : ℤ) → q' = q + (r : ℤ) - 1 → E r p q →ₗ[R] E r p' q')
    (hpage : ∀ (r : ℕ) (p q : ℤ), 2 ≤ r →
      Nonempty (E (r + 1) p q ≃ₗ[R]
        ((LinearMap.ker (d r p q (p - (r : ℤ)) (q + (r : ℤ) - 1) rfl rfl)) ⧸
          ((LinearMap.range (d r (p + (r : ℤ)) (q - (r : ℤ) + 1) p q (by omega) (by omega))).comap
            (LinearMap.ker (d r p q (p - (r : ℤ)) (q + (r : ℤ) - 1) rfl rfl)).subtype))))
    (h2 : ∀ p q, p ≠ 0 → Subsingleton (E 2 p q)) :
    (∀ r p q, 2 ≤ r → p ≠ 0 → Subsingleton (E r p q)) ∧
    (∀ (r : ℕ) p q p' q' (hp : p' = p - (r : ℤ)) (hq : q' = q + (r : ℤ) - 1),
      2 ≤ r → d r p q p' q' hp hq = 0) ∧
    (∀ r q, 2 ≤ r → Nonempty (E r 0 q ≃ₗ[R] E 2 0 q)) := by
  have hconc : ∀ r p q, 2 ≤ r → p ≠ 0 → Subsingleton (E r p q) := by
    intro r p q hr hp
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
    induction k with
    | zero => exact h2 p q hp
    | succ m ih =>
      have : Subsingleton (E (2 + m) p q) := ih (by omega)
      obtain ⟨e⟩ := hpage (2 + m) p q (by omega)
      exact e.toEquiv.subsingleton
  have hd0 : ∀ (r : ℕ) p q p' q' (hp : p' = p - (r : ℤ)) (hq : q' = q + (r : ℤ) - 1),
      2 ≤ r → d r p q p' q' hp hq = 0 := by
    intro r p q p' q' hp hq hr
    by_cases hpz : p = 0
    · have hp' : p' ≠ 0 := by omega
      have : Subsingleton (E r p' q') := hconc r p' q' hr hp'
      apply LinearMap.ext; intro x
      exact Subsingleton.elim _ _
    · have : Subsingleton (E r p q) := hconc r p q hr hpz
      apply LinearMap.ext; intro x
      rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  have hstep : ∀ r q, 2 ≤ r → Nonempty (E (r + 1) 0 q ≃ₗ[R] E r 0 q) := by
    intro r q hr
    obtain ⟨e⟩ := hpage r 0 q hr
    have hout : d r 0 q (0 - (r : ℤ)) (q + (r : ℤ) - 1) rfl rfl = 0 := hd0 r 0 q _ _ rfl rfl hr
    have hin : d r (0 + (r : ℤ)) (q - (r : ℤ) + 1) 0 q (by omega) (by omega) = 0 :=
      hd0 r (0 + (r : ℤ)) (q - (r : ℤ) + 1) 0 q (by omega) (by omega) hr
    have hker : LinearMap.ker (d r 0 q (0 - (r : ℤ)) (q + (r : ℤ) - 1) rfl rfl) = ⊤ := by
      rw [hout]; exact LinearMap.ker_zero
    have hrange : LinearMap.range (d r (0 + (r : ℤ)) (q - (r : ℤ) + 1) 0 q (by omega) (by omega)) = ⊥ := by
      rw [hin]; exact LinearMap.range_zero
    let eSub : (LinearMap.ker (d r 0 q (0 - (r : ℤ)) (q + (r : ℤ) - 1) rfl rfl)) ≃ₗ[R] E r 0 q :=
      (LinearEquiv.ofEq _ _ hker).trans Submodule.topEquiv
    have hbot : (LinearMap.range (d r (0 + (r : ℤ)) (q - (r : ℤ) + 1) 0 q (by omega) (by omega))).comap
        (LinearMap.ker (d r 0 q (0 - (r : ℤ)) (q + (r : ℤ) - 1) rfl rfl)).subtype = ⊥ := by
      rw [hrange]; ext x; simp
    let eQ := (Submodule.quotEquivOfEq _ _ hbot).trans (Submodule.quotEquivOfEqBot _ rfl)
    exact ⟨(e.trans eQ).trans eSub⟩
  have hstab : ∀ r q, 2 ≤ r → Nonempty (E r 0 q ≃ₗ[R] E 2 0 q) := by
    intro r q hr
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
    induction k with
    | zero => exact ⟨LinearEquiv.refl R (E 2 0 q)⟩
    | succ m ih =>
      obtain ⟨e1⟩ := hstep (2 + m) q (by omega)
      obtain ⟨e2⟩ := ih (by omega)
      exact ⟨e1.trans e2⟩
  exact ⟨hconc, hd0, hstab⟩

private lemma part_tor_mod (R : Type u) [CommRing R] (n : R) (M : Type v)
    [AddCommGroup M] [Module R M] :
    Nonempty ((M ⧸ LinearMap.range (mulBy (M := M) n)) ≃ₗ[R]
      TensorProduct R M (R ⧸ Ideal.span {n})) ∧
    (∀ m : M, m ∈ LinearMap.ker (mulBy (M := M) n) ↔ n • m = 0) := by
  refine ⟨?_, fun m => by simp [mulBy]⟩
  let Q := R ⧸ Ideal.span {n}
  let mk : R →ₗ[R] Q := Submodule.mkQ (Ideal.span {n})
  let fwd0 : M →ₗ[R] TensorProduct R M Q :=
    { toFun := fun m => TensorProduct.tmul R m (mk 1)
      map_add' := fun x y => TensorProduct.add_tmul x y _
      map_smul' := fun r x => TensorProduct.smul_tmul' r x _ }
  let fwd : (M ⧸ LinearMap.range (mulBy (M := M) n)) →ₗ[R] TensorProduct R M Q :=
    (LinearMap.range (mulBy (M := M) n)).liftQ fwd0 (by
      rintro _ ⟨m, rfl⟩
      change TensorProduct.tmul R (n • m) (mk 1) = 0
      rw [TensorProduct.smul_tmul, ← map_smul]
      have hn : n • (1 : R) ∈ Ideal.span {n} := by
        rw [smul_eq_mul, mul_one]; exact Ideal.subset_span (Set.mem_singleton n)
      have h0 : mk (n • 1) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hn
      rw [h0, TensorProduct.tmul_zero])
  let bwdBil : M →ₗ[R] Q →ₗ[R] (M ⧸ LinearMap.range (mulBy (M := M) n)) :=
    { toFun := fun m =>
        (Ideal.span {n}).liftQ
          ((LinearMap.range (mulBy (M := M) n)).mkQ.comp (LinearMap.toSpanSingleton R M m))
          (by
            intro r hr
            rw [Ideal.mem_span_singleton] at hr
            obtain ⟨c, rfl⟩ := hr
            change (LinearMap.range (mulBy (M := M) n)).mkQ ((n * c) • m) = 0
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            exact ⟨c • m, by simp [mulBy, mul_smul, smul_comm c n m]⟩)
      map_add' := fun m₁ m₂ => by
        apply LinearMap.ext; intro q
        obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective (Ideal.span {n}) q
        change (LinearMap.range (mulBy (M := M) n)).mkQ (r • (m₁ + m₂)) =
          (LinearMap.range (mulBy (M := M) n)).mkQ (r • m₁) +
          (LinearMap.range (mulBy (M := M) n)).mkQ (r • m₂)
        rw [smul_add, map_add]
      map_smul' := fun a m => by
        apply LinearMap.ext; intro q
        obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective (Ideal.span {n}) q
        change (LinearMap.range (mulBy (M := M) n)).mkQ (r • (a • m)) =
          a • (LinearMap.range (mulBy (M := M) n)).mkQ (r • m)
        rw [smul_comm r a m, map_smul] }
  let bwd : TensorProduct R M Q →ₗ[R] (M ⧸ LinearMap.range (mulBy (M := M) n)) :=
    TensorProduct.lift bwdBil
  refine ⟨LinearEquiv.ofLinearMap fwd bwd ?_ ?_⟩
  · apply LinearMap.ext; intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m q =>
      obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective (Ideal.span {n}) q
      change fwd ((LinearMap.range (mulBy (M := M) n)).mkQ (r • m)) = TensorProduct.tmul R m (mk r)
      change TensorProduct.tmul R (r • m) (mk 1) = TensorProduct.tmul R m (mk r)
      rw [TensorProduct.smul_tmul, ← map_smul, smul_eq_mul, mul_one]
    | add x y hx hy =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add] at hx hy ⊢
      rw [hx, hy]
  · apply LinearMap.ext; intro x
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range (mulBy (M := M) n)) x
    change bwd (TensorProduct.tmul R m (mk 1)) = (LinearMap.range (mulBy (M := M) n)).mkQ m
    change (LinearMap.range (mulBy (M := M) n)).mkQ ((1 : R) • m) = _
    rw [one_smul]

end OMA.P_mo_508687

theorem OMA.solution : type_of% @OMA.S_mo_508687.main := by
  refine ⟨OMA.P_mo_508687.part_collapse, OMA.P_mo_508687.part_tor_mod, ?_⟩
  intro n hn
  have hn0 : (n : ℤ) ≠ 0 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    intro ⟨a, ha⟩ ⟨b, hb⟩
    have ha0 : (n : ℤ) * a = 0 := by simpa [OMA.S_mo_508687.mulBy] using ha
    have hb0 : (n : ℤ) * b = 0 := by simpa [OMA.S_mo_508687.mulBy] using hb
    apply Subtype.ext
    exact ((mul_eq_zero.mp ha0).resolve_left hn0).trans
      ((mul_eq_zero.mp hb0).resolve_left hn0).symm
  · let f : ℤ →+ ZMod n := Int.castAddHom (ZMod n)
    have hker : LinearMap.range (OMA.S_mo_508687.mulBy (R := ℤ) (M := ℤ) (n : ℤ)) =
        (f.ker.toIntSubmodule) := by
      ext x
      change (∃ y : ℤ, (n : ℤ) * y = x) ↔ x ∈ f.ker
      rw [AddMonoidHom.mem_ker]
      change (∃ y : ℤ, (n : ℤ) * y = x) ↔ (x : ZMod n) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      constructor
      · rintro ⟨y, rfl⟩; exact ⟨y, rfl⟩
      · rintro ⟨y, rfl⟩; exact ⟨y, rfl⟩
    have hsurj : Function.Surjective f := ZMod.intCast_surjective
    let e := QuotientAddGroup.quotientKerEquivOfSurjective f hsurj
    exact ⟨(Submodule.quotEquivOfEq _ _ hker).toAddEquiv.trans e⟩
  · have htop : LinearMap.ker (OMA.S_mo_508687.mulBy (R := ℤ) (M := ZMod n) (n : ℤ)) = ⊤ := by
      ext x
      simp only [LinearMap.mem_ker, OMA.S_mo_508687.mulBy, LinearMap.smul_apply,
        LinearMap.id_apply, Submodule.mem_top, iff_true]
      rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
    exact ⟨((LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv).toAddEquiv⟩
  · have hbot : LinearMap.range (OMA.S_mo_508687.mulBy (R := ℤ) (M := ZMod n) (n : ℤ)) = ⊥ := by
      ext x
      simp only [LinearMap.mem_range, OMA.S_mo_508687.mulBy, LinearMap.smul_apply,
        LinearMap.id_apply, Submodule.mem_bot]
      constructor
      · rintro ⟨y, rfl⟩
        rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
      · rintro rfl; exact ⟨0, zsmul_zero _⟩
    exact ⟨((Submodule.quotEquivOfEq _ _ hbot).trans (Submodule.quotEquivOfEqBot _ rfl)).toAddEquiv⟩
