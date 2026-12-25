import OMAStatements.S_mo_207245
import Mathlib

namespace OMA.P_mo_207245

open OMA.S_mo_207245

private lemma part_cocycle_iff (k A : Type u) [CommRing k] [Ring A] [Algebra k A]
    (c : A →ₗ[k] A →ₗ[k] A) :
    ((∀ p q r : A × A, defMul c (defMul c p q) r = defMul c p (defMul c q r)) ∧
     (∀ p : A × A, defMul c (1, 0) p = p ∧ defMul c p (1, 0) = p)) ↔ c ∈ Z2 k A := by
  constructor
  · rintro ⟨hass, hunit⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a
      have h := congrArg Prod.snd (hunit (a, 0)).1
      simpa [defMul] using h
    · intro a
      have h := congrArg Prod.snd (hunit (a, 0)).2
      simpa [defMul] using h
    · intro a b d
      have h := congrArg Prod.snd (hass (a, 0) (b, 0) (d, 0))
      dsimp only [defMul] at h
      simp only [mul_zero, zero_mul, add_zero, zero_add] at h
      have h' : c a b * d + c (a * b) d = a * c b d + c a (b * d) := h
      calc a * c b d - c (a * b) d + c a (b * d) - c a b * d
          = (a * c b d + c a (b * d)) - (c a b * d + c (a * b) d) := by noncomm_ring
        _ = 0 := sub_eq_zero.mpr h'.symm
  · rintro ⟨hl, hr, hcoc⟩
    refine ⟨?_, ?_⟩
    · intro ⟨a, a'⟩ ⟨b, b'⟩ ⟨d, d'⟩
      ext
      · exact mul_assoc a b d
      · dsimp only [defMul]
        have hc := hcoc a b d
        have h' : c a b * d + c (a * b) d = a * c b d + c a (b * d) := by
          apply sub_eq_zero.mp
          calc (c a b * d + c (a * b) d) - (a * c b d + c a (b * d))
              = -(a * c b d - c (a * b) d + c a (b * d) - c a b * d) := by noncomm_ring
            _ = 0 := by rw [hc, neg_zero]
        calc (a * b) * d' + (a * b' + a' * b + c a b) * d + c (a * b) d
            = (a * b) * d' + (a * b') * d + (a' * b) * d + (c a b * d + c (a * b) d) := by
                noncomm_ring
          _ = (a * b) * d' + (a * b') * d + (a' * b) * d + (a * c b d + c a (b * d)) := by
                rw [h']
          _ = a * (b * d' + b' * d + c b d) + a' * (b * d) + c a (b * d) := by
                noncomm_ring
    · intro ⟨a, a'⟩
      constructor
      · ext
        · exact one_mul a
        · simp [defMul, hl]
      · ext
        · exact mul_one a
        · simp [defMul, hr]

private lemma part_gauge_iff (k A : Type u) [CommRing k] [Ring A] [Algebra k A]
    (c₁ c₂ : Z2 k A) (g : A →ₗ[k] A) :
    (g 1 = 0 ∧ ∀ p q : A × A,
      ((defMul c₁.1 p q).1, (defMul c₁.1 p q).2 + g (defMul c₁.1 p q).1) =
        defMul c₂.1 (p.1, p.2 + g p.1) (q.1, q.2 + g q.1)) ↔
    (g 1 = 0 ∧ ∀ a b : A, c₁.1 a b - c₂.1 a b = d1 k A g a b) := by
  constructor
  · rintro ⟨hg1, hmap⟩
    refine ⟨hg1, fun a b => ?_⟩
    have h := congrArg Prod.snd (hmap (a, 0) (b, 0))
    dsimp only [defMul] at h
    simp only [mul_zero, zero_mul, add_zero, zero_add] at h
    dsimp only [d1, LinearMap.mk₂_apply]
    calc c₁.1 a b - c₂.1 a b
        = (c₁.1 a b + g (a * b)) - g (a * b) - c₂.1 a b := by noncomm_ring
      _ = (a * g b + g a * b + c₂.1 a b) - g (a * b) - c₂.1 a b := by rw [h]
      _ = a * g b - g (a * b) + g a * b := by noncomm_ring
  · rintro ⟨hg1, hdiff⟩
    refine ⟨hg1, fun ⟨a, a'⟩ ⟨b, b'⟩ => ?_⟩
    ext
    · rfl
    · dsimp only [defMul]
      have hd := hdiff a b
      dsimp only [d1, LinearMap.mk₂_apply] at hd
      calc a * b' + a' * b + c₁.1 a b + g (a * b)
          = a * b' + a' * b + ((c₁.1 a b - c₂.1 a b) + c₂.1 a b) + g (a * b) := by noncomm_ring
        _ = a * b' + a' * b + ((a * g b - g (a * b) + g a * b) + c₂.1 a b) + g (a * b) := by
              rw [hd]
        _ = a * (b' + g b) + (a' + g a) * b + c₂.1 a b := by noncomm_ring

private lemma part_rigid_base (k : Type u) [CommRing k] : Z2 k k = ⊥ := by
  ext c
  simp only [Submodule.mem_bot]
  constructor
  · intro hc
    apply LinearMap.ext; intro a
    apply LinearMap.ext; intro b
    change c a b = 0
    have h1 : c 1 1 = 0 := hc.1 1
    calc c a b = c (a • (1 : k)) (b • (1 : k)) := by simp
      _ = a • (b • c 1 1) := by rw [map_smul, map_smul, LinearMap.smul_apply, smul_comm]
      _ = 0 := by rw [h1, smul_zero, smul_zero]
  · rintro rfl
    exact (Z2 k k).zero_mem

private lemma part_b2_le_z2 (k A : Type u) [CommRing k] [Ring A] [Algebra k A] :
    B2 k A ≤ Z2 k A := by
  rintro c ⟨g, hg1, hgc⟩
  refine ⟨fun a => ?_, fun a => ?_, fun a b d => ?_⟩
  · rw [hgc 1 a]; dsimp only [d1, LinearMap.mk₂_apply]; simp [hg1]
  · rw [hgc a 1]; dsimp only [d1, LinearMap.mk₂_apply]; simp [hg1]
  · rw [hgc b d, hgc (a * b) d, hgc a (b * d), hgc a b]
    dsimp only [d1, LinearMap.mk₂_apply]
    noncomm_ring

private lemma part_dual_nontriv (k : Type u) [CommRing k] [Nontrivial k] :
    ∃ c : Z2 k (DualNumber k), c.1 ∉ B2 k (DualNumber k) := by
  let cMap : DualNumber k →ₗ[k] DualNumber k →ₗ[k] DualNumber k :=
    { toFun := fun a =>
        { toFun := fun b => (a.snd * b.snd, 0)
          map_add' := fun b₁ b₂ => by
            apply TrivSqZeroExt.ext
            · change a.snd * (b₁.snd + b₂.snd) = a.snd * b₁.snd + a.snd * b₂.snd; ring
            · change (0 : k) = 0 + 0; ring
          map_smul' := fun r b => by
            apply TrivSqZeroExt.ext
            · change a.snd * (r * b.snd) = r * (a.snd * b.snd); ring
            · change (0 : k) = r * 0; ring }
      map_add' := fun a₁ a₂ => by
        ext b
        · change (a₁.snd + a₂.snd) * b.snd = a₁.snd * b.snd + a₂.snd * b.snd; ring
        · change (0 : k) = 0 + 0; ring
      map_smul' := fun r a => by
        ext b
        · change (r * a.snd) * b.snd = r * (a.snd * b.snd); ring
        · change (0 : k) = r * 0; ring }
  have hcMem : cMap ∈ Z2 k (DualNumber k) :=
    ⟨fun a => by
       apply TrivSqZeroExt.ext
       · change (1 : DualNumber k).snd * a.snd = 0; simp
       · rfl,
     fun a => by
       apply TrivSqZeroExt.ext
       · change a.snd * (1 : DualNumber k).snd = 0; simp
       · rfl,
     fun a b d => by
       apply TrivSqZeroExt.ext
       · change a.fst * (b.snd * d.snd) - (a * b).snd * d.snd +
           a.snd * (b * d).snd - (a.snd * b.snd) * d.fst = 0
         simp only [TrivSqZeroExt.snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
           MulOpposite.unop_op]
         ring
       · simp only [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul,
           smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
         change a.fst * 0 + a.snd * (b.snd * d.snd) - 0 + 0 -
           ((a.snd * b.snd) * d.snd + 0 * d.fst) = 0
         ring⟩
  refine ⟨⟨cMap, hcMem⟩, ?_⟩
  rintro ⟨g, _, hgb⟩
  have hε := congrArg TrivSqZeroExt.fst (hgb DualNumber.eps DualNumber.eps)
  have hε2 : (DualNumber.eps : DualNumber k) * DualNumber.eps = 0 := DualNumber.eps_mul_eps
  change (DualNumber.eps : DualNumber k).snd * (DualNumber.eps : DualNumber k).snd =
    TrivSqZeroExt.fst ((DualNumber.eps : DualNumber k) * g DualNumber.eps -
      g (DualNumber.eps * DualNumber.eps) + g DualNumber.eps * DualNumber.eps) at hε
  rw [hε2, map_zero] at hε
  simp only [DualNumber.snd_eps, mul_one, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_sub,
    TrivSqZeroExt.fst_mul, DualNumber.fst_eps, zero_mul, mul_zero, TrivSqZeroExt.fst_zero,
    sub_zero, add_zero] at hε
  exact one_ne_zero hε

end OMA.P_mo_207245

theorem OMA.solution : type_of% @OMA.S_mo_207245.main :=
  fun k _ =>
    ⟨fun A _ _ =>
      ⟨OMA.P_mo_207245.part_b2_le_z2 k A,
       OMA.P_mo_207245.part_cocycle_iff k A,
       OMA.P_mo_207245.part_gauge_iff k A,
       fun _ _ => Iff.rfl⟩,
     OMA.P_mo_207245.part_rigid_base k,
     fun hnt => letI := hnt; OMA.P_mo_207245.part_dual_nontriv k⟩
