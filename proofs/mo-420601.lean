import OMAStatements.S_mo_420601
import Mathlib

open OMA.S_mo_420601

theorem OMA.solution : type_of% @OMA.S_mo_420601.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hsub : Subsingleton (Module.Dual ℤ (ZMod n)) := by
      refine ⟨fun f g => ?_⟩
      apply LinearMap.ext; intro x
      have h0 : ∀ h : Module.Dual ℤ (ZMod n), h x = 0 := fun h => by
        have hmul : (n : ℤ) * h x = 0 := by
          calc (n : ℤ) * h x = (n : ℤ) • h x := rfl
            _ = h ((n : ℤ) • x) := (map_smul h (n : ℤ) x).symm
            _ = h 0 := by
                congr 1
                rw [zsmul_eq_mul]
                simp [ZMod.natCast_self]
            _ = 0 := map_zero h
        exact (mul_eq_zero.mp hmul).resolve_left (by omega)
      exact (h0 f).trans (h0 g).symm
    refine ⟨hsub, fun hinj => ?_⟩
    have heq : Module.Dual.eval ℤ (ZMod n) 0 = Module.Dual.eval ℤ (ZMod n) 1 := by
      apply LinearMap.ext; intro f
      rw [Subsingleton.elim f 0]
      simp
    have h01 : (0 : ZMod n) = 1 := hinj heq
    have h10 : ((1 : ℕ) : ZMod n) = 0 := by simpa using h01.symm
    have hdvd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp h10
    have hle : n ≤ 1 := Nat.le_of_dvd one_pos hdvd
    omega
  · intro k _ r
    constructor
    · intro x y hxy
      funext i
      have h := congrArg (fun φ : Module.Dual k (Module.Dual k (Fin r → k)) => φ (LinearMap.proj i)) hxy
      exact h
    · intro φ
      refine ⟨fun i => φ (LinearMap.proj i), ?_⟩
      apply LinearMap.ext; intro f
      have hf : f = ∑ i : Fin r, f (Pi.single i 1) • LinearMap.proj i := by
        apply LinearMap.ext; intro v
        have hv : v = ∑ i : Fin r, v i • Pi.single (M := fun _ : Fin r => k) i 1 := by
          funext j
          rw [Finset.sum_apply, Finset.sum_eq_single j]
          · simp
          · intro i _ hi; simp [Pi.single_eq_of_ne hi.symm]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        conv_lhs => rw [hv]
        simp only [map_sum, map_smul, smul_eq_mul, LinearMap.sum_apply, LinearMap.smul_apply,
          LinearMap.proj_apply]
        apply Finset.sum_congr rfl; intro i _; ring
      conv_rhs => rw [hf]
      simp only [map_sum, map_smul, smul_eq_mul]
      change f (fun i => φ (LinearMap.proj i)) = _
      have hv : (fun i : Fin r => φ (LinearMap.proj i)) =
          ∑ i : Fin r, φ (LinearMap.proj i) • Pi.single (M := fun _ : Fin r => k) i 1 := by
        funext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro i _ hi; simp [Pi.single_eq_of_ne hi.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      conv_lhs => rw [hv]
      simp only [map_sum, map_smul, smul_eq_mul]
      apply Finset.sum_congr rfl; intro i _; ring
  · intro k A _ _ _ ε
    refine ⟨{
      toFun := fun a => (ε a, ⟨a - algebraMap k A (ε a), by
        rw [LinearMap.mem_ker]
        change ε (a - algebraMap k A (ε a)) = 0
        rw [map_sub, AlgHom.commutes]; simp⟩)
      invFun := fun ⟨c, x⟩ => algebraMap k A c + x.1
      left_inv := fun a => by dsimp only; simp
      right_inv := fun ⟨c, ⟨x, hx⟩⟩ => by
        have hεx : ε x = 0 := hx
        have h1 : ε (algebraMap k A c + x) = c := by
          rw [map_add, AlgHom.commutes, hεx, add_zero]; simp
        ext
        · exact h1
        · dsimp only
          rw [h1]
          simp
      map_add' := fun a b => by
        ext
        · exact map_add ε a b
        · change (a + b) - algebraMap k A (ε (a + b)) =
            (a - algebraMap k A (ε a)) + (b - algebraMap k A (ε b))
          rw [map_add, map_add]; abel
      map_smul' := fun r a => by
        ext
        · exact map_smul ε r a
        · change r • a - algebraMap k A (ε (r • a)) = r • (a - algebraMap k A (ε a))
          rw [map_smul, smul_eq_mul, map_mul, smul_sub, Algebra.smul_def, Algebra.smul_def]
    }⟩
