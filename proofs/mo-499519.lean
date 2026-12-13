import OMAStatements.S_mo_499519
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_499519.main := by
  intro C D _ _ X Y e i p hi hp F
  have hFe : F.map p ≫ F.map i = F.map e := by rw [← F.map_comp, hp]
  have hFid : F.map i ≫ F.map p = 𝟙 (F.obj Y) := by rw [← F.map_comp, hi, F.map_id]
  constructor
  · refine ⟨{
      lift := fun s => s.π.app Limits.WalkingParallelPair.zero ≫ F.map p
      fac := fun s j => by
        have hleft := s.w Limits.WalkingParallelPairHom.left
        have hright := s.w Limits.WalkingParallelPairHom.right
        simp only [Functor.comp_map, Limits.parallelPair_map_left, Limits.parallelPair_map_right] at hleft hright
        erw [F.map_id, Category.comp_id] at hright
        cases j with
        | zero =>
          change (s.π.app Limits.WalkingParallelPair.zero ≫ F.map p) ≫ F.map i =
            s.π.app Limits.WalkingParallelPair.zero
          rw [Category.assoc, hFe, hleft, ← hright]
        | one =>
          change (s.π.app Limits.WalkingParallelPair.zero ≫ F.map p) ≫ F.map (i ≫ e) =
            s.π.app Limits.WalkingParallelPair.one
          rw [F.map_comp, Category.assoc, ← Category.assoc (F.map p), hFe,
            ← Category.assoc, hleft, ← hright, hleft]
          exact hright.symm
      uniq := fun s m hm => by
        have h0 : m ≫ F.map i = s.π.app Limits.WalkingParallelPair.zero := hm Limits.WalkingParallelPair.zero
        calc m = m ≫ 𝟙 (F.obj Y) := (Category.comp_id m).symm
          _ = m ≫ (F.map i ≫ F.map p) := by rw [hFid]
          _ = (m ≫ F.map i) ≫ F.map p := (Category.assoc _ _ _).symm
          _ = s.π.app Limits.WalkingParallelPair.zero ≫ F.map p := by rw [h0] }⟩
  · refine ⟨{
      desc := fun s => F.map i ≫ s.ι.app Limits.WalkingParallelPair.one
      fac := fun s j => by
        have hleft := s.w Limits.WalkingParallelPairHom.left
        have hright := s.w Limits.WalkingParallelPairHom.right
        simp only [Functor.comp_map, Limits.parallelPair_map_left, Limits.parallelPair_map_right] at hleft hright
        change F.map (𝟙 X) ≫ s.ι.app Limits.WalkingParallelPair.one =
          s.ι.app Limits.WalkingParallelPair.zero at hright
        rw [F.map_id, Category.id_comp] at hright
        cases j with
        | zero =>
          change F.map (e ≫ p) ≫ (F.map i ≫ s.ι.app Limits.WalkingParallelPair.one) =
            s.ι.app Limits.WalkingParallelPair.zero
          rw [F.map_comp, Category.assoc, ← Category.assoc (F.map p), hFe,
            hleft, ← hright, hleft]
          exact hright.symm
        | one =>
          change F.map p ≫ (F.map i ≫ s.ι.app Limits.WalkingParallelPair.one) =
            s.ι.app Limits.WalkingParallelPair.one
          rw [← Category.assoc, hFe, hleft, ← hright]
      uniq := fun s m hm => by
        have h1 : F.map p ≫ m = s.ι.app Limits.WalkingParallelPair.one := hm Limits.WalkingParallelPair.one
        calc m = 𝟙 (F.obj Y) ≫ m := (Category.id_comp m).symm
          _ = (F.map i ≫ F.map p) ≫ m := by rw [hFid]
          _ = F.map i ≫ (F.map p ≫ m) := Category.assoc _ _ _
          _ = F.map i ≫ s.ι.app Limits.WalkingParallelPair.one := by rw [h1] }⟩
