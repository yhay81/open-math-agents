import OMAStatements.S_mo_438559
import Mathlib

open CategoryTheory CategoryTheory.Limits OMA.S_mo_438559

theorem OMA.solution : type_of% @OMA.S_mo_438559.main := by
  constructor
  · intro C _ _ _ _ P m hhom hsum t X
    obtain ⟨k, a, n, u, v, hPa, hcomp⟩ := hsum X
    have hzero_shift : ∀ i : Fin k, t.app ((a i)⟦n i⟧) = 0 := by
      intro i
      let e : (a i)⟦n i⟧⟦m⟧ ≅ (a i)⟦m⟧⟦n i⟧ :=
        (shiftFunctorComm C (n i) m).app (a i)
      let g : (a i)⟦n i⟧ ⟶ (a i)⟦m⟧⟦n i⟧ := t.app ((a i)⟦n i⟧) ≫ e.hom
      let h : a i ⟶ (a i)⟦m⟧ := (shiftFunctor C (n i)).preimage g
      have hh : h = 0 := hhom (a i) (hPa i) h
      have hg : g = 0 := by
        have := congr_arg (shiftFunctor C (n i)).map hh
        rw [(shiftFunctor C (n i)).map_preimage, Functor.map_zero] at this
        exact this
      have := congr_arg (· ≫ e.inv) hg
      simpa [g] using this
    calc t.app X = 𝟙 X ≫ t.app X := (Category.id_comp _).symm
      _ = (∑ i, u i ≫ v i) ≫ t.app X := by rw [hcomp]
      _ = ∑ i, u i ≫ v i ≫ t.app X := by
          rw [Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun i _ => Category.assoc _ _ _
      _ = ∑ i, u i ≫ t.app ((a i)⟦n i⟧) ≫ (shiftFunctor C m).map (v i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          exact t.naturality (v i)
      _ = 0 := by
          refine Finset.sum_eq_zero fun i _ => by simp [hzero_shift i]
  · intro K S T D _ _ _ _ _ _ _ Phi h L _ hmono hepi hnz P1 P2 f hf
    let e : P1 ⟶ image f := factorThruImage f
    let ι : image f ⟶ P2 := image.ι f
    have hfac : e ≫ ι = f := image.fac f
    have hIm_nz : ¬ IsZero (image f) := by
      intro hz
      apply hf
      rw [← hfac]
      exact hz.eq_of_tgt e 0 |> fun h1 => by rw [h1, zero_comp]
    obtain ⟨d1, hd1⟩ := hnz (image f) hIm_nz
    obtain ⟨d2, hd2⟩ := hepi P1 (image f) e inferInstance
    refine ⟨max d1 d2, fun d hd hzero => ?_⟩
    have hd_map : (twisted Phi h L d).map f = 0 := by
      change h.map ((Phi.map f).app (L d)) = 0
      rw [hzero, h.map_zero]
    rw [← hfac, Functor.map_comp] at hd_map
    haveI : Epi ((twisted Phi h L d).map e) := hd2 d (le_trans (le_max_right d1 d2) hd)
    haveI : Mono ((twisted Phi h L d).map ι) := hmono d (image f) P2 ι inferInstance
    have hι0 : (twisted Phi h L d).map ι = 0 := by
      rw [← cancel_epi ((twisted Phi h L d).map e), hd_map, comp_zero]
    have hid0 : 𝟙 ((twisted Phi h L d).obj (image f)) = 0 := by
      rw [← cancel_mono ((twisted Phi h L d).map ι), hι0, Category.id_comp, zero_comp]
    exact hd1 d (le_trans (le_max_left d1 d2) hd) ((IsZero.iff_id_eq_zero _).mpr hid0)
